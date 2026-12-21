// A dependency-free, bounded background I/O pool. Pending submissions yield
// to the caller's executor instead of blocking it or spawning more threads.
use std::collections::{BTreeMap, VecDeque};
use std::future::Future;
use std::io;
use std::pin::Pin;
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::sync::atomic::{AtomicU64, Ordering};
use std::task::{Context, Poll, Waker};

type Job = Box<dyn FnOnce() + Send + 'static>;
const QUEUE_CAPACITY: usize = 64;

#[derive(Default)]
struct Queue {
    jobs: VecDeque<Job>,
    waiting: BTreeMap<u64, Waker>,
}
struct Pool {
    queue: Mutex<Queue>,
    ready: Condvar,
    next: AtomicU64,
}
fn pool() -> &'static Arc<Pool> {
    static POOL: OnceLock<Arc<Pool>> = OnceLock::new();
    POOL.get_or_init(|| {
        let pool = Arc::new(Pool {
            queue: Mutex::new(Queue::default()), ready: Condvar::new(),
            next: AtomicU64::new(0),
        });
        let workers = std::thread::available_parallelism()
            .map(|n| n.get()).unwrap_or(2).clamp(2, 8);
        for _ in 0..workers {
            let pool = Arc::clone(&pool);
            std::thread::spawn(move || loop {
                let (job, waiters) = {
                    let mut q = pool.queue.lock().unwrap();
                    while q.jobs.is_empty() { q = pool.ready.wait(q).unwrap(); }
                    (q.jobs.pop_front().unwrap(), std::mem::take(&mut q.waiting))
                };
                for (_, waker) in waiters { waker.wake(); }
                job();
            });
        }
        pool
    })
}
struct Completion<T> {
    result: Option<io::Result<T>>,
    waker: Option<Waker>,
}
struct Task<T> {
    pool: Arc<Pool>,
    id: u64,
    job: Option<Job>,
    completion: Arc<Mutex<Completion<T>>>,
}
impl<T> Unpin for Task<T> {}
impl<T> Future for Task<T> {
    type Output = io::Result<T>;
    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let this = self.get_mut();
        if this.job.is_some() {
            let mut q = this.pool.queue.lock().unwrap();
            if q.jobs.len() == QUEUE_CAPACITY {
                q.waiting.insert(this.id, cx.waker().clone());
                return Poll::Pending;
            }
            q.waiting.remove(&this.id);
            q.jobs.push_back(this.job.take().unwrap());
            this.pool.ready.notify_one();
        }
        let mut completion = this.completion.lock().unwrap();
        match completion.result.take() {
            Some(result) => Poll::Ready(result),
            None => {
                completion.waker = Some(cx.waker().clone());
                Poll::Pending
            }
        }
    }
}
impl<T> Drop for Task<T> {
    fn drop(&mut self) {
        if self.job.is_some() {
            self.pool.queue.lock().unwrap().waiting.remove(&self.id);
        }
    }
}
pub(crate) async fn run<T, F>(f: F) -> io::Result<T>
where T: Send + 'static, F: FnOnce() -> io::Result<T> + Send + 'static,
{
    let pool = Arc::clone(pool());
    let id = pool.next.fetch_add(1, Ordering::Relaxed);
    let completion = Arc::new(Mutex::new(Completion { result: None, waker: None }));
    let output = Arc::clone(&completion);
    let job = Box::new(move || {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))
            .unwrap_or_else(|_| Err(io::Error::new(io::ErrorKind::Other, "I/O worker panicked")));
        let waker = {
            let mut done = output.lock().unwrap();
            done.result = Some(result);
            done.waker.take()
        };
        if let Some(waker) = waker { waker.wake(); }
    });
    Task { pool, id, job: Some(job), completion }.await
}
