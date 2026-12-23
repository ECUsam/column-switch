//! Benchmark-only Rayon pool. Thread creation and pinning are outside the timer.
//! The global eight-worker pool remains available to the prover.
pub fn serial<T: Send>(run: impl FnOnce() -> T + Send) -> T {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .unwrap();
    pool.install(|| {
        assert_eq!(rayon::current_num_threads(), 1);
        println!("verify_workers=1");
        let _pin = Pin::start();
        run()
    })
}

#[cfg(target_os = "linux")]
struct Pin([u64; 16]);

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn sched_getaffinity(pid: i32, size: usize, mask: *mut u64) -> i32;
    fn sched_setaffinity(pid: i32, size: usize, mask: *const u64) -> i32;
    fn sched_getcpu() -> i32;
}

#[cfg(target_os = "linux")]
impl Pin {
    fn start() -> Self {
        let mut old = [0u64; 16];
        let size = std::mem::size_of_val(&old);
        // SAFETY: Linux x86-64 affinity masks are arrays of unsigned longs.
        // pid 0 always refers to the calling thread. Both buffers span size bytes.
        assert_eq!(unsafe { sched_getaffinity(0, size, old.as_mut_ptr()) }, 0);
        let cpu = std::env::var("CST_VERIFY_CPU").unwrap_or_else(|_| "auto".to_owned());
        if cpu != "auto" {
            let id: usize = cpu.parse().unwrap();
            assert!(id < 1024 && old[id / 64] & (1u64 << (id % 64)) != 0);
            let mut mask = [0u64; 16];
            mask[id / 64] = 1u64 << (id % 64);
            assert_eq!(unsafe { sched_setaffinity(0, size, mask.as_ptr()) }, 0);
        }
        let id = unsafe { sched_getcpu() };
        assert!(id >= 0);
        println!("verify_cpu={cpu} cpu_before={id}");
        Self(old)
    }
}

#[cfg(target_os = "linux")]
impl Drop for Pin {
    fn drop(&mut self) {
        // SAFETY: restore the saved buffer on this worker before leaving the closure.
        let id = unsafe { sched_getcpu() };
        let size = std::mem::size_of_val(&self.0);
        assert_eq!(unsafe { sched_setaffinity(0, size, self.0.as_ptr()) }, 0);
        assert!(id >= 0);
        println!("cpu_after={id}");
    }
}

#[cfg(not(target_os = "linux"))]
use portable::Pin;

#[cfg(not(target_os = "linux"))]
mod portable {
    // Original benchmark guard allows checking the drivers on Windows.

    pub struct Pin(#[cfg(windows)] usize);
    #[cfg(windows)]
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetCurrentThread() -> *mut core::ffi::c_void;
        fn SetThreadAffinityMask(h: *mut core::ffi::c_void, mask: usize) -> usize;
        fn GetCurrentProcessorNumber() -> u32;
    }
    impl Pin {
        pub fn start() -> Self {
            let cpu = std::env::var("CST_VERIFY_CPU").unwrap_or_else(|_| "auto".to_owned());
            #[cfg(windows)]
            {
                // SAFETY: a pseudo-handle for the current thread is valid in this
                // process. The result is checked and restored on this same thread.
                let old = if cpu == "auto" {
                    0
                } else {
                    let mask = 1usize.checked_shl(cpu.parse().unwrap()).unwrap();
                    let old = unsafe { SetThreadAffinityMask(GetCurrentThread(), mask) };
                    assert_ne!(old, 0, "could not set verifier affinity");
                    old
                };
                println!("verify_cpu={cpu} cpu_before={}", unsafe {
                    GetCurrentProcessorNumber()
                });
                Self(old)
            }
            #[cfg(not(windows))]
            {
                assert_eq!(cpu, "auto");
                println!("verify_cpu=auto");
                Self()
            }
        }
    }
    #[cfg(windows)]
    impl Drop for Pin {
        fn drop(&mut self) {
            // SAFETY: used as a local on the thread where Pin::start was called.
            unsafe {
                let end = GetCurrentProcessorNumber();
                if self.0 != 0 {
                    assert_ne!(SetThreadAffinityMask(GetCurrentThread(), self.0), 0);
                }
                println!("cpu_after={end}");
            }
        }
    }
}
