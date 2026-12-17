//! Optional parallelism only affects construction, never setup or transcript.
//! The calling thread executes the last chunk. No extra copies of input tables.
use std::sync::OnceLock;
pub(crate) fn count() -> usize {
    static VALUE: OnceLock<usize> = OnceLock::new();
    *VALUE.get_or_init(|| {
        let n = std::env::var("COL_THREADS")
            .unwrap_or_else(|_| "1".to_owned())
            .parse::<usize>()
            .expect("COL_THREADS must be a positive integer");
        assert!((1..=64).contains(&n));
        n
    })
}

#[inline]
pub(crate) fn divide<T: Send>(
    slice: &mut [T],
    stride: usize,
    min_chunks: usize,
    op: impl Fn(usize, &mut [T]) + Sync,
) {
    let n = slice.len() / stride;
    assert_eq!(slice.len() % stride, 0);
    let jobs = count().min(n / min_chunks);
    if jobs <= 1 {
        op(0, slice);
        return;
    }
    let span = n.div_ceil(jobs);
    std::thread::scope(|s| {
        let op = &op;
        let mut blocks = slice.chunks_mut(span * stride).enumerate();
        let (i, local) = blocks.next_back().unwrap();
        for (b, dst) in blocks {
            s.spawn(move || op(b * span, dst));
        }
        op(i * span, local);
    });
}

#[inline]
pub(crate) fn hashes(n: usize, f: impl Fn(usize) -> [u8; 32] + Sync) -> Vec<[u8; 32]> {
    if count() == 1 || n < 8192 {
        return (0..n).map(f).collect();
    }
    let mut out = vec![[0; 32]; n];
    divide(&mut out, 1, 4096, |start, dst| {
        for (j, x) in dst.iter_mut().enumerate() {
            *x = f(start + j);
        }
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independent_ranges_are_ordered() {
        for n in [1usize, 4096, 8191, 8192, 8193, 16385, 32768, 33797] {
            let hash = |i: usize| std::array::from_fn(|j| (i >> (8 * (j % 4))) as u8);
            assert_eq!(hashes(n, hash), (0..n).map(hash).collect::<Vec<_>>());
            let mut data = vec![0usize; n * 5];
            divide(&mut data, 5, 1024, |start, part| {
                for (j, x) in part.iter_mut().enumerate() {
                    *x = start * 5 + j;
                }
            });
            assert!(data.iter().enumerate().all(|(i, x)| i == *x));
        }
    }
}
