//! A fixed Low512 build may borrow the large read-only arrays from its executable.
//! There is no parameter-file parser, and no bytes supplied by a prover are trusted.
use super::{Eaa, Public, Table, Tape, F, P};

pub(super) struct Source {
    tape: Tape,
    image: Option<&'static [u8]>,
}

// Only these three integer representations are permitted. The build script writes
// target-endian scalars, and each table begins at a multiple of eight bytes.
macro_rules! take_words {
    ($bytes:expr, $n:expr, $ty:ty) => {{
        let (part, rest) = $bytes.split_at(($n) * std::mem::size_of::<$ty>());
        *$bytes = rest;
        // SAFETY: only u16, u32 and F (repr(transparent) over u64) are used.
        // Every bit pattern is valid. This is an immutable static allocation,
        // and align_to returns only the correctly aligned middle slice.
        let (front, values, back) = unsafe { part.align_to::<$ty>() };
        assert!(front.is_empty() && back.is_empty());
        values
    }};
}

impl Source {
    pub(super) fn new(tape: Tape, image: Option<&'static [u8]>) -> Self {
        Self { tape, image }
    }

    pub(super) fn live(&mut self) -> &mut Tape {
        assert!(self.image.is_none());
        &mut self.tape
    }

    pub(super) fn eaa(&mut self, k: usize, degree: usize) -> Eaa {
        let Some(bytes) = &mut self.image else {
            return Eaa::new(&mut self.tape, k, degree);
        };
        let n = 8 * k;
        Eaa {
            k,
            degree,
            src: take_words!(bytes, n * degree, u16).into(),
            weight: take_words!(bytes, n * degree, F).into(),
            perm: take_words!(bytes, n, u32).into(),
            diagonal: take_words!(bytes, n, F).into(),
        }
    }

    // Bulk reads never advance past the last accepted word, even when a
    // field rejection leaves a short final block. This is setup-only.
    fn sample<T>(&mut self, count: usize, accept: impl Fn(u64) -> Option<T>) -> Vec<T> {
        let mut data = [0u8; 168 * 16];
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            let take = (count - out.len()).min(data.len() / 8) * 8;
            self.tape.squeeze_into(&mut data[..take]);
            for chunk in data[..take].chunks_exact(8) {
                if let Some(value) = accept(u64::from_le_bytes(chunk.try_into().unwrap())) {
                    out.push(value);
                }
            }
        }
        out
    }

    pub(super) fn bases(&mut self, count: usize) -> Table<F> {
        if let Some(bytes) = &mut self.image {
            return Table::Borrowed(take_words!(bytes, count, F));
        }
        Table::Owned(self.sample(count, |x| (x < P).then_some(F(x))))
    }

    pub(super) fn indices(&mut self, n: usize, count: usize) -> Table<u32> {
        if let Some(bytes) = &mut self.image {
            return Table::Borrowed(take_words!(bytes, count, u32));
        }
        if n.is_power_of_two() {
            let mask = (n - 1) as u64;
            return Table::Owned(self.sample(count, |x| Some((x & mask) as u32)));
        }
        (0..count).map(|_| self.tape.index(n) as u32).collect()
    }

    pub(super) fn finish(self) {
        assert!(self.image.is_none_or(|bytes| bytes.is_empty()));
    }
}

impl Public {
    #[cfg(all(test, feature = "embed-params"))]
    #[allow(dead_code)]
    pub(crate) fn check_compiled(&self, mut tape: Tape) {
        let eaa = Eaa::new(&mut tape, 512, 6);
        let head = self.stages[0].eaa.as_ref().unwrap();
        assert!(matches!(head.src, Table::Borrowed(_)));
        assert_eq!(head.src, eaa.src);
        assert_eq!(head.weight, eaa.weight);
        assert_eq!(head.perm, eaa.perm);
        assert_eq!(head.diagonal, eaa.diagonal);
        for stage in &self.stages {
            for row in &stage.slopes {
                assert!(matches!(row, Table::Borrowed(_)));
                assert!(row.iter().all(|v| *v == tape.base()));
            }
            if let Some(m) = &stage.mix {
                assert!(matches!(m.indices, Table::Borrowed(_)));
                assert!(matches!(m.coeff, Table::Borrowed(_)));
                assert!(m.indices.iter().all(|v| *v == tape.index(stage.n()) as u32));
                assert!(m.coeff.iter().all(|v| *v == tape.base()));
            }
        }
    }
    // Used only by the build script and equivalence tests.
    #[allow(dead_code)]
    pub(crate) fn low512_image(&self, little: bool) -> Vec<u8> {
        let mut buf = Vec::new();
        macro_rules! word {
            ($val:expr) => {{
                let v = $val;
                buf.extend_from_slice(&if little {
                    v.to_le_bytes()
                } else {
                    v.to_be_bytes()
                });
            }};
        }
        for (i, code) in self.stages.iter().enumerate() {
            assert!(code.seeds.is_empty());
            if i == 0 {
                let a = code.eaa.as_ref().unwrap();
                assert_eq!((a.k, a.degree), (512, 6));
                for &x in a.src.iter() {
                    word!(x);
                }
                for &x in a.weight.iter() {
                    word!(x.0);
                }
                for &x in a.perm.iter() {
                    word!(x);
                }
                for &x in a.diagonal.iter() {
                    word!(x.0);
                }
            }
            for slope in &code.slopes {
                for &x in slope.iter() {
                    word!(x.0);
                }
            }
            if let Some(m) = &code.mix {
                for &x in m.indices.iter() {
                    word!(x);
                }
                for &x in m.coeff.iter() {
                    word!(x.0);
                }
            }
        }
        assert_eq!(buf.len(), 25_422_592);
        buf
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn setup_stream_is_exact_including_rejections() {
        let mut scalar = Tape::new(b"setup stream equivalence");
        let mut bulk = Source::new(Tape::new(b"setup stream equivalence"), None);
        for n in [0, 1, 21, 335, 336, 337, 2049] {
            let expected: Vec<_> = (0..n).map(|_| scalar.base()).collect();
            assert_eq!(bulk.bases(n).as_ref(), expected);
            for width in [32768, 73] {
                let want: Vec<_> = (0..n).map(|_| scalar.index(width) as u32).collect();
                assert_eq!(bulk.indices(width, n).as_ref(), want);
            }
            let want: Vec<_> = std::iter::from_fn(|| Some(scalar.word()))
                .filter(|x| x & 1 == 0)
                .take(n)
                .collect();
            assert_eq!(bulk.sample(n, |x| (x & 1 == 0).then_some(x)), want);
            assert_eq!(bulk.live().challenge32(), scalar.challenge32());
        }
    }
}
