//! Indexed-v1 setup. The complete and verifier-only constructors implement
//! one virtual table. No row or page is supplied by the proof.
use super::{workers, Code, Eaa, Kind, Mix, Public, Source, Table, Tape, F, P};
use sha3::{Digest, Sha3_256};
const PAGE: usize = 21;
const START: usize = 4096;
const END: usize = 262144;
const MAX_WIDTH: usize = 36;

pub(super) struct Access {
    root: Tape,
    stage: u8,
}

// Keep all accepted words in order. Replace rejects from the SAME stream.
fn accepted(t: &mut Tape, bytes: &[u8], out: &mut [F]) {
    assert_eq!(bytes.len(), 8 * out.len());
    let mut i = 0;
    for raw in bytes.chunks_exact(8) {
        let x = u64::from_le_bytes(raw.try_into().unwrap());
        if x < P {
            out[i] = F(x);
            i += 1;
        }
    }
    for x in &mut out[i..] {
        *x = t.base();
    }
}
impl Access {
    fn stream(&self, domain: u8, index: usize) -> Tape {
        let mut key = [domain, self.stage, 0, 0, 0, 0];
        key[2..].copy_from_slice(&u32::try_from(index).unwrap().to_le_bytes());
        let mut t = self.root.clone();
        t.absorb(3, &key);
        t
    }
    fn page(&self, index: usize, out: &mut [F]) {
        debug_assert_eq!(self.stage, 0);
        let mut t = self.stream(1, index);
        let mut raw = [0u8; PAGE * 8];
        t.squeeze_into(&mut raw);
        accepted(&mut t, &raw, out);
    }
    pub(super) fn head_slope(&self, len: usize, j: usize) -> F {
        debug_assert!(j < len && (START..END).contains(&len));
        let offset = len - START + j;
        let mut page = [F(0); PAGE];
        self.page(offset / PAGE, &mut page);
        page[offset % PAGE]
    }
    fn slopes(&self) -> Vec<Table<F>> {
        let mut flat = vec![F(0); END - START];
        workers::divide(&mut flat, PAGE, 512, |first, dst| {
            for (i, page) in dst.chunks_exact_mut(PAGE).enumerate() {
                self.page(first + i, page);
            }
        });
        (0..6)
            .map(|l| {
                let len = START << l;
                flat[len - START..2 * len - START].to_vec().into()
            })
            .collect()
    }
    fn row(&self, n: usize, j: usize, idx: &mut [u32], coeff: &mut [F]) {
        debug_assert!(self.stage > 0 && j < n && n.is_power_of_two() && n <= 65536);
        let w = idx.len();
        let mut t = self.stream(2, j);
        let mut raw = [0u8; 10 * MAX_WIDTH];
        t.squeeze_into(&mut raw[..10 * w]);
        let (keys, weights) = raw[..10 * w].split_at(2 * w);
        for (x, b) in idx.iter_mut().zip(keys.chunks_exact(2)) {
            *x = u16::from_le_bytes([b[0], b[1]]) as u32 & (n - 1) as u32;
        }
        accepted(&mut t, weights, coeff);
    }
    fn fill_mix(&self, n: usize, m: &mut Mix) {
        let w = m.width;
        let mut idx = vec![0u32; n * w];
        let mut coeff = vec![F(0); n * w];
        let chunk = n.div_ceil(workers::count().min(n / 512)) * w;
        let fill = |i: usize, x: &mut [u32], y: &mut [F]| {
            for (k, (a, b)) in x.chunks_mut(w).zip(y.chunks_mut(w)).enumerate() {
                self.row(n, i * (chunk / w) + k, a, b);
            }
        };
        std::thread::scope(|scope| {
            let mut blocks = idx
                .chunks_mut(chunk)
                .zip(coeff.chunks_mut(chunk))
                .enumerate();
            let (last, (x, y)) = blocks.next_back().unwrap();
            for (i, (a, b)) in blocks {
                scope.spawn(move || fill(i, a, b));
            }
            fill(last, x, y);
        });
        m.indices = idx.into();
        m.coeff = coeff.into();
    }
}
impl Code {
    pub(super) fn row_data<'a>(
        &self,
        m: &'a Mix,
        j: usize,
        tmp: &'a mut ([u32; MAX_WIDTH], [F; MAX_WIDTH]),
    ) -> (&'a [u32], &'a [F]) {
        if let Some(a) = &self.access {
            let keys = &mut tmp.0[..m.width];
            let coeff = &mut tmp.1[..m.width];
            a.row(self.n(), j, keys, coeff);
            (keys, coeff)
        } else {
            let range = j * m.width..(j + 1) * m.width;
            (&m.indices[range.clone()], &m.coeff[range])
        }
    }
}

impl Public {
    /// The short wire changes only the encoding. Schedule 78 means 78/55,
    /// 55 means 79/55, and 56 means 79/56. Only the verifier may be lean.
    pub(crate) fn indexed(seed: u64, schedule: usize, short_last: bool, lean: bool) -> Self {
        assert!(!crate::merkle::b3(), "indexed-v1 requires SHA-256");
        let (s0, s1, h0, h1) = match schedule {
            78 => (78, 55, 30694920175042, 61912810871891),
            55 => (79, 55, 80854648116131, 61912810871891),
            56 => (79, 56, 80854648116131, 247635824470756),
            _ => panic!("unsupported indexed schedule"),
        };
        let descriptor = format!("CST2/indexed-v1/Goldilocks-cubic-2/SHA256/20/EAA-512-6/p21/u16/tail-36-30-26/5x8-3x8-3x32-3x128/{seed}/{s0}-{s1}-28-19");
        let stages = [
            (5, 32768, 8, s0),
            (3, 4096, 8, s1),
            (3, 512, 32, 28),
            (3, 64, 128, 19),
        ]
        .into_iter()
        .map(|(c, d, b, count)| Code {
            c,
            d,
            b,
            count,
            kind: Kind::R32p,
            seeds: vec![],
            slopes: vec![],
            mix: None,
            eaa: None,
            access: None,
        })
        .collect();
        let mut pp = Self {
            stages,
            id: Sha3_256::digest(descriptor.as_bytes()).into(),
            wire: 0,
            short_last,
            two: false,
            one_gate: 0,
            mle_anchor: false,
            late: false,
            ood: 4,
            tags: 1,
            switch_ood: 1,
            lg: 20,
            compact: true,
            gates: vec![0; 4],
        }
        .gated(&[h0, h1, 252768709128434, 1142167875243927])
        .terminal_sc()
        .anchored()
        .wire(4);
        let mut root = Tape::new(b"column-benchmark/setup-indexed-v1");
        root.absorb(1, &seed.to_le_bytes());
        root.absorb(2, &pp.id);
        let main = Access {
            root: root.clone(),
            stage: 0,
        }
        .stream(0, 0);
        let mut source = Source::new(main, None);
        for (i, code) in pp.stages.iter_mut().enumerate() {
            let a = Access {
                root: root.clone(),
                stage: i as u8,
            };
            if i == 0 {
                code.eaa = Some(Eaa::new(source.live(), 512, 6));
                if !lean {
                    code.slopes = a.slopes();
                }
            } else {
                let (width, base) = super::tail_spec(code.b, code.d).unwrap();
                let mut len = code.b * base;
                while len < code.n() {
                    code.slopes.push(source.bases(len));
                    len *= 2;
                }
                let mut m = Mix {
                    width,
                    base,
                    indices: vec![].into(),
                    coeff: vec![].into(),
                };
                if !lean {
                    a.fill_mix(code.n(), &mut m);
                }
                code.mix = Some(m);
            }
            if lean {
                code.access = Some(a);
            }
        }
        pp
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rejected_words_do_not_shift_other_streams() {
        let mut t = Tape::new(b"sample-test");
        let mut reference = t.clone();
        let mut out = [F(0); 4];
        let bytes = [P, 0, u64::MAX, P - 1].map(u64::to_le_bytes).concat();
        accepted(&mut t, &bytes, &mut out);
        assert_eq!(out, [F(0), F(P - 1), reference.base(), reference.base()]);
        assert_eq!(t.word(), reference.word());
    }
    #[test]
    fn indexed_tables_match_independent_scalar_reads() {
        let full = Public::indexed(91, 55, false, false);
        let lean = Public::indexed(91, 55, true, true);
        assert_eq!(full.id, lean.id);
        for (i, (f, v)) in full.stages.iter().zip(&lean.stages).enumerate() {
            let a = v.access.as_ref().unwrap();
            if i == 0 {
                assert!(v.slopes.is_empty());
                for s in &f.slopes {
                    for j in [0, 1, 19, 20, 21, s.len() / 2, s.len() - 1] {
                        let k = s.len() - START + j;
                        let mut t = a.stream(1, k / PAGE);
                        let x = (0..=k % PAGE).map(|_| t.base()).last().unwrap();
                        assert_eq!(x, s[j]);
                        assert_eq!(x, a.head_slope(s.len(), j));
                    }
                }
            } else {
                assert_eq!(v.slopes, f.slopes);
                let w = f.mix.as_ref().unwrap().width;
                for j in [f.n() - 1, 0, 1, 123, 255, 0] {
                    let mut t = a.stream(2, j);
                    let ids: Vec<_> = (0..w)
                        .map(|_| {
                            let mut buf = [0; 2];
                            t.squeeze_into(&mut buf);
                            u16::from_le_bytes(buf) as usize & (f.n() - 1)
                        })
                        .collect();
                    let expected: Vec<_> = ids.into_iter().map(|k| (k, t.base())).collect();
                    for code in [f, v] {
                        let mut actual = Vec::new();
                        code.terms(j, |k, c| actual.push((k, c)));
                        assert_eq!(expected, actual);
                    }
                }
            }
        }
    }
}
