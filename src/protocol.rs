//! Non-production benchmark. The verifier needs only setup, commitment and public claim.
use crate::{
    engine::{product, Code, Public, Tape},
    field::{Scalar, E, F},
    merkle::{self, Hash, Tree},
};
use std::time::Instant;
mod curve;
mod last_leaf;
mod rank_two;
mod single;
#[derive(Default)]
pub struct Stats {
    pub curve: f64,
    pub first_core: f64,
    pub enc: [f64; 4],
    pub tree: [f64; 4],
    pub stages: [[f64; 4]; 4],
    pub ood: f64,
    pub update: f64,
    pub sum: f64,
    pub switch: f64,
    pub auth: f64,
    pub merkle_bytes: usize,
    pub last_distinct: usize,
    pub gates: Vec<crate::pow::Receipt>,
    // Compressed-proof byte offsets for reinserting the legacy linear terms.
    pub recovered: Vec<(usize, E)>,
}
pub fn elapsed(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.
}
fn bytes(v: &[E]) -> Vec<u8> {
    let mut b = Vec::with_capacity(24 * v.len());
    for &x in v {
        x.put(&mut b)
    }
    b
}
fn vec_e(buf: &mut &[u8], n: usize) -> Option<Vec<E>> {
    (0..n).map(|_| E::take(buf)).collect()
}
fn root(buf: &mut &[u8]) -> Option<Hash> {
    let (a, b) = buf.split_at_checked(32)?;
    *buf = b;
    a.try_into().ok()
}
fn interp(a: E, b: E, t: E) -> E {
    a + (b - a) * t
}
fn fold(x: &mut Vec<E>, t: E) {
    let n = x.len() / 2;
    let (a, b) = x.split_at_mut(n);
    for i in 0..n {
        a[i] = interp(a[i], b[i], t)
    }
    x.truncate(n);
}
fn eqrow(scale: E, z: &[E]) -> Vec<E> {
    let mut x = Vec::with_capacity(1 << z.len());
    x.push(scale);
    for &a in z.iter().rev() {
        for j in 0..x.len() {
            let y = x[j] * a;
            x[j] = x[j] - y;
            x.push(y)
        }
    }
    x
}
fn add_vec(w: &mut [E], x: Vec<E>) {
    assert_eq!(w.len(), x.len());
    for (a, b) in w.iter_mut().zip(x) {
        *a += b
    }
}
#[cfg(test)]
fn dot(x: &[E], w: &[E]) -> E {
    assert_eq!(x.len(), w.len());
    x.iter().zip(w).fold(E::ZERO, |a, (&b, &c)| a + b * c)
}
fn pair_eval(x: &[E], z: &[E], scratch: &mut Vec<E>) -> (E, E) {
    // Evaluate the two halves at the same point from the last variable up.
    assert_eq!(x.len(), 2 << z.len());
    scratch.clear();
    let mut it = z.iter().rev();
    let &t = it.next().unwrap();
    scratch.extend(x.chunks_exact(2).map(|v| interp(v[0], v[1], t)));
    for &a in it {
        let n = scratch.len() / 2;
        for j in 0..n {
            scratch[j] = interp(scratch[2 * j], scratch[2 * j + 1], a)
        }
        scratch.truncate(n)
    }
    (scratch[0], scratch[1])
}
pub fn mle(x: &[E], z: &[E]) -> E {
    let mut s = Vec::new();
    let (a, b) = pair_eval(x, &z[1..], &mut s);
    interp(a, b, z[0])
}
fn quad(x: &[E], w: &[E]) -> [E; 3] {
    let n = x.len() / 2;
    let (mut a, mut b, mut c) = (E::ZERO, E::ZERO, E::ZERO);
    for i in 0..n {
        a += x[i] * w[i];
        b += x[i + n] * w[i + n];
        c += (x[i + n] - x[i]) * (w[i + n] - w[i]);
    }
    [a, b - a - c, c]
}
fn poly(p: &[E], t: E) -> E {
    p[0] + t * (p[1] + p[2] * t)
}
fn recover_quad(target: E, a: E, c: E) -> [E; 3] {
    [a, target - a - a - c, c]
}
fn write_short_quad(tape: &mut Tape, proof: &mut Vec<u8>, p: [E; 3]) {
    let start = proof.len();
    p[0].put(proof);
    p[2].put(proof);
    tape.absorb(11, &proof[start..]);
}
fn read_short_quad(tape: &mut Tape, proof: &mut &[u8], target: E) -> Option<[E; 3]> {
    let v = read_es(proof, 2, tape, 11)?;
    Some(recover_quad(target, v[0], v[1]))
}
// Format 2 fixes five persistent directions just after each new root.
const W: usize = 5;
fn write_pairs(
    tape: &mut Tape,
    proof: &mut Vec<u8>,
    pp: &Public,
    x: &[E],
    scratch: &mut Vec<E>,
) -> Vec<Vec<E>> {
    let start = proof.len();
    let lg = x.len().ilog2() as usize - 1;
    let count = if pp.wire == 2 { W } else { pp.ood };
    let mut points = Vec::with_capacity(count);
    for _ in 0..count {
        let z = tape.vector(lg);
        let (a, b) = pair_eval(x, &z, scratch);
        a.put(proof);
        b.put(proof);
        points.push(z);
    }
    if pp.wire == 2 {
        tape.absorb(22, &proof[start..]);
    }
    points
}
fn write_differences(
    tape: &mut Tape,
    proof: &mut Vec<u8>,
    points: &mut [Vec<E>],
    x: &[E],
    scratch: &mut Vec<E>,
) {
    let start = proof.len();
    for z in points {
        z.remove(0);
        let (a, b) = pair_eval(x, z, scratch);
        (b - a).put(proof);
    }
    tape.absorb(23, &proof[start..]);
}
struct PairFrame {
    points: Vec<Vec<E>>,
    values: Vec<E>,
}
impl PairFrame {
    fn read_first(tape: &mut Tape, proof: &mut &[u8], lg: usize) -> Option<Self> {
        let points = (0..W).map(|_| tape.vector(lg)).collect();
        let values = read_es(proof, 2 * W, tape, 22)?;
        Some(Self { points, values })
    }
    // After a fold, the first slot holds the value at the old suffix
    // (r,z'). The slope d and v=a+r*d determine both endpoints uniquely.
    fn read_differences(&mut self, tape: &mut Tape, proof: &mut &[u8]) -> Option<()> {
        let differences = read_es(proof, W, tape, 23)?;
        for ((z, pair), d) in self
            .points
            .iter_mut()
            .zip(self.values.chunks_exact_mut(2))
            .zip(differences)
        {
            let r = z.remove(0);
            pair[0] = pair[0] - r * d;
            pair[1] = pair[0] + d;
        }
        Some(())
    }
}

// Format 1 transports only (a,c) but hashes exactly the full format-0 frame.
fn read_legacy_fold(
    tape: &mut Tape,
    proof: &mut &[u8],
    pp: &Public,
    lg: usize,
    target: E,
) -> Option<(PairFrame, [E; 3])> {
    let points = (0..pp.ood).map(|_| tape.vector(lg)).collect();
    let start = *proof;
    let values = vec_e(proof, 2 * pp.ood)?;
    let a = E::take(proof)?;
    let p = if pp.wire == 1 {
        let c = E::take(proof)?;
        let p = recover_quad(target, a, c);
        let mut full = start[..24 * (2 * pp.ood + 1)].to_vec();
        p[1].put(&mut full);
        c.put(&mut full);
        tape.absorb(4, &full);
        p
    } else {
        let b = E::take(proof)?;
        let c = E::take(proof)?;
        if a + a + b + c != target {
            return None;
        }
        tape.absorb(4, &start[..start.len() - proof.len()]);
        [a, b, c]
    };
    Some((PairFrame { points, values }, p))
}

fn commit_tape(pp: &Public, rt: Hash) -> (Tape, Vec<Vec<E>>) {
    let mut fs = Tape::new(b"column-v2/commit");
    fs.absorb(0, &pp.id);
    fs.absorb(1, &rt);
    let z = (0..pp.tags)
        .map(|_| fs.vector(if pp.two || pp.one_gate != 0 { 1 } else { pp.lg }))
        .collect();
    (fs, z)
}
fn open_tape(pp: &Public, cm: &[u8], point: &[E], value: E) -> Tape {
    let mut fs = Tape::new(b"column-v2/open");
    fs.absorb(0, &pp.id);
    fs.absorb(1, cm);
    fs.absorb(2, &bytes(point));
    fs.absorb(3, &bytes(&[value]));
    fs
}
pub struct State {
    first: Tree,
    x: Vec<E>,
    base: Vec<F>,
    cached: Vec<E>,
    anchor: Vec<Vec<E>>,
}
pub fn commit(pp: &Public, m: &[F], s: &mut Stats) -> (Vec<u8>, State) {
    let t = Instant::now();
    let st = &pp.stages[0];
    let data = st.encode_times(m, &mut s.stages[0]);
    s.enc[0] = elapsed(t);
    let t = Instant::now();
    let first = Tree::new(data, 8 * st.rows());
    s.tree[0] = elapsed(t);
    let x: Vec<_> = if pp.two || pp.one_row() {
        vec![]
    } else {
        m.iter().copied().map(E::from).collect()
    };
    let mut cm = first.root().to_vec();
    let (_, anchor) = commit_tape(pp, first.root());
    let t = Instant::now();
    if pp.two || pp.one_row() {
        let (v, cached) = if pp.mle_anchor {
            let h = eqrow(E::ONE, &anchor[0][st.c..]);
            let b = m
                .chunks_exact(st.d)
                .map(|row| rank_two::ip(&h, row))
                .collect::<Vec<_>>();
            let t = eqrow(E::ONE, &anchor[0][..st.c])
                .iter()
                .zip(&b)
                .fold(E::ZERO, |acc, (&a, &v)| acc + a * v);
            (t, b)
        } else {
            rank_two::tag(m, st.d, anchor[0][0])
        };
        v.put(&mut cm);
        s.ood += elapsed(t);
        return (
            cm,
            State {
                first,
                x,
                anchor,
                cached,
                base: m.to_vec(),
            },
        );
    }
    for z in &anchor {
        mle(&x, z).put(&mut cm)
    }
    s.ood += elapsed(t);
    (
        cm,
        State {
            first,
            x,
            anchor,
            base: vec![],
            cached: vec![],
        },
    )
}
fn queries(tape: &mut Tape, st: &Code) -> Vec<usize> {
    (0..st.count).map(|_| tape.index(st.n())).collect()
}

// The new root precedes z. After g3 is bound, the old leaf indices and
// the remaining coins are drawn. The last, plaintext, batch has no early z.
const EARLY: usize = 27;
fn batch(tape: &mut Tape, count: usize, z: &[E]) -> Vec<E> {
    if z.is_empty() {
        return tape.vector(count);
    }
    assert_eq!(z.len(), EARLY);
    assert!(count > EARLY);
    let omega = tape.ext();
    let mut power = omega;
    let mut out = Vec::with_capacity(count);
    for &a in z {
        power = power * omega;
        out.push(a + power);
    }
    out.push(omega);
    out.extend((EARLY + 1..count).map(|_| tape.ext()));
    out
}

// The two later folds of a reuse table and all disclosed suffix folds
// use the same two-coefficient message and no direction term.
fn prove_quadratic(tape: &mut Tape, proof: &mut Vec<u8>, x: &mut Vec<E>, w: &mut Vec<E>) {
    write_short_quad(tape, proof, quad(x, w));
    let t = tape.ext();
    fold(x, t);
    fold(w, t);
}
fn read_quadratic(tape: &mut Tape, proof: &mut &[u8], target: &mut E) -> Option<E> {
    let p = read_short_quad(tape, proof, *target)?;
    let t = tape.ext();
    *target = poly(&p, t);
    Some(t)
}

// Fresh coordinates for every switch point, sampled with replacement.
// The arity is fixed in the transcript domain, never supplied in the proof.
fn switch_points(tape: &mut Tape, pp: &Public, st: &Code) -> Vec<Vec<E>> {
    (0..pp.switch_ood)
        .map(|_| {
            tape.vector(
                st.d.ilog2() as usize + usize::from(pp.two && std::ptr::eq(st, &pp.stages[0])),
            )
        })
        .collect()
}

pub fn evaluation(state: &State, point: &[E]) -> E {
    if state.base.is_empty() {
        mle(&state.x, point)
    } else {
        let k = 1 << 15;
        let prefix = point.len().saturating_sub(15);
        let k = k.min(state.base.len());
        let f = eqrow(E::ONE, &point[prefix..]);
        eqrow(E::ONE, &point[..prefix])
            .iter()
            .zip(state.base.chunks_exact(k))
            .fold(E::ZERO, |sum, (&a, row)| sum + a * rank_two::ip(&f, row))
    }
}
// Split each tensor before expansion. The high and low parts fit in cache.
// Walk the indices first so all coefficient draws stay in transcript order.
fn accumulate_first(st: &Code, idx: &[usize], eta: &[E], w: &mut [E]) {
    let r = w.len() / st.d;
    assert!(r == 1 || r == 2);
    assert_eq!(st.d * r, w.len());
    if r == 1 && st.mixed_adjoint(idx, eta, w) {
        return;
    }
    let log = st.d.ilog2() as usize;
    let split = log / 2;
    let stride = 1usize << (log - split);
    let high = 1usize << split;
    assert_eq!(eta.len(), idx.len() * r);
    let parts: Vec<_> = idx
        .iter()
        .zip(eta.chunks_exact(r))
        .map(|(&j, coefficients)| {
            let f = st.factors(j);
            assert_eq!(f.len(), log);
            let a = coefficients[0];
            let b = if r == 2 { coefficients[1] } else { E::ZERO };
            (
                product(F::ONE, &f[..split]),
                product(F::ONE, &f[split..]),
                [a, b],
            )
        })
        .collect();
    crate::engine::workers::divide(w, stride, 4, |start, dst| {
        for (i, part) in dst.chunks_exact_mut(stride).enumerate() {
            let h = (i + start) % high;
            let lane = (i + start) / high;
            for (prefix, suffix, coeff) in &parts {
                let c = coeff[lane] * prefix[h];
                for (y, &a) in part.iter_mut().zip(suffix) {
                    *y = y.madd(c, a);
                }
            }
        }
    });
}
pub fn prove(
    pp: &Public,
    state: &State,
    cm: &[u8],
    point: &[E],
    value: E,
    stats: &mut Stats,
) -> (E, Vec<u8>) {
    assert!(!pp.short_last || last_leaf::supported(pp));
    stats.recovered.clear();
    let mut tape = open_tape(pp, cm, point, value);
    let mut proof = Vec::new();
    let t0 = Instant::now();
    let (mut x, mut w) = if pp.one_row() {
        assert!(pp.late);
        let pair = single::prove(
            pp,
            &pp.stages[0],
            state,
            point,
            &mut tape,
            &mut proof,
            stats,
        );
        stats.sum += elapsed(t0);
        pair
    } else if pp.two {
        assert!(pp.late);
        let pair = rank_two::prove(&pp.stages[0], state, point, &mut tape, &mut proof);
        stats.sum += elapsed(t0);
        pair
    } else {
        let x = state.x.clone();
        let t = Instant::now();
        let mut w = eqrow(E::ONE, point);
        for z in &state.anchor {
            add_vec(&mut w, eqrow(tape.ext(), z))
        }
        stats.update += elapsed(t);
        (x, w)
    };
    let mut temp = None;
    let mut scratch = Vec::new();
    let mut pending = None;
    let mut head = None;
    for (i, st) in pp.stages.iter().enumerate() {
        let old = temp.as_ref().unwrap_or(&state.first);
        let mut owned: Option<Tree> = None;
        for round in 0..if i == 0 && (pp.two || pp.one_row()) {
            0
        } else {
            st.c
        } {
            let t = Instant::now();
            if pp.wire == 4 && round != 0 {
                prove_quadratic(&mut tape, &mut proof, &mut x, &mut w);
                stats.curve += elapsed(t);
                continue;
            }
            if pp.wire >= 3 {
                assert_eq!(head.is_some(), round == 0);
                curve::prove_round(
                    &mut tape,
                    &mut proof,
                    &mut x,
                    &mut w,
                    head.take(),
                    &mut scratch,
                );
                stats.curve += elapsed(t);
                continue;
            }
            let start = proof.len();
            let points = if pp.wire == 2 {
                let mut points: Vec<Vec<E>> = pending.take().expect("missing table entry pairs");
                if round != 0 {
                    write_differences(&mut tape, &mut proof, &mut points, &x, &mut scratch);
                }
                points
            } else {
                write_pairs(&mut tape, &mut proof, pp, &x, &mut scratch)
            };
            stats.ood += elapsed(t);
            let t = Instant::now();
            let p = quad(&x, &w);
            if pp.wire == 2 {
                write_short_quad(&mut tape, &mut proof, p);
            } else {
                for a in p {
                    a.put(&mut proof)
                }
                tape.absorb(4, &proof[start..]);
                if pp.wire == 1 {
                    let offset = proof.len() - 48;
                    stats.recovered.push((offset, p[1]));
                    proof.truncate(offset);
                    p[2].put(&mut proof);
                }
            }
            let alpha = tape.ext();
            fold(&mut x, alpha);
            fold(&mut w, alpha);
            stats.sum += elapsed(t);
            let t = Instant::now();
            for z in &points {
                add_vec(&mut w, eqrow(tape.ext(), z))
            }
            if pp.wire == 2 && round + 1 < st.c {
                pending = Some(points);
            }
            stats.update += elapsed(t);
        }
        if i == 0 {
            stats.first_core = elapsed(t0)
                - if pp.one_gate != 0 {
                    stats.gates.last().unwrap().ns as f64 * 1e-6
                } else {
                    0.
                };
        }
        if let Some(next) = pp.stages.get(i + 1) {
            let t = Instant::now();
            let data = next.encode_times(&x, &mut stats.stages[i + 1]);
            stats.enc[i + 1] = elapsed(t);
            let t = Instant::now();
            let tree = Tree::new(data, 24 * next.rows());
            stats.tree[i + 1] = elapsed(t);
            let rt = tree.root();
            proof.extend(rt);
            tape.absorb(5, &rt);
            let t = Instant::now();
            // Lock the next candidate before sampling any old column.
            let mut early = Vec::new();
            let zs = if pp.wire == 4 {
                early = tape.vector(EARLY);
                head = Some(curve::start_recycled(
                    &mut tape,
                    &mut proof,
                    &x,
                    &mut scratch,
                    &early,
                ));
                Vec::new()
            } else if pp.wire == 3 {
                head = Some(curve::start(&mut tape, &mut proof, &x, &mut scratch));
                Vec::new()
            } else if pp.wire == 2 {
                assert!(pending.is_none() && next.c > 0);
                pending = Some(write_pairs(&mut tape, &mut proof, pp, &x, &mut scratch));
                Vec::new()
            } else {
                let zs = switch_points(&mut tape, pp, st);
                let start = proof.len();
                for z in &zs {
                    mle(&x, z).put(&mut proof);
                }
                tape.absorb(6, &proof[start..]);
                zs
            };
            if pp.wire >= 3 {
                stats.curve += elapsed(t);
            } else {
                stats.ood += elapsed(t);
            }
            crate::pow::write(&mut tape, pp.gates[i], &mut proof, &mut stats.gates);
            let indices = queries(&mut tape, st);
            let t = Instant::now();
            let auth = old.open(&indices);
            stats.merkle_bytes += auth.len();
            if !pp.compact {
                tape.absorb(7, &auth);
            }
            proof.extend(auth);
            stats.auth += elapsed(t);
            let t = Instant::now();
            // In wire 4 the first 28 coefficients use the delayed power curve.
            for z in &zs {
                add_vec(&mut w, eqrow(tape.ext(), z));
            }
            if i == 0 && matches!(pp.lg, 20 | 22) {
                let eta = batch(&mut tape, indices.len() * (w.len() / st.d), &early);
                accumulate_first(st, &indices, &eta, &mut w);
            } else if pp.two && i == 0 {
                for j in indices {
                    rank_two::add_row(st, j, &mut w, &mut tape);
                }
            } else {
                let eta = batch(&mut tape, indices.len(), &early);
                if !st.mixed_adjoint(&indices, &eta, &mut w) {
                    for (j, c) in indices.into_iter().zip(eta) {
                        add_vec(&mut w, product(c, &st.factors(j)))
                    }
                }
            }
            stats.switch += elapsed(t);
            owned = Some(tree);
        } else {
            let f = bytes(&x);
            tape.absorb(8, &f);
            proof.extend(f);
            crate::pow::write(&mut tape, pp.gates[i], &mut proof, &mut stats.gates);
            let indices = queries(&mut tape, st);
            let t = Instant::now();
            let auth = old.open(&indices);
            if pp.late {
                tape.absorb(10, &auth);
            }
            let mut unique = indices.clone();
            unique.sort_unstable();
            unique.dedup();
            stats.last_distinct = unique.len();
            let auth_start = proof.len();
            if pp.short_last {
                last_leaf::write(&mut proof, st, &indices, &auth)
                    .expect("canonical final Merkle opening");
            } else {
                proof.extend(auth);
            }
            stats.merkle_bytes += proof.len() - auth_start;
            stats.auth += elapsed(t);
            if pp.late {
                let start = Instant::now();
                let eta = batch(&mut tape, indices.len(), &[]);
                if !st.mixed_adjoint(&indices, &eta, &mut w) {
                    for (&j, c) in indices.iter().zip(eta) {
                        add_vec(&mut w, product(c, &st.factors(j)));
                    }
                }
                while x.len() > 1 {
                    prove_quadratic(&mut tape, &mut proof, &mut x, &mut w);
                }
                stats.switch += elapsed(start);
            }
        }
        temp = owned;
    }
    (value, proof)
}

// One expansion per mother summand, no materialization of the message-length row.
#[inline]
fn contract<const N: usize>(st: &Code, j: usize, done: &[E], end: &[E]) -> E {
    debug_assert_eq!(st.d.ilog2() as usize, done.len() + N.ilog2() as usize);
    let mut row = [F::ONE; N];
    let mut len = N;
    let mut index = 0usize;
    let mut z = E::ONE;
    st.visit(j, |s| {
        if index < done.len() {
            z = z * (E::ONE + done[index] * (s - F::ONE));
        } else {
            for pos in (0..N).step_by(len) {
                row[pos + len / 2] = row[pos] * s;
            }
            len /= 2;
        }
        index += 1;
    });
    let mut val = E::ZERO;
    for (x, w) in end.chunks_exact(32).zip(row.chunks_exact(32)) {
        val += E::dot(x, w);
    }
    z * val
}
fn evaluate_row(st: &Code, j: usize, done: &[E], end: &[E]) -> E {
    let mut val = E::ZERO;
    if end.len() == 1 {
        debug_assert_eq!(done.len(), st.d.ilog2() as usize);
        st.terms(j, |idx, coeff| {
            let mut x = E::ONE;
            let mut i = 0;
            st.visit(idx, |f| {
                x = x * (E::ONE + done[i] * (f - F::ONE));
                i += 1;
            });
            val = val.madd(x, coeff);
        });
        return val * end[0];
    }
    st.terms(j, |idx, u| {
        let v = match end.len() {
            32 => contract::<32>(st, idx, done, end),
            64 => contract::<64>(st, idx, done, end),
            128 => contract::<128>(st, idx, done, end),
            256 => contract::<256>(st, idx, done, end),
            _ => unreachable!(),
        };
        val += v * u;
    });
    val
}
enum Term<'a> {
    Block(usize, curve::Frame),
    Wide([E; 2], Vec<[E; 2]>),
    Eq(E, usize, Vec<E>),
    Column(E, usize, &'a Code, usize),
}
impl<'a> Term<'a> {
    fn mle(coeff: E, start: usize, z: &[E]) -> Self {
        Self::Eq(coeff, start, z.to_vec())
    }
    fn row(coeff: E, start: usize, st: &'a Code, j: usize) -> Self {
        Self::Column(coeff, start, st, j)
    }
    fn eval(&self, alphas: &[E], end: &[E]) -> E {
        match self {
            Self::Block(i, b) => {
                assert_eq!(end.len(), 1);
                b.iter().fold(E::ZERO, |s, v| s + v.at(&alphas[*i..], true)) * end[0]
            }
            Self::Wide(s, row) => {
                assert_eq!((alphas.len(), end.len()), (row.len() + 1, 1));
                row.iter()
                    .zip(&alphas[1..])
                    .fold(interp(s[0], s[1], alphas[0]), |v, (f, &x)| {
                        v * interp(f[0], f[1], x)
                    })
                    * end[0]
            }
            Self::Column(g, start, st, j) => *g * evaluate_row(st, *j, &alphas[*start..], end),
            Self::Eq(g, start, z) => {
                let a = &alphas[*start..];
                let mut p = *g;
                for (&u, &x) in a.iter().zip(z) {
                    p = p * interp(E::ONE - x, x, u);
                }
                let mut v = [E::ZERO; 256];
                v[..end.len()].copy_from_slice(end);
                let mut n = end.len() / 2;
                for &x in &z[a.len()..] {
                    for j in 0..n {
                        v[j] = interp(v[j], v[j + n], x)
                    }
                    n /= 2;
                }
                p * v[0]
            }
        }
    }
}
// Full weight = sum of local suffix weights padded on the left by ones.
fn terminal_sum(terms: &[Term<'_>], alphas: &[E]) -> E {
    let mut sum = E::ZERO;
    let mut i = 0;
    let mut group = Vec::new();
    while i < terms.len() {
        if let Term::Column(_, start, st, _) = terms[i] {
            let mut j = i;
            group.clear();
            while let Some(&Term::Column(g, a, s, idx)) = terms.get(j) {
                if start != a || !std::ptr::eq(s, st) {
                    break;
                }
                group.push((idx, g));
                j += 1;
            }
            if let Some(part) = st.terminal_columns(&alphas[start..], &group) {
                sum += part;
            } else {
                for t in &terms[i..j] {
                    sum += t.eval(alphas, &[E::ONE]);
                }
            }
            i = j;
        } else if let Term::Block(start, b) = &terms[i] {
            for f in b {
                sum += f.at(&alphas[*start..], false);
            }
            i += 1;
        } else {
            sum += terms[i].eval(alphas, &[E::ONE]);
            i += 1;
        }
    }
    sum
}
#[test]
fn shared_terminal_exact() {
    use crate::engine::Kind::R32p;
    let pp = Public::with_kind(
        20,
        &[(5, 8, 85), (4, 8, 55), (3, 32, 28), (3, 128, 19)],
        4,
        1,
        2310,
        R32p,
        true,
    );
    let mut rng = Tape::new(b"check shared contraction");
    for _ in 0..3 {
        let alphas = rng.vector(16);
        let mut terms = Vec::new();
        for st in &pp.stages {
            let start = alphas.len() - st.d.ilog2() as usize;
            let cols = [0, st.n() - 1, 0, rng.index(st.n()), rng.index(st.n())];
            for j in cols {
                terms.push(Term::row(rng.ext(), start, st, j));
            }
            for _ in 0..st.count {
                terms.push(Term::row(rng.ext(), start, st, rng.index(st.n())));
            }
            terms.push(Term::mle(
                rng.ext(),
                start,
                &rng.vector(alphas.len() - start),
            ));
        }
        let expected = terms
            .iter()
            .fold(E::ZERO, |val, t| val + t.eval(&alphas, &[E::ONE]));
        assert_eq!(expected, terminal_sum(&terms, &alphas));
    }
}
fn read_leaf(mut data: &[u8], eq: Option<&[E]>, alphas: &[E]) -> Option<E> {
    let mut n = 1usize << alphas.len();
    if let Some(a) = eq {
        n = a.len();
    }
    if n > 32 {
        return None;
    }
    if let Some(row) = eq {
        let mut base = [F(0); 32];
        for x in &mut base[..n] {
            *x = F::take(&mut data)?;
        }
        return data.is_empty().then(|| E::dot(row, &base[..n]));
    }
    let mut vals = [E::ZERO; 32];
    for v in &mut vals[..n] {
        *v = E::take(&mut data)?;
    }
    for &x in alphas {
        n /= 2;
        for j in 0..n {
            vals[j] = interp(vals[j], vals[j + n], x);
        }
    }
    data.is_empty().then_some(vals[0])
}
fn read_es(proof: &mut &[u8], n: usize, fs: &mut Tape, tag: u8) -> Option<Vec<E>> {
    let before = *proof;
    let v = vec_e(proof, n)?;
    fs.absorb(tag, &before[..24 * n]);
    Some(v)
}
pub fn profiled(
    pp: &Public,
    cm: &[u8],
    point: &[E],
    value: E,
    proof: &[u8],
    meters: &mut [f64; 5],
) -> bool {
    check::<true, false>(pp, cm, point, value, proof, meters).is_some()
}
fn check<const PROFILE: bool, const OLD: bool>(
    pp: &Public,
    cm: &[u8],
    point: &[E],
    value: E,
    mut proof: &[u8],
    meters: &mut [f64; 5],
) -> Option<()> {
    let mut mark = if PROFILE { Some(Instant::now()) } else { None };
    let mut tick = |part: usize| {
        if let Some(t) = mark.as_mut() {
            let now = Instant::now();
            meters[part] += now.duration_since(*t).as_secs_f64() * 1000.;
            *t = now;
        }
    };
    if point.len() != pp.lg || pp.wire > 4 || (pp.short_last && !last_leaf::supported(pp)) {
        return None;
    }
    let mut c = cm;
    let mut rt = root(&mut c)?;
    let tags = vec_e(&mut c, pp.tags)?;
    if !c.is_empty() {
        return None;
    }
    let (_, zs) = commit_tape(pp, rt);
    let mut fs = open_tape(pp, cm, point, value);
    let mut terms = vec![];
    let mut target = value;
    let total = if pp.one_row() {
        pp.lg - pp.stages[0].c
    } else if pp.two {
        pp.lg - pp.stages[0].c + 1
    } else {
        pp.lg
    };
    let mut projected = None;
    let rows = if pp.one_row() {
        if !pp.late {
            return None;
        }
        projected = Some(single::prepare(
            pp,
            &pp.stages[0],
            point,
            &zs[0],
            tags[0],
            &mut fs,
            &mut proof,
            &mut target,
            &mut terms,
        )?);
        None
    } else if pp.two {
        if !pp.late {
            return None;
        }
        Some(rank_two::prepare(
            &pp.stages[0],
            point,
            zs[0][0],
            tags[0],
            &mut fs,
            &mut proof,
            &mut target,
            &mut terms,
        )?)
    } else {
        terms.push(Term::mle(E::ONE, 0, point));
        for (z, t) in zs.iter().zip(tags) {
            let b = fs.ext();
            target += b * t;
            terms.push(Term::mle(b, 0, z))
        }
        None
    };
    let mut alphas = vec![];
    let mut pending: Option<PairFrame> = None;
    let mut head = None;
    for (i, st) in pp.stages.iter().enumerate() {
        let start = alphas.len();
        let mut weights = [E::ZERO; W];
        for round in 0..if (pp.two || pp.one_row()) && i == 0 {
            0
        } else {
            st.c
        } {
            let r = total - alphas.len() - 1;
            if pp.wire == 4 && round != 0 {
                alphas.push(read_quadratic(&mut fs, &mut proof, &mut target)?);
                continue;
            }
            if pp.wire >= 3 {
                if head.is_some() != (round == 0) {
                    return None;
                }
                let (t, b) = curve::verify_round(&mut fs, &mut proof, r, &mut target, head.take())?;
                alphas.push(t);
                terms.push(Term::Block(alphas.len(), b));
                continue;
            }
            let mut prefix = [E::ZERO; W];
            let (mut frame, p) = if pp.wire == 2 {
                let mut frame = pending.take()?;
                if round != 0 {
                    for (coord, point) in prefix.iter_mut().zip(&frame.points) {
                        *coord = *point.first()?;
                    }
                    frame.read_differences(&mut fs, &mut proof)?;
                }
                (frame, read_short_quad(&mut fs, &mut proof, target)?)
            } else {
                read_legacy_fold(&mut fs, &mut proof, pp, r, target)?
            };
            let t = fs.ext();
            alphas.push(t);
            target = poly(&p, t);
            for (i, (z, pair)) in frame
                .points
                .iter()
                .zip(frame.values.chunks_exact_mut(2))
                .enumerate()
            {
                let g = fs.ext();
                pair[0] = interp(pair[0], pair[1], t);
                target += g * pair[0];
                if pp.wire != 2 || OLD {
                    terms.push(Term::mle(g, alphas.len(), z));
                } else {
                    // A folded equality vector equals a scalar times the next suffix.
                    // It is the weight that contracts here, not the received value.
                    let u = prefix[i];
                    weights[i] = if round == 0 {
                        g
                    } else {
                        weights[i] * interp(E::ONE - u, u, t) + g
                    };
                    if round + 1 == st.c {
                        terms.push(Term::mle(weights[i], alphas.len(), z));
                    }
                }
            }
            if pp.wire == 2 && round + 1 < st.c {
                pending = Some(frame);
            }
        }
        let last = i + 1 == pp.stages.len();
        let mut nr = [0u8; 32];
        let mut switch_zs = vec![];
        let mut switch_values = vec![];
        let mut end = vec![];
        let mut early = Vec::new();
        if !last {
            nr = root(&mut proof)?;
            fs.absorb(5, &nr);
            if pp.wire == 4 {
                if head.is_some() || st.count <= EARLY {
                    return None;
                }
                early = fs.vector(EARLY);
                let data = curve::recycled(&early, total - alphas.len() - 1);
                let c = read_es(&mut proof, 1, &mut fs, 24)?[0];
                head = Some((data, c));
            } else if pp.wire == 3 {
                if head.is_some() {
                    return None;
                }
                head = Some(curve::read_start(
                    &mut fs,
                    &mut proof,
                    total - alphas.len() - 1,
                )?);
            } else if pp.wire == 2 {
                if pending.is_some() || pp.stages[i + 1].c == 0 {
                    return None;
                }
                let lg = total - alphas.len() - 1;
                pending = Some(PairFrame::read_first(&mut fs, &mut proof, lg)?);
            } else {
                switch_zs = switch_points(&mut fs, pp, st);
                switch_values = read_es(&mut proof, pp.switch_ood, &mut fs, 6)?;
            }
        } else {
            end = read_es(&mut proof, st.d, &mut fs, 8)?;
            tick(0);
            if !pp.late {
                let answer = terms.iter().fold(E::ZERO, |v, t| v + t.eval(&alphas, &end));
                if answer != target {
                    return None;
                }
                tick(2);
            }
        }
        crate::pow::read(&mut fs, pp.gates[i], &mut proof)?;
        let idx = queries(&mut fs, st);
        tick(0);
        // Keep the original leaf width, Merkle address domain and FS input.
        // Only the physical proof cursor skips the recovered field elements.
        let expanded = if last && pp.short_last {
            Some(last_leaf::expand(st, &idx, &alphas[start..], &end, proof)?)
        } else {
            None
        };
        let (before, saved) = match &expanded {
            Some((frame, saved)) => (frame.as_slice(), *saved),
            None => (proof, 0),
        };
        let mut cursor = before;
        let leaves = merkle::verify(
            rt,
            st.n(),
            st.rows() * (if i == 0 { 8 } else { 24 }),
            &idx,
            &mut cursor,
        )?;
        let used = before.len() - cursor.len();
        proof = proof.get(used.checked_sub(saved)?..)?;
        tick(1);
        if last && pp.late {
            fs.absorb(10, &before[..used]);
        }
        if !last {
            if !pp.compact {
                fs.absorb(7, &before[..used]);
            }
            for (z, v) in switch_zs.iter().zip(switch_values) {
                let b = fs.ext();
                target += b * v;
                terms.push(Term::mle(b, alphas.len(), z));
            }
        }
        tick(0);
        let combined = (i == 0).then(|| {
            projected
                .take()
                .unwrap_or_else(|| eqrow(E::ONE, &alphas[start..]))
        });
        let eta = if early.is_empty() {
            None
        } else {
            Some(batch(&mut fs, idx.len(), &early))
        };
        for (pos, (&j, data)) in idx.iter().zip(&leaves).enumerate() {
            if pp.two && i == 0 {
                rank_two::sample(
                    st,
                    j,
                    data,
                    rows.as_ref()?,
                    &mut fs,
                    &mut target,
                    &mut terms,
                )?;
                continue;
            }
            let got = read_leaf(data, combined.as_deref(), &alphas[start..])?;
            if last && !pp.late {
                if evaluate_row(st, j, &[], &end) != got {
                    return None;
                }
            } else {
                let b = match &eta {
                    Some(v) => v[pos],
                    None => fs.ext(),
                };
                target += b * got;
                terms.push(Term::row(b, alphas.len(), st, j));
            }
        }
        tick(if last { 4 } else { 3 });
        if last && pp.late {
            while end.len() > 1 {
                let t = read_quadratic(&mut fs, &mut proof, &mut target)?;
                fold(&mut end, t);
                alphas.push(t);
            }
            if alphas.len() != total {
                return None;
            }
            let val = if OLD && pp.stages[0].uses_eaa() {
                // Independent terminal evaluation via the full transpose.
                // This path only runs in the diagnostic plain verifier.
                let st = &pp.stages[0];
                let mut idx = Vec::new();
                let mut eta = Vec::new();
                let mut sum = E::ZERO;
                for term in &terms {
                    if let Term::Column(coeff, start, code, j) = term {
                        if std::ptr::eq(*code, st) {
                            if alphas.len() - *start != st.d.ilog2() as usize {
                                return None;
                            }
                            idx.push(*j);
                            eta.push(*coeff);
                            continue;
                        }
                    }
                    sum += term.eval(&alphas, &[E::ONE]);
                }
                let mut v = vec![E::ZERO; st.d];
                st.eaa_serial_adjoint(&idx, &eta, &mut v);
                for &r in &alphas[alphas.len() - st.d.ilog2() as usize..] {
                    fold(&mut v, r);
                }
                sum + v[0]
            } else if OLD {
                terms
                    .iter()
                    .fold(E::ZERO, |v, t| v + t.eval(&alphas, &[E::ONE]))
            } else {
                terminal_sum(&terms, &alphas)
            };
            #[cfg(test)]
            if pp.wire >= 3 && alphas.len() <= 10 {
                assert_eq!(curve::explicit(&terms, &alphas), val);
            }
            if val * end[0] != target {
                return None;
            }
            tick(2);
        }
        rt = nr;
    }
    tick(0);
    proof.is_empty().then_some(())
}
pub fn verify_plain(pp: &Public, cm: &[u8], point: &[E], value: E, proof: &[u8]) -> bool {
    check::<false, true>(pp, cm, point, value, proof, &mut [0.; 5]).is_some()
}
pub fn verify(pp: &Public, cm: &[u8], point: &[E], value: E, proof: &[u8]) -> bool {
    check::<false, false>(pp, cm, point, value, proof, &mut [0.; 5]).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sc_terminal_roundtrip() {
        let fresh = || {
            Public::with_kind(
                10,
                &[(2, 3, 7), (3, 5, 5)],
                4,
                1,
                997,
                crate::engine::Kind::R32p,
                true,
            )
        };
        let p = fresh().terminal_sc();
        let msg = (0..1024).map(|i| F(i * i + 9)).collect::<Vec<_>>();
        let mut stats = Stats::default();
        let (cm, state) = commit(&p, &msg, &mut stats);
        let pt = vec![E::from(F(11)); 10];
        let (y, pr) = prove(&p, &state, &cm, &pt, evaluation(&state, &pt), &mut stats);
        assert!(verify(&p, &cm, &pt, y, &pr));
        assert!(!verify(&fresh(), &cm, &pt, y, &pr));
        for pos in (pr.len() - 240..pr.len()).step_by(24) {
            let mut bad = pr.clone();
            bad[pos] ^= 1;
            assert!(!verify(&p, &cm, &pt, y, &bad));
            assert!(!verify(&p, &cm, &pt, y, &pr[..pos]));
        }
    }
    #[test]
    fn gated_roundtrip() {
        let fresh = || {
            Public::with_kind(
                10,
                &[(2, 3, 7), (3, 4, 9)],
                4,
                1,
                1592,
                crate::engine::Kind::R32p,
                true,
            )
        };
        let pp = fresh().gated(&[1 << 58, 1 << 60]);
        let msg: Vec<_> = (0..1024).map(F).collect();
        let mut s = Stats::default();
        let (cm, state) = commit(&pp, &msg, &mut s);
        let point = vec![E::from(F(7)); 10];
        let (ans, pr) = prove(&pp, &state, &cm, &point, evaluation(&state, &point), &mut s);
        assert_eq!(s.gates.len(), 2);
        assert!(verify(&pp, &cm, &point, ans, &pr));
        assert!(!verify(&fresh(), &cm, &point, ans, &pr));
        assert!(!verify(
            &fresh().gated(&[1 << 60, 1 << 58]),
            &cm,
            &point,
            ans,
            &pr
        ));
        for g in s.gates {
            let mut altered = pr.clone();
            altered[g.offset] ^= 1;
            assert!(!verify(&pp, &cm, &point, ans, &altered));
            assert!(!verify(&pp, &cm, &point, ans, &altered[..g.offset + 7]));
        }
    }
    #[test]
    fn switch_ood_roundtrip_and_binding() {
        use crate::engine::Kind::R32p;
        use sha2::{Digest, Sha256};
        let plan = [(2, 3, 7), (3, 4, 9)];
        let x: Vec<_> = (0..1024).map(F).collect();
        let point = vec![E::from(F(7)); 10];
        for compact in [false, true] {
            for tags in [1, 2] {
                let old = Public::with_kind(10, &plan, 4, tags, 1592, R32p, compact);
                let new = Public::with_switch_ood(10, &plan, 4, tags, 1592, R32p, compact, 2);
                assert_ne!(new.id, old.id);
                for (pp, other) in [(&old, &new), (&new, &old)] {
                    let mut stats = Stats::default();
                    let (cm, state) = commit(pp, &x, &mut stats);
                    let value = evaluation(&state, &point);
                    let (_, pr) = prove(pp, &state, &cm, &point, value, &mut stats);
                    assert!(verify(pp, &cm, &point, value, &pr));
                    assert!(!verify(other, &cm, &point, value, &pr));
                    assert_eq!(
                        cm.len() + pr.len() - stats.merkle_bytes,
                        64 + 24 * (tags + 5 * 11 + pp.switch_ood + 32)
                    );
                    if pp.switch_ood == 1 && tags == 1 && compact {
                        let fingerprint =
                            Sha256::new().chain_update(&cm).chain_update(&pr).finalize();
                        assert_eq!(
                            format!("{fingerprint:x}"),
                            // SHA-256 reference and the BLAKE3 regression transcript
                            // use distinct parameter domains.
                            if merkle::b3() {
                                "b6af34185f57570ca793bcb8a6f0bc574ce898191964f045bb5c2cc6090dc186"
                            } else {
                                "a45da8c5aa061426379e78cc0c431b5a050fc742b2386b3523347e400dc3aeaf"
                            }
                        );
                    }
                    if pp.switch_ood == 2 {
                        let off = plan[0].0 * 11 * 24 + 32;
                        let mut swapped = pr.clone();
                        let (a, b) = swapped[off..off + 48].split_at_mut(24);
                        a.swap_with_slice(b);
                        assert!(!verify(pp, &cm, &point, value, &swapped));
                        for offset in [off, off + 24] {
                            let mut modified = pr.clone();
                            let mut input = &pr[offset..offset + 24];
                            let val = E::take(&mut input).unwrap() + E::ONE;
                            modified[offset..offset + 24].copy_from_slice(&bytes(&[val]));
                            assert!(!verify(pp, &cm, &point, value, &modified));
                        }
                        let mut omitted = pr.clone();
                        omitted.drain(off + 24..off + 48);
                        assert!(!verify(pp, &cm, &point, value, &omitted));
                    }
                }
            }
        }
    }
    #[test]
    fn column_terminal_agrees_with_expansion() {
        use crate::engine::Kind::*;
        for kind in [R32, R16, R32p, R16p, V16, Pair8, Pair8p] {
            let pp = Public::with_kind(10, &[(2, 3, 6), (3, 3, 5)], 4, 1, 38, kind, true);
            let mut rng = Tape::new(b"full tensor");
            let z = rng.vector(3);
            let f = rng.vector(32);
            for j in [0, 1, 23, 24, 33, 511, 767] {
                let st = &pp.stages[0];
                let mut w = product(E::ONE, &st.factors(j));
                for &a in &z {
                    fold(&mut w, a)
                }
                assert_eq!(dot(&f, &w), evaluate_row(st, j, &z, &f))
            }
            let x: Vec<_> = (0..1024).map(|_| rng.base()).collect();
            let mut stats = Stats::default();
            let (cm, state) = commit(&pp, &x, &mut stats);
            let point = rng.vector(10);
            let ans = dot(&eqrow(E::ONE, &point), &state.x);
            let (_, pr) = prove(&pp, &state, &cm, &point, ans, &mut stats);
            assert!(verify(&pp, &cm, &point, ans, &pr));
            assert!(!verify(&pp, &cm, &point, ans + E::ONE, &pr));
            let mut other = pr.clone();
            *other.last_mut().unwrap() ^= 1;
            assert!(!verify(&pp, &cm, &point, ans, &other));
        }
    }
    #[test]
    fn round_trip_and_rejection() {
        for ood in [3, 4] {
            let pp = Public::new(10, &[(2, 3, 7), (3, 4, 9)], ood, 2, 19);
            let x: Vec<F> = (0..1024).map(|v| F(v * v + 1)).collect();
            let mut stats = Stats::default();
            let (cm, state) = commit(&pp, &x, &mut stats);
            for k in 0..2 {
                let point: Vec<_> = (0..10).map(|i| E(F(i + k), F(1), F(5 + i))).collect();
                let (ans, pr) = prove(
                    &pp,
                    &state,
                    &cm,
                    &point,
                    evaluation(&state, &point),
                    &mut stats,
                );
                assert_eq!(dot(&eqrow(E::ONE, &point), &state.x), ans);
                assert!(verify(&pp, &cm, &point, ans, &pr));
                assert!(!verify(&pp, &cm, &point, ans + E::ONE, &pr));
                let mut other = point.clone();
                other[0] += E::ONE;
                assert!(!verify(&pp, &cm, &other, ans, &pr));
                for p in [0, 31, 32, cm.len() - 1] {
                    let mut bad = cm.clone();
                    bad[p] ^= 1;
                    assert!(!verify(&pp, &bad, &point, ans, &pr))
                }
                for p in [0, 24 * 2 * ood, pr.len() / 2, pr.len() - 1] {
                    let mut bad = pr.clone();
                    bad[p] ^= 1;
                    assert!(!verify(&pp, &cm, &point, ans, &bad));
                }
                for len in [0, 1, pr.len() / 2, pr.len() - 1] {
                    assert!(!verify(&pp, &cm, &point, ans, &pr[..len]))
                }
                let mut bad = pr.clone();
                bad.push(0);
                assert!(!verify(&pp, &cm, &point, ans, &bad));
                let mut bad = pr.clone();
                bad[..8].copy_from_slice(&crate::field::P.to_le_bytes());
                assert!(!verify(&pp, &cm, &point, ans, &bad));
            }
        }
    }
}

#[test]
fn first_systematic_roundtrip() {
    let pp = Public::with_kind(
        11,
        &[(3, 5, 9), (3, 7, 10)],
        4,
        1,
        123,
        crate::engine::Kind::R32p,
        true,
    )
    .terminal_sc();
    assert!(pp.two);
    let mut gen = Tape::new(b"shared tests");
    let msg = (0..2048).map(|_| gen.base()).collect::<Vec<_>>();
    let mut s = Stats::default();
    let (cm, st) = commit(&pp, &msg, &mut s);
    let pts = [gen.vector(11), vec![E::ONE; 11], vec![E::ZERO; 11]];
    for pt in &pts {
        let y = evaluation(&st, pt);
        assert_eq!(
            y,
            mle(&msg.iter().copied().map(E::from).collect::<Vec<_>>(), pt)
        );
        let (_, p) = prove(&pp, &st, &cm, pt, y, &mut s);
        assert!(verify(&pp, &cm, pt, y, &p));
        let (_, q) = prove(&pp, &st, &cm, pt, y + E::ONE, &mut s);
        assert!(!verify(&pp, &cm, pt, y + E::ONE, &q));
        let mut bad = cm.clone();
        bad[32] ^= 1;
        let (_, q) = prove(&pp, &st, &bad, pt, y, &mut s);
        assert!(!verify(&pp, &bad, pt, y, &q));
        for j in [0, 24, 24 * 12, p.len() - 1] {
            let mut q = p.clone();
            q[j] ^= 1;
            assert!(!verify(&pp, &cm, pt, y, &q));
        }
        assert!(!verify(&pp, &cm, pt, y, &p[..p.len() - 1]));
    }
}

#[test]
fn one_row_roundtrip() {
    let pp = Public::with_kind(
        11,
        &[(3, 6, 9), (3, 7, 10)],
        4,
        1,
        123,
        crate::engine::Kind::R32p,
        true,
    )
    .terminal_sc()
    .single(u64::MAX);
    assert!(!pp.two);
    let mut gen = Tape::new(b"shared tests");
    let msg = (0..2048).map(|_| gen.base()).collect::<Vec<_>>();
    let mut s = Stats::default();
    let (cm, st) = commit(&pp, &msg, &mut s);
    let pts = [gen.vector(11), vec![E::ONE; 11], vec![E::ZERO; 11]];
    for pt in &pts {
        let y = evaluation(&st, pt);
        assert_eq!(
            y,
            mle(&msg.iter().copied().map(E::from).collect::<Vec<_>>(), pt)
        );
        let (_, p) = prove(&pp, &st, &cm, pt, y, &mut s);
        assert!(verify(&pp, &cm, pt, y, &p));
        let (_, q) = prove(&pp, &st, &cm, pt, y + E::ONE, &mut s);
        assert!(!verify(&pp, &cm, pt, y + E::ONE, &q));
        let mut bad = cm.clone();
        bad[32] ^= 1;
        let (_, q) = prove(&pp, &st, &bad, pt, y, &mut s);
        assert!(!verify(&pp, &bad, pt, y, &q));
        for j in [0, 24, 24 * 12, p.len() - 1] {
            let mut q = p.clone();
            q[j] ^= 1;
            assert!(!verify(&pp, &cm, pt, y, &q));
        }
        assert!(!verify(&pp, &cm, pt, y, &p[..p.len() - 1]));
    }
}

#[test]
fn anchored_wire_formats() {
    let make = |wire| {
        Public::with_kind(
            13,
            &[(3, 6, 9), (3, 7, 10), (2, 8, 7)],
            4,
            1,
            283,
            crate::engine::Kind::R32p,
            true,
        )
        .terminal_sc()
        .anchored()
        .wire(wire)
        .gated(&[1 << 62; 3])
    };
    let params = [make(0), make(1), make(2), make(3)];
    assert_eq!(params[0].id, params[1].id);
    assert_ne!(params[0].id, params[2].id);
    assert_ne!(params[2].id, params[3].id);
    let mut gen = Tape::new(b"anchor wire formats");
    let msg = (0..8192).map(|_| gen.base()).collect::<Vec<_>>();
    for point in [gen.vector(13), vec![E::ZERO; 13], vec![E::ONE; 13]] {
        let mut reference = Vec::new();
        for (wire, pp) in params.iter().enumerate() {
            let mut stats = Stats::default();
            let (cm, st) = commit(pp, &msg, &mut stats);
            let y = evaluation(&st, &point);
            let (_, proof) = prove(pp, &st, &cm, &point, y, &mut stats);
            assert!(verify(pp, &cm, &point, y, &proof));
            assert!(verify_plain(pp, &cm, &point, y, &proof));
            assert!(!verify(pp, &cm, &point, y + E::ONE, &proof));
            for (other, q) in params.iter().enumerate() {
                if wire != other {
                    assert!(!verify(q, &cm, &point, y, &proof));
                }
            }
            let fixed = cm.len() + proof.len() - stats.merkle_bytes;
            let fields = match wire {
                0 => {
                    reference = proof.clone();
                    2 + 5 * 11
                }
                1 => {
                    assert_eq!(stats.recovered.len(), 5);
                    let mut restored = proof.clone();
                    for &(offset, linear) in stats.recovered.iter().rev() {
                        restored.splice(offset..offset, bytes(&[linear]));
                    }
                    assert_eq!(restored, reference);
                    2 + 5 * 10
                }
                3 => {
                    assert_eq!(stats.gates[0].offset, 14 * 24 + 32 + 24);
                    for pos in [
                        14 * 24 + 32,
                        stats.gates[1].offset - 24,
                        stats.gates[1].offset - 24 - 32 - 4 * 24,
                        proof.len() - 24,
                    ] {
                        for off in [0, 7, 23] {
                            let mut changed = proof.clone();
                            changed[pos + off] ^= 1;
                            assert!(!verify(pp, &cm, &point, y, &changed));
                        }
                        assert!(!verify(pp, &cm, &point, y, &proof[..pos]));
                    }
                    5 * 4
                }
                _ => {
                    assert!(stats.recovered.is_empty());
                    assert_eq!(stats.gates[0].offset, 14 * 24 + 32 + 2 * W * 24);
                    // First pair, last pair, first carried difference and final quadratic.
                    for pos in [
                        14 * 24 + 32,
                        stats.gates[0].offset - 24,
                        stats.gates[1].offset - 2 * W * 24 - 32 - (W + 2) * 48,
                        proof.len() - 24,
                    ] {
                        let mut changed = proof.clone();
                        changed[pos] ^= 1;
                        assert!(!verify(pp, &cm, &point, y, &changed));
                        assert!(!verify(pp, &cm, &point, y, &proof[..pos]));
                    }
                    7 * W + 5 * 2
                }
            };
            assert_eq!(fixed, 3 * 32 + 24 * (1 + 14 + fields + 32 + 2 * 5) + 3 * 8);
            let mut extra = proof.clone();
            extra.push(0);
            assert!(!verify(pp, &cm, &point, y, &extra));
        }
    }
}

#[test]
fn reuse_schedule_and_wire() {
    let make = |wire| {
        Public::with_kind(
            13,
            &[(3, 6, 30), (3, 7, 28), (2, 8, 7)],
            4,
            1,
            283,
            crate::engine::Kind::R32p,
            true,
        )
        .terminal_sc()
        .anchored()
        .wire(wire)
        .gated(&[1 << 62; 3])
    };
    let pp = make(4);
    let legacy = make(3);
    assert_ne!(pp.id, legacy.id);
    let mut gen = Tape::new(b"reused directions");
    let mut msg = (0..8192).map(|_| gen.base()).collect::<Vec<_>>();
    for (j, point) in [gen.vector(13), vec![E::ZERO; 13], vec![E::ONE; 13]]
        .iter()
        .enumerate()
    {
        if j == 2 {
            msg.fill(Default::default());
        }
        let mut stats = Stats::default();
        let (cm, st) = commit(&pp, &msg, &mut stats);
        let y = evaluation(&st, point);
        let (_, p) = prove(&pp, &st, &cm, point, y, &mut stats);
        assert!(verify(&pp, &cm, point, y, &p));
        assert!(verify_plain(&pp, &cm, point, y, &p));
        assert!(!verify(&legacy, &cm, point, y, &p));
        assert!(!verify(&pp, &cm, point, y + E::ONE, &p));
        let mut cm2 = cm.clone();
        cm2[32] ^= 1;
        assert!(!verify(&pp, &cm2, point, y, &p));
        assert_eq!(
            cm.len() + p.len() - stats.merkle_bytes,
            3 * 32 + 24 * (1 + 14 + 14 + 32 + 2 * 5) + 3 * 8
        );
        assert_eq!(stats.gates[0].offset, 14 * 24 + 32 + 24);
        let end = stats.gates[1].offset - 24 - 32;
        for pos in [
            14 * 24 + 32,
            end - 7 * 24,
            end - 4 * 24,
            end - 2 * 24,
            end - 24,
            p.len() - 24,
        ] {
            let mut bad = p.clone();
            bad[pos] ^= 1;
            assert!(!verify(&pp, &cm, point, y, &bad));
            assert!(!verify(&pp, &cm, point, y, &p[..pos]));
        }
        let mut extra = p.clone();
        extra.push(0);
        assert!(!verify(&pp, &cm, point, y, &extra));
    }
}

#[test]
fn reuse_batch_draw_count() {
    for s in [28, 55, 82] {
        let mut t = Tape::new(b"batch");
        let mut reference = Tape::new(b"batch");
        let raw = reference.vector(s);
        let z = t.vector(EARLY);
        let eta = batch(&mut t, s, &z);
        assert_eq!(eta.len(), s);
        assert_eq!(&eta[EARLY..], &raw[EARLY..]);
        for i in 0..EARLY {
            let shift = (0..i + 2).fold(E::ONE, |p, _| p * raw[EARLY]);
            assert_eq!(eta[i] - shift, raw[i]);
        }
        assert_eq!(batch(&mut t, 19, &[]), reference.vector(19));
    }
}

#[test]
fn anchored_roundtrip() {
    let pp = Public::with_kind(
        11,
        &[(3, 6, 9), (3, 7, 10)],
        4,
        1,
        123,
        crate::engine::Kind::R32p,
        true,
    )
    .terminal_sc()
    .anchored();
    assert!(!pp.two);
    let mut gen = Tape::new(b"shared tests");
    let msg = (0..2048).map(|_| gen.base()).collect::<Vec<_>>();
    let mut s = Stats::default();
    let (cm, st) = commit(&pp, &msg, &mut s);
    assert_eq!(st.cached.len(), 8);
    assert_eq!(
        mle(
            &msg.iter().copied().map(E::from).collect::<Vec<_>>(),
            &st.anchor[0]
        ),
        vec_e(&mut &cm[32..], 1).unwrap()[0]
    );
    let pts = [gen.vector(11), vec![E::ONE; 11], vec![E::ZERO; 11]];
    for pt in &pts {
        let y = evaluation(&st, pt);
        assert_eq!(
            y,
            mle(&msg.iter().copied().map(E::from).collect::<Vec<_>>(), pt)
        );
        let (_, p) = prove(&pp, &st, &cm, pt, y, &mut s);
        assert!(verify(&pp, &cm, pt, y, &p));
        assert!(s.gates.is_empty());
        assert!(verify_plain(&pp, &cm, pt, y, &p));
        let (_, q) = prove(&pp, &st, &cm, pt, y + E::ONE, &mut s);
        assert!(!verify(&pp, &cm, pt, y + E::ONE, &q));
        let mut bad = cm.clone();
        bad[32] ^= 1;
        let (_, q) = prove(&pp, &st, &bad, pt, y, &mut s);
        assert!(!verify(&pp, &bad, pt, y, &q));
        for j in [0, 24, 24 * 12, p.len() - 1] {
            let mut q = p.clone();
            q[j] ^= 1;
            assert!(!verify(&pp, &cm, pt, y, &q));
        }
        assert!(!verify(&pp, &cm, pt, y, &p[..p.len() - 1]));
    }
}
