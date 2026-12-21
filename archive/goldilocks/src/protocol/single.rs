//! A single cubic row, expanded into three base-field rows only in the proof.
//! Legacy version uses 64 field elements then a dedicated search gate.
//! MLE version normalizes both claims, transmits 62 differences, no extra gate.
use super::*;
fn build(point: &[E], c: usize, z: E) -> (Vec<E>, Vec<E>) {
    let mut hop = z;
    for _ in c..point.len() {
        hop = hop * hop;
    }
    (eqrow(E::ONE, &point[..c]), rank_two::powers(hop, 1 << c))
}
pub(super) fn prove(
    pp: &Public,
    st: &Code,
    state: &State,
    point: &[E],
    fs: &mut Tape,
    proof: &mut Vec<u8>,
    stats: &mut Stats,
) -> (Vec<E>, Vec<E>) {
    let k = st.d;
    let z = state.anchor[0][0];
    let f = eqrow(E::ONE, &point[st.c..]);
    let h = if pp.mle_anchor {
        eqrow(E::ONE, &state.anchor[0][st.c..])
    } else {
        rank_two::powers(z, k)
    };
    let old = proof.len();
    let mut a0 = E::ZERO;
    for (i, row) in state.base.chunks_exact(k).enumerate() {
        let a = rank_two::ip(&f, row);
        if pp.mle_anchor {
            if i == 0 {
                a0 = a;
                continue;
            }
            (a - a0).put(proof);
            (state.cached[i] - state.cached[0]).put(proof);
        } else {
            a.put(proof);
            state.cached[i].put(proof);
        }
    }
    fs.absorb(21, &proof[old..]);
    crate::pow::write(fs, pp.one_gate, proof, &mut stats.gates);
    let p = fs.vector(st.rows());
    let beta = fs.ext();
    let mut y = vec![E::ZERO; k];
    for (row, a) in state.base.chunks_exact(k).zip(p) {
        for (o, &x) in y.iter_mut().zip(row) {
            *o = o.madd(a, x);
        }
    }
    let w = f.iter().zip(&h).map(|(&a, &b)| a + beta * b).collect();
    (y, w)
}
pub(super) fn prepare(
    pp: &Public,
    st: &Code,
    point: &[E],
    anchor: &[E],
    tag: E,
    fs: &mut Tape,
    proof: &mut &[u8],
    target: &mut E,
    terms: &mut Vec<Term>,
) -> Option<Vec<E>> {
    let k = st.d;
    let z = anchor[0];
    let (alpha, gamma) = if pp.mle_anchor {
        (
            eqrow(E::ONE, &point[..st.c]),
            eqrow(E::ONE, &anchor[..st.c]),
        )
    } else {
        build(point, st.c, z)
    };
    let ab = if pp.mle_anchor {
        let diffs = read_es(proof, 2 * (st.rows() - 1), fs, 21)?;
        let (mut aa, mut bb) = (*target, tag);
        for (j, row) in diffs.chunks_exact(2).enumerate() {
            aa = aa - alpha[j + 1] * row[0];
            bb = bb - gamma[j + 1] * row[1];
        }
        let mut full = Vec::with_capacity(2 * st.rows());
        full.extend([aa, bb]);
        for row in diffs.chunks_exact(2) {
            full.extend([row[0] + aa, row[1] + bb]);
        }
        full
    } else {
        read_es(proof, 2 * st.rows(), fs, 21)?
    };
    let mut eval = E::ZERO;
    let mut a = E::ZERO;
    for (i, v) in ab.chunks_exact(2).enumerate() {
        eval += alpha[i] * v[0];
        a += gamma[i] * v[1];
    }
    if eval != *target || a != tag {
        return None;
    }
    crate::pow::read(fs, pp.one_gate, proof)?;
    let p = fs.vector(st.rows());
    let beta = fs.ext();
    *target = ab
        .chunks_exact(2)
        .zip(&p)
        .fold(E::ZERO, |t, (v, &r)| t + r * (v[0] + beta * v[1]));
    terms.push(Term::mle(E::ONE, 0, &point[st.c..]));
    if pp.mle_anchor {
        terms.push(Term::mle(beta, 0, &anchor[st.c..]));
        return Some(p);
    }
    let mut factors = rank_two::factors(z, k.ilog2() as usize);
    let head = factors.remove(0);
    terms.push(Term::Wide([beta * head[0], beta * head[1]], factors));
    Some(p)
}
