"""04  Section 5.1. One 4/2/2 switch and a terminal quadratic.

A read callback stands for authenticated access. The fixed tape makes the
order easy to follow, but cannot enforce when the prover learns a draw.
"""
from dataclasses import dataclass

from anchors import claim, contract, statement
from early_read import coefficients, complete, direction, evaluate, fold, lock, next_weight
from example import TAPE, X
from field import D0, D1, P, add, check, chi, combine, dot, encode


@dataclass(frozen=True)
class Proof:
    replies: tuple       # X f, X h_1, X h_2
    early: int           # g3, recorded before the old draw
    late: tuple          # g0, g2, g4
    quadratics: tuple    # two (g0,g2) replies
    terminal: tuple      # the disclosed pair x_*
    finish: tuple        # one last (g0,g2) after terminal sampling


def batch_weight(w, D, draws, eta):
    return add(w, combine(eta, [D[j] for j in draws]))


def batch(w, nu, D, read, contraction, draws, eta):
    """Read once per index. Count every occurrence in the equation."""
    columns = {j: read(j) for j in sorted(set(draws))}
    check(None not in columns.values(), "a requested column is missing")
    values = tuple(dot(contraction, columns[j]) for j in draws)
    return batch_weight(w, D, draws, eta), (nu + dot(eta, values)) % P


def prove(rows, tape=TAPE):
    """Return the public input, two frozen tables, and the scalar transcript."""
    head = encode(rows, D0)
    public, replies = statement(rows), contract(rows)
    w, _ = claim(public, replies, tape)
    x = combine(tape.pi, rows)

    blocks = tuple(zip(x[::2], x[1::2], strict=True))
    tail = encode(blocks, D1)                   # new table before the seed
    H = direction(len(x), tape.seed)
    early = lock(x, H)                          # before old-table sampling
    w = batch_weight(w, D0, tape.old_draws, tape.old_eta)
    g = coefficients(x, w, H)
    late = (g[0], g[2], g[4])
    t1, t2, t3 = tape.folds
    x, w = fold(x, t1), next_weight(w, t1, H)

    quadratics = []
    for t in (t2, t3):
        quadratics.append(coefficients(x, w)[::2])
        x, w = fold(x, t), fold(w, t)

    terminal = x                               # before terminal sampling
    w = batch_weight(w, D1, tape.end_draws, tape.end_eta)
    finish = coefficients(terminal, w)[::2]
    proof = Proof(replies, early, late, tuple(quadratics), terminal, finish)
    return public, head, tail, proof


def verify(public, proof, read_head, read_tail, tape=TAPE):
    """Use sampled columns only. Return the checked trace, or raise ValueError."""
    w, nu = claim(public, proof.replies, tape)
    H = direction(len(w), tape.seed)
    early = proof.early
    w, nu = batch(w, nu, D0, read_head, tape.pi, tape.old_draws, tape.old_eta)
    g0, g2, g4 = proof.late
    g = complete(nu, g0, (g2, early, g4))
    t1, t2, t3 = tape.folds
    w, nu = next_weight(w, t1, H), evaluate(g, t1)
    trace = [(g, t1, w, nu)]
    for t, (g0, g2) in zip((t2, t3), proof.quadratics, strict=True):
        g = complete(nu, g0, (g2,))
        w, nu = fold(w, t), evaluate(g, t)
        trace.append((g, t, w, nu))

    terminal = proof.terminal
    w, nu = batch(w, nu, D1, read_tail, chi(tape.folds), tape.end_draws, tape.end_eta)
    g0, g2 = proof.finish
    g = complete(nu, g0, (g2,))
    w, nu = fold(w, tape.last), evaluate(g, tape.last)
    check(len(terminal) == 2, "expected a terminal pair")
    check(dot(w, fold(terminal, tape.last)) == nu, "final scalar equation failed")
    return trace + [(g, tape.last, w, nu)]


def main():
    print("04  Switch and verify")
    public, head, tail, proof = prove(X)
    print(f"    old draws = {TAPE.old_draws}    eta = {TAPE.old_eta}")
    print(f"    g3 = {proof.early}    late = {proof.late}    x_* = {proof.terminal}")
    for g, t, w, nu in verify(public, proof, head.__getitem__, tail.__getitem__):
        print(f"    degree <= {len(g)-1}    g = {str(g):19}    t = {t}    n = {len(w):2}    nu = {nu}")
    print("    final scalar equation passed")


if __name__ == "__main__":
    main()
