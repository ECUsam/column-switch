"""05  Section 5.3. Read the frozen columns backwards, without a witness."""
from anchors import claim, contract
from early_read import coefficients, direction, fold, lock
from example import TAPE
from field import (D0, D1, P, T0, T1, add, check, chi, combine, dot, encode,
                   scale, support, transpose)
from switch import batch_weight, verify


def solve(D, table, S):
    """Solve D_S M^T = Y_S^T with all message rows as right-hand sides."""
    k = len(D[0])
    rows = [D[j] + table[j] for j in S]
    for col in range(k):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col]), None)
        check(pivot is not None, "insufficient row rank")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        rows[col] = scale(pow(rows[col][col], -1, P), rows[col])
        for i, row in enumerate(rows):
            if i != col and row[col]:
                rows[i] = add(row, scale(-row[col], rows[col]))
    parent = transpose([row[k:] for row in rows[:k]])
    expected = encode(parent, D)
    check(all(table[j] == expected[j] for j in S), "inconsistent full columns")
    return parent


def lift(D, table, weights, message, threshold):
    S = support(table, D, weights, message)
    check(len(S) >= threshold, "too few exact matches")
    parent = solve(D, table, S)
    check(combine(weights, parent) == message, "lift has wrong contraction")
    return parent, S


def extract(public, proof, head, tail, tape=TAPE):
    """Check a successful lift in this teaching model. No list enumeration."""
    trace = verify(public, proof, head.__getitem__, tail.__getitem__, tape)
    blocks, S1 = lift(D1, tail, chi(tape.folds), proof.terminal, T1)
    x = tuple(v for pair in blocks for v in pair)
    H = direction(len(x), tape.seed)
    check(lock(x, H) == proof.early, "early coefficient disagrees")
    w, nu = claim(public, proof.replies, tape)
    check(dot(w, x) == nu, "old inner product disagrees")
    check(set(tape.end_draws) <= set(S1), "terminal draw outside support")
    w = batch_weight(w, D0, tape.old_draws, tape.old_eta)
    candidate = x
    for i, (g, t, after, value) in enumerate(trace):
        if i == 3:
            check(candidate == proof.terminal, "terminal pair disagrees")
            w = batch_weight(w, D1, tape.end_draws, tape.end_eta)
        check(coefficients(candidate, w, H if i == 0 else None) == g,
              "reply polynomial disagrees")
        candidate, w = fold(candidate, t), after
        check(dot(w, candidate) == value, "folded equation disagrees")

    rows, S0 = lift(D0, head, tape.pi, x, T0)
    check(set(tape.old_draws) <= set(S0), "old draw outside support")
    check(contract(rows) == proof.replies, "row contractions disagree")
    return rows, S0, S1


def main():
    from example import X
    from switch import prove

    print("05  Recover from two partial snapshots")
    public, head, tail, proof = prove(X)
    # Omit one unsampled column from each snapshot, including a raw head value.
    head = (None,) + head[1:]
    tail = tail[:3] + (None,) + tail[4:]
    rows, S0, S1 = extract(public, proof, head, tail)
    print(f"    tail support = {S1}    head support = {len(S0)}/20")
    print(f"    first pair = {combine(TAPE.pi, rows)[:2]}    recovered X = {rows == X}")
    check(rows == X, "demonstration recovery failed")


if __name__ == "__main__":
    main()
