"""03  See Section 4.2. Send the cubic coefficient of a quartic early."""
from example import TAPE, X
from field import D0, P, add, check, combine, dot, scale


def halves(x):
    check(len(x) > 0 and len(x) % 2 == 0, "expected two equal halves")
    m = len(x) // 2
    return x[:m], x[m:]


def fold(x, t):
    left, right = halves(x)
    return add(scale(1 - t, left), scale(t, right))


def direction(length, seed):
    """One seed z, powers z^2 through z^(M+1)."""
    return halves(tuple(pow(seed, i + 2, P) for i in range(length)))


def next_weight(w, t, H=None):
    base = fold(w, t)
    if H is None:
        return base
    h0, h1 = H
    return add(base, scale(t * (1 - t), add(h0, scale(t, h1))))


def lock(x, H):
    """No weight, sample indices or batch weights appear in the signature."""
    left, right = halves(x)
    dx = add(right, scale(-1, left))
    h0, h1 = H
    return (dot(add(h1, scale(-1, h0)), dx) - dot(h1, left)) % P


def coefficients(x, w, H=None):
    """Polynomial multiplication, low degree first. H=None gives a quadratic."""
    left, right = halves(x)
    a, b = halves(w)
    message = [left, add(right, scale(-1, left))]
    weight = [a, add(b, scale(-1, a))]
    if H is not None:
        h0, h1 = H
        weight[1] = add(weight[1], h0)
        weight += [add(h1, scale(-1, h0)), scale(-1, h1)]
    g = [0] * (len(weight) + 1)
    for i, wi in enumerate(weight):
        for j, xj in enumerate(message):
            g[i + j] = (g[i + j] + dot(wi, xj)) % P
    return tuple(g)


def evaluate(g, t):
    return sum(c * pow(t, j, P) for j, c in enumerate(g)) % P


def complete(nu, constant, higher):
    """From g(0)+g(1)=nu reconstruct the omitted coefficient of t."""
    linear = (nu - 2 * constant - sum(higher)) % P
    return (constant, linear) + higher


def main():
    from anchors import claim, contract, statement

    print("03  Early readout")
    x = combine(TAPE.pi, X)
    w, nu = claim(statement(X), contract(X), TAPE)
    H = direction(len(x), TAPE.seed)
    print(f"    send g3 = {lock(x, H)} before the draws")
    delta = combine(TAPE.old_eta, [D0[j] for j in TAPE.old_draws])
    print(f"    before  {coefficients(x, w, H)}")
    print(f"    after   {coefficients(x, add(w, delta), H)}")
    diagonal = (1,) + (0,) * 7
    cubic = (H[0], (0,) * 8)
    print("    g3 on equal halves (e0,e0)")
    print(f"    cubic {lock(diagonal * 2, cubic)}    quartic {lock(diagonal * 2, H)}")
    print(f"    g4 on the same equal halves = {coefficients(diagonal * 2, w, H)[4]}")


if __name__ == "__main__":
    main()
