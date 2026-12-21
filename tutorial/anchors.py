"""02  See Sections 4.1 and 5.1. Anchor responses precede projection."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from example import GAMMA, TAPE, U, X
from field import P, add, check, chi, combine, dot


@dataclass(frozen=True)
class Statement:
    y: int
    anchors: tuple


def contract(rows):
    """The three vector replies X f, X h_1, X h_2."""
    return tuple(tuple(dot(row, u) for row in rows) for u in U)


def statement(rows):
    replies = contract(rows)
    scalars = tuple(dot(g, b) for g, b in zip(GAMMA, replies, strict=True))
    return Statement(scalars[0], scalars[1:])


def claim(public, replies, tape):
    """Verifier input contains the scalars and vector replies, never X."""
    for g, b, value in zip(GAMMA, replies, (public.y,) + public.anchors, strict=True):
        check(dot(g, b) == value, "incorrect evaluation or anchor")
    w = combine(tape.beta, U)
    nu = dot(tape.pi, combine(tape.beta, replies))
    return w, nu


# A separate illustration of triple concurrency. For Boolean index abcd,
# the row R has value a-b. Its multilinear extension evaluates to r-s.
R = tuple((a - b) % P for a, b, c, d in product(range(2), repeat=4))


def third_line_offset(h):
    # Put the origin at Xh. The first two lines are the coordinate axes.
    # The third has base (0, R.h) and direction (2,-1).
    return dot(R, h)


def concurrent(h):
    offset = third_line_offset(h)
    return any(add((0, offset), (2 * t, -t)) == (0, 0) for t in range(P))


def main():
    print("02  Two anchors")
    public, replies = statement(X), contract(X)
    print(f"    y = {public.y}    anchors = {public.anchors}    replies = {replies}")
    w, nu = claim(public, replies, TAPE)
    print(f"    w = {w}    nu = {nu}    <w,x> = {dot(w, combine(TAPE.pi, X))}")
    print("    fixed triple of lines, in coordinates relative to Xh")
    for h in U[1:]:
        print(f"    offset = {third_line_offset(h):2}    concurrent = {concurrent(h)}")
    # The last two coordinates cancel by multilinearity. Fixing them costs
    # nothing here. Square the probability only for this SAME fixed triple.
    hits = sum(concurrent(chi((r, s, 4, 2))) for r, s in product(range(P), repeat=2))
    prob = Fraction(hits, P**2)
    print(f"    one random anchor {prob}    both independent anchors {prob**2}")


if __name__ == "__main__":
    main()
