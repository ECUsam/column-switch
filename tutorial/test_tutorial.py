"""Recompute the guide's examples and check the identities on fresh inputs."""
from dataclasses import replace
from fractions import Fraction
from itertools import product
from random import Random
import unittest

from anchors import claim, concurrent, contract, statement, third_line_offset
from early_read import coefficients, direction, evaluate, fold, lock, next_weight
from example import TAPE, U, X
from extract import extract, solve
from field import D0, D1, P, add, chi, combine, dot, encode, scale, support
from projection import census, delayed_choice, perturbed
from switch import batch, prove, verify


class Walkthrough(unittest.TestCase):
    def test_choose_once(self):
        self.assertEqual(delayed_choice(1), (Fraction(1, 2), Fraction(3, 4)))
        self.assertEqual(delayed_choice(2), (Fraction(1, 4), Fraction(7, 16)))

    def test_contraction_commutes(self):
        x = combine(TAPE.pi, X)
        self.assertEqual(x[:2], (7, 15))
        self.assertEqual([dot(TAPE.pi, y) for y in encode(X, D0)],
                         [dot(d, x) for d in D0])

    def test_census(self):
        sets = census()
        counts = {tuple(sorted(set(range(20)) - set(S))): n for S, n in sets.items()}
        self.assertEqual(counts, {(): 1, (16,): 22, (17,): 22})
        self.assertEqual(sum(Fraction(1, P**(2-len(m))) for m in counts), Fraction(47, 529))
        # Agreement of a scalar projection need not mean agreement of all rows.
        table = perturbed()
        S = support(table, D0, TAPE.pi, combine(TAPE.pi, X))
        with self.assertRaisesRegex(ValueError, "inconsistent full columns"):
            solve(D0, table, S)

    def test_anchors(self):
        self.assertEqual(statement(X).anchors, (17, 22))
        self.assertEqual(statement(X).y, 15)
        self.assertEqual(contract(X), ((9, 22), (14, 3), (19, 4)))
        self.assertEqual([third_line_offset(h) for h in U[1:]], [0, 21])
        for r, s in product(range(P), repeat=2):
            self.assertEqual(concurrent(chi((r, s, 1, 0))), r == s)

    def test_batch_counts_every_occurrence(self):
        head = encode(X, D0)
        seen = []

        def read(j):
            seen.append(j)
            return head[j]

        w, nu = claim(statement(X), contract(X), TAPE)
        self.assertEqual(nu, 4)
        after, value = batch(w, nu, D0, read, TAPE.pi, TAPE.old_draws, TAPE.old_eta)
        self.assertEqual(seen, [2, 16])
        self.assertEqual(after, add(w, add(scale(8, D0[16]), scale(4, D0[2]))))
        self.assertEqual(value, 21)
        x, H = combine(TAPE.pi, X), direction(16, 5)
        self.assertEqual(coefficients(x, w, H), (18, 17, 11, 12, 20))
        self.assertEqual(coefficients(x, after, H), (6, 21, 2, 12, 20))

    def test_readout_and_fold_identity(self):
        rng = Random(47)
        for M in (2, 8, 16):
            x, w, delta = [tuple(rng.choices(range(P), k=M)) for _ in range(3)]
            for seed in range(P):
                H = direction(M, seed)
                g = coefficients(x, w, H)
                self.assertEqual(g[3], lock(x, H))
                self.assertEqual(g[3:], coefficients(x, add(w, delta), H)[3:])
                self.assertEqual((evaluate(g, 0) + evaluate(g, 1)) % P, dot(w, x))
                for t in range(P):
                    self.assertEqual(evaluate(g, t), dot(next_weight(w, t, H), fold(x, t)))

    def test_equal_halves(self):
        diagonal = ((1,) + (0,) * 7) * 2
        H = direction(16, 5)
        self.assertEqual(lock(diagonal, (H[0], (0,) * 8)), 0)
        self.assertEqual(lock(diagonal, H), 14)
        self.assertEqual(coefficients(diagonal, (0,) * 16, H)[4], 0)

    def test_worked_trace(self):
        public, head, tail, proof = prove(X)
        seen = [[], []]

        def reader(i, table):
            def read(j):
                seen[i].append(j)
                return table[j]
            return read

        trace = verify(public, proof, reader(0, head), reader(1, tail))
        self.assertEqual(seen, [[2, 16], [1, 4]])
        self.assertEqual([nu for g, t, w, nu in trace], [12, 4, 13, 16])
        self.assertEqual(proof.terminal, (5, 2))
        self.assertEqual([dot(chi(TAPE.folds), c) for c in tail], [7, 9, 12, 3, 16])
        self.assertEqual(trace[-1][2], (1,))
        self.assertEqual(extract(public, proof, head, tail)[0], X)

    def test_partial_tables(self):
        public, head, tail, proof = prove(X)
        head = (None,) + head[1:]
        tail = tail[:3] + (None,) + tail[4:]
        rows, S0, S1 = extract(public, proof, head, tail)
        self.assertEqual((rows, S0, S1), (X, tuple(range(1, 20)), (0, 1, 2, 4)))
        with self.assertRaisesRegex(ValueError, "too few exact matches"):
            extract(public, proof, head, (None,) + tail[1:])
        with self.assertRaisesRegex(ValueError, "requested column"):
            extract(public, proof, head, tail[:-1] + (None,))

    def test_change_one_draw(self):
        tape = replace(TAPE, old_draws=(16, 2, 3))
        public, head, tail, proof = prove(X, tape)
        trace = verify(public, proof, head.__getitem__, tail.__getitem__, tape)
        # Old values (2,6,17) give nu' = 119 = 4 modulo 23.
        # The endpoint equation gives g1 = 4 - 20 - 11 - 12 - 20 = 10.
        self.assertEqual(trace[0][0], (10, 10, 11, 12, 20))
        self.assertEqual(proof.terminal, (5, 2))
        self.assertEqual(extract(public, proof, head, tail, tape)[0], X)

    def test_missing_rank(self):
        with self.assertRaisesRegex(ValueError, "insufficient row rank"):
            solve(((1, 1), (2, 2)), ((1,), (2,)), (0, 1))

    def test_public_checks(self):
        public, head, tail, proof = prove(X)
        with self.assertRaisesRegex(ValueError, "evaluation or anchor"):
            verify(replace(public, y=16), proof, head.__getitem__, tail.__getitem__)
        with self.assertRaisesRegex(ValueError, "scalar equation"):
            verify(public, replace(proof, early=13), head.__getitem__, tail.__getitem__)

    def test_other_examples(self):
        rng = Random(23)
        vec = lambda k: tuple(rng.choices(range(P), k=k))
        for t in range(P):
            rows = (vec(16), vec(16))
            tape = replace(TAPE, pi=vec(2), beta=vec(3), seed=t,
                           folds=(t, (t+1) % P, (t+2) % P), last=t,
                           old_draws=tuple(rng.choices(range(len(D0)), k=3)),
                           end_draws=tuple(rng.choices(range(len(D1)), k=2)),
                           old_eta=vec(3), end_eta=vec(2))
            public, head, tail, proof = prove(rows, tape)
            self.assertEqual(extract(public, proof, head, tail, tape)[0], rows)


if __name__ == "__main__":
    unittest.main()
