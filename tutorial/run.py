"""Run the five lessons, or compare transcripts that differ by one draw."""
import argparse
from dataclasses import replace

import anchors
import early_read
import extract
import projection
import switch
from example import TAPE, X
from field import check


def compare():
    print("Same matrix, directions and fold challenges. Change only the last old draw.")
    print("old draws       g0  g1  g2 | g3  g4     terminal     recovered X")
    for draws in (TAPE.old_draws, (16, 2, 3)):
        tape = replace(TAPE, old_draws=draws)
        public, head, tail, proof = switch.prove(X, tape)
        trace = switch.verify(public, proof, head.__getitem__, tail.__getitem__, tape)
        rows, _, _ = extract.extract(public, proof, head, tail, tape)
        check(rows == X, "recovery failed")
        g = trace[0][0]
        print(f"{str(draws):15} {g[0]:2}  {g[1]:2}  {g[2]:2} | {g[3]:2}  {g[4]:2}"
              f"     {proof.terminal}       {rows == X}")
    print("The draw changes g0, g1 and g2 here. It cannot change g3 or g4.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true", help="change one old draw")
    if parser.parse_args().compare:
        compare()
    else:
        for lesson in (projection, anchors, early_read, switch, extract):
            lesson.main()
            print()
