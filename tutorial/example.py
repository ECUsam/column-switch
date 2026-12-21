"""The numbers printed in the guide. All choices are public for teaching."""
from dataclasses import dataclass

from field import chi

# Only the prover needs the witness. Other routines take explicit inputs.
X = ((3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3),
     (2, 7, 1, 8, 2, 8, 1, 8, 2, 8, 4, 5, 9, 0, 4, 5))

# The evaluation, then two anchors. The toy uses unpacked rows.
U = (chi((2, 3, 5, 7)), chi((3, 3, 4, 2)), chi((3, 5, 4, 2)))
GAMMA = (chi((4,)), chi((6,)), chi((9,)))


@dataclass(frozen=True)
class Coins:
    """A fixed transcript tape. It provides no unpredictability."""
    pi: tuple = (1, 2)
    beta: tuple = (1, 4, 8)
    seed: int = 5
    old_draws: tuple = (16, 2, 16)
    old_eta: tuple = (3, 4, 5)
    folds: tuple = (2, 3, 5)
    end_draws: tuple = (1, 4)
    end_eta: tuple = (6, 7)
    last: int = 4


TAPE = Coins()
