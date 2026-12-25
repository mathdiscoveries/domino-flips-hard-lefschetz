# Rerun of the rank checks on 28 boards

**What it computes.** `frontier.py` builds the lattice of domino tilings and the
cover weights of each board with the paper's `compute.py`, writes them as input
for `inputs/modp_rank.c` or `inputs/modp_env.c`, runs that program at the two
recorded primes and compares every number with `inputs/c99_rank_records.json`.
The script was written for this folder in December 2026; the one that wrote
the inputs of the recorded runs is not part of the paper's files.

**Which statement rests on it.** Part 2 of Proposition 9: the strong Lefschetz
rank checks on 28 boards, up to 3 x 16, 5 x 8 and 8 x 5.

**How to run it.** Python 3 with the packages of `compute.py`, and a C compiler,
from the paper's folder.

    python3 frontier/frontier.py -b 3x4,4x4     # small boards
    python3 frontier/frontier.py -j 4           # all of them

**Expected output.** One line per board and weight with the word `same`; the
last line is `84 checks, 0 differ from the record`.

**Running time.** 105 seconds for all boards with 7 processes.

**What was rerun, on 25 December 2026.** All boards: 84 checks, 0 differ.
