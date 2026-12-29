# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact zero-float verifier for domino-flips-hard-lefschetz (Draft 4). | Sections 1, 2, 3, 4, 7 | 16 s |
| `paper/figures/make_hero_domino_lefschetz.py` | Page-1 Panoramic Hero Graphic for domino-lefschetz Draft 3 (1:1 print scale, 300 DPI). | not named in the text | 2 s |
| `paper/figures/make_operator_frontier_and_scds.py` | Figure 4: Certified 28-Board Frontier & Minimal Degree-(1,2) Rescue (Draft 4). | not named in the text | 1 s |
| `paper/figures/make_sl2_hierarchy_and_4cube.py` | Figure 2: L(3,4) sl_2 Witness & L(4,4) 4-Cube / Hierarchy Obstruction (Draft 3). | not named in the text | 2 s |
| `paper/figures/make_width3_unimodality_and_parity.py` | Figure 3: Width-3 Unimodality Wave (DiffBInv), Half-Col Defect & Parity (Draft 3). | not named in the text | 2 s |
| `paper/inputs/modp_env.c` | It has no description | Sections 1, 4, 7 | not run for this page |
| `paper/inputs/modp_rank.c` | It has no description | Sections 1, 4, 7 | not run for this page |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Prop. 7: (C^x)^E 2-torsion classification (Z/2Z)^t, lift torsion kill, (Z\{0})^14 lifts, 2a x 2b (a != b >= 2) asymmetry and CharZero sl_2 no-go, width(P_{3,2k}) = k, and 3x6 degree-1 Laurent barrier | written proof, not in Lean | `paper/compute.py`, `paper/inputs/gordan_3x6_dual.json` |
| Prop. 9: Part (1) algebraic dipole identities and contrasts (5 Lean sub-theorems + compute.py Q/Z[q] checks); Part (2) bundled 28-board dual-prime C99 rank frontier to 3x16 (29,681 tilings) and 5x8/8x5 + DP/Q checks in compute.py | by the program, not in Lean | `paper/compute.py`, `paper/inputs/c99_rank_records.json`, `paper/inputs/modp_rank.c`, not run for this page; no record of its output lies beside it, `paper/inputs/modp_env.c`, not run for this page; no record of its output lies beside it |
| Prop. 13: Local SCD barriers (universal 0 <= p <= m abstract five-slice fiber model markovFiberSet unimodality and intra-fiber SCD iff p <= 3 proved in Lean 4, with balanced-chain identification to actual one-step Markov-word extension fibers Phi(B(m,p)) in Sec. 3.4 outside Lean; 0/698 P_{3,6} & 4/720 P_{3,4} GK, 0/6,144 state-paren & 0/4 greedy verified in compute.py) vs. 15/15 exact SCDs constructed and verified in compute.py to 3x16 (2,577 chains) | by the program, not in Lean | `paper/compute.py` |
| Thm. 14: Width-4 transfer algebra degree-1 all-C no-go for V_1 = [9] + [3] and unique minimal rescue W_2 = [3] (dim I_3^new = 47 for h_3 / 35 for c_3, total dim I_3 = 900/912, I_4^new >= [21]^2) | written proof, not in Lean | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The Python import scan found matplotlib.
The programs in C need a C compiler.

These files belong to the edition 2026-12-27-v8 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `462de467e0a33308bcc4392ebd62a6c324440cb6506cb8b3b6d56b4ad8a18369`; of this copy: `376d94f062783e885f7cc778169e1209acbe7d2340b3b01322cb5da170621f5f`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
