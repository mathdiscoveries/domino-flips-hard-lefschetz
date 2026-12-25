# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact zero-float verifier for domino-flips-hard-lefschetz (Draft 4). | Sections 1, 2, 3, 4, 7 | 50 s |
| `paper/figures/make_discovery_architecture.py` | Figure 1: Three-column Discovery & Proof Architecture (Draft 3, 300 DPI). | not named in the text | 16 s |
| `paper/figures/make_hero_domino_lefschetz.py` | Page-1 Panoramic Hero Graphic for domino-lefschetz Draft 3 (1:1 print scale, 300 DPI). | not named in the text | 20 s |
| `paper/figures/make_operator_frontier_and_scds.py` | Figure 4: Certified 28-Board Frontier & Minimal Degree-(1,2) Rescue (Draft 4). | not named in the text | 9 s |
| `paper/figures/make_sl2_hierarchy_and_4cube.py` | Figure 2: L(3,4) sl_2 Witness & L(4,4) 4-Cube / Hierarchy Obstruction (Draft 3). | not named in the text | 4 s |
| `paper/figures/make_width3_unimodality_and_parity.py` | Figure 3: Width-3 Unimodality Wave (DiffBInv), Half-Col Defect & Parity (Draft 3). | not named in the text | 8 s |
| `paper/frontier/frontier.py` | Rerun the dual-prime rank checks of inputs/c99_rank_records.json. | not named in the text | not run for this page |
| `paper/inputs/modp_env.c` | It has no description | Sections 1, 4, 7 | not run for this page |
| `paper/inputs/modp_rank.c` | It has no description | Sections 1, 4, 7 | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Prop. 7: (C^x)^E 2-torsion classification (Z/2Z)^t, lift torsion kill, (Z\{0})^14 lifts, 2a x 2b (a != b >= 2) asymmetry and CharZero sl_2 no-go, width(P_{3,2k}) = k, and 3x6 degree-1 Laurent barrier | written proof, not in Lean | `paper/compute.py`, `paper/inputs/gordan_3x6_dual.json` |
| Prop. 9: Part (1) algebraic dipole identities and contrasts (5 Lean sub-theorems + compute.py Q/Z[q] checks); Part (2) bundled 28-board dual-prime C99 rank frontier to 3x16 (29,681 tilings) and 5x8/8x5 + DP/Q checks in compute.py | by the program, not in Lean | `paper/compute.py`, `paper/inputs/c99_rank_records.json`, `paper/inputs/modp_rank.c`, `paper/inputs/modp_env.c` |
| Prop. 13: Local SCD barriers (universal 0 <= p <= m abstract five-slice fiber model markovFiberSet unimodality and intra-fiber SCD iff p <= 3 proved in Lean 4, with balanced-chain identification to actual one-step Markov-word extension fibers Phi(B(m,p)) in Sec. 3.4 outside Lean; 0/698 P_{3,6} & 4/720 P_{3,4} GK, 0/6,144 state-paren & 0/4 greedy verified in compute.py) vs. 15/15 exact SCDs constructed and verified in compute.py to 3x16 (2,577 chains) | by the program, not in Lean | `paper/compute.py` |
| Thm. 14: Width-4 transfer algebra degree-1 all-C no-go for V_1 = [9] + [3] and unique minimal rescue W_2 = [3] (dim I_3^new = 47 for h_3 / 35 for c_3, total dim I_3 = 900/912, I_4^new >= [21]^2) | written proof, not in Lean | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and PIL, matplotlib.
The programs in C need a C compiler.

These files belong to the edition 2026-12-11-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `d589c37b3907d3a29d3d524ef8eb33bbe341debd323e86e2a058f36585751c37`; of this copy: `7e95a0c881934dec953d4c5dec8d3da770a0b9fbbcae07e74236acca17370e75`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
