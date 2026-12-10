# Rectangular Domino Flip Lattices (Width >= 3): Cover-Supported `sl_2` Obstructions, Dipole Operators, and Width-3 Unimodality

Lean 4 + Mathlib formalization packaged for the Palomar Registry (`DominoLefschetz`). `Challenge.lean` is the specification containing 59 intentional `sorry` placeholders configured for Comparator checking against `Solution.lean` per `comparator.json` (Palomar Comparator verification is pending; local kernel-bound checks verified all 59 compared theorems); `Solution.lean` and the supporting `DominoLefschetz` proof library (`510` declarations explicitly listed in `DominoLefschetz/Verify.lean`, `304` Sanity theorems in `DominoLefschetz/Sanity.lean`) prove all 59 compared theorems — covering 10 of 14 main results (12 declarations), all 3 supporting lemmas (4 declarations: Lemmas 18, 21, 22), 26 sub-theorems of Propositions 7, 9, and 13 and Theorem 14, and 17 additional structural theorems including the finite-grid Thurston height-to-ideal bijection (Proposition 19) — with zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only (Palomar submission is pending).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/domino-flips-hard-lefschetz
- **Repository:** https://github.com/mathdiscoveries/domino-flips-hard-lefschetz
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Scope and Barriers

All 59 compared theorems in `Challenge.lean` (`comparator.json`) are proved unconditionally in pure-kernel Lean 4 + Mathlib (`DominoLefschetz.MainTheorems`, re-exported via `Solution.lean`), with non-vacuity witnesses and affirmative/negative definition tests in `DominoLefschetz/Sanity.lean` and `#print axioms` queries for 510 explicitly listed declarations (including all 59 compared theorems) in `DominoLefschetz/Verify.lean`, alongside the pinned receipt's separate definition audit. Residual external-literature and large-scale compute parts of four proved main results of the companion paper (`Prop. 7`, `Prop. 9`, `Prop. 13`, `Thm. 14`) rely on documented Mathlib and kernel-compute barriers in `DominoLefschetz/BARRIERS.md`.

## Related Formalizations

- **`mathdiscoveries/domino-flips`** (`https://github.com/mathdiscoveries/domino-flips/blob/7732bfa2ce5f6be58e4187d43a397105d58209b5/Challenge.lean`) — Earlier Lean 4 export directly modeling planar domino matchings and proving: (1) width-3 rank symmetry and rank-unimodality for both board orientations and the larger range `k >= 1` via a flat-row decomposition (`paper_thm1_width3_main`), together with an explicit join-irreducible hexagon poset of `4k - 2` elements (`k >= 1`) whose lower ideals realize the width-3 lattice alongside the same ternary-word order and rank model (`paper_prop2_slice_lattice`, by interleaving vertex and bond letters; credited alongside `domino3_poset_card`—which uses our distinct flip-height join-irreducible model `DominoElem 3 (2k)` rather than the earlier hexagon model—and `domino3_orderIso_ternaryWords`), the same unweighted counting recurrence and `3 × 4` through `3 × 8` counts (credited alongside `domino3_card_recurrence` and `domino3_card_values_to_3x16`), and the full centered rank-generating-function identity `S_k(q)`, which de-centers via `R_k(q) = q^(2k-1) S_k(q)` to the same inhomogeneous second-order `q`-recurrence as Lemma 22 (`domino3_rankPoly_recurrence`); (2) even-square rank symmetry via `paper_prop4_rect_sym_failures` / `rectBoard_selfDual_and_palindromic` (credited alongside `even_square_rank_symmetric`); and (3) the `4 × 6` rank asymmetry via `paper_prop5_worked_and_staircase` / `rect_4x6_rankCountList` under the opposite up-flip convention—giving ranks `1` and `17` of sizes `2` and `1`, respectively, whereas `even_rect_rank1_asymmetry` (all `2 <= a < b`) reverses the rank order `r ↦ N - r` and gives `d_1 = b - a = 1` and `d_{17} = b - a + 1 = 2` on `L(4, 6)` (credited alongside `even_rect_rank1_asymmetry`). This package retains the distinction between that flat-row decomposition proof and our distinct proof of width-3 rank-unimodality of `L(3, 2k)` (`k >= 2`) via positive cancellation on the second-order `q`-recurrence (`polyB_recurrence`, `diffB_inv_all`), and focuses on the broader Tracks 1–5 results (cover-supported `sl_2` obstructions, `B_3` 2-torsion, complex square-rule group splitting, local Laurent certificates, dipole transpose covariance, half-column and `tau`-paired SCD no-go, abstract five-slice fiber-model classification, and Track 5 coordinate tensors).

## Prior Work and Antecedents

- **E. Kantarcı Oğuz and M. Ravichandran**, *"Rank polynomials of fence posets are unimodal"* (`https://doi.org/10.1016/j.disc.2022.113218`, Discrete Math. 346 (2023), no. 2, 113218; arXiv:2112.00518) — Full text read (`arXiv:2112.00518v1`); settles rank-unimodality of fence posets and serves as the width-2 domino-strip benchmark invoked in `DominoLefschetz/BeyondBaseline.lean`.

- **R. G. Donnelly**, *"Finite diamond-colored modular and distributive lattices with applications to combinatorial Lie representation theory"* (`https://arxiv.org/abs/1812.04434`) — Background source introducing the diamond-colored distributive lattice framework (distinct from the companion paper).
- **R. P. Stanley**, *"Weyl groups, the hard Lefschetz theorem, and the Sperner property"* (`https://doi.org/10.1137/0601021`, SIAM J. Algebraic Discrete Methods 1 (1980), no. 2, 168-184) — Background source introducing the Hard Lefschetz / Peck poset framework (distinct from the companion paper).
- **W. P. Thurston**, *"Conway's tiling groups"* (`https://doi.org/10.1080/00029890.1990.11995660`, Amer. Math. Monthly 97 (1990), no. 8, 757-773) — Background source introducing checkerboard Thurston height functions and flip connectivity (distinct from the companion paper).
- **D. Eisenbud and B. Sturmfels**, *"Binomial ideals"* (`https://doi.org/10.1215/S0012-7094-96-08401-X`, Duke Math. J. 84 (1996), no. 1, 1-45) — Background reference for Laurent binomial ideal primary decomposition cited for the residual scheme-theoretic barrier in `DominoLefschetz/BARRIERS.md` (distinct from the companion paper).
- **N. Harman, R. Rosas, C. Troutman III, and C. Wu**, *"Strong sl_2 actions and symmetric chain decompositions"* (`https://arxiv.org/abs/2610.24148`, preprint, October 2026, 36 pp.) — Full text read (arXiv:2610.24148v1); background reference on zero-permitted strong sl_2-actions and symmetric chain decompositions cited in the companion paper (distinct from the companion paper).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Palomar submission is pending; mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline upon submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
