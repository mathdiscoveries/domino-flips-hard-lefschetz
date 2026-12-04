# Rectangular Domino Flip Lattices (Width >= 3): Cover-Supported `sl_2` Obstructions, Dipole Operators, and Width-3 Unimodality

Lean 4 + Mathlib formalization packaged for the Palomar Registry (`DominoLefschetz`, 59 compared theorems covering 10 of 14 main results [12 declarations], all 3 supporting lemmas [4 declarations: Lemmas 18, 21, 22], 26 sub-theorems of Propositions 7, 9, and 13 and Theorem 14, and 17 additional structural theorems including the finite-grid Thurston height-to-ideal bijection [Proposition 19]; 510 verified `#print axioms` declarations in `Verify.lean`, 304 Sanity theorems in `Sanity.lean`; zero `sorry`, zero `native_decide`, standard axioms only).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/domino-flips-hard-lefschetz
- **Repository:** https://github.com/mathdiscoveries/domino-flips-hard-lefschetz
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Scope and Barriers

All 59 compared theorems in `Challenge.lean` (`comparator.json`) are proved unconditionally in pure-kernel Lean 4 + Mathlib (`DominoLefschetz.MainTheorems`, re-exported via `Solution.lean`), with non-vacuity witnesses and affirmative/negative definition tests in `DominoLefschetz/Sanity.lean` and complete `#print axioms` coverage in `DominoLefschetz/Verify.lean`. Residual external-literature and large-scale compute parts of four proved main results of the companion paper (`Prop. 7`, `Prop. 9`, `Prop. 13`, `Thm. 14`) rely on documented Mathlib and kernel-compute barriers in `DominoLefschetz/BARRIERS.md`.

## Prior Work and Antecedents

- **R. G. Donnelly**, *"Finite diamond-colored modular and distributive lattices with applications to combinatorial Lie representation theory"* (`https://arxiv.org/abs/1812.04434`) — Background source introducing the diamond-colored distributive lattice framework (distinct from the companion paper).
- **R. P. Stanley**, *"Weyl groups, the hard Lefschetz theorem, and the Sperner property"* (SIAM J. Algebraic Discrete Methods 1 (1980), no. 2, 168-184) — Background source introducing the Hard Lefschetz / Peck poset framework (distinct from the companion paper).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
