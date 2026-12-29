/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.Defs
public import DominoLefschetz.TheoremA
public import DominoLefschetz.TheoremD
public import DominoLefschetz.MarkovWords
public import DominoLefschetz.InnerCut
public import DominoLefschetz.BeyondBaseline
public import DominoLefschetz.Statements
public import DominoLefschetz.AlgebraicGlue
public import DominoLefschetz.ThurstonBijection
public import DominoLefschetz.SquareRuleGroup
public import DominoLefschetz.GordanCertCore
public import DominoLefschetz.GordanCertData
public import DominoLefschetz.GordanCertShard0
public import DominoLefschetz.GordanCertShard1
public import DominoLefschetz.GordanCertShard2
public import DominoLefschetz.GordanCertShard3
public import DominoLefschetz.GordanCertBridge
public import DominoLefschetz.LocalLaurent
public import DominoLefschetz.FiberSCD
public import DominoLefschetz.MainTheorems
public import DominoLefschetz.DipoleRank
public import DominoLefschetz.ExtendedStatements
public import DominoLefschetz.ExtensionFiber
public import DominoLefschetz.FreeDerivation
public import DominoLefschetz.TransferLinear
public import DominoLefschetz.WordPieces
public import DominoLefschetz.TransferRelations
public import DominoLefschetz.TransferCharacters
public import DominoLefschetz.TransferIdeal
public import DominoLefschetz.TransferExtensions
public import DominoLefschetz.TorsionFormula
public import DominoLefschetz.TorsionCount
public import DominoLefschetz.TorsionValues
public import DominoLefschetz.ExtendedTheorems

/-!
# DominoLefschetz Root Module

Re-exports the full pure-kernel Lean 4 + Mathlib formalization for rectangular domino flip
lattices (`m, n ≥ 3`, `mn` even), together with the statement-layer definitions
(`DominoLefschetz.Statements`), the original finite-algebra module
(`DominoLefschetz.AlgebraicGlue`), the finite-grid Thurston height-to-ideal bijection
(`DominoLefschetz.ThurstonBijection`), the complex square-rule solution group splitting
(`DominoLefschetz.SquareRuleGroup`), the degree-1 local Laurent cone certificates
(`DominoLefschetz.LocalLaurent`, backed by zero-Mathlib sharded Gordan verification modules
`GordanCertCore`, `GordanCertData`, `GordanCertShard0`–`3`), the universal `0 ≤ p ≤ m`
five-slice fiber-model classification (`DominoLefschetz.FiberSCD`), its transport to the extensions
of balanced chains of Markov words (`DominoLefschetz.ExtensionFiber`), invariant ideals of the
transfer algebra (`DominoLefschetz.TransferIdeal`, `DominoLefschetz.TransferExtensions`), torsion
exponents (`DominoLefschetz.TorsionFormula`, `DominoLefschetz.TorsionValues`), the cut of
`L(3, 2k)` at an inner column (`DominoLefschetz.InnerCut`), the ranks of `U_lin²` and `U_naive²` on
`V_4` of `L(4, 4)` (`DominoLefschetz.DipoleRank`), and all 68 compared
theorems (`DominoLefschetz.MainTheorems`, `DominoLefschetz.ExtendedTheorems`) matching
`Challenge.lean`.

Generated and checked by AI systems.
-/
