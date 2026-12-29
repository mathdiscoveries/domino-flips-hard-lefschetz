/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.ExtensionFiber
public import DominoLefschetz.TransferExtensions
public import DominoLefschetz.TorsionValues

set_option autoImplicit false

/-!
# Balanced-Chain Extensions, Invariant Ideals of the Transfer Algebra, and Torsion Exponents

The nine compared theorems whose definitions are in `ExtendedStatements`: Proposition 13 for actual
Markov-word extensions, Theorem 14 for arbitrary invariant ideals of `T(V_1)` and for those of
`T(V_1 ⊕ W_2)` with the finite-dimensional modules `W_2` of the statements, and the torsion exponents
of Proposition 7.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.Statement

/-- Proposition 13 (One-Step Extensions of a Balanced Chain): for every balanced symmetric chain `B = B(m, p)` of Markov words of length `n + 1`, (1) a word `u ∈ B` can be extended by the letter `-2` exactly when it is one of the `p` lowest elements of `B` (centered rank `< -m + p`), and by the letter `2` exactly when it is one of the `p` highest (centered rank `> m - p`); and (2) the map `v ↦ (centered rank of v without its last letter, last letter of v)` is a bijection from the extension fiber `Φ(B)` onto `markovFiberSet m p` that preserves and reflects the componentwise order and carries the centered rank of `v` to `markovFiberRank`. -/
theorem balancedChain_extension_orderIso {n m p : ℕ} {B : Finset (MarkovWord (n + 1))} (hB : IsBalancedChain m p B) : (∀ u ∈ B, ((∃ v : MarkovWord (n + 2), markovInit v = u ∧ markovLast v = -2) ↔ markovCentered u < -(m : ℤ) + (p : ℤ)) ∧ ((∃ v : MarkovWord (n + 2), markovInit v = u ∧ markovLast v = 2) ↔ (m : ℤ) - (p : ℤ) < markovCentered u)) ∧ (∃ f : { v : MarkovWord (n + 2) // InExtensionFiber B v } ≃ { x // x ∈ markovFiberSet m p }, (∀ v, (f v).1 = (markovCentered (markovInit v.1), markovLast v.1)) ∧ (∀ v w, markovLe v.1 w.1 ↔ markovFiberLe (f v).1 (f w).1) ∧
      (∀ v, markovCentered v.1 = markovFiberRank (f v).1)) :=
  ⟨fun _ hu => ⟨ExtensionFiber.appendable_neg_two_iff hB hu, ExtensionFiber.appendable_two_iff hB hu⟩,
    ExtensionFiber.orderIso_exists hB⟩

/-- Proposition 13 (Extension Fibers of Balanced Chains): for every balanced symmetric chain `B = B(m, p)` of Markov words (so `0 ≤ p ≤ m`), the extension fiber `Φ(B)` has symmetric level sizes; it admits a symmetric chain decomposition by chains inside `Φ(B)` iff `p ≤ 3`; it is rank-unimodal iff `p ≤ 3`; and for `p ≥ 4` its level sizes at the centered ranks `-(m - 1)`, `0`, `m - 1` are `4`, `3`, `4`. -/
theorem balancedChain_extension_classification {n m p : ℕ} {B : Finset (MarkovWord (n + 1))} (hB : IsBalancedChain m p B) : (∀ s : ℤ, extensionLevelCard B (-s) = extensionLevelCard B s) ∧ ((∃ S : Finset (Finset (MarkovWord (n + 2))), IsExtensionSCD B S) ↔ p ≤ 3) ∧ (IsExtensionUnimodal B ↔ p ≤ 3) ∧ (4 ≤ p → extensionLevelCard B (-((m : ℤ) - 1)) = 4 ∧ extensionLevelCard B 0 = 3 ∧
      extensionLevelCard B ((m : ℤ) - 1) = 4) :=
  ExtensionFiber.classification hB

/-- Theorem 14(1) (No Quotient with the Target Characters): no `sl_2(ℂ)`-invariant two-sided ideal `I` of the tensor algebra `T(V_1)`, `V_1 = [9] ⊕ [3]`, has a quotient whose characters in degrees `1, 2, 3` are `c_1, c_2, c_3`, and none has a quotient with the characters `h_1, h_2, h_3`. The ideal is arbitrary: it need not be homogeneous, and nothing is assumed about its relations in degree `3` or higher. -/
theorem transfer_no_invariant_ideal (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Empty))) (hI : IsSl2InvariantIdeal (0 : Matrix Empty Empty ℂ) 0 I) : ¬ MatchesThroughThree (fun x : Empty => x.elim) I targetSeriesC ∧
    ¬ MatchesThroughThree (fun x : Empty => x.elim) I targetSeriesH :=
  have hW : IsSl2WeightModule (0 : Matrix Empty Empty ℂ) 0 (fun x : Empty => x.elim) :=
    ⟨Matrix.ext fun i => i.elim, fun i => i.elim, fun i => i.elim⟩
  ⟨TransferIdeal.no_low TransferIdeal.targets.1 hW hI fun x => x.elim,
    TransferIdeal.no_low TransferIdeal.targets.2 hW hI fun x => x.elim⟩

/-- Theorem 14(2) (Scalar and Other Low-Weight Extensions): let `W_2` be a finite-dimensional `sl_2(ℂ)`-module, given in a basis of weight vectors, all of whose weights are at most `1` (in particular every trivial module `[1]^{⊕ m}`). No invariant two-sided ideal of `T(V_1 ⊕ W_2)`, with `W_2` in degree `2`, has a quotient with the characters `c_1, c_2, c_3` or `h_1, h_2, h_3`. No minimality of the generators is assumed. -/
theorem transfer_low_weight_extension_no_go {ι : Type} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ} (hW : IsSl2WeightModule E F wt) (hlow : ∀ x, wt x ≤ 1) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (hI : IsSl2InvariantIdeal E F I) :
    ¬ MatchesThroughThree wt I targetSeriesC ∧ ¬ MatchesThroughThree wt I targetSeriesH :=
  ⟨TransferIdeal.no_low TransferIdeal.targets.1 hW hI hlow,
    TransferIdeal.no_low TransferIdeal.targets.2 hW hI hlow⟩

/-- Theorem 14(2) (Only `[3]` Can Help in Dimension at Most Three): let `W_2` be an `sl_2(ℂ)`-module of dimension at most `3` without a vector of weight `2` in its weight basis (so `W_2` is not `[3]`). No invariant two-sided ideal of `T(V_1 ⊕ W_2)`, with `W_2` in degree `2`, has a quotient with the characters `c_1, c_2, c_3` or `h_1, h_2, h_3`. -/
theorem transfer_small_extension_no_go {ι : Type} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ} (hW : IsSl2WeightModule E F wt) (hcard : Fintype.card ι ≤ 3) (h2 : ∀ x, wt x ≠ 2) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (hI : IsSl2InvariantIdeal E F I) :
    ¬ MatchesThroughThree wt I targetSeriesC ∧ ¬ MatchesThroughThree wt I targetSeriesH :=
  have hlow := TransferIdeal.wt_le_one_of_card_le_three hW hcard h2
  ⟨TransferIdeal.no_low TransferIdeal.targets.1 hW hI hlow,
    TransferIdeal.no_low TransferIdeal.targets.2 hW hI hlow⟩

/-- Theorem 14(2) (Extensions by `[5]` and `[7]`): let `W_2` be a finite-dimensional `sl_2(ℂ)`-module, given in a basis of weight vectors, with all weights at most `6` and as many basis vectors of weight `2` as of weight `4` (in particular `[5]`, `[7]`, and every finite direct sum of copies of `[1]`, `[5]`, `[7]`). No invariant two-sided ideal of `T(V_1 ⊕ W_2)` for which `W_2` is a minimal set of extra generators in degree `2` has a quotient with the characters `c_1, c_2, c_3` or `h_1, h_2, h_3`. -/
theorem transfer_five_seven_extension_no_go {ι : Type} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ} (hW : IsSl2WeightModule E F wt) (h6 : ∀ x, wt x ≤ 6) (h24 : (Finset.univ.filter fun x => wt x = 2).card = (Finset.univ.filter fun x => wt x = 4).card) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (hI : IsSl2InvariantIdeal E F I) (hmin : IsMinimalExtension I) :
    ¬ MatchesThroughThree wt I targetSeriesC ∧ ¬ MatchesThroughThree wt I targetSeriesH :=
  ⟨TransferIdeal.no_five_seven TransferIdeal.targets.1 hW hI h6 h24 hmin,
    TransferIdeal.no_five_seven TransferIdeal.targets.2 hW hI h6 h24 hmin⟩

/-- Theorem 14(2) (Commutative Generation): let `I` be an invariant two-sided ideal of `T(V_1 ⊕ W_2)`, with a finite-dimensional `sl_2(ℂ)`-module `W_2` in degree `2`, that contains all commutators. If `dim W_2 < 48`, then the degree-`2` character of the quotient is neither `c_2` nor `h_2`. So a commutative quotient with one of these characters needs at least `48` added generators. -/
theorem transfer_commutative_extension_bound {ι : Type} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ} (hW : IsSl2WeightModule E F wt) (hcard : Fintype.card ι < 48) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (hI : IsSl2InvariantIdeal E F I) (hcomm : ∀ a b : FreeAlgebra ℂ (Fin 12 ⊕ ι), a * b - b * a ∈ I) :
    ¬ (∀ μ : ℤ, (quotientWeightDim wt I 2 μ : ℤ) = characterWeightDim (targetSeriesC 2) μ) ∧ ¬ (∀ μ : ℤ, (quotientWeightDim wt I 2 μ : ℤ) = characterWeightDim (targetSeriesH 2) μ) :=
  ⟨fun hq => hcard.not_ge (TransferIdeal.comm_bound TransferIdeal.targets.1 hW hI hcomm hq),
    fun hq => hcard.not_ge (TransferIdeal.comm_bound TransferIdeal.targets.2 hW hI hcomm hq)⟩

/-- Proposition 7(1) (Torsion Exponent by Counting): for every finite poset `P`, the kernel of the diamond matrix over `𝔽₂` has dimension `|J(P)| - 1`. With `d = |P| + |Inc(P)|`, the exponent is `t = |J(P)| - 1 - d`, the rational rank is `|E| - d`, the rank over `𝔽₂` is `|E| + 1 - |J(P)|`, and the complex solution group is `(ℂˣ)^d × (ℤ/2ℤ)^t` (`HasSquareRuleRanks`). -/
theorem squareRule_torsion_formula {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] : Module.finrank (ZMod 2) (LinearMap.ker ((squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) + 1 = Fintype.card (LowerIdeal (· ≤ · : P → P → Prop)) ∧ ∃ t rQ r2 : ℕ, Fintype.card P + Fintype.card (IncompPair P) + t + 1 = Fintype.card (LowerIdeal (· ≤ · : P → P → Prop)) ∧ rQ + (Fintype.card P + Fintype.card (IncompPair P)) = Fintype.card (CoverEdge P) ∧ r2 + Fintype.card (LowerIdeal (· ≤ · : P → P → Prop)) = Fintype.card (CoverEdge P) + 1 ∧
      HasSquareRuleRanks P rQ r2 (Fintype.card P + Fintype.card (IncompPair P)) t :=
  ⟨Torsion.finrank_ker_two, Torsion.formula_all⟩

/-- Proposition 7(1) (Torsion Exponents of Small Posets): the ranks over `ℚ` and `𝔽₂`, the torus dimension `d` and the exponent `t` are `(6, 5, 6, 1)` for the three-element antichain (`J(P) = B_3`), `(4, 4, 10, 0)` for `3 × 4`, `(44, 35, 26, 9)` for `4 × 4`, `(46, 38, 32, 8)` for `3 × 6`, `(175, 132, 51, 43)` for `4 × 5`, `(318, 236, 70, 82)` for `3 × 8` and `(736, 548, 92, 188)` for `4 × 6`. -/
theorem squareRule_torsion_values : HasSquareRuleRanks B3Elem 6 5 6 1 ∧ HasDominoRanks 3 4 4 4 10 0 ∧ HasDominoRanks 4 4 44 35 26 9 ∧ HasDominoRanks 3 6 46 38 32 8 ∧ HasDominoRanks 4 5 175 132 51 43 ∧ HasDominoRanks 3 8 318 236 70 82 ∧
    HasDominoRanks 4 6 736 548 92 188 :=
  ⟨Torsion.ranks_B3, Torsion.ranks_3_4, Torsion.ranks_4_4, Torsion.ranks_3_6, Torsion.ranks_4_5,
    Torsion.ranks_3_8, Torsion.ranks_4_6⟩

end DominoLefschetz.Statement
