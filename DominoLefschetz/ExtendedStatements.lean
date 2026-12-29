/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.Statements
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Block

set_option autoImplicit false

/-!
# Definitions for Markov Extensions, Torsion Exponents and Quadratic-Generator Algebras

Term-mode definitions matching section 6d of `Challenge.lean`: balanced symmetric chains of Markov
words and their one-step extensions, the partial order instance on `DominoElem m n`, and
`sl_2`-invariant two-sided ideals of the free algebra on `V_1 ⊕ W_2`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.Statement

/-! ## 6d. Balanced Chains of Markov Words, Torsion Exponents, and Invariant Ideals of `T(V_1 ⊕ W_2)` -/
/-- Centered rank `∑_j w_j` of a Markov word (the grading rank `markovRank w` minus its midpoint `2k - 1`, for `k ≥ 1`). -/
def markovCentered {k : ℕ} (w : MarkovWord k) : ℤ :=
  ∑ j : Fin k, markovLetter (w.1 j)
/-- The word of length `n + 1` obtained from a word of length `n + 2` by deleting its last letter. -/
def markovInit {n : ℕ} (v : MarkovWord (n + 2)) : MarkovWord (n + 1) :=
  ⟨fun j => v.1 j.castSucc, fun j => v.2.1 j.castSucc,
    fun j hj => v.2.2 j.castSucc (Nat.lt_succ_of_lt hj)⟩
/-- Last letter of a nonempty Markov word. -/
def markovLast {n : ℕ} (w : MarkovWord (n + 1)) : ℤ :=
  markovLetter (w.1 (Fin.last n))
/-- Balanced symmetric chain `B(m, p)` of Markov words: `p ≤ m`; `B` is totally ordered; its centered ranks are exactly the integers in `[-m, m]`; the elements of the `p` lowest ranks have last letter `≤ -1`, those of the `p` highest ranks have last letter `≥ 1`, and the `2m + 1 - 2p` elements between them have last letter `0`. -/
def IsBalancedChain {n : ℕ} (m p : ℕ) (B : Finset (MarkovWord (n + 1))) : Prop :=
  p ≤ m ∧
  (∀ u ∈ B, ∀ v ∈ B, markovLe u v ∨ markovLe v u) ∧
  (∀ u ∈ B, -(m : ℤ) ≤ markovCentered u ∧ markovCentered u ≤ (m : ℤ)) ∧
  (∀ r : ℤ, -(m : ℤ) ≤ r → r ≤ (m : ℤ) → ∃ u ∈ B, markovCentered u = r) ∧
  (∀ u ∈ B, (markovCentered u < -(m : ℤ) + (p : ℤ) → markovLast u ≤ -1) ∧
    (-(m : ℤ) + (p : ℤ) ≤ markovCentered u → markovCentered u ≤ (m : ℤ) - (p : ℤ) →
      markovLast u = 0) ∧
    ((m : ℤ) - (p : ℤ) < markovCentered u → 1 ≤ markovLast u))
/-- Membership in the one-step extension fiber `Φ(B)`: words of length `n + 2` whose first `n + 1` letters form a word in `B`. -/
def InExtensionFiber {n : ℕ} (B : Finset (MarkovWord (n + 1))) (v : MarkovWord (n + 2)) : Prop :=
  markovInit v ∈ B
/-- Number of words of centered rank `s` in the extension fiber `Φ(B)`. -/
noncomputable def extensionLevelCard {n : ℕ} (B : Finset (MarkovWord (n + 1))) (s : ℤ) : ℕ :=
  Nat.card { v : MarkovWord (n + 2) // InExtensionFiber B v ∧ markovCentered v = s }
/-- Rank unimodality of the extension fiber `Φ(B)`: its level sizes increase weakly up to some peak and decrease weakly after it. -/
def IsExtensionUnimodal {n : ℕ} (B : Finset (MarkovWord (n + 1))) : Prop :=
  ∃ s₀ : ℤ,
    (∀ a b : ℤ, a ≤ b → b ≤ s₀ → extensionLevelCard B a ≤ extensionLevelCard B b) ∧
    (∀ a b : ℤ, s₀ ≤ a → a ≤ b → extensionLevelCard B b ≤ extensionLevelCard B a)
/-- Symmetric chain inside the extension fiber `Φ(B)`: a nonempty, totally ordered set of words of `Φ(B)` whose centered ranks are exactly the integers of some interval `[-L, L]`. -/
def IsExtensionSymChain {n : ℕ} (B : Finset (MarkovWord (n + 1)))
    (C : Finset (MarkovWord (n + 2))) : Prop :=
  C.Nonempty ∧ (∀ v ∈ C, InExtensionFiber B v) ∧
  (∀ v ∈ C, ∀ w ∈ C, markovLe v w ∨ markovLe w v) ∧
  ∃ L : ℕ,
    (∀ s : ℤ, -(L : ℤ) ≤ s → s ≤ (L : ℤ) → ∃ v ∈ C, markovCentered v = s) ∧
    (∀ v ∈ C, -(L : ℤ) ≤ markovCentered v ∧ markovCentered v ≤ (L : ℤ))
/-- Symmetric chain decomposition of the extension fiber `Φ(B)` into pairwise disjoint symmetric chains inside it. -/
def IsExtensionSCD {n : ℕ} (B : Finset (MarkovWord (n + 1)))
    (S : Finset (Finset (MarkovWord (n + 2)))) : Prop :=
  (∀ C ∈ S, IsExtensionSymChain B C) ∧
  (∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
  (∀ v, InExtensionFiber B v → ∃ C ∈ S, v ∈ C)
/-- Ranks and group structure of the square rule on `J(P)`: the diamond matrix `squareRuleMatrix P` has rank `rQ` over `ℚ` and rank `r2` over `𝔽₂`, the torsion exponent is `t = rQ - r2`, and the complex solution group is isomorphic to `(ℂˣ)^d × (ℤ/2ℤ)^t`. -/
def HasSquareRuleRanks (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (rQ r2 d t : ℕ) : Prop :=
  Module.finrank ℚ
      (LinearMap.range ((squareRuleMatrix P).map (Int.cast : ℤ → ℚ)).mulVecLin) = rQ ∧
  Module.finrank (ZMod 2)
      (LinearMap.range ((squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) = r2 ∧
  r2 + t = rQ ∧
  Nonempty (squareRuleGroup P ≃* (Fin d → ℂˣ) × (Fin t → Multiplicative (ZMod 2)))
/-- The partial order `dominoLe m n` on `DominoElem m n`, bundled from its three laws (proved in `dominoLe_isPartialOrder`). -/
@[reducible] def dominoOrder (m n : ℕ) (h : (∀ x : DominoElem m n, dominoLe m n x x) ∧ (∀ x y z : DominoElem m n, dominoLe m n x y → dominoLe m n y z → dominoLe m n x z) ∧
    (∀ x y : DominoElem m n, dominoLe m n x y → dominoLe m n y x → x = y)) : PartialOrder (DominoElem m n) where
  le := dominoLe m n
  lt x y := dominoLe m n x y ∧ ¬ dominoLe m n y x
  le_refl := h.1
  le_trans := h.2.1
  le_antisymm := h.2.2
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
/-- `HasSquareRuleRanks` for the interior flip-height poset `P_{m, n}` of the `m × n` rectangle, ordered by `dominoLe m n`. -/
def HasDominoRanks (m n rQ r2 d t : ℕ) : Prop :=
  ∃ h, @HasSquareRuleRanks (DominoElem m n) (dominoOrder m n h) _ _ (instDecidableDominoLe m n) rQ r2 d t
/-- Degree of a letter of the alphabet `Fin 12 ⊕ ι`: the basis letters of `V_1` have degree `1`, those of `W_2` degree `2`. -/
def letterDegree {ι : Type} : Fin 12 ⊕ ι → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 2)
/-- Weight of a letter of the alphabet `Fin 12 ⊕ ι`, for the weights `wt` on `W_2`. -/
def letterWeight {ι : Type} (wt : ι → ℤ) : Fin 12 ⊕ ι → ℤ :=
  Sum.elim v1Weight wt
/-- `(E, F)` is a finite-dimensional `sl_2(ℂ)`-module `W_2` written in a basis of weight vectors: `[E, F]` is diagonal with the integer weights `wt`, `E` raises weights by `2` and `F` lowers them by `2`. -/
def IsSl2WeightModule {ι : Type} [Fintype ι] [DecidableEq ι] (E F : Matrix ι ι ℂ)
    (wt : ι → ℤ) : Prop :=
  E * F - F * E = Matrix.diagonal (fun i => (wt i : ℂ)) ∧
  (∀ i j, E i j ≠ 0 → wt i = wt j + 2) ∧ (∀ i j, F i j ≠ 0 → wt i = wt j - 2)
/-- Block-diagonal matrix on `V_1 ⊕ W_2` from an integer matrix on `V_1` and a complex matrix on `W_2`. -/
def letterMatrix {ι : Type} (A : Matrix (Fin 12) (Fin 12) ℤ) (B : Matrix ι ι ℂ) :
    Matrix (Fin 12 ⊕ ι) (Fin 12 ⊕ ι) ℂ :=
  Matrix.fromBlocks (A.map (Int.cast : ℤ → ℂ)) 0 0 B
/-- The derivation `D` of the free algebra with `D a = ∑_b M_{b a} b` on letters, read off as the corner entry of the algebra homomorphism `x ↦ !![x, D x; 0, x]`. -/
noncomputable def freeDerivation {α : Type} [Fintype α] (M : Matrix α α ℂ)
    (x : FreeAlgebra ℂ α) : FreeAlgebra ℂ α :=
  (FreeAlgebra.lift ℂ (fun a : α =>
    (Matrix.of ![![FreeAlgebra.ι ℂ a, ∑ b : α, M b a • FreeAlgebra.ι ℂ b],
      ![0, FreeAlgebra.ι ℂ a]] : Matrix (Fin 2) (Fin 2) (FreeAlgebra ℂ α))) x) 0 1
/-- `sl_2(ℂ)`-invariant two-sided ideal `I` of `T(V_1 ⊕ W_2)`, the free algebra on `Fin 12 ⊕ ι`: a subspace closed under multiplication on both sides and under the derivations extending `E` and `F` (hence under `H = [E, F]`). No homogeneity is assumed, so the homogeneous invariant ideals are a special case. -/
def IsSl2InvariantIdeal {ι : Type} [Fintype ι] (E F : Matrix ι ι ℂ)
    (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) : Prop :=
  (∀ a : FreeAlgebra ℂ (Fin 12 ⊕ ι), ∀ x ∈ I, a * x ∈ I ∧ x * a ∈ I) ∧
  ∀ x ∈ I, freeDerivation (letterMatrix sl2E1 E) x ∈ I ∧
    freeDerivation (letterMatrix sl2F1 F) x ∈ I
/-- The weight-`μ` part of degree `n` of `T(V_1 ⊕ W_2)`: the span of the words of total degree `n` and total weight `μ`. -/
def tensorWeightPiece {ι : Type} (wt : ι → ℤ) (n : ℕ) (μ : ℤ) :
    Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι)) :=
  Submodule.span ℂ { x | ∃ w : List (Fin 12 ⊕ ι), (w.map letterDegree).sum = n ∧
    (w.map (letterWeight wt)).sum = μ ∧ (w.map (FreeAlgebra.ι ℂ)).prod = x }
/-- `W_2` is a minimal set of extra generators in degree `2` for the quotient by `I`: no nonzero combination of the letters of `W_2` is congruent modulo `I` to a combination of products of two letters of `V_1` (that is, `W_2` embeds in `A_2 / A_1^2`). -/
def IsMinimalExtension {ι : Type} [Fintype ι] (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) : Prop :=
  ∀ w : ι → ℂ, ∀ q ∈ Submodule.span ℂ (Set.range fun p : Fin 12 × Fin 12 =>
      (FreeAlgebra.ι ℂ (.inl p.1) * FreeAlgebra.ι ℂ (.inl p.2) : FreeAlgebra ℂ (Fin 12 ⊕ ι))),
    q + ∑ x, w x • FreeAlgebra.ι ℂ (.inr x) ∈ I → w = 0
/-- Dimension of the weight-`μ` part of degree `n` of the quotient `T(V_1 ⊕ W_2) / I`: the dimension of the image of `tensorWeightPiece wt n μ`. -/
noncomputable def quotientWeightDim {ι : Type} (wt : ι → ℤ)
    (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (n : ℕ) (μ : ℤ) : ℕ :=
  Module.finrank ℂ (Submodule.map I.mkQ (tensorWeightPiece wt n μ))
/-- Dimension of the weight-`μ` space of the `sl_2` character `∑_{d < 36} a(d) [d]`, where `[d]` has the weights `-(d - 1), -(d - 3), …, d - 1`. -/
def characterWeightDim (a : ℕ → ℤ) (μ : ℤ) : ℤ :=
  ∑ d ∈ Finset.range 36, if |μ| < (d : ℤ) ∧ ((d : ℤ) + μ) % 2 = 1 then a d else 0
/-- Tables `c_0, c_1, c_2, …`: `c_0 = [1]`, `c_1 = [9] + [3]`, and then the recurrence of `(1 + X) / Q(X)` with coefficient tables `transferQ1` and `transferQ2`, in which every product is `sl2CharMul 36`. This product leaves out the summands `[d]`, `d ≥ 36`, of its two factors. There are none in the degrees `1, 2, 3` compared below, where the tables are the target characters `c_1, c_2, c_3`. -/
def targetSeriesC : ℕ → ℕ → ℤ
  | 0 => fun d => if d = 1 then 1 else 0
  | 1 => transferV1
  | 2 => fun d => sl2CharMul 36 transferQ1 (targetSeriesC 1) d -
      sl2CharMul 36 transferQ2 (targetSeriesC 0) d
  | 3 => fun d => sl2CharMul 36 transferQ1 (targetSeriesC 2) d -
      sl2CharMul 36 transferQ2 (targetSeriesC 1) d + sl2CharMul 36 transferQ1 (targetSeriesC 0) d
  | n + 4 => fun d => sl2CharMul 36 transferQ1 (targetSeriesC (n + 3)) d -
      sl2CharMul 36 transferQ2 (targetSeriesC (n + 2)) d +
      sl2CharMul 36 transferQ1 (targetSeriesC (n + 1)) d - targetSeriesC n d
/-- Tables `h_0, h_1, h_2, …`, given by `h_0 = c_0`, `h_1 = c_1` and `h_n = c_n + h_{n-2}` from the tables `c_n` of `targetSeriesC`. In the degrees `1, 2, 3` compared below they are the target characters `h_1, h_2, h_3`. -/
def targetSeriesH : ℕ → ℕ → ℤ
  | 0 => targetSeriesC 0
  | 1 => targetSeriesC 1
  | n + 2 => fun d => targetSeriesC (n + 2) d + targetSeriesH n d
/-- The quotient `T(V_1 ⊕ W_2) / I` has the characters `s_1, s_2, s_3` in degrees `1, 2, 3`, compared weight by weight. -/
def MatchesThroughThree {ι : Type} (wt : ι → ℤ)
    (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (s : ℕ → ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ μ : ℤ,
    (quotientWeightDim wt I n μ : ℤ) = characterWeightDim (s n) μ

end DominoLefschetz.Statement
