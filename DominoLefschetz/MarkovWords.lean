/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.Defs
public import DominoLefschetz.TheoremA
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Width-3 Markov Words and Half-Column Defect (Propositions E1 & E2)

This module formalizes the width-3 (`3 × 2k`, strictly `k ≥ 2`) structural results from
the companion write-up:
1. **`MarkovWords k`:** The width-3 Markov-word subposet `W_k ⊂ C_3 × C_5^{k-1}`, graded by
   `MarkovWords.rank` (`rk(w) - (2k - 1) = ∑_j w_j`) with vertical anti-automorphism
   `MarkovWords.tau` (`w ↦ -w`, satisfying `rk(τ(w)) = (4k - 2) - rk(w)`).
2. **Proposition E1(2) (`prop_E1_orderIso_markovWords`):**
   Unconditional order isomorphism `OrderIdeal (DominoPoset 3 (2 * k)) ≃o MarkovWords k`
   preserving rank (`prop_E1_rank_eq`) for **every** `k ≥ 2`, together with explicit
   specializations `domino3x4_orderIso_markovWords2` (`3 × 4`, `11` lower ideals) and
   `domino3x6_orderIso_markovWords3` (`3 × 6`, `41` lower ideals) and pure-kernel `decide` checks.
3. **`HalfColumnPoset k` and Proposition E2 (`prop_E2_half_column_defect`):**
   For the half-column extension poset `P^{(2)}_k = P_{3, 2k} ∪ {a_k, b_k} = P_{3, 2k+2} \ {c_k, d_k}`
   of height `4k`, proves unconditionally for **every** `k ≥ 2` that the rank-generating
   polynomial `F_k(X) = ∑_{I ∈ J(P^{(2)}_k)} X^{|I|}` satisfies
   `F_k(X) - X^{4k} F_k(X⁻¹) = X^{2k+1} - X^{2k-1}`
   in `Polynomial ℤ` (`prop_E2_half_column_defect`), in unit evaluation form
   `F_k(q) - q^{4k} F_k(q⁻¹) = q^{2k+1} - q^{2k-1}` over any commutative ring
   (`prop_E2_half_column_defect_units`), and at every rank level
   (`prop_E2_half_column_level_defect`).

Strict scope fence: every board theorem in this module explicitly requires `2 ≤ k` (`2k ≥ 4`,
width `≥ 3`); zero width-2 strip claims (`k = 1`) are made anywhere.
-/

@[expose] public section

namespace DominoLefschetz

open Finset OrderIdeal

/-! ## 1. Width-3 Markov Word Poset `MarkovWords k` -/

/-- Validity predicate for a width-3 Markov word `w : Fin k → ℤ`:
- column `0` takes values in `{-1, 0, 1}` (`C_3`),
- columns `j ≥ 1` take values in `{-2, -1, 0, 1, 2}` (`C_5`), and
- adjacent transitions satisfy `w_{j+1} = -2 → w_j ≤ -1` and `w_{j+1} = 2 → 1 ≤ w_j`. -/
def IsValidMarkovWord {k : ℕ} (w : Fin k → ℤ) : Prop :=
  (∀ j : Fin k, if j.1 = 0 then -1 ≤ w j ∧ w j ≤ 1 else -2 ≤ w j ∧ w j ≤ 2) ∧
  (∀ j : Fin k, (hj : j.1 + 1 < k) →
    (w ⟨j.1 + 1, hj⟩ = -2 → w j ≤ -1) ∧
    (w ⟨j.1 + 1, hj⟩ = 2 → 1 ≤ w j))

instance instDecidableIsValidMarkovWord {k : ℕ} (w : Fin k → ℤ) :
    Decidable (IsValidMarkovWord w) := by
  unfold IsValidMarkovWord
  exact inferInstance

/-- The width-3 Markov-word poset `W_k ⊂ C_3 × C_5^{k-1}` ordered componentwise. -/
@[ext]
structure MarkovWords (k : ℕ) where
  val : Fin k → ℤ
  valid : IsValidMarkovWord val
  deriving DecidableEq

namespace MarkovWords

theorem val_zero_bounds {k : ℕ} (w : MarkovWords k) (j : Fin k) (hj : j.1 = 0) :
    -1 ≤ w.val j ∧ w.val j ≤ 1 := by
  have h := w.valid.1 j
  simpa [hj] using h

theorem val_pos_bounds {k : ℕ} (w : MarkovWords k) (j : Fin k) (hj : 0 < j.1) :
    -2 ≤ w.val j ∧ w.val j ≤ 2 := by
  have h := w.valid.1 j
  have hne : j.1 ≠ 0 := Nat.ne_of_gt hj
  simpa [hne] using h

theorem val_ge_neg_two {k : ℕ} (w : MarkovWords k) (j : Fin k) : -2 ≤ w.val j := by
  by_cases hj : j.1 = 0
  · have h := w.val_zero_bounds j hj; omega
  · have h := w.val_pos_bounds j (Nat.pos_of_ne_zero hj); omega

theorem val_le_two {k : ℕ} (w : MarkovWords k) (j : Fin k) : w.val j ≤ 2 := by
  by_cases hj : j.1 = 0
  · have h := w.val_zero_bounds j hj; omega
  · have h := w.val_pos_bounds j (Nat.pos_of_ne_zero hj); omega

instance instPartialOrder (k : ℕ) : PartialOrder (MarkovWords k) where
  le u v := ∀ j : Fin k, u.val j ≤ v.val j
  le_refl u _ := le_rfl
  le_trans _ _ _ huv hvw j := le_trans (huv j) (hvw j)
  le_antisymm u v huv hvw := MarkovWords.ext (funext fun j => le_antisymm (huv j) (hvw j))

@[simp]
theorem le_def {k : ℕ} {u v : MarkovWords k} :
    u ≤ v ↔ ∀ j : Fin k, u.val j ≤ v.val j := Iff.rfl

instance instDecidableLE (k : ℕ) :
    DecidableRel (· ≤ · : MarkovWords k → MarkovWords k → Prop) :=
  fun u v => inferInstanceAs (Decidable (∀ j : Fin k, u.val j ≤ v.val j))

instance instDecidableLT (k : ℕ) :
    DecidableRel (· < · : MarkovWords k → MarkovWords k → Prop) :=
  fun u v => decidable_of_iff (u ≤ v ∧ ¬ v ≤ u) lt_iff_le_not_ge.symm

/-- Decode `(Fin k → Fin 5)` to `(Fin k → ℤ)` via `t ↦ (t : ℤ) - 2 ∈ {-2, -1, 0, 1, 2}`. -/
def decodeFin5 {k : ℕ} (f : Fin k → Fin 5) : Fin k → ℤ :=
  fun j => (f j : ℤ) - 2

/-- Fast computable `Fintype (MarkovWords k)` (`5^2 = 25` candidates for `k = 2`,
`5^3 = 125` candidates for `k = 3`). -/
instance instFintype (k : ℕ) : Fintype (MarkovWords k) where
  elems := ((Finset.univ : Finset (Fin k → Fin 5)).filter
    (fun f => decide (IsValidMarkovWord (decodeFin5 f)))).attach.map
    ⟨fun s =>
      { val := decodeFin5 s.1
        valid := by
          have hs : decide (IsValidMarkovWord (decodeFin5 s.1)) = true :=
            (Finset.mem_filter.mp s.2).2
          exact of_decide_eq_true hs },
     fun s₁ s₂ h => by
       apply Subtype.ext
       funext j
       have hj := congrFun (congrArg MarkovWords.val h) j
       simp only [decodeFin5] at hj
       exact Fin.ext (by omega)⟩
  complete w := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and]
    refine ⟨⟨fun j => ⟨(w.val j + 2).toNat, by
        have := w.val_ge_neg_two j
        have := w.val_le_two j
        omega⟩, ?_⟩, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ?_⟩
      have heq : (decodeFin5 fun j : Fin k =>
          (⟨(w.val j + 2).toNat, by
            have := w.val_ge_neg_two j; have := w.val_le_two j; omega⟩ : Fin 5)) = w.val := by
        funext j
        simp only [decodeFin5]
        have := w.val_ge_neg_two j
        omega
      rw [heq]
      exact w.valid
    · apply MarkovWords.ext
      funext j
      change ((w.val j + 2).toNat : ℤ) - 2 = w.val j
      have := w.val_ge_neg_two j
      omega

/-- Number of chain elements in column `j` (`w_0 + 1 ∈ {0..2}` for `j = 0`,
`w_j + 2 ∈ {0..4}` for `j ≥ 1`). -/
def sliceCard {k : ℕ} (w : MarkovWords k) (j : Fin k) : ℕ :=
  (w.val j + if j.1 = 0 then 1 else 2).toNat

theorem sliceCard_coe {k : ℕ} (w : MarkovWords k) (j : Fin k) :
    (w.sliceCard j : ℤ) = w.val j + if j.1 = 0 then 1 else 2 := by
  simp only [sliceCard]
  by_cases hj : j.1 = 0
  · have h := w.val_zero_bounds j hj; simp [hj]; omega
  · have h := w.val_pos_bounds j (Nat.pos_of_ne_zero hj); simp [hj]; omega

/-- Grading rank of a Markov word `w ∈ W_k`, equal to `∑_j sliceCard w j`. -/
def rank {k : ℕ} (w : MarkovWords k) : ℕ :=
  ∑ j : Fin k, w.sliceCard j

theorem sum_offset_eq {k : ℕ} (hk : 2 ≤ k) :
    (∑ j : Fin k, (if j.1 = 0 then (1 : ℤ) else 2)) = 2 * (k : ℤ) - 1 := by
  have hcongr : (∑ j : Fin k, (if j.1 = 0 then (1 : ℤ) else 2)) =
      ∑ j : Fin k, ((2 : ℤ) - if j = ⟨0, by omega⟩ then 1 else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
      simp [hjeq]
    · have hjne : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
      simp [hj, hjne]
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
  ring

/-- Centered rank identity `rk(w) - (2k - 1) = ∑_{j=0}^{k-1} w_j` from Proposition E1(2). -/
theorem rank_centered {k : ℕ} (hk : 2 ≤ k) (w : MarkovWords k) :
    (w.rank : ℤ) - (2 * (k : ℤ) - 1) = ∑ j : Fin k, w.val j := by
  have hr : (w.rank : ℤ) = ∑ j : Fin k, (w.sliceCard j : ℤ) := by
    simp [rank]
  rw [hr]
  have hsum : (∑ j : Fin k, (w.sliceCard j : ℤ)) =
      (∑ j : Fin k, w.val j) + ∑ j : Fin k, (if j.1 = 0 then (1 : ℤ) else 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => w.sliceCard_coe j
  rw [hsum, sum_offset_eq hk]
  ring

theorem rank_le_max {k : ℕ} (hk : 2 ≤ k) (w : MarkovWords k) :
    w.rank ≤ 4 * k - 2 := by
  have hle : (w.rank : ℤ) ≤ (4 * (k : ℤ) - 2) := by
    have hc := w.rank_centered hk
    have hsum : (∑ j : Fin k, w.val j) ≤ ∑ j : Fin k, (if j.1 = 0 then (1 : ℤ) else 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j.1 = 0
      · have := (w.val_zero_bounds j hj).2; simp [hj, this]
      · have := (w.val_pos_bounds j (Nat.pos_of_ne_zero hj)).2; simp [hj, this]
    rw [sum_offset_eq hk] at hsum
    linarith
  omega

/-- Vertical reflection anti-automorphism `τ(w) = -w` on `MarkovWords k`. -/
def tau {k : ℕ} (w : MarkovWords k) : MarkovWords k where
  val j := -w.val j
  valid := by
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hj0 : j.1 = 0
      · have := w.val_zero_bounds j hj0; simp [hj0]; omega
      · have := w.val_pos_bounds j (Nat.pos_of_ne_zero hj0); simp [hj0]; omega
    · dsimp only
      obtain ⟨htr1, htr2⟩ := w.valid.2 j hj
      exact ⟨fun h => by have := htr2 (by omega); omega,
             fun h => by have := htr1 (by omega); omega⟩

@[simp]
theorem tau_involutive {k : ℕ} (w : MarkovWords k) : w.tau.tau = w := by
  ext j
  simp [tau]

theorem tau_le_iff {k : ℕ} {u v : MarkovWords k} : u.tau ≤ v.tau ↔ v ≤ u := by
  simp only [le_def, tau]
  exact ⟨fun h j => by have := h j; omega, fun h j => by have := h j; omega⟩

theorem tau_rank {k : ℕ} (hk : 2 ≤ k) (w : MarkovWords k) :
    w.tau.rank = 4 * k - 2 - w.rank := by
  have hc1 := w.rank_centered hk
  have hc2 := w.tau.rank_centered hk
  have hneg : (∑ j : Fin k, w.tau.val j) = -∑ j : Fin k, w.val j := by
    simp [tau, Finset.sum_neg_distrib]
  have hle := w.rank_le_max hk
  omega

end MarkovWords

/-! ### Pure-Kernel `decide` Cardinality Checks on `MarkovWords` and `3 × 6` -/

/-- Pure-kernel check: `|W_2| = 11` (`= |L(3, 4)|`). -/
theorem card_markovWords_2 : Fintype.card (MarkovWords 2) = 11 := by decide

/-- Pure-kernel check: `|W_3| = 41` (`= |L(3, 6)|`). -/
theorem card_markovWords_3 : Fintype.card (MarkovWords 3) = 41 := by decide

/-- Pure-kernel check: `|P_{3, 6}| = 10`. -/
theorem card_dominoPoset_3x6 : Fintype.card (DominoPoset 3 6) = 10 := by decide

/-- Pure-kernel check: `|L(3, 6)| = |J(P_{3, 6})| = 41`. -/
theorem card_orderIdeal_3x6 : Fintype.card (OrderIdeal (DominoPoset 3 6)) = 41 := by decide

/-! ## 2. Proposition E1(2): All-`k ≥ 2` Graded Order Isomorphism `L(3, 2k) ≃o MarkovWords k` -/

section PropE1

theorem even_three_mul_two (k : ℕ) : Even (3 * (2 * k)) := ⟨3 * k, by ring⟩

/-- Every element of `DominoPoset 3 (2 * k)` (`k ≥ 2`) lies at single height layer `0`. -/
theorem domino3_layer_zero {k : ℕ} (_hk : 2 ≤ k) (x : DominoPoset 3 (2 * k)) :
    x.layer = 0 := by
  have hl := x.hlayer
  have hi := x.hi
  have hj := x.hj
  simp only [hMin, hMax, gridParity, evenDown, evenUp, oddUp, oddDown] at hl
  omega

/-- Exact linear closed form for `x.heightLevel` on `DominoPoset 3 (2 * k)` (`k ≥ 2`),
eliminating all `min` and `max` operations. -/
theorem domino3_heightLevel_eq {k : ℕ} (hk : 2 ≤ k) (x : DominoPoset 3 (2 * k)) :
    x.heightLevel = 2 * (x.i : ℤ) - 2 - gridParity (x.i + 1) (x.j + 1) := by
  have hl := domino3_layer_zero hk x
  have hi := x.hi
  have hj := x.hj
  simp only [DominoPoset.heightLevel, hl, hMin, gridParity, evenDown, evenUp]
  omega

/-- Column-chain index `s = ⌊(j + 1) / 2⌋ ∈ Fin k` of `x ∈ P_{3, 2k}`. -/
def chainCol {k : ℕ} (x : DominoPoset 3 (2 * k)) : Fin k :=
  ⟨(x.j + 1) / 2, by have := x.hj; omega⟩

/-- Threshold value `t = H(x) + 2 ∈ {-1, 0, 1, 2}` (`{0, 1}` when `chainCol x = 0`) such that
`x ∈ I ↔ chainThresh x ≤ w(I)_{chainCol x}`. -/
def chainThresh {k : ℕ} (x : DominoPoset 3 (2 * k)) : ℤ :=
  2 * (x.i : ℤ) - gridParity (x.i + 1) (x.j + 1)

theorem chainThresh_bounds {k : ℕ} (x : DominoPoset 3 (2 * k)) :
    if (chainCol x).1 = 0 then 0 ≤ chainThresh x ∧ chainThresh x ≤ 1
    else -1 ≤ chainThresh x ∧ chainThresh x ≤ 2 := by
  have hi := x.hi
  have hj := x.hj
  by_cases hc : (chainCol x).1 = 0
  · simp only [hc, ↓reduceIte]
    simp only [chainCol] at hc
    simp only [chainThresh, gridParity]
    omega
  · simp only [hc, ↓reduceIte]
    simp only [chainThresh, gridParity]
    omega

/-- Exact characterization of the Birkhoff partial order on `DominoPoset 3 (2 * k)` (`k ≥ 2`)
in chain/threshold coordinates `(chainCol, chainThresh)`. -/
theorem domino3_le_iff {k : ℕ} (hk : 2 ≤ k) (x y : DominoPoset 3 (2 * k)) :
    x ≤ y ↔
      ((chainCol x).1 = (chainCol y).1 ∧ chainThresh x ≤ chainThresh y) ∨
      ((chainCol x).1 + 1 = (chainCol y).1 ∧ chainThresh x ≤ 1 ∧ chainThresh y = 2) ∨
      ((chainCol y).1 + 1 = (chainCol x).1 ∧ chainThresh x = -1 ∧ 0 ≤ chainThresh y) := by
  rw [DominoPoset.le_def, domino3_heightLevel_eq hk x, domino3_heightLevel_eq hk y]
  have hxi := x.hi
  have hxj := x.hj
  have hyi := y.hi
  have hyj := y.hj
  simp only [chainCol, chainThresh]
  constructor
  · intro hle
    have hr := (le_max_left _ _).trans hle
    have hc := (le_max_right _ _).trans hle
    clear hle
    simp only [gridParity] at hr hc ⊢
    omega
  · intro hor
    refine max_le ?_ ?_ <;> (simp only [gridParity] at hor ⊢; omega)

/-- Explicit constructors `a_s, b_s, c_s, d_s` of `DominoPoset 3 (2 * k)` (`k ≥ 2`) from
Proposition E1(1). -/
def elemA {k : ℕ} (hk : 2 ≤ k) (s : Fin k) (hs : 0 < s.1) : DominoPoset 3 (2 * k) :=
  DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two k)
    0 (2 * s.1 - 1) (by omega) (by have := s.2; omega)

def elemB {k : ℕ} (hk : 2 ≤ k) (s : Fin k) : DominoPoset 3 (2 * k) :=
  DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two k)
    0 (2 * s.1) (by omega) (by have := s.2; omega)

def elemC {k : ℕ} (hk : 2 ≤ k) (s : Fin k) : DominoPoset 3 (2 * k) :=
  DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two k)
    1 (2 * s.1) (by omega) (by have := s.2; omega)

def elemD {k : ℕ} (hk : 2 ≤ k) (s : Fin k) (hs : 0 < s.1) : DominoPoset 3 (2 * k) :=
  DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two k)
    1 (2 * s.1 - 1) (by omega) (by have := s.2; omega)

@[simp]
theorem chainCol_elemA {k : ℕ} (hk : 2 ≤ k) (s : Fin k) (hs : 0 < s.1) :
    chainCol (elemA hk s hs) = s := by
  ext; simp only [chainCol, elemA, DominoPoset.mkLayer0]; omega

@[simp]
theorem chainCol_elemB {k : ℕ} (hk : 2 ≤ k) (s : Fin k) :
    chainCol (elemB hk s) = s := by
  ext; simp only [chainCol, elemB, DominoPoset.mkLayer0]; omega

@[simp]
theorem chainCol_elemC {k : ℕ} (hk : 2 ≤ k) (s : Fin k) :
    chainCol (elemC hk s) = s := by
  ext; simp only [chainCol, elemC, DominoPoset.mkLayer0]; omega

@[simp]
theorem chainCol_elemD {k : ℕ} (hk : 2 ≤ k) (s : Fin k) (hs : 0 < s.1) :
    chainCol (elemD hk s hs) = s := by
  ext; simp only [chainCol, elemD, DominoPoset.mkLayer0]; omega

@[simp]
theorem chainThresh_elemA {k : ℕ} (hk : 2 ≤ k) (s : Fin k) (hs : 0 < s.1) :
    chainThresh (elemA hk s hs) = -1 := by
  simp only [chainThresh, elemA, DominoPoset.mkLayer0, gridParity]; omega

@[simp]
theorem chainThresh_elemB {k : ℕ} (hk : 2 ≤ k) (s : Fin k) :
    chainThresh (elemB hk s) = 0 := by
  simp only [chainThresh, elemB, DominoPoset.mkLayer0, gridParity]; omega

@[simp]
theorem chainThresh_elemC {k : ℕ} (hk : 2 ≤ k) (s : Fin k) :
    chainThresh (elemC hk s) = 1 := by
  simp only [chainThresh, elemC, DominoPoset.mkLayer0, gridParity]; omega

@[simp]
theorem chainThresh_elemD {k : ℕ} (hk : 2 ≤ k) (s : Fin k) (hs : 0 < s.1) :
    chainThresh (elemD hk s hs) = 2 := by
  simp only [chainThresh, elemD, DominoPoset.mkLayer0, gridParity]; omega

/-- `(chainCol, chainThresh)` is injective on `DominoPoset 3 (2 * k)` (`k ≥ 2`). -/
theorem domino3_ext_chain {k : ℕ} (hk : 2 ≤ k) {x y : DominoPoset 3 (2 * k)}
    (hc : chainCol x = chainCol y) (ht : chainThresh x = chainThresh y) : x = y := by
  have hxi := x.hi; have hxj := x.hj
  have hyi := y.hi; have hyj := y.hj
  have hxl := domino3_layer_zero hk x
  have hyl := domino3_layer_zero hk y
  have hcv : (x.j + 1) / 2 = (y.j + 1) / 2 := congrArg Fin.val hc
  simp only [chainThresh, gridParity] at ht
  exact DominoPoset.ext (by omega) (by omega) (hxl.trans hyl.symm)

theorem domino3_cases_col0 {k : ℕ} (hk : 2 ≤ k) (x : DominoPoset 3 (2 * k))
    (hs0 : (chainCol x).1 = 0) :
    x = elemB hk (chainCol x) ∨ x = elemC hk (chainCol x) := by
  have hb := chainThresh_bounds x
  simp only [hs0, ↓reduceIte] at hb
  rcases (by omega : chainThresh x = 0 ∨ chainThresh x = 1) with ht | ht
  · left; exact domino3_ext_chain hk (chainCol_elemB hk _).symm (ht.trans (chainThresh_elemB hk _).symm)
  · right; exact domino3_ext_chain hk (chainCol_elemC hk _).symm (ht.trans (chainThresh_elemC hk _).symm)

theorem domino3_cases_colPos {k : ℕ} (hk : 2 ≤ k) (x : DominoPoset 3 (2 * k))
    (hs : 0 < (chainCol x).1) :
    x = elemA hk (chainCol x) hs ∨ x = elemB hk (chainCol x) ∨
      x = elemC hk (chainCol x) ∨ x = elemD hk (chainCol x) hs := by
  have hb := chainThresh_bounds x
  have hne : (chainCol x).1 ≠ 0 := Nat.ne_of_gt hs
  simp only [hne, ↓reduceIte] at hb
  rcases (by omega : chainThresh x = -1 ∨ chainThresh x = 0 ∨
      chainThresh x = 1 ∨ chainThresh x = 2) with ht | ht | ht | ht
  · exact Or.inl (domino3_ext_chain hk (chainCol_elemA hk _ hs).symm
      (ht.trans (chainThresh_elemA hk _ hs).symm))
  · exact Or.inr (Or.inl (domino3_ext_chain hk (chainCol_elemB hk _).symm
      (ht.trans (chainThresh_elemB hk _).symm)))
  · exact Or.inr (Or.inr (Or.inl (domino3_ext_chain hk (chainCol_elemC hk _).symm
      (ht.trans (chainThresh_elemC hk _).symm))))
  · exact Or.inr (Or.inr (Or.inr (domino3_ext_chain hk (chainCol_elemD hk _ hs).symm
      (ht.trans (chainThresh_elemD hk _ hs).symm))))

/-- Inverse map `MarkovWords k → OrderIdeal (DominoPoset 3 (2 * k))` (`k ≥ 2`). -/
def markovToIdeal {k : ℕ} (hk : 2 ≤ k) (w : MarkovWords k) :
    OrderIdeal (DominoPoset 3 (2 * k)) where
  carrier := Finset.univ.filter (fun x => chainThresh x ≤ w.val (chainCol x))
  isLower := by
    intro x y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [domino3_le_iff hk] at hxy
    rcases hxy with ⟨hcol, hth⟩ | ⟨hcol, hthx, hthy⟩ | ⟨hcol, hthx, hthy⟩
    · have hceq : chainCol x = chainCol y := Fin.ext hcol
      rw [hceq]
      exact le_trans hth hy
    · have hvy_le := w.val_le_two (chainCol y)
      have hvy_eq : w.val (chainCol y) = 2 := by omega
      have hcx_lt : (chainCol x).1 + 1 < k := by rw [hcol]; exact (chainCol y).2
      have hcy_eq : (⟨(chainCol x).1 + 1, hcx_lt⟩ : Fin k) = chainCol y := Fin.ext hcol
      have htr := (w.valid.2 (chainCol x) hcx_lt).2 (by rw [hcy_eq]; exact hvy_eq)
      omega
    · have hvx_ge := w.val_ge_neg_two (chainCol x)
      have hcy_lt : (chainCol y).1 + 1 < k := by rw [hcol]; exact (chainCol x).2
      have hcx_eq : (⟨(chainCol y).1 + 1, hcy_lt⟩ : Fin k) = chainCol x := Fin.ext hcol
      have htr := (w.valid.2 (chainCol y) hcy_lt).1
      rw [hcx_eq] at htr
      by_contra hlt
      have hvx_eq : w.val (chainCol x) = -2 := by omega
      have hvy_le := htr hvx_eq
      omega

@[simp]
theorem mem_markovToIdeal {k : ℕ} (hk : 2 ≤ k) (w : MarkovWords k)
    (x : DominoPoset 3 (2 * k)) :
    x ∈ markovToIdeal hk w ↔ chainThresh x ≤ w.val (chainCol x) := by
  simp [← mem_carrier, markovToIdeal]

/-- Forward map `OrderIdeal (DominoPoset 3 (2 * k)) → MarkovWords k` (`k ≥ 2`). -/
def idealToMarkovVal {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (DominoPoset 3 (2 * k)))
    (s : Fin k) : ℤ :=
  if hs : 0 < s.1 then
    (if elemA hk s hs ∈ I then 1 else 0) +
    (if elemB hk s ∈ I then 1 else 0) +
    (if elemC hk s ∈ I then 1 else 0) +
    (if elemD hk s hs ∈ I then 1 else 0) - 2
  else
    (if elemB hk s ∈ I then 1 else 0) +
    (if elemC hk s ∈ I then 1 else 0) - 1

theorem ideal_chain_mono {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (DominoPoset 3 (2 * k)))
    (s : Fin k) :
    (elemC hk s ∈ I → elemB hk s ∈ I) ∧
    (∀ hs : 0 < s.1, (elemB hk s ∈ I → elemA hk s hs ∈ I) ∧
      (elemD hk s hs ∈ I → elemC hk s ∈ I)) := by
  refine ⟨fun hc => I.isLower hc ?_, fun hs => ⟨fun hb => I.isLower hb ?_, fun hd => I.isLower hd ?_⟩⟩
  · rw [domino3_le_iff hk]; left; simp
  · rw [domino3_le_iff hk]; left; simp
  · rw [domino3_le_iff hk]; left; simp

theorem idealToMarkov_valid {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (DominoPoset 3 (2 * k))) :
    IsValidMarkovWord (idealToMarkovVal hk I) := by
  refine ⟨fun s => ?_, fun s hs_next => ?_⟩
  · by_cases hs0 : s.1 = 0
    · simp only [hs0, ↓reduceIte, idealToMarkovVal]
      split_ifs <;> omega
    · have hpos : 0 < s.1 := Nat.pos_of_ne_zero hs0
      simp only [hs0, ↓reduceIte, idealToMarkovVal, hpos, dite_true]
      split_ifs <;> omega
  · have hs1_pos : 0 < (⟨s.1 + 1, hs_next⟩ : Fin k).1 := Nat.succ_pos s.1
    obtain ⟨hCB1, hBA1_fn⟩ := ideal_chain_mono hk I ⟨s.1 + 1, hs_next⟩
    obtain ⟨hBA1, hDC1⟩ := hBA1_fn hs1_pos
    obtain ⟨hCB0, hBA0_fn⟩ := ideal_chain_mono hk I s
    constructor
    · intro hneg2
      have ha_not : elemA hk ⟨s.1 + 1, hs_next⟩ hs1_pos ∉ I := by
        intro ha
        simp only [idealToMarkovVal, hs1_pos, dite_true, ha, ↓reduceIte] at hneg2
        split_ifs at hneg2 <;> omega
      have hb_le_a : elemA hk ⟨s.1 + 1, hs_next⟩ hs1_pos ≤ elemB hk s := by
        rw [domino3_le_iff hk]; right; right; simp
      have hb_not : elemB hk s ∉ I := fun hb => ha_not (I.isLower hb hb_le_a)
      have hc_not : elemC hk s ∉ I := fun hc => hb_not (hCB0 hc)
      by_cases hs0 : s.1 = 0
      · have hnotpos : ¬ 0 < s.1 := by omega
        simp only [idealToMarkovVal, hnotpos, dite_false, hb_not, hc_not, ↓reduceIte]
        omega
      · have hpos : 0 < s.1 := Nat.pos_of_ne_zero hs0
        have hd_not : elemD hk s hpos ∉ I := fun hd => hc_not ((hBA0_fn hpos).2 hd)
        simp only [idealToMarkovVal, hpos, dite_true, hb_not, hc_not, hd_not, ↓reduceIte]
        split_ifs <;> omega
    · intro hpos2
      have hd_in : elemD hk ⟨s.1 + 1, hs_next⟩ hs1_pos ∈ I := by
        by_contra hd_not
        simp only [idealToMarkovVal, hs1_pos, dite_true, hd_not, ↓reduceIte] at hpos2
        split_ifs at hpos2 <;> omega
      have hc_le_d : elemC hk s ≤ elemD hk ⟨s.1 + 1, hs_next⟩ hs1_pos := by
        rw [domino3_le_iff hk]; right; left; simp
      have hc_in : elemC hk s ∈ I := I.isLower hd_in hc_le_d
      have hb_in : elemB hk s ∈ I := hCB0 hc_in
      by_cases hs0 : s.1 = 0
      · have hnotpos : ¬ 0 < s.1 := by omega
        simp only [idealToMarkovVal, hnotpos, dite_false, hb_in, hc_in, ↓reduceIte]
        omega
      · have hpos : 0 < s.1 := Nat.pos_of_ne_zero hs0
        have ha_in : elemA hk s hpos ∈ I := (hBA0_fn hpos).1 hb_in
        simp only [idealToMarkovVal, hpos, dite_true, ha_in, hb_in, hc_in, ↓reduceIte]
        split_ifs <;> omega

/-- Forward map `OrderIdeal (DominoPoset 3 (2 * k)) → MarkovWords k` (`k ≥ 2`). -/
def idealToMarkov {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (DominoPoset 3 (2 * k))) :
    MarkovWords k where
  val := idealToMarkovVal hk I
  valid := idealToMarkov_valid hk I

theorem mem_iff_chainThresh_le_idealToMarkov {k : ℕ} (hk : 2 ≤ k)
    (I : OrderIdeal (DominoPoset 3 (2 * k))) (x : DominoPoset 3 (2 * k)) :
    x ∈ I ↔ chainThresh x ≤ (idealToMarkov hk I).val (chainCol x) := by
  obtain ⟨hCB, hBA_fn⟩ := ideal_chain_mono hk I (chainCol x)
  by_cases hs : 0 < (chainCol x).1
  · obtain ⟨hBA, hDC⟩ := hBA_fn hs
    rcases domino3_cases_colPos hk x hs with hx | hx | hx | hx
    · have hth : chainThresh x = -1 := by rw [hx, chainThresh_elemA]
      conv_lhs => rw [hx]
      rw [hth]
      simp only [idealToMarkov, idealToMarkovVal, hs, dite_true]
      by_cases ha : elemA hk (chainCol x) hs ∈ I <;>
        by_cases hb : elemB hk (chainCol x) ∈ I <;>
        by_cases hc : elemC hk (chainCol x) ∈ I <;>
        by_cases hd : elemD hk (chainCol x) hs ∈ I
      all_goals simp only [ha, hb, hc, hd, ↓reduceIte]
      all_goals first | omega | tauto
    · have hth : chainThresh x = 0 := by rw [hx, chainThresh_elemB]
      conv_lhs => rw [hx]
      rw [hth]
      simp only [idealToMarkov, idealToMarkovVal, hs, dite_true]
      by_cases ha : elemA hk (chainCol x) hs ∈ I <;>
        by_cases hb : elemB hk (chainCol x) ∈ I <;>
        by_cases hc : elemC hk (chainCol x) ∈ I <;>
        by_cases hd : elemD hk (chainCol x) hs ∈ I
      all_goals simp only [ha, hb, hc, hd, ↓reduceIte]
      all_goals first | omega | tauto
    · have hth : chainThresh x = 1 := by rw [hx, chainThresh_elemC]
      conv_lhs => rw [hx]
      rw [hth]
      simp only [idealToMarkov, idealToMarkovVal, hs, dite_true]
      by_cases ha : elemA hk (chainCol x) hs ∈ I <;>
        by_cases hb : elemB hk (chainCol x) ∈ I <;>
        by_cases hc : elemC hk (chainCol x) ∈ I <;>
        by_cases hd : elemD hk (chainCol x) hs ∈ I
      all_goals simp only [ha, hb, hc, hd, ↓reduceIte]
      all_goals first | omega | tauto
    · have hth : chainThresh x = 2 := by rw [hx, chainThresh_elemD]
      conv_lhs => rw [hx]
      rw [hth]
      simp only [idealToMarkov, idealToMarkovVal, hs, dite_true]
      by_cases ha : elemA hk (chainCol x) hs ∈ I <;>
        by_cases hb : elemB hk (chainCol x) ∈ I <;>
        by_cases hc : elemC hk (chainCol x) ∈ I <;>
        by_cases hd : elemD hk (chainCol x) hs ∈ I
      all_goals simp only [ha, hb, hc, hd, ↓reduceIte]
      all_goals first | omega | tauto
  · have hs0 : (chainCol x).1 = 0 := by omega
    rcases domino3_cases_col0 hk x hs0 with hx | hx
    · have hth : chainThresh x = 0 := by rw [hx, chainThresh_elemB]
      conv_lhs => rw [hx]
      rw [hth]
      simp only [idealToMarkov, idealToMarkovVal, hs, dite_false]
      by_cases hb : elemB hk (chainCol x) ∈ I <;>
        by_cases hc : elemC hk (chainCol x) ∈ I
      all_goals simp only [hb, hc, ↓reduceIte]
      all_goals first | omega | tauto
    · have hth : chainThresh x = 1 := by rw [hx, chainThresh_elemC]
      conv_lhs => rw [hx]
      rw [hth]
      simp only [idealToMarkov, idealToMarkovVal, hs, dite_false]
      by_cases hb : elemB hk (chainCol x) ∈ I <;>
        by_cases hc : elemC hk (chainCol x) ∈ I
      all_goals simp only [hb, hc, ↓reduceIte]
      all_goals first | omega | tauto

/-- **Proposition E1(2) (`prop_E1_orderIso_markovWords`):**
Canonical order isomorphism `OrderIdeal (DominoPoset 3 (2 * k)) ≃o MarkovWords k`
for EVERY `k ≥ 2`. -/
def prop_E1_orderIso_markovWords {k : ℕ} (hk : 2 ≤ k) :
    OrderIdeal (DominoPoset 3 (2 * k)) ≃o MarkovWords k where
  toFun := idealToMarkov hk
  invFun := markovToIdeal hk
  left_inv I := by
    apply OrderIdeal.ext_mem
    intro x
    rw [mem_markovToIdeal, ← mem_iff_chainThresh_le_idealToMarkov]
  right_inv w := by
    ext s
    by_cases hs : 0 < s.1
    · have hb := w.val_pos_bounds s hs
      simp only [idealToMarkov, idealToMarkovVal, hs, dite_true, mem_markovToIdeal,
        chainCol_elemA, chainThresh_elemA, chainCol_elemB, chainThresh_elemB,
        chainCol_elemC, chainThresh_elemC, chainCol_elemD, chainThresh_elemD]
      split_ifs <;> omega
    · have hs0 : s.1 = 0 := by omega
      have hb := w.val_zero_bounds s hs0
      simp only [idealToMarkov, idealToMarkovVal, hs, dite_false, mem_markovToIdeal,
        chainCol_elemB, chainThresh_elemB, chainCol_elemC, chainThresh_elemC]
      split_ifs <;> omega
  map_rel_iff' {I J} := by
    constructor
    · intro h x hxI
      have hx := (mem_iff_chainThresh_le_idealToMarkov hk I x).mp hxI
      exact (mem_iff_chainThresh_le_idealToMarkov hk J x).mpr (le_trans hx (h (chainCol x)))
    · intro hIJ s
      change (idealToMarkov hk I).val s ≤ (idealToMarkov hk J).val s
      by_cases hs : 0 < s.1
      · simp only [idealToMarkov, idealToMarkovVal, hs, dite_true]
        have ha : (if elemA hk s hs ∈ I then (1 : ℤ) else 0) ≤
            if elemA hk s hs ∈ J then 1 else 0 := by
          split_ifs with h1 h2 <;> first | omega | exact absurd (hIJ h1) h2
        have hb : (if elemB hk s ∈ I then (1 : ℤ) else 0) ≤
            if elemB hk s ∈ J then 1 else 0 := by
          split_ifs with h1 h2 <;> first | omega | exact absurd (hIJ h1) h2
        have hc : (if elemC hk s ∈ I then (1 : ℤ) else 0) ≤
            if elemC hk s ∈ J then 1 else 0 := by
          split_ifs with h1 h2 <;> first | omega | exact absurd (hIJ h1) h2
        have hd : (if elemD hk s hs ∈ I then (1 : ℤ) else 0) ≤
            if elemD hk s hs ∈ J then 1 else 0 := by
          split_ifs with h1 h2 <;> first | omega | exact absurd (hIJ h1) h2
        omega
      · simp only [idealToMarkov, idealToMarkovVal, hs, dite_false]
        have hb : (if elemB hk s ∈ I then (1 : ℤ) else 0) ≤
            if elemB hk s ∈ J then 1 else 0 := by
          split_ifs with h1 h2 <;> first | omega | exact absurd (hIJ h1) h2
        have hc : (if elemC hk s ∈ I then (1 : ℤ) else 0) ≤
            if elemC hk s ∈ J then 1 else 0 := by
          split_ifs with h1 h2 <;> first | omega | exact absurd (hIJ h1) h2
        omega

@[simp]
theorem prop_E1_orderIso_markovWords_apply {k : ℕ} (hk : 2 ≤ k)
    (I : OrderIdeal (DominoPoset 3 (2 * k))) :
    prop_E1_orderIso_markovWords hk I = idealToMarkov hk I := rfl

/-- Fiber of `markovToIdeal hk w` over column `s : Fin k` has cardinality `w.sliceCard s`. -/
theorem card_markovToIdeal_fiber {k : ℕ} (hk : 2 ≤ k) (w : MarkovWords k) (s : Fin k) :
    ((markovToIdeal hk w).carrier.filter (fun x => chainCol x = s)).card = w.sliceCard s := by
  by_cases hs : 0 < s.1
  · have hb := w.val_pos_bounds s hs
    have hAB : elemA hk s hs ≠ elemB hk s := fun h => by
      have := congrArg chainThresh h; simp at this
    have hAC : elemA hk s hs ≠ elemC hk s := fun h => by
      have := congrArg chainThresh h; simp at this
    have hAD : elemA hk s hs ≠ elemD hk s hs := fun h => by
      have := congrArg chainThresh h; simp at this
    have hBC : elemB hk s ≠ elemC hk s := fun h => by
      have := congrArg chainThresh h; simp at this
    have hBD : elemB hk s ≠ elemD hk s hs := fun h => by
      have := congrArg chainThresh h; simp at this
    have hCD : elemC hk s ≠ elemD hk s hs := fun h => by
      have := congrArg chainThresh h; simp at this
    have hsub : ((markovToIdeal hk w).carrier.filter (fun x => chainCol x = s)) =
        ({elemA hk s hs, elemB hk s, elemC hk s, elemD hk s hs} : Finset _).filter
          (fun x => chainThresh x ≤ w.val s) := by
      ext x
      simp only [markovToIdeal, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hth, rfl⟩
        rcases domino3_cases_colPos hk x hs with hx | hx | hx | hx
        · exact ⟨Or.inl hx, hth⟩
        · exact ⟨Or.inr (Or.inl hx), hth⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hx)), hth⟩
        · exact ⟨Or.inr (Or.inr (Or.inr hx)), hth⟩
      · rintro ⟨rfl | rfl | rfl | rfl, hth⟩ <;> simp at hth ⊢ <;> exact hth
    rw [hsub]
    have hne0 : s.1 ≠ 0 := Nat.ne_of_gt hs
    rcases (by omega : w.val s = -2 ∨ w.val s = -1 ∨ w.val s = 0 ∨
        w.val s = 1 ∨ w.val s = 2) with hv | hv | hv | hv | hv <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hv, MarkovWords.sliceCard, hne0,
        hAB, hAC, hAD, hBC, hBD, hCD]
  · have hs0 : s.1 = 0 := by omega
    have hb := w.val_zero_bounds s hs0
    have hBC : elemB hk s ≠ elemC hk s := fun h => by
      have := congrArg chainThresh h; simp at this
    have hsub : ((markovToIdeal hk w).carrier.filter (fun x => chainCol x = s)) =
        ({elemB hk s, elemC hk s} : Finset _).filter (fun x => chainThresh x ≤ w.val s) := by
      ext x
      simp only [markovToIdeal, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hth, rfl⟩
        rcases domino3_cases_col0 hk x hs0 with hx | hx
        · exact ⟨Or.inl hx, hth⟩
        · exact ⟨Or.inr hx, hth⟩
      · rintro ⟨rfl | rfl, hth⟩ <;> simp at hth ⊢ <;> exact hth
    rw [hsub]
    rcases (by omega : w.val s = -1 ∨ w.val s = 0 ∨ w.val s = 1) with hv | hv | hv <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hv, MarkovWords.sliceCard, hs0, hBC]

theorem card_markovToIdeal {k : ℕ} (hk : 2 ≤ k) (w : MarkovWords k) :
    (markovToIdeal hk w).card = w.rank := by
  change (markovToIdeal hk w).carrier.card = ∑ s : Fin k, w.sliceCard s
  rw [Finset.card_eq_sum_card_fiberwise (f := chainCol)
    (fun x _ => Finset.mem_univ (chainCol x))]
  exact Finset.sum_congr rfl fun s _ => card_markovToIdeal_fiber hk w s

/-- **Proposition E1(2) Rank Preservation (`prop_E1_rank_eq`):**
For every `k ≥ 2` and every `I : OrderIdeal (DominoPoset 3 (2 * k))`,
`(prop_E1_orderIso_markovWords hk I).rank = I.card`. -/
theorem prop_E1_rank_eq {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (DominoPoset 3 (2 * k))) :
    (prop_E1_orderIso_markovWords hk I).rank = I.card := by
  have h := card_markovToIdeal hk (prop_E1_orderIso_markovWords hk I)
  have hinv : markovToIdeal hk (prop_E1_orderIso_markovWords hk I) = I :=
    (prop_E1_orderIso_markovWords hk).left_inv I
  rw [hinv] at h
  exact h.symm

/-- Explicit `3 × 4` (`k = 2`) specialization of Proposition E1(2):
`OrderIdeal (DominoPoset 3 4) ≃o MarkovWords 2`. -/
def domino3x4_orderIso_markovWords2 :
    OrderIdeal (DominoPoset 3 4) ≃o MarkovWords 2 :=
  prop_E1_orderIso_markovWords (k := 2) (by decide)

/-- Explicit `3 × 6` (`k = 3`) specialization of Proposition E1(2):
`OrderIdeal (DominoPoset 3 6) ≃o MarkovWords 3`. -/
def domino3x6_orderIso_markovWords3 :
    OrderIdeal (DominoPoset 3 6) ≃o MarkovWords 3 :=
  prop_E1_orderIso_markovWords (k := 3) (by decide)

end PropE1

/-! ## 3. Half-Column Poset `P^{(2)}_k` and Proposition E2 (`prop_E2_half_column_defect`) -/

section PropE2

/-- The half-column extension poset `P^{(2)}_k = P_{3, 2k} ∪ {a_k, b_k} = P_{3, 2k+2} \ {c_k, d_k}`,
realized as the induced subposet of `DominoPoset 3 (2 * (k + 1))` excluding `c_k = (1, 2k, 0)`
and `d_k = (1, 2k - 1, 0)`. -/
abbrev HalfColumnPoset (k : ℕ) : Type :=
  {x : DominoPoset 3 (2 * (k + 1)) // x.i = 0 ∨ x.j + 1 < 2 * k}

/-- Pure-kernel check: `|P^{(2)}_2| = 8`. -/
theorem card_halfColumnPoset_2 : Fintype.card (HalfColumnPoset 2) = 8 := by decide

/-- Pure-kernel check: `|J(P^{(2)}_2)| = 26` (rank sizes `[1, 2, 3, 4, 5, 5, 3, 2, 1]`). -/
theorem card_orderIdeal_halfColumn_2 :
    Fintype.card (OrderIdeal (HalfColumnPoset 2)) = 26 := by decide

theorem halfColumn_mem_iff_col_or_thresh {k : ℕ} (hk : 2 ≤ k)
    (x : DominoPoset 3 (2 * (k + 1))) :
    (x.i = 0 ∨ x.j + 1 < 2 * k) ↔
      ((chainCol x).1 < k ∨ chainThresh x ≤ 0) := by
  have hxi := x.hi
  have hxj := x.hj
  have _ := hk
  simp only [chainCol, chainThresh, gridParity]
  omega

/-- `HalfColumnPoset k` is downward-closed inside `DominoPoset 3 (2 * (k + 1))`. -/
theorem halfColumn_downClosed {k : ℕ} (hk : 2 ≤ k)
    {x y : DominoPoset 3 (2 * (k + 1))} (hxy : x ≤ y)
    (hy : y.i = 0 ∨ y.j + 1 < 2 * k) :
    x.i = 0 ∨ x.j + 1 < 2 * k := by
  have hk1 : 2 ≤ k + 1 := by omega
  rw [halfColumn_mem_iff_col_or_thresh hk] at hy ⊢
  rw [domino3_le_iff hk1] at hxy
  have hcy := (chainCol y).2
  rcases hxy with ⟨hcol, hth⟩ | ⟨hcol, _, _⟩ | ⟨_, hthx, _⟩ <;> omega

/-- Embedding of `OrderIdeal (HalfColumnPoset k)` into `OrderIdeal (DominoPoset 3 (2 * (k + 1)))`. -/
def embedHalfIdeal {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (HalfColumnPoset k)) :
    OrderIdeal (DominoPoset 3 (2 * (k + 1))) where
  carrier := I.carrier.map ⟨Subtype.val, Subtype.val_injective⟩
  isLower := by
    intro x y hy hxy
    rcases Finset.mem_map.mp hy with ⟨y', hy'I, rfl⟩
    have hx_mem : x.i = 0 ∨ x.j + 1 < 2 * k := halfColumn_downClosed hk hxy y'.2
    exact Finset.mem_map.mpr ⟨⟨x, hx_mem⟩, I.isLower hy'I hxy, rfl⟩

theorem card_embedHalfIdeal {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (HalfColumnPoset k)) :
    (embedHalfIdeal hk I).card = I.card :=
  Finset.card_map _

/-- Order isomorphism `OrderIdeal (HalfColumnPoset k) ≃o {w : MarkovWords (k + 1) // w_k ≤ 0}`
preserving cardinality (`I.card = w.1.rank`) for all `k ≥ 2`. -/
def halfColumn_orderIso_markov {k : ℕ} (hk : 2 ≤ k) :
    OrderIdeal (HalfColumnPoset k) ≃o
      {w : MarkovWords (k + 1) // w.val ⟨k, Nat.lt_succ_self k⟩ ≤ 0} where
  toFun I :=
    ⟨prop_E1_orderIso_markovWords (by omega) (embedHalfIdeal hk I), by
      have hk1 : 2 ≤ k + 1 := by omega
      have hc_not : elemC hk1 ⟨k, Nat.lt_succ_self k⟩ ∉ embedHalfIdeal hk I := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨z, _, hz⟩
        have hprop := z.2
        simp only [Function.Embedding.coeFn_mk] at hz
        rw [hz] at hprop
        simp only [elemC, DominoPoset.mkLayer0] at hprop
        omega
      have hc_th := (mem_iff_chainThresh_le_idealToMarkov hk1 (embedHalfIdeal hk I)
        (elemC hk1 ⟨k, Nat.lt_succ_self k⟩)).not.mp hc_not
      simp only [chainCol_elemC, chainThresh_elemC,
        prop_E1_orderIso_markovWords_apply] at hc_th ⊢
      omega⟩
  invFun w :=
    { carrier := Finset.univ.filter (fun z : HalfColumnPoset k =>
        z.1 ∈ markovToIdeal (by omega) w.1)
      isLower := by
        intro x y hy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact (markovToIdeal (by omega) w.1).isLower hy hxy }
  left_inv I := by
    apply OrderIdeal.ext_mem
    intro z
    have hk1 : 2 ≤ k + 1 := by omega
    simp only [← mem_carrier, Finset.mem_filter, Finset.mem_univ, true_and]
    have hinv : markovToIdeal hk1 (prop_E1_orderIso_markovWords hk1 (embedHalfIdeal hk I)) =
        embedHalfIdeal hk I :=
      (prop_E1_orderIso_markovWords hk1).left_inv _
    rw [hinv]
    simp only [embedHalfIdeal, Finset.mem_map]
    exact ⟨fun ⟨z', hz', heq⟩ => Subtype.val_injective heq ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
  right_inv w := by
    apply Subtype.ext
    have hk1 : 2 ≤ k + 1 := by omega
    suffices embedHalfIdeal hk
        { carrier := Finset.univ.filter (fun z : HalfColumnPoset k =>
            z.1 ∈ markovToIdeal hk1 w.1)
          isLower := fun _ _ hy hxy => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact (markovToIdeal hk1 w.1).isLower hy hxy } = markovToIdeal hk1 w.1 by
      change prop_E1_orderIso_markovWords hk1 _ = w.1
      rw [this]
      exact (prop_E1_orderIso_markovWords hk1).right_inv w.1
    apply OrderIdeal.ext_mem
    intro x
    simp only [← mem_carrier, embedHalfIdeal, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx
      have hx_half : x.i = 0 ∨ x.j + 1 < 2 * k := by
        rw [halfColumn_mem_iff_col_or_thresh hk]
        by_cases hck : (chainCol x).1 < k
        · exact Or.inl hck
        · right
          have hceq : chainCol x = ⟨k, Nat.lt_succ_self k⟩ := by
            ext; have := (chainCol x).2; simp; omega
          have hth := (mem_markovToIdeal hk1 w.1 x).mp hx
          rw [hceq] at hth
          exact le_trans hth w.2
      exact ⟨⟨x, hx_half⟩, hx, rfl⟩
  map_rel_iff' {I J} := by
    have hk1 : 2 ≤ k + 1 := by omega
    change prop_E1_orderIso_markovWords hk1 (embedHalfIdeal hk I) ≤
      prop_E1_orderIso_markovWords hk1 (embedHalfIdeal hk J) ↔ I ≤ J
    rw [(prop_E1_orderIso_markovWords hk1).map_rel_iff,
      OrderIdeal.le_iff_subset, OrderIdeal.le_iff_subset]
    simp only [embedHalfIdeal, Finset.map_subset_map]

@[simp]
theorem halfColumn_orderIso_markov_coe {k : ℕ} (hk : 2 ≤ k)
    (I : OrderIdeal (HalfColumnPoset k)) :
    (halfColumn_orderIso_markov hk I).1 =
      prop_E1_orderIso_markovWords (by omega) (embedHalfIdeal hk I) := rfl

theorem halfColumn_rank_eq {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (HalfColumnPoset k)) :
    (halfColumn_orderIso_markov hk I).1.rank = I.card := by
  rw [halfColumn_orderIso_markov_coe, prop_E1_rank_eq, card_embedHalfIdeal hk]

/-- Prefix truncation `MarkovWords (m + 1) → MarkovWords m` (`m ≥ 2`). -/
def initWord {m : ℕ} (w : MarkovWords (m + 1)) : MarkovWords m where
  val j := w.val ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  valid := ⟨fun j => w.valid.1 ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
    fun j hj => w.valid.2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩ (Nat.lt_succ_of_lt hj)⟩

theorem rank_eq_initWord_add_last {m : ℕ} (hm : 2 ≤ m) (w : MarkovWords (m + 1)) :
    w.rank = (initWord w).rank + (w.val ⟨m, Nat.lt_succ_self m⟩ + 2).toNat := by
  unfold MarkovWords.rank
  rw [Fin.sum_univ_castSucc]
  congr 1
  have hlast : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext rfl
  rw [hlast]
  simp only [MarkovWords.sliceCard]
  have hne : m ≠ 0 := by omega
  simp [hne]

/-- Append a last letter `t ∈ {-2, -1, 0, 1, 2}` to `u : MarkovWords m` (`m ≥ 2`). -/
def snocWord {m : ℕ} (hm : 2 ≤ m) (u : MarkovWords m) (t : ℤ)
    (hb : -2 ≤ t ∧ t ≤ 2)
    (htr : (t = -2 → u.val ⟨m - 1, by omega⟩ ≤ -1) ∧
           (t = 2 → 1 ≤ u.val ⟨m - 1, by omega⟩)) :
    MarkovWords (m + 1) where
  val j := if hj : j.1 < m then u.val ⟨j.1, hj⟩ else t
  valid := by
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hjm : j.1 < m
      · simp only [hjm, dite_true]
        exact u.valid.1 ⟨j.1, hjm⟩
      · have hj_eq : j.1 = m := by omega
        have hne0 : j.1 ≠ 0 := by omega
        simp only [hjm, dite_false, hne0, ↓reduceIte]
        exact hb
    · by_cases hjm : j.1 + 1 < m
      · have hj_lt : j.1 < m := by omega
        simp only [hjm, hj_lt, dite_true]
        exact u.valid.2 ⟨j.1, hj_lt⟩ hjm
      · have hj_eq : j.1 = m - 1 := by omega
        have hj_lt : j.1 < m := by omega
        have hnot : ¬ j.1 + 1 < m := hjm
        simp only [hnot, dite_false, hj_lt, dite_true]
        have hfin : (⟨j.1, hj_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hj_eq
        rw [hfin]
        exact htr

theorem initWord_snocWord {m : ℕ} (hm : 2 ≤ m) (u : MarkovWords m) (t : ℤ)
    (hb : -2 ≤ t ∧ t ≤ 2)
    (htr : (t = -2 → u.val ⟨m - 1, by omega⟩ ≤ -1) ∧
           (t = 2 → 1 ≤ u.val ⟨m - 1, by omega⟩)) :
    initWord (snocWord hm u t hb htr) = u := by
  ext j
  simp [initWord, snocWord]

theorem last_snocWord {m : ℕ} (hm : 2 ≤ m) (u : MarkovWords m) (t : ℤ)
    (hb : -2 ≤ t ∧ t ≤ 2)
    (htr : (t = -2 → u.val ⟨m - 1, by omega⟩ ≤ -1) ∧
           (t = 2 → 1 ≤ u.val ⟨m - 1, by omega⟩)) :
    (snocWord hm u t hb htr).val ⟨m, Nat.lt_succ_self m⟩ = t := by
  simp [snocWord]

theorem snocWord_initWord {m : ℕ} (hm : 2 ≤ m) (w : MarkovWords (m + 1)) :
    snocWord hm (initWord w) (w.val ⟨m, Nat.lt_succ_self m⟩)
      (w.val_pos_bounds ⟨m, Nat.lt_succ_self m⟩ (by simp; omega))
      (by
        have htr := w.valid.2 ⟨m - 1, by omega⟩ (by simp; omega)
        have hfin : (⟨m - 1 + 1, (by omega : m - 1 + 1 < m + 1)⟩ : Fin (m + 1)) =
            ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp; omega)
        rw [hfin] at htr
        exact htr) = w := by
  ext j
  simp only [snocWord, initWord]
  by_cases hjm : j.1 < m
  · simp [hjm]
  · simp only [hjm, dite_false]
    have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := j.2; simp; omega)
    rw [hjeq]

theorem card_halfColumnIdeal_le {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (HalfColumnPoset k)) :
    I.card ≤ 4 * k := by
  rw [← halfColumn_rank_eq hk]
  have hw := (halfColumn_orderIso_markov hk I).2
  have hr := rank_eq_initWord_add_last hk (halfColumn_orderIso_markov hk I).1
  have hinit := (initWord (halfColumn_orderIso_markov hk I).1).rank_le_max hk
  have hlow := (halfColumn_orderIso_markov hk I).1.val_ge_neg_two ⟨k, Nat.lt_succ_self k⟩
  omega

/-- Rank-generating polynomial `F_k(X) = ∑_{I ∈ J(P^{(2)}_k)} X^{|I|}` in `Polynomial ℤ`. -/
noncomputable def halfColumnPoly (k : ℕ) : Polynomial ℤ :=
  ∑ I : OrderIdeal (HalfColumnPoset k), Polynomial.X ^ I.card

/-- Reverse rank polynomial `X^{4k} F_k(X⁻¹) = ∑_{I ∈ J(P^{(2)}_k)} X^{4k - |I|}` in `Polynomial ℤ`. -/
noncomputable def halfColumnRevPoly (k : ℕ) : Polynomial ℤ :=
  ∑ I : OrderIdeal (HalfColumnPoset k), Polynomial.X ^ (4 * k - I.card)

/-- Total rank polynomial `R_m(X) = ∑_{w ∈ W_m} X^{rk(w)}` of `MarkovWords m`. -/
noncomputable def polyR (m : ℕ) : Polynomial ℤ :=
  ∑ w : MarkovWords m, Polynomial.X ^ w.rank

/-- Left-constrained slice polynomial `S_0^{(m)}(X) = ∑_{w ∈ W_m, w_{m-1} ≤ -1} X^{rk(w)}`. -/
noncomputable def polyS0 (m : ℕ) (hm : 2 ≤ m) : Polynomial ℤ :=
  ∑ w ∈ Finset.univ.filter (fun w : MarkovWords m => w.val ⟨m - 1, by omega⟩ ≤ -1),
    Polynomial.X ^ w.rank

/-- Right-constrained slice polynomial `S_2^{(m)}(X) = ∑_{w ∈ W_m, 1 ≤ w_{m-1}} X^{rk(w)}`. -/
noncomputable def polyS2 (m : ℕ) (hm : 2 ≤ m) : Polynomial ℤ :=
  ∑ w ∈ Finset.univ.filter (fun w : MarkovWords m => 1 ≤ w.val ⟨m - 1, by omega⟩),
    Polynomial.X ^ w.rank

/-- 5-fiber decomposition of any rank/last-letter sum over `MarkovWords (m + 1)` (`m ≥ 2`) by last
letter `t ∈ {-2, -1, 0, 1, 2}`. -/
private theorem sum_markovWords_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 2 ≤ m)
    (F : ℕ → ℤ → M) :
    (∑ w : MarkovWords (m + 1), F w.rank (w.val ⟨m, Nat.lt_succ_self m⟩)) =
      (∑ u ∈ Finset.univ.filter (fun u : MarkovWords m => u.val ⟨m - 1, by omega⟩ ≤ -1),
        F u.rank (-2)) +
      (∑ u : MarkovWords m, F (u.rank + 1) (-1)) +
      (∑ u : MarkovWords m, F (u.rank + 2) 0) +
      (∑ u : MarkovWords m, F (u.rank + 3) 1) +
      (∑ u ∈ Finset.univ.filter (fun u : MarkovWords m => 1 ≤ u.val ⟨m - 1, by omega⟩),
        F (u.rank + 4) 2) := by
  let g : MarkovWords (m + 1) → M := fun w => F w.rank (w.val ⟨m, Nat.lt_succ_self m⟩)
  change (∑ w : MarkovWords (m + 1), g w) = _
  have hmaps : ∀ w ∈ (Finset.univ : Finset (MarkovWords (m + 1))),
      w.val ⟨m, Nat.lt_succ_self m⟩ ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    intro w _
    have hb := w.val_pos_bounds ⟨m, Nat.lt_succ_self m⟩ (by simp; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hexpand : (∑ t ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
      ∑ w ∈ Finset.univ.filter (fun w : MarkovWords (m + 1) =>
        w.val ⟨m, Nat.lt_succ_self m⟩ = t), g w) =
      (∑ w ∈ Finset.univ.filter (fun w : MarkovWords (m + 1) =>
        w.val ⟨m, Nat.lt_succ_self m⟩ = -2), g w) +
      (∑ w ∈ Finset.univ.filter (fun w : MarkovWords (m + 1) =>
        w.val ⟨m, Nat.lt_succ_self m⟩ = -1), g w) +
      (∑ w ∈ Finset.univ.filter (fun w : MarkovWords (m + 1) =>
        w.val ⟨m, Nat.lt_succ_self m⟩ = 0), g w) +
      (∑ w ∈ Finset.univ.filter (fun w : MarkovWords (m + 1) =>
        w.val ⟨m, Nat.lt_succ_self m⟩ = 1), g w) +
      (∑ w ∈ Finset.univ.filter (fun w : MarkovWords (m + 1) =>
        w.val ⟨m, Nat.lt_succ_self m⟩ = 2), g w) := by
    simp [Finset.sum_insert, add_assoc]
  rw [hexpand]
  have hf_neg2 : (∑ w ∈ Finset.univ.filter (fun w : MarkovWords (m + 1) =>
        w.val ⟨m, Nat.lt_succ_self m⟩ = -2), g w) =
      ∑ u ∈ Finset.univ.filter (fun u : MarkovWords m => u.val ⟨m - 1, by omega⟩ ≤ -1),
        F u.rank (-2) := by
    symm
    refine Finset.sum_bij (fun u hu => snocWord hm u (-2) (by omega)
      ⟨fun _ => (Finset.mem_filter.mp hu).2, by intro h; omega⟩) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, last_snocWord hm u (-2) _ _⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h := congrArg initWord heq
      simpa [initWord_snocWord] using h
    · intro w hw
      have hw_eq := (Finset.mem_filter.mp hw).2
      have htr := (w.valid.2 ⟨m - 1, by omega⟩ (by simp; omega)).1
      have hfin : (⟨m - 1 + 1, (by omega : m - 1 + 1 < m + 1)⟩ : Fin (m + 1)) =
          ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp; omega)
      rw [hfin] at htr
      refine ⟨initWord w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr hw_eq⟩, ?_⟩
      ext j
      have hs := snocWord_initWord hm w
      conv_rhs => rw [← hs]
      simp [snocWord, hw_eq]
    · intro u hu
      dsimp only [g]
      rw [rank_eq_initWord_add_last hm, initWord_snocWord, last_snocWord]
      simp
  have hf_mid : ∀ (t : ℤ) (hb : -2 ≤ t ∧ t ≤ 2) (hne1 : t ≠ -2) (hne2 : t ≠ 2),
      (∑ w ∈ Finset.univ.filter (fun w : MarkovWords (m + 1) =>
        w.val ⟨m, Nat.lt_succ_self m⟩ = t), g w) =
      ∑ u : MarkovWords m, F (u.rank + (t + 2).toNat) t := by
    intro t hb hne1 hne2
    symm
    refine Finset.sum_bij (fun u _ => snocWord hm u t hb
      ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, last_snocWord hm u t _ _⟩
    · intro u₁ _ u₂ _ heq
      have h := congrArg initWord heq
      simpa [initWord_snocWord] using h
    · intro w hw
      have hw_eq := (Finset.mem_filter.mp hw).2
      refine ⟨initWord w, Finset.mem_univ _, ?_⟩
      ext j
      have hs := snocWord_initWord hm w
      conv_rhs => rw [← hs]
      simp [snocWord, hw_eq]
    · intro u _
      dsimp only [g]
      rw [rank_eq_initWord_add_last hm, initWord_snocWord, last_snocWord]
  have hf_pos2 : (∑ w ∈ Finset.univ.filter (fun w : MarkovWords (m + 1) =>
        w.val ⟨m, Nat.lt_succ_self m⟩ = 2), g w) =
      ∑ u ∈ Finset.univ.filter (fun u : MarkovWords m => 1 ≤ u.val ⟨m - 1, by omega⟩),
        F (u.rank + 4) 2 := by
    symm
    refine Finset.sum_bij (fun u hu => snocWord hm u 2 (by omega)
      ⟨by intro h; omega, fun _ => (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, last_snocWord hm u 2 _ _⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h := congrArg initWord heq
      simpa [initWord_snocWord] using h
    · intro w hw
      have hw_eq := (Finset.mem_filter.mp hw).2
      have htr := (w.valid.2 ⟨m - 1, by omega⟩ (by simp; omega)).2
      have hfin : (⟨m - 1 + 1, (by omega : m - 1 + 1 < m + 1)⟩ : Fin (m + 1)) =
          ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp; omega)
      rw [hfin] at htr
      refine ⟨initWord w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr hw_eq⟩, ?_⟩
      ext j
      have hs := snocWord_initWord hm w
      conv_rhs => rw [← hs]
      simp [snocWord, hw_eq]
    · intro u hu
      dsimp only [g]
      rw [rank_eq_initWord_add_last hm, initWord_snocWord, last_snocWord]
      rfl
  rw [hf_neg2, hf_mid (-1) (by omega) (by omega) (by omega),
    hf_mid 0 (by omega) (by omega) (by omega),
    hf_mid 1 (by omega) (by omega) (by omega), hf_pos2]
  rfl

theorem polyR_succ {m : ℕ} (hm : 2 ≤ m) :
    polyR (m + 1) = polyS0 m hm +
      (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) * polyR m +
      Polynomial.X ^ 4 * polyS2 m hm := by
  unfold polyR
  rw [sum_markovWords_succ hm (fun r _ => Polynomial.X ^ r)]
  simp only [pow_add, pow_one, ← Finset.sum_mul, polyS0, polyS2]
  ring

theorem polyS0_succ {m : ℕ} (hm : 2 ≤ m) :
    polyS0 (m + 1) (by omega) = polyS0 m hm + Polynomial.X * polyR m := by
  have hrewrite : polyS0 (m + 1) (by omega) =
      ∑ w : MarkovWords (m + 1),
        if w.val ⟨m, Nat.lt_succ_self m⟩ ≤ -1 then Polynomial.X ^ w.rank else 0 := by
    unfold polyS0
    have hfin : (⟨m + 1 - 1, (by omega : m + 1 - 1 < m + 1)⟩ : Fin (m + 1)) =
        ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp)
    rw [hfin, Finset.sum_filter]
  rw [hrewrite, sum_markovWords_succ hm (fun r t => if t ≤ -1 then Polynomial.X ^ r else 0)]
  norm_num
  simp only [pow_add, pow_one, ← Finset.sum_mul, polyS0, polyR]
  ring

theorem polyS2_succ {m : ℕ} (hm : 2 ≤ m) :
    polyS2 (m + 1) (by omega) =
      Polynomial.X ^ 3 * polyR m + Polynomial.X ^ 4 * polyS2 m hm := by
  have hrewrite : polyS2 (m + 1) (by omega) =
      ∑ w : MarkovWords (m + 1),
        if 1 ≤ w.val ⟨m, Nat.lt_succ_self m⟩ then Polynomial.X ^ w.rank else 0 := by
    unfold polyS2
    have hfin : (⟨m + 1 - 1, (by omega : m + 1 - 1 < m + 1)⟩ : Fin (m + 1)) =
        ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp)
    rw [hfin, Finset.sum_filter]
  rw [hrewrite, sum_markovWords_succ hm (fun r t => if 1 ≤ t then Polynomial.X ^ r else 0)]
  norm_num
  simp only [pow_add, ← Finset.sum_mul, polyS2, polyR]
  ring

theorem halfColumnPoly_eq_slices {k : ℕ} (hk : 2 ≤ k) :
    halfColumnPoly k =
      polyS0 k hk + (Polynomial.X + Polynomial.X ^ 2) * polyR k := by
  have hbij : halfColumnPoly k =
      ∑ w : MarkovWords (k + 1),
        if w.val ⟨k, Nat.lt_succ_self k⟩ ≤ 0 then Polynomial.X ^ w.rank else 0 := by
    unfold halfColumnPoly
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun I _ => (halfColumn_orderIso_markov hk I).1) ?_ ?_ ?_ ?_
    · intro I _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (halfColumn_orderIso_markov hk I).2⟩
    · intro I₁ _ I₂ _ heq
      exact (halfColumn_orderIso_markov hk).injective (Subtype.ext heq)
    · intro w hw
      exact ⟨(halfColumn_orderIso_markov hk).symm ⟨w, (Finset.mem_filter.mp hw).2⟩,
        Finset.mem_univ _,
        congrArg Subtype.val ((halfColumn_orderIso_markov hk).apply_symm_apply _)⟩
    · intro I _
      rw [halfColumn_rank_eq hk]
  rw [hbij, sum_markovWords_succ hk (fun r t => if t ≤ 0 then Polynomial.X ^ r else 0)]
  norm_num
  simp only [pow_add, pow_one, ← Finset.sum_mul, polyS0, polyR]
  ring

theorem polyR_self_dual {k : ℕ} (hk : 2 ≤ k) :
    (∑ u : MarkovWords k, Polynomial.X ^ (4 * k - 2 - u.rank) : Polynomial ℤ) = polyR k := by
  unfold polyR
  refine Finset.sum_bij (fun u _ => u.tau) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro u₁ _ u₂ _ heq
    have h := congrArg MarkovWords.tau heq
    simpa using h
  · intro w _
    exact ⟨w.tau, Finset.mem_univ _, w.tau_involutive⟩
  · intro u _
    rw [u.tau_rank hk]

theorem polyS0_dual_eq_polyS2 {k : ℕ} (hk : 2 ≤ k) :
    (∑ u ∈ Finset.univ.filter (fun u : MarkovWords k => u.val ⟨k - 1, by omega⟩ ≤ -1),
      (Polynomial.X ^ (4 * k - 2 - u.rank) : Polynomial ℤ)) = polyS2 k hk := by
  unfold polyS2
  refine Finset.sum_bij (fun u _ => u.tau) ?_ ?_ ?_ ?_
  · intro u hu
    have h := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [MarkovWords.tau]
    omega
  · intro u₁ _ u₂ _ heq
    have h := congrArg MarkovWords.tau heq
    simpa using h
  · intro w hw
    have h := (Finset.mem_filter.mp hw).2
    refine ⟨w.tau, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, w.tau_involutive⟩
    simp only [MarkovWords.tau]
    omega
  · intro u _
    rw [u.tau_rank hk]

theorem halfColumnRevPoly_eq_slices {k : ℕ} (hk : 2 ≤ k) :
    halfColumnRevPoly k =
      Polynomial.X ^ 2 * polyS2 k hk + (1 + Polynomial.X) * polyR k := by
  have hbij : halfColumnRevPoly k =
      ∑ w : MarkovWords (k + 1),
        if w.val ⟨k, Nat.lt_succ_self k⟩ ≤ 0 then Polynomial.X ^ (4 * k - w.rank) else 0 := by
    unfold halfColumnRevPoly
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun I _ => (halfColumn_orderIso_markov hk I).1) ?_ ?_ ?_ ?_
    · intro I _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (halfColumn_orderIso_markov hk I).2⟩
    · intro I₁ _ I₂ _ heq
      exact (halfColumn_orderIso_markov hk).injective (Subtype.ext heq)
    · intro w hw
      exact ⟨(halfColumn_orderIso_markov hk).symm ⟨w, (Finset.mem_filter.mp hw).2⟩,
        Finset.mem_univ _,
        congrArg Subtype.val ((halfColumn_orderIso_markov hk).apply_symm_apply _)⟩
    · intro I _
      rw [halfColumn_rank_eq hk]
  rw [hbij, sum_markovWords_succ hk (fun r t => if t ≤ 0 then Polynomial.X ^ (4 * k - r) else 0)]
  simp only [Int.reduceNeg, Int.reduceLE, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have h1 : (∑ x ∈ Finset.univ.filter (fun u : MarkovWords k => u.val ⟨k - 1, by omega⟩ ≤ -1),
      (Polynomial.X ^ (4 * k - x.rank) : Polynomial ℤ)) = Polynomial.X ^ 2 * polyS2 k hk := by
    rw [← polyS0_dual_eq_polyS2 hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hle := x.rank_le_max hk
    have hexp : 4 * k - x.rank = 2 + (4 * k - 2 - x.rank) := by omega
    rw [hexp, pow_add]
  have h2 : (∑ u : MarkovWords k, (Polynomial.X ^ (4 * k - (u.rank + 1)) : Polynomial ℤ)) =
      Polynomial.X * polyR k := by
    rw [← polyR_self_dual hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hle := u.rank_le_max hk
    have hexp : 4 * k - (u.rank + 1) = 1 + (4 * k - 2 - u.rank) := by omega
    rw [hexp, pow_add, pow_one]
  have h3 : (∑ u : MarkovWords k, (Polynomial.X ^ (4 * k - (u.rank + 2)) : Polynomial ℤ)) =
      polyR k := by
    have hsub : ∀ u : MarkovWords k, 4 * k - (u.rank + 2) = 4 * k - 2 - u.rank := fun _ => by omega
    simp only [hsub, polyR_self_dual hk]
  rw [h1, h2, h3]
  ring

/-- Base case `k = 2` (`P^{(2)}_2`): `F_2(X) - X^8 F_2(X⁻¹) = X^5 - X^3`. -/
theorem halfColumn_defect_base :
    halfColumnPoly 2 - halfColumnRevPoly 2 = Polynomial.X ^ 5 - Polynomial.X ^ 3 := by
  have hmaps : ∀ I ∈ (Finset.univ : Finset (OrderIdeal (HalfColumnPoset 2))),
      I.card ∈ Finset.range 9 := by
    intro I _
    have hle := card_halfColumnIdeal_le (by decide) I
    exact Finset.mem_range.mpr (by omega)
  have hF : halfColumnPoly 2 =
      ∑ r ∈ Finset.range 9,
        (((Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = r)).card : ℕ) :
          Polynomial ℤ) * Polynomial.X ^ r := by
    unfold halfColumnPoly
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      (∑ I ∈ Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = r),
          (Polynomial.X ^ I.card : Polynomial ℤ))
        = ∑ _I ∈ Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = r),
            (Polynomial.X ^ r : Polynomial ℤ) :=
          Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]
      _ = _ := by simp [nsmul_eq_mul]
  have hRev : halfColumnRevPoly 2 =
      ∑ r ∈ Finset.range 9,
        (((Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = r)).card : ℕ) :
          Polynomial ℤ) * Polynomial.X ^ (8 - r) := by
    unfold halfColumnRevPoly
    change (∑ I : OrderIdeal (HalfColumnPoset 2), (Polynomial.X ^ (8 - I.card) : Polynomial ℤ)) = _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      (∑ I ∈ Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = r),
          (Polynomial.X ^ (8 - I.card) : Polynomial ℤ))
        = ∑ _I ∈ Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = r),
            (Polynomial.X ^ (8 - r) : Polynomial ℤ) :=
          Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]
      _ = _ := by simp [nsmul_eq_mul]
  have c0 : (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = 0)).card = 1 :=
    by decide
  have c1 : (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = 1)).card = 2 :=
    by decide
  have c2 : (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = 2)).card = 3 :=
    by decide
  have c3 : (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = 3)).card = 4 :=
    by decide
  have c4 : (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = 4)).card = 5 :=
    by decide
  have c5 : (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = 5)).card = 5 :=
    by decide
  have c6 : (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = 6)).card = 3 :=
    by decide
  have c7 : (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = 7)).card = 2 :=
    by decide
  have c8 : (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset 2) => I.card = 8)).card = 1 :=
    by decide
  rw [hF, hRev]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    c0, c1, c2, c3, c4, c5, c6, c7, c8]
  norm_num
  ring

/-- **Proposition E2 (`prop_E2_half_column_defect`, `Polynomial ℤ` form):**
For **every** `k ≥ 2`, the rank-generating polynomial `F_k(X)` of `OrderIdeal (HalfColumnPoset k)`
satisfies the exact rank-symmetry defect identity
`F_k(X) - X^{4k} F_k(X⁻¹) = X^{2k+1} - X^{2k-1}`. -/
theorem prop_E2_half_column_defect {k : ℕ} (hk : 2 ≤ k) :
    halfColumnPoly k - halfColumnRevPoly k =
      Polynomial.X ^ (2 * k + 1) - Polynomial.X ^ (2 * k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 2 := ⟨k - 2, by omega⟩
  induction d with
  | zero =>
    simpa using halfColumn_defect_base
  | succ d ih =>
    have hm : 2 ≤ d + 2 := by omega
    have hm1 : 2 ≤ d + 3 := by omega
    have hprev := ih hm
    rw [halfColumnPoly_eq_slices hm, halfColumnRevPoly_eq_slices hm] at hprev
    rw [halfColumnPoly_eq_slices hm1, halfColumnRevPoly_eq_slices hm1]
    change polyS0 (d + 2 + 1) hm1 + (Polynomial.X + Polynomial.X ^ 2) * polyR (d + 2 + 1) -
        (Polynomial.X ^ 2 * polyS2 (d + 2 + 1) hm1 + (1 + Polynomial.X) * polyR (d + 2 + 1)) =
      Polynomial.X ^ (2 * (d + 3) + 1) - Polynomial.X ^ (2 * (d + 3) - 1)
    rw [polyS0_succ hm, polyS2_succ hm, polyR_succ hm]
    have hstep : polyS0 (d + 2) hm + Polynomial.X * polyR (d + 2) +
          (Polynomial.X + Polynomial.X ^ 2) *
            (polyS0 (d + 2) hm +
              (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) * polyR (d + 2) +
              Polynomial.X ^ 4 * polyS2 (d + 2) hm) -
          (Polynomial.X ^ 2 *
            (Polynomial.X ^ 3 * polyR (d + 2) + Polynomial.X ^ 4 * polyS2 (d + 2) hm) +
            (1 + Polynomial.X) *
              (polyS0 (d + 2) hm +
                (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) * polyR (d + 2) +
                Polynomial.X ^ 4 * polyS2 (d + 2) hm)) =
        Polynomial.X ^ 2 *
          (polyS0 (d + 2) hm + (Polynomial.X + Polynomial.X ^ 2) * polyR (d + 2) -
            (Polynomial.X ^ 2 * polyS2 (d + 2) hm + (1 + Polynomial.X) * polyR (d + 2))) := by
      ring
    rw [hstep, hprev]
    have hexp1 : 2 + (2 * (d + 2) + 1) = 2 * (d + 3) + 1 := by omega
    have hexp2 : 2 + (2 * (d + 2) - 1) = 2 * (d + 3) - 1 := by omega
    rw [mul_sub, ← pow_add, ← pow_add, hexp1, hexp2]

/-- **Proposition E2 (`prop_E2_half_column_defect_units`, unit / Laurent evaluation form):**
For **every** `k ≥ 2`, any commutative ring `R`, and any invertible `q : Rˣ`,
`F_k(q) - q^{4k} F_k(q⁻¹) = q^{2k+1} - q^{2k-1}`. -/
theorem prop_E2_half_column_defect_units {R : Type*} [CommRing R]
    {k : ℕ} (hk : 2 ≤ k) (q : Rˣ) :
    (∑ I : OrderIdeal (HalfColumnPoset k), (q : R) ^ I.card) -
      (q : R) ^ (4 * k) *
        (∑ I : OrderIdeal (HalfColumnPoset k), (Units.val (q⁻¹)) ^ I.card) =
      (q : R) ^ (2 * k + 1) - (q : R) ^ (2 * k - 1) := by
  have hev := congrArg (Polynomial.eval₂ (Int.castRingHom R) (q : R))
    (prop_E2_half_column_defect hk)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    halfColumnPoly, halfColumnRevPoly, Polynomial.eval₂_finsetSum] at hev
  have hrev_eq : (q : R) ^ (4 * k) *
      (∑ I : OrderIdeal (HalfColumnPoset k), (Units.val (q⁻¹)) ^ I.card) =
      ∑ I : OrderIdeal (HalfColumnPoset k), (q : R) ^ (4 * k - I.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hle := card_halfColumnIdeal_le hk I
    have hsplit : 4 * k = (4 * k - I.card) + I.card := by omega
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  rw [hrev_eq]
  exact hev

/-- **Proposition E2 (`prop_E2_half_column_level_defect`, rank-level cardinality form):**
For **every** `k ≥ 2` and every rank `r ≤ 4k`, the difference in rank-level sizes
`|V_r(J(P^{(2)}_k))| - |V_{4k - r}(J(P^{(2)}_k))|` equals `+1` at `r = 2k + 1`, `-1` at
`r = 2k - 1`, and `0` everywhere else. -/
theorem prop_E2_half_column_level_defect {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : r ≤ 4 * k) :
    (((Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = r)).card : ℕ) : ℤ) -
      (((Finset.univ.filter
        (fun I : OrderIdeal (HalfColumnPoset k) => I.card = 4 * k - r)).card : ℕ) : ℤ) =
      (if r = 2 * k + 1 then 1 else 0) - (if r = 2 * k - 1 then 1 else 0) := by
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff r) (prop_E2_half_column_defect hk)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, halfColumnPoly, halfColumnRevPoly,
    Polynomial.finsetSum_coeff] at hc
  have h1 : (∑ I : OrderIdeal (HalfColumnPoset k),
      (if r = I.card then (1 : ℤ) else 0)) =
      (((Finset.univ.filter
        (fun I : OrderIdeal (HalfColumnPoset k) => I.card = r)).card : ℕ) : ℤ) := by
    have hcomm : (∑ I : OrderIdeal (HalfColumnPoset k), (if r = I.card then (1 : ℤ) else 0)) =
        ∑ I : OrderIdeal (HalfColumnPoset k), (if I.card = r then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs <;> omega
    rw [hcomm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (∑ I : OrderIdeal (HalfColumnPoset k),
      (if r = 4 * k - I.card then (1 : ℤ) else 0)) =
      (((Finset.univ.filter
        (fun I : OrderIdeal (HalfColumnPoset k) => I.card = 4 * k - r)).card : ℕ) : ℤ) := by
    have hcomm : (∑ I : OrderIdeal (HalfColumnPoset k),
        (if r = 4 * k - I.card then (1 : ℤ) else 0)) =
        ∑ I : OrderIdeal (HalfColumnPoset k), (if I.card = 4 * k - r then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun I _ => ?_
      have hle := card_halfColumnIdeal_le hk I
      split_ifs <;> omega
    rw [hcomm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, h2] at hc
  exact hc

end PropE2

end DominoLefschetz
