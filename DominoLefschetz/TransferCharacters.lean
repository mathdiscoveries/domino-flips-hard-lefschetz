/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.TransferRelations

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# Character Values and Weight Multiplicities

The needed values of the target series `c` and `h`, weight counts in `V_1 ⊗ V_1` and
`V_1 ⊗ V_1 ⊗ V_1`, and the weight multiplicities of a finite-dimensional `sl_2`-module `W_2` in
a weight basis.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.TransferIdeal
open DominoLefschetz.Statement Module
/-! ### characters -/
theorem charMul_congr {a b b' : ℕ → ℤ} (h : ∀ d < 36, b d = b' d) (d : ℕ) :
    sl2CharMul 36 a b d = sl2CharMul 36 a b' d := by
  unfold sl2CharMul
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ hd => ?_
  rw [h d₂ (Finset.mem_range.1 hd)]

theorem cwd_sub (a : ℕ → ℤ) (k : ℕ) (hk : k + 1 < 36) :
    characterWeightDim a (k : ℤ) - characterWeightDim a ((k : ℤ) + 2) = a (k + 1) := by
  unfold characterWeightDim
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (k + 1)]
  · rw [ite_eq_left, ite_eq_right, sub_zero]
    · intro h
      have := h.1
      rw [abs_of_nonneg (by omega)] at this
      push_cast at this; omega
    · rw [abs_of_nonneg (by omega)]; push_cast; omega
  · intro d _ hd
    rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    split_ifs with h1 h2 h2
    · ring
    · exfalso; omega
    · exfalso; omega
    · ring
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem cwd_neg (a : ℕ → ℤ) (μ : ℤ) : characterWeightDim a (-μ) = characterWeightDim a μ := by
  unfold characterWeightDim
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [abs_neg]
  congr 1
  exact propext ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩

/-- the values used, for a target series -/
structure Target (s : ℕ → ℕ → ℤ) : Prop where
  h13 : s 2 13 = 0
  h11 : s 2 11 = 2
  h7 : s 2 7 = 2
  h5 : s 2 5 = 1
  h311 : s 3 11 = 12
  excess : ∀ d < 36, max 0 (s 2 d - transferSym2V1 d) =
    if d = 15 ∨ d = 11 ∨ d = 9 ∨ d = 7 then 1 else if d = 3 then 2 else 0

theorem v1sq_values : sl2CharMul 36 transferV1 transferV1 13 = 1 ∧
    sl2CharMul 36 transferV1 transferV1 11 = 3 ∧ sl2CharMul 36 transferV1 transferV1 7 = 3 ∧
    sl2CharMul 36 transferV1 transferV1 5 = 2 := by decide +kernel

theorem targets : Target targetSeriesC ∧ Target targetSeriesH := by
  obtain ⟨c0, c1, c2, c3, c4, h0, h1, h2, h3, h4, hc0, hc1, hc2, hc3, -, hh0, hh1, hh2, hh3, -,
    -, -, hR, hR', -, ⟨-, -, -, -, -, -, -, hc311, -, hh311⟩, ⟨-, he1, he2, -⟩, -⟩ :=
    transfer_character_dimensions_and_deficits
  have t0 : ∀ d < 36, targetSeriesC 0 d = c0 d := fun d hd => (hc0 d hd).symm
  have t1 : ∀ d < 36, targetSeriesC 1 d = c1 d := fun d hd => (hc1 d hd).2.symm
  have t2 : ∀ d < 36, targetSeriesC 2 d = c2 d := fun d hd => by
    rw [hc2 d hd, ← charMul_congr t1, ← charMul_congr t0]; rfl
  have t3 : ∀ d < 36, targetSeriesC 3 d = c3 d := fun d hd => by
    rw [hc3 d hd, ← charMul_congr t2, ← charMul_congr t1, ← charMul_congr t0]; rfl
  have u2 : ∀ d < 36, targetSeriesH 2 d = h2 d := fun d hd => by
    rw [hh2 d hd, hh0 d hd, ← t2 d hd, ← t0 d hd]; rfl
  have u3 : ∀ d < 36, targetSeriesH 3 d = h3 d := fun d hd => by
    rw [hh3 d hd, hh1 d hd, ← t3 d hd, ← t1 d hd]; rfl
  obtain ⟨v13, v11, v7, v5⟩ := v1sq_values
  constructor
  · have r13 := hR' 13 (by decide)
    have r11 := hR' 11 (by decide)
    have r7 := hR' 7 (by decide)
    have r5 := hR' 5 (by decide)
    simp at r13 r11 r7 r5
    exact ⟨by rw [t2 _ (by decide)]; omega, by rw [t2 _ (by decide)]; omega,
      by rw [t2 _ (by decide)]; omega, by rw [t2 _ (by decide)]; omega,
      by rw [t3 _ (by decide)]; exact hc311, fun d hd => by rw [t2 d hd]; exact he2 d hd⟩
  · have r13 := hR 13 (by decide)
    have r11 := hR 11 (by decide)
    have r7 := hR 7 (by decide)
    have r5 := hR 5 (by decide)
    simp at r13 r11 r7 r5
    exact ⟨by rw [u2 _ (by decide)]; omega, by rw [u2 _ (by decide)]; omega,
      by rw [u2 _ (by decide)]; omega, by rw [u2 _ (by decide)]; omega,
      by rw [u3 _ (by decide)]; exact hh311, fun d hd => by
        rw [u2 d hd, ← he1 d hd]; exact he2 d hd⟩

/-! ### counts in `V₁ ⊗ V₁` and `V₁ ⊗ V₁ ⊗ V₁` -/
def c2 (μ : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin 12 × Fin 12 => v1Weight p.1 + v1Weight p.2 = μ).card
def c3 (μ : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin 12 × Fin 12 × Fin 12 =>
        v1Weight p.1 + v1Weight p.2.1 + v1Weight p.2.2 = μ).card
theorem c2_values : c2 14 = 2 ∧ c2 12 = 3 ∧ c2 10 = 6 ∧ c2 8 = 9 ∧ c2 6 = 12 ∧ c2 4 = 14 := by
  decide +kernel
theorem c3_values : c3 10 = c3 12 + 23 := by decide +kernel
section Coord
variable {ι : Type}
/-- functions supported on indices of weight μ -/
def coordPiece (wt : ι → ℤ) (μ : ℤ) : Submodule ℂ (ι → ℂ) where
  carrier := {u | ∀ x, wt x ≠ μ → u x = 0}
  add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c u hu x hx => by simp [hu x hx]

theorem finrank_coordPiece [Fintype ι] (wt : ι → ℤ) (μ : ℤ) :
    finrank ℂ (coordPiece wt μ) = wcount wt μ := by
  classical
  let e : coordPiece wt μ ≃ₗ[ℂ] ({ x : ι // wt x = μ } → ℂ) :=
    { toFun := fun u x => u.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun x => if h : wt x = μ then f ⟨x, h⟩ else 0,
        fun x hx => dite_eq_right hx⟩
      left_inv := fun u => by
        apply Subtype.ext; funext x
        by_cases h : wt x = μ
        · simp [h]
        · simp [h, u.2 x h]
      right_inv := fun f => by funext x; simp [x.2] }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_subtype]; rfl

variable [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ}
theorem coordWeightData (h : IsSl2WeightModule E F wt) :
    WeightData E.mulVecLin F.mulVecLin (coordPiece wt) where
  fin _ := inferInstance
  e μ u hu x hx := by
    change ∑ j, E x j * u j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : E x j = 0
    · rw [h1, zero_mul]
    · rw [hu j fun hj => hx (by rw [h.2.1 x j h1, hj]), mul_zero]
  f μ u hu x hx := by
    change ∑ j, F x j * u j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : F x j = 0
    · rw [h1, zero_mul]
    · rw [hu j fun hj => hx (by rw [h.2.2 x j h1, hj]), mul_zero]
  h μ u hu := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [← Matrix.sub_mulVec, h.1]
    funext x
    rw [Matrix.mulVec_diagonal]
    by_cases hx : wt x = μ
    · rw [hx]; rfl
    · simp [hu x hx]
  bdd := by
    refine ⟨∑ i, (wt i).natAbs, fun μ hμ => ?_⟩
    rw [Submodule.eq_bot_iff]
    intro u hu
    funext x
    refine hu x fun hx => ?_
    have h3 : (wt x).natAbs ≤ ∑ i, (wt i).natAbs :=
      Finset.single_le_sum (f := fun i => (wt i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    omega

theorem wcount_mono (h : IsSl2WeightModule E F wt) {μ : ℤ} (hμ : -1 ≤ μ) :
    wcount wt (μ + 2) ≤ wcount wt μ := by
  have := (coordWeightData h).finrank_ker hμ
  rw [finrank_coordPiece, finrank_coordPiece] at this; omega

theorem wcount_mono_neg (h : IsSl2WeightModule E F wt) {μ : ℤ} (hμ : -1 ≤ μ) :
    wcount wt (-(μ + 2)) ≤ wcount wt (-μ) := by
  have hb : ∃ N : ℕ, ∀ μ : ℤ, μ < -(N : ℤ) → coordPiece wt μ = ⊥ := by
    refine ⟨∑ i, (wt i).natAbs, fun μ hμ => ?_⟩
    rw [Submodule.eq_bot_iff]
    intro u hu
    funext x
    refine hu x fun hx => ?_
    have h3 : (wt x).natAbs ≤ ∑ i, (wt i).natAbs :=
      Finset.single_le_sum (f := fun i => (wt i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    omega
  have := ((coordWeightData h).flip hb).finrank_ker hμ
  rw [finrank_coordPiece, finrank_coordPiece] at this; omega

theorem sum_wt (h : IsSl2WeightModule E F wt) : ∑ x, wt x = 0 := by
  have h1 := congrArg Matrix.trace h.1
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_diagonal] at h1
  exact_mod_cast h1.symm

theorem sum_wcount_le (wt : ι → ℤ) (T : Finset ℤ) : ∑ μ ∈ T, wcount wt μ ≤ Fintype.card ι := by
  have h : ∑ μ ∈ T, wcount wt μ = (Finset.univ.filter fun x => wt x ∈ T).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := wt) (t := T) (fun x hx => by simpa using hx)]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    unfold wcount
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hμ, h⟩, fun h => h.2⟩
  rw [h]; exact Finset.card_le_univ _

/-- A module of dimension at most three without a vector of weight `2` has weights at most `1`. -/
theorem wt_le_one_of_card_le_three (h : IsSl2WeightModule E F wt) (hc : Fintype.card ι ≤ 3)
    (h2 : ∀ x, wt x ≠ 2) (x : ι) : wt x ≤ 1 := by
  by_contra hx
  have pos : ∀ y, 0 < wcount wt (wt y) := fun y =>
    Finset.card_pos.2 ⟨y, by simp⟩
  have hz : wcount wt 2 = 0 := by
    unfold wcount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun {y} _ => h2 y
  have down : ∀ (k : ℕ) (μ : ℤ), 0 < wcount wt (μ + 2 * k) → -1 ≤ μ → 0 < wcount wt μ := by
    intro k
    induction k with
    | zero => intro μ h0 _; simpa using h0
    | succ k ih =>
      intro μ h0 hμ
      have := ih (μ + 2) (by convert h0 using 2; push_cast; ring) (by omega)
      exact lt_of_lt_of_le this (wcount_mono h hμ)
  rcases Int.even_or_odd (wt x) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have := down (k - 1).toNat 2 (by
      have := pos x
      rwa [show (2 : ℤ) + 2 * ((k - 1).toNat : ℤ) = wt x by omega]) (by norm_num)
    omega
  · have hk1 : 1 ≤ k := by omega
    have p3 := down (k - 1).toNat 3 (by
      have := pos x
      rwa [show (3 : ℤ) + 2 * ((k - 1).toNat : ℤ) = wt x by omega]) (by norm_num)
    have p1 := lt_of_lt_of_le p3 (wcount_mono h (μ := 1) (by norm_num))
    have pm := lt_of_lt_of_le p1 (wcount_mono h (μ := -1) (by norm_num))
    obtain ⟨a, ha⟩ := Finset.card_pos.1 p3
    obtain ⟨b, hb⟩ := Finset.card_pos.1 p1
    obtain ⟨c, hc'⟩ := Finset.card_pos.1 pm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
    have hab : a ≠ b := by rintro rfl; omega
    have hac : a ≠ c := by rintro rfl; omega
    have hbc : b ≠ c := by rintro rfl; omega
    have hcard : ({a, b, c} : Finset ι).card = 3 := Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
    have huniv : ({a, b, c} : Finset ι) = Finset.univ := by
      apply Finset.eq_univ_of_card
      have := Finset.card_le_univ ({a, b, c} : Finset ι)
      omega
    have hs := sum_wt h
    rw [← huniv, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at hs
    omega
end Coord
end DominoLefschetz.TransferIdeal
