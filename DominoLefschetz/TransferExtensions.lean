/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.TransferIdeal

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Extra Generators in Degree Two

Restrictions on a finite-dimensional `sl_2(ℂ)`-module `W_2` of extra generators in degree two, given
in a basis of weight vectors.
`no_low` and `no_five_seven` show that no quotient by an invariant ideal has the target characters in
degrees `1, 2, 3` if all weights of `W_2` are at most `1`, or if `W_2` is minimal, its weights are at
most `6` and as many basis vectors have weight `2` as weight `4` (as for finite direct sums of copies
of `[1]`, `[5]`, `[7]`).
`comm_bound` shows `dim W_2 ≥ 48` for a commutative quotient with degree-two character `c_2` or `h_2`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.TransferIdeal
open DominoLefschetz.Statement Module

section Comm
variable {ι : Type}

/-- symmetric functions of two letters of `V₁`, supported on weight μ, with a function on `W₂` -/
def symCoord (wt : ι → ℤ) (μ : ℤ) : Submodule ℂ ((Fin 12 × Fin 12 → ℂ) × (ι → ℂ)) where
  carrier := {u | (∀ i j, u.1 (i, j) = u.1 (j, i)) ∧
    (∀ p, v1Weight p.1 + v1Weight p.2 ≠ μ → u.1 p = 0) ∧ ∀ x, wt x ≠ μ → u.2 x = 0}
  add_mem' := fun ha hb => ⟨fun i j => by simp [ha.1 i j, hb.1 i j],
    fun p hp => by simp [ha.2.1 p hp, hb.2.1 p hp], fun x hx => by simp [ha.2.2 x hx, hb.2.2 x hx]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' := fun c u hu => ⟨fun i j => by simp [hu.1 i j],
    fun p hp => by simp [hu.2.1 p hp], fun x hx => by simp [hu.2.2 x hx]⟩

def s2 (μ : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin 12 × Fin 12 => p.1 ≤ p.2 ∧ v1Weight p.1 + v1Weight p.2 = μ).card

theorem finrank_symCoord [Fintype ι] (wt : ι → ℤ) (μ : ℤ) :
    finrank ℂ (symCoord wt μ) = s2 μ + wcount wt μ := by
  classical
  let e : symCoord wt μ ≃ₗ[ℂ]
      ({ p : Fin 12 × Fin 12 // p.1 ≤ p.2 ∧ v1Weight p.1 + v1Weight p.2 = μ } → ℂ) ×
        coordPiece wt μ :=
    { toFun := fun u => (fun p => u.1.1 p.1, ⟨u.1.2, u.2.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨(fun p => if h : v1Weight p.1 + v1Weight p.2 = μ then
          if h1 : p.1 ≤ p.2 then f.1 ⟨p, h1, h⟩ else
            f.1 ⟨(p.2, p.1), (not_le.1 h1).le, by rw [← h]; exact add_comm _ _⟩ else 0, f.2.1), by
        refine ⟨fun i j => ?_, fun p hp => dite_eq_right hp, f.2.2⟩
        by_cases h : v1Weight i + v1Weight j = μ
        · have h' : v1Weight j + v1Weight i = μ := by rw [← h]; exact add_comm _ _
          rcases lt_trichotomy i j with hij | hij | hij
          · simp [h, h', hij.le, not_le.2 hij]
          · subst hij; rfl
          · simp [h, h', hij.le, not_le.2 hij]
        · have h' : ¬ v1Weight j + v1Weight i = μ := by rwa [add_comm]
          simp [h, h']⟩
      left_inv := fun u => by
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext ⟨i, j⟩
        by_cases h : v1Weight i + v1Weight j = μ
        · by_cases h1 : i ≤ j
          · simp [h, h1]
          · simp [h, h1, u.2.1 i j]
        · simp [h, u.2.2.1 (i, j) h]
      right_inv := fun f => by
        refine Prod.ext ?_ rfl
        funext p
        simp [p.2.1, p.2.2] }
  rw [e.finrank_eq, finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_subtype,
    finrank_coordPiece]
  rfl

variable [Fintype ι]

/-- the element of the free algebra -/
noncomputable def lin (ι : Type) [Fintype ι] :
    ((Fin 12 × Fin 12 → ℂ) × (ι → ℂ)) →ₗ[ℂ] FreeAlgebra ℂ (Fin 12 ⊕ ι) :=
  (t2 ι).coprod (Fintype.linearCombination ℂ fun x => FreeAlgebra.ι ℂ (.inr x))

theorem lin_apply (u) : lin ι u = t2 ι u.1 + ∑ x, u.2 x • FreeAlgebra.ι ℂ (.inr x) := by
  simp [lin, Fintype.linearCombination_apply]

theorem lin_injective : Function.Injective (lin ι) := by
  have h : LinearIndependent ℂ (fun x : X2 ι => mon (m2 x)) :=
    linearIndependent_mon.comp _ m2_inj
  have h2 := h.fintypeLinearCombination_injective
  intro u v huv
  have e : ∀ u, lin ι u = Fintype.linearCombination ℂ (fun x : X2 ι => mon (m2 x))
      (Sum.elim u.1 u.2) := by
    intro u
    rw [lin_apply, Fintype.linearCombination_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [t2_apply, m2, mon, e1]
  rw [e, e] at huv
  have h3 := h2 huv
  exact Prod.ext (funext fun p => congrFun h3 (.inl p)) (funext fun x => congrFun h3 (.inr x))

noncomputable def symPiece (wt : ι → ℤ) (μ : ℤ) : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι)) :=
  (symCoord wt μ).map (lin ι)

theorem finrank_symPiece (wt : ι → ℤ) (μ : ℤ) :
    finrank ℂ (symPiece wt μ) = s2 μ + wcount wt μ := by
  rw [← finrank_symCoord]
  exact (Submodule.equivMapOfInjective _ lin_injective _).finrank_eq.symm

variable [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ}

theorem derL_lin (A : Matrix (Fin 12) (Fin 12) ℤ) (B : Matrix ι ι ℂ)
    (u : (Fin 12 × Fin 12 → ℂ) × (ι → ℂ)) :
    derL (letterMatrix A B) (lin ι u) = lin ι (fun p =>
      ∑ a, ((A p.1 a : ℤ) : ℂ) * u.1 (a, p.2) + ∑ a, ((A p.2 a : ℤ) : ℂ) * u.1 (p.1, a),
      B.mulVec u.2) := by
  rw [lin_apply, lin_apply, map_add, derL_t2]
  congr 1
  simp only [map_sum, map_smul, derL_ι, Fintype.sum_sum_type]
  simp only [letterMatrix, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    zero_smul, Finset.sum_const_zero, zero_add, Finset.smul_sum, smul_smul, Matrix.mulVec,
    dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [mul_comm]

theorem symCoord_shift {A : Matrix (Fin 12) (Fin 12) ℤ} {B : Matrix ι ι ℂ} {c : ℤ}
    (hA : ∀ b a, A b a ≠ 0 → v1Weight b = v1Weight a + c)
    (hB : ∀ b a, B b a ≠ 0 → wt b = wt a + c) {μ : ℤ}
    {u : (Fin 12 × Fin 12 → ℂ) × (ι → ℂ)} (hu : u ∈ symCoord wt μ) :
    ((fun p => ∑ a, ((A p.1 a : ℤ) : ℂ) * u.1 (a, p.2) + ∑ a, ((A p.2 a : ℤ) : ℂ) * u.1 (p.1, a),
      B.mulVec u.2) : (Fin 12 × Fin 12 → ℂ) × (ι → ℂ)) ∈ symCoord wt (μ + c) := by
  refine ⟨fun i j => ?_, fun p hp => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [add_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => by rw [hu.1 i a])
      (Finset.sum_congr rfl fun a _ => by rw [hu.1 a j])
  · dsimp only
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro a _
      by_cases h : A p.2 a = 0
      · rw [h]; simp
      · rw [hu.2.1 (p.1, a) (by have := hA _ _ h; simp only; omega), mul_zero]
    · intro a _
      by_cases h : A p.1 a = 0
      · rw [h]; simp
      · rw [hu.2.1 (a, p.2) (by have := hA _ _ h; simp only; omega), mul_zero]
  · change ∑ a, B x a * u.2 a = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h : B x a = 0
    · rw [h, zero_mul]
    · rw [hu.2.2 a (by have := hB _ _ h; omega), mul_zero]

theorem symPiece_le (wt : ι → ℤ) (μ : ℤ) : symPiece wt μ ≤ tensorWeightPiece wt 2 μ := by
  rintro _ ⟨u, hu, rfl⟩
  rw [lin_apply, t2_apply]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
    (Submodule.sum_mem _ fun x _ => ?_)
  · by_cases h : v1Weight i + v1Weight j = μ
    · refine Submodule.smul_mem _ _ ?_
      have := mon_mem (wt := wt) (n := 2) (μ := μ) (w := [.inl i, .inl j]) rfl
        (by simpa [wwt, letterWeight] using h)
      simpa [mon, e1] using this
    · rw [hu.2.1 (i, j) h, zero_smul]; exact Submodule.zero_mem _
  · by_cases h : wt x = μ
    · refine Submodule.smul_mem _ _ ?_
      have := mon_mem (wt := wt) (n := 2) (μ := μ) (w := [.inr x]) rfl
        (by simpa [wwt, letterWeight] using h)
      simpa [mon] using this
    · rw [hu.2.2 x h, zero_smul]; exact Submodule.zero_mem _

theorem symWeightData (h : IsSl2WeightModule E F wt) :
    WeightData (derL (letterMatrix sl2E1 E)) (derL (letterMatrix sl2F1 F)) (symPiece wt) where
  fin μ := by
    have := finite_piece wt 2 m2 m2_range μ
    exact Submodule.finiteDimensional_of_le (symPiece_le wt μ)
  e μ x hx := by
    obtain ⟨u, hu, rfl⟩ := hx
    rw [derL_lin]
    exact ⟨_, symCoord_shift v1E h.2.1 hu, rfl⟩
  f μ x hx := by
    obtain ⟨u, hu, rfl⟩ := hx
    rw [derL_lin]
    exact ⟨_, symCoord_shift (c := -2) v1F (fun b a hb => by have := h.2.2 b a hb; omega) hu, rfl⟩
  h μ x hx := (weightData h 2 m2 m2_range).h μ x (symPiece_le wt μ hx)
  bdd := (weightData h 2 m2 m2_range).bdd.imp fun N hN μ hμ =>
    le_bot_iff.1 ((symPiece_le wt μ).trans (hN μ hμ).le)

variable {I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))}

/-- In a commutative quotient the symmetric elements already fill degree two. -/
theorem map_symPiece (hc : ∀ a b : FreeAlgebra ℂ (Fin 12 ⊕ ι), a * b - b * a ∈ I) (μ : ℤ) :
    (symPiece wt μ).map I.mkQ = (tensorWeightPiece wt 2 μ).map I.mkQ := by
  apply le_antisymm (Submodule.map_mono (symPiece_le wt μ))
  rw [piece_eq, Submodule.map_span_le]
  rintro _ ⟨w, ⟨hw, hwt⟩, rfl⟩
  obtain ⟨x, rfl⟩ := (m2_range w).1 hw
  classical
  rcases x with ⟨i, j⟩ | x
  · have hwt : v1Weight i + v1Weight j = μ := by simpa [wwt, m2, letterWeight] using hwt
    refine ⟨lin ι (fun p => (if p = (i, j) then 1 / 2 else 0) + if p = (j, i) then 1 / 2 else 0, 0),
      ⟨_, ⟨fun a b => ?_, fun p hp => ?_, fun _ _ => rfl⟩, rfl⟩, ?_⟩
    · simp only [Prod.mk.injEq]
      rw [add_comm]
      congr 1 <;> simp only [and_comm]
    · dsimp only
      rw [ite_eq_right, ite_eq_right, add_zero]
      · rintro rfl; exact hp (by rw [← hwt]; exact add_comm _ _)
      · rintro rfl; exact hp hwt
    · refine (Submodule.Quotient.eq I).2 ?_
      have e : lin ι (fun p => (if p = (i, j) then 1 / 2 else 0) + if p = (j, i) then 1 / 2 else 0, 0) =
          (1 / 2 : ℂ) • (e1 ι i * e1 ι j) + (1 / 2 : ℂ) • (e1 ι j * e1 ι i) := by
        rw [lin_apply, t2_apply]
        simp [add_smul, Finset.sum_add_distrib, ite_smul, Prod.mk.injEq, ite_and]
      have e2 : mon (m2 (.inl (i, j) : X2 ι)) = e1 ι i * e1 ι j := by simp [mon, m2, e1]
      have e3 : (1 / 2 : ℂ) • (e1 ι i * e1 ι j) + (1 / 2 : ℂ) • (e1 ι j * e1 ι i) -
          e1 ι i * e1 ι j = (1 / 2 : ℂ) • (e1 ι j * e1 ι i - e1 ι i * e1 ι j) := by
        module
      rw [e, e2, e3]
      exact Submodule.smul_mem _ _ (hc _ _)
  · have hwt : wt x = μ := by simpa [wwt, m2, letterWeight] using hwt
    refine ⟨lin ι (0, Pi.single x 1), ⟨_, ⟨fun _ _ => rfl, fun _ _ => rfl, fun y hy => ?_⟩, rfl⟩, ?_⟩
    · exact Pi.single_eq_of_ne (by rintro rfl; exact hy hwt) _
    · congr 1
      rw [lin_apply]
      simp [m2, mon, Pi.single_apply]

theorem s2_diff (k : ℕ) (hk : k < 16) : (s2 (k : ℤ) : ℤ) - s2 ((k : ℤ) + 2) = transferSym2V1 (k + 1) ∧
    s2 (-(k : ℤ)) = s2 k ∧ s2 (-((k : ℤ) + 2)) = s2 ((k : ℤ) + 2) := by
  have : ∀ k ∈ Finset.range 16, (s2 (k : ℤ) : ℤ) - s2 ((k : ℤ) + 2) = transferSym2V1 (k + 1) ∧
    s2 (-(k : ℤ)) = s2 k ∧ s2 (-((k : ℤ) + 2)) = s2 ((k : ℤ) + 2) := by decide +kernel
  exact this k (Finset.mem_range.2 hk)

theorem excess_le {s : ℕ → ℕ → ℤ} (h : IsSl2WeightModule E F wt) (hI : IsSl2InvariantIdeal E F I)
    (hc : ∀ a b : FreeAlgebra ℂ (Fin 12 ⊕ ι), a * b - b * a ∈ I)
    (hq : ∀ μ, (quotientWeightDim wt I 2 μ : ℤ) = characterWeightDim (s 2) μ) (k : ℕ) (hk : k < 16) :
    s 2 (k + 1) - transferSym2V1 (k + 1) ≤ (wcount wt k : ℤ) - wcount wt ((k : ℤ) + 2) ∧
    s 2 (k + 1) - transferSym2V1 (k + 1) ≤ (wcount wt (-(k : ℤ)) : ℤ) - wcount wt (-((k : ℤ) + 2)) := by
  have D := (symWeightData h).inf I (fun x hx => (hI.2 x hx).1) (fun x hx => (hI.2 x hx).2)
  have dim : ∀ μ, characterWeightDim (s 2) μ + finrank ℂ (symPiece wt μ ⊓ I : Submodule ℂ _) =
      s2 μ + wcount wt μ := by
    intro μ
    have := (symWeightData h).fin μ
    have h1 := finrank_map_mkQ (symPiece wt μ) I
    rw [map_symPiece hc, finrank_symPiece] at h1
    rw [← hq]
    unfold quotientWeightDim
    exact_mod_cast h1
  have hb : ∃ N : ℕ, ∀ μ : ℤ, μ < -(N : ℤ) → symPiece wt μ ⊓ I = ⊥ := by
    obtain ⟨N, hN⟩ := piece_eq_bot wt 2
    refine ⟨N, fun μ hμ => ?_⟩
    have h1 := hN μ (by rw [abs_of_neg (by omega)]; omega)
    exact le_bot_iff.1 (inf_le_left.trans ((symPiece_le wt μ).trans h1.le))
  obtain ⟨n1, n2, n3⟩ := s2_diff k hk
  have c := cwd_sub (s 2) k (by omega)
  have a1 := D.finrank_ker (μ := (k : ℤ)) (by omega)
  have a2 := (D.flip hb).finrank_ker (μ := (k : ℤ)) (by omega)
  have d1 := dim k; have d2 := dim ((k : ℤ) + 2); have d3 := dim (-(k : ℤ))
  have d4 := dim (-((k : ℤ) + 2))
  rw [cwd_neg] at d3 d4
  rw [n2] at d3; rw [n3] at d4
  constructor
  · omega
  · omega

theorem comm_bound {s : ℕ → ℕ → ℤ} (hs : Target s) (h : IsSl2WeightModule E F wt)
    (hI : IsSl2InvariantIdeal E F I)
    (hc : ∀ a b : FreeAlgebra ℂ (Fin 12 ⊕ ι), a * b - b * a ∈ I)
    (hq : ∀ μ, (quotientWeightDim wt I 2 μ : ℤ) = characterWeightDim (s 2) μ) :
    48 ≤ Fintype.card ι := by
  have key := excess_le (s := s) h hI hc hq
  have e15 := hs.excess 15 (by norm_num); have e11 := hs.excess 11 (by norm_num)
  have e9 := hs.excess 9 (by norm_num); have e7 := hs.excess 7 (by norm_num)
  have e3 := hs.excess 3 (by norm_num)
  norm_num at e15 e11 e9 e7 e3
  have k14 := key 14 (by norm_num); have k10 := key 10 (by norm_num)
  have k8 := key 8 (by norm_num); have k6 := key 6 (by norm_num); have k2 := key 2 (by norm_num)
  norm_num at k14 k10 k8 k6 k2
  have p := fun μ (hμ : -1 ≤ μ) => wcount_mono (μ := μ) h hμ
  have m := fun μ (hμ : -1 ≤ μ) => wcount_mono_neg (μ := μ) h hμ
  have p12 := p 12 (by norm_num); have p4 := p 4 (by norm_num); have p0 := p 0 (by norm_num)
  have m12 := m 12 (by norm_num); have m4 := m 4 (by norm_num)
  norm_num at p12 p4 p0 m12 m4
  have t := sum_wcount_le wt {-14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14}
  simp at t
  omega
end Comm

section Final
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ}
  {I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))}

theorem mem_range_of_low (hlow : ∀ x, wt x ≤ 1) {μ : ℤ} (hμ : 4 ≤ μ) {x}
    (hx : x ∈ tensorWeightPiece wt 2 μ) : x ∈ LinearMap.range (t2 ι) := by
  rw [piece_eq] at hx
  refine (Submodule.span_le.2 ?_) hx
  rintro _ ⟨w, ⟨hw, hwt⟩, rfl⟩
  obtain ⟨y, rfl⟩ := (m2_range w).1 hw
  rcases y with ⟨i, j⟩ | y
  · refine ⟨Pi.single (i, j) 1, ?_⟩
    rw [t2_apply]
    simp [Pi.single_apply, ite_and, m2, mon, e1]
  · have : wt y = μ := by simpa [wwt, m2, letterWeight] using hwt
    have := hlow y; omega

theorem no_low {s : ℕ → ℕ → ℤ} (hs : Target s) (h : IsSl2WeightModule E F wt)
    (hI : IsSl2InvariantIdeal E F I) (hlow : ∀ x, wt x ≤ 1) : ¬ MatchesThroughThree wt I s := by
  have z : ∀ μ : ℤ, 1 < μ → wcount wt μ = 0 := by
    intro μ hμ
    unfold wcount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have := hlow x; omega
  exact core hs h hI (fun x => (hlow x).trans (by norm_num))
    ((z 2 (by norm_num)).trans (z 4 (by norm_num)).symm)
    fun μ hμ x _ hx => mem_range_of_low hlow hμ hx

theorem mem_range_of_minimal (hm : IsMinimalExtension I) {μ : ℤ} {x} (hxI : x ∈ I)
    (hx : x ∈ tensorWeightPiece wt 2 μ) : x ∈ LinearMap.range (t2 ι) := by
  have hq : ∀ u, t2 ι u ∈ Submodule.span ℂ (Set.range fun p : Fin 12 × Fin 12 =>
      (FreeAlgebra.ι ℂ (.inl p.1) * FreeAlgebra.ι ℂ (.inl p.2) : FreeAlgebra ℂ (Fin 12 ⊕ ι))) := by
    intro u
    rw [t2_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  obtain ⟨u, rfl⟩ : ∃ u, lin ι u = x := by
    have hle : tensorWeightPiece wt 2 μ ≤ LinearMap.range (lin ι) := by
      rw [piece_eq, Submodule.span_le]
      rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
      obtain ⟨y, rfl⟩ := (m2_range w).1 hw
      rcases y with ⟨i, j⟩ | y
      · refine ⟨(Pi.single (i, j) 1, 0), ?_⟩
        rw [lin_apply, t2_apply]
        simp [Pi.single_apply, ite_and, m2, mon, e1]
      · refine ⟨(0, Pi.single y 1), ?_⟩
        rw [lin_apply]
        simp [m2, mon, Pi.single_apply]
    exact hle hx
  have h0 := hm u.2 (t2 ι u.1) (hq u.1) (by rw [← lin_apply]; exact hxI)
  exact ⟨u.1, by rw [lin_apply, h0]; simp⟩

theorem no_five_seven {s : ℕ → ℕ → ℤ} (hs : Target s) (h : IsSl2WeightModule E F wt)
    (hI : IsSl2InvariantIdeal E F I) (h6 : ∀ x, wt x ≤ 6)
    (h24 : (Finset.univ.filter fun x => wt x = 2).card = (Finset.univ.filter fun x => wt x = 4).card)
    (hm : IsMinimalExtension I) : ¬ MatchesThroughThree wt I s :=
  core hs h hI h6 h24 fun _ _ _ hxI hx => mem_range_of_minimal hm hxI hx
end Final

end DominoLefschetz.TransferIdeal
