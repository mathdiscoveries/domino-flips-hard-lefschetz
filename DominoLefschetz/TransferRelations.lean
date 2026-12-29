/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.TransferLinear
public import DominoLefschetz.WordPieces

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# Both Placements of Quadratic Relations in Degree Three

Coordinate tensors as elements of the free algebra, and `gen11_mem`: an invariant ideal containing
the four quadratic highest-weight vectors contains all twelve tensors `transferGen11`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.TransferIdeal
open DominoLefschetz.Statement Module
variable {ι : Type}
/-- letter of `V₁` -/
noncomputable def e1 (ι : Type) (i : Fin 12) : FreeAlgebra ℂ (Fin 12 ⊕ ι) := FreeAlgebra.ι ℂ (.inl i)

noncomputable def t2 (ι : Type) : (Fin 12 × Fin 12 → ℂ) →ₗ[ℂ] FreeAlgebra ℂ (Fin 12 ⊕ ι) where
  toFun u := ∑ i, ∑ j, u (i, j) • (e1 ι i * e1 ι j)
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_smul, Finset.smul_sum]

noncomputable def t3 (ι : Type) : (Fin 12 × Fin 12 × Fin 12 → ℂ) →ₗ[ℂ] FreeAlgebra ℂ (Fin 12 ⊕ ι) where
  toFun u := ∑ i, ∑ j, ∑ k, u (i, j, k) • (e1 ι i * e1 ι j * e1 ι k)
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_smul, Finset.smul_sum]

theorem t2_apply (u) : t2 ι u = ∑ i, ∑ j, u (i, j) • (e1 ι i * e1 ι j) := rfl
theorem t3_apply (u) : t3 ι u = ∑ i, ∑ j, ∑ k, u (i, j, k) • (e1 ι i * e1 ι j * e1 ι k) := rfl

theorem sumE (k : Fin 12) (g : Fin 12 → ℂ) : ∑ a, ((sl2E1 k a : ℤ) : ℂ) * g a =
    if h : k.1 ≠ 8 ∧ k.1 + 1 < 12 then (sl2E1Step (k.1 + 1) : ℂ) * g ⟨k.1 + 1, h.2⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k.1 + 1, h.2⟩]
    · have : sl2E1 k ⟨k.1 + 1, h.2⟩ = sl2E1Step (k.1 + 1) :=
        ite_eq_left ⟨rfl, h.1, by omega⟩
      rw [this]
    · intro a _ ha
      have : sl2E1 k a = 0 := ite_eq_right fun hc => ha (Fin.ext hc.1.symm)
      rw [this]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun a _ => ?_
    have : sl2E1 k a = 0 := ite_eq_right fun hc => h ⟨hc.2.1, by have := a.2; omega⟩
    rw [this]; simp

theorem sumF (k : Fin 12) (g : Fin 12 → ℂ) : ∑ a, ((sl2F1 k a : ℤ) : ℂ) * g a =
    if k.1 ≠ 0 ∧ k.1 ≠ 9 then g ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩]
    · have : sl2F1 k ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ = 1 :=
        ite_eq_left ⟨by simp only; omega, by simp only; omega, by simp only; have := k.2; omega⟩
      rw [this]; simp
    · intro a _ ha
      have : sl2F1 k a = 0 := ite_eq_right fun hc => ha (Fin.ext (by simp only; omega))
      rw [this]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun a _ => ?_
    have : sl2F1 k a = 0 := ite_eq_right fun hc => h ⟨by omega, by omega⟩
    rw [this]; simp

section
variable [Fintype ι]

theorem derL_e1 (A : Matrix (Fin 12) (Fin 12) ℤ) (B : Matrix ι ι ℂ) (i : Fin 12) :
    derL (letterMatrix A B) (e1 ι i) = ∑ k, ((A k i : ℤ) : ℂ) • e1 ι k := by
  rw [e1, derL_ι, Fintype.sum_sum_type]
  simp [letterMatrix, e1]

theorem derL_t2 (A : Matrix (Fin 12) (Fin 12) ℤ) (B : Matrix ι ι ℂ) (u : Fin 12 × Fin 12 → ℂ) :
    derL (letterMatrix A B) (t2 ι u) = t2 ι (fun p =>
      ∑ a, ((A p.1 a : ℤ) : ℂ) * u (a, p.2) + ∑ a, ((A p.2 a : ℤ) : ℂ) * u (p.1, a)) := by
  simp only [t2_apply, map_sum, map_smul, derL_mul, derL_e1, smul_add, add_smul,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · simp only [Finset.sum_mul, Finset.smul_sum, Finset.sum_smul, smul_mul_assoc, smul_smul]
    refine Finset.sum_comm.trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.sum_comm)
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun i _ => by rw [mul_comm])
  · simp only [Finset.mul_sum, Finset.smul_sum, Finset.sum_smul, mul_smul_comm, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem derE_t2 (B : Matrix ι ι ℂ) (u : Fin 12 × Fin 12 → ℂ) :
    derL (letterMatrix sl2E1 B) (t2 ι u) = t2 ι (applyE2 u) := by
  rw [derL_t2]; congr 1; funext p
  rw [sumE p.1 fun a => u (a, p.2), sumE p.2 fun a => u (p.1, a)]; rfl

theorem derF_t2 (B : Matrix ι ι ℂ) (u : Fin 12 × Fin 12 → ℂ) :
    derL (letterMatrix sl2F1 B) (t2 ι u) = t2 ι (applyF2 u) := by
  rw [derL_t2]; congr 1; funext p
  rw [sumF p.1 fun a => u (a, p.2), sumF p.2 fun a => u (p.1, a)]; rfl

end

theorem t2_mul_e1 (u : Fin 12 × Fin 12 → ℂ) (v : Fin 12) :
    t2 ι u * e1 ι v = t3 ι (fun p => if p.2.2 = v then u (p.1, p.2.1) else 0) := by
  simp [t2_apply, t3_apply, Finset.sum_mul, ite_smul]

theorem e1_mul_t2 (u : Fin 12 × Fin 12 → ℂ) (v : Fin 12) :
    e1 ι v * t2 ι u = t3 ι (fun p => if p.1 = v then u (p.2.1, p.2.2) else 0) := by
  simp only [t2_apply, t3_apply, Finset.mul_sum, ite_smul, zero_smul]
  symm
  rw [Finset.sum_eq_single v]
  · simp [mul_assoc]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ v) h

variable [Fintype ι]

/-- `E` on the cubic part, by one Leibniz step from the quadratic part. -/
theorem derE_t3 (B : Matrix ι ι ℂ) (T : Fin 12 × Fin 12 × Fin 12 → ℂ) :
    derL (letterMatrix sl2E1 B) (t3 ι T) = t3 ι (applyE3 T) := by
  have h1 : t3 ι T = ∑ v, t2 ι (fun p => T (p.1, p.2, v)) * e1 ι v := by
    simp only [t2_mul_e1, ← map_sum]
    congr 1; funext p
    simp
  have h2 : ∀ v, derL (letterMatrix sl2E1 B) (t2 ι (fun p => T (p.1, p.2, v)) * e1 ι v) =
      t3 ι (fun p => (((sl2E1 p.2.2 v : ℤ) : ℂ) * T (p.1, p.2.1, v)) +
        if p.2.2 = v then applyE2 (fun p => T (p.1, p.2, v)) (p.1, p.2.1) else 0) := by
    intro v
    rw [derL_mul, derE_t2, derL_e1, t2_mul_e1, Finset.mul_sum]
    simp only [mul_smul_comm, t2_mul_e1, ← map_smul, ← map_sum, ← map_add]
    congr 1; funext p
    simp
  rw [h1, map_sum]
  simp only [h2, ← map_sum]
  congr 1; funext p
  simp only [Finset.sum_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sumE p.2.2 fun a => T (p.1, p.2.1, a), add_comm]
  rfl

section Ideal
variable {E F : Matrix ι ι ℂ} {I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))}

theorem iterF2_mem (hI : IsSl2InvariantIdeal E F I) {u : Fin 12 × Fin 12 → ℂ} (hu : t2 ι u ∈ I)
    (r : ℕ) : t2 ι (iterF2 r u) ∈ I := by
  induction r with
  | zero => exact hu
  | succ r ih =>
    have := (hI.2 _ ih).2
    rwa [← derL_apply, derF_t2] at this

theorem RV_mem (hI : IsSl2InvariantIdeal E F I) {u : Fin 12 × Fin 12 → ℂ} (hu : t2 ι u ∈ I)
    (l : List (ℕ × ℕ × ℤ)) : t3 ι (tensorCG_RV l u) ∈ I := by
  induction l with
  | nil =>
    have : tensorCG_RV [] u = (0 : Fin 12 × Fin 12 × Fin 12 → ℂ) := rfl
    rw [this, map_zero]; exact Submodule.zero_mem _
  | cons t l ih =>
    have h : tensorCG_RV (t :: l) u =
        (fun p : Fin 12 × Fin 12 × Fin 12 =>
          if p.2.2.1 = t.2.1 then (t.2.2 : ℂ) * iterF2 t.1 u (p.1, p.2.1) else 0) +
          tensorCG_RV l u := by
      funext p; simp [tensorCG_RV]
    rw [h, map_add]
    refine Submodule.add_mem _ ?_ ih
    by_cases hv : t.2.1 < 12
    · have e : (fun p : Fin 12 × Fin 12 × Fin 12 =>
          if p.2.2.1 = t.2.1 then (t.2.2 : ℂ) * iterF2 t.1 u (p.1, p.2.1) else 0) =
          (t.2.2 : ℂ) • fun p => if p.2.2 = ⟨t.2.1, hv⟩ then iterF2 t.1 u (p.1, p.2.1) else 0 := by
        funext p; simp [Fin.ext_iff]
      rw [e, map_smul, ← t2_mul_e1]
      exact Submodule.smul_mem _ _ (hI.1 _ _ (iterF2_mem hI hu _)).2
    · have e : (fun p : Fin 12 × Fin 12 × Fin 12 =>
          if p.2.2.1 = t.2.1 then (t.2.2 : ℂ) * iterF2 t.1 u (p.1, p.2.1) else 0) = 0 := by
        funext p; exact ite_eq_right (by intro h; exact hv (lt_of_eq_of_lt h.symm p.2.2.2))
      rw [e, map_zero]; exact Submodule.zero_mem _

theorem VR_mem (hI : IsSl2InvariantIdeal E F I) {u : Fin 12 × Fin 12 → ℂ} (hu : t2 ι u ∈ I)
    (l : List (ℕ × ℕ × ℤ)) : t3 ι (tensorCG_VR l u) ∈ I := by
  induction l with
  | nil =>
    have : tensorCG_VR [] u = (0 : Fin 12 × Fin 12 × Fin 12 → ℂ) := rfl
    rw [this, map_zero]; exact Submodule.zero_mem _
  | cons t l ih =>
    have h : tensorCG_VR (t :: l) u =
        (fun p : Fin 12 × Fin 12 × Fin 12 =>
          if p.1.1 = t.1 then (t.2.2 : ℂ) * iterF2 t.2.1 u (p.2.1, p.2.2) else 0) +
          tensorCG_VR l u := by
      funext p; simp [tensorCG_VR]
    rw [h, map_add]
    refine Submodule.add_mem _ ?_ ih
    by_cases hv : t.1 < 12
    · have e : (fun p : Fin 12 × Fin 12 × Fin 12 =>
          if p.1.1 = t.1 then (t.2.2 : ℂ) * iterF2 t.2.1 u (p.2.1, p.2.2) else 0) =
          (t.2.2 : ℂ) • fun p => if p.1 = ⟨t.1, hv⟩ then iterF2 t.2.1 u (p.2.1, p.2.2) else 0 := by
        funext p; simp [Fin.ext_iff]
      rw [e, map_smul, ← e1_mul_t2]
      exact Submodule.smul_mem _ _ (hI.1 _ _ (iterF2_mem hI hu _)).1
    · have e : (fun p : Fin 12 × Fin 12 × Fin 12 =>
          if p.1.1 = t.1 then (t.2.2 : ℂ) * iterF2 t.2.1 u (p.2.1, p.2.2) else 0) = 0 := by
        funext p; exact ite_eq_right (by intro h; exact hv (lt_of_eq_of_lt h.symm p.1.2))
      rw [e, map_zero]; exact Submodule.zero_mem _

theorem gen11_mem (hI : IsSl2InvariantIdeal E F I) {a0 a1 a2 b0 b1 b2 c0 c1 : ℂ}
    (h13 : t2 ι relHW13 ∈ I) (h11 : t2 ι (relHW11 a0 a1 a2) ∈ I)
    (h7 : t2 ι (relHW7 b0 b1 b2) ∈ I) (h5 : t2 ι (relHW5 c0 c1) ∈ I) (g : Fin 12) :
    t3 ι (transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g) ∈ I := by
  fin_cases g
  · exact RV_mem hI h13 _
  · exact RV_mem hI h13 _
  · exact RV_mem hI h11 _
  · exact RV_mem hI h11 _
  · exact RV_mem hI h7 _
  · exact RV_mem hI h5 _
  · exact VR_mem hI h13 _
  · exact VR_mem hI h13 _
  · exact VR_mem hI h11 _
  · exact VR_mem hI h11 _
  · exact VR_mem hI h7 _
  · exact VR_mem hI h5 _
end Ideal
end DominoLefschetz.TransferIdeal
