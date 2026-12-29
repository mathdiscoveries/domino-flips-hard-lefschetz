/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.ExtendedStatements
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Derivations of the Free Algebra and an Elementary `sl_2` Weight Argument

Leibniz rule and commutators for `freeDerivation`, surjectivity of the raising operator on
nonnegative weights (`WeightData.surj`), and the resulting count of highest-weight vectors
(`WeightData.finrank_ker`). No complete reducibility is used.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.TransferIdeal
open DominoLefschetz.Statement Module

section Derivation
variable {α : Type} [Fintype α]

noncomputable def jet (M : Matrix α α ℂ) :
    FreeAlgebra ℂ α →ₐ[ℂ] Matrix (Fin 2) (Fin 2) (FreeAlgebra ℂ α) :=
  FreeAlgebra.lift ℂ (fun a : α =>
    (Matrix.of ![![FreeAlgebra.ι ℂ a, ∑ b : α, M b a • FreeAlgebra.ι ℂ b],
      ![0, FreeAlgebra.ι ℂ a]] : Matrix (Fin 2) (Fin 2) (FreeAlgebra ℂ α)))

theorem jet_entries (M : Matrix α α ℂ) (x : FreeAlgebra ℂ α) :
    jet M x 0 0 = x ∧ jet M x 1 0 = 0 ∧ jet M x 1 1 = x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  | grade1 a => simp [jet, FreeAlgebra.lift_ι_apply]
  | mul a b ha hb =>
    simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

theorem der_mul (M : Matrix α α ℂ) (x y : FreeAlgebra ℂ α) :
    freeDerivation M (x * y) = x * freeDerivation M y + freeDerivation M x * y := by
  change jet M (x * y) 0 1 = x * jet M y 0 1 + jet M x 0 1 * y
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (jet_entries M x).1, (jet_entries M y).2.2]

theorem der_ι (M : Matrix α α ℂ) (a : α) :
    freeDerivation M (FreeAlgebra.ι ℂ a) = ∑ b, M b a • FreeAlgebra.ι ℂ b := by
  simp [freeDerivation, FreeAlgebra.lift_ι_apply]

noncomputable def derL (M : Matrix α α ℂ) : FreeAlgebra ℂ α →ₗ[ℂ] FreeAlgebra ℂ α where
  toFun := freeDerivation M
  map_add' x y := by
    change jet M (x + y) 0 1 = jet M x 0 1 + jet M y 0 1
    rw [map_add]; rfl
  map_smul' c x := by
    change jet M (c • x) 0 1 = c • jet M x 0 1
    rw [map_smul]; rfl

theorem derL_apply (M : Matrix α α ℂ) (x) : derL M x = freeDerivation M x := rfl

theorem derL_mul (M : Matrix α α ℂ) (x y : FreeAlgebra ℂ α) :
    derL M (x * y) = x * derL M y + derL M x * y := der_mul M x y

theorem derL_ι (M : Matrix α α ℂ) (a : α) :
    derL M (FreeAlgebra.ι ℂ a) = ∑ b, M b a • FreeAlgebra.ι ℂ b := der_ι M a

theorem derL_one (M : Matrix α α ℂ) : derL M 1 = 0 := by
  change jet M 1 0 1 = 0
  rw [map_one]; simp

theorem derL_algebraMap (M : Matrix α α ℂ) (r : ℂ) :
    derL M (algebraMap ℂ (FreeAlgebra ℂ α) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, derL_one, smul_zero]

theorem derL_comm (A B : Matrix α α ℂ) (x : FreeAlgebra ℂ α) :
    derL A (derL B x) - derL B (derL A x) = derL (A * B - B * A) x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [derL_algebraMap]
  | grade1 a =>
    simp only [derL_ι, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => (A x a * B i x) • _),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    congr 2 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  | mul a b ha hb =>
    simp only [derL_mul, map_add]
    rw [← ha, ← hb]
    noncomm_ring
  | add a b ha hb => simp only [map_add, ← ha, ← hb]; abel

end Derivation

/-! abstract sl2 weight argument -/
section Weight
variable {M : Type} [AddCommGroup M] [Module ℂ M]

structure WeightData (E F : M →ₗ[ℂ] M) (W : ℤ → Submodule ℂ M) : Prop where
  fin : ∀ μ, FiniteDimensional ℂ (W μ)
  e : ∀ μ, ∀ u ∈ W μ, E u ∈ W (μ + 2)
  f : ∀ μ, ∀ u ∈ W μ, F u ∈ W (μ - 2)
  h : ∀ μ, ∀ u ∈ W μ, E (F u) - F (E u) = (μ : ℂ) • u
  bdd : ∃ N : ℕ, ∀ μ : ℤ, (N : ℤ) < μ → W μ = ⊥

variable {E F : M →ₗ[ℂ] M} {W : ℤ → Submodule ℂ M}

theorem WeightData.eq_zero (D : WeightData E F W) :
    ∀ (k : ℕ) (μ : ℤ) (c : ℤ) (u : M), 1 ≤ μ → c ≤ 0 → u ∈ W μ →
      (D.bdd.choose : ℤ) < μ + 2 * k → E (F u) = (c : ℂ) • u → u = 0 := by
  intro k
  induction k with
  | zero =>
    intro μ c u _ _ hu hk _
    have := D.bdd.choose_spec μ (by simpa using hk)
    rw [this] at hu; exact (Submodule.mem_bot ℂ).1 hu
  | succ k ih =>
    intro μ c u hμ hc hu hk hE
    have hfe : F (E u) = ((c - μ : ℤ) : ℂ) • u := by
      have h1 := D.h μ u hu
      rw [hE] at h1
      push_cast
      rw [sub_smul, ← h1]; abel
    have h0 : E u = 0 := by
      refine ih (μ + 2) (c - μ) (E u) (by omega) (by omega) (D.e μ u hu) (by push_cast at hk ⊢; linarith) ?_
      rw [hfe, map_smul]
    rw [h0, map_zero] at hfe
    have hne : ((c - μ : ℤ) : ℂ) ≠ 0 := by
      have : c - μ ≠ 0 := by omega
      exact_mod_cast this
    exact (smul_eq_zero.1 hfe.symm).resolve_left hne

theorem WeightData.surj (D : WeightData E F W) {μ : ℤ} (hμ : -1 ≤ μ) {v : M} (hv : v ∈ W (μ + 2)) :
    ∃ u ∈ W μ, E u = v := by
  have := D.fin (μ + 2)
  have hF : ∀ u ∈ W (μ + 2), F u ∈ W μ := fun u hu => by
    have := D.f _ u hu; rwa [add_sub_cancel_right] at this
  let T : W (μ + 2) →ₗ[ℂ] W (μ + 2) :=
    (E ∘ₗ F).restrict (fun u hu => D.e μ _ (hF u hu))
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h1 : E (F u.1) = 0 := congrArg Subtype.val hu
    exact Subtype.ext (D.eq_zero D.bdd.choose (μ + 2) 0 u.1 (by omega) le_rfl u.2 (by omega)
      (by rw [h1]; simp))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hT) ⟨v, hv⟩
  exact ⟨F u.1, hF _ u.2, congrArg Subtype.val hu⟩

theorem WeightData.finrank_ker (D : WeightData E F W) {μ : ℤ} (hμ : -1 ≤ μ) :
    finrank ℂ (W μ ⊓ LinearMap.ker E : Submodule ℂ M) + finrank ℂ (W (μ + 2)) = finrank ℂ (W μ) := by
  have := D.fin μ
  have := D.fin (μ + 2)
  let T : W μ →ₗ[ℂ] W (μ + 2) := E.restrict (D.e μ)
  have hs : LinearMap.range T = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨v, hv⟩
    obtain ⟨u, hu, h⟩ := D.surj hμ hv
    exact ⟨⟨u, hu⟩, Subtype.ext h⟩
  have h := LinearMap.finrank_range_add_finrank_ker T
  rw [hs, finrank_top] at h
  have e : LinearMap.ker T ≃ₗ[ℂ] (W μ ⊓ LinearMap.ker E : Submodule ℂ M) :=
    { toFun := fun u => ⟨u.1.1, u.1.2, congrArg Subtype.val u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨⟨u.1, u.2.1⟩, Subtype.ext u.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.finrank_eq]; omega

theorem WeightData.inf (D : WeightData E F W) (I : Submodule ℂ M) (hE : ∀ x ∈ I, E x ∈ I)
    (hF : ∀ x ∈ I, F x ∈ I) : WeightData E F (fun μ => W μ ⊓ I) where
  fin μ := by have := D.fin μ; exact Submodule.finiteDimensional_inf_left _ _
  e μ u hu := ⟨D.e μ u hu.1, hE u hu.2⟩
  f μ u hu := ⟨D.f μ u hu.1, hF u hu.2⟩
  h μ u hu := D.h μ u hu.1
  bdd := D.bdd.imp fun N h μ hμ => by rw [h μ hμ, bot_inf_eq]

theorem WeightData.flip (D : WeightData E F W) (hb : ∃ N : ℕ, ∀ μ : ℤ, μ < -(N : ℤ) → W μ = ⊥) :
    WeightData F E (fun μ => W (-μ)) where
  fin μ := D.fin _
  e μ u hu := by have := D.f _ u hu; rwa [show -(μ + 2) = -μ - 2 by ring]
  f μ u hu := by have := D.e _ u hu; rwa [show -(μ - 2) = -μ + 2 by ring]
  h μ u hu := by
    have := D.h _ u hu
    rw [← neg_sub, this]; push_cast; rw [neg_smul, neg_neg]
  bdd := hb.imp fun N h μ hμ => h _ (by omega)

theorem finrank_map_mkQ {M : Type} [AddCommGroup M] [Module ℂ M] (P I : Submodule ℂ M)
    [FiniteDimensional ℂ P] :
    finrank ℂ (Submodule.map I.mkQ P) + finrank ℂ (P ⊓ I : Submodule ℂ M) = finrank ℂ P := by
  have h := LinearMap.finrank_range_add_finrank_ker (I.mkQ.domRestrict P)
  rw [LinearMap.range_domRestrict] at h
  have e : LinearMap.ker (I.mkQ.domRestrict P) ≃ₗ[ℂ] (P ⊓ I : Submodule ℂ M) :=
    { toFun := fun u => ⟨u.1.1, u.1.2, (Submodule.Quotient.mk_eq_zero I).1 u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨⟨u.1, u.2.1⟩, (Submodule.Quotient.mk_eq_zero I).2 u.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.finrank_eq]; exact h

end Weight
end DominoLefschetz.TransferIdeal
