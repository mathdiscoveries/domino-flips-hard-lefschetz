/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.TransferCharacters

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# A Degree-Three Obstruction for Quotients by Invariant Ideals

`core` is the counting argument of Theorem 14 for an invariant ideal of `T(V_1 ⊕ W_2)`, where
`W_2` is a finite-dimensional `sl_2(ℂ)`-module given in a basis of weight vectors. It assumes that
all weights of `W_2` are at most `6`, that weights `2` and `4` occur equally often in its weight
basis, and that the degree-two elements of the ideal of each weight at least `4` lie in `V_1 ⊗ V_1`.
If the quotient had the target characters, that of degree two would force relations of highest
weights `12`, `10`, `6`, `4` in the ideal. Both placements of these relations in degree three
would give more highest-weight vectors of weight `10` in the ideal than the character of degree three
allows.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.TransferIdeal
open DominoLefschetz.Statement Module

section Inj
variable {ι : Type}

theorem t2_injective : Function.Injective (t2 ι) := by
  have h : LinearIndependent ℂ (fun p : Fin 12 × Fin 12 => mon (m2 (.inl p : X2 ι))) :=
    linearIndependent_mon.comp _ (m2_inj.comp Sum.inl_injective)
  have h2 := h.fintypeLinearCombination_injective
  have e : ⇑(t2 ι) = ⇑(Fintype.linearCombination ℂ fun p : Fin 12 × Fin 12 =>
      mon (m2 (.inl p : X2 ι))) := by
    funext u
    rw [Fintype.linearCombination_apply, Fintype.sum_prod_type]
    simp [t2_apply, m2, mon, e1]
  rw [e]; exact h2

theorem t3_injective : Function.Injective (t3 ι) := by
  have h : LinearIndependent ℂ (fun p : Fin 12 × Fin 12 × Fin 12 => mon (m3 (.inl p : X3 ι))) :=
    linearIndependent_mon.comp _ (m3_inj.comp Sum.inl_injective)
  have h2 := h.fintypeLinearCombination_injective
  have e : ⇑(t3 ι) = ⇑(Fintype.linearCombination ℂ fun p : Fin 12 × Fin 12 × Fin 12 =>
      mon (m3 (.inl p : X3 ι))) := by
    funext u
    rw [Fintype.linearCombination_apply, Fintype.sum_prod_type]
    simp [t3_apply, m3, mon, e1, Fintype.sum_prod_type, mul_assoc]
  rw [e]; exact h2

theorem t3_mem {wt : ι → ℤ} {μ : ℤ} {T : Fin 12 × Fin 12 × Fin 12 → ℂ}
    (h : ∀ p, T p ≠ 0 → v1Weight p.1 + v1Weight p.2.1 + v1Weight p.2.2 = μ) :
    t3 ι T ∈ tensorWeightPiece wt 3 μ := by
  rw [t3_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => ?_
  by_cases h0 : T (i, j, k) = 0
  · rw [h0, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    have := mon_mem (wt := wt) (n := 3) (μ := μ) (w := [.inl i, .inl j, .inl k]) rfl (by
      have := h _ h0
      simp only [wwt, letterWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Sum.elim_inl]
      linarith)
    simpa [mon, e1, mul_assoc] using this

variable [Fintype ι] [DecidableEq ι]

theorem t2_support {wt : ι → ℤ} {μ : ℤ} {u : Fin 12 × Fin 12 → ℂ}
    (h : t2 ι u ∈ tensorWeightPiece wt 2 μ) (p : Fin 12 × Fin 12)
    (hp : v1Weight p.1 + v1Weight p.2 ≠ μ) : u p = 0 := by
  have hd : (Matrix.diagonal fun a : Fin 12 ⊕ ι => (letterWeight wt a : ℂ)) =
      letterMatrix sl2H1 (Matrix.diagonal fun x => (wt x : ℂ)) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [letterMatrix, sl2H1, letterWeight]
      · simp [letterMatrix, sl2H1, hij]
    · simp [letterMatrix]
    · simp [letterMatrix]
    · by_cases hij : i = j
      · subst hij; simp [letterMatrix, letterWeight]
      · simp [letterMatrix, hij]
  have h1 := derL_diagonal h
  rw [hd, derL_t2, ← map_smul] at h1
  have h2 := congrFun (t2_injective h1) p
  have hs : ∀ (k : Fin 12) (g : Fin 12 → ℂ), ∑ a, ((sl2H1 k a : ℤ) : ℂ) * g a =
      (v1Weight k : ℂ) * g k := by
    intro k g
    rw [Finset.sum_eq_single k]
    · simp [sl2H1]
    · intro a _ ha; simp [sl2H1, Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp only [hs p.1 fun a => u (a, p.2), hs p.2 fun a => u (p.1, a), Pi.smul_apply,
    smul_eq_mul] at h2
  have h3 : ((v1Weight p.1 + v1Weight p.2 - μ : ℤ) : ℂ) * u p = 0 := by
    push_cast; linear_combination h2
  refine (mul_eq_zero.1 h3).resolve_left ?_
  exact_mod_cast sub_ne_zero.2 hp
end Inj

/-! ### linear families -/
noncomputable def r11 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 12 × Fin 12 → ℂ) where
  toFun a := relHW11 (a 0) (a 1) (a 2)
  map_add' a b := by
    funext p; simp only [relHW11, Pi.add_apply]; split <;> ring
  map_smul' c a := by
    funext p; simp only [relHW11, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split <;> ring
noncomputable def r7 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 12 × Fin 12 → ℂ) where
  toFun a := relHW7 (a 0) (a 1) (a 2)
  map_add' a b := by
    funext p; simp only [relHW7, Pi.add_apply]; split <;> ring
  map_smul' c a := by
    funext p; simp only [relHW7, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split <;> ring
noncomputable def r5 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 12 × Fin 12 → ℂ) where
  toFun a := relHW5 (a 0) (a 1)
  map_add' a b := by
    funext p; simp only [relHW5, Pi.add_apply]; split <;> ring
  map_smul' c a := by
    funext p; simp only [relHW5, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split <;> ring

theorem iterF2_add (r : ℕ) (u v : Fin 12 × Fin 12 → ℂ) :
    iterF2 r (u + v) = iterF2 r u + iterF2 r v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change applyF2 (iterF2 r (u + v)) = applyF2 (iterF2 r u) + applyF2 (iterF2 r v)
    rw [ih]; funext p
    simp only [applyF2, Pi.add_apply]; split_ifs <;> ring
theorem iterF2_smul (r : ℕ) (c : ℂ) (u : Fin 12 × Fin 12 → ℂ) :
    iterF2 r (c • u) = c • iterF2 r u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change applyF2 (iterF2 r (c • u)) = c • applyF2 (iterF2 r u)
    rw [ih]; funext p
    simp only [applyF2, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

noncomputable def RVl (l : List (ℕ × ℕ × ℤ)) :
    (Fin 12 × Fin 12 → ℂ) →ₗ[ℂ] (Fin 12 × Fin 12 × Fin 12 → ℂ) where
  toFun := tensorCG_RV l
  map_add' u v := by
    funext p
    induction l with
    | nil => simp [tensorCG_RV]
    | cons t l ih =>
      simp only [tensorCG_RV, List.map_cons, List.sum_cons, iterF2_add, Pi.add_apply] at ih ⊢
      rw [ih]; split_ifs <;> ring
  map_smul' c u := by
    funext p
    induction l with
    | nil => simp [tensorCG_RV]
    | cons t l ih =>
      simp only [tensorCG_RV, List.map_cons, List.sum_cons, iterF2_smul, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply] at ih ⊢
      rw [ih]; split_ifs <;> ring
noncomputable def VRl (l : List (ℕ × ℕ × ℤ)) :
    (Fin 12 × Fin 12 → ℂ) →ₗ[ℂ] (Fin 12 × Fin 12 × Fin 12 → ℂ) where
  toFun := tensorCG_VR l
  map_add' u v := by
    funext p
    induction l with
    | nil => simp [tensorCG_VR]
    | cons t l ih =>
      simp only [tensorCG_VR, List.map_cons, List.sum_cons, iterF2_add, Pi.add_apply] at ih ⊢
      rw [ih]; split_ifs <;> ring
  map_smul' c u := by
    funext p
    induction l with
    | nil => simp [tensorCG_VR]
    | cons t l ih =>
      simp only [tensorCG_VR, List.map_cons, List.sum_cons, iterF2_smul, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply] at ih ⊢
      rw [ih]; split_ifs <;> ring

/-- coefficients: eight scalars, left and right `[7]` blocks, left and right `[5]` blocks -/
abbrev Coef : Type := (Fin 8 → ℂ) × ((Fin 3 → ℂ) × (Fin 3 → ℂ)) × ((Fin 2 → ℂ) × (Fin 2 → ℂ))

noncomputable def G (a : Fin 3 → ℂ) (g : Fin 12) : Fin 12 × Fin 12 × Fin 12 → ℂ :=
  transferGen11 (a 0) (a 1) (a 2) 0 0 0 0 0 g

noncomputable def comb (a : Fin 3 → ℂ) : Coef →ₗ[ℂ] (Fin 12 × Fin 12 × Fin 12 → ℂ) where
  toFun x := x.1 0 • G a 0 + x.1 1 • G a 1 + x.1 2 • G a 2 + x.1 3 • G a 3 +
    RVl [(0, 2, 15), (1, 1, -35), (2, 0, 28)] (r7 x.2.1.1) +
    RVl [(0, 1, -1), (1, 0, 2)] (r5 x.2.2.1) +
    x.1 4 • G a 6 + x.1 5 • G a 7 + x.1 6 • G a 8 + x.1 7 • G a 9 +
    VRl [(0, 2, 28), (1, 1, -35), (2, 0, 15)] (r7 x.2.1.2) +
    VRl [(0, 1, -2), (1, 0, 1)] (r5 x.2.2.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, map_add]; abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul, map_smul,
      RingHom.id_apply, smul_add]

theorem comb_injective {a : Fin 3 → ℂ} (ha : a ≠ 0) : Function.Injective (comb a) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, ⟨b, b'⟩, ⟨c, c'⟩⟩ h
  have ha' : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (by funext i; fin_cases i <;> simp [hc])
  obtain ⟨⟨h0, h1, h2, h3, h6, h7, h8, h9⟩, ⟨hb0, hb1, hb2⟩, ⟨hb0', hb1', hb2'⟩, ⟨hc0, hc1⟩,
    hc0', hc1'⟩ := gen11_kernel (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (b' 0) (b' 1) (b' 2)
      (c 0) (c 1) (c' 0) (c' 1) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) ha'
      (fun p => congrFun h p)
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · funext i; fin_cases i <;> assumption
  · funext i; fin_cases i <;> assumption
  · funext i; fin_cases i <;> assumption
  · funext i; fin_cases i <;> assumption
  · funext i; fin_cases i <;> assumption

theorem gen_props (a0 a1 a2 b0 b1 b2 c0 c1 : ℂ) (g : Fin 12) :
    applyE3 (transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g) = 0 ∧
    ∀ p, transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g p ≠ 0 →
      v1Weight p.1 + v1Weight p.2.1 + v1Weight p.2.2 = 10 :=
  ⟨funext fun p => (transfer_sl2_chevalley_and_hw11_generators.2 a0 a1 a2 b0 b1 b2 c0 c1 g p).1,
    fun p => (transfer_sl2_chevalley_and_hw11_generators.2 a0 a1 a2 b0 b1 b2 c0 c1 g p).2⟩

section Main
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ}
  {I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))}

/-- highest-weight vectors of weight `μ` in degree `n` of the ideal -/
noncomputable def hw (E : Matrix ι ι ℂ) (wt : ι → ℤ) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι)))
    (n : ℕ) (μ : ℤ) : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι)) :=
  (tensorWeightPiece wt n μ ⊓ I) ⊓ LinearMap.ker (derL (letterMatrix sl2E1 E))

theorem hw_finite {X : Type} [Finite X] (n : ℕ) (m : X → List (Fin 12 ⊕ ι))
    (hm : ∀ w, wdeg w = n ↔ ∃ x, m x = w) (μ : ℤ) : FiniteDimensional ℂ (hw E wt I n μ) := by
  have := finite_piece wt n m hm μ
  exact Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_left)

theorem hw_count {X : Type} [Finite X] (h : IsSl2WeightModule E F wt)
    (hI : IsSl2InvariantIdeal E F I) (n : ℕ) (m : X → List (Fin 12 ⊕ ι))
    (hm : ∀ w, wdeg w = n ↔ ∃ x, m x = w) {μ ν : ℤ} (hμ : -1 ≤ μ)
    (hν : μ + 2 = ν) :
    finrank ℂ (hw E wt I n μ) + finrank ℂ (tensorWeightPiece wt n ν) +
        quotientWeightDim wt I n μ =
      finrank ℂ (tensorWeightPiece wt n μ) + quotientWeightDim wt I n ν := by
  subst hν
  have D := (weightData h n m hm).inf I (fun x hx => (hI.2 x hx).1) (fun x hx => (hI.2 x hx).2)
  have h1 := D.finrank_ker hμ
  have f1 := finite_piece wt n m hm μ
  have f2 := finite_piece wt n m hm (μ + 2)
  have h2 := finrank_map_mkQ (tensorWeightPiece wt n μ) I
  have h3 := finrank_map_mkQ (tensorWeightPiece wt n (μ + 2)) I
  unfold hw quotientWeightDim
  omega

/-- a highest-weight vector lying in `V₁ V₁` -/
theorem hw_two (hmin : ∀ μ : ℤ, 4 ≤ μ → ∀ x ∈ I, x ∈ tensorWeightPiece wt 2 μ →
      x ∈ LinearMap.range (t2 ι)) {μ : ℤ} (hμ : 4 ≤ μ) {x} (hx : x ∈ hw E wt I 2 μ) :
    ∃ u, t2 ι u = x ∧ (∀ p, v1Weight p.1 + v1Weight p.2 ≠ μ → u p = 0) ∧
      ∀ p, applyE2 u p = 0 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  obtain ⟨u, rfl⟩ := hmin μ hμ x h2 h1
  refine ⟨u, rfl, t2_support h1, fun p => ?_⟩
  have h3 : derL (letterMatrix sl2E1 E) (t2 ι u) = 0 := h3
  rw [derE_t2] at h3
  exact congrFun (t2_injective (h3.trans (map_zero _).symm)) p

theorem core {s : ℕ → ℕ → ℤ} (hs : Target s) (h : IsSl2WeightModule E F wt)
    (hI : IsSl2InvariantIdeal E F I) (h6 : ∀ x, wt x ≤ 6) (h24 : wcount wt 2 = wcount wt 4)
    (hmin : ∀ μ : ℤ, 4 ≤ μ → ∀ x ∈ I, x ∈ tensorWeightPiece wt 2 μ → x ∈ LinearMap.range (t2 ι))
    (hq : MatchesThroughThree wt I s) : False := by
  have wz : ∀ μ : ℤ, 6 < μ → wcount wt μ = 0 := by
    intro μ hμ
    unfold wcount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have := h6 x; omega
  have q2 := hq 2 (by norm_num) (by norm_num)
  have q3 := hq 3 (by norm_num) (by norm_num)
  have d2 : ∀ μ, finrank ℂ (tensorWeightPiece wt 2 μ) = c2 μ + wcount wt μ := finrank_two wt
  obtain ⟨n14, n12, n10, n8, n6, n4⟩ := c2_values
  -- the four multiplicities in degree two
  have k12 : finrank ℂ (hw E wt I 2 12) = 1 := by
    have e := hw_count h hI 2 m2 m2_range (μ := 12) (ν := 14) (by norm_num)
      (by norm_num)
    have c := cwd_sub (s 2) 12 (by norm_num)
    norm_num at c
    rw [d2, d2, n12, n14, wz 12 (by norm_num), wz 14 (by norm_num)] at e
    have a1 := q2 12; have a2 := q2 14
    rw [hs.h13] at c; omega
  have k10 : finrank ℂ (hw E wt I 2 10) = 1 := by
    have e := hw_count h hI 2 m2 m2_range (μ := 10) (ν := 12) (by norm_num)
      (by norm_num)
    have c := cwd_sub (s 2) 10 (by norm_num)
    norm_num at c
    rw [d2, d2, n12, n10, wz 12 (by norm_num), wz 10 (by norm_num)] at e
    have a1 := q2 12; have a2 := q2 10
    rw [hs.h11] at c; omega
  have k6 : finrank ℂ (hw E wt I 2 6) = 1 + wcount wt 6 := by
    have e := hw_count h hI 2 m2 m2_range (μ := 6) (ν := 8) (by norm_num)
      (by norm_num)
    have c := cwd_sub (s 2) 6 (by norm_num)
    norm_num at c
    rw [d2, d2, n8, n6, wz 8 (by norm_num)] at e
    have a1 := q2 8; have a2 := q2 6
    rw [hs.h7] at c; omega
  have k4 : finrank ℂ (hw E wt I 2 4) + wcount wt 6 = 1 + wcount wt 4 := by
    have e := hw_count h hI 2 m2 m2_range (μ := 4) (ν := 6) (by norm_num)
      (by norm_num)
    have c := cwd_sub (s 2) 4 (by norm_num)
    norm_num at c
    rw [d2, d2, n4, n6] at e
    have a1 := q2 4; have a2 := q2 6
    rw [hs.h5] at c; omega
  -- the multiplicity of [11] in degree three
  have k3 : finrank ℂ (hw E wt I 3 10) = 11 + 2 * wcount wt 2 := by
    have e := hw_count h hI 3 m3 m3_range (μ := 10) (ν := 12) (by norm_num)
      (by norm_num)
    have c := cwd_sub (s 3) 10 (by norm_num)
    norm_num at c
    have d3 : ∀ μ, finrank ℂ (tensorWeightPiece wt 3 μ) =
      c3 μ + 2 * ∑ i : Fin 12, wcount wt (μ - v1Weight i) := finrank_three wt
    have s10 : ∑ i : Fin 12, wcount wt (10 - v1Weight i) =
        wcount wt 2 + wcount wt 4 + wcount wt 6 := by
      simp [Fin.sum_univ_succ, v1Weight, wz]; ring
    have s12 : ∑ i : Fin 12, wcount wt (12 - v1Weight i) = wcount wt 4 + wcount wt 6 := by
      simp [Fin.sum_univ_succ, v1Weight, wz]
    rw [d3, d3, s10, s12, c3_values] at e
    have a1 := q3 10; have a2 := q3 12
    rw [hs.h311] at c; omega
  -- the [13] relation
  have m13 : t2 ι relHW13 ∈ I := by
    have := hw_finite (E := E) (wt := wt) (I := I) 2 m2 m2_range
    obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := hw E wt I 2 12)).1 (by omega)
    obtain ⟨u, hu, hsu, he⟩ := hw_two hmin (by norm_num) x.2
    obtain ⟨k, hue⟩ : ∃ k : ℂ, u = k • relHW13 := ⟨_, hw12_eq hsu he⟩
    have h0 : k ≠ 0 := by
      rintro rfl
      exact hx (Subtype.ext (by rw [← hu, hue, zero_smul, map_zero]; rfl))
    have : t2 ι relHW13 = k⁻¹ • x.1 := by
      rw [← hu, hue, map_smul, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [this]; exact Submodule.smul_mem _ _ x.2.1.2
  -- the [11] relation
  obtain ⟨a, ha, m11⟩ : ∃ a : Fin 3 → ℂ, a ≠ 0 ∧ t2 ι (relHW11 (a 0) (a 1) (a 2)) ∈ I := by
    have := hw_finite (E := E) (wt := wt) (I := I) 2 m2 m2_range
    obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := hw E wt I 2 10)).1 (by omega)
    obtain ⟨u, hu, hsu, he⟩ := hw_two hmin (by norm_num) x.2
    have hue := hw10_eq hsu he
    refine ⟨![-u (0, 3) / 4, u (0, 9), u (9, 0)], ?_, ?_⟩
    · intro h0
      apply hx
      apply Subtype.ext
      rw [← hu, hue]
      have := map_zero r11
      rw [← h0] at this
      change t2 ι (r11 ![-u (0, 3) / 4, u (0, 9), u (9, 0)]) = 0
      rw [this, map_zero]
    · change t2 ι (relHW11 (-u (0, 3) / 4) (u (0, 9)) (u (9, 0))) ∈ I
      rw [← hue, hu]; exact x.2.1.2
  -- the [7] and [5] relations
  let B : Submodule ℂ (Fin 3 → ℂ) := I.comap (t2 ι ∘ₗ r7)
  let C : Submodule ℂ (Fin 2 → ℂ) := I.comap (t2 ι ∘ₗ r5)
  have hB : 1 + wcount wt 6 ≤ finrank ℂ B := by
    rw [← k6]
    refine (Submodule.finrank_mono (t := B.map (t2 ι ∘ₗ r7)) ?_).trans (Submodule.finrank_map_le _ _)
    intro x hx
    obtain ⟨u, hu, hsu, he⟩ := hw_two hmin (by norm_num) hx
    have hue := hw6_eq hsu he
    have e : (t2 ι ∘ₗ r7) ![-u (0, 5) / 14, u (2, 9), u (9, 2)] = x := by
      rw [← hu]; conv_rhs => rw [hue]
      rfl
    exact ⟨_, by change (t2 ι ∘ₗ r7) _ ∈ I; rw [e]; exact hx.1.2, e⟩
  have hC : finrank ℂ (hw E wt I 2 4) ≤ finrank ℂ C := by
    refine (Submodule.finrank_mono (t := C.map (t2 ι ∘ₗ r5)) ?_).trans (Submodule.finrank_map_le _ _)
    intro x hx
    obtain ⟨u, hu, hsu, he⟩ := hw_two hmin (by norm_num) hx
    have hue := hw4_eq hsu he
    have e : (t2 ι ∘ₗ r5) ![u (0, 6) / 28, u (9, 9)] = x := by
      rw [← hu]; conv_rhs => rw [hue]
      rfl
    exact ⟨_, by change (t2 ι ∘ₗ r5) _ ∈ I; rw [e]; exact hx.1.2, e⟩
  -- both placements inside the ideal
  let D : Submodule ℂ Coef := (⊤ : Submodule ℂ (Fin 8 → ℂ)).prod ((B.prod B).prod (C.prod C))
  have hle : D.map (t3 ι ∘ₗ comb a) ≤ hw E wt I 3 10 := by
    rintro _ ⟨⟨x, ⟨b, b'⟩, ⟨c, c'⟩⟩, ⟨-, ⟨hb, hb'⟩, ⟨hc, hc'⟩⟩, rfl⟩
    have z7 : t2 ι (relHW7 0 0 0) ∈ I := by
      have : t2 ι (r7 0) ∈ I := by rw [map_zero, map_zero]; exact I.zero_mem
      exact this
    have z5 : t2 ι (relHW5 0 0) ∈ I := by
      have : t2 ι (r5 0) ∈ I := by rw [map_zero, map_zero]; exact I.zero_mem
      exact this
    have key : ∀ a0 a1 a2 b0 b1 b2 c0 c1 : ℂ, t2 ι (relHW11 a0 a1 a2) ∈ I →
        t2 ι (relHW7 b0 b1 b2) ∈ I → t2 ι (relHW5 c0 c1) ∈ I → ∀ g,
        t3 ι (transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g) ∈ hw E wt I 3 10 := by
      intro a0 a1 a2 b0 b1 b2 c0 c1 h1 h2 h3 g
      have hp := gen_props a0 a1 a2 b0 b1 b2 c0 c1 g
      refine ⟨⟨t3_mem hp.2, gen11_mem hI m13 h1 h2 h3 g⟩, ?_⟩
      change derL (letterMatrix sl2E1 E) (t3 ι (transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g)) = 0
      rw [derE_t3, hp.1, map_zero]
    have hG : ∀ g, t3 ι (G a g) ∈ hw E wt I 3 10 := key _ _ _ _ _ _ _ _ m11 z7 z5
    have g4 := key _ _ _ _ _ _ _ _ m11 hb z5 4
    have g10 := key _ _ _ _ _ _ _ _ m11 hb' z5 10
    have g5 := key _ _ _ _ _ _ _ _ m11 z7 hc 5
    have g11 := key _ _ _ _ _ _ _ _ m11 z7 hc' 11
    simp only [LinearMap.comp_apply, comb, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul]
    have sm := fun (c : ℂ) g => Submodule.smul_mem (hw E wt I 3 10) c (hG g)
    exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
      (add_mem (sm _ _) (sm _ _)) (sm _ _)) (sm _ _)) g4) g5) (sm _ _)) (sm _ _)) (sm _ _))
      (sm _ _)) g10) g11
  have f3 := hw_finite (E := E) (wt := wt) (I := I) 3 m3 m3_range 10
  have h1 := Submodule.finrank_mono hle
  have hinj : Function.Injective (t3 ι ∘ₗ comb a) := by
    rw [LinearMap.coe_comp]; exact t3_injective.comp (comb_injective ha)
  have h2 : finrank ℂ (D.map (t3 ι ∘ₗ comb a)) = finrank ℂ D :=
    (Submodule.equivMapOfInjective _ hinj D).finrank_eq.symm
  have h3 : finrank ℂ D = 8 + ((finrank ℂ B + finrank ℂ B) + (finrank ℂ C + finrank ℂ C)) := by
    have e : D ≃ₗ[ℂ] (⊤ : Submodule ℂ (Fin 8 → ℂ)) × ((B × B) × (C × C)) :=
      { toFun := fun x => (⟨x.1.1, trivial⟩, (⟨x.1.2.1.1, x.2.2.1.1⟩, ⟨x.1.2.1.2, x.2.2.1.2⟩),
          (⟨x.1.2.2.1, x.2.2.2.1⟩, ⟨x.1.2.2.2, x.2.2.2.2⟩))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨(y.1.1, (y.2.1.1.1, y.2.1.2.1), (y.2.2.1.1, y.2.2.2.1)),
          ⟨trivial, ⟨y.2.1.1.2, y.2.1.2.2⟩, ⟨y.2.2.1.2, y.2.2.2.2⟩⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq]
    simp [Module.finrank_prod]
  omega
end Main
