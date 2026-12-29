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
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Beyond-Baseline Strengthening of `DominoLefschetz` (Draft 2)

Purely additive pure-kernel Lean 4 formalization extending the baseline library
(`Defs`, `TheoremA`, `TheoremD`, `MarkovWords`) with zero edits to baseline modules:

1. **Theorem F1 (Universal `2s`-Cube Product Identity `(★_{2s})` & `B_3` 2-Torsion):**
   - `three_cube_squared_cross_ratio`: Squared cross-ratio constancy over any integral domain.
   - `b3_two_torsion_counterexample`: Explicit `{±1}` solution of `(S)` on `B_3` violating
     unsquared constancy, certifying the index-`2^t` elementary `2`-torsion phenomenon.
   - `cube_edgeProd_monomial`: Global monomial factorization `π(K₀ + S, x) = f_x ∏_{y ∈ S} r_{x,y}`
     inside any Boolean cube `K₀ + 2^C` over any linear ordered field with `π > 0`.
   - `theorem_F1_twoS_cube_identity` & `theorem_F1_twoS_cube_pos_nogo`: Universal `2s`-cube
     transversal identity `(★_{2s})` and sign-obstruction criterion for **all** `s : ℕ`.
2. **Corollary B2 (Coboundary Power-Rank Invariance & `4 × 4` Plaquette-Weight Refutation):**
   - `weightedU_pow_eq_conj` & `corollary_B2_weightedU_ker_iff`: Exact rank-`r` kernel
     invariance of `(weightedU a)^d` for every nonvanishing join-irreducible weighting `a : P → Rˣ`.
   - `plainU_4x4_ker_r4`, `plainU_4x4_ker_r2`, and `corollary_B2_no_plaquette_HL_4x4`:
     Pure-kernel certification of the explicit `4 × 4` mirror-antisymmetric kernel vectors at
     `r = 4` (`U^2 : V_4 → V_6`) and `r = 2` (`U^6 : V_2 → V_8`), proving no plaquette or
     height-layer weighting can restore Hard Lefschetz on `L(4, 4)`.
3. **All-`(m, n)` Transpose Duality, Theorem G2 (`U_tc`), & Proposition G1(1) (`U_sd` Refutation):**
   - `transposePosetIso` & `transposeIdealIso`: Involutive order anti-isomorphisms
     `DominoPoset m n ≃o (DominoPoset n m)ᵒᵈ` and `OrderIdeal (DominoPoset m n) ≃o
     (OrderIdeal (DominoPoset n m))ᵒᵈ` for all `m, n ≥ 3`, `Even (m * n)`.
   - `rank_symmetry_even_square`: All even squares `m × m` (`m ≥ 4`, `Even m`) are rank-symmetric.
   - `theorem_G2_Utc_transpose_covariant`: Exact all-`(m, n)` transpose covariance
     `U_tc(n, m) = τ U_tc(m, n)ᵀ τ⁻¹`.
   - `prop_G1_Usd_discrepancy` & `prop_G1_Usd_not_transpose_covariant_3x4`: Exact discrepancy
     formula and explicit `3 × 4` counterexample refuting transpose covariance of `U_sd`.
4. **All-`k ≥ 2` Width-3 Enumeration (`OEIS A001835`), Poset Width, Rank Symmetry, Exact
   `q`-Recurrence, and Unconditional All-`k ≥ 2` Rank-Unimodality of `L(3, 2k)`.**
5. **Proposition H2 (Ternary Boolean-Fiber Realization `U_k`) & Theorem H1 (All-`k ≥ 2`
   Negation-Paired SCD No-Go on `L(3, 2k)`).**
6. **Unconditional Arbitrary-Matrix `sl_2` & SCD Obstructions on `HalfColumnPoset k` (`k ≥ 2`).**

Strict scope fence: every board theorem requires `3 ≤ m`, `3 ≤ n`, `Even (m * n)`, and `2 ≤ k`
for `3 × 2k`. Pure-kernel axioms only (zero `sorry`, zero `native_decide`, zero `set_option`).
-/

@[expose] public section

namespace DominoLefschetz

open Finset OrderIdeal

/-! ## 1. Theorem F1: Squared 3-Cube Constancy, `B_3` 2-Torsion, and Universal `2s`-Cube Identity -/

section TheoremF1

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- **Squared 3-Cube Cross-Ratio Constancy (`three_cube_squared_cross_ratio`):**
Over **any** integral domain `R`, if a cover-supported `sl_2` triple `(E, F)` has nonzero edge
products on cover edges, then the 6 square-rule equations `(S)` on any Boolean 3-cube
`K₀ + 2^{x, y, z}` force the **squared** cross-ratio identity
`(π({y, z}, x) * π(∅, x))² = (π({y}, x) * π({z}, x))²` (even without positivity). -/
theorem three_cube_squared_cross_ratio {R : Type*} [CommRing R] [IsDomain R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (hnz : ∀ I J : OrderIdeal P, Covers I J → edgeProd E F I J ≠ 0)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
    {x y z : P} (hxC : x ∈ C) (hyC : y ∈ C) (hzC : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (edgeProd E F (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
      edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x})) ^ 2 =
    (edgeProd E F (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
      edgeProd E F (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) ^ 2 := by
  have eq_yx : ({y, x} : Finset P) = {x, y} := by ext w; simp [or_comm]
  have eq_zx : ({z, x} : Finset P) = {x, z} := by ext w; simp [or_comm]
  have eq_zy : ({z, y} : Finset P) = {y, z} := by ext w; simp [or_comm]
  have eq_xzy : ({x, z, y} : Finset P) = {x, y, z} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have eq_yxz : ({y, x, z} : Finset P) = {x, y, z} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have eq_zxy : ({z, x, y} : Finset P) = {x, y, z} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  let I0 := cubeIdeal K₀ C hC ∅
  let Ix := cubeIdeal K₀ C hC {x}
  let Iy := cubeIdeal K₀ C hC {y}
  let Iz := cubeIdeal K₀ C hC {z}
  let Ixy := cubeIdeal K₀ C hC {x, y}
  let Ixz := cubeIdeal K₀ C hC {x, z}
  let Iyz := cubeIdeal K₀ C hC {y, z}
  let Ixyz := cubeIdeal K₀ C hC {x, y, z}
  have h1 : edgeProd E F I0 Ix * edgeProd E F I0 Iy =
      edgeProd E F Iy Ixy * edgeProd E F Ix Ixy := by
    simpa [I0, Ix, Iy, Ixy] using cubeIdeal_square htriple K₀ hC (empty_subset C)
      hxC hyC (notMem_empty x) (notMem_empty y) hxy
  have h2 : edgeProd E F I0 Ix * edgeProd E F I0 Iz =
      edgeProd E F Iz Ixz * edgeProd E F Ix Ixz := by
    simpa [I0, Ix, Iz, Ixz] using cubeIdeal_square htriple K₀ hC (empty_subset C)
      hxC hzC (notMem_empty x) (notMem_empty z) hxz
  have h3 : edgeProd E F I0 Iy * edgeProd E F I0 Iz =
      edgeProd E F Iz Iyz * edgeProd E F Iy Iyz := by
    simpa [I0, Iy, Iz, Iyz] using cubeIdeal_square htriple K₀ hC (empty_subset C)
      hyC hzC (notMem_empty y) (notMem_empty z) hyz
  have h4 : edgeProd E F Ix Ixy * edgeProd E F Ix Ixz =
      edgeProd E F Ixz Ixyz * edgeProd E F Ixy Ixyz := by
    have hsub : ({x} : Finset P) ⊆ C := singleton_subset_iff.mpr hxC
    have h := cubeIdeal_square htriple K₀ hC hsub hyC hzC
      (by simp [hxy.symm]) (by simp [hxz.symm]) hyz
    simpa [Ix, Ixy, Ixz, Ixyz, eq_yx, eq_zx, eq_yxz] using h
  have h5 : edgeProd E F Iy Ixy * edgeProd E F Iy Iyz =
      edgeProd E F Iyz Ixyz * edgeProd E F Ixy Ixyz := by
    have hsub : ({y} : Finset P) ⊆ C := singleton_subset_iff.mpr hyC
    have h := cubeIdeal_square htriple K₀ hC hsub hxC hzC
      (by simp [hxy]) (by simp [hyz.symm]) hxz
    simpa [Iy, Ixy, Iyz, Ixyz, eq_zy, eq_xzy] using h
  have h6 : edgeProd E F Iz Ixz * edgeProd E F Iz Iyz =
      edgeProd E F Iyz Ixyz * edgeProd E F Ixz Ixyz := by
    have hsub : ({z} : Finset P) ⊆ C := singleton_subset_iff.mpr hzC
    have h := cubeIdeal_square htriple K₀ hC hsub hxC hyC
      (by simp [hxz]) (by simp [hyz]) hxy
    simpa [Iz, Ixz, Iyz, Ixyz] using h
  have hfac_ne :
      edgeProd E F I0 Iy * edgeProd E F I0 Iz *
        edgeProd E F Ix Ixy * edgeProd E F Ix Ixz *
        edgeProd E F Iy Iyz * edgeProd E F Iz Iyz *
        edgeProd E F Ixy Ixyz * edgeProd E F Ixz Ixyz ≠ 0 := by
    have hcov_0y : Covers I0 Iy := by
      simpa [I0, Iy] using cubeIdeal_covers K₀ hC (empty_subset C) hyC (notMem_empty y)
    have hcov_0z : Covers I0 Iz := by
      simpa [I0, Iz] using cubeIdeal_covers K₀ hC (empty_subset C) hzC (notMem_empty z)
    have hcov_x_xy : Covers Ix Ixy := by
      have h := cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hxC) hyC (by simp [hxy.symm])
      simpa [Ix, Ixy, eq_yx] using h
    have hcov_x_xz : Covers Ix Ixz := by
      have h := cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hxC) hzC (by simp [hxz.symm])
      simpa [Ix, Ixz, eq_zx] using h
    have hcov_y_yz : Covers Iy Iyz := by
      have h := cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hyC) hzC (by simp [hyz.symm])
      simpa [Iy, Iyz, eq_zy] using h
    have hcov_z_yz : Covers Iz Iyz := by
      simpa [Iz, Iyz] using cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hzC) hyC (by simp [hyz])
    have hcov_xy_xyz : Covers Ixy Ixyz := by
      have hsub : ({x, y} : Finset P) ⊆ C := by
        intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
      have h := cubeIdeal_covers K₀ hC hsub hzC (by simp [hxz.symm, hyz.symm])
      simpa [Ixy, Ixyz, eq_zxy] using h
    have hcov_xz_xyz : Covers Ixz Ixyz := by
      have hsub : ({x, z} : Finset P) ⊆ C := by
        intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
      have h := cubeIdeal_covers K₀ hC hsub hyC (by simp [hxy.symm, hyz])
      simpa [Ixz, Ixyz, eq_yxz] using h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (hnz _ _ hcov_0y) (hnz _ _ hcov_0z))
        (hnz _ _ hcov_x_xy)) (hnz _ _ hcov_x_xz))
      (hnz _ _ hcov_y_yz)) (hnz _ _ hcov_z_yz))
      (hnz _ _ hcov_xy_xyz)) (hnz _ _ hcov_xz_xyz)
  have hprod :
      (edgeProd E F Iyz Ixyz * edgeProd E F I0 Ix) ^ 2 *
        (edgeProd E F I0 Iy * edgeProd E F I0 Iz *
          edgeProd E F Ix Ixy * edgeProd E F Ix Ixz *
          edgeProd E F Iy Iyz * edgeProd E F Iz Iyz *
          edgeProd E F Ixy Ixyz * edgeProd E F Ixz Ixyz) =
      (edgeProd E F Iy Ixy * edgeProd E F Iz Ixz) ^ 2 *
        (edgeProd E F I0 Iy * edgeProd E F I0 Iz *
          edgeProd E F Ix Ixy * edgeProd E F Ix Ixz *
          edgeProd E F Iy Iyz * edgeProd E F Iz Iyz *
          edgeProd E F Ixy Ixyz * edgeProd E F Ixz Ixyz) := by
    calc
      (edgeProd E F Iyz Ixyz * edgeProd E F I0 Ix) ^ 2 *
          (edgeProd E F I0 Iy * edgeProd E F I0 Iz *
            edgeProd E F Ix Ixy * edgeProd E F Ix Ixz *
            edgeProd E F Iy Iyz * edgeProd E F Iz Iyz *
            edgeProd E F Ixy Ixyz * edgeProd E F Ixz Ixyz)
        = (edgeProd E F I0 Ix * edgeProd E F I0 Iy) *
          (edgeProd E F I0 Ix * edgeProd E F I0 Iz) *
          (edgeProd E F Iyz Ixyz * edgeProd E F Ixy Ixyz) *
          (edgeProd E F Iyz Ixyz * edgeProd E F Ixz Ixyz) *
          (edgeProd E F Ix Ixy * edgeProd E F Ix Ixz) *
          (edgeProd E F Iz Iyz * edgeProd E F Iy Iyz) := by ring
      _ = (edgeProd E F Iy Ixy * edgeProd E F Ix Ixy) *
          (edgeProd E F Iz Ixz * edgeProd E F Ix Ixz) *
          (edgeProd E F Iy Ixy * edgeProd E F Iy Iyz) *
          (edgeProd E F Iz Ixz * edgeProd E F Iz Iyz) *
          (edgeProd E F Ixz Ixyz * edgeProd E F Ixy Ixyz) *
          (edgeProd E F I0 Iy * edgeProd E F I0 Iz) := by
            rw [h1, h2, ← h5, ← h6, h4, ← h3]
      _ = (edgeProd E F Iy Ixy * edgeProd E F Iz Ixz) ^ 2 *
          (edgeProd E F I0 Iy * edgeProd E F I0 Iz *
            edgeProd E F Ix Ixy * edgeProd E F Ix Ixz *
            edgeProd E F Iy Iyz * edgeProd E F Iz Iyz *
            edgeProd E F Ixy Ixyz * edgeProd E F Ixz Ixyz) := by ring
  exact mul_right_cancel₀ hfac_ne hprod

/-- Discrete 3-element antichain poset whose Birkhoff lattice `OrderIdeal B3Atom` is the
Boolean 3-cube `B_3 = 2^{0, 1, 2}`. -/
structure B3Atom where
  idx : Fin 3
  deriving DecidableEq

instance : Fintype B3Atom :=
  Fintype.ofEquiv (Fin 3) ⟨B3Atom.mk, B3Atom.idx, fun _ => rfl, fun _ => rfl⟩

instance : PartialOrder B3Atom where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

instance : DecidableRel (· ≤ · : B3Atom → B3Atom → Prop) :=
  fun a b => inferInstanceAs (Decidable (a = b))

/-- Sign assignment `ε ∈ {±1}^E` on `B_3`: `-1` on the 3 top-layer cover edges into `⊤`,
`+1` on the other 9 cover edges. -/
def b3Sign (_I J : OrderIdeal B3Atom) : ℤ :=
  if J = ⊤ then -1 else 1

/-- **Theorem F1(1) 2-Torsion Separation (`b3_two_torsion_counterexample`):**
On the Boolean 3-cube `B_3 = OrderIdeal B3Atom`, `b3Sign` takes values in `{±1}`, satisfies all 6
square-rule equations `(S)`, yet violates unsquared 3-cube cross-ratio constancy
(`ε({1,2}, {0,1,2}) * ε(∅, {0}) = -1 ≠ 1 = ε({1}, {0,1}) * ε({2}, {0,2})`), proving that
positivity (or torsion-freeness) is strictly necessary in Theorem F1(1). -/
theorem b3_two_torsion_counterexample :
    (∀ I J : OrderIdeal B3Atom, b3Sign I J = 1 ∨ b3Sign I J = -1) ∧
    (∀ (K : OrderIdeal B3Atom) (x y : B3Atom) (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
      let Kx := K.ins x hx
      let Ky := K.ins y hy
      let Kxy := Kx.ins y (addable_ins_of_ne hx hy hxy)
      b3Sign K Kx * b3Sign K Ky = b3Sign Ky Kxy * b3Sign Kx Kxy) ∧
    (let C : Finset B3Atom := Finset.univ
     let hC : ∀ w ∈ C, (⊥ : OrderIdeal B3Atom).addable w :=
       fun w _ => ⟨notMem_bot w, fun z hz => absurd hz (by rintro ⟨rfl, hne⟩; exact hne rfl)⟩
     let a0 : B3Atom := ⟨0⟩
     let a1 : B3Atom := ⟨1⟩
     let a2 : B3Atom := ⟨2⟩
     b3Sign (cubeIdeal ⊥ C hC {a1, a2}) (cubeIdeal ⊥ C hC {a0, a1, a2}) *
       b3Sign (cubeIdeal ⊥ C hC ∅) (cubeIdeal ⊥ C hC {a0}) ≠
     b3Sign (cubeIdeal ⊥ C hC {a1}) (cubeIdeal ⊥ C hC {a0, a1}) *
       b3Sign (cubeIdeal ⊥ C hC {a2}) (cubeIdeal ⊥ C hC {a0, a2})) := by
  refine ⟨fun I J => by unfold b3Sign; split_ifs <;> simp, ?_, ?_⟩
  · intro K x y hx hy hxy
    dsimp only
    unfold b3Sign
    have hne_x : K.ins x hx ≠ ⊤ := by
      intro heq
      have hy_top : y ∈ (⊤ : OrderIdeal B3Atom) := mem_univ y
      rw [← heq, ← mem_carrier, ins_carrier, mem_insert] at hy_top
      rcases hy_top with rfl | hyK
      · exact hxy rfl
      · exact hy.1 hyK
    have hne_y : K.ins y hy ≠ ⊤ := by
      intro heq
      have hx_top : x ∈ (⊤ : OrderIdeal B3Atom) := mem_univ x
      rw [← heq, ← mem_carrier, ins_carrier, mem_insert] at hx_top
      rcases hx_top with rfl | hxK
      · exact hxy rfl
      · exact hx.1 hxK
    simp only [hne_x, hne_y, ↓reduceIte, mul_one]
    split_ifs <;> ring
  · dsimp only
    unfold b3Sign
    have h012 : cubeIdeal (⊥ : OrderIdeal B3Atom) Finset.univ
        (fun w _ => ⟨notMem_bot w, fun z hz => absurd hz (by rintro ⟨rfl, hne⟩; exact hne rfl)⟩)
        {⟨0⟩, ⟨1⟩, ⟨2⟩} = ⊤ := by
      apply OrderIdeal.ext_mem
      intro z
      simp only [← mem_carrier, cubeIdeal, bot_carrier, empty_union, inter_univ, top_carrier,
        mem_univ, iff_true, mem_insert, mem_singleton]
      rcases z with ⟨i⟩
      fin_cases i <;> simp
    have h0 : cubeIdeal (⊥ : OrderIdeal B3Atom) Finset.univ
        (fun w _ => ⟨notMem_bot w, fun z hz => absurd hz (by rintro ⟨rfl, hne⟩; exact hne rfl)⟩)
        {⟨0⟩} ≠ ⊤ := by
      intro heq
      have h1 : (⟨1⟩ : B3Atom) ∈ (⊤ : OrderIdeal B3Atom) := mem_univ _
      rw [← heq] at h1
      simp [← mem_carrier, cubeIdeal] at h1
    have h01 : cubeIdeal (⊥ : OrderIdeal B3Atom) Finset.univ
        (fun w _ => ⟨notMem_bot w, fun z hz => absurd hz (by rintro ⟨rfl, hne⟩; exact hne rfl)⟩)
        {⟨0⟩, ⟨1⟩} ≠ ⊤ := by
      intro heq
      have h2 : (⟨2⟩ : B3Atom) ∈ (⊤ : OrderIdeal B3Atom) := mem_univ _
      rw [← heq] at h2
      simp [← mem_carrier, cubeIdeal] at h2
    have h02 : cubeIdeal (⊥ : OrderIdeal B3Atom) Finset.univ
        (fun w _ => ⟨notMem_bot w, fun z hz => absurd hz (by rintro ⟨rfl, hne⟩; exact hne rfl)⟩)
        {⟨0⟩, ⟨2⟩} ≠ ⊤ := by
      intro heq
      have h1 : (⟨1⟩ : B3Atom) ∈ (⊤ : OrderIdeal B3Atom) := mem_univ _
      rw [← heq] at h1
      simp [← mem_carrier, cubeIdeal] at h1
    simp [h012, h0, h01, h02]

/-- Base edge product `f_x = π(K₀, K₀ + {x})` inside a Boolean cube `K₀ + 2^C`. -/
def cubeBase {R : Type*} [CommRing R]
    (E F : Matrix (OrderIdeal P) (OrderIdeal P) R)
    (K₀ : OrderIdeal P) (C : Finset P) (hC : ∀ w ∈ C, K₀.addable w) (x : P) : R :=
  edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x})

/-- Cross-ratio `r_{x, y} = π(K₀ + {y}, K₀ + {x, y}) / π(K₀, K₀ + {x})` inside a Boolean cube. -/
def cubeRatio {R : Type*} [Field R]
    (E F : Matrix (OrderIdeal P) (OrderIdeal P) R)
    (K₀ : OrderIdeal P) (C : Finset P) (hC : ∀ w ∈ C, K₀.addable w) (x y : P) : R :=
  edgeProd E F (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) /
    cubeBase E F K₀ C hC x

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem cubeBase_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R}
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < edgeProd E F I J)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
    {x : P} (hxC : x ∈ C) :
    0 < cubeBase E F K₀ C hC x := by
  unfold cubeBase
  exact hpos _ _ (by simpa using cubeIdeal_covers K₀ hC (empty_subset C) hxC (notMem_empty x))

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem cubeRatio_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R}
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < edgeProd E F I J)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
    {x y : P} (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y) :
    0 < cubeRatio E F K₀ C hC x y := by
  unfold cubeRatio
  refine div_pos ?_ (cubeBase_pos hpos K₀ hC hxC)
  exact hpos _ _ (by
    simpa using cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hyC) hxC (by simp [hxy]))

theorem cubeRatio_mul_symm {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < edgeProd E F I J)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
    {x y : P} (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y) :
    cubeRatio E F K₀ C hC x y * cubeRatio E F K₀ C hC y x = 1 := by
  have hfx := ne_of_gt (cubeBase_pos hpos K₀ hC hxC)
  have hfy := ne_of_gt (cubeBase_pos hpos K₀ hC hyC)
  have hsq := cubeIdeal_square htriple K₀ hC (empty_subset C) hxC hyC
    (notMem_empty x) (notMem_empty y) hxy
  have eq_yx : ({y, x} : Finset P) = {x, y} := by ext w; simp [or_comm]
  unfold cubeRatio cubeBase at *
  simp only [insert_empty_eq] at hsq
  rw [eq_yx, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hfx hfy)]
  exact hsq.symm

/-- **Monomial Factorization on Arbitrary Boolean Cubes (`cube_edgeProd_monomial`):**
Over any linear ordered field `R` with `π > 0`, inside any Boolean cube `K₀ + 2^C`, every interior
cover edge `(K₀ + S) ⋖ (K₀ + S ∪ {x})` (`S ⊆ C`, `x ∈ C \ S`) has exact monomial product
`π(K₀ + S, K₀ + S ∪ {x}) = f_x * ∏_{y ∈ S} r_{x, y}`. -/
theorem cube_edgeProd_monomial {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < edgeProd E F I J)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w) :
    ∀ {S : Finset P}, S ⊆ C → ∀ {x : P}, x ∈ C → x ∉ S →
      edgeProd E F (cubeIdeal K₀ C hC S) (cubeIdeal K₀ C hC (insert x S)) =
        cubeBase E F K₀ C hC x * ∏ y ∈ S, cubeRatio E F K₀ C hC x y := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ x _ _
    simp [cubeBase]
  | @insert y S hyS ih =>
    intro hsub x hxC hx_not
    have hyC : y ∈ C := hsub (mem_insert_self y S)
    have hS_sub : S ⊆ C := Subset.trans (subset_insert y S) hsub
    have hxy : x ≠ y := fun h => hx_not (h ▸ mem_insert_self y S)
    have hxS : x ∉ S := fun h => hx_not (mem_insert_of_mem h)
    rw [prod_insert hyS]
    have hstep : ∀ {T : Finset P}, T ⊆ C → y ∈ C → y ∉ T → x ∉ T →
        edgeProd E F (cubeIdeal K₀ C hC (insert y T)) (cubeIdeal K₀ C hC (insert x (insert y T))) =
        edgeProd E F (cubeIdeal K₀ C hC T) (cubeIdeal K₀ C hC (insert x T)) *
          cubeRatio E F K₀ C hC x y := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ _ _ _
        have hfx := ne_of_gt (cubeBase_pos hpos K₀ hC hxC)
        simp only [insert_empty_eq]
        change edgeProd E F (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) =
          cubeBase E F K₀ C hC x * cubeRatio E F K₀ C hC x y
        unfold cubeRatio
        rw [mul_div_cancel₀ _ hfx]
      | @insert z T hzT ihT =>
        intro hTsub _ hy_not hx_notT
        have hzC : z ∈ C := hTsub (mem_insert_self z T)
        have hT' : T ⊆ C := Subset.trans (subset_insert z T) hTsub
        have hyz : y ≠ z := fun h => hy_not (h ▸ mem_insert_self z T)
        have hxz : x ≠ z := fun h => hx_notT (h ▸ mem_insert_self z T)
        have hyT : y ∉ T := fun h => hy_not (mem_insert_of_mem h)
        have hxT : x ∉ T := fun h => hx_notT (mem_insert_of_mem h)
        let K₁ := cubeIdeal K₀ C hC T
        have hC₁ : ∀ w ∈ ({x, y, z} : Finset P), K₁.addable w := by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact cubeIdeal_addable K₀ hC hT' hxC hxT
          · exact cubeIdeal_addable K₀ hC hT' hyC hyT
          · exact cubeIdeal_addable K₀ hC hT' hzC hzT
        have hcr := three_cube_cross_ratio htriple hpos K₁ hC₁
          (by simp : x ∈ ({x, y, z} : Finset P))
          (by simp : y ∈ ({x, y, z} : Finset P))
          (by simp : z ∈ ({x, y, z} : Finset P)) hxy hxz hyz
        have hcube_eq : ∀ U : Finset P, U ⊆ ({x, y, z} : Finset P) →
            cubeIdeal K₁ {x, y, z} hC₁ U = cubeIdeal K₀ C hC (U ∪ T) := by
          intro U hU
          have hUT : U ∪ T ⊆ C := union_subset (fun w hw => by
            have := hU hw; simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl | rfl <;> assumption) hT'
          apply OrderIdeal.ext
          rw [cubeIdeal_carrier_of_subset K₁ hC₁ hU, cubeIdeal_carrier_of_subset K₀ hC hUT]
          dsimp only [K₁]
          rw [cubeIdeal_carrier_of_subset K₀ hC hT']
          ext w; simp only [mem_union]; tauto
        have h_yz : cubeIdeal K₁ {x, y, z} hC₁ {y, z} =
            cubeIdeal K₀ C hC (insert y (insert z T)) := by
          rw [hcube_eq {y, z} (by intro w hw; simp at hw ⊢; tauto)]
          congr 1; ext w; simp
        have h_xyz : cubeIdeal K₁ {x, y, z} hC₁ {x, y, z} =
            cubeIdeal K₀ C hC (insert x (insert y (insert z T))) := by
          rw [hcube_eq {x, y, z} Subset.rfl]
          congr 1; ext w; simp
        have h_0 : cubeIdeal K₁ {x, y, z} hC₁ ∅ = cubeIdeal K₀ C hC T := by
          rw [hcube_eq ∅ (empty_subset _)]; simp
        have h_x : cubeIdeal K₁ {x, y, z} hC₁ {x} = cubeIdeal K₀ C hC (insert x T) := by
          rw [hcube_eq {x} (by intro w hw; simp at hw ⊢; tauto)]; simp
        have h_y : cubeIdeal K₁ {x, y, z} hC₁ {y} = cubeIdeal K₀ C hC (insert y T) := by
          rw [hcube_eq {y} (by intro w hw; simp at hw ⊢; tauto)]; simp
        have h_xy : cubeIdeal K₁ {x, y, z} hC₁ {x, y} =
            cubeIdeal K₀ C hC (insert x (insert y T)) := by
          rw [hcube_eq {x, y} (by intro w hw; simp at hw ⊢; tauto)]
          congr 1; ext w; simp
        have h_z : cubeIdeal K₁ {x, y, z} hC₁ {z} = cubeIdeal K₀ C hC (insert z T) := by
          rw [hcube_eq {z} (by intro w hw; simp at hw ⊢; tauto)]; simp
        have h_xz : cubeIdeal K₁ {x, y, z} hC₁ {x, z} =
            cubeIdeal K₀ C hC (insert x (insert z T)) := by
          rw [hcube_eq {x, z} (by intro w hw; simp at hw ⊢; tauto)]
          congr 1; ext w; simp
        rw [h_yz, h_xyz, h_0, h_x, h_y, h_xy, h_z, h_xz] at hcr
        have hih_y := ihT hT' hyC hyT hxT
        have hpos_0x : 0 < edgeProd E F (cubeIdeal K₀ C hC T) (cubeIdeal K₀ C hC (insert x T)) :=
          hpos _ _ (cubeIdeal_covers K₀ hC hT' hxC hxT)
        rw [hih_y] at hcr
        have hne_0x := ne_of_gt hpos_0x
        have hmul :
            edgeProd E F (cubeIdeal K₀ C hC (insert y (insert z T)))
              (cubeIdeal K₀ C hC (insert x (insert y (insert z T)))) *
              edgeProd E F (cubeIdeal K₀ C hC T) (cubeIdeal K₀ C hC (insert x T)) =
            (edgeProd E F (cubeIdeal K₀ C hC (insert z T))
              (cubeIdeal K₀ C hC (insert x (insert z T))) * cubeRatio E F K₀ C hC x y) *
              edgeProd E F (cubeIdeal K₀ C hC T) (cubeIdeal K₀ C hC (insert x T)) := by
          rw [hcr]; ring
        exact mul_right_cancel₀ hne_0x hmul
    rw [hstep hS_sub hyC hyS hxS, ih hS_sub hxC hxS]
    ring

/-- Transversal `s`-subset `S(T) = {if T t then a t else b t | t : Fin s}` of `2s` paired
antichain elements `a, b : Fin s → P`. -/
def transSet {s : ℕ} (a b : Fin s → P) (T : Fin s → Bool) : Finset P :=
  Finset.univ.image (fun t : Fin s => if T t then a t else b t)

/-- Positive transversal weight `w(T) = ∏_{t : T t = true} r(a t, b t)` in `Theorem F1(2)`. -/
def transWeight {R : Type*} [Field R]
    (E F : Matrix (OrderIdeal P) (OrderIdeal P) R)
    (K₀ : OrderIdeal P) (C : Finset P) (hC : ∀ w ∈ C, K₀.addable w)
    {s : ℕ} (a b : Fin s → P) (T : Fin s → Bool) : R :=
  ∏ t : Fin s, if T t then cubeRatio E F K₀ C hC (a t) (b t) else 1

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem transWeight_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R}
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < edgeProd E F I J)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
    {s : ℕ} {a b : Fin s → P}
    (haC : ∀ t, a t ∈ C) (hbC : ∀ t, b t ∈ C) (hab : ∀ t u, a t ≠ b u)
    (T : Fin s → Bool) :
    0 < transWeight E F K₀ C hC a b T := by
  unfold transWeight
  refine Finset.prod_pos fun t _ => ?_
  split_ifs
  · exact cubeRatio_pos hpos K₀ hC (haC t) (hbC t) (hab t t)
  · exact zero_lt_one

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
/-- Sum of transversal weights equals `∏_{t : Fin s} (1 + r(a_t, b_t))`. -/
theorem sum_transWeight {R : Type*} [Field R]
    (E F : Matrix (OrderIdeal P) (OrderIdeal P) R)
    (K₀ : OrderIdeal P) (C : Finset P) (hC : ∀ w ∈ C, K₀.addable w)
    {s : ℕ} (a b : Fin s → P) :
    (∑ T : Fin s → Bool, transWeight E F K₀ C hC a b T) =
      ∏ t : Fin s, (1 + cubeRatio E F K₀ C hC (a t) (b t)) := by
  unfold transWeight
  rw [← Fintype.prod_sum (fun (t : Fin s) (c : Bool) =>
    if c then cubeRatio E F K₀ C hC (a t) (b t) else 1)]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp [add_comm]

/-- **Theorem F1(2) — Universal `2s`-Cube Product Identity `(★_{2s})` (`theorem_F1_twoS_cube_identity`):**
For **every** `s : ℕ`, over any linear ordered field `R` with `π > 0`, for any `2s` pairwise
distinct addable elements `a, b : Fin s → P` (`C = image a ∪ image b ⊆ addables K₀`), every
interior `2s`-cube edge incident to a transversal `K₀ ∪ S(T)` cancels identically in the positive transversal sum:
`∑_{T : Fin s → Bool} w(T) * ext(S(T)) = (2(|K₀| + s) - |P|) * ∏_{t : Fin s} (1 + r(a_t, b_t))`. -/
theorem theorem_F1_twoS_cube_identity {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < edgeProd E F I J)
    (K₀ : OrderIdeal P) {s : ℕ} (a b : Fin s → P)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab : ∀ t u : Fin s, a t ≠ b u)
    (hC : ∀ w ∈ Finset.univ.image a ∪ Finset.univ.image b, K₀.addable w) :
    let C := Finset.univ.image a ∪ Finset.univ.image b
    (∑ T : Fin s → Bool,
      transWeight E F K₀ C hC a b T * cubeExt E F K₀ C hC (transSet a b T)) =
      (2 * ((K₀.card + s : ℕ) : R) - (Fintype.card P : R)) *
        ∏ t : Fin s, (1 + cubeRatio E F K₀ C hC (a t) (b t)) := by
  intro C
  have haC : ∀ t : Fin s, a t ∈ C := fun t => mem_union_left _ (mem_image_of_mem a (mem_univ t))
  have hbC : ∀ t : Fin s, b t ∈ C := fun t => mem_union_right _ (mem_image_of_mem b (mem_univ t))
  have hchoice_inj : ∀ T : Fin s → Bool, Function.Injective (fun t => if T t then a t else b t) := by
    intro T t₁ t₂ heq
    cases ht1 : T t₁ <;> cases ht2 : T t₂ <;> simp only [ht1, ht2, Bool.false_eq_true, ↓reduceIte] at heq
    · exact hb_inj heq
    · exact absurd heq.symm (hab t₂ t₁)
    · exact absurd heq (hab t₁ t₂)
    · exact ha_inj heq
  have hT_sub : ∀ T : Fin s → Bool, transSet a b T ⊆ C := by
    intro T x hx
    rcases mem_image.mp hx with ⟨t, _, rfl⟩
    cases T t
    · exact hbC t
    · exact haC t
  have hT_card : ∀ T : Fin s → Bool, (transSet a b T).card = s := by
    intro T
    unfold transSet
    rw [card_image_of_injective _ (hchoice_inj T), card_univ, Fintype.card_fin]
  have hcomp_eq : ∀ T : Fin s → Bool,
      C \ transSet a b T = Finset.univ.image (fun t : Fin s => if T t then b t else a t) := by
    intro T
    ext x
    simp only [mem_sdiff, mem_union, mem_image, mem_univ, true_and, transSet, C]
    constructor
    · rintro ⟨⟨t, rfl⟩ | ⟨t, rfl⟩, hnot⟩
      · refine ⟨t, ?_⟩
        cases ht : T t
        · simp
        · exfalso; exact hnot ⟨t, by simp [ht]⟩
      · refine ⟨t, ?_⟩
        cases ht : T t
        · exfalso; exact hnot ⟨t, by simp [ht]⟩
        · simp
    · rintro ⟨t, rfl⟩
      cases ht : T t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨Or.inl ⟨t, rfl⟩, ?_⟩
        rintro ⟨u, hu⟩
        cases huT : T u <;> simp only [huT, Bool.false_eq_true, ↓reduceIte] at hu
        · exact hab t u hu.symm
        · have htu : u = t := ha_inj hu
          rw [htu, ht] at huT
          exact Bool.noConfusion huT
      · simp only [↓reduceIte]
        refine ⟨Or.inr ⟨t, rfl⟩, ?_⟩
        rintro ⟨u, hu⟩
        cases huT : T u <;> simp only [huT, Bool.false_eq_true, ↓reduceIte] at hu
        · have htu : u = t := hb_inj hu
          rw [htu, ht] at huT
          exact Bool.noConfusion huT
        · exact hab u t hu
  let pairTerm : (Fin s → Bool) → Fin s → R := fun T t =>
    let S := transSet a b T
    let chosen := if T t then a t else b t
    let other := if T t then b t else a t
    edgeProd E F (cubeIdeal K₀ C hC (S.erase chosen)) (cubeIdeal K₀ C hC S) -
      edgeProd E F (cubeIdeal K₀ C hC S) (cubeIdeal K₀ C hC (insert other S))
  have hdiag_T : ∀ T : Fin s → Bool,
      (∑ t : Fin s, pairTerm T t) + cubeExt E F K₀ C hC (transSet a b T) =
        2 * ((K₀.card + s : ℕ) : R) - (Fintype.card P : R) := by
    intro T
    have hsp := cubeIdeal_diag_split htriple K₀ hC (hT_sub T)
    dsimp only at hsp
    rw [hT_card T] at hsp
    have hlow : (∑ x ∈ transSet a b T,
        edgeProd E F (cubeIdeal K₀ C hC ((transSet a b T).erase x))
          (cubeIdeal K₀ C hC (transSet a b T))) =
        ∑ t : Fin s, edgeProd E F
          (cubeIdeal K₀ C hC ((transSet a b T).erase (if T t then a t else b t)))
          (cubeIdeal K₀ C hC (transSet a b T)) := by
      unfold transSet
      rw [Finset.sum_image (fun t₁ _ t₂ _ heq => hchoice_inj T heq)]
    have hup_inj : Function.Injective (fun t : Fin s => if T t then b t else a t) := by
      intro t₁ t₂ heq
      cases ht1 : T t₁ <;> cases ht2 : T t₂ <;> simp only [ht1, ht2, Bool.false_eq_true, ↓reduceIte] at heq
      · exact ha_inj heq
      · exact absurd heq (hab t₁ t₂)
      · exact absurd heq.symm (hab t₂ t₁)
      · exact hb_inj heq
    have hup : (∑ x ∈ C \ transSet a b T,
        edgeProd E F (cubeIdeal K₀ C hC (transSet a b T))
          (cubeIdeal K₀ C hC (insert x (transSet a b T)))) =
        ∑ t : Fin s, edgeProd E F (cubeIdeal K₀ C hC (transSet a b T))
          (cubeIdeal K₀ C hC (insert (if T t then b t else a t) (transSet a b T))) := by
      rw [hcomp_eq T, Finset.sum_image (fun t₁ _ t₂ _ heq => hup_inj heq)]
    rw [hlow, hup, ← Finset.sum_sub_distrib] at hsp
    exact hsp
  have hint_zero : (∑ T : Fin s → Bool, transWeight E F K₀ C hC a b T * ∑ t : Fin s, pairTerm T t) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hpart : (∑ T : Fin s → Bool, transWeight E F K₀ C hC a b T * pairTerm T t) =
        (∑ T ∈ Finset.univ.filter (fun T : Fin s → Bool => T t = true),
          transWeight E F K₀ C hC a b T * pairTerm T t) +
        (∑ T ∈ Finset.univ.filter (fun T : Fin s → Bool => T t = false),
          transWeight E F K₀ C hC a b T * pairTerm T t) := by
      rw [← Finset.sum_union (disjoint_filter.mpr fun T _ h1 h2 => by
        rw [h1] at h2; exact Bool.noConfusion h2)]
      congr 1
      ext T; simp only [mem_union, mem_filter, mem_univ, true_and]; cases T t <;> simp
    rw [hpart]
    have hbij_true :
        (∑ T ∈ Finset.univ.filter (fun T : Fin s → Bool => T t = true),
          transWeight E F K₀ C hC a b T * pairTerm T t) =
        ∑ T ∈ Finset.univ.filter (fun T : Fin s → Bool => T t = false),
          transWeight E F K₀ C hC a b (Function.update T t true) *
            pairTerm (Function.update T t true) t := by
      symm
      refine Finset.sum_bij (fun T _ => Function.update T t true) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro T _
        exact mem_filter.mpr ⟨mem_univ _, Function.update_self t true T⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        funext u
        by_cases hut : u = t
        · subst hut
          rw [(mem_filter.mp hT₁).2, (mem_filter.mp hT₂).2]
        · have hu := congrFun heq u
          simpa [Function.update_of_ne hut] using hu
      · intro T hT
        refine ⟨Function.update T t false, mem_filter.mpr ⟨mem_univ _, Function.update_self t false T⟩, ?_⟩
        funext u
        by_cases hut : u = t
        · subst hut; simp [(mem_filter.mp hT).2]
        · simp [Function.update_of_ne hut]
    rw [hbij_true, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTf : T t = false := (mem_filter.mp hT).2
    let T1 := Function.update T t true
    have hT1t : T1 t = true := Function.update_self t true T
    let S' := (Finset.univ.erase t).image (fun u : Fin s => if T u then a u else b u)
    have hS'_sub : S' ⊆ C := by
      intro x hx
      rcases mem_image.mp hx with ⟨u, _, rfl⟩
      cases T u
      · exact hbC u
      · exact haC u
    have ha_notS' : a t ∉ S' := by
      rintro hx
      rcases mem_image.mp hx with ⟨u, hu, heq⟩
      have hut : u ≠ t := (mem_erase.mp hu).1
      cases huT : T u <;> simp only [huT, Bool.false_eq_true, ↓reduceIte] at heq
      · exact hab t u heq.symm
      · exact hut (ha_inj heq)
    have hb_notS' : b t ∉ S' := by
      rintro hx
      rcases mem_image.mp hx with ⟨u, hu, heq⟩
      have hut : u ≠ t := (mem_erase.mp hu).1
      cases huT : T u <;> simp only [huT, Bool.false_eq_true, ↓reduceIte] at heq
      · exact hut (hb_inj heq)
      · exact hab u t heq
    have hS_false : transSet a b T = insert (b t) S' := by
      ext x
      simp only [transSet, S', mem_image, mem_univ, true_and, mem_insert, mem_erase]
      constructor
      · rintro ⟨u, rfl⟩
        by_cases hut : u = t
        · subst hut; left; simp [hTf]
        · right; exact ⟨u, ⟨hut, trivial⟩, rfl⟩
      · rintro (rfl | ⟨u, ⟨_, _⟩, rfl⟩)
        · exact ⟨t, by simp [hTf]⟩
        · exact ⟨u, rfl⟩
    have hS_true : transSet a b T1 = insert (a t) S' := by
      ext x
      simp only [transSet, S', mem_image, mem_univ, true_and, mem_insert, mem_erase]
      constructor
      · rintro ⟨u, rfl⟩
        by_cases hut : u = t
        · subst hut; left; simp [hT1t]
        · right; refine ⟨u, ⟨hut, trivial⟩, ?_⟩; simp [T1, Function.update_of_ne hut]
      · rintro (rfl | ⟨u, ⟨hut, _⟩, rfl⟩)
        · exact ⟨t, by simp [hT1t]⟩
        · exact ⟨u, by simp [T1, Function.update_of_ne hut]⟩
    have hw_rel : transWeight E F K₀ C hC a b T1 =
        cubeRatio E F K₀ C hC (a t) (b t) * transWeight E F K₀ C hC a b T := by
      unfold transWeight
      rw [← Finset.mul_prod_erase _ _ (mem_univ t), ← Finset.mul_prod_erase _ _ (mem_univ t)]
      simp only [hT1t, hTf, Bool.false_eq_true, ↓reduceIte, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun u hu => ?_
      have hut : u ≠ t := (mem_erase.mp hu).1
      simp [T1, Function.update_of_ne hut]
    have hpa : pairTerm T1 t =
        cubeBase E F K₀ C hC (a t) * (∏ y ∈ S', cubeRatio E F K₀ C hC (a t) y) -
        cubeBase E F K₀ C hC (b t) * (cubeRatio E F K₀ C hC (b t) (a t) *
          ∏ y ∈ S', cubeRatio E F K₀ C hC (b t) y) := by
      dsimp only [pairTerm]
      simp only [hT1t, ↓reduceIte, hS_true, erase_insert ha_notS']
      rw [cube_edgeProd_monomial htriple hpos K₀ hC hS'_sub (haC t) ha_notS']
      have hins_sub : insert (a t) S' ⊆ C := insert_subset_iff.mpr ⟨haC t, hS'_sub⟩
      have hb_not_aS' : b t ∉ insert (a t) S' := by
        simp [mem_insert, (hab t t).symm, hb_notS']
      rw [cube_edgeProd_monomial htriple hpos K₀ hC hins_sub (hbC t) hb_not_aS',
        Finset.prod_insert ha_notS']
    have hpb : pairTerm T t =
        cubeBase E F K₀ C hC (b t) * (∏ y ∈ S', cubeRatio E F K₀ C hC (b t) y) -
        cubeBase E F K₀ C hC (a t) * (cubeRatio E F K₀ C hC (a t) (b t) *
          ∏ y ∈ S', cubeRatio E F K₀ C hC (a t) y) := by
      dsimp only [pairTerm]
      simp only [hTf, Bool.false_eq_true, ↓reduceIte, hS_false, erase_insert hb_notS']
      rw [cube_edgeProd_monomial htriple hpos K₀ hC hS'_sub (hbC t) hb_notS']
      have hins_sub : insert (b t) S' ⊆ C := insert_subset_iff.mpr ⟨hbC t, hS'_sub⟩
      have ha_not_bS' : a t ∉ insert (b t) S' := by
        simp [mem_insert, hab t t, ha_notS']
      rw [cube_edgeProd_monomial htriple hpos K₀ hC hins_sub (haC t) ha_not_bS',
        Finset.prod_insert hb_notS']
    have hsym := cubeRatio_mul_symm htriple hpos K₀ hC (haC t) (hbC t) (hab t t)
    rw [hw_rel, hpa, hpb]
    calc
      cubeRatio E F K₀ C hC (a t) (b t) * transWeight E F K₀ C hC a b T *
          (cubeBase E F K₀ C hC (a t) * ∏ y ∈ S', cubeRatio E F K₀ C hC (a t) y -
            cubeBase E F K₀ C hC (b t) *
              (cubeRatio E F K₀ C hC (b t) (a t) * ∏ y ∈ S', cubeRatio E F K₀ C hC (b t) y)) +
        transWeight E F K₀ C hC a b T *
          (cubeBase E F K₀ C hC (b t) * ∏ y ∈ S', cubeRatio E F K₀ C hC (b t) y -
            cubeBase E F K₀ C hC (a t) *
              (cubeRatio E F K₀ C hC (a t) (b t) * ∏ y ∈ S', cubeRatio E F K₀ C hC (a t) y))
        = transWeight E F K₀ C hC a b T * cubeBase E F K₀ C hC (b t) *
            (∏ y ∈ S', cubeRatio E F K₀ C hC (b t) y) *
            (1 - cubeRatio E F K₀ C hC (a t) (b t) * cubeRatio E F K₀ C hC (b t) (a t)) := by ring
      _ = 0 := by rw [hsym, sub_self, mul_zero]
  have hsum :
      (∑ T : Fin s → Bool, transWeight E F K₀ C hC a b T *
        ((∑ t : Fin s, pairTerm T t) + cubeExt E F K₀ C hC (transSet a b T))) =
      (2 * ((K₀.card + s : ℕ) : R) - (Fintype.card P : R)) *
        ∏ t : Fin s, (1 + cubeRatio E F K₀ C hC (a t) (b t)) := by
    calc
      _ = ∑ T : Fin s → Bool, transWeight E F K₀ C hC a b T *
            (2 * ((K₀.card + s : ℕ) : R) - (Fintype.card P : R)) :=
          Finset.sum_congr rfl fun T _ => by rw [hdiag_T T]
      _ = (∑ T : Fin s → Bool, transWeight E F K₀ C hC a b T) *
            (2 * ((K₀.card + s : ℕ) : R) - (Fintype.card P : R)) := by rw [Finset.sum_mul]
      _ = _ := by rw [sum_transWeight E F K₀ C hC a b]; ring
  simp_rw [mul_add] at hsum
  rw [Finset.sum_add_distrib, hint_zero, zero_add] at hsum
  exact hsum

/-- **General `2s`-Cube Sign Obstruction (`theorem_F1_twoS_cube_pos_nogo`):**
If `2(|K₀| + s) ≤ |P|` and every transversal `S(T)` has `cubeExt ≥ 0` with at least one strictly
positive `cubeExt > 0`, then no strictly positive cover-supported `sl_2` triple exists. -/
theorem theorem_F1_twoS_cube_pos_nogo {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < edgeProd E F I J)
    (K₀ : OrderIdeal P) {s : ℕ} (a b : Fin s → P)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab : ∀ t u : Fin s, a t ≠ b u)
    (hC : ∀ w ∈ Finset.univ.image a ∪ Finset.univ.image b, K₀.addable w)
    (hrk : 2 * (K₀.card + s) ≤ Fintype.card P)
    (hge : ∀ T : Fin s → Bool,
      0 ≤ cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T))
    (hgt : ∃ T : Fin s → Bool,
      0 < cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T)) :
    False := by
  let C := Finset.univ.image a ∪ Finset.univ.image b
  have haC : ∀ t : Fin s, a t ∈ C := fun t => mem_union_left _ (mem_image_of_mem a (mem_univ t))
  have hbC : ∀ t : Fin s, b t ∈ C := fun t => mem_union_right _ (mem_image_of_mem b (mem_univ t))
  have hid := theorem_F1_twoS_cube_identity htriple hpos K₀ a b ha_inj hb_inj hab hC
  dsimp only at hid
  have hlhs_pos : 0 < ∑ T : Fin s → Bool,
      transWeight E F K₀ C hC a b T * cubeExt E F K₀ C hC (transSet a b T) := by
    obtain ⟨T₀, hT₀⟩ := hgt
    exact Finset.sum_pos'
      (fun T _ => mul_nonneg (le_of_lt (transWeight_pos hpos K₀ hC haC hbC hab T)) (hge T))
      ⟨T₀, mem_univ T₀, mul_pos (transWeight_pos hpos K₀ hC haC hbC hab T₀) hT₀⟩
  have hprod_pos : 0 < ∏ t : Fin s, (1 + cubeRatio E F K₀ C hC (a t) (b t)) :=
    Finset.prod_pos fun t _ => by linarith [cubeRatio_pos hpos K₀ hC (haC t) (hbC t) (hab t t)]
  have hcoeff_nonpos : (2 * ((K₀.card + s : ℕ) : R) - (Fintype.card P : R)) ≤ 0 := by
    have hcast : ((2 * (K₀.card + s) : ℕ) : R) ≤ (Fintype.card P : R) := Nat.cast_le.mpr hrk
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact sub_nonpos.mpr hcast
  have hrhs_nonpos :
      (2 * ((K₀.card + s : ℕ) : R) - (Fintype.card P : R)) *
        ∏ t : Fin s, (1 + cubeRatio E F K₀ C hC (a t) (b t)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos (le_of_lt hprod_pos)
  change 0 < (∑ T : Fin s → Bool,
    transWeight E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC a b T *
      cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T)) at hlhs_pos
  rw [hid] at hlhs_pos
  exact not_lt_of_ge hrhs_nonpos hlhs_pos

end TheoremF1

/-! ## 2. Corollary B2: Coboundary Power-Rank Invariance & `4 × 4` Plaquette-Weight Refutation -/

section CorollaryB2

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- **Power Conjugacy (`weightedU_pow_eq_conj`):**
For any finite poset `P`, any commutative ring `R`, any unit join-irreducible weighting
`a : P → Rˣ`, and every `d : ℕ`, `(weightedU a)^d = S_a * (plainU P R)^d * S_a⁻¹`. -/
theorem weightedU_pow_eq_conj {R : Type*} [CommRing R] (a : P → Rˣ) (d : ℕ) :
    (weightedU a) ^ d = diagGauge a * (plainU P R) ^ d * diagGaugeInv a := by
  induction d with
  | zero =>
    simp [diagGauge_mul_inv]
  | succ d ih =>
    have h1 : weightedU a = diagGauge a * plainU P R * diagGaugeInv a :=
      coboundary_gauge_equiv_units a
    rw [pow_succ, ih, h1]
    calc
      diagGauge a * (plainU P R) ^ d * diagGaugeInv a *
          (diagGauge a * plainU P R * diagGaugeInv a)
        = diagGauge a * (plainU P R) ^ d * (diagGaugeInv a * diagGauge a) *
            plainU P R * diagGaugeInv a := by simp only [Matrix.mul_assoc]
      _ = diagGauge a * (plainU P R) ^ d * 1 * plainU P R * diagGaugeInv a := by
            rw [inv_mul_diagGauge]
      _ = diagGauge a * ((plainU P R) ^ d * plainU P R) * diagGaugeInv a := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = diagGauge a * (plainU P R) ^ (d + 1) * diagGaugeInv a := by rw [← pow_succ]

/-- **Corollary B2 (General Rank-`r` Kernel Invariance, `corollary_B2_weightedU_ker_iff`):**
For any finite poset `P`, any commutative ring `R`, any unit weighting `a : P → Rˣ`, and any
`d r : ℕ`, `(weightedU a)^d` has a nonzero kernel vector supported on rank `r` (`V_r`) **iff**
`(plainU P R)^d` does. -/
theorem corollary_B2_weightedU_ker_iff {R : Type*} [CommRing R] (a : P → Rˣ) (d r : ℕ) :
    (∃ v : OrderIdeal P → R, v ≠ 0 ∧ (∀ I, I.card ≠ r → v I = 0) ∧
      ((weightedU a) ^ d).mulVec v = 0) ↔
    (∃ v : OrderIdeal P → R, v ≠ 0 ∧ (∀ I, I.card ≠ r → v I = 0) ∧
      ((plainU P R) ^ d).mulVec v = 0) := by
  constructor
  · rintro ⟨v, hne, hsupp, hker⟩
    refine ⟨(diagGaugeInv a).mulVec v, ?_, ?_, ?_⟩
    · intro h0
      apply hne
      have h1 := congrArg (diagGauge a).mulVec h0
      rw [Matrix.mulVec_mulVec, diagGauge_mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    · intro I hIr
      simp [diagGaugeInv, Matrix.mulVec_diagonal, hsupp I hIr]
    · have h0 := congrArg (diagGaugeInv a).mulVec hker
      rw [weightedU_pow_eq_conj, Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h0
      have hassoc :
          diagGaugeInv a * (diagGauge a * (plainU P R) ^ d * diagGaugeInv a) =
            (plainU P R) ^ d * diagGaugeInv a := by
        calc
          diagGaugeInv a * (diagGauge a * (plainU P R) ^ d * diagGaugeInv a)
            = (diagGaugeInv a * diagGauge a) * (plainU P R) ^ d * diagGaugeInv a := by
              simp only [Matrix.mul_assoc]
          _ = (plainU P R) ^ d * diagGaugeInv a := by
              rw [inv_mul_diagGauge, Matrix.one_mul]
      rw [hassoc, ← Matrix.mulVec_mulVec] at h0
      exact h0
  · rintro ⟨v, hne, hsupp, hker⟩
    refine ⟨(diagGauge a).mulVec v, ?_, ?_, ?_⟩
    · intro h0
      apply hne
      have h1 := congrArg (diagGaugeInv a).mulVec h0
      rw [Matrix.mulVec_mulVec, inv_mul_diagGauge, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    · intro I hIr
      simp [diagGauge, Matrix.mulVec_diagonal, hsupp I hIr]
    · rw [weightedU_pow_eq_conj, Matrix.mulVec_mulVec]
      have hassoc :
          diagGauge a * (plainU P R) ^ d * diagGaugeInv a * diagGauge a =
            diagGauge a * (plainU P R) ^ d := by
        calc
          diagGauge a * (plainU P R) ^ d * diagGaugeInv a * diagGauge a
            = diagGauge a * (plainU P R) ^ d * (diagGaugeInv a * diagGauge a) := by
              simp only [Matrix.mul_assoc]
          _ = diagGauge a * (plainU P R) ^ d := by
              rw [inv_mul_diagGauge, Matrix.mul_one]
      rw [hassoc, ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]

/-- Any order automorphism `σ` of `OrderIdeal P` commutes with every power `(plainU P R)^d`. -/
theorem plainU_pow_aut_apply {R : Type*} [CommRing R] (σ : OrderIdeal P ≃o OrderIdeal P) (d : ℕ) :
    ∀ I J : OrderIdeal P, ((plainU P R) ^ d) (σ I) (σ J) = ((plainU P R) ^ d) I J := by
  induction d with
  | zero =>
    intro I J
    simp [Matrix.one_apply, σ.injective.eq_iff]
  | succ d ih =>
    intro I J
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv σ.toEquiv (fun K => ((plainU P R) ^ d) I K * plainU P R K J)
      (fun K => ((plainU P R) ^ d) (σ I) K * plainU P R K (σ J)) (fun K => ?_)).symm
    change ((plainU P R) ^ d) I K * plainU P R K J =
      ((plainU P R) ^ d) (σ I) (σ K) * plainU P R (σ K) (σ J)
    rw [ih I K]
    congr 1
    simp only [plainU]
    have hcov : Covers (σ J) (σ K) ↔ Covers J K := by
      rw [covers_iff_covBy, covers_iff_covBy]
      exact ⟨fun ⟨hlt, hbet⟩ => ⟨σ.lt_iff_lt.mp hlt, fun M hJM hMK =>
        hbet (σ.lt_iff_lt.mpr hJM) (σ.lt_iff_lt.mpr hMK)⟩,
        fun ⟨hlt, hbet⟩ => ⟨σ.lt_iff_lt.mpr hlt, fun M hJM hMK => by
          have h1 : J < σ.symm M := by
            rw [← σ.lt_iff_lt, σ.apply_symm_apply]; exact hJM
          have h2 : σ.symm M < K := by
            rw [← σ.lt_iff_lt, σ.apply_symm_apply]; exact hMK
          exact hbet h1 h2⟩⟩
    simp [hcov]

/-- Entry `(plainU^d) I J` vanishes unless `I.card = J.card + d`. -/
theorem plainU_pow_eq_zero_of_card_ne {R : Type*} [CommRing R] (d : ℕ) :
    ∀ I J : OrderIdeal P, I.card ≠ J.card + d → ((plainU P R) ^ d) I J = 0 := by
  induction d with
  | zero =>
    intro I J hne
    have hIJ : I ≠ J := fun h => hne (by simp [h])
    simp [hIJ]
  | succ d ih =>
    intro I J hne
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun K _ => ?_
    by_cases hcov : Covers J K
    · have hK : K.card = J.card + 1 := hcov.2
      rw [ih I K (by omega), zero_mul]
    · simp [plainU, hcov]

/-! ### Exact `4 × 4` Horizontal Mirror Automorphism & Kernel Vectors at `r = 2` and `r = 4` -/

private theorem mirror44_hMin {i j : ℕ} (hi : i + 1 < 4) (hj : j + 1 < 4) :
    hMin 4 4 (2 - i + 1) (j + 1) = hMin 4 4 (i + 1) (j + 1) := by
  simp only [hMin, gridParity, evenDown, evenUp]
  omega

private theorem mirror44_dTh {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ + 1 < 4) (hi₂ : i₂ + 1 < 4) :
    dTh (2 - i₁ + 1) (j₁ + 1) (2 - i₂ + 1) (j₂ + 1) = dTh (i₁ + 1) (j₁ + 1) (i₂ + 1) (j₂ + 1) := by
  simp only [dTh, gridParity]
  omega

/-- Horizontal mirror reflection `σ(i, j, ℓ) = (2 - i, j, ℓ)` on `DominoPoset 4 4`. -/
def mirror44Poset (x : DominoPoset 4 4) : DominoPoset 4 4 where
  i := 2 - x.i
  j := x.j
  layer := x.layer
  hi := by have := x.hi; omega
  hj := x.hj
  hlayer := by
    have hi := x.hi; have hj := x.hj; have hl := x.hlayer
    simp only [hMin, hMax, gridParity, evenDown, evenUp, oddUp, oddDown] at hl ⊢
    omega

theorem mirror44Poset_involutive (x : DominoPoset 4 4) :
    mirror44Poset (mirror44Poset x) = x := by
  have hi := x.hi
  ext
  · simp [mirror44Poset]; omega
  · rfl
  · rfl

theorem mirror44Poset_le_iff (x y : DominoPoset 4 4) :
    mirror44Poset x ≤ mirror44Poset y ↔ x ≤ y := by
  simp only [DominoPoset.le_def, DominoPoset.heightLevel, mirror44Poset]
  rw [mirror44_hMin x.hi x.hj, mirror44_hMin y.hi y.hj, mirror44_dTh x.hi y.hi]

/-- Induced involutive order automorphism on `OrderIdeal (DominoPoset 4 4)`. -/
def mirror44Ideal : OrderIdeal (DominoPoset 4 4) ≃o OrderIdeal (DominoPoset 4 4) where
  toFun I :=
    { carrier := Finset.univ.filter (fun x => mirror44Poset x ∈ I)
      isLower := fun x y hy hxy => by
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        exact I.isLower hy ((mirror44Poset_le_iff x y).mpr hxy) }
  invFun I :=
    { carrier := Finset.univ.filter (fun x => mirror44Poset x ∈ I)
      isLower := fun x y hy hxy => by
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        exact I.isLower hy ((mirror44Poset_le_iff x y).mpr hxy) }
  left_inv I := by
    apply OrderIdeal.ext_mem; intro x
    simp [← mem_carrier, mirror44Poset_involutive]
  right_inv I := by
    apply OrderIdeal.ext_mem; intro x
    simp [← mem_carrier, mirror44Poset_involutive]
  map_rel_iff' {I J} := by
    change (Finset.univ.filter (fun x => mirror44Poset x ∈ I)) ⊆
        Finset.univ.filter (fun x => mirror44Poset x ∈ J) ↔ I.carrier ⊆ J.carrier
    constructor
    · intro h x hx
      have hm : mirror44Poset x ∈ Finset.univ.filter (fun z => mirror44Poset z ∈ I) := by
        simp only [mem_filter, mem_univ, true_and, mirror44Poset_involutive]
        exact hx
      have hres := h hm
      simpa [mirror44Poset_involutive] using hres
    · intro h x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact h hx

/-- Helper constructor for layer-0 plaquettes of `DominoPoset 4 4`. -/
def mkP44 (i j : ℕ) (hi : i + 1 < 4) (hj : j + 1 < 4) : DominoPoset 4 4 :=
  DominoPoset.mkLayer0 (by decide) (by decide) (by decide) i j hi hj

/-- Top rank-2 ideal `{(0,1,0), (1,1,0)}` of `DominoPoset 4 4`. -/
def ideal4x4_r2_top : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 1 (by decide) (by decide), mkP44 1 1 (by decide) (by decide)}
  isLower := by decide

/-- Bottom rank-2 ideal `{(1,1,0), (2,1,0)}` of `DominoPoset 4 4`. -/
def ideal4x4_r2_bot : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 1 1 (by decide) (by decide), mkP44 2 1 (by decide) (by decide)}
  isLower := by decide

/-- Six explicit rank-4 ideals of `DominoPoset 4 4` serving as the support coordinates for the nonzero witness vector in `ker(U^2 : V_4 → V_6)` (the individual basis vectors are not themselves in `ker(U^2)`). -/
def ideal4x4_r4_0 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 0 (by decide) (by decide), mkP44 0 1 (by decide) (by decide),
              mkP44 0 2 (by decide) (by decide), mkP44 1 1 (by decide) (by decide)}
  isLower := by decide

def ideal4x4_r4_1 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 0 (by decide) (by decide), mkP44 0 1 (by decide) (by decide),
              mkP44 1 1 (by decide) (by decide), mkP44 2 1 (by decide) (by decide)}
  isLower := by decide

def ideal4x4_r4_2 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 1 (by decide) (by decide), mkP44 0 2 (by decide) (by decide),
              mkP44 1 1 (by decide) (by decide), mkP44 2 1 (by decide) (by decide)}
  isLower := by decide

def ideal4x4_r4_3 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 1 (by decide) (by decide), mkP44 1 1 (by decide) (by decide),
              mkP44 2 0 (by decide) (by decide), mkP44 2 1 (by decide) (by decide)}
  isLower := by decide

def ideal4x4_r4_4 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 1 (by decide) (by decide), mkP44 1 1 (by decide) (by decide),
              mkP44 2 1 (by decide) (by decide), mkP44 2 2 (by decide) (by decide)}
  isLower := by decide

def ideal4x4_r4_5 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 1 1 (by decide) (by decide), mkP44 2 0 (by decide) (by decide),
              mkP44 2 1 (by decide) (by decide), mkP44 2 2 (by decide) (by decide)}
  isLower := by decide

/-- Explicit rank-2 kernel vector `e_{I_bot} - e_{I_top}` of `plainU^6` on `L(4, 4)`. -/
def kerVec4x4_r2 {R : Type*} [Ring R] : OrderIdeal (DominoPoset 4 4) → R :=
  fun I => (if I = ideal4x4_r2_bot then 1 else 0) - (if I = ideal4x4_r2_top then 1 else 0)

/-- Explicit rank-4 kernel vector `(-2, 1, 1, -1, -1, 2)` of `plainU^2` on `L(4, 4)`. -/
def kerVec4x4_r4 {R : Type*} [Ring R] : OrderIdeal (DominoPoset 4 4) → R :=
  fun I =>
    if I = ideal4x4_r4_0 then -2
    else if I = ideal4x4_r4_1 then 1
    else if I = ideal4x4_r4_2 then 1
    else if I = ideal4x4_r4_3 then -1
    else if I = ideal4x4_r4_4 then -1
    else if I = ideal4x4_r4_5 then 2
    else 0

/-- **Zero-cost algebraic certification of `ker(U^6 : V_2 → V_8)` on `L(4, 4)` (`plainU_4x4_ker_r2`):**
Every rank-8 ideal of `DominoPoset 4 4` is fixed by the horizontal mirror `mirror44Ideal`, which
swaps `ideal4x4_r2_top` and `ideal4x4_r2_bot`, forcing `U^6 (e_{I_bot} - e_{I_top}) = 0` over
**every** nontrivial commutative ring `R` (without expanding `U^6`). -/
theorem plainU_4x4_ker_r2 {R : Type*} [CommRing R] [Nontrivial R] :
    kerVec4x4_r2 (R := R) ≠ 0 ∧
    (∀ I, I.card ≠ 2 → kerVec4x4_r2 (R := R) I = 0) ∧
    ((plainU (DominoPoset 4 4) R) ^ 6).mulVec (kerVec4x4_r2 (R := R)) = 0 := by
  have hne_id : ideal4x4_r2_bot ≠ ideal4x4_r2_top := by decide
  have hcard_top : ideal4x4_r2_top.card = 2 := by decide
  have hcard_bot : ideal4x4_r2_bot.card = 2 := by decide
  have hswap : mirror44Ideal ideal4x4_r2_top = ideal4x4_r2_bot := by decide
  have hv8_fix : ∀ I : OrderIdeal (DominoPoset 4 4), I.card = 8 → mirror44Ideal I = I := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hb := congrFun h0 ideal4x4_r2_bot
    simp [kerVec4x4_r2, hne_id] at hb
  · intro I hI
    have h1 : I ≠ ideal4x4_r2_bot := fun h => hI (h ▸ hcard_bot)
    have h2 : I ≠ ideal4x4_r2_top := fun h => hI (h ▸ hcard_top)
    simp [kerVec4x4_r2, h1, h2]
  · funext I
    simp only [Matrix.mulVec, dotProduct, kerVec4x4_r2, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    by_cases hI8 : I.card = 8
    · have hfix := hv8_fix I hI8
      have heq := plainU_pow_aut_apply (R := R) mirror44Ideal 6 I ideal4x4_r2_top
      rw [hfix, hswap] at heq
      rw [heq, sub_self]
    · rw [plainU_pow_eq_zero_of_card_ne 6 I ideal4x4_r2_bot (by rw [hcard_bot]; omega),
        plainU_pow_eq_zero_of_card_ne 6 I ideal4x4_r2_top (by rw [hcard_top]; omega), sub_self]

/-- **Pure-kernel certification of `ker(U^2 : V_4 → V_6)` on `L(4, 4)` (`plainU_4x4_ker_r4`):**
The mirror-antisymmetric vector `(-2, 1, 1, -1, -1, 2)` on `V_4` lies in `ker(U^2)` over **every**
nontrivial commutative ring `R`. -/
theorem plainU_4x4_ker_r4 {R : Type*} [CommRing R] [Nontrivial R] :
    kerVec4x4_r4 (R := R) ≠ 0 ∧
    (∀ I, I.card ≠ 4 → kerVec4x4_r4 (R := R) I = 0) ∧
    ((plainU (DominoPoset 4 4) R) ^ 2).mulVec (kerVec4x4_r4 (R := R)) = 0 := by
  have hcards :
      ideal4x4_r4_0.card = 4 ∧ ideal4x4_r4_1.card = 4 ∧ ideal4x4_r4_2.card = 4 ∧
      ideal4x4_r4_3.card = 4 ∧ ideal4x4_r4_4.card = 4 ∧ ideal4x4_r4_5.card = 4 := by decide
  have hne10 : ideal4x4_r4_1 ≠ ideal4x4_r4_0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ideal4x4_r4_1
    simp [kerVec4x4_r4, hne10] at h1
  · intro I hI
    have h0 : I ≠ ideal4x4_r4_0 := fun h => hI (h ▸ hcards.1)
    have h1 : I ≠ ideal4x4_r4_1 := fun h => hI (h ▸ hcards.2.1)
    have h2 : I ≠ ideal4x4_r4_2 := fun h => hI (h ▸ hcards.2.2.1)
    have h3 : I ≠ ideal4x4_r4_3 := fun h => hI (h ▸ hcards.2.2.2.1)
    have h4 : I ≠ ideal4x4_r4_4 := fun h => hI (h ▸ hcards.2.2.2.2.1)
    have h5 : I ≠ ideal4x4_r4_5 := fun h => hI (h ▸ hcards.2.2.2.2.2)
    simp [kerVec4x4_r4, h0, h1, h2, h3, h4, h5]
  · -- Precompute `U *ᵥ v` directly on the 6-element list of rank-4 ideals (`O(6)` per `K`)
    let u1Z : OrderIdeal (DominoPoset 4 4) → ℤ := fun K =>
      (if Covers ideal4x4_r4_0 K then (-2 : ℤ) else 0) +
      (if Covers ideal4x4_r4_1 K then 1 else 0) +
      (if Covers ideal4x4_r4_2 K then 1 else 0) +
      (if Covers ideal4x4_r4_3 K then -1 else 0) +
      (if Covers ideal4x4_r4_4 K then -1 else 0) +
      (if Covers ideal4x4_r4_5 K then 2 else 0)
    have hu1 : ∀ K : OrderIdeal (DominoPoset 4 4),
        (plainU (DominoPoset 4 4) R).mulVec (kerVec4x4_r4 (R := R)) K = (u1Z K : R) := by
      intro K
      have hdisj :
          ideal4x4_r4_0 ≠ ideal4x4_r4_1 ∧ ideal4x4_r4_0 ≠ ideal4x4_r4_2 ∧
          ideal4x4_r4_0 ≠ ideal4x4_r4_3 ∧ ideal4x4_r4_0 ≠ ideal4x4_r4_4 ∧
          ideal4x4_r4_0 ≠ ideal4x4_r4_5 ∧ ideal4x4_r4_1 ≠ ideal4x4_r4_2 ∧
          ideal4x4_r4_1 ≠ ideal4x4_r4_3 ∧ ideal4x4_r4_1 ≠ ideal4x4_r4_4 ∧
          ideal4x4_r4_1 ≠ ideal4x4_r4_5 ∧ ideal4x4_r4_2 ≠ ideal4x4_r4_3 ∧
          ideal4x4_r4_2 ≠ ideal4x4_r4_4 ∧ ideal4x4_r4_2 ≠ ideal4x4_r4_5 ∧
          ideal4x4_r4_3 ≠ ideal4x4_r4_4 ∧ ideal4x4_r4_3 ≠ ideal4x4_r4_5 ∧
          ideal4x4_r4_4 ≠ ideal4x4_r4_5 := by decide
      have hv_split : ∀ J : OrderIdeal (DominoPoset 4 4),
          kerVec4x4_r4 (R := R) J =
            (if J = ideal4x4_r4_0 then (-2 : R) else 0) +
            (if J = ideal4x4_r4_1 then 1 else 0) +
            (if J = ideal4x4_r4_2 then 1 else 0) +
            (if J = ideal4x4_r4_3 then -1 else 0) +
            (if J = ideal4x4_r4_4 then -1 else 0) +
            (if J = ideal4x4_r4_5 then 2 else 0) := by
        intro J
        unfold kerVec4x4_r4
        split_ifs <;> simp_all
      simp only [Matrix.mulVec, dotProduct, hv_split, mul_add, Finset.sum_add_distrib,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, plainU, u1Z]
      simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg,
        Int.cast_ofNat]
      by_cases c0 : Covers ideal4x4_r4_0 K <;>
        by_cases c1 : Covers ideal4x4_r4_1 K <;>
        by_cases c2 : Covers ideal4x4_r4_2 K <;>
        by_cases c3 : Covers ideal4x4_r4_3 K <;>
        by_cases c4 : Covers ideal4x4_r4_4 K <;>
        by_cases c5 : Covers ideal4x4_r4_5 K <;>
        simp [c0, c1, c2, c3, c4, c5]
    have hu2Z : ∀ I : OrderIdeal (DominoPoset 4 4),
        (∑ K ∈ Finset.univ.filter (fun K : OrderIdeal (DominoPoset 4 4) => K.card = 5),
          if Covers K I then u1Z K else 0) = 0 := by decide
    have hu1_zero_ne5 : ∀ K : OrderIdeal (DominoPoset 4 4), K.card ≠ 5 → u1Z K = 0 := by
      intro K hK5
      have h0 : ¬ Covers ideal4x4_r4_0 K := fun hc => hK5 (by rw [hc.2, hcards.1])
      have h1 : ¬ Covers ideal4x4_r4_1 K := fun hc => hK5 (by rw [hc.2, hcards.2.1])
      have h2 : ¬ Covers ideal4x4_r4_2 K := fun hc => hK5 (by rw [hc.2, hcards.2.2.1])
      have h3 : ¬ Covers ideal4x4_r4_3 K := fun hc => hK5 (by rw [hc.2, hcards.2.2.2.1])
      have h4 : ¬ Covers ideal4x4_r4_4 K := fun hc => hK5 (by rw [hc.2, hcards.2.2.2.2.1])
      have h5 : ¬ Covers ideal4x4_r4_5 K := fun hc => hK5 (by rw [hc.2, hcards.2.2.2.2.2])
      simp [u1Z, h0, h1, h2, h3, h4, h5]
    funext I
    rw [pow_two, ← Matrix.mulVec_mulVec]
    change ∑ K : OrderIdeal (DominoPoset 4 4),
      plainU (DominoPoset 4 4) R I K *
        (plainU (DominoPoset 4 4) R).mulVec (kerVec4x4_r4 (R := R)) K = 0
    have hsum : (∑ K : OrderIdeal (DominoPoset 4 4),
        plainU (DominoPoset 4 4) R I K *
          (plainU (DominoPoset 4 4) R).mulVec (kerVec4x4_r4 (R := R)) K) =
        ((∑ K ∈ Finset.univ.filter (fun K : OrderIdeal (DominoPoset 4 4) => K.card = 5),
          if Covers K I then u1Z K else 0 : ℤ) : R) := by
      rw [Int.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [hu1 K]
      simp only [plainU]
      by_cases hK5 : K.card = 5
      · simp only [hK5, ↓reduceIte]; split_ifs <;> simp
      · simp only [hK5, ↓reduceIte, hu1_zero_ne5 K hK5, Int.cast_zero, mul_zero]
    rw [hsum, hu2Z I, Int.cast_zero]

/-- **Corollary B2 (`corollary_B2_no_plaquette_HL_4x4`):**
Over **any** nontrivial commutative ring `R` (e.g. `ℚ`, `ℝ`, `ℂ`), for **every** nonvanishing
join-irreducible weighting `a : DominoPoset 4 4 → Rˣ` (covering every plaquette-position and
height-layer weighting), `(weightedU a)^2` fails injectivity on `V_4` AND `(weightedU a)^6` fails
injectivity on `V_2`. Thus nontrivial diamond monodromy is strictly necessary to restore Hard
Lefschetz on `L(4, 4)`. -/
theorem corollary_B2_no_plaquette_HL_4x4 {R : Type*} [CommRing R] [Nontrivial R]
    (a : DominoPoset 4 4 → Rˣ) :
    (∃ v : OrderIdeal (DominoPoset 4 4) → R, v ≠ 0 ∧ (∀ I, I.card ≠ 4 → v I = 0) ∧
      ((weightedU a) ^ 2).mulVec v = 0) ∧
    (∃ v : OrderIdeal (DominoPoset 4 4) → R, v ≠ 0 ∧ (∀ I, I.card ≠ 2 → v I = 0) ∧
      ((weightedU a) ^ 6).mulVec v = 0) :=
  ⟨(corollary_B2_weightedU_ker_iff a 2 4).mpr ⟨_, plainU_4x4_ker_r4⟩,
   (corollary_B2_weightedU_ker_iff a 6 2).mpr ⟨_, plainU_4x4_ker_r2⟩⟩

end CorollaryB2

/-! ## 3. All-`(m, n)` Transpose Duality, Theorem G2 (`U_tc`), & Proposition G1(1) (`U_sd`) -/

section TransposeAndTheoremG2

theorem hMin_transpose_eq_neg_hMax (m n r c : ℕ) :
    hMin n m c r = -hMax m n r c := by
  simp only [hMin, hMax, gridParity, evenDown, evenUp, oddUp, oddDown]
  omega

theorem hMax_transpose_eq_neg_hMin (m n r c : ℕ) :
    hMax n m c r = -hMin m n r c := by
  have h := hMin_transpose_eq_neg_hMax n m c r
  omega

theorem dTh_transpose (r₀ c₀ r c : ℕ) :
    dTh c r c₀ r₀ = dTh r₀ c₀ r c := by
  simp only [dTh, gridParity]
  omega

theorem hMax_sub_hMin_mod4 {m n : ℕ} (_hm : 3 ≤ m) (_hn : 3 ≤ n) (hev : Even (m * n))
    (r c : ℕ) :
    (hMax m n r c - hMin m n r c) % 4 = 0 := by
  have hpar := even_or_even_of_even_mul hev
  simp only [hMin, hMax, gridParity, evenDown, evenUp, oddUp, oddDown]
  omega

/-- Number of height layers `(hMax - hMin) / 4` at interior plaquette `(i, j)`. -/
def plaquetteDepth (m n i j : ℕ) : ℕ :=
  ((hMax m n (i + 1) (j + 1) - hMin m n (i + 1) (j + 1)) / 4).toNat

theorem plaquetteDepth_mul_four {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n) :
    4 * (plaquetteDepth m n i j : ℤ) =
      hMax m n (i + 1) (j + 1) - hMin m n (i + 1) (j + 1) := by
  have hpos : hMin m n (i + 1) (j + 1) + 4 ≤ hMax m n (i + 1) (j + 1) := by
    have hpar := even_or_even_of_even_mul hev
    simp only [hMin, hMax, gridParity, evenDown, evenUp, oddUp, oddDown]
    omega
  have hmod := hMax_sub_hMin_mod4 hm hn hev (i + 1) (j + 1)
  unfold plaquetteDepth
  omega

/-- Board-transpose map `τ_P : DominoPoset m n → DominoPoset n m` reversing layers and swapping
plaquette coordinates `(i, j) ↦ (j, i)`. -/
def transposePoset {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (x : DominoPoset m n) : DominoPoset n m where
  i := x.j
  j := x.i
  layer := plaquetteDepth m n x.i x.j - 1 - x.layer
  hi := x.hj
  hj := x.hi
  hlayer := by
    have hd := plaquetteDepth_mul_four hm hn hev x.hi x.hj
    have hl := x.hlayer
    have hle_dep : x.layer + 1 ≤ plaquetteDepth m n x.i x.j := by omega
    have hcast : ((plaquetteDepth m n x.i x.j - 1 - x.layer : ℕ) : ℤ) =
        (plaquetteDepth m n x.i x.j : ℤ) - 1 - (x.layer : ℤ) := by omega
    rw [hMin_transpose_eq_neg_hMax m n (x.i + 1) (x.j + 1),
      hMax_transpose_eq_neg_hMin m n (x.i + 1) (x.j + 1), hcast]
    omega

theorem transposePoset_heightLevel {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (x : DominoPoset m n) :
    (transposePoset hm hn hev x).heightLevel = -x.heightLevel - 4 := by
  have hd := plaquetteDepth_mul_four hm hn hev x.hi x.hj
  have hl := x.hlayer
  have hcast : ((plaquetteDepth m n x.i x.j - 1 - x.layer : ℕ) : ℤ) =
      (plaquetteDepth m n x.i x.j : ℤ) - 1 - (x.layer : ℤ) := by omega
  simp only [DominoPoset.heightLevel, transposePoset]
  rw [hMin_transpose_eq_neg_hMax m n (x.i + 1) (x.j + 1), hcast]
  omega

theorem transposePoset_involutive {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (x : DominoPoset m n) :
    transposePoset hn hm (by rwa [mul_comm]) (transposePoset hm hn hev x) = x := by
  have hev' : Even (n * m) := by rwa [mul_comm]
  have hd1 := plaquetteDepth_mul_four hm hn hev x.hi x.hj
  have hd2 := plaquetteDepth_mul_four hn hm hev' x.hj x.hi
  have hl := x.hlayer
  have hdep_eq : plaquetteDepth n m x.j x.i = plaquetteDepth m n x.i x.j := by
    rw [hMin_transpose_eq_neg_hMax m n (x.i + 1) (x.j + 1),
      hMax_transpose_eq_neg_hMin m n (x.i + 1) (x.j + 1)] at hd2
    omega
  ext
  · rfl
  · rfl
  · simp only [transposePoset, hdep_eq]
    omega

theorem transposePoset_le_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (x y : DominoPoset m n) :
    transposePoset hm hn hev y ≤ transposePoset hm hn hev x ↔ x ≤ y := by
  simp only [DominoPoset.le_def, transposePoset_heightLevel]
  change dTh (y.j + 1) (y.i + 1) (x.j + 1) (x.i + 1) ≤ _ ↔ _
  rw [dTh_transpose]
  omega

/-- **All-`(m, n)` Poset Transpose Anti-Isomorphism (`transposePosetIso`):**
`DominoPoset m n ≃o (DominoPoset n m)ᵒᵈ` for all `m, n ≥ 3` with `Even (m * n)`. -/
def transposePosetIso {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    DominoPoset m n ≃o (DominoPoset n m)ᵒᵈ where
  toFun x := OrderDual.toDual (transposePoset hm hn hev x)
  invFun y := transposePoset hn hm (by rwa [mul_comm]) (OrderDual.ofDual y)
  left_inv x := transposePoset_involutive hm hn hev x
  right_inv y := by
    apply OrderDual.ofDual.injective
    exact transposePoset_involutive hn hm (by rwa [mul_comm]) (OrderDual.ofDual y)
  map_rel_iff' {x y} := transposePoset_le_iff hm hn hev x y

/-- Lattice transpose anti-isomorphism `τ : OrderIdeal (DominoPoset m n) → OrderIdeal (DominoPoset n m)`
sending `I` to the complement `{y : DominoPoset n m | τ_P(y) ∉ I}`. -/
def transposeIdeal {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : OrderIdeal (DominoPoset m n)) : OrderIdeal (DominoPoset n m) where
  carrier := Finset.univ.filter (fun y => transposePoset hn hm (by rwa [mul_comm]) y ∉ I)
  isLower := by
    intro y₁ y₂ hy₂ hle
    simp only [mem_filter, mem_univ, true_and] at hy₂ ⊢
    intro hmem
    have hle' : transposePoset hn hm (by rwa [mul_comm]) y₂ ≤
        transposePoset hn hm (by rwa [mul_comm]) y₁ :=
      (transposePoset_le_iff hn hm (by rwa [mul_comm]) y₁ y₂).mpr hle
    exact hy₂ (I.isLower hmem hle')

@[simp]
theorem mem_transposeIdeal {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : OrderIdeal (DominoPoset m n)) (y : DominoPoset n m) :
    y ∈ transposeIdeal hm hn hev I ↔ transposePoset hn hm (by rwa [mul_comm]) y ∉ I := by
  simp [← mem_carrier, transposeIdeal]

theorem transposeIdeal_involutive {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : OrderIdeal (DominoPoset m n)) :
    transposeIdeal hn hm (by rwa [mul_comm]) (transposeIdeal hm hn hev I) = I := by
  apply OrderIdeal.ext_mem
  intro x
  simp [transposePoset_involutive]

theorem transposeIdeal_le_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I J : OrderIdeal (DominoPoset m n)) :
    transposeIdeal hm hn hev J ≤ transposeIdeal hm hn hev I ↔ I ≤ J := by
  simp only [OrderIdeal.le_iff_subset, Finset.subset_iff, mem_carrier, mem_transposeIdeal]
  constructor
  · intro h x hxI
    by_contra hxJ
    have := h (x := transposePoset hm hn hev x)
      (by simpa [transposePoset_involutive] using hxJ)
    rw [transposePoset_involutive] at this
    exact this hxI
  · intro h y hyJ hyI
    exact hyJ (h hyI)

/-- **All-`(m, n)` Lattice Transpose Anti-Isomorphism (`transposeIdealIso`):**
`OrderIdeal (DominoPoset m n) ≃o (OrderIdeal (DominoPoset n m))ᵒᵈ` for all `m, n ≥ 3`,
`Even (m * n)`. -/
def transposeIdealIso {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    OrderIdeal (DominoPoset m n) ≃o (OrderIdeal (DominoPoset n m))ᵒᵈ where
  toFun I := OrderDual.toDual (transposeIdeal hm hn hev I)
  invFun J := transposeIdeal hn hm (by rwa [mul_comm]) (OrderDual.ofDual J)
  left_inv I := transposeIdeal_involutive hm hn hev I
  right_inv J := by
    apply OrderDual.ofDual.injective
    exact transposeIdeal_involutive hn hm (by rwa [mul_comm]) (OrderDual.ofDual J)
  map_rel_iff' {I J} := transposeIdeal_le_iff hm hn hev I J

theorem transposeIdeal_card {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : OrderIdeal (DominoPoset m n)) :
    (transposeIdeal hm hn hev I).card = Fintype.card (DominoPoset m n) - I.card := by
  have hev' : Even (n * m) := by rwa [mul_comm]
  have hbij : (Finset.univ.filter (fun y : DominoPoset n m =>
      transposePoset hn hm hev' y ∉ I)).card =
      (Finset.univ \ I.carrier).card := by
    refine Finset.card_bij (fun y _ => transposePoset hn hm hev' y) ?_ ?_ ?_
    · intro y hy
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ heq
      have h := congrArg (transposePoset hm hn hev) heq
      simpa [transposePoset_involutive] using h
    · intro x hx
      refine ⟨transposePoset hm hn hev x, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        transposePoset_involutive hm hn hev x⟩
      rw [transposePoset_involutive]
      exact (mem_sdiff.mp hx).2
  change (Finset.univ.filter _).card = _
  rw [hbij, Finset.card_sdiff_of_subset (subset_univ I.carrier), Finset.card_univ]
  rfl

theorem transposeIdeal_covers {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I J : OrderIdeal (DominoPoset m n)) :
    Covers (transposeIdeal hm hn hev J) (transposeIdeal hm hn hev I) ↔ Covers I J := by
  have hlt_iff : ∀ A B : OrderIdeal (DominoPoset m n),
      transposeIdeal hm hn hev B < transposeIdeal hm hn hev A ↔ A < B := by
    intro A B
    simp only [lt_iff_le_not_ge, transposeIdeal_le_iff]
  rw [covers_iff_covBy, covers_iff_covBy]
  constructor
  · rintro ⟨hlt, hbet⟩
    refine ⟨(hlt_iff I J).mp hlt, fun K hIK hKJ => ?_⟩
    exact hbet ((hlt_iff K J).mpr hKJ) ((hlt_iff I K).mpr hIK)
  · rintro ⟨hlt, hbet⟩
    refine ⟨(hlt_iff I J).mpr hlt, fun M hJM hMI => ?_⟩
    let K := transposeIdeal hn hm (by rwa [mul_comm]) M
    have hM_eq : transposeIdeal hm hn hev K = M :=
      transposeIdeal_involutive hn hm (by rwa [mul_comm]) M
    rw [← hM_eq] at hJM hMI
    exact hbet ((hlt_iff I K).mp hMI) ((hlt_iff K J).mp hJM)

/-- **Rank Symmetry of Every Even Square Board (`rank_symmetry_even_square`):**
For every even square `m × m` (`3 ≤ m`, `Even m`), `L(m, m)` is rank-symmetric:
`|V_r(L(m, m))| = |V_{|P_{m,m}| - r}(L(m, m))|` for every `r ≤ |P_{m,m}|`. -/
theorem rank_symmetry_even_square {m : ℕ} (hm : 3 ≤ m) (hev : Even m)
    {r : ℕ} (hr : r ≤ Fintype.card (DominoPoset m m)) :
    (Finset.univ.filter (fun I : OrderIdeal (DominoPoset m m) => I.card = r)).card =
      (Finset.univ.filter (fun I : OrderIdeal (DominoPoset m m) =>
        I.card = Fintype.card (DominoPoset m m) - r)).card := by
  have hev2 : Even (m * m) := hev.mul_right m
  refine Finset.card_bij (fun I _ => transposeIdeal hm hm hev2 I) ?_ ?_ ?_
  · intro I hI
    have hIr := (mem_filter.mp hI).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [transposeIdeal_card, hIr]
  · intro I₁ _ I₂ _ heq
    have h := congrArg (transposeIdeal hm hm hev2) heq
    simpa [transposeIdeal_involutive] using h
  · intro J hJ
    have hJr := (mem_filter.mp hJ).2
    refine ⟨transposeIdeal hm hm hev2 J, mem_filter.mpr ⟨mem_univ _, ?_⟩,
      transposeIdeal_involutive hm hm hev2 J⟩
    rw [transposeIdeal_card, hJr]
    omega

/-- Dipole row moment `X(I) = ∑_{z ∈ I} i_z`. -/
def dipoleX {m n : ℕ} (I : OrderIdeal (DominoPoset m n)) : ℤ :=
  ∑ z ∈ I.carrier, (z.i : ℤ)

/-- Dipole column moment `Y(I) = ∑_{z ∈ I} j_z`. -/
def dipoleY {m n : ℕ} (I : OrderIdeal (DominoPoset m n)) : ℤ :=
  ∑ z ∈ I.carrier, (z.j : ℤ)

/-- Complementary row moment `X̄(I) = ∑_{z ∈ P \ I} i_z`. -/
def dipoleXBar {m n : ℕ} (I : OrderIdeal (DominoPoset m n)) : ℤ :=
  ∑ z ∈ Finset.univ \ I.carrier, (z.i : ℤ)

/-- Complementary column moment `Ȳ(I) = ∑_{z ∈ P \ I} j_z`. -/
def dipoleYBar {m n : ℕ} (I : OrderIdeal (DominoPoset m n)) : ℤ :=
  ∑ z ∈ Finset.univ \ I.carrier, (z.j : ℤ)

theorem dipoleX_transpose {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : OrderIdeal (DominoPoset m n)) :
    dipoleX (transposeIdeal hm hn hev I) = dipoleYBar I := by
  have hev' : Even (n * m) := by rwa [mul_comm]
  unfold dipoleX dipoleYBar
  refine Finset.sum_bij (fun y _ => transposePoset hn hm hev' y) ?_ ?_ ?_ ?_
  · intro y hy
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
  · intro y₁ _ y₂ _ heq
    have h := congrArg (transposePoset hm hn hev) heq
    simpa [transposePoset_involutive] using h
  · intro x hx
    refine ⟨transposePoset hm hn hev x, mem_filter.mpr ⟨mem_univ _, ?_⟩,
      transposePoset_involutive hm hn hev x⟩
    rw [transposePoset_involutive]
    exact (mem_sdiff.mp hx).2
  · intro y _
    rfl

theorem dipoleYBar_transpose {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : OrderIdeal (DominoPoset m n)) :
    dipoleYBar (transposeIdeal hm hn hev I) = dipoleX I := by
  have hev' : Even (n * m) := by rwa [mul_comm]
  have h := dipoleX_transpose hn hm hev' (transposeIdeal hm hn hev I)
  rw [transposeIdeal_involutive] at h
  exact h.symm

theorem dipoleY_transpose {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : OrderIdeal (DominoPoset m n)) :
    dipoleY (transposeIdeal hm hn hev I) = dipoleXBar I := by
  have hev' : Even (n * m) := by rwa [mul_comm]
  unfold dipoleY dipoleXBar
  refine Finset.sum_bij (fun y _ => transposePoset hn hm hev' y) ?_ ?_ ?_ ?_
  · intro y hy
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
  · intro y₁ _ y₂ _ heq
    have h := congrArg (transposePoset hm hn hev) heq
    simpa [transposePoset_involutive] using h
  · intro x hx
    refine ⟨transposePoset hm hn hev x, mem_filter.mpr ⟨mem_univ _, ?_⟩,
      transposePoset_involutive hm hn hev x⟩
    rw [transposePoset_involutive]
    exact (mem_sdiff.mp hx).2
  · intro y _
    rfl

theorem dipoleXBar_transpose {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : OrderIdeal (DominoPoset m n)) :
    dipoleXBar (transposeIdeal hm hn hev I) = dipoleY I := by
  have hev' : Even (n * m) := by rwa [mul_comm]
  have h := dipoleY_transpose hn hm hev' (transposeIdeal hm hn hev I)
  rw [transposeIdeal_involutive] at h
  exact h.symm

/-- Transpose-covariant height-dipole raising operator `U_tc(m, n)` (Theorem G2):
for `Covers I J` (`J = I + x`), `(U_tc) J I = 1 + x.i * X(I) + x.j * Ȳ(J)`. -/
def opUtc (m n : ℕ) :
    Matrix (OrderIdeal (DominoPoset m n)) (OrderIdeal (DominoPoset m n)) ℤ :=
  fun J I =>
    if Covers I J then
      1 + (∑ x ∈ J.carrier \ I.carrier, (x.i : ℤ)) * dipoleX I +
        (∑ x ∈ J.carrier \ I.carrier, (x.j : ℤ)) * dipoleYBar J
    else 0

/-- Candidate operator `U_sd(m, n)` tested in Proposition G1:
for `Covers I J` (`J = I + x`), `(U_sd) J I = 1 + x.i * (X(I) + Ȳ(J)) + x.j * (Y(I) + X̄(J))`. -/
def opUsd (m n : ℕ) :
    Matrix (OrderIdeal (DominoPoset m n)) (OrderIdeal (DominoPoset m n)) ℤ :=
  fun J I =>
    if Covers I J then
      1 + (∑ x ∈ J.carrier \ I.carrier, (x.i : ℤ)) * (dipoleX I + dipoleYBar J) +
        (∑ x ∈ J.carrier \ I.carrier, (x.j : ℤ)) * (dipoleY I + dipoleXBar J)
    else 0

theorem opUtc_apply_ins {m n : ℕ} (I : OrderIdeal (DominoPoset m n))
    (x : DominoPoset m n) (hx : I.addable x) :
    opUtc m n (I.ins x hx) I =
      1 + (x.i : ℤ) * dipoleX I + (x.j : ℤ) * dipoleYBar (I.ins x hx) := by
  have hcov : Covers I (I.ins x hx) := covers_ins I x hx
  have hsdiff : (I.ins x hx).carrier \ I.carrier = {x} := by
    ext z; simp only [ins_carrier, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hx.1⟩⟩
  unfold opUtc
  simp only [hcov, ↓reduceIte]
  rw [hsdiff, Finset.sum_singleton, Finset.sum_singleton]

theorem opUsd_apply_ins {m n : ℕ} (I : OrderIdeal (DominoPoset m n))
    (x : DominoPoset m n) (hx : I.addable x) :
    opUsd m n (I.ins x hx) I =
      1 + (x.i : ℤ) * (dipoleX I + dipoleYBar (I.ins x hx)) +
        (x.j : ℤ) * (dipoleY I + dipoleXBar (I.ins x hx)) := by
  have hcov : Covers I (I.ins x hx) := covers_ins I x hx
  have hsdiff : (I.ins x hx).carrier \ I.carrier = {x} := by
    ext z; simp only [ins_carrier, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hx.1⟩⟩
  unfold opUsd
  simp only [hcov, ↓reduceIte]
  rw [hsdiff, Finset.sum_singleton, Finset.sum_singleton]

private theorem transposeIdeal_sdiff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I J : OrderIdeal (DominoPoset m n)) :
    (transposeIdeal hm hn hev I).carrier \ (transposeIdeal hm hn hev J).carrier =
      (J.carrier \ I.carrier).image (transposePoset hm hn hev) := by
  ext y
  simp only [mem_sdiff, mem_carrier, mem_transposeIdeal, not_not, mem_image]
  constructor
  · rintro ⟨hyI, hyJ⟩
    exact ⟨transposePoset hn hm (by rwa [mul_comm]) y, ⟨hyJ, hyI⟩,
      transposePoset_involutive hn hm (by rwa [mul_comm]) y⟩
  · rintro ⟨x, ⟨hxJ, hxI⟩, rfl⟩
    rw [transposePoset_involutive]
    exact ⟨hxI, hxJ⟩

/-- **Theorem G2 (`theorem_G2_Utc_transpose_covariant`):**
For **every** rectangular board `m × n` (`3 ≤ m`, `3 ≤ n`, `Even (m * n)`) and **every** pair of
ideals `I, J`, `U_tc` satisfies exact transpose covariance `U_tc(n, m) = τ U_tc(m, n)ᵀ τ⁻¹`, i.e.,
`opUtc n m (τ I) (τ J) = opUtc m n J I`. -/
theorem theorem_G2_Utc_transpose_covariant {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hev : Even (m * n)) (I J : OrderIdeal (DominoPoset m n)) :
    opUtc n m (transposeIdeal hm hn hev I) (transposeIdeal hm hn hev J) = opUtc m n J I := by
  unfold opUtc
  by_cases hcov : Covers I J
  · have hcov_tr : Covers (transposeIdeal hm hn hev J) (transposeIdeal hm hn hev I) :=
      (transposeIdeal_covers hm hn hev I J).mpr hcov
    simp only [hcov, hcov_tr, ↓reduceIte]
    have hsdiff := transposeIdeal_sdiff hm hn hev I J
    have hinj : Function.Injective (transposePoset hm hn hev) :=
      fun x₁ x₂ h => by
        have := congrArg (transposePoset hn hm (by rwa [mul_comm])) h
        simpa [transposePoset_involutive] using this
    rw [hsdiff, Finset.sum_image (fun x₁ _ x₂ _ h => hinj h),
      Finset.sum_image (fun x₁ _ x₂ _ h => hinj h),
      dipoleX_transpose hm hn hev J, dipoleYBar_transpose hm hn hev I]
    have hsi : (∑ x ∈ J.carrier \ I.carrier, ((transposePoset hm hn hev x).i : ℤ)) =
        ∑ x ∈ J.carrier \ I.carrier, (x.j : ℤ) := rfl
    have hsj : (∑ x ∈ J.carrier \ I.carrier, ((transposePoset hm hn hev x).j : ℤ)) =
        ∑ x ∈ J.carrier \ I.carrier, (x.i : ℤ) := rfl
    rw [hsi, hsj]
    ring
  · have hcov_tr : ¬ Covers (transposeIdeal hm hn hev J) (transposeIdeal hm hn hev I) :=
      fun h => hcov ((transposeIdeal_covers hm hn hev I J).mp h)
    simp only [hcov, hcov_tr, ↓reduceIte]

/-- **Proposition G1(1) Discrepancy Identity (`prop_G1_Usd_discrepancy`):**
For any `m, n ≥ 3` (`Even (m * n)`) and any cover edge `I ⋖ I + x`, the transpose-covariance
discrepancy of `U_sd` equals `(x.j - x.i) * ((X(I) + Ȳ(I + x)) - (Y(I) + X̄(I + x)))`. -/
theorem prop_G1_Usd_discrepancy {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : OrderIdeal (DominoPoset m n)) (x : DominoPoset m n) (hx : I.addable x) :
    let J := I.ins x hx
    opUsd n m (transposeIdeal hm hn hev I) (transposeIdeal hm hn hev J) - opUsd m n J I =
      ((x.j : ℤ) - (x.i : ℤ)) *
        ((dipoleX I + dipoleYBar J) - (dipoleY I + dipoleXBar J)) := by
  intro J
  have hcov : Covers I J := covers_ins I x hx
  have hsdiff_JI : J.carrier \ I.carrier = {x} := by
    ext z; simp only [J, ins_carrier, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hx.1⟩⟩
  have hcov_tr : Covers (transposeIdeal hm hn hev J) (transposeIdeal hm hn hev I) :=
    (transposeIdeal_covers hm hn hev I J).mpr hcov
  have hsdiff_tr :
      (transposeIdeal hm hn hev I).carrier \ (transposeIdeal hm hn hev J).carrier =
        {transposePoset hm hn hev x} := by
    rw [transposeIdeal_sdiff hm hn hev I J, hsdiff_JI, image_singleton]
  unfold opUsd
  simp only [hcov_tr, hcov, ↓reduceIte, hsdiff_tr, hsdiff_JI, sum_singleton]
  rw [dipoleX_transpose hm hn hev J, dipoleYBar_transpose hm hn hev I,
    dipoleY_transpose hm hn hev J, dipoleXBar_transpose hm hn hev I]
  change (1 + (x.j : ℤ) * (dipoleYBar J + dipoleX I) + (x.i : ℤ) * (dipoleXBar J + dipoleY I)) -
      (1 + (x.i : ℤ) * (dipoleX I + dipoleYBar J) + (x.j : ℤ) * (dipoleY I + dipoleXBar J)) = _
  ring

private def x34_01 : DominoPoset 3 4 :=
  DominoPoset.mkLayer0 (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)

private theorem x34_01_addable : (⊥ : OrderIdeal (DominoPoset 3 4)).addable x34_01 := by decide

/-- **Proposition G1(1) Explicit Counterexample (`prop_G1_Usd_not_transpose_covariant_3x4`):**
On `3 × 4` at the cover edge `∅ ⋖ {(0, 1, 0)}`, `U_sd` has transpose discrepancy `2 ≠ 0`,
formally refuting transpose covariance of `U_sd`. -/
theorem prop_G1_Usd_not_transpose_covariant_3x4 :
    ∃ (I J : OrderIdeal (DominoPoset 3 4)),
      Covers I J ∧
      opUsd 4 3 (transposeIdeal (by decide) (by decide) (by decide) I)
        (transposeIdeal (by decide) (by decide) (by decide) J) ≠ opUsd 3 4 J I := by
  refine ⟨⊥, (⊥ : OrderIdeal (DominoPoset 3 4)).ins x34_01 x34_01_addable,
    covers_ins ⊥ x34_01 x34_01_addable, ?_⟩
  have hdisc := prop_G1_Usd_discrepancy (by decide) (by decide) (by decide)
    ⊥ x34_01 x34_01_addable
  dsimp only at hdisc
  have hval :
      ((x34_01.j : ℤ) - (x34_01.i : ℤ)) *
        ((dipoleX (⊥ : OrderIdeal (DominoPoset 3 4)) +
          dipoleYBar ((⊥ : OrderIdeal (DominoPoset 3 4)).ins x34_01 x34_01_addable)) -
        (dipoleY (⊥ : OrderIdeal (DominoPoset 3 4)) +
          dipoleXBar ((⊥ : OrderIdeal (DominoPoset 3 4)).ins x34_01 x34_01_addable))) = 2 := by
    decide
  omega

end TransposeAndTheoremG2

/-! ## 4. Width-3 `L(3, 2k)`: Poset Size & Width, Rank Symmetry, `A001835`, & Exact `q`-Recurrence -/

section Width3Enumeration

/-- Exact cardinality `|P_{3, 2k}| = 4k - 2` for every `k ≥ 2`. -/
theorem card_dominoPoset_3_2k {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (DominoPoset 3 (2 * k)) = 4 * k - 2 := by
  have hcard : Fintype.card (DominoPoset 3 (2 * k)) = 2 * (2 * k - 1) := by
    have hbij : Fintype.card (DominoPoset 3 (2 * k)) =
        Fintype.card (Fin 2 × Fin (2 * k - 1)) := by
      refine Fintype.card_congr
        { toFun := fun x => (⟨x.i, by have := x.hi; omega⟩, ⟨x.j, by have := x.hj; omega⟩)
          invFun := fun p => DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two k)
            p.1.1 p.2.1 (by have := p.1.2; omega) (by have := p.2.2; omega)
          left_inv := fun x => by
            ext
            · rfl
            · rfl
            · exact (domino3_layer_zero hk x).symm
          right_inv := fun p => by
            rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
            rfl }
    rw [hbij, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-- **All-`k ≥ 2` Rank Symmetry of `MarkovWords k` (`rank_symmetry_markovWords`):**
For every `k ≥ 2` and `r ≤ 4k - 2`, `|V_r(W_k)| = |V_{4k - 2 - r}(W_k)|`. -/
theorem rank_symmetry_markovWords {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : r ≤ 4 * k - 2) :
    (Finset.univ.filter (fun w : MarkovWords k => w.rank = r)).card =
      (Finset.univ.filter (fun w : MarkovWords k => w.rank = 4 * k - 2 - r)).card := by
  refine Finset.card_bij (fun w _ => w.tau) ?_ ?_ ?_
  · intro w hw
    have hrw := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [w.tau_rank hk, hrw]
  · intro w₁ _ w₂ _ heq
    have h := congrArg MarkovWords.tau heq
    simpa using h
  · intro w hw
    have hrw := (mem_filter.mp hw).2
    refine ⟨w.tau, mem_filter.mpr ⟨mem_univ _, ?_⟩, w.tau_involutive⟩
    rw [w.tau_rank hk, hrw]
    omega

/-- **All-`k ≥ 2` Rank Symmetry of `L(3, 2k)` (`rank_symmetry_domino3`):**
For every `k ≥ 2` and `r ≤ 4k - 2`, `|V_r(L(3, 2k))| = |V_{4k - 2 - r}(L(3, 2k))|`. -/
theorem rank_symmetry_domino3 {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : r ≤ 4 * k - 2) :
    (Finset.univ.filter (fun I : OrderIdeal (DominoPoset 3 (2 * k)) => I.card = r)).card =
      (Finset.univ.filter (fun I : OrderIdeal (DominoPoset 3 (2 * k)) =>
        I.card = 4 * k - 2 - r)).card := by
  have hiso : ∀ t : ℕ,
      (Finset.univ.filter (fun I : OrderIdeal (DominoPoset 3 (2 * k)) => I.card = t)).card =
        (Finset.univ.filter (fun w : MarkovWords k => w.rank = t)).card := by
    intro t
    refine Finset.card_bij (fun I _ => prop_E1_orderIso_markovWords hk I) ?_ ?_ ?_
    · intro I hI
      exact mem_filter.mpr ⟨mem_univ _, (prop_E1_rank_eq hk I).trans (mem_filter.mp hI).2⟩
    · intro I₁ _ I₂ _ heq
      exact (prop_E1_orderIso_markovWords hk).injective heq
    · intro w hw
      refine ⟨(prop_E1_orderIso_markovWords hk).symm w, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        (prop_E1_orderIso_markovWords hk).apply_symm_apply w⟩
      have h := prop_E1_rank_eq hk ((prop_E1_orderIso_markovWords hk).symm w)
      rw [(prop_E1_orderIso_markovWords hk).apply_symm_apply w] at h
      exact h.symm.trans (mem_filter.mp hw).2
  rw [hiso r, hiso (4 * k - 2 - r)]
  exact rank_symmetry_markovWords hk hr

theorem polyR_eval_one (m : ℕ) :
    Polynomial.eval 1 (polyR m) = (Fintype.card (MarkovWords m) : ℤ) := by
  simp [polyR, Polynomial.eval_finsetSum]

theorem polyS0_eval_one_eq_polyS2 {m : ℕ} (hm : 2 ≤ m) :
    Polynomial.eval 1 (polyS0 m hm) = Polynomial.eval 1 (polyS2 m hm) := by
  have h := congrArg (Polynomial.eval 1) (polyS0_dual_eq_polyS2 hm)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow] at h
  simpa [polyS0, Polynomial.eval_finsetSum] using h

/-- **Exact Width-3 Recurrence `OEIS A001835` on `MarkovWords` (`card_markovWords_recurrence`):**
For every `k ≥ 2`, `|W_{k+2}| + |W_k| = 4 * |W_{k+1}|`. -/
theorem card_markovWords_recurrence {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (MarkovWords (k + 2)) + Fintype.card (MarkovWords k) =
      4 * Fintype.card (MarkovWords (k + 1)) := by
  have hk1 : 2 ≤ k + 1 := by omega
  have hr1 := congrArg (Polynomial.eval 1) (polyR_succ hk)
  have hr2 := congrArg (Polynomial.eval 1) (polyR_succ hk1)
  have hs0 := congrArg (Polynomial.eval 1) (polyS0_succ hk)
  have heq0 := polyS0_eval_one_eq_polyS2 hk
  have heq1 := polyS0_eval_one_eq_polyS2 hk1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, polyR_eval_one] at hr1 hr2 hs0
  rw [← heq0] at hr1
  rw [← heq1] at hr2
  have h1 : (Fintype.card (MarkovWords (k + 2)) : ℤ) + (Fintype.card (MarkovWords k) : ℤ) =
      4 * (Fintype.card (MarkovWords (k + 1)) : ℤ) := by
    linarith
  exact_mod_cast h1

/-- **Exact Width-3 Recurrence `OEIS A001835` on `L(3, 2k)` (`card_domino3_recurrence`):**
For every `k ≥ 2`, `|L(3, 2(k + 2))| + |L(3, 2k)| = 4 * |L(3, 2(k + 1))|`. -/
theorem card_domino3_recurrence {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (OrderIdeal (DominoPoset 3 (2 * (k + 2)))) +
      Fintype.card (OrderIdeal (DominoPoset 3 (2 * k))) =
      4 * Fintype.card (OrderIdeal (DominoPoset 3 (2 * (k + 1)))) := by
  rw [Fintype.card_congr (prop_E1_orderIso_markovWords (by omega : 2 ≤ k + 2)).toEquiv,
    Fintype.card_congr (prop_E1_orderIso_markovWords hk).toEquiv,
    Fintype.card_congr (prop_E1_orderIso_markovWords (by omega : 2 ≤ k + 1)).toEquiv]
  exact card_markovWords_recurrence hk

/-- Exact width-3 lower-ideal counts `|L(3, 2k)|` through `3 × 16 = 29,681` derived
unconditionally from the all-`k` recurrence and base cases `|L(3, 4)| = 11`, `|L(3, 6)| = 41`
(interpreted as planar domino tiling counts via Thurston's external matching-to-height
correspondence). -/
theorem card_domino3_values_to_3x16 :
    Fintype.card (OrderIdeal (DominoPoset 3 8)) = 153 ∧
    Fintype.card (OrderIdeal (DominoPoset 3 10)) = 571 ∧
    Fintype.card (OrderIdeal (DominoPoset 3 12)) = 2131 ∧
    Fintype.card (OrderIdeal (DominoPoset 3 14)) = 7953 ∧
    Fintype.card (OrderIdeal (DominoPoset 3 16)) = 29681 := by
  have hmk_eq : ∀ {a b : ℕ}, a = b →
      Fintype.card (MarkovWords a) = Fintype.card (MarkovWords b) := by
    rintro a _ rfl; rfl
  have hw2 : Fintype.card (MarkovWords 2) = 11 := card_markovWords_2
  have hw3 : Fintype.card (MarkovWords 3) = 41 := card_markovWords_3
  have r2 : Fintype.card (MarkovWords 4) + Fintype.card (MarkovWords 2) =
      4 * Fintype.card (MarkovWords 3) := by
    have h := card_markovWords_recurrence (k := 2) (by decide)
    rwa [hmk_eq (show 2 + 2 = 4 from rfl), hmk_eq (show 2 + 1 = 3 from rfl)] at h
  have r3 : Fintype.card (MarkovWords 5) + Fintype.card (MarkovWords 3) =
      4 * Fintype.card (MarkovWords 4) := by
    have h := card_markovWords_recurrence (k := 3) (by decide)
    rwa [hmk_eq (show 3 + 2 = 5 from rfl), hmk_eq (show 3 + 1 = 4 from rfl)] at h
  have r4 : Fintype.card (MarkovWords 6) + Fintype.card (MarkovWords 4) =
      4 * Fintype.card (MarkovWords 5) := by
    have h := card_markovWords_recurrence (k := 4) (by decide)
    rwa [hmk_eq (show 4 + 2 = 6 from rfl), hmk_eq (show 4 + 1 = 5 from rfl)] at h
  have r5 : Fintype.card (MarkovWords 7) + Fintype.card (MarkovWords 5) =
      4 * Fintype.card (MarkovWords 6) := by
    have h := card_markovWords_recurrence (k := 5) (by decide)
    rwa [hmk_eq (show 5 + 2 = 7 from rfl), hmk_eq (show 5 + 1 = 6 from rfl)] at h
  have r6 : Fintype.card (MarkovWords 8) + Fintype.card (MarkovWords 6) =
      4 * Fintype.card (MarkovWords 7) := by
    have h := card_markovWords_recurrence (k := 6) (by decide)
    rwa [hmk_eq (show 6 + 2 = 8 from rfl), hmk_eq (show 6 + 1 = 7 from rfl)] at h
  have hw4 : Fintype.card (MarkovWords 4) = 153 := by omega
  have hw5 : Fintype.card (MarkovWords 5) = 571 := by omega
  have hw6 : Fintype.card (MarkovWords 6) = 2131 := by omega
  have hw7 : Fintype.card (MarkovWords 7) = 7953 := by omega
  have hw8 : Fintype.card (MarkovWords 8) = 29681 := by omega
  have hcard_eq : ∀ {n₁ n₂ : ℕ}, n₁ = n₂ →
      Fintype.card (OrderIdeal (DominoPoset 3 n₁)) =
        Fintype.card (OrderIdeal (DominoPoset 3 n₂)) := by
    rintro n _ rfl; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_eq (show (8 : ℕ) = 2 * 4 from rfl)]
    exact (Fintype.card_congr (prop_E1_orderIso_markovWords (k := 4) (by decide)).toEquiv).trans hw4
  · rw [hcard_eq (show (10 : ℕ) = 2 * 5 from rfl)]
    exact (Fintype.card_congr (prop_E1_orderIso_markovWords (k := 5) (by decide)).toEquiv).trans hw5
  · rw [hcard_eq (show (12 : ℕ) = 2 * 6 from rfl)]
    exact (Fintype.card_congr (prop_E1_orderIso_markovWords (k := 6) (by decide)).toEquiv).trans hw6
  · rw [hcard_eq (show (14 : ℕ) = 2 * 7 from rfl)]
    exact (Fintype.card_congr (prop_E1_orderIso_markovWords (k := 7) (by decide)).toEquiv).trans hw7
  · rw [hcard_eq (show (16 : ℕ) = 2 * 8 from rfl)]
    exact (Fintype.card_congr (prop_E1_orderIso_markovWords (k := 8) (by decide)).toEquiv).trans hw8

/-- **Upper Bound on Poset Width (`antichain_card_le_k_domino3`):**
For every `k ≥ 2`, every antichain `A` in `DominoPoset 3 (2 * k)` has cardinality `≤ k`
(since the `k` column chains partition `P_{3, 2k}`). -/
theorem antichain_card_le_k_domino3 {k : ℕ} (hk : 2 ≤ k)
    (A : Finset (DominoPoset 3 (2 * k)))
    (hanti : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) :
    A.card ≤ k := by
  have hinj : Set.InjOn chainCol (A : Set (DominoPoset 3 (2 * k))) := by
    intro x hx y hy hcol
    rcases le_total (chainThresh x) (chainThresh y) with hle | hle
    · exact hanti x hx y hy ((domino3_le_iff hk x y).mpr (Or.inl ⟨congrArg Fin.val hcol, hle⟩))
    · exact (hanti y hy x hx ((domino3_le_iff hk y x).mpr (Or.inl ⟨congrArg Fin.val hcol.symm, hle⟩))).symm
  calc
    A.card = (A.image chainCol).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (subset_univ _)
    _ = k := by simp

/-- **Exact Width Attainment (`exists_antichain_card_k_domino3`):**
For every `k ≥ 2`, `{elemB hk s | s : Fin k}` is an antichain of exact size `k` in
`DominoPoset 3 (2 * k)`, so `width(P_{3, 2k}) = k`. -/
theorem exists_antichain_card_k_domino3 {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Finset (DominoPoset 3 (2 * k)),
      A.card = k ∧ (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) := by
  refine ⟨Finset.univ.image (elemB hk), ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro s₁ s₂ heq
      have h := congrArg chainCol heq
      simpa using h
  · intro x hx y hy hle
    rcases mem_image.mp hx with ⟨s₁, _, rfl⟩
    rcases mem_image.mp hy with ⟨s₂, _, rfl⟩
    rw [domino3_le_iff hk] at hle
    simp only [chainCol_elemB, chainThresh_elemB] at hle
    rcases hle with ⟨hs, _⟩ | ⟨_, _, h02⟩ | ⟨_, h0n1, _⟩
    · exact congrArg (elemB hk) (Fin.ext hs)
    · omega
    · omega

/-- **Proposition F2(1) `3 × 6` 4-Cube Obstruction (`no_four_cube_domino3x6`):**
`DominoPoset 3 6` has width `3 < 4`, so there exists **no** ideal `K₀` and 4-element addable
antichain `C ⊆ addables K₀` in `L(3, 6)`. -/
theorem no_four_cube_domino3x6 (K₀ : OrderIdeal (DominoPoset 3 6))
    (C : Finset (DominoPoset 3 6)) (hC : ∀ x ∈ C, K₀.addable x) :
    C.card ≠ 4 := by
  have hanti : ∀ x ∈ C, ∀ y ∈ C, x ≤ y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have hlt : x < y := lt_of_le_of_ne hxy hne
    exact (hC x hx).1 ((hC y hy).2 x hlt)
  have hle := antichain_card_le_k_domino3 (k := 3) (by decide) C hanti
  omega

/-- **Exact Second-Order `q`-Recurrence (`polyR_second_order_recurrence`):**
For **every** `k ≥ 2`, the width-3 rank-generating polynomial `R_k(X)` satisfies
`R_{k+2}(X) - (1 + X + X^3 + X^4) R_{k+1}(X) + X^4 R_k(X) = -(X^{2k+1} * (1 - X^2)^2)`,
whose exact inhomogeneous term is `X^2 (1 - X^2)` times Proposition E2's half-column defect
`D_k(X) = X^{2k+1} - X^{2k-1}`. -/
theorem polyR_second_order_recurrence {k : ℕ} (hk : 2 ≤ k) :
    polyR (k + 2) -
        (1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) * polyR (k + 1) +
        Polynomial.X ^ 4 * polyR k =
      -(Polynomial.X ^ (2 * k + 1) * (1 - Polynomial.X ^ 2) ^ 2) := by
  have hk1 : 2 ≤ k + 1 := by omega
  have hdef := prop_E2_half_column_defect hk
  rw [halfColumnPoly_eq_slices hk, halfColumnRevPoly_eq_slices hk] at hdef
  have hDk : polyS0 k hk - Polynomial.X ^ 2 * polyS2 k hk + (Polynomial.X ^ 2 - 1) * polyR k =
      Polynomial.X ^ (2 * k + 1) - Polynomial.X ^ (2 * k - 1) := by
    calc
      polyS0 k hk - Polynomial.X ^ 2 * polyS2 k hk + (Polynomial.X ^ 2 - 1) * polyR k
        = polyS0 k hk + (Polynomial.X + Polynomial.X ^ 2) * polyR k -
          (Polynomial.X ^ 2 * polyS2 k hk + (1 + Polynomial.X) * polyR k) := by ring
      _ = Polynomial.X ^ (2 * k + 1) - Polynomial.X ^ (2 * k - 1) := hdef
  rw [polyR_succ hk1, polyS0_succ hk, polyS2_succ hk, polyR_succ hk]
  have halg :
      polyS0 k hk + Polynomial.X * polyR k +
          (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) *
            (polyS0 k hk + (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) * polyR k +
              Polynomial.X ^ 4 * polyS2 k hk) +
          Polynomial.X ^ 4 * (Polynomial.X ^ 3 * polyR k + Polynomial.X ^ 4 * polyS2 k hk) -
        (1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) *
          (polyS0 k hk + (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) * polyR k +
            Polynomial.X ^ 4 * polyS2 k hk) +
        Polynomial.X ^ 4 * polyR k =
      Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) *
        (polyS0 k hk - Polynomial.X ^ 2 * polyS2 k hk + (Polynomial.X ^ 2 - 1) * polyR k) := by
    ring
  rw [halg, hDk]
  have hexp : 2 + (2 * k - 1) = 2 * k + 1 := by omega
  have hpow : (Polynomial.X : Polynomial ℤ) ^ (2 * k + 1) =
      (Polynomial.X : Polynomial ℤ) ^ 2 * (Polynomial.X : Polynomial ℤ) ^ (2 * k - 1) := by
    rw [← pow_add, hexp]
  have hpow2 : (Polynomial.X : Polynomial ℤ) ^ (2 * k + 1) -
        (Polynomial.X : Polynomial ℤ) ^ (2 * k - 1) =
      -((Polynomial.X : Polynomial ℤ) ^ (2 * k - 1) * (1 - (Polynomial.X : Polynomial ℤ) ^ 2)) := by
    rw [hpow]; ring
  rw [hpow2]
  calc
    (Polynomial.X : Polynomial ℤ) ^ 2 * (1 - Polynomial.X ^ 2) *
        -(Polynomial.X ^ (2 * k - 1) * (1 - Polynomial.X ^ 2))
      = -(Polynomial.X ^ 2 * Polynomial.X ^ (2 * k - 1) * (1 - Polynomial.X ^ 2) ^ 2) := by ring
    _ = -(Polynomial.X ^ (2 * k + 1) * (1 - Polynomial.X ^ 2) ^ 2) := by rw [← hpow]

/-- Centered Chebyshev-like difference polynomial `B_k(X) = R_k(X) - X^2 R_{k-1}(X)` (`k ≥ 3`). -/
noncomputable def polyB (k : ℕ) : Polynomial ℤ :=
  polyR k - Polynomial.X ^ 2 * polyR (k - 1)

/-- **Homogeneous 2-Term Recurrence for `B_k(X)` (`polyB_recurrence`):**
For **every** `k ≥ 3`, the inhomogeneous defect terms cancel identically:
`B_{k+2}(X) = (1 + X + X^3 + X^4) B_{k+1}(X) - X^4 B_k(X)`. -/
theorem polyB_recurrence {k : ℕ} (hk : 3 ≤ k) :
    polyB (k + 2) =
      (1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) * polyB (k + 1) -
        Polynomial.X ^ 4 * polyB k := by
  have hk_sub : k - 1 + 2 = k + 1 := by omega
  have hk_sub1 : k - 1 + 1 = k := by omega
  have h1 := polyR_second_order_recurrence (k := k) (by omega)
  have h0 := polyR_second_order_recurrence (k := k - 1) (by omega)
  rw [hk_sub, hk_sub1] at h0
  have hpow : (Polynomial.X : Polynomial ℤ) ^ (2 * k + 1) =
      (Polynomial.X : Polynomial ℤ) ^ 2 * (Polynomial.X : Polynomial ℤ) ^ (2 * (k - 1) + 1) := by
    rw [← pow_add]; congr 1; omega
  have hsub : polyR (k + 2) -
        (1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) * polyR (k + 1) +
        Polynomial.X ^ 4 * polyR k -
      Polynomial.X ^ 2 * (polyR (k + 1) -
        (1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) * polyR k +
        Polynomial.X ^ 4 * polyR (k - 1)) = 0 := by
    rw [h1, h0, hpow]
    ring
  unfold polyB
  have hsub2 : k + 2 - 1 = k + 1 := by omega
  have hsub1 : k + 1 - 1 = k := by omega
  rw [hsub2, hsub1]
  linear_combination hsub

end Width3Enumeration

/-! ## 5. Unconditional All-`k ≥ 2` Rank-Unimodality of `L(3, 2k)` -/

section Width3Unimodality

theorem polyR_coeff_eq_card {k : ℕ} (r : ℕ) :
    (polyR k).coeff r =
      ((Finset.univ.filter (fun w : MarkovWords k => w.rank = r)).card : ℤ) := by
  unfold polyR
  rw [Polynomial.finsetSum_coeff]
  have hcomm : (∑ w : MarkovWords k, ((Polynomial.X : Polynomial ℤ) ^ w.rank).coeff r) =
      ∑ w : MarkovWords k, (if w.rank = r then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> omega
  rw [hcomm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem polyR_coeff_zero_gt {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : 4 * k - 2 < r) :
    (polyR k).coeff r = 0 := by
  rw [polyR_coeff_eq_card]
  have hempty : Finset.univ.filter (fun w : MarkovWords k => w.rank = r) = ∅ := by
    ext w
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    have hle := w.rank_le_max hk
    omega
  rw [hempty, card_empty, Nat.cast_zero]

theorem polyR_coeff_symm {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : r ≤ 4 * k - 2) :
    (polyR k).coeff (4 * k - 2 - r) = (polyR k).coeff r := by
  rw [polyR_coeff_eq_card, polyR_coeff_eq_card, rank_symmetry_markovWords hk hr]

theorem polyB_coeff_symm {k : ℕ} (hk : 3 ≤ k) {r : ℕ} (hr : r ≤ 4 * k - 2) :
    (polyB k).coeff (4 * k - 2 - r) = (polyB k).coeff r := by
  unfold polyB
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
    polyR_coeff_symm (by omega) hr]
  congr 1
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  by_cases h1 : 2 ≤ r
  · by_cases h2 : 2 ≤ 4 * k - 2 - r
    · simp only [h1, h2, ↓reduceIte]
      have hsub : 4 * k - 2 - r - 2 = 4 * (k - 1) - 2 - (r - 2) := by omega
      rw [hsub]
      exact polyR_coeff_symm (by omega) (by omega)
    · simp only [h1, h2, ↓reduceIte]
      exact (polyR_coeff_zero_gt (by omega) (by omega)).symm
  · by_cases h2 : 2 ≤ 4 * k - 2 - r
    · simp only [h1, h2, ↓reduceIte]
      exact polyR_coeff_zero_gt (by omega) (by omega)
    · simp only [h1, h2, ↓reduceIte]

theorem polyB_coeff_zero_gt {k : ℕ} (hk : 3 ≤ k) {r : ℕ} (hr : 4 * k - 2 < r) :
    (polyB k).coeff r = 0 := by
  unfold polyB
  rw [Polynomial.coeff_sub, polyR_coeff_zero_gt (by omega) hr, Polynomial.coeff_X_pow_mul']
  split_ifs with h2
  · rw [polyR_coeff_zero_gt (by omega) (by omega), sub_self]
  · simp

/-- Exact explicit formula for `polyS0 2` on `W_2` (`3 × 4`). -/
theorem polyS0_2_eq :
    polyS0 2 (by decide) = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  have hmaps : ∀ w ∈ Finset.univ.filter (fun w : MarkovWords 2 => w.val ⟨1, by decide⟩ ≤ -1),
      w.rank ∈ Finset.range 7 := fun w _ =>
    Finset.mem_range.mpr (by have := w.rank_le_max (by decide); omega)
  have hfib : polyS0 2 (by decide) =
      ∑ r ∈ Finset.range 7,
        (((Finset.univ.filter (fun w : MarkovWords 2 => w.val ⟨1, by decide⟩ ≤ -1)).filter
          (fun w => w.rank = r)).card : Polynomial ℤ) * Polynomial.X ^ r := by
    unfold polyS0
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      _ = ∑ _w ∈ (Finset.univ.filter (fun w : MarkovWords 2 => w.val ⟨1, by decide⟩ ≤ -1)).filter
            (fun w => w.rank = r), (Polynomial.X ^ r : Polynomial ℤ) :=
          Finset.sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
      _ = _ := by simp [nsmul_eq_mul]
  have c0 : ((Finset.univ.filter (fun w : MarkovWords 2 => w.val ⟨1, by decide⟩ ≤ -1)).filter
      (fun w => w.rank = 0)).card = 1 := by decide
  have c1 : ((Finset.univ.filter (fun w : MarkovWords 2 => w.val ⟨1, by decide⟩ ≤ -1)).filter
      (fun w => w.rank = 1)).card = 1 := by decide
  have c2 : ((Finset.univ.filter (fun w : MarkovWords 2 => w.val ⟨1, by decide⟩ ≤ -1)).filter
      (fun w => w.rank = 2)).card = 1 := by decide
  have c3 : ((Finset.univ.filter (fun w : MarkovWords 2 => w.val ⟨1, by decide⟩ ≤ -1)).filter
      (fun w => w.rank = 3)).card = 1 := by decide
  have c4 : ((Finset.univ.filter (fun w : MarkovWords 2 => w.val ⟨1, by decide⟩ ≤ -1)).filter
      (fun w => w.rank = 4)).card = 0 := by decide
  have c5 : ((Finset.univ.filter (fun w : MarkovWords 2 => w.val ⟨1, by decide⟩ ≤ -1)).filter
      (fun w => w.rank = 5)).card = 0 := by decide
  have c6 : ((Finset.univ.filter (fun w : MarkovWords 2 => w.val ⟨1, by decide⟩ ≤ -1)).filter
      (fun w => w.rank = 6)).card = 0 := by decide
  rw [hfib]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    c0, c1, c2, c3, c4, c5, c6]
  norm_num

/-- Exact explicit formula for `polyS2 2` on `W_2` (`3 × 4`). -/
theorem polyS2_2_eq :
    polyS2 2 (by decide) =
      Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  have hmaps : ∀ w ∈ Finset.univ.filter (fun w : MarkovWords 2 => 1 ≤ w.val ⟨1, by decide⟩),
      w.rank ∈ Finset.range 7 := fun w _ =>
    Finset.mem_range.mpr (by have := w.rank_le_max (by decide); omega)
  have hfib : polyS2 2 (by decide) =
      ∑ r ∈ Finset.range 7,
        (((Finset.univ.filter (fun w : MarkovWords 2 => 1 ≤ w.val ⟨1, by decide⟩)).filter
          (fun w => w.rank = r)).card : Polynomial ℤ) * Polynomial.X ^ r := by
    unfold polyS2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      _ = ∑ _w ∈ (Finset.univ.filter (fun w : MarkovWords 2 => 1 ≤ w.val ⟨1, by decide⟩)).filter
            (fun w => w.rank = r), (Polynomial.X ^ r : Polynomial ℤ) :=
          Finset.sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
      _ = _ := by simp [nsmul_eq_mul]
  have c0 : ((Finset.univ.filter (fun w : MarkovWords 2 => 1 ≤ w.val ⟨1, by decide⟩)).filter
      (fun w => w.rank = 0)).card = 0 := by decide
  have c1 : ((Finset.univ.filter (fun w : MarkovWords 2 => 1 ≤ w.val ⟨1, by decide⟩)).filter
      (fun w => w.rank = 1)).card = 0 := by decide
  have c2 : ((Finset.univ.filter (fun w : MarkovWords 2 => 1 ≤ w.val ⟨1, by decide⟩)).filter
      (fun w => w.rank = 2)).card = 0 := by decide
  have c3 : ((Finset.univ.filter (fun w : MarkovWords 2 => 1 ≤ w.val ⟨1, by decide⟩)).filter
      (fun w => w.rank = 3)).card = 1 := by decide
  have c4 : ((Finset.univ.filter (fun w : MarkovWords 2 => 1 ≤ w.val ⟨1, by decide⟩)).filter
      (fun w => w.rank = 4)).card = 1 := by decide
  have c5 : ((Finset.univ.filter (fun w : MarkovWords 2 => 1 ≤ w.val ⟨1, by decide⟩)).filter
      (fun w => w.rank = 5)).card = 1 := by decide
  have c6 : ((Finset.univ.filter (fun w : MarkovWords 2 => 1 ≤ w.val ⟨1, by decide⟩)).filter
      (fun w => w.rank = 6)).card = 1 := by decide
  rw [hfib]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    c0, c1, c2, c3, c4, c5, c6]
  norm_num

/-- Exact explicit formula for `polyR 2` on `W_2` (`3 × 4`). -/
theorem polyR_2_eq :
    polyR 2 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
      2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  have hmaps : ∀ w ∈ (Finset.univ : Finset (MarkovWords 2)), w.rank ∈ Finset.range 7 := fun w _ =>
    Finset.mem_range.mpr (by have := w.rank_le_max (by decide); omega)
  have hfib : polyR 2 =
      ∑ r ∈ Finset.range 7,
        (((Finset.univ.filter (fun w : MarkovWords 2 => w.rank = r)).card : ℕ) : Polynomial ℤ) *
          Polynomial.X ^ r := by
    unfold polyR
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      _ = ∑ _w ∈ Finset.univ.filter (fun w : MarkovWords 2 => w.rank = r),
            (Polynomial.X ^ r : Polynomial ℤ) :=
          Finset.sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
      _ = _ := by simp [nsmul_eq_mul]
  have c0 : (Finset.univ.filter (fun w : MarkovWords 2 => w.rank = 0)).card = 1 := by decide
  have c1 : (Finset.univ.filter (fun w : MarkovWords 2 => w.rank = 1)).card = 1 := by decide
  have c2 : (Finset.univ.filter (fun w : MarkovWords 2 => w.rank = 2)).card = 2 := by decide
  have c3 : (Finset.univ.filter (fun w : MarkovWords 2 => w.rank = 3)).card = 3 := by decide
  have c4 : (Finset.univ.filter (fun w : MarkovWords 2 => w.rank = 4)).card = 2 := by decide
  have c5 : (Finset.univ.filter (fun w : MarkovWords 2 => w.rank = 5)).card = 1 := by decide
  have c6 : (Finset.univ.filter (fun w : MarkovWords 2 => w.rank = 6)).card = 1 := by decide
  rw [hfib]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    c0, c1, c2, c3, c4, c5, c6]
  norm_num

/-- Centered first-difference coefficients `c_{k, j} = [(1 - X) B_k(X)]_{2k - 1 - j}`
(equal to the `[2j + 1]_X` multiplicity in the symmetric-unimodal decomposition of `B_k`). -/
noncomputable def diffB (k j : ℕ) : ℤ :=
  if j ≤ 2 * k - 1 then ((1 - Polynomial.X) * polyB k).coeff (2 * k - 1 - j) else 0

private theorem coeff_one_sub_X_mul (p : Polynomial ℤ) (r : ℕ) :
    ((1 - Polynomial.X) * p).coeff r =
      p.coeff r - if 1 ≤ r then p.coeff (r - 1) else 0 := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub]
  congr 1
  cases r with
  | zero => simp
  | succ r => simp

private theorem diffB_mirror {k : ℕ} (hk : 3 ≤ k) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) :
    ((1 - Polynomial.X) * polyB k).coeff (2 * k - 1 + t) = -diffB k (t - 1) := by
  have hle : t - 1 ≤ 2 * k - 1 := by omega
  unfold diffB
  simp only [hle, ↓reduceIte]
  rw [coeff_one_sub_X_mul, coeff_one_sub_X_mul]
  have hpos1 : 1 ≤ 2 * k - 1 + t := by omega
  simp only [hpos1, ↓reduceIte]
  have hs1 : 4 * k - 2 - (2 * k - 1 - (t - 1)) = 2 * k - 1 + t - 1 := by omega
  have hs2 : 4 * k - 2 - (2 * k - 1 - (t - 1) - 1) = 2 * k - 1 + t := by omega
  by_cases hpos2 : 1 ≤ 2 * k - 1 - (t - 1)
  · simp only [hpos2, ↓reduceIte]
    have e1 := polyB_coeff_symm hk (r := 2 * k - 1 - (t - 1)) (by omega)
    have e2 := polyB_coeff_symm hk (r := 2 * k - 1 - (t - 1) - 1) (by omega)
    rw [hs1] at e1
    rw [hs2] at e2
    omega
  · simp only [hpos2, ↓reduceIte]
    have ht_eq : t = 2 * k := by omega
    omega

private theorem coeff_X_mul_eq (p : Polynomial ℤ) (r : ℕ) :
    (Polynomial.X * p).coeff r = if 1 ≤ r then p.coeff (r - 1) else 0 := by
  cases r with
  | zero => simp
  | succ r => simp

private theorem coeff_step_mul_poly (p : Polynomial ℤ) (r : ℕ) :
    ((1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) * p).coeff r =
      p.coeff r + (if 1 ≤ r then p.coeff (r - 1) else 0) +
        (if 3 ≤ r then p.coeff (r - 3) else 0) +
        (if 4 ≤ r then p.coeff (r - 4) else 0) := by
  have hexp : (1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) * p =
      p + Polynomial.X * p + Polynomial.X ^ 3 * p + Polynomial.X ^ 4 * p := by ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_X_mul_eq, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']

/-- **Exact Centered Difference Recurrence for `B_k(X)` (`diffB_recurrence`):**
For every `k ≥ 3` and every `j : ℕ`, `c_{k+2, j}` satisfies:
- `j = 0`: `c_{k+2, 0} = c_{k+1, 2} - c_{k+1, 0} - c_{k, 0}`,
- `j = 1`: `c_{k+2, 1} = c_{k+1, 2} + c_{k+1, 3} - c_{k, 1}`,
- `j ≥ 2`: `c_{k+2, j} = c_{k+1, j-2} + c_{k+1, j-1} + c_{k+1, j+1} + c_{k+1, j+2} - c_{k, j}`. -/
theorem diffB_recurrence {k : ℕ} (hk : 3 ≤ k) :
    (diffB (k + 2) 0 = diffB (k + 1) 2 - diffB (k + 1) 0 - diffB k 0) ∧
    (diffB (k + 2) 1 = diffB (k + 1) 2 + diffB (k + 1) 3 - diffB k 1) ∧
    (∀ j : ℕ, 2 ≤ j →
      diffB (k + 2) j =
        diffB (k + 1) (j - 2) + diffB (k + 1) (j - 1) +
        diffB (k + 1) (j + 1) + diffB (k + 1) (j + 2) - diffB k j) := by
  have hmul : (1 - Polynomial.X) * polyB (k + 2) =
      (1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) * ((1 - Polynomial.X) * polyB (k + 1)) -
        Polynomial.X ^ 4 * ((1 - Polynomial.X) * polyB k) := by
    rw [polyB_recurrence hk]; ring
  have hcoeff : ∀ r : ℕ,
      ((1 - Polynomial.X) * polyB (k + 2)).coeff r =
        ((1 - Polynomial.X) * polyB (k + 1)).coeff r +
        (if 1 ≤ r then ((1 - Polynomial.X) * polyB (k + 1)).coeff (r - 1) else 0) +
        (if 3 ≤ r then ((1 - Polynomial.X) * polyB (k + 1)).coeff (r - 3) else 0) +
        (if 4 ≤ r then ((1 - Polynomial.X) * polyB (k + 1)).coeff (r - 4) else 0) -
        (if 4 ≤ r then ((1 - Polynomial.X) * polyB k).coeff (r - 4) else 0) := by
    intro r
    rw [hmul, Polynomial.coeff_sub, coeff_step_mul_poly, Polynomial.coeff_X_pow_mul']
  refine ⟨?_, ?_, ?_⟩
  · -- j = 0, r = 2k + 3
    have h0 : (0 : ℕ) ≤ 2 * (k + 2) - 1 := by omega
    have h1 : 1 ≤ 2 * (k + 2) - 1 := by omega
    have h3 : 3 ≤ 2 * (k + 2) - 1 := by omega
    have h4 : 4 ≤ 2 * (k + 2) - 1 := by omega
    have hc := hcoeff (2 * (k + 2) - 1)
    simp only [h1, h3, h4, ↓reduceIte] at hc
    have t0 : ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1) = -diffB (k + 1) 1 := by
      have e : 2 * (k + 2) - 1 = 2 * (k + 1) - 1 + 2 := by omega
      rw [e, diffB_mirror (by omega) (t := 2) (by decide) (by omega)]
    have t1 : ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - 1) = -diffB (k + 1) 0 := by
      have e : 2 * (k + 2) - 1 - 1 = 2 * (k + 1) - 1 + 1 := by omega
      rw [e, diffB_mirror (by omega) (t := 1) (by decide) (by omega)]
    have t3 : ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - 3) = diffB (k + 1) 1 := by
      unfold diffB
      have hle : 1 ≤ 2 * (k + 1) - 1 := by omega
      simp only [hle, ↓reduceIte]
      exact congrArg _ (by omega)
    have t4 : ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - 4) = diffB (k + 1) 2 := by
      unfold diffB
      have hle : 2 ≤ 2 * (k + 1) - 1 := by omega
      simp only [hle, ↓reduceIte]
      exact congrArg _ (by omega)
    have tk : ((1 - Polynomial.X) * polyB k).coeff (2 * (k + 2) - 1 - 4) = diffB k 0 := by
      unfold diffB
      have hle : 0 ≤ 2 * k - 1 := by omega
      simp only [hle, ↓reduceIte]
      exact congrArg _ (by omega)
    have hlhs : diffB (k + 2) 0 = ((1 - Polynomial.X) * polyB (k + 2)).coeff (2 * (k + 2) - 1) := by
      unfold diffB; simp only [h0, ↓reduceIte, Nat.sub_zero]
    rw [hlhs, hc, t0, t1, t3, t4, tk]
    ring
  · -- j = 1, r = 2k + 2
    have h0 : (1 : ℕ) ≤ 2 * (k + 2) - 1 := by omega
    have h1 : 1 ≤ 2 * (k + 2) - 1 - 1 := by omega
    have h3 : 3 ≤ 2 * (k + 2) - 1 - 1 := by omega
    have h4 : 4 ≤ 2 * (k + 2) - 1 - 1 := by omega
    have hc := hcoeff (2 * (k + 2) - 1 - 1)
    simp only [h1, h3, h4, ↓reduceIte] at hc
    have t0 : ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - 1) = -diffB (k + 1) 0 := by
      have e : 2 * (k + 2) - 1 - 1 = 2 * (k + 1) - 1 + 1 := by omega
      rw [e, diffB_mirror (by omega) (t := 1) (by decide) (by omega)]
    have t1 : ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - 1 - 1) = diffB (k + 1) 0 := by
      unfold diffB
      have hle : 0 ≤ 2 * (k + 1) - 1 := by omega
      simp only [hle, ↓reduceIte]
      exact congrArg _ (by omega)
    have t3 : ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - 1 - 3) = diffB (k + 1) 2 := by
      unfold diffB
      have hle : 2 ≤ 2 * (k + 1) - 1 := by omega
      simp only [hle, ↓reduceIte]
      exact congrArg _ (by omega)
    have t4 : ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - 1 - 4) = diffB (k + 1) 3 := by
      unfold diffB
      have hle : 3 ≤ 2 * (k + 1) - 1 := by omega
      simp only [hle, ↓reduceIte]
      exact congrArg _ (by omega)
    have tk : ((1 - Polynomial.X) * polyB k).coeff (2 * (k + 2) - 1 - 1 - 4) = diffB k 1 := by
      unfold diffB
      have hle : 1 ≤ 2 * k - 1 := by omega
      simp only [hle, ↓reduceIte]
      exact congrArg _ (by omega)
    have hlhs : diffB (k + 2) 1 = ((1 - Polynomial.X) * polyB (k + 2)).coeff (2 * (k + 2) - 1 - 1) := by
      unfold diffB; simp only [h0, ↓reduceIte]
    rw [hlhs, hc, t0, t1, t3, t4, tk]
    ring
  · -- j ≥ 2
    intro j hj
    by_cases hjb : j ≤ 2 * (k + 2) - 1
    · have hlhs : diffB (k + 2) j = ((1 - Polynomial.X) * polyB (k + 2)).coeff (2 * (k + 2) - 1 - j) := by
        unfold diffB; simp only [hjb, ↓reduceIte]
      rw [hlhs, hcoeff (2 * (k + 2) - 1 - j)]
      have h_t0 : ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - j) =
          diffB (k + 1) (j - 2) := by
        unfold diffB
        have hle : j - 2 ≤ 2 * (k + 1) - 1 := by omega
        simp only [hle, ↓reduceIte]
        congr 1; omega
      have h_t1 : (if 1 ≤ 2 * (k + 2) - 1 - j then
            ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - j - 1) else 0) =
          diffB (k + 1) (j - 1) := by
        unfold diffB
        split_ifs with ha hb
        · congr 1; omega
        · omega
        · omega
        · rfl
      have h_t3 : (if 3 ≤ 2 * (k + 2) - 1 - j then
            ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - j - 3) else 0) =
          diffB (k + 1) (j + 1) := by
        unfold diffB
        split_ifs with ha hb
        · congr 1; omega
        · omega
        · omega
        · rfl
      have h_t4 : (if 4 ≤ 2 * (k + 2) - 1 - j then
            ((1 - Polynomial.X) * polyB (k + 1)).coeff (2 * (k + 2) - 1 - j - 4) else 0) =
          diffB (k + 1) (j + 2) := by
        unfold diffB
        split_ifs with ha hb
        · congr 1; omega
        · omega
        · omega
        · rfl
      have h_tk : (if 4 ≤ 2 * (k + 2) - 1 - j then
            ((1 - Polynomial.X) * polyB k).coeff (2 * (k + 2) - 1 - j - 4) else 0) =
          diffB k j := by
        unfold diffB
        split_ifs with ha hb
        · congr 1; omega
        · omega
        · omega
        · rfl
      rw [h_t0, h_t1, h_t3, h_t4, h_tk]
    · unfold diffB
      have h1 : ¬ j - 2 ≤ 2 * (k + 1) - 1 := by omega
      have h2 : ¬ j - 1 ≤ 2 * (k + 1) - 1 := by omega
      have h3 : ¬ j + 1 ≤ 2 * (k + 1) - 1 := by omega
      have h4 : ¬ j + 2 ≤ 2 * (k + 1) - 1 := by omega
      have h5 : ¬ j ≤ 2 * k - 1 := by omega
      simp [hjb, h1, h2, h3, h4, h5]

/-- Explicit closed form for `polyB 3`, `polyB 4`, and `polyB 5` derived algebraically from `W_2`. -/
private theorem polyB_3_4_5_eq :
    (polyB 3 = 1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 +
      4 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 +
      4 * Polynomial.X ^ 7 + 2 * Polynomial.X ^ 8 + 2 * Polynomial.X ^ 9 + Polynomial.X ^ 10) ∧
    (polyB 4 = 1 + 3 * Polynomial.X + 4 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 +
      10 * Polynomial.X ^ 4 + 11 * Polynomial.X ^ 5 + 13 * Polynomial.X ^ 6 +
      14 * Polynomial.X ^ 7 + 13 * Polynomial.X ^ 8 + 11 * Polynomial.X ^ 9 +
      10 * Polynomial.X ^ 10 + 7 * Polynomial.X ^ 11 + 4 * Polynomial.X ^ 12 +
      3 * Polynomial.X ^ 13 + Polynomial.X ^ 14) ∧
    (polyB 5 = 1 + 4 * Polynomial.X + 7 * Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 +
      20 * Polynomial.X ^ 4 + 26 * Polynomial.X ^ 5 + 33 * Polynomial.X ^ 6 +
      40 * Polynomial.X ^ 7 + 44 * Polynomial.X ^ 8 + 44 * Polynomial.X ^ 9 +
      44 * Polynomial.X ^ 10 + 40 * Polynomial.X ^ 11 + 33 * Polynomial.X ^ 12 +
      26 * Polynomial.X ^ 13 + 20 * Polynomial.X ^ 14 + 12 * Polynomial.X ^ 15 +
      7 * Polynomial.X ^ 16 + 4 * Polynomial.X ^ 17 + Polynomial.X ^ 18) := by
  have hR3 : polyR 3 = 1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 +
      6 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 6 +
      5 * Polynomial.X ^ 7 + 3 * Polynomial.X ^ 8 + 2 * Polynomial.X ^ 9 + Polynomial.X ^ 10 := by
    have h := polyR_succ (m := 2) (by decide)
    rw [polyS0_2_eq, polyR_2_eq, polyS2_2_eq] at h
    rw [h]; ring
  have hR4 : polyR 4 = 1 + 3 * Polynomial.X + 5 * Polynomial.X ^ 2 + 9 * Polynomial.X ^ 3 +
      13 * Polynomial.X ^ 4 + 16 * Polynomial.X ^ 5 + 19 * Polynomial.X ^ 6 +
      21 * Polynomial.X ^ 7 + 19 * Polynomial.X ^ 8 + 16 * Polynomial.X ^ 9 +
      13 * Polynomial.X ^ 10 + 9 * Polynomial.X ^ 11 + 5 * Polynomial.X ^ 12 +
      3 * Polynomial.X ^ 13 + Polynomial.X ^ 14 := by
    have h := polyR_second_order_recurrence (k := 2) (by decide)
    have h' : polyR 4 = (1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) * polyR 3 -
        Polynomial.X ^ 4 * polyR 2 - Polynomial.X ^ 5 * (1 - Polynomial.X ^ 2) ^ 2 := by
      linear_combination h
    rw [h', hR3, polyR_2_eq]; ring
  have hB3 : polyB 3 = 1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 +
      4 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 +
      4 * Polynomial.X ^ 7 + 2 * Polynomial.X ^ 8 + 2 * Polynomial.X ^ 9 + Polynomial.X ^ 10 := by
    unfold polyB; rw [hR3, polyR_2_eq]; ring
  have hB4 : polyB 4 = 1 + 3 * Polynomial.X + 4 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 +
      10 * Polynomial.X ^ 4 + 11 * Polynomial.X ^ 5 + 13 * Polynomial.X ^ 6 +
      14 * Polynomial.X ^ 7 + 13 * Polynomial.X ^ 8 + 11 * Polynomial.X ^ 9 +
      10 * Polynomial.X ^ 10 + 7 * Polynomial.X ^ 11 + 4 * Polynomial.X ^ 12 +
      3 * Polynomial.X ^ 13 + Polynomial.X ^ 14 := by
    unfold polyB; rw [hR4, hR3]; ring
  have hB5 : polyB 5 = 1 + 4 * Polynomial.X + 7 * Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 +
      20 * Polynomial.X ^ 4 + 26 * Polynomial.X ^ 5 + 33 * Polynomial.X ^ 6 +
      40 * Polynomial.X ^ 7 + 44 * Polynomial.X ^ 8 + 44 * Polynomial.X ^ 9 +
      44 * Polynomial.X ^ 10 + 40 * Polynomial.X ^ 11 + 33 * Polynomial.X ^ 12 +
      26 * Polynomial.X ^ 13 + 20 * Polynomial.X ^ 14 + 12 * Polynomial.X ^ 15 +
      7 * Polynomial.X ^ 16 + 4 * Polynomial.X ^ 17 + Polynomial.X ^ 18 := by
    have h := polyB_recurrence (k := 3) (by decide)
    rw [h, hB4, hB3]; ring
  exact ⟨hB3, hB4, hB5⟩

/-- Inductive unimodality invariant `Inv(k)` on the centered differences `c_{k, j} = diffB k j`
for `k ≥ 4`: nonnegativity, shift-2 dominance `c_{k, j} ≤ c_{k+1, j+2}`, and three low-index
coupling inequalities closing the induction in one step. -/
def DiffBInv (k : ℕ) : Prop :=
  (∀ j : ℕ, 0 ≤ diffB k j) ∧
  (∀ j : ℕ, 0 ≤ diffB (k + 1) j) ∧
  (∀ j : ℕ, diffB k j ≤ diffB (k + 1) (j + 2)) ∧
  (diffB (k + 1) 0 + diffB k 0 ≤ diffB (k + 1) 2) ∧
  (diffB (k + 1) 2 ≤ diffB (k + 1) 1 + diffB (k + 1) 3) ∧
  (diffB k 1 ≤ diffB (k + 1) 2)

private theorem diffB_inv_base : DiffBInv 4 := by
  obtain ⟨_, hB4, hB5⟩ := polyB_3_4_5_eq
  have hq4 : (1 - Polynomial.X) * polyB 4 =
      1 + 2 * Polynomial.X + Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
      3 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + 2 * Polynomial.X ^ 6 +
      Polynomial.X ^ 7 - Polynomial.X ^ 8 - 2 * Polynomial.X ^ 9 -
      Polynomial.X ^ 10 - 3 * Polynomial.X ^ 11 - 3 * Polynomial.X ^ 12 -
      Polynomial.X ^ 13 - 2 * Polynomial.X ^ 14 - Polynomial.X ^ 15 := by
    rw [hB4]; ring
  have hq5 : (1 - Polynomial.X) * polyB 5 =
      1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 +
      8 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 5 + 7 * Polynomial.X ^ 6 +
      7 * Polynomial.X ^ 7 + 4 * Polynomial.X ^ 8 - 4 * Polynomial.X ^ 11 -
      7 * Polynomial.X ^ 12 - 7 * Polynomial.X ^ 13 - 6 * Polynomial.X ^ 14 -
      8 * Polynomial.X ^ 15 - 5 * Polynomial.X ^ 16 - 3 * Polynomial.X ^ 17 -
      3 * Polynomial.X ^ 18 - Polynomial.X ^ 19 := by
    rw [hB5]; ring
  have hv4 : ∀ j : ℕ, diffB 4 j =
      match j with
      | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 3 | 5 => 1 | 6 => 2 | 7 => 1 | _ => 0 := by
    intro j
    unfold diffB
    by_cases hle : j ≤ 7
    · simp only [show 2 * 4 - 1 = 7 from rfl, hle, ↓reduceIte, hq4]
      interval_cases j <;>
        simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    · have hgt : 7 < j := by omega
      simp only [show 2 * 4 - 1 = 7 from rfl, hle, ↓reduceIte]
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp at hgt ⊢
  have hv5 : ∀ j : ℕ, diffB 5 j =
      match j with
      | 0 => 0 | 1 => 4 | 2 => 7 | 3 => 7 | 4 => 6 | 5 => 8 | 6 => 5 | 7 => 3
      | 8 => 3 | 9 => 1 | _ => 0 := by
    intro j
    unfold diffB
    by_cases hle : j ≤ 9
    · simp only [show 2 * 5 - 1 = 9 from rfl, hle, ↓reduceIte, hq5]
      interval_cases j <;>
        simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    · have hgt : 9 < j := by omega
      simp only [show 2 * 5 - 1 = 9 from rfl, hle, ↓reduceIte]
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp at hgt ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [hv4 j]; rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> norm_num
  · intro j; rw [hv5 j]; rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> norm_num
  · intro j; rw [hv4 j, hv5 (j + 2)]; rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> norm_num
  · rw [hv5 0, hv4 0, hv5 2]; norm_num
  · rw [hv5 2, hv5 1, hv5 3]; norm_num
  · rw [hv4 1, hv5 2]; norm_num

theorem diffB_inv_all {k : ℕ} (hk : 4 ≤ k) : DiffBInv k := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 4 := ⟨k - 4, by omega⟩
  clear hk
  induction d with
  | zero => exact diffB_inv_base
  | succ d ih =>
    obtain ⟨hP1a, hP1b, hP2, hP3, hP4, hP5⟩ := ih
    obtain ⟨hrec0, hrec1, hrec2⟩ := diffB_recurrence (k := d + 4) (by omega)
    have hP1c : ∀ j : ℕ, 0 ≤ diffB (d + 4 + 2) j := by
      intro j
      match j with
      | 0 => linarith [hrec0, hP3]
      | 1 => linarith [hrec1, hP1b 2, hP2 1]
      | j + 2 =>
        have hr := hrec2 (j + 2) (by omega)
        have hs1 : j + 2 - 2 = j := by omega
        have hs2 : j + 2 - 1 = j + 1 := by omega
        rw [hs1, hs2] at hr
        linarith [hP1b j, hP1b (j + 1), hP1b (j + 3), hP2 (j + 2)]
    have hP2' : ∀ j : ℕ, diffB (d + 4 + 1) j ≤ diffB (d + 4 + 2) (j + 2) := by
      intro j
      have hr := hrec2 (j + 2) (by omega)
      have hs1 : j + 2 - 2 = j := by omega
      have hs2 : j + 2 - 1 = j + 1 := by omega
      rw [hs1, hs2] at hr
      linarith [hP1b (j + 1), hP1b (j + 3), hP2 (j + 2)]
    have hP5' : diffB (d + 4 + 1) 1 ≤ diffB (d + 4 + 2) 2 := by
      have hr := hrec2 2 (by omega)
      norm_num at hr
      linarith [hP1b 0, hP1b 3, hP2 2]
    have hP3' : diffB (d + 4 + 2) 0 + diffB (d + 4 + 1) 0 ≤ diffB (d + 4 + 2) 2 := by
      have hr := hrec2 2 (by omega)
      norm_num at hr
      linarith [hrec0, hP1a 0, hP1b 0, hP4, hP2 2]
    have hP4' : diffB (d + 4 + 2) 2 ≤ diffB (d + 4 + 2) 1 + diffB (d + 4 + 2) 3 := by
      have hr2 := hrec2 2 (by omega)
      have hr3 := hrec2 3 (by omega)
      norm_num at hr2 hr3
      linarith [hrec1, hP3, hP5, hP2 3, hP1a 0, hP1a 2]
    exact ⟨hP1b, hP1c, hP2', hP3', hP4', hP5'⟩

/-- Every centered difference `diffB k j` is nonnegative for **all** `k ≥ 3` and `j : ℕ`. -/
theorem diffB_nonneg {k : ℕ} (hk : 3 ≤ k) (j : ℕ) : 0 ≤ diffB k j := by
  by_cases h4 : 4 ≤ k
  · exact (diffB_inv_all h4).1 j
  · have hk3 : k = 3 := by omega
    subst hk3
    obtain ⟨hB3, _, _⟩ := polyB_3_4_5_eq
    have hq3 : (1 - Polynomial.X) * polyB 3 =
        1 + Polynomial.X + 2 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 8 -
        Polynomial.X ^ 10 - Polynomial.X ^ 11 := by
      rw [hB3]; ring
    unfold diffB
    by_cases hle : j ≤ 5
    · simp only [show 2 * 3 - 1 = 5 from rfl, hle, ↓reduceIte, hq3]
      interval_cases j <;>
        simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    · simp only [show 2 * 3 - 1 = 5 from rfl, hle, ↓reduceIte, le_rfl]

/-- **`B_k(X)` is Unimodal for All `k ≥ 3` (`polyB_unimodal`):**
For every `k ≥ 3` and `r < 2k - 1`, `(polyB k).coeff r ≤ (polyB k).coeff (r + 1)`. -/
theorem polyB_unimodal {k : ℕ} (hk : 3 ≤ k) {r : ℕ} (hr : r < 2 * k - 1) :
    (polyB k).coeff r ≤ (polyB k).coeff (r + 1) := by
  have hge := diffB_nonneg hk (2 * k - 1 - (r + 1))
  have hle : 2 * k - 1 - (r + 1) ≤ 2 * k - 1 := by omega
  unfold diffB at hge
  simp only [hle, ↓reduceIte] at hge
  have heq : 2 * k - 1 - (2 * k - 1 - (r + 1)) = r + 1 := by omega
  rw [heq, coeff_one_sub_X_mul] at hge
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hge
  linarith

/-- **Unconditional All-`k ≥ 2` Rank-Unimodality of `MarkovWords k` (`rank_unimodal_markovWords`):**
For **every** `k ≥ 2`:
1. `|V_r(W_k)| ≤ |V_{r+1}(W_k)|` for all `r < 2k - 1` (weakly increasing up to the middle rank), and
2. `|V_{r+1}(W_k)| ≤ |V_r(W_k)|` for all `2k - 1 ≤ r < 4k - 2` (weakly decreasing past middle rank). -/
theorem rank_unimodal_markovWords {k : ℕ} (hk : 2 ≤ k) :
    (∀ r : ℕ, r < 2 * k - 1 →
      (Finset.univ.filter (fun w : MarkovWords k => w.rank = r)).card ≤
      (Finset.univ.filter (fun w : MarkovWords k => w.rank = r + 1)).card) ∧
    (∀ r : ℕ, 2 * k - 1 ≤ r → r < 4 * k - 2 →
      (Finset.univ.filter (fun w : MarkovWords k => w.rank = r + 1)).card ≤
      (Finset.univ.filter (fun w : MarkovWords k => w.rank = r)).card) := by
  have hinc : ∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, r < 2 * m - 1 →
      (polyR m).coeff r ≤ (polyR m).coeff (r + 1) := by
    intro m hm
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 2 := ⟨m - 2, by omega⟩
    induction d with
    | zero =>
      intro r hr
      rw [polyR_2_eq]
      interval_cases r <;>
        simp [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    | succ d ih =>
      intro r hr
      have hB : polyR (d + 3) = polyB (d + 3) + Polynomial.X ^ 2 * polyR (d + 2) := by
        unfold polyB; simp
      rw [hB, Polynomial.coeff_add, Polynomial.coeff_add]
      have h1 := polyB_unimodal (k := d + 3) (by omega) hr
      have h2 : (Polynomial.X ^ 2 * polyR (d + 2)).coeff r ≤
          (Polynomial.X ^ 2 * polyR (d + 2)).coeff (r + 1) := by
        rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
        by_cases hr2 : 2 ≤ r
        · have hr2' : 2 ≤ r + 1 := by omega
          simp only [hr2, hr2', ↓reduceIte]
          have hs : r + 1 - 2 = (r - 2) + 1 := by omega
          rw [hs]
          exact ih (by omega) (r - 2) (by omega)
        · by_cases hr2' : 2 ≤ r + 1
          · simp only [hr2, hr2', ↓reduceIte]
            rw [polyR_coeff_eq_card]
            exact Nat.cast_nonneg _
          · simp only [hr2, hr2', ↓reduceIte, le_rfl]
      linarith
  refine ⟨fun r hr => ?_, fun r hr1 hr2 => ?_⟩
  · have h := hinc k hk r hr
    rw [polyR_coeff_eq_card, polyR_coeff_eq_card] at h
    exact_mod_cast h
  · rw [rank_symmetry_markovWords hk (r := r + 1) (by omega),
      rank_symmetry_markovWords hk (r := r) (by omega)]
    have h := hinc k hk (4 * k - 2 - (r + 1)) (by omega)
    have hstep : 4 * k - 2 - (r + 1) + 1 = 4 * k - 2 - r := by omega
    rw [hstep, polyR_coeff_eq_card, polyR_coeff_eq_card] at h
    exact_mod_cast h

/-- **Unconditional All-`k ≥ 2` Rank-Unimodality of `L(3, 2k)` (`rank_unimodal_domino3`):**
For **every** `k ≥ 2`, the width-3 rectangular domino flip lattice `OrderIdeal (DominoPoset 3 (2 * k))`
is unconditionally rank-unimodal (and rank-symmetric by `rank_symmetry_domino3`), extending
width-2 fence unimodality unconditionally to the entire width-3 infinite family. -/
theorem rank_unimodal_domino3 {k : ℕ} (hk : 2 ≤ k) :
    (∀ r : ℕ, r < 2 * k - 1 →
      (Finset.univ.filter (fun I : OrderIdeal (DominoPoset 3 (2 * k)) => I.card = r)).card ≤
      (Finset.univ.filter (fun I : OrderIdeal (DominoPoset 3 (2 * k)) => I.card = r + 1)).card) ∧
    (∀ r : ℕ, 2 * k - 1 ≤ r → r < 4 * k - 2 →
      (Finset.univ.filter (fun I : OrderIdeal (DominoPoset 3 (2 * k)) => I.card = r + 1)).card ≤
      (Finset.univ.filter (fun I : OrderIdeal (DominoPoset 3 (2 * k)) => I.card = r)).card) := by
  have hiso : ∀ t : ℕ,
      (Finset.univ.filter (fun I : OrderIdeal (DominoPoset 3 (2 * k)) => I.card = t)).card =
        (Finset.univ.filter (fun w : MarkovWords k => w.rank = t)).card := by
    intro t
    refine Finset.card_bij (fun I _ => prop_E1_orderIso_markovWords hk I) ?_ ?_ ?_
    · intro I hI
      exact mem_filter.mpr ⟨mem_univ _, (prop_E1_rank_eq hk I).trans (mem_filter.mp hI).2⟩
    · intro I₁ _ I₂ _ heq
      exact (prop_E1_orderIso_markovWords hk).injective heq
    · intro w hw
      refine ⟨(prop_E1_orderIso_markovWords hk).symm w, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        (prop_E1_orderIso_markovWords hk).apply_symm_apply w⟩
      have h := prop_E1_rank_eq hk ((prop_E1_orderIso_markovWords hk).symm w)
      rw [(prop_E1_orderIso_markovWords hk).apply_symm_apply w] at h
      exact h.symm.trans (mem_filter.mp hw).2
  obtain ⟨h1, h2⟩ := rank_unimodal_markovWords hk
  exact ⟨fun r hr => by rw [hiso r, hiso (r + 1)]; exact h1 r hr,
    fun r hr1 hr2 => by rw [hiso r, hiso (r + 1)]; exact h2 r hr1 hr2⟩

end Width3Unimodality

/-! ## 6. Proposition H2 (`TernaryWords k`) & Theorem H1 (All-`k ≥ 2` Negation-Paired SCD No-Go) -/

section PropH2AndTheoremH1

/-- Validity predicate for a width-3 ternary Boolean-fiber word `(m, β)` in
`{-1, 0, 1}^k × {-1, 0, 1}^{k-1}` (Proposition H2). -/
def IsValidTernaryWord {k : ℕ} (m : Fin k → ℤ) (β : Fin (k - 1) → ℤ) : Prop :=
  (∀ j : Fin k, -1 ≤ m j ∧ m j ≤ 1) ∧
  (∀ j : Fin (k - 1), -1 ≤ β j ∧ β j ≤ 1) ∧
  (∀ j : Fin (k - 1), (hj0 : j.1 < k) → (hj1 : j.1 + 1 < k) →
    (β j = -1 → m ⟨j.1, hj0⟩ = -1 ∧ m ⟨j.1 + 1, hj1⟩ = -1) ∧
    (β j = 1 → m ⟨j.1, hj0⟩ = 1 ∧ m ⟨j.1 + 1, hj1⟩ = 1))

/-- Ternary Boolean-fiber poset `U_k ⊂ {-1, 0, +1}^{2k - 1}` ordered componentwise (Proposition H2). -/
@[ext]
structure TernaryWords (k : ℕ) where
  m : Fin k → ℤ
  β : Fin (k - 1) → ℤ
  valid : IsValidTernaryWord m β
  deriving DecidableEq

namespace TernaryWords

instance instPartialOrder (k : ℕ) : PartialOrder (TernaryWords k) where
  le u v := (∀ j : Fin k, u.m j ≤ v.m j) ∧ (∀ j : Fin (k - 1), u.β j ≤ v.β j)
  le_refl _ := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨fun j => le_trans (h1.1 j) (h2.1 j), fun j => le_trans (h1.2 j) (h2.2 j)⟩
  le_antisymm _ _ h1 h2 :=
    TernaryWords.ext (funext fun j => le_antisymm (h1.1 j) (h2.1 j))
      (funext fun j => le_antisymm (h1.2 j) (h2.2 j))

/-- Centered rank `∑ m_j + ∑ β_j` of a ternary word `u ∈ U_k`. -/
def centeredRank {k : ℕ} (u : TernaryWords k) : ℤ :=
  (∑ j : Fin k, u.m j) + ∑ j : Fin (k - 1), u.β j

end TernaryWords

/-- Forward map `MarkovWords k → TernaryWords k` (`m_j = clamp(w_j, -1, 1)`, `β_j = w_{j+1} - m_{j+1}`). -/
def markovToTernary {k : ℕ} (w : MarkovWords k) : TernaryWords k where
  m j := max (-1) (min 1 (w.val j))
  β j := w.val ⟨j.1 + 1, by have := j.2; omega⟩ - max (-1) (min 1 (w.val ⟨j.1 + 1, by have := j.2; omega⟩))
  valid := by
    refine ⟨fun j => by simp only [max_def, min_def]; split_ifs <;> omega, fun j => ?_, fun j hj0 hj1 => ?_⟩
    · have h1 := w.val_ge_neg_two ⟨j.1 + 1, by have := j.2; omega⟩
      have h2 := w.val_le_two ⟨j.1 + 1, by have := j.2; omega⟩
      simp only [max_def, min_def]; split_ifs <;> omega
    · have htr := w.valid.2 ⟨j.1, hj0⟩ hj1
      have h1 := w.val_ge_neg_two ⟨j.1 + 1, hj1⟩
      have h2 := w.val_le_two ⟨j.1 + 1, hj1⟩
      have h0a := w.val_ge_neg_two ⟨j.1, hj0⟩
      have h0b := w.val_le_two ⟨j.1, hj0⟩
      constructor
      · intro hneg
        simp only [max_def, min_def] at hneg ⊢
        have hw : w.val ⟨j.1 + 1, hj1⟩ = -2 := by split_ifs at hneg <;> omega
        have hprev := htr.1 hw
        split_ifs <;> omega
      · intro hpos
        simp only [max_def, min_def] at hpos ⊢
        have hw : w.val ⟨j.1 + 1, hj1⟩ = 2 := by split_ifs at hpos <;> omega
        have hprev := htr.2 hw
        split_ifs <;> omega

/-- Inverse map `TernaryWords k → MarkovWords k` (`w_0 = m_0`, `w_{j+1} = m_{j+1} + β_j`). -/
def ternaryToMarkov {k : ℕ} (u : TernaryWords k) : MarkovWords k where
  val j := if hj : 0 < j.1 then u.m j + u.β ⟨j.1 - 1, by have := j.2; omega⟩ else u.m j
  valid := by
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, lt_self_iff_false, ↓reduceDIte]
        exact u.valid.1 j
      · have hpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        simp only [hj0, hpos, ↓reduceIte, ↓reduceDIte]
        have hm := u.valid.1 j
        have hβ := u.valid.2.1 ⟨j.1 - 1, by have := j.2; omega⟩
        omega
    · have hpos1 : 0 < (⟨j.1 + 1, hj⟩ : Fin k).1 := Nat.succ_pos j.1
      have hfin : (⟨(⟨j.1 + 1, hj⟩ : Fin k).1 - 1, by omega⟩ : Fin (k - 1)) =
          ⟨j.1, by omega⟩ := Fin.ext (by simp)
      have htr := u.valid.2.2 ⟨j.1, by omega⟩ j.2 hj
      have hm1 := u.valid.1 ⟨j.1 + 1, hj⟩
      have hβ1 := u.valid.2.1 ⟨j.1, by omega⟩
      have hm0 := u.valid.1 j
      dsimp only
      simp only [hpos1, ↓reduceDIte, hfin]
      constructor
      · intro hneg2
        have hβeq : u.β ⟨j.1, by omega⟩ = -1 := by omega
        have hm0eq : u.m j = -1 := (htr.1 hβeq).1
        by_cases hj0 : 0 < j.1
        · simp only [hj0, ↓reduceDIte, hm0eq]
          have hβ0 := u.valid.2.1 ⟨j.1 - 1, by have := j.2; omega⟩
          have htr0 := u.valid.2.2 ⟨j.1 - 1, by have := j.2; omega⟩ (by have := j.2; omega) (by have := j.2; omega)
          have hne1 : u.β ⟨j.1 - 1, by have := j.2; omega⟩ ≠ 1 := by
            intro h1; have hres := (htr0.2 h1).2
            have heqj : (⟨j.1 - 1 + 1, (by have := j.2; omega)⟩ : Fin k) = j := Fin.ext (by simp; omega)
            rw [heqj] at hres; omega
          omega
        · simp only [hj0, ↓reduceDIte, hm0eq, le_rfl]
      · intro hpos2
        have hβeq : u.β ⟨j.1, by omega⟩ = 1 := by omega
        have hm0eq : u.m j = 1 := (htr.2 hβeq).1
        by_cases hj0 : 0 < j.1
        · simp only [hj0, ↓reduceDIte, hm0eq]
          have hβ0 := u.valid.2.1 ⟨j.1 - 1, by have := j.2; omega⟩
          have htr0 := u.valid.2.2 ⟨j.1 - 1, by have := j.2; omega⟩ (by have := j.2; omega) (by have := j.2; omega)
          have hne1 : u.β ⟨j.1 - 1, by have := j.2; omega⟩ ≠ -1 := by
            intro h1; have hres := (htr0.1 h1).2
            have heqj : (⟨j.1 - 1 + 1, (by have := j.2; omega)⟩ : Fin k) = j := Fin.ext (by simp; omega)
            rw [heqj] at hres; omega
          omega
        · simp only [hj0, ↓reduceDIte, hm0eq, le_rfl]

/-- Order isomorphism `MarkovWords k ≃o TernaryWords k` for all `k ≥ 2`. -/
def markovOrderIsoTernary {k : ℕ} (_hk : 2 ≤ k) : MarkovWords k ≃o TernaryWords k where
  toFun := markovToTernary
  invFun := ternaryToMarkov
  left_inv w := by
    ext j
    simp only [ternaryToMarkov, markovToTernary]
    by_cases hj : 0 < j.1
    · simp only [hj, dite_true]
      have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by simp; omega)
      rw [hfin]; omega
    · simp only [hj, dite_false]
      have hb := w.val_zero_bounds j (by omega)
      simp only [max_def, min_def]; split_ifs <;> omega
  right_inv u := by
    ext j
    · simp only [markovToTernary, ternaryToMarkov]
      by_cases hj : 0 < j.1
      · simp only [hj, dite_true]
        have hm := u.valid.1 j
        have hβ := u.valid.2.1 ⟨j.1 - 1, by have := j.2; omega⟩
        have htr := u.valid.2.2 ⟨j.1 - 1, by have := j.2; omega⟩ (by have := j.2; omega) (by have := j.2; omega)
        have hfin : (⟨j.1 - 1 + 1, (by have := j.2; omega)⟩ : Fin k) = j := Fin.ext (by simp; omega)
        rw [hfin] at htr
        simp only [max_def, min_def]
        by_cases hneg : u.β ⟨j.1 - 1, by have := j.2; omega⟩ = -1
        · have := (htr.1 hneg).2; split_ifs <;> omega
        · by_cases hpos : u.β ⟨j.1 - 1, by have := j.2; omega⟩ = 1
          · have := (htr.2 hpos).2; split_ifs <;> omega
          · split_ifs <;> omega
      · simp only [hj, dite_false]
        have hm := u.valid.1 j
        simp only [max_def, min_def]; split_ifs <;> omega
    · simp only [markovToTernary, ternaryToMarkov]
      have hpos : 0 < (⟨j.1 + 1, by have := j.2; omega⟩ : Fin k).1 := Nat.succ_pos j.1
      simp only [hpos, dite_true]
      have hfin : (⟨j.1 + 1 - 1, by have := j.2; omega⟩ : Fin (k - 1)) = j := Fin.ext (by simp)
      rw [hfin]
      have hm := u.valid.1 ⟨j.1 + 1, by have := j.2; omega⟩
      have hβ := u.valid.2.1 j
      have htr := u.valid.2.2 j (by have := j.2; omega) (by have := j.2; omega)
      simp only [max_def, min_def]
      by_cases hneg : u.β j = -1
      · have := (htr.1 hneg).2; split_ifs <;> omega
      · by_cases hpos1 : u.β j = 1
        · have := (htr.2 hpos1).2; split_ifs <;> omega
        · split_ifs <;> omega
  map_rel_iff' {w₁ w₂} := by
    change ((∀ j : Fin k, max (-1) (min 1 (w₁.val j)) ≤ max (-1) (min 1 (w₂.val j))) ∧
      (∀ j : Fin (k - 1),
        w₁.val ⟨j.1 + 1, by have := j.2; omega⟩ -
          max (-1) (min 1 (w₁.val ⟨j.1 + 1, by have := j.2; omega⟩)) ≤
        w₂.val ⟨j.1 + 1, by have := j.2; omega⟩ -
          max (-1) (min 1 (w₂.val ⟨j.1 + 1, by have := j.2; omega⟩)))) ↔
      ∀ j : Fin k, w₁.val j ≤ w₂.val j
    constructor
    · rintro ⟨hm, hβ⟩ j
      by_cases hj : 0 < j.1
      · have h1 := hm j
        have h2 := hβ ⟨j.1 - 1, by have := j.2; omega⟩
        have hfin : (⟨(⟨j.1 - 1, by have := j.2; omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = j :=
          Fin.ext (by simp; omega)
        rw [hfin] at h2
        omega
      · have h1 := hm j
        have hb1 := w₁.val_zero_bounds j (by omega)
        have hb2 := w₂.val_zero_bounds j (by omega)
        simp only [max_def, min_def] at h1; split_ifs at h1 <;> omega
    · intro hle
      refine ⟨fun j => by have := hle j; simp only [max_def, min_def]; split_ifs <;> omega, fun j => ?_⟩
      have := hle ⟨j.1 + 1, by have := j.2; omega⟩
      simp only [max_def, min_def]; split_ifs <;> omega

/-- **Proposition H2 (`prop_H2_orderIso_ternaryWords`):**
Canonical graded order isomorphism `OrderIdeal (DominoPoset 3 (2 * k)) ≃o TernaryWords k` for
**every** `k ≥ 2`. -/
def prop_H2_orderIso_ternaryWords {k : ℕ} (hk : 2 ≤ k) :
    OrderIdeal (DominoPoset 3 (2 * k)) ≃o TernaryWords k :=
  (prop_E1_orderIso_markovWords hk).trans (markovOrderIsoTernary hk)

/-- **Proposition H2 Centered Rank Identity (`prop_H2_rank_eq`):**
For every `k ≥ 2` and `I : OrderIdeal (DominoPoset 3 (2 * k))`,
`(prop_H2_orderIso_ternaryWords hk I).centeredRank = |I| - (2k - 1)`. -/
theorem prop_H2_rank_eq {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (DominoPoset 3 (2 * k))) :
    (prop_H2_orderIso_ternaryWords hk I).centeredRank = (I.card : ℤ) - (2 * (k : ℤ) - 1) := by
  let w := prop_E1_orderIso_markovWords hk I
  rw [← prop_E1_rank_eq hk I]
  change (markovToTernary w).centeredRank = (w.rank : ℤ) - (2 * (k : ℤ) - 1)
  rw [w.rank_centered hk]
  unfold TernaryWords.centeredRank markovToTernary
  have hsplit : (∑ j : Fin k, w.val j) =
      w.val ⟨0, by omega⟩ +
      ∑ j : Fin (k - 1), w.val ⟨j.1 + 1, by have := j.2; omega⟩ := by
    have h0 : k = (k - 1) + 1 := by omega
    conv_lhs =>
      rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin k))]
    congr 1
    refine Finset.sum_bij (fun j _ => ⟨j.1 - 1, by have := j.2; omega⟩) ?_ ?_ ?_ ?_
    · intro j _; exact mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have hne1 : j₁.1 ≠ 0 := fun h => (mem_erase.mp hj₁).1 (Fin.ext h)
      have hne2 : j₂.1 ≠ 0 := fun h => (mem_erase.mp hj₂).1 (Fin.ext h)
      have hv := congrArg Fin.val heq
      exact Fin.ext (by simp at hv; omega)
    · intro t _
      refine ⟨⟨t.1 + 1, by have := t.2; omega⟩, mem_erase.mpr ⟨by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega, mem_univ _⟩,
        Fin.ext (by simp)⟩
    · intro j hj
      have hne : j.1 ≠ 0 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
      congr 1; exact Fin.ext (by simp; omega)
  have hsplit_m : (∑ j : Fin k, max (-1) (min 1 (w.val j))) =
      max (-1) (min 1 (w.val ⟨0, by omega⟩)) +
      ∑ j : Fin (k - 1), max (-1) (min 1 (w.val ⟨j.1 + 1, by have := j.2; omega⟩)) := by
    conv_lhs =>
      rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin k))]
    congr 1
    refine Finset.sum_bij (fun j _ => ⟨j.1 - 1, by have := j.2; omega⟩) ?_ ?_ ?_ ?_
    · intro j _; exact mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have hne1 : j₁.1 ≠ 0 := fun h => (mem_erase.mp hj₁).1 (Fin.ext h)
      have hne2 : j₂.1 ≠ 0 := fun h => (mem_erase.mp hj₂).1 (Fin.ext h)
      have hv := congrArg Fin.val heq
      exact Fin.ext (by simp at hv; omega)
    · intro t _
      refine ⟨⟨t.1 + 1, by have := t.2; omega⟩, mem_erase.mpr ⟨by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega, mem_univ _⟩,
        Fin.ext (by simp)⟩
    · intro j hj
      have hne : j.1 ≠ 0 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
      congr 3; exact Fin.ext (by simp; omega)
  have hw0 := w.val_zero_bounds ⟨0, by omega⟩ rfl
  have hm0 : max (-1) (min 1 (w.val ⟨0, by omega⟩)) = w.val ⟨0, by omega⟩ := by
    simp only [max_def, min_def]; split_ifs <;> omega
  rw [hsplit, hsplit_m, hm0, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Base ternary vectors `{-1, 0, 1}^k` encoded by `Fin k → Fin 3` (`t ↦ (t : ℤ) - 1`). -/
def decodeFin3 {k : ℕ} (f : Fin k → Fin 3) (j : Fin k) : ℤ := (f j : ℤ) - 1

/-- Number of active `(-1, -1)` or `(+1, +1)` adjacent pairs `a(m) + d(m)` in `m ∈ {-1, 0, 1}^k`. -/
def activePairCount {k : ℕ} (f : Fin k → Fin 3) : ℕ :=
  (Finset.univ.filter (fun j : Fin (k - 1) =>
    (decodeFin3 f ⟨j.1, by have := j.2; omega⟩ = -1 ∧
      decodeFin3 f ⟨j.1 + 1, by have := j.2; omega⟩ = -1) ∨
    (decodeFin3 f ⟨j.1, by have := j.2; omega⟩ = 1 ∧
      decodeFin3 f ⟨j.1 + 1, by have := j.2; omega⟩ = 1))).card

/-- **Proposition H2 Boolean-Cube Fiber Count (`prop_H2_card_sum_fibers`):**
For every `k ≥ 2`, `|L(3, 2k)| = ∑_{m ∈ {-1, 0, 1}^k} 2^{a(m) + d(m)}`. -/
theorem prop_H2_card_sum_fibers {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (OrderIdeal (DominoPoset 3 (2 * k))) =
      ∑ f : Fin k → Fin 3, 2 ^ activePairCount f := by
  rw [Fintype.card_congr (prop_E1_orderIso_markovWords hk).toEquiv]
  let proj : MarkovWords k → (Fin k → Fin 3) := fun w j =>
    ⟨(max (-1) (min 1 (w.val j)) + 1).toNat, by simp only [max_def, min_def]; split_ifs <;> omega⟩
  have hproj_dec : ∀ (w : MarkovWords k) (j : Fin k),
      decodeFin3 (proj w) j = (markovToTernary w).m j := by
    intro w j
    simp only [decodeFin3, proj, markovToTernary, max_def, min_def]
    split_ifs <;> omega
  rw [Fintype.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
    (g := proj) (t := (Finset.univ : Finset (Fin k → Fin 3))) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  -- Biject the fiber `{w | proj w = f}` with the powerset of active adjacent pairs!
  let activeSet : Finset (Fin (k - 1)) := Finset.univ.filter (fun j : Fin (k - 1) =>
    (decodeFin3 f ⟨j.1, by have := j.2; omega⟩ = -1 ∧
      decodeFin3 f ⟨j.1 + 1, by have := j.2; omega⟩ = -1) ∨
    (decodeFin3 f ⟨j.1, by have := j.2; omega⟩ = 1 ∧
      decodeFin3 f ⟨j.1 + 1, by have := j.2; omega⟩ = 1))
  change (Finset.univ.filter (fun w : MarkovWords k => proj w = f)).card = 2 ^ activeSet.card
  rw [← Finset.card_powerset]
  refine Finset.card_bij (fun w _ => activeSet.filter (fun j => (markovToTernary w).β j ≠ 0))
    ?_ ?_ ?_
  · intro w _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro w₁ hw₁ w₂ hw₂ heq
    have hp1 : proj w₁ = f := (mem_filter.mp hw₁).2
    have hp2 : proj w₂ = f := (mem_filter.mp hw₂).2
    apply (markovOrderIsoTernary hk).injective
    ext j
    · change (markovToTernary w₁).m j = (markovToTernary w₂).m j
      rw [← hproj_dec w₁ j, ← hproj_dec w₂ j, hp1, hp2]
    · change (markovToTernary w₁).β j = (markovToTernary w₂).β j
      have hv1 := (markovToTernary w₁).valid
      have hv2 := (markovToTernary w₂).valid
      have hm10 : (markovToTernary w₁).m ⟨j.1, by have := j.2; omega⟩ = decodeFin3 f ⟨j.1, by have := j.2; omega⟩ := by
        rw [← hproj_dec, hp1]
      have hm11 : (markovToTernary w₁).m ⟨j.1 + 1, by have := j.2; omega⟩ = decodeFin3 f ⟨j.1 + 1, by have := j.2; omega⟩ := by
        rw [← hproj_dec, hp1]
      have hm20 : (markovToTernary w₂).m ⟨j.1, by have := j.2; omega⟩ = decodeFin3 f ⟨j.1, by have := j.2; omega⟩ := by
        rw [← hproj_dec, hp2]
      have hm21 : (markovToTernary w₂).m ⟨j.1 + 1, by have := j.2; omega⟩ = decodeFin3 f ⟨j.1 + 1, by have := j.2; omega⟩ := by
        rw [← hproj_dec, hp2]
      have htr1 := hv1.2.2 j (by have := j.2; omega) (by have := j.2; omega)
      have htr2 := hv2.2.2 j (by have := j.2; omega) (by have := j.2; omega)
      have hb1 := hv1.2.1 j
      have hb2 := hv2.2.1 j
      by_cases hact : j ∈ activeSet
      · have hiff : j ∈ activeSet.filter (fun t => (markovToTernary w₁).β t ≠ 0) ↔
            j ∈ activeSet.filter (fun t => (markovToTernary w₂).β t ≠ 0) := by rw [heq]
        simp only [mem_filter, hact, true_and] at hiff
        rcases (mem_filter.mp hact).2 with ⟨hn0, hn1⟩ | ⟨hp0, hp1'⟩
        · have hne1 : (markovToTernary w₁).β j ≠ 1 := fun h => by have := (htr1.2 h).1; omega
          have hne2 : (markovToTernary w₂).β j ≠ 1 := fun h => by have := (htr2.2 h).1; omega
          by_cases hz : (markovToTernary w₁).β j = 0
          · have hz2 : (markovToTernary w₂).β j = 0 := by tauto
            rw [hz, hz2]
          · have hz2 : (markovToTernary w₂).β j ≠ 0 := hiff.mp hz
            omega
        · have hne1 : (markovToTernary w₁).β j ≠ -1 := fun h => by have := (htr1.1 h).1; omega
          have hne2 : (markovToTernary w₂).β j ≠ -1 := fun h => by have := (htr2.1 h).1; omega
          by_cases hz : (markovToTernary w₁).β j = 0
          · have hz2 : (markovToTernary w₂).β j = 0 := by tauto
            rw [hz, hz2]
          · have hz2 : (markovToTernary w₂).β j ≠ 0 := hiff.mp hz
            omega
      · simp only [activeSet, mem_filter, mem_univ, true_and] at hact
        have hz1 : (markovToTernary w₁).β j = 0 := by
          by_contra hne
          rcases (by omega : (markovToTernary w₁).β j = -1 ∨ (markovToTernary w₁).β j = 1) with h | h
          · exact hact (Or.inl ⟨by have := (htr1.1 h).1; omega, by have := (htr1.1 h).2; omega⟩)
          · exact hact (Or.inr ⟨by have := (htr1.2 h).1; omega, by have := (htr1.2 h).2; omega⟩)
        have hz2 : (markovToTernary w₂).β j = 0 := by
          by_contra hne
          rcases (by omega : (markovToTernary w₂).β j = -1 ∨ (markovToTernary w₂).β j = 1) with h | h
          · exact hact (Or.inl ⟨by have := (htr2.1 h).1; omega, by have := (htr2.1 h).2; omega⟩)
          · exact hact (Or.inr ⟨by have := (htr2.2 h).1; omega, by have := (htr2.2 h).2; omega⟩)
        rw [hz1, hz2]
  · intro A hA
    have hAsub : A ⊆ activeSet := Finset.mem_powerset.mp hA
    let u : TernaryWords k :=
      { m := decodeFin3 f
        β := fun j => if j ∈ A then decodeFin3 f ⟨j.1, by have := j.2; omega⟩ else 0
        valid := by
          refine ⟨fun j => by dsimp only [decodeFin3]; omega, fun j => ?_, fun j hj0 hj1 => ?_⟩
          · dsimp only
            split_ifs
            · dsimp only [decodeFin3]; omega
            · omega
          · constructor
            · intro hneg
              by_cases hjA : j ∈ A
              · simp only [hjA, ↓reduceIte] at hneg
                rcases (mem_filter.mp (hAsub hjA)).2 with ⟨h1, h2⟩ | ⟨h1, _⟩
                · exact ⟨h1, h2⟩
                · omega
              · simp [hjA] at hneg
            · intro hpos
              by_cases hjA : j ∈ A
              · simp only [hjA, ↓reduceIte] at hpos
                rcases (mem_filter.mp (hAsub hjA)).2 with ⟨h1, _⟩ | ⟨h1, h2⟩
                · omega
                · exact ⟨h1, h2⟩
              · simp [hjA] at hpos }
    let w := (markovOrderIsoTernary hk).symm u
    have hmw : markovToTernary w = u := (markovOrderIsoTernary hk).apply_symm_apply u
    refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · funext j
      have h := hproj_dec w j
      rw [hmw] at h
      simp only [decodeFin3, u] at h
      exact Fin.ext (by omega)
    · ext j
      simp only [mem_filter, hmw, u]
      constructor
      · rintro ⟨_, hne⟩
        by_contra hjA
        simp [hjA] at hne
      · intro hjA
        refine ⟨hAsub hjA, ?_⟩
        simp only [hjA, ↓reduceIte]
        rcases (mem_filter.mp (hAsub hjA)).2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-! ### Theorem H1: All-`k ≥ 2` Fixed-Point Parity No-Go for Negation-Paired SCDs on `L(3, 2k)` -/

/-- A symmetric chain in `MarkovWords k` (`k ≥ 2`): a nonempty chain spanning a symmetric rank
interval `[a, 4k - 2 - a]` (`a ≤ 2k - 1`) with every rank in `[a, 4k - 2 - a]` attained. -/
def IsSymmetricChain {k : ℕ} (C : Finset (MarkovWords k)) : Prop :=
  C.Nonempty ∧
  (∀ u ∈ C, ∀ v ∈ C, u ≤ v ∨ v ≤ u) ∧
  ∃ a : ℕ, a ≤ 2 * k - 1 ∧
    (∀ r : ℕ, a ≤ r → r ≤ 4 * k - 2 - a → ∃ w ∈ C, w.rank = r) ∧
    (∀ w ∈ C, a ≤ w.rank ∧ w.rank ≤ 4 * k - 2 - a)

/-- A symmetric chain decomposition (SCD) of `MarkovWords k` (`k ≥ 2`). -/
def IsSCD {k : ℕ} (S : Finset (Finset (MarkovWords k))) : Prop :=
  (∀ C ∈ S, IsSymmetricChain C) ∧
  (∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
  (∀ w : MarkovWords k, ∃ C ∈ S, w ∈ C)

/-- A negation-paired (`τ`-invariant) SCD of `MarkovWords k`: `τ(C) ∈ S` for every `C ∈ S`. -/
def IsTauPairedSCD {k : ℕ} (S : Finset (Finset (MarkovWords k))) : Prop :=
  IsSCD S ∧ ∀ C ∈ S, C.image MarkovWords.tau ∈ S

private theorem markov_lt_rank {k : ℕ} {u v : MarkovWords k} (h : u < v) : u.rank < v.rank := by
  have hle : ∀ j : Fin k, u.sliceCard j ≤ v.sliceCard j := by
    intro j
    have h1 := u.sliceCard_coe j
    have h2 := v.sliceCard_coe j
    have hv := h.1 j
    omega
  have hex : ∃ j : Fin k, u.sliceCard j < v.sliceCard j := by
    by_contra hall
    push Not at hall
    apply h.2
    intro j
    have h1 := u.sliceCard_coe j
    have h2 := v.sliceCard_coe j
    have hge := hall j
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨j₀, mem_univ j₀, hj₀⟩

private theorem symmetricChain_unique_rank {k : ℕ} {C : Finset (MarkovWords k)}
    (hC : IsSymmetricChain C) {u v : MarkovWords k}
    (hu : u ∈ C) (hv : v ∈ C) (hr : u.rank = v.rank) : u = v := by
  rcases hC.2.1 u hu v hv with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact absurd (markov_lt_rank hlt) (by omega)
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact absurd (markov_lt_rank hlt) (by omega)

/-- The unique `τ`-fixed word `(0, ..., 0)` of `MarkovWords k`. -/
def zeroMarkovWord (k : ℕ) : MarkovWords k where
  val _ := 0
  valid := by
    unfold IsValidMarkovWord
    refine ⟨fun j => ?_, fun _ _ => ?_⟩
    · dsimp only; split_ifs <;> omega
    · dsimp only; exact ⟨by omega, by omega⟩

/-- Bottom word `(-1, -2, ..., -2)` of rank `0` in `MarkovWords k`. -/
def botMarkovWord (k : ℕ) : MarkovWords k where
  val j := if j.1 = 0 then -1 else -2
  valid := by
    unfold IsValidMarkovWord
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · dsimp only; split_ifs <;> omega
    · dsimp only
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · split_ifs <;> omega
      · split_ifs at h

private theorem rank_eq_zero_iff {k : ℕ} (w : MarkovWords k) :
    w.rank = 0 ↔ w = botMarkovWord k := by
  constructor
  · intro hr
    have hall : ∀ j : Fin k, w.sliceCard j = 0 := by
      intro j
      exact (Finset.sum_eq_zero_iff.mp hr) j (mem_univ j)
    ext j
    have h := w.sliceCard_coe j
    have hj := hall j
    simp only [botMarkovWord]
    split_ifs at h ⊢ <;> omega
  · rintro rfl
    unfold MarkovWords.rank
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [MarkovWords.sliceCard, botMarkovWord]
    split_ifs <;> decide

/-- **Theorem H1 Step 1 (`tau_paired_SCD_forces_odd_levels`):**
For every `k ≥ 2`, if `MarkovWords k` admits a negation-paired SCD `S` (`τ(S) = S`), then every
rank level `0 ≤ r ≤ 4k - 2` has **odd** cardinality (`|V_r(W_k)| % 2 = 1`). -/
theorem tau_paired_SCD_forces_odd_levels {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Finset (MarkovWords k))} (hS : IsTauPairedSCD S)
    {r : ℕ} (hr : r ≤ 4 * k - 2) :
    (Finset.univ.filter (fun w : MarkovWords k => w.rank = r)).card % 2 = 1 := by
  obtain ⟨⟨hchains, hdisj, hcov⟩, htau⟩ := hS
  -- Every chain `C ∈ S` contributes `1` to level `r` iff `∃ w ∈ C, w.rank = r`
  have hlevel_sum :
      (Finset.univ.filter (fun w : MarkovWords k => w.rank = r)).card =
        ∑ C ∈ S, (C.filter (fun w => w.rank = r)).card := by
    have hpart : Finset.univ.filter (fun w : MarkovWords k => w.rank = r) =
        S.biUnion (fun C => C.filter (fun w => w.rank = r)) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro hwr
        obtain ⟨C, hCS, hwC⟩ := hcov w
        exact ⟨C, hCS, hwC, hwr⟩
      · rintro ⟨_, _, _, hwr⟩; exact hwr
    rw [hpart, Finset.card_biUnion]
    intro C₁ hC₁ C₂ hC₂ hne
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hdisj C₁ hC₁ C₂ hC₂ hne)
  -- Any `τ`-fixed chain `C = τ(C)` must contain `zeroMarkovWord k`
  have hfix_contains_zero : ∀ C ∈ S, C.image MarkovWords.tau = C → zeroMarkovWord k ∈ C := by
    intro C hCS hfix
    obtain ⟨a, ha, hspan, _⟩ := (hchains C hCS).2.2
    obtain ⟨w, hwC, hwrk⟩ := hspan (2 * k - 1) ha (by omega)
    have htwC : w.tau ∈ C := by rw [← hfix]; exact mem_image_of_mem _ hwC
    have htwrk : w.tau.rank = 2 * k - 1 := by rw [w.tau_rank hk, hwrk]; omega
    have heq : w.tau = w := symmetricChain_unique_rank (hchains C hCS) htwC hwC (htwrk.trans hwrk.symm)
    have hw0 : w = zeroMarkovWord k := by
      ext j
      have hj := congrFun (congrArg MarkovWords.val heq) j
      simp only [MarkovWords.tau, zeroMarkovWord] at hj ⊢
      omega
    rwa [← hw0]
  -- Find the unique chain `C₀ ∈ S` containing `botMarkovWord k` (rank 0)
  obtain ⟨C₀, hC₀S, hbotC₀⟩ := hcov (botMarkovWord k)
  have hC₀_fix : C₀.image MarkovWords.tau = C₀ := by
    obtain ⟨a, ha, hspan, hbd⟩ := (hchains C₀ hC₀S).2.2
    have ha0 : a = 0 := by
      have := (hbd (botMarkovWord k) hbotC₀).1
      rw [(rank_eq_zero_iff _).mpr rfl] at this
      omega
    obtain ⟨wtop, hwtopC, htoprk⟩ := hspan (4 * k - 2) (by omega) (by omega)
    have hbot_in_img : botMarkovWord k ∈ C₀.image MarkovWords.tau := by
      have htrk : wtop.tau.rank = 0 := by rw [wtop.tau_rank hk, htoprk]; omega
      rw [← (rank_eq_zero_iff _).mp htrk]
      exact mem_image_of_mem _ hwtopC
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ (htau C₀ hC₀S) _ hC₀S hne) hbot_in_img hbotC₀
  have hC₀_card : (C₀.filter (fun w => w.rank = r)).card = 1 := by
    obtain ⟨a, _, hspan, hbd⟩ := (hchains C₀ hC₀S).2.2
    have ha0 : a = 0 := by
      have := (hbd (botMarkovWord k) hbotC₀).1
      rw [(rank_eq_zero_iff _).mpr rfl] at this
      omega
    obtain ⟨w, hwC, hwr⟩ := hspan r (by omega) (by omega)
    rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext u
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨huC, hur⟩ => symmetricChain_unique_rank (hchains C₀ hC₀S) huC hwC (hur.trans hwr.symm),
      fun hu => hu ▸ ⟨hwC, hwr⟩⟩
  -- Every other chain `C ∈ S.erase C₀` has `τ(C) ≠ C` and equal rank-`r` contribution!
  let S' := S.erase C₀
  have htau_S' : ∀ C ∈ S', C.image MarkovWords.tau ∈ S' ∧ C.image MarkovWords.tau ≠ C := by
    intro C hC
    obtain ⟨hCne, hCS⟩ := mem_erase.mp hC
    have hnotfix : C.image MarkovWords.tau ≠ C := by
      intro hfix
      have hz1 := hfix_contains_zero C hCS hfix
      have hz0 := hfix_contains_zero C₀ hC₀S hC₀_fix
      exact Finset.disjoint_left.mp (hdisj C hCS C₀ hC₀S hCne) hz1 hz0
    have hne0 : C.image MarkovWords.tau ≠ C₀ := by
      intro heq
      have h1 : (C.image MarkovWords.tau).image MarkovWords.tau = C := by
        rw [Finset.image_image]
        have hid : (MarkovWords.tau ∘ MarkovWords.tau : MarkovWords k → MarkovWords k) = id :=
          funext (fun w : MarkovWords k => w.tau_involutive)
        rw [hid, Finset.image_id]
      rw [heq, hC₀_fix] at h1
      exact hCne h1.symm
    exact ⟨mem_erase.mpr ⟨hne0, htau C hCS⟩, hnotfix⟩
  have hsame_contrib : ∀ C ∈ S',
      ((C.image MarkovWords.tau).filter (fun w => w.rank = r)).card =
        (C.filter (fun w => w.rank = r)).card := by
    intro C hC
    have hCS := (mem_erase.mp hC).2
    obtain ⟨a, ha, hspan, hbd⟩ := (hchains C hCS).2.2
    by_cases hrin : a ≤ r ∧ r ≤ 4 * k - 2 - a
    · obtain ⟨w, hwC, hwr⟩ := hspan r hrin.1 hrin.2
      obtain ⟨w', hw'C, hw'r⟩ := hspan (4 * k - 2 - r) (by omega) (by omega)
      have h1 : (C.filter (fun u => u.rank = r)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨w, ?_⟩
        ext u; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨huC, hur⟩ => symmetricChain_unique_rank (hchains C hCS) huC hwC (hur.trans hwr.symm),
          fun hu => hu ▸ ⟨hwC, hwr⟩⟩
      have h2 : ((C.image MarkovWords.tau).filter (fun u => u.rank = r)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨w'.tau, ?_⟩
        ext u; simp only [mem_filter, mem_singleton]
        have hwt_in : w'.tau ∈ C.image MarkovWords.tau := mem_image_of_mem _ hw'C
        have hwt_rk : w'.tau.rank = r := by rw [w'.tau_rank hk, hw'r]; omega
        exact ⟨fun ⟨huI, hur⟩ => symmetricChain_unique_rank (hchains _ (htau C hCS)) huI hwt_in
          (hur.trans hwt_rk.symm), fun hu => hu ▸ ⟨hwt_in, hwt_rk⟩⟩
      rw [h1, h2]
    · have h1 : C.filter (fun u => u.rank = r) = ∅ := by
        ext u; simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨huC, rfl⟩; exact hrin (hbd u huC)
      have h2 : (C.image MarkovWords.tau).filter (fun u => u.rank = r) = ∅ := by
        ext u; simp only [mem_filter, mem_image, notMem_empty, iff_false]
        rintro ⟨⟨v, hvC, rfl⟩, hvr⟩
        have hvbd := hbd v hvC
        rw [v.tau_rank hk] at hvr
        have hvle := v.rank_le_max hk
        exact hrin ⟨by omega, by omega⟩
      rw [h1, h2]
  -- Sum over `S'` is even because `C ↦ C.image tau` is a fixed-point-free involution preserving `f`
  have heven : Even (∑ C ∈ S', (C.filter (fun w => w.rank = r)).card) := by
    let f : Finset (MarkovWords k) → ℕ := fun C => (C.filter (fun w => w.rank = r)).card
    -- Induct on finite set closed under a fixed-point-free involution `inv`
    suffices ∀ (T : Finset (Finset (MarkovWords k))),
        (∀ C ∈ T, C.image MarkovWords.tau ∈ T ∧ C.image MarkovWords.tau ≠ C) →
        (∀ C ∈ T, f (C.image MarkovWords.tau) = f C) →
        Even (∑ C ∈ T, f C) from this S' htau_S' hsame_contrib
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hcl hf
      by_cases hne : T.Nonempty
      · obtain ⟨C, hCT⟩ := hne
        obtain ⟨hτT, hτne⟩ := hcl C hCT
        let T' := (T.erase C).erase (C.image MarkovWords.tau)
        have hssub : T' ⊂ T := by
          refine Finset.ssubset_iff_subset_ne.mpr
            ⟨Subset.trans (erase_subset _ _) (erase_subset _ _), ?_⟩
          intro heq
          have hC_in : C ∈ T' := by rw [heq]; exact hCT
          exact notMem_erase C T (erase_subset _ _ hC_in)
        have hτinv : ∀ X : Finset (MarkovWords k), (X.image MarkovWords.tau).image MarkovWords.tau = X := by
          intro X; rw [Finset.image_image]
          have hid : (MarkovWords.tau ∘ MarkovWords.tau : MarkovWords k → MarkovWords k) = id :=
            funext (fun w : MarkovWords k => w.tau_involutive)
          rw [hid, Finset.image_id]
        have hcl' : ∀ X ∈ T', X.image MarkovWords.tau ∈ T' ∧ X.image MarkovWords.tau ≠ X := by
          intro X hX
          have hX1 := (mem_erase.mp hX).1
          have hX2 := (mem_erase.mp (mem_erase.mp hX).2).1
          have hXT := (mem_erase.mp (mem_erase.mp hX).2).2
          obtain ⟨hτXT, hτXne⟩ := hcl X hXT
          refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hτXT⟩⟩, hτXne⟩
          · intro h; apply hX2; have := congrArg (Finset.image MarkovWords.tau) h; rwa [hτinv, hτinv] at this
          · intro h; apply hX1; have := congrArg (Finset.image MarkovWords.tau) h; rwa [hτinv] at this
        have hf' : ∀ X ∈ T', f (X.image MarkovWords.tau) = f X :=
          fun X hX => hf X (hssub.subset hX)
        have hev' := ih T' hssub hcl' hf'
        have hsplit : ∑ X ∈ T, f X = f C + f (C.image MarkovWords.tau) + ∑ X ∈ T', f X := by
          have hτ_in_er : C.image MarkovWords.tau ∈ T.erase C := mem_erase.mpr ⟨hτne, hτT⟩
          rw [← Finset.add_sum_erase T f hCT, ← Finset.add_sum_erase (T.erase C) f hτ_in_er, add_assoc]
        rw [hsplit, hf C hCT]
        rcases hev' with ⟨m, hm⟩
        exact ⟨f C + m, by omega⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact ⟨0, rfl⟩
  rw [hlevel_sum, ← Finset.add_sum_erase S (fun C => (C.filter (fun w => w.rank = r)).card) hC₀S,
    hC₀_card]
  rcases heven with ⟨m, hm⟩
  change (1 + ∑ C ∈ S', (C.filter (fun w => w.rank = r)).card) % 2 = 1
  omega

/-- Every word `w ∈ S2^{(m)}` (`m ≥ 2`) has rank at least `3` (since `w_{m-1} ≥ 1` forces
`sliceCard (m-1) = w_{m-1} + 2 ≥ 3`), so `X^4 * polyS2 m` vanishes modulo `X^6`. -/
theorem polyS2_coeff_lt_three {m : ℕ} (hm : 2 ≤ m) {r : ℕ} (hr : r < 3) :
    (polyS2 m hm).coeff r = 0 := by
  unfold polyS2
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun w hw => ?_
  have h1 : 1 ≤ w.val ⟨m - 1, by omega⟩ := (mem_filter.mp hw).2
  have hsc := w.sliceCard_coe ⟨m - 1, by omega⟩
  have hne0 : (⟨m - 1, by omega⟩ : Fin m).1 ≠ 0 := by simp; omega
  simp only [hne0, ↓reduceIte] at hsc
  have hge3 : 3 ≤ w.sliceCard ⟨m - 1, by omega⟩ := by omega
  have hrk : 3 ≤ w.rank := le_trans hge3
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (⟨m - 1, by omega⟩ : Fin m)))
  have hne : r ≠ w.rank := by omega
  simp [Polynomial.coeff_X_pow, hne]

/-- Concrete 6-bit vector for fast pure-kernel mod-`(2, X^6)` transfer evaluation. -/
structure Vec6Bool where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq

/-- Index lookup on `Vec6Bool`. -/
def Vec6Bool.get (v : Vec6Bool) : Fin 6 → Bool
  | ⟨0, _⟩ => v.b0
  | ⟨1, _⟩ => v.b1
  | ⟨2, _⟩ => v.b2
  | ⟨3, _⟩ => v.b3
  | ⟨4, _⟩ => v.b4
  | ⟨5, _⟩ => v.b5

/-- Construct a `Vec6Bool` from a function `Fin 6 → Bool`. -/
def Vec6Bool.ofFn (f : Fin 6 → Bool) : Vec6Bool :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩

private theorem Vec6Bool.ext_get {u v : Vec6Bool} (h : ∀ i : Fin 6, u.get i = v.get i) :
    u = v := by
  cases u; cases v
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [Vec6Bool.get] at h0 h1 h2 h3 h4 h5
  subst h0 h1 h2 h3 h4 h5; rfl

private theorem Vec6Bool.get_ofFn (f : Fin 6 → Bool) (i : Fin 6) :
    (Vec6Bool.ofFn f).get i = f i := by
  fin_cases i <;> rfl

/-- 12-bit mod-`(2, X^6)` transfer state `(S0 mod (2, X^6), R mod (2, X^6))` for Theorem H1. -/
abbrev StateMod2 := Vec6Bool × Vec6Bool

/-- Linear transfer step `v ↦ T v` in `StateMod2` (representing `M_2(𝔽_2[q]/(q^6))`). -/
def stepMod2 (st : StateMod2) : StateMod2 :=
  let s := st.1
  let r := st.2
  (⟨s.b0,
    xor s.b1 r.b0,
    xor s.b2 r.b1,
    xor s.b3 r.b2,
    xor s.b4 r.b3,
    xor s.b5 r.b4⟩,
   ⟨s.b0,
    xor s.b1 r.b0,
    xor s.b2 (xor r.b1 r.b0),
    xor s.b3 (xor r.b2 (xor r.b1 r.b0)),
    xor s.b4 (xor r.b3 (xor r.b2 r.b1)),
    xor s.b5 (xor r.b4 (xor r.b3 r.b2))⟩)

private theorem stepMod2_get1 (st : StateMod2) (i : Fin 6) :
    (stepMod2 st).1.get i =
      xor (st.1.get i) (if h1 : 1 ≤ i.1 then st.2.get ⟨i.1 - 1, by omega⟩ else false) := by
  fin_cases i <;> simp [stepMod2, Vec6Bool.get]

private theorem stepMod2_get2 (st : StateMod2) (i : Fin 6) :
    (stepMod2 st).2.get i =
      xor (st.1.get i)
        (xor (if h1 : 1 ≤ i.1 then st.2.get ⟨i.1 - 1, by omega⟩ else false)
          (xor (if h2 : 2 ≤ i.1 then st.2.get ⟨i.1 - 2, by omega⟩ else false)
            (if h3 : 3 ≤ i.1 then st.2.get ⟨i.1 - 3, by omega⟩ else false))) := by
  fin_cases i <;> simp [stepMod2, Vec6Bool.get]

/-- Parity state extracted from `(polyS0 m, polyR m)` modulo `(2, X^6)`. -/
noncomputable def stateOfMarkov (m : ℕ) (hm : 2 ≤ m) : StateMod2 :=
  (Vec6Bool.ofFn (fun i : Fin 6 => decide ((polyS0 m hm).coeff i.1 % 2 = 1)),
   Vec6Bool.ofFn (fun i : Fin 6 => decide ((polyR m).coeff i.1 % 2 = 1)))

private theorem xor_decide_odd (a b : ℤ) :
    xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) = decide ((a + b) % 2 = 1) := by
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb] <;> omega

private theorem stateOfMarkov_succ {m : ℕ} (hm : 2 ≤ m) :
    stateOfMarkov (m + 1) (by omega) = stepMod2 (stateOfMarkov m hm) := by
  apply Prod.ext
  · apply Vec6Bool.ext_get
    intro i
    rw [stepMod2_get1]
    simp only [stateOfMarkov, Vec6Bool.get_ofFn, polyS0_succ hm, Polynomial.coeff_add,
      coeff_X_mul_eq]
    rw [← xor_decide_odd]
    congr 1
    by_cases hle : 1 ≤ i.1 <;> simp [hle]
  · apply Vec6Bool.ext_get
    intro i
    rw [stepMod2_get2]
    simp only [stateOfMarkov, Vec6Bool.get_ofFn, polyR_succ hm]
    have h4 : (Polynomial.X ^ 4 * polyS2 m hm).coeff i.1 = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hge4
      · exact polyS2_coeff_lt_three hm (by have := i.2; omega)
      · rfl
    have hexp : (polyS0 m hm + (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) * polyR m +
        Polynomial.X ^ 4 * polyS2 m hm).coeff i.1 =
        (polyS0 m hm).coeff i.1 +
        ((if 1 ≤ i.1 then (polyR m).coeff (i.1 - 1) else 0) +
          ((if 2 ≤ i.1 then (polyR m).coeff (i.1 - 2) else 0) +
            (if 3 ≤ i.1 then (polyR m).coeff (i.1 - 3) else 0))) := by
      rw [Polynomial.coeff_add, Polynomial.coeff_add, h4, add_zero]
      have hmul : ((Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) * polyR m).coeff i.1 =
          (if 1 ≤ i.1 then (polyR m).coeff (i.1 - 1) else 0) +
          ((if 2 ≤ i.1 then (polyR m).coeff (i.1 - 2) else 0) +
            (if 3 ≤ i.1 then (polyR m).coeff (i.1 - 3) else 0)) := by
        have hs : (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) * polyR m =
            Polynomial.X * polyR m + (Polynomial.X ^ 2 * polyR m + Polynomial.X ^ 3 * polyR m) := by ring
        rw [hs, Polynomial.coeff_add, Polynomial.coeff_add, coeff_X_mul_eq,
          Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
      rw [hmul]
    rw [hexp, ← xor_decide_odd, ← xor_decide_odd, ← xor_decide_odd]
    congr 1
    congr 1
    · by_cases h1 : 1 ≤ i.1 <;> simp [h1]
    · congr 1
      · by_cases h2 : 2 ≤ i.1 <;> simp [h2]
      · by_cases h3 : 3 ≤ i.1 <;> simp [h3]

/-- Initial mod-`(2, X^6)` state at `k = 2` (`3 × 4`): `S0 = [1,1,1,1,0,0]`, `R = [1,1,0,1,0,1]`. -/
def stateMod2Init : StateMod2 :=
  (⟨true, true, true, true, false, false⟩,
   ⟨true, true, false, true, false, true⟩)

private theorem stateOfMarkov_2 : stateOfMarkov 2 (by decide) = stateMod2Init := by
  apply Prod.ext <;> apply Vec6Bool.ext_get <;> intro i
  · simp only [stateOfMarkov, stateMod2Init, Vec6Bool.get_ofFn, polyS0_2_eq]
    fin_cases i <;>
      simp [Vec6Bool.get, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]
  · simp only [stateOfMarkov, stateMod2Init, Vec6Bool.get_ofFn, polyR_2_eq]
    fin_cases i <;>
      simp [Vec6Bool.get, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]

private theorem stateOfMarkov_eq_iter {k : ℕ} (hk : 2 ≤ k) :
    stateOfMarkov k hk = stepMod2^[k - 2] stateMod2Init := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 2 := ⟨k - 2, by omega⟩
  induction d with
  | zero => exact stateOfMarkov_2
  | succ d ih =>
    have hs : d + 1 + 2 - 2 = (d + 2 - 2) + 1 := by omega
    rw [hs, Function.iterate_succ_apply', ← ih (by omega)]
    exact stateOfMarkov_succ (by omega)

/-- **Theorem H1 Period-8 Identity (`polyR_mod2_period8`):**
For every `k ≥ 4`, the mod-`(2, X^6)` transfer state is strictly 8-periodic:
`stateOfMarkov (k + 8) = stateOfMarkov k`. -/
theorem polyR_mod2_period8 {k : ℕ} (hk : 4 ≤ k) :
    stateOfMarkov (k + 8) (by omega) = stateOfMarkov k (by omega) := by
  have hbase : stepMod2^[10] stateMod2Init = stepMod2^[2] stateMod2Init := by decide
  rw [stateOfMarkov_eq_iter (by omega), stateOfMarkov_eq_iter (by omega)]
  have hsplit : k + 8 - 2 = (k - 4) + 10 := by omega
  have hsplit2 : k - 2 = (k - 4) + 2 := by omega
  rw [hsplit, hsplit2, Function.iterate_add_apply, Function.iterate_add_apply, hbase]

/-- **Theorem H1 Step 2 (`exists_even_rank_markovWords`):**
For **every** `k ≥ 2`, there exists an explicit rank `r ≤ 5` (hence `r ≤ 4k - 2`) at which
`|V_r(W_k)|` is **even** (`|V_r(W_k)| % 2 = 0`). -/
theorem exists_even_rank_markovWords {k : ℕ} (hk : 2 ≤ k) :
    ∃ r : ℕ, r ≤ 4 * k - 2 ∧
      (Finset.univ.filter (fun w : MarkovWords k => w.rank = r)).card % 2 = 0 := by
  have hfin_check : ∀ d : Fin 10, ∃ r : Fin 6, (stepMod2^[d.1] stateMod2Init).2.get r = false := by
    decide
  have hhas : ∃ r : Fin 6, (stateOfMarkov k hk).2.get r = false := by
    by_cases h4 : k < 4
    · rw [stateOfMarkov_eq_iter hk]
      exact hfin_check ⟨k - 2, by omega⟩
    · have hred : ∀ (m : ℕ) (hm : 4 ≤ m) (q : ℕ),
          stateOfMarkov (m + 8 * q) (by omega) = stateOfMarkov m (by omega) := by
        intro m hm q
        induction q with
        | zero => simp
        | succ q ih =>
          have heq : m + 8 * (q + 1) = (m + 8 * q) + 8 := by omega
          have hstep := polyR_mod2_period8 (k := m + 8 * q) (by omega)
          have hcast : stateOfMarkov (m + 8 * (q + 1)) (by omega) =
              stateOfMarkov ((m + 8 * q) + 8) (by omega) := by congr 1
          rw [hcast, hstep, ih]
      let m := 4 + (k - 4) % 8
      have hm4 : 4 ≤ m := by omega
      have hmlt : m < 12 := by omega
      have hk_eq : m + 8 * ((k - 4) / 8) = k := by omega
      have hst : stateOfMarkov k hk = stateOfMarkov m (by omega) := by
        have h := hred m hm4 ((k - 4) / 8)
        simpa [hk_eq] using h
      rw [hst, stateOfMarkov_eq_iter (by omega)]
      exact hfin_check ⟨m - 2, by omega⟩
  obtain ⟨r, hr⟩ := hhas
  refine ⟨r.1, by have := r.2; omega, ?_⟩
  simp only [stateOfMarkov, Vec6Bool.get_ofFn, decide_eq_false_iff_not] at hr
  rw [polyR_coeff_eq_card] at hr
  omega

/-- **Theorem H1 on `MarkovWords k` (`theorem_H1_no_tau_paired_SCD_markov`):**
For **every** `k ≥ 2`, `MarkovWords k` admits **zero** negation-paired SCDs. -/
theorem theorem_H1_no_tau_paired_SCD_markov {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ S : Finset (Finset (MarkovWords k)), IsTauPairedSCD S := by
  rintro ⟨S, hS⟩
  obtain ⟨r, hr, hev⟩ := exists_even_rank_markovWords hk
  have hodd := tau_paired_SCD_forces_odd_levels hk hS hr
  omega

/-- Vertical anti-automorphism `τ` transported to `OrderIdeal (DominoPoset 3 (2 * k))` (`k ≥ 2`). -/
def domino3Tau {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (DominoPoset 3 (2 * k))) :
    OrderIdeal (DominoPoset 3 (2 * k)) :=
  (prop_E1_orderIso_markovWords hk).symm ((prop_E1_orderIso_markovWords hk I).tau)

/-- **Theorem H1 on `L(3, 2k)` (`theorem_H1_no_tau_paired_SCD`):**
Unconditionally for **every** `k ≥ 2`, the width-3 rectangular domino flip lattice
`OrderIdeal (DominoPoset 3 (2 * k))` admits **zero** `τ`-paired symmetric chain decompositions. -/
theorem theorem_H1_no_tau_paired_SCD {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ S : Finset (Finset (OrderIdeal (DominoPoset 3 (2 * k)))),
      (∀ C ∈ S, C.Nonempty ∧ (∀ u ∈ C, ∀ v ∈ C, u ≤ v ∨ v ≤ u) ∧
        ∃ a : ℕ, a ≤ 2 * k - 1 ∧
          (∀ r : ℕ, a ≤ r → r ≤ 4 * k - 2 - a → ∃ I ∈ C, I.card = r) ∧
          (∀ I ∈ C, a ≤ I.card ∧ I.card ≤ 4 * k - 2 - a)) ∧
      (∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      (∀ I : OrderIdeal (DominoPoset 3 (2 * k)), ∃ C ∈ S, I ∈ C) ∧
      (∀ C ∈ S, C.image (domino3Tau hk) ∈ S) := by
  rintro ⟨S, hchains, hdisj, hcov, htau⟩
  let e := prop_E1_orderIso_markovWords hk
  let S' : Finset (Finset (MarkovWords k)) := S.image (Finset.image e)
  apply theorem_H1_no_tau_paired_SCD_markov hk
  refine ⟨S', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro C' hC'
    rcases mem_image.mp hC' with ⟨C, hCS, rfl⟩
    obtain ⟨hne, hlin, a, ha, hspan, hbd⟩ := hchains C hCS
    refine ⟨hne.image e, ?_, a, ha, ?_, ?_⟩
    · intro u hu v hv
      rcases mem_image.mp hu with ⟨I, hIC, rfl⟩
      rcases mem_image.mp hv with ⟨J, hJC, rfl⟩
      rcases hlin I hIC J hJC with hle | hle
      · exact Or.inl (e.map_rel_iff.mpr hle)
      · exact Or.inr (e.map_rel_iff.mpr hle)
    · intro r hr1 hr2
      obtain ⟨I, hIC, hIr⟩ := hspan r hr1 hr2
      exact ⟨e I, mem_image_of_mem e hIC, (prop_E1_rank_eq hk I).trans hIr⟩
    · intro w hw
      rcases mem_image.mp hw with ⟨I, hIC, rfl⟩
      rw [prop_E1_rank_eq hk I]
      exact hbd I hIC
  · intro C₁' hC₁' C₂' hC₂' hne
    rcases mem_image.mp hC₁' with ⟨C₁, hC₁S, rfl⟩
    rcases mem_image.mp hC₂' with ⟨C₂, hC₂S, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    rcases mem_image.mp hw1 with ⟨I₁, hI₁, rfl⟩
    rcases mem_image.mp hw2 with ⟨I₂, hI₂, heq⟩
    have hIeq : I₁ = I₂ := e.injective heq.symm
    exact Finset.disjoint_left.mp (hdisj C₁ hC₁S C₂ hC₂S hCne) hI₁ (hIeq ▸ hI₂)
  · intro w
    obtain ⟨C, hCS, hwC⟩ := hcov (e.symm w)
    refine ⟨C.image e, mem_image_of_mem _ hCS, ?_⟩
    rw [← e.apply_symm_apply w]
    exact mem_image_of_mem e hwC
  · intro C' hC'
    rcases mem_image.mp hC' with ⟨C, hCS, rfl⟩
    have heq : (C.image e).image MarkovWords.tau = (C.image (domino3Tau hk)).image e := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun I _ => ?_
      simp [Function.comp, domino3Tau, e]
    rw [heq]
    exact mem_image_of_mem _ (htau C hCS)

end PropH2AndTheoremH1

/-! ## 7. Unconditional Arbitrary-Matrix `sl_2` & SCD Obstructions on `HalfColumnPoset k` -/

section HalfColumnObstructions

/-- Exact cardinality `|P^{(2)}_k| = 4k` for every `k ≥ 2`. -/
theorem card_halfColumnPoset {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (HalfColumnPoset k) = 4 * k := by
  have hk1 : 2 ≤ k + 1 := by omega
  have hfull := card_dominoPoset_3_2k hk1
  -- The complement of `HalfColumnPoset k` inside `DominoPoset 3 (2*(k+1))` is `{c_k, d_k}` (size 2)
  let cK : DominoPoset 3 (2 * (k + 1)) := elemC hk1 ⟨k, Nat.lt_succ_self k⟩
  let dK : DominoPoset 3 (2 * (k + 1)) := elemD hk1 ⟨k, Nat.lt_succ_self k⟩ (by simp; omega)
  have hne_cd : cK ≠ dK := by
    intro h
    have hj := congrArg DominoPoset.j h
    simp only [cK, dK, elemC, elemD, DominoPoset.mkLayer0] at hj
    omega
  have hcomp : Finset.univ.filter (fun x : DominoPoset 3 (2 * (k + 1)) => ¬ (x.i = 0 ∨ x.j + 1 < 2 * k)) =
      {cK, dK} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    have hi := x.hi; have hj := x.hj; have hl := domino3_layer_zero hk1 x
    constructor
    · intro hnot
      have hxi : x.i = 1 := by omega
      have hxj : x.j = 2 * k ∨ x.j = 2 * k - 1 := by omega
      rcases hxj with hxj | hxj
      · left; exact DominoPoset.ext hxi hxj hl
      · right; exact DominoPoset.ext hxi hxj hl
    · rintro (rfl | rfl) <;> simp only [cK, dK, elemC, elemD, DominoPoset.mkLayer0] <;> omega
  have hcard_sub : Fintype.card (HalfColumnPoset k) =
      (Finset.univ.filter (fun x : DominoPoset 3 (2 * (k + 1)) => x.i = 0 ∨ x.j + 1 < 2 * k)).card :=
    Fintype.card_subtype _
  have hunion :
      (Finset.univ.filter (fun x : DominoPoset 3 (2 * (k + 1)) => x.i = 0 ∨ x.j + 1 < 2 * k)) ∪
      (Finset.univ.filter (fun x : DominoPoset 3 (2 * (k + 1)) => ¬ (x.i = 0 ∨ x.j + 1 < 2 * k))) =
      Finset.univ := by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
  have hsplit :
      (Finset.univ.filter (fun x : DominoPoset 3 (2 * (k + 1)) => x.i = 0 ∨ x.j + 1 < 2 * k)).card +
      (Finset.univ.filter (fun x : DominoPoset 3 (2 * (k + 1)) => ¬ (x.i = 0 ∨ x.j + 1 < 2 * k))).card =
      Fintype.card (DominoPoset 3 (2 * (k + 1))) := by
    rw [← Finset.card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
      hunion, Finset.card_univ]
  rw [hcomp, Finset.card_pair hne_cd, hfull] at hsplit
  omega

/-- **Non-Rank-Symmetry of `J(P^{(2)}_k)` (`halfColumn_not_rank_symmetric`):**
For every `k ≥ 2`, rank `2k + 1` has strictly one more ideal than rank `2k - 1`. -/
theorem halfColumn_not_rank_symmetric {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = 2 * k + 1)).card =
      (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = 2 * k - 1)).card + 1 := by
  have h := prop_E2_half_column_level_defect hk (r := 2 * k + 1) (by omega)
  have hsub : 4 * k - (2 * k + 1) = 2 * k - 1 := by omega
  have hne : 2 * k + 1 ≠ 2 * k - 1 := by omega
  rw [hsub] at h
  simp only [↓reduceIte, hne] at h
  omega

/-- **Exact Cartan Trace (`+2`) (`halfColumn_trace_cartanH_eq_two`):**
For **every** `k ≥ 2` and **any** commutative ring `R`, the trace of the centered Cartan grading
operator on `OrderIdeal (HalfColumnPoset k)` equals `2`:
`Matrix.trace (cartanH (HalfColumnPoset k) R) = 2`. This trace is nonzero precisely when
`(2 : R) ≠ 0` (in characteristic `2`, `2 = 0` and `cartanH (HalfColumnPoset k) R = 0` because
`|HalfColumnPoset k| = 4k`, so `E = F = 0` satisfies `[E, F] = H`). -/
theorem halfColumn_trace_cartanH_eq_two {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    Matrix.trace (cartanH (HalfColumnPoset k) R) = 2 := by
  have htrZ : (∑ I : OrderIdeal (HalfColumnPoset k), (2 * (I.card : ℤ) - (4 * k : ℤ))) = 2 := by
    have hmaps : ∀ I ∈ (Finset.univ : Finset (OrderIdeal (HalfColumnPoset k))),
        I.card ∈ Finset.range (4 * k + 1) := fun I _ =>
      Finset.mem_range.mpr (by have := card_halfColumnIdeal_le hk I; omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    let v : ℕ → ℤ := fun r =>
      ((Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = r)).card : ℤ)
    have hfib : (∑ r ∈ Finset.range (4 * k + 1),
        ∑ I ∈ Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = r),
          (2 * (I.card : ℤ) - (4 * k : ℤ))) =
        ∑ r ∈ Finset.range (4 * k + 1), (2 * (r : ℤ) - (4 * k : ℤ)) * v r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      calc
        _ = ∑ _I ∈ Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = r),
              (2 * (r : ℤ) - (4 * k : ℤ)) :=
            Finset.sum_congr rfl fun I hI => by rw [(mem_filter.mp hI).2]
        _ = (2 * (r : ℤ) - (4 * k : ℤ)) * v r := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hfib]
    have hsplit : (∑ r ∈ Finset.range (4 * k + 1), (2 * (r : ℤ) - (4 * k : ℤ)) * v r) =
        ∑ r ∈ Finset.range (2 * k), (4 * (k : ℤ) - 2 * (r : ℤ)) * (v (4 * k - r) - v r) := by
      have h1 : 4 * k + 1 = (2 * k + 1) + 2 * k := by omega
      rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
      have hmid : (2 * ((2 * k : ℕ) : ℤ) - (4 * k : ℤ)) * v (2 * k) = 0 := by
        have hzero : 2 * ((2 * k : ℕ) : ℤ) - (4 * k : ℤ) = 0 := by push_cast; ring
        rw [hzero, zero_mul]
      rw [hmid, add_zero]
      have hrev : (∑ x ∈ Finset.range (2 * k),
          (2 * ((2 * k + 1 + x : ℕ) : ℤ) - (4 * k : ℤ)) * v (2 * k + 1 + x)) =
          ∑ r ∈ Finset.range (2 * k), (4 * (k : ℤ) - 2 * (r : ℤ)) * v (4 * k - r) := by
        refine Finset.sum_bij (fun x _ => 2 * k - 1 - x) ?_ ?_ ?_ ?_
        · intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := Finset.mem_range.mp hx₁; have h2 := Finset.mem_range.mp hx₂; omega
        · intro r hr
          have hrl := Finset.mem_range.mp hr
          exact ⟨2 * k - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro x hx
          have hxl := Finset.mem_range.mp hx
          have hidx : 4 * k - (2 * k - 1 - x) = 2 * k + 1 + x := by omega
          rw [hidx]
          congr 1
          have hcast : ((2 * k - 1 - x : ℕ) : ℤ) = 2 * (k : ℤ) - 1 - (x : ℤ) := by omega
          rw [hcast]; push_cast; ring
      rw [hrev, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit, Finset.sum_eq_single (2 * k - 1)]
    · have hdef := prop_E2_half_column_level_defect hk (r := 2 * k + 1) (by omega)
      have hsub1 : 4 * k - (2 * k - 1) = 2 * k + 1 := by omega
      have hsub2 : 4 * k - (2 * k + 1) = 2 * k - 1 := by omega
      have hne : 2 * k + 1 ≠ 2 * k - 1 := by omega
      rw [hsub2] at hdef
      simp only [↓reduceIte, hne, sub_zero] at hdef
      change (4 * (k : ℤ) - 2 * ((2 * k - 1 : ℕ) : ℤ)) * (v (4 * k - (2 * k - 1)) - v (2 * k - 1)) = 2
      rw [hsub1]
      have hv_diff : v (2 * k + 1) - v (2 * k - 1) = 1 := hdef
      rw [hv_diff]
      have hcast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
      rw [hcast]; ring
    · intro r hr hne
      have hrl := Finset.mem_range.mp hr
      have hdef := prop_E2_half_column_level_defect hk (r := 4 * k - r) (by omega)
      have hsub : 4 * k - (4 * k - r) = r := by omega
      have hne1 : 4 * k - r ≠ 2 * k + 1 := by omega
      have hne2 : 4 * k - r ≠ 2 * k - 1 := by omega
      rw [hsub] at hdef
      simp only [hne1, hne2, ↓reduceIte, sub_self] at hdef
      change (4 * (k : ℤ) - 2 * (r : ℤ)) * (v (4 * k - r) - v r) = 0
      have hv0 : v (4 * k - r) - v r = 0 := hdef
      rw [hv0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hcast := congrArg (Int.cast : ℤ → R) htrZ
  rw [Int.cast_sum] at hcast
  simp only [Matrix.trace, Matrix.diag, cartanH, ↓reduceIte]
  rw [card_halfColumnPoset hk]
  have hcongr : (∑ I : OrderIdeal (HalfColumnPoset k), (2 * (I.card : R) - ((4 * k : ℕ) : R))) =
      ∑ I : OrderIdeal (HalfColumnPoset k), ((2 * (I.card : ℤ) - (4 * k : ℤ) : ℤ) : R) := by
    refine Finset.sum_congr rfl fun I _ => by push_cast; rfl
  rw [hcongr, hcast]
  simp

/-- **Unconditional Arbitrary-Matrix `sl_2` Obstruction on `J(P^{(2)}_k)` (`halfColumn_no_sl2_any_matrix`):**
Over **any** commutative ring `R` with `(2 : R) ≠ 0` (covering `ℚ`, `ℝ`, `ℂ`, and every field of
characteristic `≠ 2`), for **every** `k ≥ 2`, there exist **NO** matrices `E, F` of **any** kind —
not even non-cover-supported, non-graded, signed, or complex matrices — satisfying
`[E, F] = cartanH (HalfColumnPoset k) R`. -/
theorem halfColumn_no_sl2_any_matrix {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0)
    {k : ℕ} (hk : 2 ≤ k)
    (E F : Matrix (OrderIdeal (HalfColumnPoset k)) (OrderIdeal (HalfColumnPoset k)) R) :
    E * F - F * E ≠ cartanH (HalfColumnPoset k) R := by
  intro heq
  have htr := congrArg Matrix.trace heq
  rw [Matrix.trace_sub, Matrix.trace_mul_comm E F, sub_self,
    halfColumn_trace_cartanH_eq_two hk] at htr
  exact h2 htr.symm

/-- **Unconditional All-`k ≥ 2` SCD No-Go on `J(P^{(2)}_k)` (`halfColumn_no_SCD`):**
For every `k ≥ 2`, the half-column lattice `OrderIdeal (HalfColumnPoset k)` admits **NO**
symmetric chain decomposition (of any kind, paired or unpaired). -/
theorem halfColumn_no_SCD {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ S : Finset (Finset (OrderIdeal (HalfColumnPoset k))),
      (∀ C ∈ S, C.Nonempty ∧ (∀ I ∈ C, ∀ J ∈ C, I ≤ J ∨ J ≤ I) ∧
        ∃ a : ℕ, a ≤ 2 * k ∧
          (∀ r : ℕ, a ≤ r → r ≤ 4 * k - a → ∃ I ∈ C, I.card = r) ∧
          (∀ I ∈ C, a ≤ I.card ∧ I.card ≤ 4 * k - a)) ∧
      (∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      (∀ I : OrderIdeal (HalfColumnPoset k), ∃ C ∈ S, I ∈ C) := by
  rintro ⟨S, hchains, hdisj, hcov⟩
  have huniq : ∀ C ∈ S, ∀ I ∈ C, ∀ J ∈ C, I.card = J.card → I = J := by
    intro C hCS I hIC J hJC hcard
    rcases (hchains C hCS).2.1 I hIC J hJC with hle | hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · have hltc : I.card < J.card := Finset.card_lt_card hlt
        omega
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · have hltc : J.card < I.card := Finset.card_lt_card hlt
        omega
  have hlevel : ∀ r : ℕ, r ≤ 4 * k →
      (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = r)).card =
        ∑ C ∈ S, (C.filter (fun I => I.card = r)).card := by
    intro r _
    have hpart : Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = r) =
        S.biUnion (fun C => C.filter (fun I => I.card = r)) := by
      ext I
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro hIr; obtain ⟨C, hCS, hIC⟩ := hcov I; exact ⟨C, hCS, hIC, hIr⟩
      · rintro ⟨_, _, _, hIr⟩; exact hIr
    rw [hpart, Finset.card_biUnion]
    intro C₁ hC₁ C₂ hC₂ hne
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hdisj C₁ hC₁ C₂ hC₂ hne)
  have hsym : (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = 2 * k + 1)).card =
      (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = 2 * k - 1)).card := by
    rw [hlevel (2 * k + 1) (by omega), hlevel (2 * k - 1) (by omega)]
    refine Finset.sum_congr rfl fun C hCS => ?_
    obtain ⟨a, ha, hspan, hbd⟩ := (hchains C hCS).2.2
    by_cases ha_le : a ≤ 2 * k - 1
    · obtain ⟨I₁, hI₁, hcard1⟩ := hspan (2 * k + 1) (by omega) (by omega)
      obtain ⟨I₂, hI₂, hcard2⟩ := hspan (2 * k - 1) ha_le (by omega)
      have c1 : (C.filter (fun I => I.card = 2 * k + 1)).card = 1 := by
        rw [Finset.card_eq_one]
        exact ⟨I₁, by ext I; simp only [mem_filter, mem_singleton]; exact
          ⟨fun ⟨hIC, hIr⟩ => huniq C hCS I hIC I₁ hI₁ (hIr.trans hcard1.symm),
           fun h => h ▸ ⟨hI₁, hcard1⟩⟩⟩
      have c2 : (C.filter (fun I => I.card = 2 * k - 1)).card = 1 := by
        rw [Finset.card_eq_one]
        exact ⟨I₂, by ext I; simp only [mem_filter, mem_singleton]; exact
          ⟨fun ⟨hIC, hIr⟩ => huniq C hCS I hIC I₂ hI₂ (hIr.trans hcard2.symm),
           fun h => h ▸ ⟨hI₂, hcard2⟩⟩⟩
      rw [c1, c2]
    · have c1 : C.filter (fun I => I.card = 2 * k + 1) = ∅ := by
        ext I; simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨hIC, hIr⟩; have := (hbd I hIC).2; omega
      have c2 : C.filter (fun I => I.card = 2 * k - 1) = ∅ := by
        ext I; simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨hIC, hIr⟩; have := (hbd I hIC).1; omega
      rw [c1, c2]
  have hneq := halfColumn_not_rank_symmetric hk
  omega

end HalfColumnObstructions

end DominoLefschetz
