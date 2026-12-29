/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.Statements
public import DominoLefschetz.GordanCertCore
public import DominoLefschetz.GordanCertData
public import DominoLefschetz.GordanCertShard0
public import DominoLefschetz.GordanCertShard1
public import DominoLefschetz.GordanCertShard2
public import DominoLefschetz.GordanCertShard3
public import DominoLefschetz.GordanCertBridge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

set_option autoImplicit false

/-!
# Pure-Kernel Local Degree-1 Laurent Cone Certificates (`L(3, 6)` Gordan Dual & `L(4, 4)` Primal)

Establishes the ratio-only local degree-1 Laurent cone barrier of Proposition 7(3) (multiplier
family `IsLocalLaurentMult`: identity, inverses of the ratio factors—`r`-parts only, excluding
`f(x)^{-1}`—of row monomials, and single ratio variables `r_{a, b}^{±1}` on `I ∪ addable(I)`)
unconditionally in pure-kernel Lean 4 + Mathlib (zero `sorry`, zero `native_decide`, standard
axioms only):

1. General finite-poset duality (`localLaurent_row_pairing` and `gordan_dual_implies_nogo`):
   any everywhere strictly positive integer functional `u > 0` satisfying `localLaurentRowEval = 0`
   on every allowed local Laurent generator rules out every nonzero nonnegative finite linear
   combination over every linearly ordered commutative ring `R`.
2. Pure-kernel verification of the `2,447 × 1,153` `L(3, 6)` local Laurent cone (`domino3x6_localLaurent_gordan_nogo_proof`):
   exact cardinality `1,153` of allowed `(ideal, multiplier)` pairs indexing the columns, exact support monomial cardinality `2,447`, everywhere
   strictly positive integer Gordan dual `u > 0` with `Φᵀ u = 0`, and ordered-ring obstruction.
3. Contrasting `L(4, 4)` 14-term all-`(-1)` primal certificate (`domino4x4_localLaurent_primal_cert_proof`):
   14 allowed local Laurent generators whose all-`(-1)` combination is nonnegative on all monomials,
   strictly positive on exactly 6 monomials, and has exact total positive weight `8`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz

open DominoLefschetz.Statement
open DominoLefschetz.GordanCert

/-! ## 1. General Local Laurent Duality and Gordan Positive-Functional Implication -/

section GeneralDuality

variable {P : Type} [Fintype P] [DecidableEq P] (le : P → P → Prop) [DecidableRel le]

private lemma isIdealMax_not_isAddable {I : LowerIdeal le} {x : P}
    (hmax : IsIdealMax I x) : ¬ IsAddable I x :=
  fun hadd => hadd.1 hmax.1

private lemma isAddable_not_isIdealMax {I : LowerIdeal le} {x : P}
    (hadd : IsAddable I x) : ¬ IsIdealMax I x :=
  fun hmax => hadd.1 hmax.1

/-- Explicit finite support superset of a single shifted conservation row `(I, m)`. -/
noncomputable def localLaurentRowSupport (I : LowerIdeal le) (m : P → P → ℤ) :
    Finset (Option P × (P → P → ℤ)) := by
  classical
  exact
    ((Finset.univ.filter (fun x : P => IsIdealMax I x)).image
      (fun x => (some x, fun a b => m a b + edgeRatioExp le I x a b))) ∪
    ((Finset.univ.filter (fun w : P => IsAddable I w)).image
      (fun w => (some w, fun a b => m a b + edgeRatioExp le I w a b))) ∪
    {(none, m)}

private lemma localLaurentCoeff_eq_zero_of_notMem_support (I : LowerIdeal le) (m : P → P → ℤ)
    {μ : Option P × (P → P → ℤ)} (hμ : μ ∉ localLaurentRowSupport le I m) :
    localLaurentCoeff le I m μ = 0 := by
  classical
  rcases μ with ⟨t, e⟩
  cases t with
  | none =>
    unfold localLaurentCoeff; dsimp only
    by_cases he : ∀ a b : P, e a b = m a b
    · exfalso
      have heq : e = m := funext fun a => funext fun b => he a b
      subst heq
      apply hμ
      simp [localLaurentRowSupport]
    · rw [ite_eq_right he]
  | some x =>
    unfold localLaurentCoeff; dsimp only
    by_cases he : ∀ a b : P, e a b = m a b + edgeRatioExp le I x a b
    · rw [ite_eq_left he]
      have heq : e = fun a b => m a b + edgeRatioExp le I x a b :=
        funext fun a => funext fun b => he a b
      by_cases hmax : IsIdealMax I x
      · exfalso
        subst heq
        apply hμ
        simp only [localLaurentRowSupport, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inl ⟨x, hmax, rfl⟩)
      · rw [ite_eq_right hmax]
        by_cases hadd : IsAddable I x
        · exfalso
          subst heq
          apply hμ
          simp only [localLaurentRowSupport, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inl (Or.inr ⟨x, hadd, rfl⟩)
        · rw [ite_eq_right hadd]
    · rw [ite_eq_right he]

/-- Exact algebraic pairing between `localLaurentCoeff` and `localLaurentRowEval` over any
commutative ring `R` and any finite set `M` containing the row support. -/
theorem localLaurent_row_pairing {R : Type} [CommRing R]
    (I : LowerIdeal le) (m : P → P → ℤ)
    (u : Option P × (P → P → ℤ) → ℤ)
    {M : Finset (Option P × (P → P → ℤ))}
    (hM : localLaurentRowSupport le I m ⊆ M) :
    ∑ μ ∈ M, (u μ : R) * (localLaurentCoeff le I m μ : R) =
      ((localLaurentRowEval le I m (R := ℤ) u : ℤ) : R) := by
  classical
  let smax : Finset (Option P × (P → P → ℤ)) :=
    (Finset.univ.filter (fun x : P => IsIdealMax I x)).image
      (fun x => (some x, fun a b => m a b + edgeRatioExp le I x a b))
  let sadd : Finset (Option P × (P → P → ℤ)) :=
    (Finset.univ.filter (fun w : P => IsAddable I w)).image
      (fun w => (some w, fun a b => m a b + edgeRatioExp le I w a b))
  let sconst : Finset (Option P × (P → P → ℤ)) := {(none, m)}
  have hsup : localLaurentRowSupport le I m = (smax ∪ sadd) ∪ sconst := by
    ext μ
    simp [localLaurentRowSupport, smax, sadd, sconst]
  have hdisj1 : Disjoint smax sadd := by
    rw [Finset.disjoint_left]
    intro μ h1 h2
    simp only [smax, sadd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨x, hx, rfl⟩ := h1
    obtain ⟨w, hw, heq⟩ := h2
    have hxw : w = x := Option.some.inj (congrArg Prod.fst heq)
    subst hxw
    exact isIdealMax_not_isAddable le hx hw
  have hdisj2 : Disjoint (smax ∪ sadd) sconst := by
    rw [Finset.disjoint_left]
    intro μ h1 h2
    simp only [sconst, Finset.mem_singleton] at h2
    subst h2
    simp only [smax, sadd, Finset.mem_union, Finset.mem_image] at h1
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact absurd (congrArg Prod.fst h) (by simp)
  have hrestrict :
      ∑ μ ∈ M, (u μ : R) * (localLaurentCoeff le I m μ : R) =
        ∑ μ ∈ localLaurentRowSupport le I m, (u μ : R) * (localLaurentCoeff le I m μ : R) := by
    symm
    refine Finset.sum_subset hM ?_
    intro μ _ hnot
    rw [localLaurentCoeff_eq_zero_of_notMem_support le I m hnot, Int.cast_zero, mul_zero]
  rw [hrestrict, hsup, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hmax_sum :
      ∑ μ ∈ smax, (u μ : R) * (localLaurentCoeff le I m μ : R) =
        ∑ x ∈ Finset.univ.filter (fun x : P => IsIdealMax I x),
          (u (some x, fun a b => m a b + edgeRatioExp le I x a b) : R) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hxmax : IsIdealMax I x := (Finset.mem_filter.mp hx).2
      have hc : localLaurentCoeff le I m (some x, fun a b => m a b + edgeRatioExp le I x a b) = 1 := by
        unfold localLaurentCoeff; dsimp only
        rw [ite_eq_left (fun _ _ => rfl), ite_eq_left hxmax]
      rw [hc, Int.cast_one, mul_one]
    · intro x _ y _ hxy
      exact Option.some.inj (congrArg Prod.fst hxy)
  have hadd_sum :
      ∑ μ ∈ sadd, (u μ : R) * (localLaurentCoeff le I m μ : R) =
        -(∑ w ∈ Finset.univ.filter (fun w : P => IsAddable I w),
          (u (some w, fun a b => m a b + edgeRatioExp le I w a b) : R)) := by
    rw [Finset.sum_image, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have hwadd : IsAddable I w := (Finset.mem_filter.mp hw).2
      have hwnmax : ¬ IsIdealMax I w := isAddable_not_isIdealMax le hwadd
      have hc : localLaurentCoeff le I m (some w, fun a b => m a b + edgeRatioExp le I w a b) = -1 := by
        unfold localLaurentCoeff; dsimp only
        rw [ite_eq_left (fun _ _ => rfl), ite_eq_right hwnmax, ite_eq_left hwadd]
      rw [hc, Int.cast_neg, Int.cast_one, mul_neg_one]
    · intro w₁ _ w₂ _ hw12
      exact Option.some.inj (congrArg Prod.fst hw12)
  have hconst_sum :
      ∑ μ ∈ sconst, (u μ : R) * (localLaurentCoeff le I m μ : R) =
        (((Fintype.card P : ℤ) - 2 * (I.1.card : ℤ) : ℤ) : R) * (u (none, m) : R) := by
    rw [Finset.sum_singleton]
    have hc : localLaurentCoeff le I m (none, m) = (Fintype.card P : ℤ) - 2 * (I.1.card : ℤ) := by
      unfold localLaurentCoeff; dsimp only
      rw [ite_eq_left (fun _ _ => rfl)]
    rw [hc]
    ring
  rw [hmax_sum, hadd_sum, hconst_sum]
  simp only [localLaurentRowEval, Int.cast_id, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_sum, Int.cast_natCast, Int.cast_ofNat]
  ring

private lemma sum_eq_zero_of_nonneg_terms {α R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset α) (f : α → R)
    (hnn : ∀ x ∈ s, 0 ≤ f x) (hsum : ∑ x ∈ s, f x = 0) :
    ∀ x ∈ s, f x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ hx; exact absurd hx (Finset.notMem_empty _)
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at hsum
    have ha_nn : 0 ≤ f a := hnn a (Finset.mem_insert_self a t)
    have ht_nn : ∀ x ∈ t, 0 ≤ f x := fun x hx => hnn x (Finset.mem_insert_of_mem hx)
    have htsum_nn : 0 ≤ ∑ x ∈ t, f x := Finset.sum_nonneg ht_nn
    have hfa : f a = 0 := by
      by_contra hne
      have hpos : 0 < f a := lt_of_le_of_ne ha_nn (Ne.symm hne)
      exact ne_of_gt (add_pos_of_pos_of_nonneg hpos htsum_nn) hsum
    have htsum : ∑ x ∈ t, f x = 0 := by linarith
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact hfa
    · exact ih ht_nn htsum x hxt

/-- Elementary Gordan positive-functional obstruction: any strictly positive `u > 0` annihilating
all allowed local Laurent rows rules out every nonzero nonnegative finite linear combination over
every linearly ordered commutative ring `R`. -/
theorem gordan_dual_implies_nogo
    (u : Option P × (P → P → ℤ) → ℤ)
    (hu_pos : ∀ μ, 0 < u μ)
    (hu_orth : ∀ (I : LowerIdeal le) (m : P → P → ℤ),
      IsLocalLaurentMult le I m → localLaurentRowEval le I m u = 0) :
    ∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      (S : Finset (LowerIdeal le × (P → P → ℤ)))
      (c : LowerIdeal le × (P → P → ℤ) → R),
      (∀ g ∈ S, IsLocalLaurentMult le g.1 g.2) →
      (∀ μ, 0 ≤ ∑ g ∈ S, c g * (localLaurentCoeff le g.1 g.2 μ : R)) →
      ∀ μ, ∑ g ∈ S, c g * (localLaurentCoeff le g.1 g.2 μ : R) = 0 := by
  intro R _ _ _ S c hS hnn μ
  by_cases h01 : (0 : R) = 1
  · have hsub : ∀ a : R, a = 0 := fun a => by rw [← mul_one a, ← h01, mul_zero]
    exact hsub _
  have h0lt1 : (0 : R) < 1 := lt_of_le_of_ne zero_le_one h01
  have hnat_pos : ∀ n : ℕ, 0 < n → (0 : R) < (n : R) := by
    intro n
    induction n with
    | zero => intro h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro _
      cases k with
      | zero => simpa using h0lt1
      | succ j =>
        rw [Nat.cast_succ]
        exact add_pos (ih (Nat.succ_pos j)) h0lt1
  have hint_pos : ∀ z : ℤ, 0 < z → (0 : R) < (z : R) := by
    intro z hz
    have hzn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz)
    rw [← hzn, Int.cast_natCast]
    exact hnat_pos z.toNat (by omega)
  classical
  let M : Finset (Option P × (P → P → ℤ)) := S.biUnion (fun g => localLaurentRowSupport le g.1 g.2)
  by_cases hμ : μ ∈ M
  · have htotal :
        ∑ ν ∈ M, (u ν : R) * (∑ g ∈ S, c g * (localLaurentCoeff le g.1 g.2 ν : R)) = 0 := by
      have h1 :
          ∑ ν ∈ M, (u ν : R) * (∑ g ∈ S, c g * (localLaurentCoeff le g.1 g.2 ν : R)) =
            ∑ g ∈ S, c g * (∑ ν ∈ M, (u ν : R) * (localLaurentCoeff le g.1 g.2 ν : R)) := by
        calc
          ∑ ν ∈ M, (u ν : R) * (∑ g ∈ S, c g * (localLaurentCoeff le g.1 g.2 ν : R))
              = ∑ ν ∈ M, ∑ g ∈ S, (u ν : R) * (c g * (localLaurentCoeff le g.1 g.2 ν : R)) := by
                  refine Finset.sum_congr rfl fun ν _ => Finset.mul_sum _ _ _
          _ = ∑ g ∈ S, ∑ ν ∈ M, (u ν : R) * (c g * (localLaurentCoeff le g.1 g.2 ν : R)) :=
                Finset.sum_comm
          _ = ∑ g ∈ S, ∑ ν ∈ M, c g * ((u ν : R) * (localLaurentCoeff le g.1 g.2 ν : R)) := by
                refine Finset.sum_congr rfl fun g _ =>
                  Finset.sum_congr rfl fun ν _ => by ring
          _ = ∑ g ∈ S, c g * (∑ ν ∈ M, (u ν : R) * (localLaurentCoeff le g.1 g.2 ν : R)) := by
                refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      refine Finset.sum_eq_zero fun g hg => ?_
      have hsub : localLaurentRowSupport le g.1 g.2 ⊆ M := fun ν hν =>
        Finset.mem_biUnion.mpr ⟨g, hg, hν⟩
      rw [localLaurent_row_pairing le g.1 g.2 u hsub, hu_orth g.1 g.2 (hS g hg),
        Int.cast_zero, mul_zero]
    have hterm_nn : ∀ ν ∈ M,
        0 ≤ (u ν : R) * (∑ g ∈ S, c g * (localLaurentCoeff le g.1 g.2 ν : R)) := by
      intro ν _
      have huR : (0 : R) < (u ν : R) := hint_pos (u ν) (hu_pos ν)
      exact mul_nonneg (le_of_lt huR) (hnn ν)
    have hzero := sum_eq_zero_of_nonneg_terms M _ hterm_nn htotal μ hμ
    have huR : (0 : R) < (u μ : R) := hint_pos (u μ) (hu_pos μ)
    by_contra hne
    have hpos : 0 < ∑ g ∈ S, c g * (localLaurentCoeff le g.1 g.2 μ : R) :=
      lt_of_le_of_ne (hnn μ) (Ne.symm hne)
    exact ne_of_gt (mul_pos huR hpos) hzero
  · refine Finset.sum_eq_zero fun g hg => ?_
    have hnot : μ ∉ localLaurentRowSupport le g.1 g.2 := fun hmem =>
      hμ (Finset.mem_biUnion.mpr ⟨g, hg, hmem⟩)
    rw [localLaurentCoeff_eq_zero_of_notMem_support le g.1 g.2 hnot, Int.cast_zero, mul_zero]

end GeneralDuality

/-! ## 2. Zero-Mathlib `UTree` and `GordanCert` Structural Invariants -/

section TreeInvariants

private lemma memNat_iff (x : Nat) (l : List Nat) : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons y ys ih =>
    simp only [memNat, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

private lemma mem_dedupNat (x : Nat) (l : List Nat) : x ∈ dedupNat l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupNat]
  | cons y ys ih =>
    simp only [dedupNat]
    by_cases h : memNat y ys = true
    · rw [ite_eq_left h, ih, List.mem_cons]
      have hy : y ∈ ys := (memNat_iff y ys).mp h
      constructor
      · exact Or.inr
      · rintro (rfl | hxs); exact hy; exact hxs
    · rw [ite_eq_right h, List.mem_cons, List.mem_cons, ih]

private lemma nodup_dedupNat (l : List Nat) : (dedupNat l).Nodup := by
  induction l with
  | nil => simp [dedupNat]
  | cons y ys ih =>
    simp only [dedupNat]
    by_cases h : memNat y ys = true
    · rw [ite_eq_left h]; exact ih
    · rw [ite_eq_right h, List.nodup_cons]
      refine ⟨fun hmem => h ((memNat_iff y ys).mpr ((mem_dedupNat y ys).mp hmem)), ih⟩

private lemma all10_eq_true (f : Nat → Bool) :
    all10 f = true ↔ ∀ k : Fin 10, f k.1 = true := by
  constructor
  · intro h k
    simp only [all10, Bool.and_eq_true] at h
    rcases k with ⟨k, hk⟩
    interval_cases k <;> tauto
  · intro h
    simp only [all10, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h ⟨0, by omega⟩, h ⟨1, by omega⟩⟩, h ⟨2, by omega⟩⟩, h ⟨3, by omega⟩⟩,
      h ⟨4, by omega⟩⟩, h ⟨5, by omega⟩⟩, h ⟨6, by omega⟩⟩, h ⟨7, by omega⟩⟩,
      h ⟨8, by omega⟩⟩, h ⟨9, by omega⟩⟩

private lemma any10_eq_true (f : Nat → Bool) :
    any10 f = true ↔ ∃ k : Fin 10, f k.1 = true := by
  constructor
  · intro h
    simp only [any10, Bool.or_eq_true] at h
    rcases h with (((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9)
    · exact ⟨⟨0, by omega⟩, h0⟩
    · exact ⟨⟨1, by omega⟩, h1⟩
    · exact ⟨⟨2, by omega⟩, h2⟩
    · exact ⟨⟨3, by omega⟩, h3⟩
    · exact ⟨⟨4, by omega⟩, h4⟩
    · exact ⟨⟨5, by omega⟩, h5⟩
    · exact ⟨⟨6, by omega⟩, h6⟩
    · exact ⟨⟨7, by omega⟩, h7⟩
    · exact ⟨⟨8, by omega⟩, h8⟩
    · exact ⟨⟨9, by omega⟩, h9⟩
  · rintro ⟨⟨k, hk⟩, hfk⟩
    simp only [any10, Bool.or_eq_true]
    interval_cases k <;> simp [hfk]

/-- Complete structural soundness of `checkTreeBounds`: exact size, `Nodup`, strict range bounds,
exact BST lookup characterization, strict positivity, and O(1) support-witness validity. -/
theorem checkTreeBounds_spec (t : UTree) :
    ∀ {lo hi n : Nat}, checkTreeBounds lo hi t = some n →
      (treeKeys t).length = n ∧
      (treeKeys t).Nodup ∧
      (∀ k ∈ treeKeys t, lo < k ∧ k < hi) ∧
      (∀ k, (∃ v, uLookupOpt t k = some v) ↔ k ∈ treeKeys t) ∧
      (∀ k v, uLookupOpt t k = some v → 0 < v) ∧
      (∀ k ∈ treeKeys t, ∃ wMask wWit,
        isIdealMask36 wMask = true ∧ isValidWit wMask wWit = true ∧
          keyEmittedByRow wMask (witCode wMask wWit) k = true) := by
  induction t with
  | leaf =>
    intro lo hi n h
    simp only [checkTreeBounds, Option.some.injEq] at h
    subst h
    refine ⟨rfl, List.nodup_nil, ?_, ?_, ?_, ?_⟩
    · intro k hk; exact absurd hk (by simp [treeKeys])
    · intro k; simp [uLookupOpt, treeKeys]
    · intro k v hv; simp [uLookupOpt] at hv
    · intro k hk; exact absurd hk (by simp [treeKeys])
  | node tk tv wMask wWit l r ihl ihr =>
    intro lo hi n h
    unfold checkTreeBounds at h
    by_cases h1 : lo < tk
    · rw [ite_eq_left h1] at h
      by_cases h2 : tk < hi
      · rw [ite_eq_left h2] at h
        by_cases hnode : checkNode tk tv wMask wWit = true
        · rw [ite_eq_left hnode] at h
          cases hl : checkTreeBounds lo tk l with
          | none => rw [hl] at h; exact absurd h (by simp)
          | some nl =>
            cases hr : checkTreeBounds tk hi r with
            | none => rw [hl, hr] at h; exact absurd h (by simp)
            | some nr =>
              rw [hl, hr] at h
              simp only [Option.some.injEq] at h
              subst h
              obtain ⟨hlenL, hndL, hbndL, hlookL, hposL, hwitL⟩ := ihl hl
              obtain ⟨hlenR, hndR, hbndR, hlookR, hposR, hwitR⟩ := ihr hr
              simp only [checkNode, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnode
              obtain ⟨⟨⟨hv0, hmok⟩, hwok⟩, hemit⟩ := hnode
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [treeKeys, List.length_append, List.length_cons, hlenL, hlenR]
                omega
              · simp only [treeKeys]
                refine List.nodup_append.mpr ⟨hndL, List.nodup_cons.mpr ⟨?_, hndR⟩, ?_⟩
                · intro hmem; have := (hbndR tk hmem).1; omega
                · intro a ha b hb hab
                  subst hab
                  have hlt := (hbndL a ha).2
                  rcases List.mem_cons.mp hb with rfl | hbr
                  · omega
                  · have hgt := (hbndR a hbr).1; omega
              · intro k hk
                simp only [treeKeys, List.mem_append, List.mem_cons] at hk
                rcases hk with hkl | rfl | hkr
                · have := hbndL k hkl; omega
                · exact ⟨h1, h2⟩
                · have := hbndR k hkr; omega
              · intro k
                simp only [uLookupOpt, treeKeys, List.mem_append, List.mem_cons]
                split_ifs with hlt hgt
                · rw [hlookL k]
                  constructor
                  · exact Or.inl
                  · rintro (hkl | rfl | hkr)
                    · exact hkl
                    · omega
                    · have := (hbndR k hkr).1; omega
                · rw [hlookR k]
                  constructor
                  · exact fun hkr => Or.inr (Or.inr hkr)
                  · rintro (hkl | rfl | hkr)
                    · have := (hbndL k hkl).2; omega
                    · omega
                    · exact hkr
                · have heq : k = tk := by omega
                  subst heq
                  exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => ⟨tv, rfl⟩⟩
              · intro k v hv
                simp only [uLookupOpt] at hv
                split_ifs at hv with hlt hgt
                · exact hposL k v hv
                · exact hposR k v hv
                · simp only [Option.some.injEq] at hv
                  subst hv; omega
              · intro k hk
                simp only [treeKeys, List.mem_append, List.mem_cons] at hk
                rcases hk with hkl | rfl | hkr
                · exact hwitL k hkl
                · exact ⟨wMask, wWit, hmok, hwok, hemit⟩
                · exact hwitR k hkr
        · rw [ite_eq_right hnode] at h; exact absurd h (by simp)
      · rw [ite_eq_right h2] at h; exact absurd h (by simp)
    · rw [ite_eq_right h1] at h; exact absurd h (by simp)

/-- Combining all 8 sharded subtree checks yields `checkTreeBounds 0 hiKeyBound36 uTree36 = some 2447`
without re-evaluating `uSub0`–`uSub7`. -/
theorem uTree36_check : checkTreeBounds 0 hiKeyBound36 uTree36 = some 2447 :=
  uTree36_check_core

theorem uLookup_pos_uTree36 (k : Nat) : 0 < uLookup uTree36 k := by
  have hpos := (checkTreeBounds_spec uTree36 uTree36_check).2.2.2.2.1
  unfold uLookup
  cases h : uLookupOpt uTree36 k with
  | none => dsimp only; omega
  | some v =>
    dsimp only
    have hv : 0 < v := hpos k v h
    have hcast : Int.ofNat v = (v : ℤ) := rfl
    rw [hcast]
    omega

theorem all_ideals36_ok : ∀ mask ∈ idealMasks36, checkIdeal36 uTree36 mask = true := by
  intro mask hmem
  simp only [idealMasks36, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ideal_0_ok
  · exact ideal_1_ok
  · exact ideal_2_ok
  · exact ideal_3_ok
  · exact ideal_4_ok
  · exact ideal_5_ok
  · exact ideal_6_ok
  · exact ideal_7_ok
  · exact ideal_8_ok
  · exact ideal_9_ok
  · exact ideal_10_ok
  · exact ideal_11_ok
  · exact ideal_12_ok
  · exact ideal_13_ok
  · exact ideal_14_ok
  · exact ideal_15_ok
  · exact ideal_16_ok
  · exact ideal_17_ok
  · exact ideal_18_ok
  · exact ideal_19_ok
  · exact ideal_20_ok
  · exact ideal_21_ok
  · exact ideal_22_ok
  · exact ideal_23_ok
  · exact ideal_24_ok
  · exact ideal_25_ok
  · exact ideal_26_ok
  · exact ideal_27_ok
  · exact ideal_28_ok
  · exact ideal_29_ok
  · exact ideal_30_ok
  · exact ideal_31_ok
  · exact ideal_32_ok
  · exact ideal_33_ok
  · exact ideal_34_ok
  · exact ideal_35_ok
  · exact ideal_36_ok
  · exact ideal_37_ok
  · exact ideal_38_ok
  · exact ideal_39_ok
  · exact ideal_40_ok

theorem idealMasks36_gen_sum :
    (idealMasks36.map (fun mask => (multsOfIdeal36 mask).length)).sum = 1153 := by
  simp only [idealMasks36, List.map_cons, List.map_nil,
    ideal_0_cnt, ideal_1_cnt, ideal_2_cnt, ideal_3_cnt, ideal_4_cnt, ideal_5_cnt,
    ideal_6_cnt, ideal_7_cnt, ideal_8_cnt, ideal_9_cnt, ideal_10_cnt, ideal_11_cnt,
    ideal_12_cnt, ideal_13_cnt, ideal_14_cnt, ideal_15_cnt, ideal_16_cnt, ideal_17_cnt,
    ideal_18_cnt, ideal_19_cnt, ideal_20_cnt, ideal_21_cnt, ideal_22_cnt, ideal_23_cnt,
    ideal_24_cnt, ideal_25_cnt, ideal_26_cnt, ideal_27_cnt, ideal_28_cnt, ideal_29_cnt,
    ideal_30_cnt, ideal_31_cnt, ideal_32_cnt, ideal_33_cnt, ideal_34_cnt, ideal_35_cnt,
    ideal_36_cnt, ideal_37_cnt, ideal_38_cnt, ideal_39_cnt, ideal_40_cnt]
  rfl

private lemma rowDotOptLoop_spec (t : UTree) (mask mc : Nat) :
    ∀ (n : Nat) (acc res : Int),
      rowDotOptLoop t mask mc n acc = some res →
      (∀ x < n, (isMax36 mask x = true ∨ isAdd36 mask x = true) →
        ∃ v, uLookupOpt t (monomKey36 x (addCode36 mc (edgeCode36 mask x))) = some v) ∧
      res = acc +
        ∑ x ∈ Finset.range n,
          if isMax36 mask x = true then
            uLookup t (monomKey36 x (addCode36 mc (edgeCode36 mask x)))
          else if isAdd36 mask x = true then
            -uLookup t (monomKey36 x (addCode36 mc (edgeCode36 mask x)))
          else 0 := by
  intro n
  induction n with
  | zero =>
    intro acc res h
    simp only [rowDotOptLoop, Option.some.injEq] at h
    exact ⟨fun _ hx => absurd hx (Nat.not_lt_zero _), by simp [h]⟩
  | succ x ih =>
    intro acc res h
    unfold rowDotOptLoop at h
    split_ifs at h with hmax hadd
    · cases hl : uLookupOpt t (monomKey36 x (addCode36 mc (edgeCode36 mask x))) with
      | none => rw [hl] at h; exact absurd h (by simp)
      | some v =>
        rw [hl] at h
        obtain ⟨hmem, hsum⟩ := ih (acc + Int.ofNat v) res h
        refine ⟨fun y hy hma => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
          · exact hmem y hlt hma
          · exact ⟨v, hl⟩
        · rw [Finset.sum_range_succ, ite_eq_left hmax, hsum]
          have hlu : uLookup t (monomKey36 x (addCode36 mc (edgeCode36 mask x))) = Int.ofNat v := by
            simp [uLookup, hl]
          rw [hlu]; ring
    · cases hl : uLookupOpt t (monomKey36 x (addCode36 mc (edgeCode36 mask x))) with
      | none => rw [hl] at h; exact absurd h (by simp)
      | some v =>
        rw [hl] at h
        obtain ⟨hmem, hsum⟩ := ih (acc - Int.ofNat v) res h
        refine ⟨fun y hy hma => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
          · exact hmem y hlt hma
          · exact ⟨v, hl⟩
        · rw [Finset.sum_range_succ, ite_eq_right hmax, ite_eq_left hadd, hsum]
          have hlu : uLookup t (monomKey36 x (addCode36 mc (edgeCode36 mask x))) = Int.ofNat v := by
            simp [uLookup, hl]
          rw [hlu]; ring
    · obtain ⟨hmem, hsum⟩ := ih acc res h
      refine ⟨fun y hy hma => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
        · exact hmem y hlt hma
        · rcases hma with hm | ha
          · exact absurd hm hmax
          · exact absurd ha hadd
      · rw [Finset.sum_range_succ, ite_eq_right hmax, ite_eq_right hadd, hsum]; ring

private lemma rowDotOpt_spec (t : UTree) (mask mc : Nat)
    (h : rowDotOpt t mask mc = some 0) :
    (idealCard36 mask ≠ 5 → ∃ v, uLookupOpt t (monomKey36 10 mc) = some v) ∧
    (∀ x < 10, (isMax36 mask x = true ∨ isAdd36 mask x = true) →
      ∃ v, uLookupOpt t (monomKey36 x (addCode36 mc (edgeCode36 mask x))) = some v) ∧
    (∑ x ∈ Finset.range 10,
      if isMax36 mask x = true then
        uLookup t (monomKey36 x (addCode36 mc (edgeCode36 mask x)))
      else if isAdd36 mask x = true then
        -uLookup t (monomKey36 x (addCode36 mc (edgeCode36 mask x)))
      else 0) + (10 - 2 * Int.ofNat (idealCard36 mask)) * uLookup t (monomKey36 10 mc) = 0 := by
  unfold rowDotOpt at h
  dsimp only at h
  by_cases hc : ((10 - 2 * Int.ofNat (idealCard36 mask) : Int) == 0) = true
  · rw [ite_eq_left hc] at h
    have hc0 : (10 - 2 * Int.ofNat (idealCard36 mask) : Int) = 0 := beq_iff_eq.mp hc
    have hcast : Int.ofNat (idealCard36 mask) = ((idealCard36 mask : ℕ) : ℤ) := rfl
    have hcard5 : idealCard36 mask = 5 := by rw [hcast] at hc0; omega
    obtain ⟨hmem, hsum⟩ := rowDotOptLoop_spec t mask mc 10 0 0 h
    refine ⟨fun hne => absurd hcard5 hne, hmem, ?_⟩
    rw [hc0, zero_mul, add_zero]
    linarith
  · rw [ite_eq_right hc] at h
    cases hl : uLookupOpt t (monomKey36 10 mc) with
    | none => rw [hl] at h; exact absurd h (by simp)
    | some v =>
      rw [hl] at h
      obtain ⟨hmem, hsum⟩ :=
        rowDotOptLoop_spec t mask mc 10 ((10 - 2 * Int.ofNat (idealCard36 mask)) * Int.ofNat v) 0 h
      have hlu : uLookup t (monomKey36 10 mc) = Int.ofNat v := by simp [uLookup, hl]
      refine ⟨fun _ => ⟨v, rfl⟩, hmem, ?_⟩
      rw [hlu]
      linarith

end TreeInvariants

/-! ## 3. Exact Semantic Bridge for `L(3, 6)` and Proof of `domino3x6_localLaurent_gordan_nogo` -/

section Bridge36

private lemma sum_fin_eq_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k : Fin n, f k.1 = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

private lemma sum_range_succ_zero {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), f k = f 0 + ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma bool_not_eq_true (b : Bool) : (!b) = true ↔ ¬ (b = true) := by
  cases b <;> decide

private lemma ite_pow2_eq {p : Prop} [Decidable p] (k : Nat) :
    (if p then pow2 k else 0) = pow2 k * (if p then 1 else 0) := by
  split_ifs <;> omega

private lemma ite_mod2_eq (a c : Nat) :
    (if a % 2 = 1 then c else 0) = (a % 2) * c := by
  split_ifs with h
  · rw [h, one_mul]
  · have h0 : a % 2 = 0 := by omega
    rw [h0, zero_mul]

private lemma bit_extract_10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat)
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1) (h8 : b8 ≤ 1) (h9 : b9 ≤ 1)
    (k : Fin 10) :
    ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 +
      128 * b7 + 256 * b8 + 512 * b9) / pow2 k.1) % 2 =
      match k.1 with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4
      | 5 => b5 | 6 => b6 | 7 => b7 | 8 => b8 | _ => b9 := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> (simp only [pow2]; omega)

private lemma base8_inj {n : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ k < n, a k < 8) (hb : ∀ k < n, b k < 8)
    (hsum : ∑ k ∈ Finset.range n, a k * 8 ^ k = ∑ k ∈ Finset.range n, b k * 8 ^ k) :
    ∀ k < n, a k = b k := by
  induction n generalizing a b with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [sum_range_succ_zero, sum_range_succ_zero] at hsum
    have hpow : ∀ f : ℕ → ℕ,
        ∑ k ∈ Finset.range m, f (k + 1) * 8 ^ (k + 1) =
          8 * ∑ k ∈ Finset.range m, f (k + 1) * 8 ^ k := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpow a, hpow b] at hsum
    simp only [pow_zero, mul_one] at hsum
    have ha0 : a 0 < 8 := ha 0 (Nat.zero_lt_succ m)
    have hb0 : b 0 < 8 := hb 0 (Nat.zero_lt_succ m)
    have h0 : a 0 = b 0 := by omega
    have hrest :
        ∑ k ∈ Finset.range m, a (k + 1) * 8 ^ k =
          ∑ k ∈ Finset.range m, b (k + 1) * 8 ^ k := by omega
    have ih' := ih (fun k hk => ha (k + 1) (Nat.succ_lt_succ hk))
      (fun k hk => hb (k + 1) (Nat.succ_lt_succ hk)) hrest
    intro k hk
    cases k with
    | zero => exact h0
    | succ j => exact ih' j (Nat.lt_of_succ_lt_succ hk)

private lemma sum_fin6 {M : Type} [AddCommMonoid M] (f : Fin 6 → M) :
    ∑ k : Fin 6, f k =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [← add_assoc]
  rfl

private lemma sum_fin10 (f : Fin 10 → ℕ) :
    ∑ k : Fin 10, f k =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
      f ⟨8, by omega⟩ + f ⟨9, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [← add_assoc]
  rfl

private lemma sum_fin16 (f : Fin 16 → ℕ) :
    ∑ k : Fin 16, f k =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
      f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ + f ⟨11, by omega⟩ +
      f ⟨12, by omega⟩ + f ⟨13, by omega⟩ + f ⟨14, by omega⟩ + f ⟨15, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [← add_assoc]
  rfl

private lemma sum_fin22 (f : Fin 22 → ℕ) :
    ∑ k : Fin 22, f k =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
      f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ + f ⟨11, by omega⟩ +
      f ⟨12, by omega⟩ + f ⟨13, by omega⟩ + f ⟨14, by omega⟩ + f ⟨15, by omega⟩ +
      f ⟨16, by omega⟩ + f ⟨17, by omega⟩ + f ⟨18, by omega⟩ + f ⟨19, by omega⟩ +
      f ⟨20, by omega⟩ + f ⟨21, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [← add_assoc]
  rfl

private lemma domino36_gap_eq_four :
    ∀ (i : Fin 2) (j : Fin 5), hMax 3 6 (i.1 + 1) (j.1 + 1) - hMin 3 6 (i.1 + 1) (j.1 + 1) = 4 := by
  decide

private lemma domino36_layer_zero (x : DominoElem 3 6) : x.1.2.2.1 = 0 := by
  have hi : x.1.1.1 < 2 := by have := x.2.1; omega
  have hj : x.1.2.1.1 < 5 := by have := x.2.2.1; omega
  have hgap := domino36_gap_eq_four ⟨x.1.1.1, hi⟩ ⟨x.1.2.1.1, hj⟩
  have hbound := x.2.2.2
  dsimp only at hgap hbound
  omega

private lemma domino36OfFin_valid :
    ∀ k : Fin 10, IsDominoElem 3 6 (⟨k.1 / 5, by omega⟩, ⟨k.1 % 5, by omega⟩, ⟨0, by omega⟩) := by
  decide

/-- Canonical row-major equivalence `DominoElem 3 6 ≃ Fin 10`. -/
private def domino36Equiv : DominoElem 3 6 ≃ Fin 10 where
  toFun x := ⟨5 * x.1.1.1 + x.1.2.1.1, by have := x.2.1; have := x.2.2.1; omega⟩
  invFun k := ⟨(⟨k.1 / 5, by omega⟩, ⟨k.1 % 5, by omega⟩, ⟨0, by omega⟩), domino36OfFin_valid k⟩
  left_inv x := by
    apply Subtype.ext
    have hi : x.1.1.1 < 2 := by have := x.2.1; omega
    have hj : x.1.2.1.1 < 5 := by have := x.2.2.1; omega
    have hl : x.1.2.2.1 = 0 := domino36_layer_zero x
    ext <;> (try dsimp) <;> omega
  right_inv k := by
    ext; (try dsimp); omega

private lemma dominoLe36_symm_iff :
    ∀ a b : Fin 10,
      dominoLe 3 6 (domino36Equiv.symm a) (domino36Equiv.symm b) ↔ le36Bool a.1 b.1 = true := by
  decide

private lemma dominoLe36_iff (x y : DominoElem 3 6) :
    dominoLe 3 6 x y ↔ le36Bool (domino36Equiv x).1 (domino36Equiv y).1 = true := by
  have h := dominoLe36_symm_iff (domino36Equiv x) (domino36Equiv y)
  simpa using h

private lemma strictRel36_iff (x y : DominoElem 3 6) :
    StrictRel (dominoLe 3 6) x y ↔
      strictLe36Bool (domino36Equiv x).1 (domino36Equiv y).1 = true := by
  simp only [StrictRel, strictLe36Bool, Bool.and_eq_true, bool_not_eq_true, dominoLe36_iff]

private lemma incomp36_iff (x y : DominoElem 3 6) :
    (¬ dominoLe 3 6 x y ∧ ¬ dominoLe 3 6 y x) ↔
      incomp36Bool (domino36Equiv x).1 (domino36Equiv y).1 = true := by
  simp only [incomp36Bool, Bool.and_eq_true, bool_not_eq_true, dominoLe36_iff]

/-- 10-bit mask encoding an order ideal `I ∈ L(3, 6)`. -/
private def idealMask36 (I : LowerIdeal (dominoLe 3 6)) : Nat :=
  ∑ k : Fin 10, if domino36Equiv.symm k ∈ I.1 then pow2 k.1 else 0

private lemma hasBit_idealMask36 (I : LowerIdeal (dominoLe 3 6)) (k : Fin 10) :
    hasBit (idealMask36 I) k.1 = true ↔ domino36Equiv.symm k ∈ I.1 := by
  let b : Fin 10 → Nat := fun j => if domino36Equiv.symm j ∈ I.1 then 1 else 0
  have hb : ∀ j : Fin 10, b j ≤ 1 := fun j => by dsimp [b]; split_ifs <;> omega
  have hsum : idealMask36 I =
      b ⟨0, by omega⟩ + 2 * b ⟨1, by omega⟩ + 4 * b ⟨2, by omega⟩ + 8 * b ⟨3, by omega⟩ +
      16 * b ⟨4, by omega⟩ + 32 * b ⟨5, by omega⟩ + 64 * b ⟨6, by omega⟩ +
      128 * b ⟨7, by omega⟩ + 256 * b ⟨8, by omega⟩ + 512 * b ⟨9, by omega⟩ := by
    unfold idealMask36
    simp only [ite_pow2_eq]
    rw [sum_fin10]
    dsimp only [b]
    simp only [pow2]
    ring
  have hbit : (idealMask36 I / pow2 k.1) % 2 = b k := by
    rw [hsum, bit_extract_10 _ _ _ _ _ _ _ _ _ _
      (hb ⟨0, by omega⟩) (hb ⟨1, by omega⟩) (hb ⟨2, by omega⟩) (hb ⟨3, by omega⟩)
      (hb ⟨4, by omega⟩) (hb ⟨5, by omega⟩) (hb ⟨6, by omega⟩) (hb ⟨7, by omega⟩)
      (hb ⟨8, by omega⟩) (hb ⟨9, by omega⟩) k]
    rcases k with ⟨k, hk⟩
    interval_cases k <;> rfl
  simp only [hasBit, beq_iff_eq, hbit]
  dsimp only [b]
  by_cases hm : domino36Equiv.symm k ∈ I.1
  · rw [ite_eq_left hm]; simp [hm]
  · rw [ite_eq_right hm]; simp [hm]

private lemma idealMask36_lt (I : LowerIdeal (dominoLe 3 6)) : idealMask36 I < 1024 := by
  have hle : idealMask36 I ≤ ∑ k : Fin 10, pow2 k.1 := by
    unfold idealMask36
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs <;> omega
  have htop : ∑ k : Fin 10, pow2 k.1 = 1023 := by
    rw [sum_fin10]
    decide
  omega

private lemma idealMask36_inj : Function.Injective idealMask36 := by
  intro I J h
  apply Subtype.ext
  ext x
  obtain ⟨k, rfl⟩ := domino36Equiv.symm.surjective x
  rw [← hasBit_idealMask36 I k, ← hasBit_idealMask36 J k, h]

private lemma isIdealMask36_idealMask36 (I : LowerIdeal (dominoLe 3 6)) :
    isIdealMask36 (idealMask36 I) = true := by
  unfold isIdealMask36
  rw [ite_eq_left (idealMask36_lt I), all10_eq_true]
  intro y
  simp only [Bool.or_eq_true, bool_not_eq_true]
  by_cases hy : hasBit (idealMask36 I) y.1 = true
  · right
    rw [all10_eq_true]
    intro x
    simp only [Bool.or_eq_true, bool_not_eq_true]
    by_cases hxy : le36Bool x.1 y.1 = true
    · right
      rw [hasBit_idealMask36]
      exact I.2 _ _ ((hasBit_idealMask36 I y).mp hy) ((dominoLe36_symm_iff x y).mpr hxy)
    · exact Or.inl hxy
  · exact Or.inl hy

private lemma isIdealMask36_lt {mask : Nat} (hm : isIdealMask36 mask = true) : mask < 1024 := by
  by_contra h
  unfold isIdealMask36 at hm
  rw [ite_eq_right h] at hm
  exact absurd hm (by simp)

private def checkMaskRange (lo : Nat) : Nat → Bool
  | 0 => !isIdealMask36 lo || memNat lo idealMasks36
  | d + 1 => checkMaskRange lo d && checkMaskRange (lo + 2 ^ d) d

private lemma checkMaskRange_ok : checkMaskRange 0 10 = true := rfl

private lemma checkMaskRange_spec (d : Nat) :
    ∀ lo, checkMaskRange lo d = true →
      ∀ m, lo ≤ m → m < lo + 2 ^ d → isIdealMask36 m = true → m ∈ idealMasks36 := by
  induction d with
  | zero =>
    intro lo h m hlo hhi hok
    have heq : m = lo := by omega
    subst heq
    unfold checkMaskRange at h
    simp only [Bool.or_eq_true, bool_not_eq_true] at h
    rcases h with hno | hmem
    · exact absurd hok hno
    · exact (memNat_iff m idealMasks36).mp hmem
  | succ k ih =>
    intro lo h m hlo hhi hok
    unfold checkMaskRange at h
    simp only [Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hmid : m < lo + 2 ^ k
    · exact ih lo h.1 m hlo hmid hok
    · exact ih (lo + 2 ^ k) h.2 m (by omega) (by omega) hok

private lemma isIdealMask36_mem_list {mask : Nat} (hm : isIdealMask36 mask = true) :
    mask ∈ idealMasks36 :=
  checkMaskRange_spec 10 0 checkMaskRange_ok mask (Nat.zero_le _) (isIdealMask36_lt hm) hm

private lemma idealMasks36_all_valid : ∀ mask ∈ idealMasks36, isIdealMask36 mask = true := by
  decide

private lemma idealMasks36_nodup : idealMasks36.Nodup := by
  decide

private lemma mask_eq_sum_hasBit (m : Nat) (hm : m < 1024) :
    (∑ k : Fin 10, if hasBit m k.1 = true then pow2 k.1 else 0) = m := by
  rw [sum_fin10]
  simp only [hasBit, pow2, beq_iff_eq, ite_mod2_eq]
  omega

/-- Reconstruct an order ideal `I ∈ L(3, 6)` from any valid 10-bit ideal mask. -/
private def idealOfMask36 (mask : Nat) (hm : isIdealMask36 mask = true) : LowerIdeal (dominoLe 3 6) :=
  ⟨Finset.univ.filter (fun x : DominoElem 3 6 => hasBit mask (domino36Equiv x).1 = true), by
    intro x y hy hxy
    have hlt : mask < 1024 := isIdealMask36_lt hm
    unfold isIdealMask36 at hm
    rw [ite_eq_left hlt, all10_eq_true] at hm
    have hmy := hm (domino36Equiv y)
    simp only [Bool.or_eq_true, bool_not_eq_true] at hmy
    have hyb : hasBit mask (domino36Equiv y).1 = true := (Finset.mem_filter.mp hy).2
    rcases hmy with hny | hall
    · exact absurd hyb hny
    · rw [all10_eq_true] at hall
      have hmx := hall (domino36Equiv x)
      simp only [Bool.or_eq_true, bool_not_eq_true] at hmx
      rcases hmx with hnle | hxb
      · exact absurd ((dominoLe36_iff x y).mp hxy) hnle
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxb⟩⟩

private lemma idealMask36_idealOfMask36 (mask : Nat) (hm : isIdealMask36 mask = true) :
    idealMask36 (idealOfMask36 mask hm) = mask := by
  have hlt : mask < 1024 := isIdealMask36_lt hm
  unfold idealMask36 idealOfMask36
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
  exact mask_eq_sum_hasBit mask hlt

private lemma isMax36_iff (I : LowerIdeal (dominoLe 3 6)) (k : Fin 10) :
    isMax36 (idealMask36 I) k.1 = true ↔ IsIdealMax I (domino36Equiv.symm k) := by
  simp only [isMax36, Bool.and_eq_true, bool_not_eq_true,
    any10_eq_true, not_exists, not_and, IsIdealMax, hasBit_idealMask36]
  constructor
  · rintro ⟨hk, hno⟩
    refine ⟨hk, fun y hy hlt => ?_⟩
    obtain ⟨j, rfl⟩ := domino36Equiv.symm.surjective y
    have hlt' : strictLe36Bool k.1 j.1 = true := by
      have := (strictRel36_iff (domino36Equiv.symm k) (domino36Equiv.symm j)).mp hlt
      simpa using this
    exact hno j hy hlt'
  · rintro ⟨hk, hno⟩
    refine ⟨hk, fun j hj hlt => ?_⟩
    have hlt' : StrictRel (dominoLe 3 6) (domino36Equiv.symm k) (domino36Equiv.symm j) := by
      rw [strictRel36_iff]; simpa using hlt
    exact hno (domino36Equiv.symm j) hj hlt'

private lemma isAdd36_iff (I : LowerIdeal (dominoLe 3 6)) (k : Fin 10) :
    isAdd36 (idealMask36 I) k.1 = true ↔ IsAddable I (domino36Equiv.symm k) := by
  simp only [isAdd36, Bool.and_eq_true, bool_not_eq_true,
    all10_eq_true, Bool.or_eq_true, IsAddable, hasBit_idealMask36]
  constructor
  · rintro ⟨hnk, hall⟩
    refine ⟨hnk, fun y hlt => ?_⟩
    obtain ⟨j, rfl⟩ := domino36Equiv.symm.surjective y
    have hlt' : strictLe36Bool j.1 k.1 = true := by
      have := (strictRel36_iff (domino36Equiv.symm j) (domino36Equiv.symm k)).mp hlt
      simpa using this
    rcases hall j with hn | hm
    · exact absurd hlt' hn
    · exact hm
  · rintro ⟨hnk, hall⟩
    refine ⟨hnk, fun j => ?_⟩
    by_cases hlt : strictLe36Bool j.1 k.1 = true
    · right
      have hlt' : StrictRel (dominoLe 3 6) (domino36Equiv.symm j) (domino36Equiv.symm k) := by
        rw [strictRel36_iff]; simpa using hlt
      exact hall (domino36Equiv.symm j) hlt'
    · exact Or.inl hlt

private lemma idealCard36_eq (I : LowerIdeal (dominoLe 3 6)) :
    idealCard36 (idealMask36 I) = I.1.card := by
  have h1 : I.1.card = (Finset.univ.filter (fun k : Fin 10 => domino36Equiv.symm k ∈ I.1)).card := by
    refine Finset.card_bij (fun x _ => domino36Equiv x) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩
    · intro x _ y _ h; exact domino36Equiv.injective h
    · intro k hk; exact ⟨domino36Equiv.symm k, (Finset.mem_filter.mp hk).2, by simp⟩
  have hb : ∀ (n : Nat) (hn : n < 10),
      (if hasBit (idealMask36 I) n then 1 else 0) =
        if domino36Equiv.symm ⟨n, hn⟩ ∈ I.1 then 1 else 0 := fun n hn => by
    by_cases hm : domino36Equiv.symm ⟨n, hn⟩ ∈ I.1
    · rw [ite_eq_left ((hasBit_idealMask36 I ⟨n, hn⟩).mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (fun h => hm ((hasBit_idealMask36 I ⟨n, hn⟩).mp h)), ite_eq_right hm]
  rw [h1, Finset.card_filter, sum_fin10]
  unfold idealCard36
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
    hb 5 (by omega), hb 6 (by omega), hb 7 (by omega), hb 8 (by omega), hb 9 (by omega)]

private lemma incompPair36_lt :
    ∀ k : Fin 22, (incompPair36 k.1).1 < 10 ∧ (incompPair36 k.1).2 < 10 := by
  decide

/-- The `k`-th incomparable pair `(a, b)` of `P_{3, 6}` as `Fin 10 × Fin 10`. -/
private def pairFin36 (k : Fin 22) : Fin 10 × Fin 10 :=
  (⟨(incompPair36 k.1).1, (incompPair36_lt k).1⟩,
   ⟨(incompPair36 k.1).2, (incompPair36_lt k).2⟩)

private lemma pairFin36_incomp : ∀ k : Fin 22, incomp36Bool (pairFin36 k).1.1 (pairFin36 k).2.1 = true := by
  decide

private lemma pairFin36_inj : ∀ j k : Fin 22, pairFin36 j = pairFin36 k → j = k := by
  decide

private lemma pairFin36_lt : ∀ k : Fin 22, (pairFin36 k).1.1 < (pairFin36 k).2.1 := by
  decide

private lemma incomp36_mem_pairFin36 :
    ∀ a b : Fin 10, incomp36Bool a.1 b.1 = true →
      ∃ k : Fin 22, (pairFin36 k = (a, b)) ∨ (pairFin36 k = (b, a)) := by
  decide

private lemma pow8_eq_eight_pow : ∀ k : Fin 22, pow8 k.1 = 8 ^ k.1 := by
  decide

private lemma zeroCode36_eq_sum : zeroCode36 = ∑ k : Fin 22, 2 * 8 ^ k.1 := by
  rw [sum_fin22]
  decide

/-- Packed base-8 exponent-table code across the 22 ordered incomparable pairs of `P_{3, 6}`. -/
private def encodeExp36Raw (e : DominoElem 3 6 → DominoElem 3 6 → ℤ) : Nat :=
  ∑ k : Fin 22,
    (e (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat *
      8 ^ k.1

/-- Packed 70-bit key of a degree-`≤ 1` Laurent monomial on `P_{3, 6}`. -/
private def encodeMonom36 (μ : Option (DominoElem 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ)) : Nat :=
  monomKey36
    (match μ.1 with | some x => (domino36Equiv x).1 | none => 10)
    (encodeExp36Raw μ.2)

/-- Skew-symmetric exponent table supported on incomparable pairs with entries in `[-2, 2]`. -/
private def IsBoundedSkew36 (e : DominoElem 3 6 → DominoElem 3 6 → ℤ) : Prop :=
  (∀ u v, e v u = -e u v) ∧
  (∀ u v, (dominoLe 3 6 u v ∨ dominoLe 3 6 v u) → e u v = 0) ∧
  (∀ u v, -2 ≤ e u v ∧ e u v ≤ 2)

/-- Skew-symmetric exponent table supported on incomparable pairs with entries in `[-1, 1]`. -/
private def IsUnitSkew36 (e : DominoElem 3 6 → DominoElem 3 6 → ℤ) : Prop :=
  (∀ u v, e v u = -e u v) ∧
  (∀ u v, (dominoLe 3 6 u v ∨ dominoLe 3 6 v u) → e u v = 0) ∧
  (∀ u v, -1 ≤ e u v ∧ e u v ≤ 1)

private lemma isUnitSkew36_to_bounded {e : DominoElem 3 6 → DominoElem 3 6 → ℤ}
    (h : IsUnitSkew36 e) : IsBoundedSkew36 e :=
  ⟨h.1, h.2.1, fun u v => by have := h.2.2 u v; omega⟩

private lemma isUnitSkew36_zero : IsUnitSkew36 (fun _ _ => 0) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

private lemma isUnitSkew36_edgeRatioExp (I : LowerIdeal (dominoLe 3 6)) (x : DominoElem 3 6) :
    IsUnitSkew36 (edgeRatioExp (dominoLe 3 6) I x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    unfold edgeRatioExp
    by_cases h : ¬ dominoLe 3 6 u v ∧ ¬ dominoLe 3 6 v u
    · have h' : ¬ dominoLe 3 6 v u ∧ ¬ dominoLe 3 6 u v := ⟨h.2, h.1⟩
      rw [ite_eq_left h, ite_eq_left h']
      have hne : u ≠ v := fun huv => h.1 (huv ▸ (by
        rw [dominoLe36_iff]
        have hall : ∀ a : Fin 10, le36Bool a.1 a.1 = true := by decide
        exact hall (domino36Equiv u)))
      by_cases h1 : u = x ∧ v ∈ I.1
      · have h2 : ¬ (v = x ∧ u ∈ I.1) := fun h2 => hne (h1.1.trans h2.1.symm)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : v = x ∧ u ∈ I.1
        · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
        · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]; ring
    · have h' : ¬ (¬ dominoLe 3 6 v u ∧ ¬ dominoLe 3 6 u v) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      rw [ite_eq_right h, ite_eq_right h']; ring
  · intro u v hcomp
    unfold edgeRatioExp
    rw [ite_eq_right (by tauto)]
  · intro u v
    unfold edgeRatioExp
    split_ifs <;> omega

private lemma isUnitSkew36_neg {e : DominoElem 3 6 → DominoElem 3 6 → ℤ}
    (h : IsUnitSkew36 e) : IsUnitSkew36 (fun u v => -e u v) :=
  ⟨fun u v => by dsimp only; rw [h.1 u v],
   fun u v hc => by dsimp only; rw [h.2.1 u v hc, neg_zero],
   fun u v => by dsimp only; have := h.2.2 u v; omega⟩

private lemma isUnitSkew36_singleRatioExp (a b : DominoElem 3 6) :
    IsUnitSkew36 (singleRatioExp (dominoLe 3 6) a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    unfold singleRatioExp
    by_cases hab : ¬ dominoLe 3 6 a b ∧ ¬ dominoLe 3 6 b a
    · rw [ite_eq_left hab, ite_eq_left hab]
      have hne : a ≠ b := fun h => hab.1 (h ▸ (by
        rw [dominoLe36_iff]
        have hall : ∀ c : Fin 10, le36Bool c.1 c.1 = true := by decide
        exact hall (domino36Equiv a)))
      by_cases h1 : u = a ∧ v = b
      · have h2 : ¬ (v = a ∧ u = b) := fun h2 => hne (h1.1.symm.trans h2.2)
        rw [ite_eq_right h2, ite_eq_left ⟨h1.2, h1.1⟩, ite_eq_left h1]
      · by_cases h2 : u = b ∧ v = a
        · rw [ite_eq_left ⟨h2.2, h2.1⟩, ite_eq_right h1, ite_eq_left h2]; ring
        · rw [ite_eq_right (fun h => h2 ⟨h.2, h.1⟩), ite_eq_right (fun h => h1 ⟨h.2, h.1⟩),
            ite_eq_right h1, ite_eq_right h2]; ring
    · rw [ite_eq_right hab, ite_eq_right hab]; ring
  · intro u v hcomp
    unfold singleRatioExp
    split_ifs with hab h1 h2
    · exfalso; rcases h1 with ⟨rfl, rfl⟩; tauto
    · exfalso; rcases h2 with ⟨rfl, rfl⟩; tauto
    · rfl
    · rfl
  · intro u v
    unfold singleRatioExp
    split_ifs <;> omega

private lemma isBoundedSkew36_add {e₁ e₂ : DominoElem 3 6 → DominoElem 3 6 → ℤ}
    (h₁ : IsUnitSkew36 e₁) (h₂ : IsUnitSkew36 e₂) :
    IsBoundedSkew36 (fun u v => e₁ u v + e₂ u v) :=
  ⟨fun u v => by dsimp only; rw [h₁.1 u v, h₂.1 u v]; ring,
   fun u v hc => by dsimp only; rw [h₁.2.1 u v hc, h₂.2.1 u v hc, add_zero],
   fun u v => by dsimp only; have := h₁.2.2 u v; have := h₂.2.2 u v; omega⟩

private lemma isUnitSkew36_of_isLocalLaurentMult {I : LowerIdeal (dominoLe 3 6)}
    {m : DominoElem 3 6 → DominoElem 3 6 → ℤ} (hm : IsLocalLaurentMult (dominoLe 3 6) I m) :
    IsUnitSkew36 m := by
  rcases hm with rfl | ⟨x, _, rfl⟩ | ⟨a, b, _, _, _, _, rfl⟩
  · exact isUnitSkew36_zero
  · exact isUnitSkew36_neg (isUnitSkew36_edgeRatioExp I x)
  · exact isUnitSkew36_singleRatioExp a b

private lemma encodeExp36Raw_inj {e₁ e₂ : DominoElem 3 6 → DominoElem 3 6 → ℤ}
    (h₁ : IsBoundedSkew36 e₁) (h₂ : IsBoundedSkew36 e₂)
    (heq : encodeExp36Raw e₁ = encodeExp36Raw e₂) : e₁ = e₂ := by
  let d₁ : ℕ → ℕ := fun k =>
    if hk : k < 22 then
      (e₁ (domino36Equiv.symm (pairFin36 ⟨k, hk⟩).1) (domino36Equiv.symm (pairFin36 ⟨k, hk⟩).2) + 2).toNat
    else 0
  let d₂ : ℕ → ℕ := fun k =>
    if hk : k < 22 then
      (e₂ (domino36Equiv.symm (pairFin36 ⟨k, hk⟩).1) (domino36Equiv.symm (pairFin36 ⟨k, hk⟩).2) + 2).toNat
    else 0
  have hd₁ : ∀ k < 22, d₁ k < 8 := fun k hk => by
    dsimp [d₁]; rw [dite_eq_left hk]
    have := h₁.2.2 (domino36Equiv.symm (pairFin36 ⟨k, hk⟩).1) (domino36Equiv.symm (pairFin36 ⟨k, hk⟩).2)
    omega
  have hd₂ : ∀ k < 22, d₂ k < 8 := fun k hk => by
    dsimp [d₂]; rw [dite_eq_left hk]
    have := h₂.2.2 (domino36Equiv.symm (pairFin36 ⟨k, hk⟩).1) (domino36Equiv.symm (pairFin36 ⟨k, hk⟩).2)
    omega
  have hsum : ∑ k ∈ Finset.range 22, d₁ k * 8 ^ k = ∑ k ∈ Finset.range 22, d₂ k * 8 ^ k := by
    have hfin : ∀ (e : DominoElem 3 6 → DominoElem 3 6 → ℤ) (d : ℕ → ℕ),
        (∀ k (hk : k < 22), d k =
          (e (domino36Equiv.symm (pairFin36 ⟨k, hk⟩).1)
            (domino36Equiv.symm (pairFin36 ⟨k, hk⟩).2) + 2).toNat) →
        ∑ k ∈ Finset.range 22, d k * 8 ^ k = encodeExp36Raw e := by
      intro e d hd
      unfold encodeExp36Raw
      rw [← sum_fin_eq_sum_range 22 (fun k => d k * 8 ^ k)]
      refine Finset.sum_congr rfl fun k _ => by rw [hd k.1 k.2]
    rw [hfin e₁ d₁ (fun k hk => by dsimp [d₁]; rw [dite_eq_left hk]),
      hfin e₂ d₂ (fun k hk => by dsimp [d₂]; rw [dite_eq_left hk])]
    exact heq
  have hall := base8_inj hd₁ hd₂ hsum
  funext u v
  by_cases hcomp : dominoLe 3 6 u v ∨ dominoLe 3 6 v u
  · rw [h₁.2.1 u v hcomp, h₂.2.1 u v hcomp]
  · have hinc : incomp36Bool (domino36Equiv u).1 (domino36Equiv v).1 = true :=
      (incomp36_iff u v).mp ⟨fun h => hcomp (Or.inl h), fun h => hcomp (Or.inr h)⟩
    obtain ⟨k, hpair⟩ := incomp36_mem_pairFin36 (domino36Equiv u) (domino36Equiv v) hinc
    have hk :
        (e₁ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat =
          (e₂ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat := by
      have h' := hall k.1 k.2
      simp only [d₁, d₂, k.2, ↓reduceDIte] at h'
      exact h'
    have hb₁ := h₁.2.2 (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2)
    have hb₂ := h₂.2.2 (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2)
    have hval :
        e₁ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) =
          e₂ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) := by omega
    rcases hpair with hp | hp
    · rw [hp] at hval; simpa using hval
    · rw [hp] at hval
      simp only [Equiv.symm_apply_apply] at hval
      have h1s := h₁.1 v u
      have h2s := h₂.1 v u
      omega

private lemma encodeMonom36_inj
    {μ₁ μ₂ : Option (DominoElem 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ)}
    (h₁ : IsBoundedSkew36 μ₁.2) (h₂ : IsBoundedSkew36 μ₂.2)
    (heq : encodeMonom36 μ₁ = encodeMonom36 μ₂) : μ₁ = μ₂ := by
  unfold encodeMonom36 monomKey36 at heq
  have ht1 : (match μ₁.1 with | some x => (domino36Equiv x).1 | none => 10) < 16 := by
    cases μ₁.1 with | none => dsimp only; omega | some x => dsimp only; have := (domino36Equiv x).2; omega
  have ht2 : (match μ₂.1 with | some x => (domino36Equiv x).1 | none => 10) < 16 := by
    cases μ₂.1 with | none => dsimp only; omega | some x => dsimp only; have := (domino36Equiv x).2; omega
  have hrm : encodeExp36Raw μ₁.2 = encodeExp36Raw μ₂.2 := by omega
  have hvt :
      (match μ₁.1 with | some x => (domino36Equiv x).1 | none => 10) =
        (match μ₂.1 with | some x => (domino36Equiv x).1 | none => 10) := by omega
  have he2 : μ₁.2 = μ₂.2 := encodeExp36Raw_inj h₁ h₂ hrm
  have he1 : μ₁.1 = μ₂.1 := by
    cases h1' : μ₁.1 with
    | none =>
      cases h2' : μ₂.1 with
      | none => rfl
      | some y => rw [h1', h2'] at hvt; dsimp only at hvt; have := (domino36Equiv y).2; omega
    | some x =>
      cases h2' : μ₂.1 with
      | none => rw [h1', h2'] at hvt; dsimp only at hvt; have := (domino36Equiv x).2; omega
      | some y =>
        rw [h1', h2'] at hvt; dsimp only at hvt
        exact congrArg some (domino36Equiv.injective (Fin.ext hvt))
  exact Prod.ext he1 he2

private lemma encodeExp36Raw_zero : encodeExp36Raw (fun _ _ => 0) = zeroCode36 := by
  rw [zeroCode36_eq_sum]
  unfold encodeExp36Raw
  refine Finset.sum_congr rfl fun k _ => by simp

private lemma encodeExp36Raw_neg {e : DominoElem 3 6 → DominoElem 3 6 → ℤ}
    (he : IsUnitSkew36 e) :
    encodeExp36Raw (fun u v => -e u v) = negCode36 (encodeExp36Raw e) := by
  unfold negCode36
  have h2z : 42163986454193260836 = 2 * zeroCode36 := rfl
  rw [h2z]
  apply Nat.eq_sub_of_add_eq
  unfold encodeExp36Raw
  rw [← Finset.sum_add_distrib, zeroCode36_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hb := he.2.2 (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2)
  have hdig : (-e (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat +
      (e (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat = 4 := by
    omega
  calc
    (-e (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat * 8 ^ k.1 +
        (e (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat * 8 ^ k.1
        = ((-e (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat +
            (e (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat) * 8 ^ k.1 := by
          ring
    _ = 4 * 8 ^ k.1 := by rw [hdig]
    _ = 2 * (2 * 8 ^ k.1) := by ring

private lemma encodeExp36Raw_add {e₁ e₂ : DominoElem 3 6 → DominoElem 3 6 → ℤ}
    (h₁ : IsUnitSkew36 e₁) (h₂ : IsUnitSkew36 e₂) :
    encodeExp36Raw (fun u v => e₁ u v + e₂ u v) =
      addCode36 (encodeExp36Raw e₁) (encodeExp36Raw e₂) := by
  unfold addCode36
  apply Nat.eq_sub_of_add_eq
  unfold encodeExp36Raw
  rw [zeroCode36_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hb₁ := h₁.2.2 (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2)
  have hb₂ := h₂.2.2 (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2)
  have hdig :
      (e₁ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) +
        e₂ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat + 2 =
      (e₁ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat +
      (e₂ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat := by
    omega
  calc
    (e₁ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) +
      e₂ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat * 8 ^ k.1 +
      2 * 8 ^ k.1
        = ((e₁ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) +
            e₂ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat + 2) *
            8 ^ k.1 := by ring
    _ = ((e₁ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat +
          (e₂ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat) *
          8 ^ k.1 := by rw [hdig]
    _ = (e₁ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat * 8 ^ k.1 +
          (e₂ (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat * 8 ^ k.1 := by
          ring

private lemma encodeExp36Raw_singleRatioExp (a b : DominoElem 3 6) :
    encodeExp36Raw (singleRatioExp (dominoLe 3 6) a b) =
      singleCode36 (domino36Equiv a).1 (domino36Equiv b).1 := by
  obtain ⟨fa, rfl⟩ := domino36Equiv.symm.surjective a
  obtain ⟨fb, rfl⟩ := domino36Equiv.symm.surjective b
  simp only [Equiv.apply_symm_apply]
  by_cases hinc : incomp36Bool fa.1 fb.1 = true
  · have hincP : ¬ dominoLe 3 6 (domino36Equiv.symm fa) (domino36Equiv.symm fb) ∧
        ¬ dominoLe 3 6 (domino36Equiv.symm fb) (domino36Equiv.symm fa) := by
      rw [incomp36_iff]; simpa using hinc
    obtain ⟨j, hj | hj⟩ := incomp36_mem_pairFin36 fa fb hinc
    · have hfa : fa.1 = (incompPair36 j.1).1 := (congrArg (fun p => p.1.1) hj).symm
      have hfb : fb.1 = (incompPair36 j.1).2 := (congrArg (fun p => p.2.1) hj).symm
      rw [hfa, hfb, singleCode36_eq_pos j, zeroCode36_eq_sum, pow8_eq_eight_pow j]
      have hterm : ∀ k : Fin 22,
          (singleRatioExp (dominoLe 3 6) (domino36Equiv.symm fa) (domino36Equiv.symm fb)
            (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat * 8 ^ k.1 =
          2 * 8 ^ k.1 + (if k = j then 8 ^ k.1 else 0) := by
        intro k
        unfold singleRatioExp
        rw [ite_eq_left hincP]
        simp only [Equiv.apply_eq_iff_eq]
        by_cases hkj : k = j
        · subst hkj
          have h1 : (pairFin36 k).1 = fa ∧ (pairFin36 k).2 = fb := Prod.ext_iff.mp hj
          rw [ite_eq_left h1, ite_eq_left (rfl : k = k)]
          change 3 * 8 ^ k.1 = 2 * 8 ^ k.1 + 8 ^ k.1
          ring
        · have h1 : ¬ ((pairFin36 k).1 = fa ∧ (pairFin36 k).2 = fb) := fun h =>
            hkj (pairFin36_inj k j ((Prod.ext h.1 h.2).trans hj.symm))
          have h2 : ¬ ((pairFin36 k).1 = fb ∧ (pairFin36 k).2 = fa) := fun h => by
            have hlt1 := pairFin36_lt k
            have hlt2 := pairFin36_lt j
            have e1 : (pairFin36 j).1.1 = fa.1 := congrArg (fun p => p.1.1) hj
            have e2 : (pairFin36 j).2.1 = fb.1 := congrArg (fun p => p.2.1) hj
            have e3 : (pairFin36 k).1.1 = fb.1 := congrArg Fin.val h.1
            have e4 : (pairFin36 k).2.1 = fa.1 := congrArg Fin.val h.2
            omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hkj]
          change 2 * 8 ^ k.1 = 2 * 8 ^ k.1 + 0
          ring
      unfold encodeExp36Raw
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    · have hfa : fa.1 = (incompPair36 j.1).2 := (congrArg (fun p => p.2.1) hj).symm
      have hfb : fb.1 = (incompPair36 j.1).1 := (congrArg (fun p => p.1.1) hj).symm
      rw [hfa, hfb, singleCode36_eq_neg j, pow8_eq_eight_pow j]
      apply Nat.eq_sub_of_add_eq
      rw [zeroCode36_eq_sum]
      have hterm : ∀ k : Fin 22,
          (singleRatioExp (dominoLe 3 6) (domino36Equiv.symm fa) (domino36Equiv.symm fb)
            (domino36Equiv.symm (pairFin36 k).1) (domino36Equiv.symm (pairFin36 k).2) + 2).toNat * 8 ^ k.1 +
          (if k = j then 8 ^ k.1 else 0) =
          2 * 8 ^ k.1 := by
        intro k
        unfold singleRatioExp
        rw [ite_eq_left hincP]
        simp only [Equiv.apply_eq_iff_eq]
        by_cases hkj : k = j
        · subst hkj
          have h2 : (pairFin36 k).1 = fb ∧ (pairFin36 k).2 = fa := Prod.ext_iff.mp hj
          have h1 : ¬ ((pairFin36 k).1 = fa ∧ (pairFin36 k).2 = fb) := fun h => by
            have hlt := pairFin36_lt k
            have e1 := congrArg Fin.val (h.1.trans h2.2.symm)
            omega
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (rfl : k = k)]
          change 1 * 8 ^ k.1 + 8 ^ k.1 = 2 * 8 ^ k.1
          ring
        · have h1 : ¬ ((pairFin36 k).1 = fa ∧ (pairFin36 k).2 = fb) := fun h => by
            have hlt1 := pairFin36_lt k
            have hlt2 := pairFin36_lt j
            have e1 : (pairFin36 j).1.1 = fb.1 := congrArg (fun p => p.1.1) hj
            have e2 : (pairFin36 j).2.1 = fa.1 := congrArg (fun p => p.2.1) hj
            have e3 : (pairFin36 k).1.1 = fa.1 := congrArg Fin.val h.1
            have e4 : (pairFin36 k).2.1 = fb.1 := congrArg Fin.val h.2
            omega
          have h2 : ¬ ((pairFin36 k).1 = fb ∧ (pairFin36 k).2 = fa) := fun h =>
            hkj (pairFin36_inj k j ((Prod.ext h.1 h.2).trans hj.symm))
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hkj]
          change 2 * 8 ^ k.1 + 0 = 2 * 8 ^ k.1
          ring
      have hadd : (∑ k : Fin 22, if k = j then 8 ^ k.1 else 0) = 8 ^ j.1 := by
        rw [Finset.sum_ite_eq']; simp
      unfold encodeExp36Raw
      rw [← hadd, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => hterm k)
  · have hincF : incomp36Bool fa.1 fb.1 = false := Bool.eq_false_iff.mpr hinc
    have hincNP : ¬ (¬ dominoLe 3 6 (domino36Equiv.symm fa) (domino36Equiv.symm fb) ∧
        ¬ dominoLe 3 6 (domino36Equiv.symm fb) (domino36Equiv.symm fa)) := fun h =>
      hinc (by simpa using (incomp36_iff (domino36Equiv.symm fa) (domino36Equiv.symm fb)).mp h)
    rw [singleCode36_of_not_incomp fa fb hincF, zeroCode36_eq_sum]
    unfold encodeExp36Raw
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold singleRatioExp
    rw [ite_eq_right hincNP]
    change 2 * 8 ^ k.1 = 2 * 8 ^ k.1
    rfl

private lemma encodeExp36Raw_edgeRatioExp_sum (I : LowerIdeal (dominoLe 3 6)) (k : Fin 10) :
    encodeExp36Raw (edgeRatioExp (dominoLe 3 6) I (domino36Equiv.symm k)) +
      (∑ j : Fin 22, if (incompPair36 j.1).2 = k.1 then (if hasBit (idealMask36 I) (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
    zeroCode36 +
      (∑ j : Fin 22, if (incompPair36 j.1).1 = k.1 then (if hasBit (idealMask36 I) (incompPair36 j.1).2 then pow8 j.1 else 0) else 0) := by
  have hpoint : ∀ j : Fin 22,
      (edgeRatioExp (dominoLe 3 6) I (domino36Equiv.symm k)
        (domino36Equiv.symm (pairFin36 j).1) (domino36Equiv.symm (pairFin36 j).2) + 2).toNat * 8 ^ j.1 +
      (if (incompPair36 j.1).2 = k.1 then (if hasBit (idealMask36 I) (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      2 * 8 ^ j.1 +
      (if (incompPair36 j.1).1 = k.1 then (if hasBit (idealMask36 I) (incompPair36 j.1).2 then pow8 j.1 else 0) else 0) := by
    intro j
    rw [pow8_eq_eight_pow j]
    unfold edgeRatioExp
    have hinc : ¬ dominoLe 3 6 (domino36Equiv.symm (pairFin36 j).1) (domino36Equiv.symm (pairFin36 j).2) ∧
        ¬ dominoLe 3 6 (domino36Equiv.symm (pairFin36 j).2) (domino36Equiv.symm (pairFin36 j).1) := by
      rw [incomp36_iff]; simpa using pairFin36_incomp j
    rw [ite_eq_left hinc]
    simp only [Equiv.apply_eq_iff_eq, ← hasBit_idealMask36]
    have hp1 : (pairFin36 j).1.1 = (incompPair36 j.1).1 := rfl
    have hp2 : (pairFin36 j).2.1 = (incompPair36 j.1).2 := rfl
    have hlt : (incompPair36 j.1).1 < (incompPair36 j.1).2 := pairFin36_lt j
    have h1eq : (pairFin36 j).1 = k ↔ (incompPair36 j.1).1 = k.1 := by rw [← hp1, Fin.ext_iff]
    have h2eq : (pairFin36 j).2 = k ↔ (incompPair36 j.1).2 = k.1 := by rw [← hp2, Fin.ext_iff]
    by_cases hk1 : (incompPair36 j.1).1 = k.1
    · have hk2 : (incompPair36 j.1).2 ≠ k.1 := by omega
      rw [ite_eq_right hk2, ite_eq_left hk1]
      by_cases hb2 : hasBit (idealMask36 I) (incompPair36 j.1).2 = true
      · rw [ite_eq_left ⟨h1eq.mpr hk1, by rw [hp2]; exact hb2⟩, ite_eq_left hb2]
        change 3 * 8 ^ j.1 + 0 = 2 * 8 ^ j.1 + 8 ^ j.1
        ring
      · rw [ite_eq_right (fun h => hb2 (by rw [← hp2]; exact h.2)),
          ite_eq_right (fun h => hk2 (h2eq.mp h.1)), ite_eq_right hb2]
        change 2 * 8 ^ j.1 + 0 = 2 * 8 ^ j.1 + 0
        rfl
    · rw [ite_eq_right hk1]
      by_cases hk2 : (incompPair36 j.1).2 = k.1
      · rw [ite_eq_left hk2]
        by_cases hb1 : hasBit (idealMask36 I) (incompPair36 j.1).1 = true
        · rw [ite_eq_right (fun h => hk1 (h1eq.mp h.1)),
            ite_eq_left ⟨h2eq.mpr hk2, by rw [hp1]; exact hb1⟩, ite_eq_left hb1]
          change 1 * 8 ^ j.1 + 8 ^ j.1 = 2 * 8 ^ j.1 + 0
          ring
        · rw [ite_eq_right (fun h => hk1 (h1eq.mp h.1)),
            ite_eq_right (fun h => hb1 (by rw [← hp1]; exact h.2)), ite_eq_right hb1]
          change 2 * 8 ^ j.1 + 0 = 2 * 8 ^ j.1 + 0
          rfl
      · rw [ite_eq_right hk2, ite_eq_right (fun h => hk1 (h1eq.mp h.1)),
          ite_eq_right (fun h => hk2 (h2eq.mp h.1))]
        change 2 * 8 ^ j.1 + 0 = 2 * 8 ^ j.1 + 0
        rfl
  unfold encodeExp36Raw
  rw [zeroCode36_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hpoint j

private lemma edgeSum36_eq_0 (E M : Nat)
    (hsum : E + (∑ j : Fin 22, if (incompPair36 j.1).2 = 0 then (if hasBit M (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      zeroCode36 + (∑ j : Fin 22, if (incompPair36 j.1).1 = 0 then (if hasBit M (incompPair36 j.1).2 then pow8 j.1 else 0) else 0)) :
    E = edgeCode36 M 0 := by
  unfold edgeCode36; apply Nat.eq_sub_of_add_eq
  rw [sum_fin22, sum_fin22] at hsum; simp [incompPair36, pow8] at hsum
  rw [Nat.add_zero]; exact hsum

private lemma edgeSum36_eq_1 (E M : Nat)
    (hsum : E + (∑ j : Fin 22, if (incompPair36 j.1).2 = 1 then (if hasBit M (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      zeroCode36 + (∑ j : Fin 22, if (incompPair36 j.1).1 = 1 then (if hasBit M (incompPair36 j.1).2 then pow8 j.1 else 0) else 0)) :
    E = edgeCode36 M 1 := by
  unfold edgeCode36; apply Nat.eq_sub_of_add_eq
  rw [sum_fin22, sum_fin22] at hsum; simp [incompPair36, pow8] at hsum
  rw [Nat.add_zero]; exact hsum

private lemma edgeSum36_eq_2 (E M : Nat)
    (hsum : E + (∑ j : Fin 22, if (incompPair36 j.1).2 = 2 then (if hasBit M (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      zeroCode36 + (∑ j : Fin 22, if (incompPair36 j.1).1 = 2 then (if hasBit M (incompPair36 j.1).2 then pow8 j.1 else 0) else 0)) :
    E = edgeCode36 M 2 := by
  unfold edgeCode36; apply Nat.eq_sub_of_add_eq
  rw [sum_fin22, sum_fin22] at hsum; simp [incompPair36, pow8] at hsum
  exact hsum

private lemma edgeSum36_eq_3 (E M : Nat)
    (hsum : E + (∑ j : Fin 22, if (incompPair36 j.1).2 = 3 then (if hasBit M (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      zeroCode36 + (∑ j : Fin 22, if (incompPair36 j.1).1 = 3 then (if hasBit M (incompPair36 j.1).2 then pow8 j.1 else 0) else 0)) :
    E = edgeCode36 M 3 := by
  unfold edgeCode36; apply Nat.eq_sub_of_add_eq
  rw [sum_fin22, sum_fin22] at hsum; simp [incompPair36, pow8] at hsum
  exact hsum

private lemma edgeSum36_eq_4 (E M : Nat)
    (hsum : E + (∑ j : Fin 22, if (incompPair36 j.1).2 = 4 then (if hasBit M (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      zeroCode36 + (∑ j : Fin 22, if (incompPair36 j.1).1 = 4 then (if hasBit M (incompPair36 j.1).2 then pow8 j.1 else 0) else 0)) :
    E = edgeCode36 M 4 := by
  unfold edgeCode36; apply Nat.eq_sub_of_add_eq
  rw [sum_fin22, sum_fin22] at hsum; simp [incompPair36, pow8] at hsum
  exact hsum

private lemma edgeSum36_eq_5 (E M : Nat)
    (hsum : E + (∑ j : Fin 22, if (incompPair36 j.1).2 = 5 then (if hasBit M (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      zeroCode36 + (∑ j : Fin 22, if (incompPair36 j.1).1 = 5 then (if hasBit M (incompPair36 j.1).2 then pow8 j.1 else 0) else 0)) :
    E = edgeCode36 M 5 := by
  unfold edgeCode36; apply Nat.eq_sub_of_add_eq
  rw [sum_fin22, sum_fin22] at hsum; simp [incompPair36, pow8] at hsum
  exact hsum

private lemma edgeSum36_eq_6 (E M : Nat)
    (hsum : E + (∑ j : Fin 22, if (incompPair36 j.1).2 = 6 then (if hasBit M (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      zeroCode36 + (∑ j : Fin 22, if (incompPair36 j.1).1 = 6 then (if hasBit M (incompPair36 j.1).2 then pow8 j.1 else 0) else 0)) :
    E = edgeCode36 M 6 := by
  unfold edgeCode36; apply Nat.eq_sub_of_add_eq
  rw [sum_fin22, sum_fin22] at hsum; simp [incompPair36, pow8] at hsum
  exact hsum

private lemma edgeSum36_eq_7 (E M : Nat)
    (hsum : E + (∑ j : Fin 22, if (incompPair36 j.1).2 = 7 then (if hasBit M (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      zeroCode36 + (∑ j : Fin 22, if (incompPair36 j.1).1 = 7 then (if hasBit M (incompPair36 j.1).2 then pow8 j.1 else 0) else 0)) :
    E = edgeCode36 M 7 := by
  unfold edgeCode36; apply Nat.eq_sub_of_add_eq
  rw [sum_fin22, sum_fin22] at hsum; simp [incompPair36, pow8] at hsum
  exact hsum

private lemma edgeSum36_eq_8 (E M : Nat)
    (hsum : E + (∑ j : Fin 22, if (incompPair36 j.1).2 = 8 then (if hasBit M (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      zeroCode36 + (∑ j : Fin 22, if (incompPair36 j.1).1 = 8 then (if hasBit M (incompPair36 j.1).2 then pow8 j.1 else 0) else 0)) :
    E = edgeCode36 M 8 := by
  unfold edgeCode36; apply Nat.eq_sub_of_add_eq
  rw [sum_fin22, sum_fin22] at hsum; simp [incompPair36, pow8] at hsum
  rw [Nat.add_zero]; exact hsum

private lemma edgeSum36_eq_9 (E M : Nat)
    (hsum : E + (∑ j : Fin 22, if (incompPair36 j.1).2 = 9 then (if hasBit M (incompPair36 j.1).1 then pow8 j.1 else 0) else 0) =
      zeroCode36 + (∑ j : Fin 22, if (incompPair36 j.1).1 = 9 then (if hasBit M (incompPair36 j.1).2 then pow8 j.1 else 0) else 0)) :
    E = edgeCode36 M 9 := by
  unfold edgeCode36; apply Nat.eq_sub_of_add_eq
  rw [sum_fin22, sum_fin22] at hsum; simp [incompPair36, pow8] at hsum
  rw [Nat.add_zero]; exact hsum

private lemma encodeExp36Raw_edgeRatioExp (I : LowerIdeal (dominoLe 3 6)) (x : DominoElem 3 6) :
    encodeExp36Raw (edgeRatioExp (dominoLe 3 6) I x) =
      edgeCode36 (idealMask36 I) (domino36Equiv x).1 := by
  obtain ⟨k, rfl⟩ := domino36Equiv.symm.surjective x
  simp only [Equiv.apply_symm_apply]
  have hsum := encodeExp36Raw_edgeRatioExp_sum I k
  generalize encodeExp36Raw (edgeRatioExp (dominoLe 3 6) I (domino36Equiv.symm k)) = E at hsum ⊢
  generalize idealMask36 I = M at hsum ⊢
  rcases k with ⟨k, hk⟩
  dsimp only at hsum ⊢
  match k, hk, hsum with
  | 0, _, hsum => exact edgeSum36_eq_0 E M hsum
  | 1, _, hsum => exact edgeSum36_eq_1 E M hsum
  | 2, _, hsum => exact edgeSum36_eq_2 E M hsum
  | 3, _, hsum => exact edgeSum36_eq_3 E M hsum
  | 4, _, hsum => exact edgeSum36_eq_4 E M hsum
  | 5, _, hsum => exact edgeSum36_eq_5 E M hsum
  | 6, _, hsum => exact edgeSum36_eq_6 E M hsum
  | 7, _, hsum => exact edgeSum36_eq_7 E M hsum
  | 8, _, hsum => exact edgeSum36_eq_8 E M hsum
  | 9, _, hsum => exact edgeSum36_eq_9 E M hsum
  | _ + 10, hk, _ => omega

private lemma mem_list10_iff (x : Nat) : x ∈ list10 ↔ x < 10 := by
  simp only [list10, List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma mem_multsOfIdeal36_of_isLocalLaurentMult
    {I : LowerIdeal (dominoLe 3 6)} {m : DominoElem 3 6 → DominoElem 3 6 → ℤ}
    (hm : IsLocalLaurentMult (dominoLe 3 6) I m) :
    encodeExp36Raw m ∈ multsOfIdeal36 (idealMask36 I) := by
  rw [multsOfIdeal36, mem_dedupNat]
  unfold rawMultsOfIdeal36
  rcases hm with rfl | ⟨x, hx, rfl⟩ | ⟨a, b, ha, hb, h1, h2, rfl⟩
  · rw [encodeExp36Raw_zero]; exact List.mem_cons_self
  · right
    refine List.mem_append_left _ ?_
    rw [List.mem_filterMap]
    refine ⟨(domino36Equiv x).1, (mem_list10_iff _).mpr (domino36Equiv x).2, ?_⟩
    have hma : (isMax36 (idealMask36 I) (domino36Equiv x).1 ||
        isAdd36 (idealMask36 I) (domino36Equiv x).1) = true := by
      simp only [Bool.or_eq_true]
      rcases hx with hmax | hadd
      · left; exact (isMax36_iff I (domino36Equiv x)).mpr (by simpa using hmax)
      · right; exact (isAdd36_iff I (domino36Equiv x)).mpr (by simpa using hadd)
    rw [ite_eq_left hma, encodeExp36Raw_neg (isUnitSkew36_edgeRatioExp I x),
      encodeExp36Raw_edgeRatioExp I x]
  · right
    refine List.mem_append_right _ ?_
    rw [List.mem_flatMap]
    refine ⟨(domino36Equiv a).1, (mem_list10_iff _).mpr (domino36Equiv a).2, ?_⟩
    have ha' : (hasBit (idealMask36 I) (domino36Equiv a).1 ||
        isAdd36 (idealMask36 I) (domino36Equiv a).1) = true := by
      simp only [Bool.or_eq_true]
      rcases ha with haI | haA
      · left; exact (hasBit_idealMask36 I (domino36Equiv a)).mpr (by simpa using haI)
      · right; exact (isAdd36_iff I (domino36Equiv a)).mpr (by simpa using haA)
    have hb' : (hasBit (idealMask36 I) (domino36Equiv b).1 ||
        isAdd36 (idealMask36 I) (domino36Equiv b).1) = true := by
      simp only [Bool.or_eq_true]
      rcases hb with hbI | hbA
      · left; exact (hasBit_idealMask36 I (domino36Equiv b)).mpr (by simpa using hbI)
      · right; exact (isAdd36_iff I (domino36Equiv b)).mpr (by simpa using hbA)
    have hinc : incomp36Bool (domino36Equiv a).1 (domino36Equiv b).1 = true :=
      (incomp36_iff a b).mp ⟨h1, h2⟩
    rw [ite_eq_left ha', List.mem_filterMap]
    refine ⟨(domino36Equiv b).1, (mem_list10_iff _).mpr (domino36Equiv b).2, ?_⟩
    rw [ite_eq_left (by simp [hb', hinc]), encodeExp36Raw_singleRatioExp a b]

private lemma exists_mult_of_mem_multsOfIdeal36 {mask mc : Nat}
    (hm : isIdealMask36 mask = true) (hmc : mc ∈ multsOfIdeal36 mask) :
    ∃ m : DominoElem 3 6 → DominoElem 3 6 → ℤ,
      IsLocalLaurentMult (dominoLe 3 6) (idealOfMask36 mask hm) m ∧
      encodeExp36Raw m = mc := by
  let I := idealOfMask36 mask hm
  have hI : idealMask36 I = mask := idealMask36_idealOfMask36 mask hm
  rw [multsOfIdeal36, mem_dedupNat] at hmc
  unfold rawMultsOfIdeal36 at hmc
  rcases List.mem_cons.mp hmc with rfl | htail
  · exact ⟨fun _ _ => 0, Or.inl rfl, encodeExp36Raw_zero⟩
  · rcases List.mem_append.mp htail with hneg | hsing
    · rw [List.mem_filterMap] at hneg
      obtain ⟨x, hx10, hfx⟩ := hneg
      have hxlt : x < 10 := (mem_list10_iff x).mp hx10
      by_cases hma : (isMax36 mask x || isAdd36 mask x) = true
      · rw [ite_eq_left hma] at hfx
        simp only [Option.some.injEq] at hfx
        subst hfx
        let ex := domino36Equiv.symm ⟨x, hxlt⟩
        have hma' : IsIdealMax I ex ∨ IsAddable I ex := by
          simp only [Bool.or_eq_true] at hma
          rw [← hI] at hma
          rcases hma with h1 | h2
          · exact Or.inl ((isMax36_iff I ⟨x, hxlt⟩).mp h1)
          · exact Or.inr ((isAdd36_iff I ⟨x, hxlt⟩).mp h2)
        refine ⟨fun u v => -edgeRatioExp (dominoLe 3 6) I ex u v,
          Or.inr (Or.inl ⟨ex, hma', rfl⟩), ?_⟩
        rw [encodeExp36Raw_neg (isUnitSkew36_edgeRatioExp I ex),
          encodeExp36Raw_edgeRatioExp I ex, hI]
        simp [ex]
      · rw [ite_eq_right hma] at hfx; exact absurd hfx (by simp)
    · rw [List.mem_flatMap] at hsing
      obtain ⟨a, ha10, hfa⟩ := hsing
      have halt : a < 10 := (mem_list10_iff a).mp ha10
      by_cases haok : (hasBit mask a || isAdd36 mask a) = true
      · rw [ite_eq_left haok] at hfa
        rw [List.mem_filterMap] at hfa
        obtain ⟨b, hb10, hfb⟩ := hfa
        have hblt : b < 10 := (mem_list10_iff b).mp hb10
        by_cases hbok : ((hasBit mask b || isAdd36 mask b) && incomp36Bool a b) = true
        · rw [ite_eq_left hbok] at hfb
          simp only [Option.some.injEq] at hfb
          subst hfb
          let ea := domino36Equiv.symm ⟨a, halt⟩
          let eb := domino36Equiv.symm ⟨b, hblt⟩
          simp only [Bool.and_eq_true, Bool.or_eq_true] at haok hbok
          rw [← hI] at haok hbok
          have ha' : ea ∈ I.1 ∨ IsAddable I ea := by
            rcases haok with h1 | h2
            · exact Or.inl ((hasBit_idealMask36 I ⟨a, halt⟩).mp h1)
            · exact Or.inr ((isAdd36_iff I ⟨a, halt⟩).mp h2)
          have hb' : eb ∈ I.1 ∨ IsAddable I eb := by
            rcases hbok.1 with h1 | h2
            · exact Or.inl ((hasBit_idealMask36 I ⟨b, hblt⟩).mp h1)
            · exact Or.inr ((isAdd36_iff I ⟨b, hblt⟩).mp h2)
          have hinc : ¬ dominoLe 3 6 ea eb ∧ ¬ dominoLe 3 6 eb ea := by
            rw [incomp36_iff]; simpa [ea, eb] using hbok.2
          refine ⟨singleRatioExp (dominoLe 3 6) ea eb,
            Or.inr (Or.inr ⟨ea, eb, ha', hb', hinc.1, hinc.2, rfl⟩), ?_⟩
          rw [encodeExp36Raw_singleRatioExp ea eb]
          simp [ea, eb]
        · rw [ite_eq_right hbok] at hfb; exact absurd hfb (by simp)
      · rw [ite_eq_right haok] at hfa; exact absurd hfa (by simp)

private lemma exists_mult_of_validWit {mask : Nat} (hm : isIdealMask36 mask = true)
    (wWit : MultWit) (hw : isValidWit mask wWit = true) :
    ∃ m : DominoElem 3 6 → DominoElem 3 6 → ℤ,
      IsLocalLaurentMult (dominoLe 3 6) (idealOfMask36 mask hm) m ∧
      encodeExp36Raw m = witCode mask wWit := by
  let I := idealOfMask36 mask hm
  have hI : idealMask36 I = mask := idealMask36_idealOfMask36 mask hm
  cases wWit with
  | zero =>
    exact ⟨fun _ _ => 0, Or.inl rfl, encodeExp36Raw_zero⟩
  | negEdge x =>
    unfold isValidWit at hw; dsimp only at hw
    by_cases hxlt : x < 10
    · rw [ite_eq_left hxlt] at hw
      let ex := domino36Equiv.symm ⟨x, hxlt⟩
      simp only [Bool.or_eq_true] at hw
      rw [← hI] at hw
      have hma : IsIdealMax I ex ∨ IsAddable I ex := by
        rcases hw with h1 | h2
        · exact Or.inl ((isMax36_iff I ⟨x, hxlt⟩).mp h1)
        · exact Or.inr ((isAdd36_iff I ⟨x, hxlt⟩).mp h2)
      refine ⟨fun u v => -edgeRatioExp (dominoLe 3 6) I ex u v,
        Or.inr (Or.inl ⟨ex, hma, rfl⟩), ?_⟩
      rw [encodeExp36Raw_neg (isUnitSkew36_edgeRatioExp I ex),
        encodeExp36Raw_edgeRatioExp I ex, hI]
      simp [ex, witCode]
    · rw [ite_eq_right hxlt] at hw; exact absurd hw (by simp)
  | single a b =>
    unfold isValidWit at hw; dsimp only at hw
    by_cases halt : a < 10
    · rw [ite_eq_left halt] at hw
      by_cases hblt : b < 10
      · rw [ite_eq_left hblt] at hw
        let ea := domino36Equiv.symm ⟨a, halt⟩
        let eb := domino36Equiv.symm ⟨b, hblt⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hw
        rw [← hI] at hw
        have ha' : ea ∈ I.1 ∨ IsAddable I ea := by
          rcases hw.1.1 with h1 | h2
          · exact Or.inl ((hasBit_idealMask36 I ⟨a, halt⟩).mp h1)
          · exact Or.inr ((isAdd36_iff I ⟨a, halt⟩).mp h2)
        have hb' : eb ∈ I.1 ∨ IsAddable I eb := by
          rcases hw.1.2 with h1 | h2
          · exact Or.inl ((hasBit_idealMask36 I ⟨b, hblt⟩).mp h1)
          · exact Or.inr ((isAdd36_iff I ⟨b, hblt⟩).mp h2)
        have hinc : ¬ dominoLe 3 6 ea eb ∧ ¬ dominoLe 3 6 eb ea := by
          rw [incomp36_iff]; simpa [ea, eb] using hw.2
        refine ⟨singleRatioExp (dominoLe 3 6) ea eb,
          Or.inr (Or.inr ⟨ea, eb, ha', hb', hinc.1, hinc.2, rfl⟩), ?_⟩
        rw [encodeExp36Raw_singleRatioExp ea eb]
        simp [ea, eb, witCode]
      · rw [ite_eq_right hblt] at hw; exact absurd hw (by simp)
    · rw [ite_eq_right halt] at hw; exact absurd hw (by simp)

/-- Everywhere strictly positive integer Gordan dual functional on `L(3, 6)`. -/
private def gordanU36 (μ : Option (DominoElem 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ)) : ℤ :=
  uLookup uTree36 (encodeMonom36 μ)

private lemma card_dominoElem_3x6 : Fintype.card (DominoElem 3 6) = 10 := by
  exact (Fintype.card_congr domino36Equiv).trans (Fintype.card_fin 10)

private lemma localLaurentRowEval_gordanU36_eq_zero
    (I : LowerIdeal (dominoLe 3 6)) (m : DominoElem 3 6 → DominoElem 3 6 → ℤ)
    (hm : IsLocalLaurentMult (dominoLe 3 6) I m) :
    localLaurentRowEval (dominoLe 3 6) I m gordanU36 = 0 ∧
    (∀ μ, localLaurentCoeff (dominoLe 3 6) I m μ ≠ 0 →
      encodeMonom36 μ ∈ treeKeys uTree36) := by
  have hm_unit : IsUnitSkew36 m := isUnitSkew36_of_isLocalLaurentMult hm
  have hmask_mem : idealMask36 I ∈ idealMasks36 :=
    isIdealMask36_mem_list (isIdealMask36_idealMask36 I)
  have hmc_mem : encodeExp36Raw m ∈ multsOfIdeal36 (idealMask36 I) :=
    mem_multsOfIdeal36_of_isLocalLaurentMult hm
  have hcheck_ideal : checkIdeal36 uTree36 (idealMask36 I) = true :=
    all_ideals36_ok (idealMask36 I) hmask_mem
  have hdot : rowDotOpt uTree36 (idealMask36 I) (encodeExp36Raw m) = some 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp hcheck_ideal (encodeExp36Raw m) hmc_mem)
  obtain ⟨hconst_in, hvar_in, hsum0⟩ :=
    rowDotOpt_spec uTree36 (idealMask36 I) (encodeExp36Raw m) hdot
  have hlook_iff := (checkTreeBounds_spec uTree36 uTree36_check).2.2.2.1
  constructor
  · unfold localLaurentRowEval gordanU36
    rw [card_dominoElem_3x6, ← idealCard36_eq I]
    have hsplit :
        (∑ x ∈ Finset.univ.filter (fun x : DominoElem 3 6 => IsIdealMax I x),
          uLookup uTree36 (encodeMonom36 (some x, fun a b => m a b + edgeRatioExp (dominoLe 3 6) I x a b))) -
        (∑ w ∈ Finset.univ.filter (fun w : DominoElem 3 6 => IsAddable I w),
          uLookup uTree36 (encodeMonom36 (some w, fun a b => m a b + edgeRatioExp (dominoLe 3 6) I w a b))) =
        ∑ k ∈ Finset.range 10,
          if isMax36 (idealMask36 I) k = true then
            uLookup uTree36 (monomKey36 k (addCode36 (encodeExp36Raw m) (edgeCode36 (idealMask36 I) k)))
          else if isAdd36 (idealMask36 I) k = true then
            -uLookup uTree36 (monomKey36 k (addCode36 (encodeExp36Raw m) (edgeCode36 (idealMask36 I) k)))
          else 0 := by
      have hterm_eq : ∀ k : Fin 10,
          encodeMonom36 (some (domino36Equiv.symm k),
            fun a b => m a b + edgeRatioExp (dominoLe 3 6) I (domino36Equiv.symm k) a b) =
          monomKey36 k.1 (addCode36 (encodeExp36Raw m) (edgeCode36 (idealMask36 I) k.1)) := by
        intro k
        unfold encodeMonom36; dsimp only
        simp only [Equiv.apply_symm_apply]
        rw [encodeExp36Raw_add hm_unit (isUnitSkew36_edgeRatioExp I (domino36Equiv.symm k)),
          encodeExp36Raw_edgeRatioExp I (domino36Equiv.symm k)]
        simp
      have hreidx_max :
          ∑ x ∈ Finset.univ.filter (fun x : DominoElem 3 6 => IsIdealMax I x),
            uLookup uTree36 (encodeMonom36 (some x, fun a b => m a b + edgeRatioExp (dominoLe 3 6) I x a b)) =
          ∑ k : Fin 10,
            if isMax36 (idealMask36 I) k.1 = true then
              uLookup uTree36 (monomKey36 k.1 (addCode36 (encodeExp36Raw m) (edgeCode36 (idealMask36 I) k.1)))
            else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun x _ => domino36Equiv x) ?_ ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isMax36_iff I (domino36Equiv x)).mpr (by simpa using (Finset.mem_filter.mp hx).2)⟩
        · intro x _ y _ h; exact domino36Equiv.injective h
        · intro k hk
          exact ⟨domino36Equiv.symm k,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isMax36_iff I k).mp (Finset.mem_filter.mp hk).2⟩,
            by simp⟩
        · intro x _
          have := hterm_eq (domino36Equiv x)
          simpa using congrArg (uLookup uTree36) this
      have hreidx_add :
          ∑ w ∈ Finset.univ.filter (fun w : DominoElem 3 6 => IsAddable I w),
            uLookup uTree36 (encodeMonom36 (some w, fun a b => m a b + edgeRatioExp (dominoLe 3 6) I w a b)) =
          ∑ k : Fin 10,
            if isAdd36 (idealMask36 I) k.1 = true then
              uLookup uTree36 (monomKey36 k.1 (addCode36 (encodeExp36Raw m) (edgeCode36 (idealMask36 I) k.1)))
            else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun w _ => domino36Equiv w) ?_ ?_ ?_ ?_
        · intro w hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isAdd36_iff I (domino36Equiv w)).mpr (by simpa using (Finset.mem_filter.mp hw).2)⟩
        · intro w₁ _ w₂ _ h; exact domino36Equiv.injective h
        · intro k hk
          exact ⟨domino36Equiv.symm k,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isAdd36_iff I k).mp (Finset.mem_filter.mp hk).2⟩,
            by simp⟩
        · intro w _
          have := hterm_eq (domino36Equiv w)
          simpa using congrArg (uLookup uTree36) this
      rw [hreidx_max, hreidx_add, ← Finset.sum_sub_distrib,
        ← sum_fin_eq_sum_range 10]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hmx : isMax36 (idealMask36 I) k.1 = true
      · have hna : ¬ isAdd36 (idealMask36 I) k.1 = true := fun ha =>
          isIdealMax_not_isAddable (dominoLe 3 6) ((isMax36_iff I k).mp hmx) ((isAdd36_iff I k).mp ha)
        simp [hmx, hna]
      · by_cases had : isAdd36 (idealMask36 I) k.1 = true
        · simp [hmx, had]
        · simp [hmx, had]
    rw [hsplit]
    have hnone : encodeMonom36 (none, m) = monomKey36 10 (encodeExp36Raw m) := rfl
    have hcast : Int.ofNat (idealCard36 (idealMask36 I)) = ((idealCard36 (idealMask36 I) : ℕ) : ℤ) := rfl
    rw [hnone]
    rw [hcast] at hsum0
    simpa using hsum0
  · intro μ hne
    rcases μ with ⟨t, e⟩
    cases t with
    | none =>
      unfold localLaurentCoeff at hne; dsimp only at hne
      by_cases he : ∀ a b : DominoElem 3 6, e a b = m a b
      · rw [ite_eq_left he] at hne
        have heq : e = m := funext fun a => funext fun b => he a b
        subst heq
        rw [card_dominoElem_3x6, ← idealCard36_eq I] at hne
        have hne5 : idealCard36 (idealMask36 I) ≠ 5 := by omega
        exact (hlook_iff _).mp (hconst_in hne5)
      · rw [ite_eq_right he] at hne; exact absurd rfl hne
    | some x =>
      unfold localLaurentCoeff at hne; dsimp only at hne
      by_cases he : ∀ a b : DominoElem 3 6, e a b = m a b + edgeRatioExp (dominoLe 3 6) I x a b
      · rw [ite_eq_left he] at hne
        have heq : e = fun a b => m a b + edgeRatioExp (dominoLe 3 6) I x a b :=
          funext fun a => funext fun b => he a b
        by_cases hmax : IsIdealMax I x
        · subst heq
          have henc :
              encodeMonom36 (some x, fun a b => m a b + edgeRatioExp (dominoLe 3 6) I x a b) =
              monomKey36 (domino36Equiv x).1
                (addCode36 (encodeExp36Raw m) (edgeCode36 (idealMask36 I) (domino36Equiv x).1)) := by
            unfold encodeMonom36; dsimp only
            rw [encodeExp36Raw_add hm_unit (isUnitSkew36_edgeRatioExp I x),
              encodeExp36Raw_edgeRatioExp I x]
          rw [henc]
          have hmx : isMax36 (idealMask36 I) (domino36Equiv x).1 = true :=
            (isMax36_iff I (domino36Equiv x)).mpr (by simpa using hmax)
          exact (hlook_iff _).mp (hvar_in (domino36Equiv x).1 (domino36Equiv x).2 (Or.inl hmx))
        · rw [ite_eq_right hmax] at hne
          by_cases hadd : IsAddable I x
          · subst heq
            have henc :
                encodeMonom36 (some x, fun a b => m a b + edgeRatioExp (dominoLe 3 6) I x a b) =
                monomKey36 (domino36Equiv x).1
                  (addCode36 (encodeExp36Raw m) (edgeCode36 (idealMask36 I) (domino36Equiv x).1)) := by
              unfold encodeMonom36; dsimp only
              rw [encodeExp36Raw_add hm_unit (isUnitSkew36_edgeRatioExp I x),
                encodeExp36Raw_edgeRatioExp I x]
            rw [henc]
            have had : isAdd36 (idealMask36 I) (domino36Equiv x).1 = true :=
              (isAdd36_iff I (domino36Equiv x)).mpr (by simpa using hadd)
            exact (hlook_iff _).mp (hvar_in (domino36Equiv x).1 (domino36Equiv x).2 (Or.inr had))
          · rw [ite_eq_right hadd] at hne; exact absurd rfl hne
      · rw [ite_eq_right he] at hne; exact absurd rfl hne

private lemma nodup_flatMap_pair {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) :
    (l.flatMap (fun a => (f a).map (fun b => (a, b)))).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [List.nodup_cons] at hl
    refine List.nodup_append.mpr ⟨?_, ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem a hx)), ?_⟩
    · refine (hf a List.mem_cons_self).map ?_
      intro b₁ b₂ h; exact (Prod.mk.inj h).2
    · intro p hp q hq heq
      subst heq
      rw [List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      rw [List.mem_flatMap] at hq
      obtain ⟨a', ha', hq'⟩ := hq
      rw [List.mem_map] at hq'
      obtain ⟨_, _, hpair⟩ := hq'
      exact hl.1 ((Prod.mk.inj hpair).1 ▸ ha')

private lemma length_flatMap_map {α β γ : Type} (l : List α) (f : α → List β) (g : α → β → γ) :
    (l.flatMap (fun a => (f a).map (g a))).length = (l.map (fun a => (f a).length)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, List.length_append, List.length_map, ih]

/-- **Proposition 7(3) (`3 × 6` Degree-1 Local Laurent Cone Gordan Dual Obstruction):**
complete pure-kernel proof of exact dimensions (`1,153` generators, `2,447` support monomials),
everywhere strictly positive integer dual `gordanU36 > 0` with `Φᵀ u = 0`, and ordered-ring
impossibility of any nonzero nonnegative refutation. -/
theorem domino3x6_localLaurent_gordan_nogo_proof :
    (∃ G : Finset (LowerIdeal (dominoLe 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ)),
      G.card = 1153 ∧
      ∀ g, g ∈ G ↔ IsLocalLaurentMult (dominoLe 3 6) g.1 g.2) ∧
    (∃ M : Finset (Option (DominoElem 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ)),
      M.card = 2447 ∧
      ∀ μ, μ ∈ M ↔ ∃ (I : LowerIdeal (dominoLe 3 6)) (m : DominoElem 3 6 → DominoElem 3 6 → ℤ),
        IsLocalLaurentMult (dominoLe 3 6) I m ∧ localLaurentCoeff (dominoLe 3 6) I m μ ≠ 0) ∧
    (∃ u : Option (DominoElem 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ) → ℤ,
      (∀ μ, 0 < u μ) ∧
      (∀ (I : LowerIdeal (dominoLe 3 6)) (m : DominoElem 3 6 → DominoElem 3 6 → ℤ),
        IsLocalLaurentMult (dominoLe 3 6) I m →
          localLaurentRowEval (dominoLe 3 6) I m u = 0)) ∧
    (∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
        (S : Finset (LowerIdeal (dominoLe 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ)))
        (c : LowerIdeal (dominoLe 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ) → R),
      (∀ g ∈ S, IsLocalLaurentMult (dominoLe 3 6) g.1 g.2) →
      (∀ μ, 0 ≤ ∑ g ∈ S, c g * (localLaurentCoeff (dominoLe 3 6) g.1 g.2 μ : R)) →
      ∀ μ, ∑ g ∈ S, c g * (localLaurentCoeff (dominoLe 3 6) g.1 g.2 μ : R) = 0) := by
  classical
  have hu_pos : ∀ μ, 0 < gordanU36 μ := fun μ => uLookup_pos_uTree36 (encodeMonom36 μ)
  have hu_orth : ∀ (I : LowerIdeal (dominoLe 3 6)) (m : DominoElem 3 6 → DominoElem 3 6 → ℤ),
      IsLocalLaurentMult (dominoLe 3 6) I m →
        localLaurentRowEval (dominoLe 3 6) I m gordanU36 = 0 :=
    fun I m hm => (localLaurentRowEval_gordanU36_eq_zero I m hm).1
  refine ⟨?_, ?_, ⟨gordanU36, hu_pos, hu_orth⟩, gordan_dual_implies_nogo (dominoLe 3 6) gordanU36 hu_pos hu_orth⟩
  · -- Part 1: exact 1,153 generators
    let genCodes : List (Nat × Nat) :=
      idealMasks36.flatMap (fun mask => (multsOfIdeal36 mask).map (fun mc => (mask, mc)))
    have hgen_nd : genCodes.Nodup :=
      nodup_flatMap_pair idealMasks36 multsOfIdeal36 idealMasks36_nodup
        (fun mask _ => nodup_dedupNat (rawMultsOfIdeal36 mask))
    have hgen_len : genCodes.length = 1153 := by
      dsimp [genCodes]
      rw [length_flatMap_map, idealMasks36_gen_sum]
    have hgen_ex : ∀ p : { p : Nat × Nat // p ∈ genCodes.toFinset },
        ∃ g : LowerIdeal (dominoLe 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ),
          IsLocalLaurentMult (dominoLe 3 6) g.1 g.2 ∧
          idealMask36 g.1 = p.1.1 ∧ encodeExp36Raw g.2 = p.1.2 := by
      rintro ⟨⟨mask, mc⟩, hp⟩
      rw [List.mem_toFinset] at hp
      dsimp [genCodes] at hp
      rw [List.mem_flatMap] at hp
      obtain ⟨mask', hmask', hmc'⟩ := hp
      rw [List.mem_map] at hmc'
      obtain ⟨mc', hmc'', hpair⟩ := hmc'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hvalid := idealMasks36_all_valid mask' hmask'
      obtain ⟨m, hm, henc⟩ := exists_mult_of_mem_multsOfIdeal36 hvalid hmc''
      exact ⟨(idealOfMask36 mask' hvalid, m), hm, idealMask36_idealOfMask36 mask' hvalid, henc⟩
    let decodeGen (p : { p : Nat × Nat // p ∈ genCodes.toFinset }) := Classical.choose (hgen_ex p)
    have hdecode_spec (p : { p : Nat × Nat // p ∈ genCodes.toFinset }) :=
      Classical.choose_spec (hgen_ex p)
    let G := genCodes.toFinset.attach.image decodeGen
    refine ⟨G, ?_, ?_⟩
    · have hinj : Function.Injective decodeGen := by
        intro p₁ p₂ h
        dsimp only [decodeGen] at h
        have hs1 := hdecode_spec p₁
        have hs2 := hdecode_spec p₂
        apply Subtype.ext
        apply Prod.ext
        · rw [← hs1.2.1, ← hs2.2.1, h]
        · rw [← hs1.2.2, ← hs2.2.2, h]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
        List.toFinset_card_of_nodup hgen_nd, hgen_len]
    · intro g
      constructor
      · intro hg
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hg
        exact (hdecode_spec p).1
      · intro hg
        have hmem_mask : idealMask36 g.1 ∈ idealMasks36 :=
          isIdealMask36_mem_list (isIdealMask36_idealMask36 g.1)
        have hmem_mc : encodeExp36Raw g.2 ∈ multsOfIdeal36 (idealMask36 g.1) :=
          mem_multsOfIdeal36_of_isLocalLaurentMult hg
        have hp_mem : (idealMask36 g.1, encodeExp36Raw g.2) ∈ genCodes.toFinset := by
          rw [List.mem_toFinset]
          dsimp [genCodes]
          rw [List.mem_flatMap]
          exact ⟨idealMask36 g.1, hmem_mask, List.mem_map.mpr ⟨encodeExp36Raw g.2, hmem_mc, rfl⟩⟩
        let p : { p : Nat × Nat // p ∈ genCodes.toFinset } := ⟨(idealMask36 g.1, encodeExp36Raw g.2), hp_mem⟩
        have hs := hdecode_spec p
        have heq1 : (decodeGen p).1 = g.1 := idealMask36_inj hs.2.1
        have heq2 : (decodeGen p).2 = g.2 :=
          encodeExp36Raw_inj (isUnitSkew36_to_bounded (isUnitSkew36_of_isLocalLaurentMult hs.1))
            (isUnitSkew36_to_bounded (isUnitSkew36_of_isLocalLaurentMult hg)) hs.2.2
        have heq : decodeGen p = g := Prod.ext heq1 heq2
        rw [← heq]
        exact Finset.mem_image_of_mem decodeGen (Finset.mem_attach _ p)
  · -- Part 2: exact 2,447 support monomials
    obtain ⟨hlen, hnd, _, _, _, hwit⟩ := checkTreeBounds_spec uTree36 uTree36_check
    have hmon_ex : ∀ k : { k : Nat // k ∈ (treeKeys uTree36).toFinset },
        ∃ μ : Option (DominoElem 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ),
          IsBoundedSkew36 μ.2 ∧ encodeMonom36 μ = k.1 ∧
          ∃ (I : LowerIdeal (dominoLe 3 6)) (m : DominoElem 3 6 → DominoElem 3 6 → ℤ),
            IsLocalLaurentMult (dominoLe 3 6) I m ∧ localLaurentCoeff (dominoLe 3 6) I m μ ≠ 0 := by
      rintro ⟨k, hk⟩
      rw [List.mem_toFinset] at hk
      obtain ⟨wMask, wWit, hmok, hwok, hemit⟩ := hwit k hk
      let I := idealOfMask36 wMask hmok
      have hI : idealMask36 I = wMask := idealMask36_idealOfMask36 wMask hmok
      obtain ⟨m, hm, henc_m⟩ := exists_mult_of_validWit hmok wWit hwok
      have hm_unit : IsUnitSkew36 m := isUnitSkew36_of_isLocalLaurentMult hm
      unfold keyEmittedByRow at hemit
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
        any10_eq_true] at hemit
      rcases hemit with ⟨hcard5, hkeq⟩ | ⟨x, hxma, hkeq⟩
      · refine ⟨(none, m), isUnitSkew36_to_bounded hm_unit, ?_, I, m, hm, ?_⟩
        · unfold encodeMonom36; dsimp only; rw [henc_m, hkeq]
        · unfold localLaurentCoeff; dsimp only
          rw [ite_eq_left (fun _ _ => rfl), card_dominoElem_3x6, ← idealCard36_eq I, hI]
          omega
      · let ex := domino36Equiv.symm x
        let e' : DominoElem 3 6 → DominoElem 3 6 → ℤ :=
          fun a b => m a b + edgeRatioExp (dominoLe 3 6) I ex a b
        refine ⟨(some ex, e'), isBoundedSkew36_add hm_unit (isUnitSkew36_edgeRatioExp I ex), ?_,
          I, m, hm, ?_⟩
        · unfold encodeMonom36; dsimp only
          simp only [ex, e', Equiv.apply_symm_apply]
          rw [encodeExp36Raw_add hm_unit (isUnitSkew36_edgeRatioExp I (domino36Equiv.symm x)),
            encodeExp36Raw_edgeRatioExp I (domino36Equiv.symm x), henc_m, hI]
          simp only [Equiv.apply_symm_apply]
          exact hkeq.symm
        · unfold localLaurentCoeff; dsimp only
          rw [ite_eq_left (fun _ _ => rfl)]
          rw [← hI] at hxma
          rcases hxma with hmx | had
          · have hmax' := (isMax36_iff I x).mp hmx
            rw [ite_eq_left hmax']; decide
          · have hadd' := (isAdd36_iff I x).mp had
            rw [ite_eq_right (isAddable_not_isIdealMax (dominoLe 3 6) hadd'), ite_eq_left hadd']; decide
    let decodeMon (k : { k : Nat // k ∈ (treeKeys uTree36).toFinset }) :=
      Classical.choose (hmon_ex k)
    have hdecode_spec (k : { k : Nat // k ∈ (treeKeys uTree36).toFinset }) :=
      Classical.choose_spec (hmon_ex k)
    let M := (treeKeys uTree36).toFinset.attach.image decodeMon
    refine ⟨M, ?_, ?_⟩
    · have hinj : Function.Injective decodeMon := by
        intro k₁ k₂ h
        dsimp only [decodeMon] at h
        have hs1 := hdecode_spec k₁
        have hs2 := hdecode_spec k₂
        apply Subtype.ext
        rw [← hs1.2.1, ← hs2.2.1, h]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
        List.toFinset_card_of_nodup hnd, hlen]
    · intro μ
      constructor
      · intro hμ
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hμ
        exact (hdecode_spec k).2.2
      · rintro ⟨I, m, hm, hcoeff⟩
        have hm_unit : IsUnitSkew36 m := isUnitSkew36_of_isLocalLaurentMult hm
        have hμ_bnd : IsBoundedSkew36 μ.2 := by
          rcases μ with ⟨t, e⟩
          cases t with
          | none =>
            unfold localLaurentCoeff at hcoeff; dsimp only at hcoeff
            by_cases he : ∀ a b : DominoElem 3 6, e a b = m a b
            · have heq : e = m := funext fun a => funext fun b => he a b
              subst heq; exact isUnitSkew36_to_bounded hm_unit
            · rw [ite_eq_right he] at hcoeff; exact absurd rfl hcoeff
          | some x =>
            unfold localLaurentCoeff at hcoeff; dsimp only at hcoeff
            by_cases he : ∀ a b : DominoElem 3 6, e a b = m a b + edgeRatioExp (dominoLe 3 6) I x a b
            · have heq : e = fun a b => m a b + edgeRatioExp (dominoLe 3 6) I x a b :=
                funext fun a => funext fun b => he a b
              subst heq; exact isBoundedSkew36_add hm_unit (isUnitSkew36_edgeRatioExp I x)
            · rw [ite_eq_right he] at hcoeff; exact absurd rfl hcoeff
        have hk_mem : encodeMonom36 μ ∈ (treeKeys uTree36).toFinset := by
          rw [List.mem_toFinset]
          exact (localLaurentRowEval_gordanU36_eq_zero I m hm).2 μ hcoeff
        let k : { k : Nat // k ∈ (treeKeys uTree36).toFinset } := ⟨encodeMonom36 μ, hk_mem⟩
        have hs := hdecode_spec k
        have heq : decodeMon k = μ := encodeMonom36_inj hs.1 hμ_bnd hs.2.1
        rw [← heq]
        exact Finset.mem_image_of_mem decodeMon (Finset.mem_attach _ k)

end Bridge36

/-! ## 4. Contrasting `L(4, 4)` 14-Term Degree-1 Local Laurent Primal Certificate -/

section Primal44

private def incompPair44 (k : Fin 16) : Fin 10 × Fin 10 :=
  match k.1 with
  | 0 => (⟨0, by omega⟩, ⟨2, by omega⟩)
  | 1 => (⟨0, by omega⟩, ⟨6, by omega⟩)
  | 2 => (⟨0, by omega⟩, ⟨7, by omega⟩)
  | 3 => (⟨0, by omega⟩, ⟨8, by omega⟩)
  | 4 => (⟨0, by omega⟩, ⟨9, by omega⟩)
  | 5 => (⟨1, by omega⟩, ⟨7, by omega⟩)
  | 6 => (⟨1, by omega⟩, ⟨8, by omega⟩)
  | 7 => (⟨1, by omega⟩, ⟨9, by omega⟩)
  | 8 => (⟨2, by omega⟩, ⟨3, by omega⟩)
  | 9 => (⟨2, by omega⟩, ⟨7, by omega⟩)
  | 10 => (⟨2, by omega⟩, ⟨8, by omega⟩)
  | 11 => (⟨2, by omega⟩, ⟨9, by omega⟩)
  | 12 => (⟨3, by omega⟩, ⟨6, by omega⟩)
  | 13 => (⟨3, by omega⟩, ⟨9, by omega⟩)
  | 14 => (⟨6, by omega⟩, ⟨7, by omega⟩)
  | 15 => (⟨7, by omega⟩, ⟨9, by omega⟩)
  | _ => (⟨0, by omega⟩, ⟨0, by omega⟩)

private def elem44Tuple (k : Fin 10) : Fin 4 × Fin 4 × Fin 4 :=
  match k.1 with
  | 0 => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | 1 => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  | 2 => (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
  | 3 => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | 4 => (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  | 5 => (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
  | 6 => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
  | 7 => (⟨2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | 8 => (⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  | 9 => (⟨2, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
  | _ => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)

private lemma elem44Tuple_valid : ∀ k : Fin 10, IsDominoElem 4 4 (elem44Tuple k) := by
  decide

private lemma domino44_gap :
    ∀ (i j : Fin 3),
      hMax 4 4 (i.1 + 1) (j.1 + 1) - hMin 4 4 (i.1 + 1) (j.1 + 1) =
        if i.1 = 1 ∧ j.1 = 1 then 8 else 4 := by
  decide

private def domino44ToFin (x : DominoElem 4 4) : Fin 10 :=
  match x.1.1.1, x.1.2.1.1, x.1.2.2.1 with
  | 0, 0, 0 => ⟨0, by omega⟩
  | 0, 1, 0 => ⟨1, by omega⟩
  | 0, 2, 0 => ⟨2, by omega⟩
  | 1, 0, 0 => ⟨3, by omega⟩
  | 1, 1, 0 => ⟨4, by omega⟩
  | 1, 1, 1 => ⟨5, by omega⟩
  | 1, 2, 0 => ⟨6, by omega⟩
  | 2, 0, 0 => ⟨7, by omega⟩
  | 2, 1, 0 => ⟨8, by omega⟩
  | 2, 2, 0 => ⟨9, by omega⟩
  | _, _, _ => ⟨0, by omega⟩

/-- Canonical equivalence `DominoElem 4 4 ≃ Fin 10`. -/
private def domino44Equiv : DominoElem 4 4 ≃ Fin 10 where
  toFun := domino44ToFin
  invFun k := ⟨elem44Tuple k, elem44Tuple_valid k⟩
  left_inv x := by
    have hi : x.1.1.1 < 3 := by have := x.2.1; omega
    have hj : x.1.2.1.1 < 3 := by have := x.2.2.1; omega
    have hgap := domino44_gap ⟨x.1.1.1, hi⟩ ⟨x.1.2.1.1, hj⟩
    have hbound := x.2.2.2
    dsimp only at hgap hbound
    have hl : x.1.2.2.1 < 2 := by
      by_cases h11 : x.1.1.1 = 1 ∧ x.1.2.1.1 = 1
      · rw [ite_eq_left h11] at hgap; omega
      · rw [ite_eq_right h11] at hgap; omega
    have hl1 : x.1.2.2.1 = 1 → x.1.1.1 = 1 ∧ x.1.2.1.1 = 1 := by
      intro hl1'
      by_contra h11
      rw [ite_eq_right h11] at hgap
      omega
    apply Subtype.ext
    rcases x with ⟨⟨⟨i, hi'⟩, ⟨j, hj'⟩, ⟨l, hl'⟩⟩, hx⟩
    dsimp only at hi hj hl hl1
    interval_cases i <;> interval_cases j <;> interval_cases l <;>
      first | rfl | (have := hl1 rfl; omega)
  right_inv k := by
    rcases k with ⟨k, hk⟩
    interval_cases k <;> rfl

private lemma dominoLe44_symm_iff :
    ∀ a b : Fin 10,
      dominoLe 4 4 (domino44Equiv.symm a) (domino44Equiv.symm b) ↔ le44Bool a.1 b.1 = true := by
  decide

private lemma dominoLe44_iff (x y : DominoElem 4 4) :
    dominoLe 4 4 x y ↔ le44Bool (domino44Equiv x).1 (domino44Equiv y).1 = true := by
  simpa using dominoLe44_symm_iff (domino44Equiv x) (domino44Equiv y)

private lemma strictRel44_iff (x y : DominoElem 4 4) :
    StrictRel (dominoLe 4 4) x y ↔
      strictLe44Bool (domino44Equiv x).1 (domino44Equiv y).1 = true := by
  simp only [StrictRel, strictLe44Bool, Bool.and_eq_true, bool_not_eq_true, dominoLe44_iff]

private lemma incomp44_iff (x y : DominoElem 4 4) :
    (¬ dominoLe 4 4 x y ∧ ¬ dominoLe 4 4 y x) ↔
      incomp44Bool (domino44Equiv x).1 (domino44Equiv y).1 = true := by
  simp only [incomp44Bool, Bool.and_eq_true, bool_not_eq_true, dominoLe44_iff]

private def idealMask44 (I : LowerIdeal (dominoLe 4 4)) : Nat :=
  ∑ k : Fin 10, if domino44Equiv.symm k ∈ I.1 then pow2 k.1 else 0

private lemma hasBit_idealMask44 (I : LowerIdeal (dominoLe 4 4)) (k : Fin 10) :
    hasBit (idealMask44 I) k.1 = true ↔ domino44Equiv.symm k ∈ I.1 := by
  let b : Fin 10 → Nat := fun j => if domino44Equiv.symm j ∈ I.1 then 1 else 0
  have hb : ∀ j : Fin 10, b j ≤ 1 := fun j => by dsimp [b]; split_ifs <;> omega
  have hsum : idealMask44 I =
      b ⟨0, by omega⟩ + 2 * b ⟨1, by omega⟩ + 4 * b ⟨2, by omega⟩ + 8 * b ⟨3, by omega⟩ +
      16 * b ⟨4, by omega⟩ + 32 * b ⟨5, by omega⟩ + 64 * b ⟨6, by omega⟩ +
      128 * b ⟨7, by omega⟩ + 256 * b ⟨8, by omega⟩ + 512 * b ⟨9, by omega⟩ := by
    unfold idealMask44
    simp only [ite_pow2_eq]
    rw [sum_fin10]
    dsimp only [b]
    simp only [pow2]
    ring
  have hbit : (idealMask44 I / pow2 k.1) % 2 = b k := by
    rw [hsum, bit_extract_10 _ _ _ _ _ _ _ _ _ _
      (hb ⟨0, by omega⟩) (hb ⟨1, by omega⟩) (hb ⟨2, by omega⟩) (hb ⟨3, by omega⟩)
      (hb ⟨4, by omega⟩) (hb ⟨5, by omega⟩) (hb ⟨6, by omega⟩) (hb ⟨7, by omega⟩)
      (hb ⟨8, by omega⟩) (hb ⟨9, by omega⟩) k]
    rcases k with ⟨k, hk⟩
    interval_cases k <;> rfl
  simp only [hasBit, beq_iff_eq, hbit]
  dsimp only [b]
  by_cases hm : domino44Equiv.symm k ∈ I.1
  · rw [ite_eq_left hm]; simp [hm]
  · rw [ite_eq_right hm]; simp [hm]

private lemma isIdealMask44_lt {mask : Nat} (hm : isIdealMask44 mask = true) : mask < 1024 := by
  by_contra h
  unfold isIdealMask44 at hm
  rw [ite_eq_right h] at hm
  exact absurd hm (by simp)

private def idealOfMask44 (mask : Nat) (hm : isIdealMask44 mask = true) :
    LowerIdeal (dominoLe 4 4) :=
  ⟨Finset.univ.filter (fun x : DominoElem 4 4 => hasBit mask (domino44Equiv x).1 = true), by
    intro x y hy hxy
    have hlt : mask < 1024 := isIdealMask44_lt hm
    unfold isIdealMask44 at hm
    rw [ite_eq_left hlt, all10_eq_true] at hm
    have hmy := hm (domino44Equiv y)
    simp only [Bool.or_eq_true, bool_not_eq_true] at hmy
    have hyb : hasBit mask (domino44Equiv y).1 = true := (Finset.mem_filter.mp hy).2
    rcases hmy with hny | hall
    · exact absurd hyb hny
    · rw [all10_eq_true] at hall
      have hmx := hall (domino44Equiv x)
      simp only [Bool.or_eq_true, bool_not_eq_true] at hmx
      rcases hmx with hnle | hxb
      · exact absurd ((dominoLe44_iff x y).mp hxy) hnle
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxb⟩⟩

private lemma idealMask44_idealOfMask44 (mask : Nat) (hm : isIdealMask44 mask = true) :
    idealMask44 (idealOfMask44 mask hm) = mask := by
  have hlt : mask < 1024 := isIdealMask44_lt hm
  unfold idealMask44 idealOfMask44
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
  exact mask_eq_sum_hasBit mask hlt

private lemma isMax44_iff (I : LowerIdeal (dominoLe 4 4)) (k : Fin 10) :
    isMax44 (idealMask44 I) k.1 = true ↔ IsIdealMax I (domino44Equiv.symm k) := by
  simp only [isMax44, Bool.and_eq_true, bool_not_eq_true,
    any10_eq_true, not_exists, not_and, IsIdealMax, hasBit_idealMask44]
  constructor
  · rintro ⟨hk, hno⟩
    refine ⟨hk, fun y hy hlt => ?_⟩
    obtain ⟨j, rfl⟩ := domino44Equiv.symm.surjective y
    have hlt' : strictLe44Bool k.1 j.1 = true := by
      have := (strictRel44_iff (domino44Equiv.symm k) (domino44Equiv.symm j)).mp hlt
      simpa using this
    exact hno j hy hlt'
  · rintro ⟨hk, hno⟩
    refine ⟨hk, fun j hj hlt => ?_⟩
    have hlt' : StrictRel (dominoLe 4 4) (domino44Equiv.symm k) (domino44Equiv.symm j) := by
      rw [strictRel44_iff]; simpa using hlt
    exact hno (domino44Equiv.symm j) hj hlt'

private lemma isAdd44_iff (I : LowerIdeal (dominoLe 4 4)) (k : Fin 10) :
    isAdd44 (idealMask44 I) k.1 = true ↔ IsAddable I (domino44Equiv.symm k) := by
  simp only [isAdd44, Bool.and_eq_true, bool_not_eq_true,
    all10_eq_true, Bool.or_eq_true, IsAddable, hasBit_idealMask44]
  constructor
  · rintro ⟨hnk, hall⟩
    refine ⟨hnk, fun y hlt => ?_⟩
    obtain ⟨j, rfl⟩ := domino44Equiv.symm.surjective y
    have hlt' : strictLe44Bool j.1 k.1 = true := by
      have := (strictRel44_iff (domino44Equiv.symm j) (domino44Equiv.symm k)).mp hlt
      simpa using this
    rcases hall j with hn | hm
    · exact absurd hlt' hn
    · exact hm
  · rintro ⟨hnk, hall⟩
    refine ⟨hnk, fun j => ?_⟩
    by_cases hlt : strictLe44Bool j.1 k.1 = true
    · right
      have hlt' : StrictRel (dominoLe 4 4) (domino44Equiv.symm j) (domino44Equiv.symm k) := by
        rw [strictRel44_iff]; simpa using hlt
      exact hall (domino44Equiv.symm j) hlt'
    · exact Or.inl hlt

private lemma idealCard44_eq (I : LowerIdeal (dominoLe 4 4)) :
    idealCard36 (idealMask44 I) = I.1.card := by
  have h1 : I.1.card = (Finset.univ.filter (fun k : Fin 10 => domino44Equiv.symm k ∈ I.1)).card := by
    refine Finset.card_bij (fun x _ => domino44Equiv x) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩
    · intro x _ y _ h; exact domino44Equiv.injective h
    · intro k hk; exact ⟨domino44Equiv.symm k, (Finset.mem_filter.mp hk).2, by simp⟩
  have hb : ∀ (n : Nat) (hn : n < 10),
      (if hasBit (idealMask44 I) n then 1 else 0) =
        if domino44Equiv.symm ⟨n, hn⟩ ∈ I.1 then 1 else 0 := fun n hn => by
    by_cases hm : domino44Equiv.symm ⟨n, hn⟩ ∈ I.1
    · rw [ite_eq_left ((hasBit_idealMask44 I ⟨n, hn⟩).mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (fun h => hm ((hasBit_idealMask44 I ⟨n, hn⟩).mp h)), ite_eq_right hm]
  rw [h1, Finset.card_filter, sum_fin10]
  unfold idealCard36
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
    hb 5 (by omega), hb 6 (by omega), hb 7 (by omega), hb 8 (by omega), hb 9 (by omega)]

private lemma card_dominoElem_4x4 : Fintype.card (DominoElem 4 4) = 10 :=
  (Fintype.card_congr domino44Equiv).trans (Fintype.card_fin 10)

private def encodeExp44Raw (e : DominoElem 4 4 → DominoElem 4 4 → ℤ) : Nat :=
  ∑ k : Fin 16,
    (e (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat *
      8 ^ k.1

private def encodeMonom44 (μ : Option (DominoElem 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ)) : Nat :=
  monomKey36
    (match μ.1 with | some x => (domino44Equiv x).1 | none => 10)
    (encodeExp44Raw μ.2)

private def IsBoundedSkew44 (e : DominoElem 4 4 → DominoElem 4 4 → ℤ) : Prop :=
  (∀ u v, e v u = -e u v) ∧
  (∀ u v, (dominoLe 4 4 u v ∨ dominoLe 4 4 v u) → e u v = 0) ∧
  (∀ u v, -2 ≤ e u v ∧ e u v ≤ 2)

private def IsUnitSkew44 (e : DominoElem 4 4 → DominoElem 4 4 → ℤ) : Prop :=
  (∀ u v, e v u = -e u v) ∧
  (∀ u v, (dominoLe 4 4 u v ∨ dominoLe 4 4 v u) → e u v = 0) ∧
  (∀ u v, -1 ≤ e u v ∧ e u v ≤ 1)

private lemma incomp44_mem_pair :
    ∀ a b : Fin 10, incomp44Bool a.1 b.1 = true →
      ∃ k : Fin 16, incompPair44 k = (a, b) ∨ incompPair44 k = (b, a) := by
  decide

private lemma pair44_incomp :
    ∀ k : Fin 16, incomp44Bool (incompPair44 k).1.1 (incompPair44 k).2.1 = true := by
  decide

private lemma pair44_lt :
    ∀ k : Fin 16, (incompPair44 k).1.1 < (incompPair44 k).2.1 := by
  decide

private lemma encodeExp44Raw_inj {e₁ e₂ : DominoElem 4 4 → DominoElem 4 4 → ℤ}
    (h₁ : IsBoundedSkew44 e₁) (h₂ : IsBoundedSkew44 e₂)
    (heq : encodeExp44Raw e₁ = encodeExp44Raw e₂) : e₁ = e₂ := by
  let d₁ : ℕ → ℕ := fun k =>
    if hk : k < 16 then
      (e₁ (domino44Equiv.symm (incompPair44 ⟨k, hk⟩).1) (domino44Equiv.symm (incompPair44 ⟨k, hk⟩).2) + 2).toNat
    else 0
  let d₂ : ℕ → ℕ := fun k =>
    if hk : k < 16 then
      (e₂ (domino44Equiv.symm (incompPair44 ⟨k, hk⟩).1) (domino44Equiv.symm (incompPair44 ⟨k, hk⟩).2) + 2).toNat
    else 0
  have hd₁ : ∀ k < 16, d₁ k < 8 := fun k hk => by
    dsimp [d₁]; rw [dite_eq_left hk]
    have := h₁.2.2 (domino44Equiv.symm (incompPair44 ⟨k, hk⟩).1) (domino44Equiv.symm (incompPair44 ⟨k, hk⟩).2)
    omega
  have hd₂ : ∀ k < 16, d₂ k < 8 := fun k hk => by
    dsimp [d₂]; rw [dite_eq_left hk]
    have := h₂.2.2 (domino44Equiv.symm (incompPair44 ⟨k, hk⟩).1) (domino44Equiv.symm (incompPair44 ⟨k, hk⟩).2)
    omega
  have hsum : ∑ k ∈ Finset.range 16, d₁ k * 8 ^ k = ∑ k ∈ Finset.range 16, d₂ k * 8 ^ k := by
    have hfin : ∀ (e : DominoElem 4 4 → DominoElem 4 4 → ℤ) (d : ℕ → ℕ),
        (∀ k (hk : k < 16), d k =
          (e (domino44Equiv.symm (incompPair44 ⟨k, hk⟩).1)
            (domino44Equiv.symm (incompPair44 ⟨k, hk⟩).2) + 2).toNat) →
        ∑ k ∈ Finset.range 16, d k * 8 ^ k = encodeExp44Raw e := by
      intro e d hd
      unfold encodeExp44Raw
      rw [← sum_fin_eq_sum_range 16 (fun k => d k * 8 ^ k)]
      refine Finset.sum_congr rfl fun k _ => by rw [hd k.1 k.2]
    rw [hfin e₁ d₁ (fun k hk => by dsimp [d₁]; rw [dite_eq_left hk]),
      hfin e₂ d₂ (fun k hk => by dsimp [d₂]; rw [dite_eq_left hk])]
    exact heq
  have hall := base8_inj hd₁ hd₂ hsum
  funext u v
  by_cases hcomp : dominoLe 4 4 u v ∨ dominoLe 4 4 v u
  · rw [h₁.2.1 u v hcomp, h₂.2.1 u v hcomp]
  · have hinc : incomp44Bool (domino44Equiv u).1 (domino44Equiv v).1 = true :=
      (incomp44_iff u v).mp ⟨fun h => hcomp (Or.inl h), fun h => hcomp (Or.inr h)⟩
    obtain ⟨k, hpair⟩ := incomp44_mem_pair (domino44Equiv u) (domino44Equiv v) hinc
    have hk :
        (e₁ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat =
          (e₂ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat := by
      have h' := hall k.1 k.2
      simp only [d₁, d₂, k.2, ↓reduceDIte] at h'
      exact h'
    have hb₁ := h₁.2.2 (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2)
    have hb₂ := h₂.2.2 (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2)
    have hval :
        e₁ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) =
          e₂ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) := by omega
    rcases hpair with hp | hp
    · rw [hp] at hval; simpa using hval
    · rw [hp] at hval; simp only [Equiv.symm_apply_apply] at hval
      have h1s := h₁.1 v u; have h2s := h₂.1 v u; omega

private lemma encodeMonom44_inj
    {μ₁ μ₂ : Option (DominoElem 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ)}
    (h₁ : IsBoundedSkew44 μ₁.2) (h₂ : IsBoundedSkew44 μ₂.2)
    (heq : encodeMonom44 μ₁ = encodeMonom44 μ₂) : μ₁ = μ₂ := by
  unfold encodeMonom44 monomKey36 at heq
  have ht1 : (match μ₁.1 with | some x => (domino44Equiv x).1 | none => 10) < 16 := by
    cases μ₁.1 with | none => dsimp only; omega | some x => dsimp only; have := (domino44Equiv x).2; omega
  have ht2 : (match μ₂.1 with | some x => (domino44Equiv x).1 | none => 10) < 16 := by
    cases μ₂.1 with | none => dsimp only; omega | some x => dsimp only; have := (domino44Equiv x).2; omega
  have hrm : encodeExp44Raw μ₁.2 = encodeExp44Raw μ₂.2 := by omega
  have hvt :
      (match μ₁.1 with | some x => (domino44Equiv x).1 | none => 10) =
        (match μ₂.1 with | some x => (domino44Equiv x).1 | none => 10) := by omega
  have he2 : μ₁.2 = μ₂.2 := encodeExp44Raw_inj h₁ h₂ hrm
  have he1 : μ₁.1 = μ₂.1 := by
    cases h1' : μ₁.1 with
    | none =>
      cases h2' : μ₂.1 with
      | none => rfl
      | some y => rw [h1', h2'] at hvt; dsimp only at hvt; have := (domino44Equiv y).2; omega
    | some x =>
      cases h2' : μ₂.1 with
      | none => rw [h1', h2'] at hvt; dsimp only at hvt; have := (domino44Equiv x).2; omega
      | some y =>
        rw [h1', h2'] at hvt; dsimp only at hvt
        exact congrArg some (domino44Equiv.injective (Fin.ext hvt))
  exact Prod.ext he1 he2

private lemma isUnitSkew44_to_bounded {e : DominoElem 4 4 → DominoElem 4 4 → ℤ}
    (h : IsUnitSkew44 e) : IsBoundedSkew44 e :=
  ⟨h.1, h.2.1, fun u v => by have := h.2.2 u v; omega⟩

private lemma isBoundedSkew44_add {e₁ e₂ : DominoElem 4 4 → DominoElem 4 4 → ℤ}
    (h₁ : IsUnitSkew44 e₁) (h₂ : IsUnitSkew44 e₂) :
    IsBoundedSkew44 (fun u v => e₁ u v + e₂ u v) :=
  ⟨fun u v => by dsimp only; rw [h₁.1 u v, h₂.1 u v]; ring,
   fun u v hc => by dsimp only; rw [h₁.2.1 u v hc, h₂.2.1 u v hc, add_zero],
   fun u v => by dsimp only; have := h₁.2.2 u v; have := h₂.2.2 u v; omega⟩

private lemma isUnitSkew44_edgeRatioExp (I : LowerIdeal (dominoLe 4 4)) (x : DominoElem 4 4) :
    IsUnitSkew44 (edgeRatioExp (dominoLe 4 4) I x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v; unfold edgeRatioExp
    by_cases h : ¬ dominoLe 4 4 u v ∧ ¬ dominoLe 4 4 v u
    · have h' : ¬ dominoLe 4 4 v u ∧ ¬ dominoLe 4 4 u v := ⟨h.2, h.1⟩
      rw [ite_eq_left h, ite_eq_left h']
      have hne : u ≠ v := fun huv => h.1 (huv ▸ (by
        rw [dominoLe44_iff]; have hall : ∀ a : Fin 10, le44Bool a.1 a.1 = true := by decide
        exact hall (domino44Equiv u)))
      by_cases h1 : u = x ∧ v ∈ I.1
      · have h2 : ¬ (v = x ∧ u ∈ I.1) := fun h2 => hne (h1.1.trans h2.1.symm)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : v = x ∧ u ∈ I.1
        · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
        · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]; ring
    · have h' : ¬ (¬ dominoLe 4 4 v u ∧ ¬ dominoLe 4 4 u v) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      rw [ite_eq_right h, ite_eq_right h']; ring
  · intro u v hcomp; unfold edgeRatioExp; rw [ite_eq_right (by tauto)]
  · intro u v; unfold edgeRatioExp; split_ifs <;> omega

private lemma isUnitSkew44_singleRatioExp (a b : DominoElem 4 4) :
    IsUnitSkew44 (singleRatioExp (dominoLe 4 4) a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v; unfold singleRatioExp
    by_cases hab : ¬ dominoLe 4 4 a b ∧ ¬ dominoLe 4 4 b a
    · rw [ite_eq_left hab, ite_eq_left hab]
      have hne : a ≠ b := fun h => hab.1 (h ▸ (by
        rw [dominoLe44_iff]; have hall : ∀ c : Fin 10, le44Bool c.1 c.1 = true := by decide
        exact hall (domino44Equiv a)))
      by_cases h1 : u = a ∧ v = b
      · have h2 : ¬ (v = a ∧ u = b) := fun h2 => hne (h1.1.symm.trans h2.2)
        rw [ite_eq_right h2, ite_eq_left ⟨h1.2, h1.1⟩, ite_eq_left h1]
      · by_cases h2 : u = b ∧ v = a
        · rw [ite_eq_left ⟨h2.2, h2.1⟩, ite_eq_right h1, ite_eq_left h2]; ring
        · rw [ite_eq_right (fun h => h2 ⟨h.2, h.1⟩), ite_eq_right (fun h => h1 ⟨h.2, h.1⟩),
            ite_eq_right h1, ite_eq_right h2]; ring
    · rw [ite_eq_right hab, ite_eq_right hab]; ring
  · intro u v hcomp; unfold singleRatioExp
    split_ifs with hab h1 h2
    · exfalso; rcases h1 with ⟨rfl, rfl⟩; tauto
    · exfalso; rcases h2 with ⟨rfl, rfl⟩; tauto
    · rfl
    · rfl
  · intro u v; unfold singleRatioExp; split_ifs <;> omega

private def cert14Spec (j : Fin 14) : Nat × Bool := cert14SpecNat j.1

private lemma cert14_masks_valid : ∀ j : Fin 14, isIdealMask44 (cert14Spec j).1 = true := by
  decide

private lemma cert14_masks_inj : Function.Injective (fun j : Fin 14 => (cert14Spec j).1) := by
  intro a b
  revert a b
  decide

private lemma cert14_r79_valid :
    ∀ j : Fin 14, (cert14Spec j).2 = true →
      (hasBit (cert14Spec j).1 9 || isAdd44 (cert14Spec j).1 9) = true ∧
      (hasBit (cert14Spec j).1 7 || isAdd44 (cert14Spec j).1 7) = true ∧
      incomp44Bool 9 7 = true := by
  decide

private def cert14Gen (j : Fin 14) :
    LowerIdeal (dominoLe 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ) :=
  (idealOfMask44 (cert14Spec j).1 (cert14_masks_valid j),
   if (cert14Spec j).2 then
     singleRatioExp (dominoLe 4 4) (domino44Equiv.symm ⟨9, by omega⟩) (domino44Equiv.symm ⟨7, by omega⟩)
   else fun _ _ => 0)

private def cert14MultCode (j : Fin 14) : Nat := cert14MultCodeNat j.1

private def cert14RowKey (j : Fin 14) (x : Nat) : Nat := cert14RowKeyNat j.1 x

private def cert14CoeffKey (j : Fin 14) (key : Nat) : ℤ := cert14CoeffKeyNat j.1 key

private lemma cert14WeightKey_eq_sum (key : Nat) :
    cert14WeightKey key = ∑ j : Fin 14, (-1 : ℤ) * cert14CoeffKey j key := by
  have h : ∀ n,
      cert14WeightKeyAux key n =
        ∑ j ∈ Finset.range n, (-1 : ℤ) * cert14CoeffKeyNat j key := by
    intro n
    induction n with
    | zero => simp [cert14WeightKeyAux]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl
  rw [cert14WeightKey, h 14,
    ← sum_fin_eq_sum_range 14 (fun j => (-1 : ℤ) * cert14CoeffKeyNat j key)]
  rfl

private def posWit44 (i : Fin 6) : Fin 14 × Option (Fin 10) :=
  match i.1 with
  | 0 => (⟨1, by omega⟩, some ⟨9, by omega⟩)
  | 1 => (⟨11, by omega⟩, some ⟨9, by omega⟩)
  | 2 => (⟨0, by omega⟩, none)
  | 3 => (⟨0, by omega⟩, some ⟨7, by omega⟩)
  | 4 => (⟨2, by omega⟩, some ⟨7, by omega⟩)
  | 5 => (⟨1, by omega⟩, none)
  | _ => (⟨0, by omega⟩, none)

private def posKey44 (i : Fin 6) : Nat :=
  match posWit44 i with
  | (j, some x) => cert14RowKey j x.1
  | (j, none) => monomKey36 10 (cert14MultCode j)

private def posMonom44 (i : Fin 6) :
    Option (DominoElem 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ) :=
  match posWit44 i with
  | (j, some x) =>
      (some (domino44Equiv.symm x),
       fun a b => (cert14Gen j).2 a b +
         edgeRatioExp (dominoLe 4 4) (cert14Gen j).1 (domino44Equiv.symm x) a b)
  | (j, none) => (none, (cert14Gen j).2)

private def posKey44Val (i : Fin 6) : Nat := posKey44ValNat i.1

private lemma posKey44_eq_nat (i : Fin 6) : posKey44 i = posKey44Nat i.1 := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;> rfl

private lemma posKey44_eq (i : Fin 6) : posKey44 i = posKey44Val i :=
  (posKey44_eq_nat i).trans (posKey44Nat_eq i)

private lemma cert14_touched_weight_eq {k : Nat} (hk : k ∈ touchedKeys44) :
    cert14WeightKey k = expectedWeight44 k :=
  beq_iff_eq.mp (List.all_eq_true.mp cert14_touched_weight_all k hk)

private lemma expectedWeight44_nonneg : ∀ k ∈ touchedKeys44, 0 ≤ expectedWeight44 k := by
  decide

private lemma expectedWeight44_ne_zero :
    ∀ k ∈ touchedKeys44, expectedWeight44 k ≠ 0 ↔ ∃ i : Fin 6, posKey44Val i = k := by
  decide

private lemma posKey44Val_inj : ∀ i₁ i₂ : Fin 6, posKey44Val i₁ = posKey44Val i₂ → i₁ = i₂ := by
  decide

private lemma posKey44Val_mem : ∀ i : Fin 6, posKey44Val i ∈ touchedKeys44 := by
  decide

private lemma cert14_all_emitted_in_touched :
    ∀ j : Fin 14,
      (idealCard36 (cert14Spec j).1 ≠ 5 → monomKey36 10 (cert14MultCode j) ∈ touchedKeys44) ∧
      (∀ x : Fin 10, (isMax44 (cert14Spec j).1 x.1 = true ∨ isAdd44 (cert14Spec j).1 x.1 = true) →
        cert14RowKey j x.1 ∈ touchedKeys44) := by
  intro j
  have hok := cert14_emitted_ok j
  unfold cert14EmittedOk at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, all10_eq_true,
    bool_not_eq_true] at hok
  constructor
  · intro hne5
    rcases hok.1 with h5 | hmem
    · exact absurd h5 hne5
    · exact (memNat_iff _ _).mp hmem
  · intro x hma
    rcases hok.2 x with hno | hmem
    · exact absurd hma hno
    · exact (memNat_iff _ _).mp hmem

private lemma cert14_touched_nonneg_and_pos :
    (∀ k ∈ touchedKeys44, 0 ≤ cert14WeightKey k) ∧
    (∀ k ∈ touchedKeys44, cert14WeightKey k ≠ 0 ↔ ∃ i : Fin 6, posKey44 i = k) ∧
    (∀ i₁ i₂ : Fin 6, posKey44 i₁ = posKey44 i₂ → i₁ = i₂) ∧
    (cert14WeightKey (posKey44 ⟨0, by omega⟩) + cert14WeightKey (posKey44 ⟨1, by omega⟩) +
      cert14WeightKey (posKey44 ⟨2, by omega⟩) + cert14WeightKey (posKey44 ⟨3, by omega⟩) +
      cert14WeightKey (posKey44 ⟨4, by omega⟩) + cert14WeightKey (posKey44 ⟨5, by omega⟩)) = 8 := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun i₁ i₂ h => ?_, ?_⟩
  · rw [cert14_touched_weight_eq hk]; exact expectedWeight44_nonneg k hk
  · rw [cert14_touched_weight_eq hk, expectedWeight44_ne_zero k hk]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, (posKey44_eq i).trans hi⟩,
      fun ⟨i, hi⟩ => ⟨i, (posKey44_eq i).symm.trans hi⟩⟩
  · exact posKey44Val_inj i₁ i₂ (by rw [← posKey44_eq i₁, ← posKey44_eq i₂, h])
  · rw [posKey44_eq ⟨0, by omega⟩, posKey44_eq ⟨1, by omega⟩, posKey44_eq ⟨2, by omega⟩,
      posKey44_eq ⟨3, by omega⟩, posKey44_eq ⟨4, by omega⟩, posKey44_eq ⟨5, by omega⟩,
      cert14_touched_weight_eq (posKey44Val_mem ⟨0, by omega⟩),
      cert14_touched_weight_eq (posKey44Val_mem ⟨1, by omega⟩),
      cert14_touched_weight_eq (posKey44Val_mem ⟨2, by omega⟩),
      cert14_touched_weight_eq (posKey44Val_mem ⟨3, by omega⟩),
      cert14_touched_weight_eq (posKey44Val_mem ⟨4, by omega⟩),
      cert14_touched_weight_eq (posKey44Val_mem ⟨5, by omega⟩)]
    decide

private lemma pow8_eq_eight_pow16 : ∀ k : Fin 16, pow8 k.1 = 8 ^ k.1 := by
  decide

private lemma zeroCode44_eq_sum : zeroCode44 = ∑ k : Fin 16, 2 * 8 ^ k.1 := by
  rw [sum_fin16]
  decide

private lemma encodeExp44Raw_zero : encodeExp44Raw (fun _ _ => 0) = zeroCode44 := by
  rw [zeroCode44_eq_sum]; unfold encodeExp44Raw; refine Finset.sum_congr rfl fun k _ => by simp

private lemma encodeExp44Raw_r79 :
    encodeExp44Raw (singleRatioExp (dominoLe 4 4)
      (domino44Equiv.symm ⟨9, by omega⟩) (domino44Equiv.symm ⟨7, by omega⟩)) =
      45237049828498 := by
  have h1 : ∀ k : Fin 16,
      (singleRatioExp (dominoLe 4 4) (domino44Equiv.symm ⟨9, by omega⟩) (domino44Equiv.symm ⟨7, by omega⟩)
        (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat * 8 ^ k.1 =
      (if k.1 = 15 then 1 else 2) * pow8 k.1 := by
    intro k
    rw [pow8_eq_eight_pow16 k]; congr 1
    unfold singleRatioExp
    have hinc : ¬ dominoLe 4 4 (domino44Equiv.symm ⟨9, by omega⟩) (domino44Equiv.symm ⟨7, by omega⟩) ∧
        ¬ dominoLe 4 4 (domino44Equiv.symm ⟨7, by omega⟩) (domino44Equiv.symm ⟨9, by omega⟩) := by
      rw [incomp44_iff]; simp only [Equiv.apply_symm_apply]; decide
    rw [ite_eq_left hinc]
    simp only [Equiv.apply_eq_iff_eq]
    have hslot : ∀ j : Fin 16,
        ((if (incompPair44 j).1 = ⟨9, by omega⟩ ∧ (incompPair44 j).2 = ⟨7, by omega⟩ then (1 : ℤ)
          else if (incompPair44 j).1 = ⟨7, by omega⟩ ∧ (incompPair44 j).2 = ⟨9, by omega⟩ then -1
          else 0) + 2).toNat = if j.1 = 15 then 1 else 2 := by
      decide
    exact hslot k
  unfold encodeExp44Raw
  rw [Finset.sum_congr rfl (fun k _ => h1 k), sum_fin16]
  decide

private lemma encodeExp44Raw_add {e₁ e₂ : DominoElem 4 4 → DominoElem 4 4 → ℤ}
    (h₁ : IsUnitSkew44 e₁) (h₂ : IsUnitSkew44 e₂) :
    encodeExp44Raw (fun u v => e₁ u v + e₂ u v) =
      encodeExp44Raw e₁ + encodeExp44Raw e₂ - zeroCode44 := by
  apply Nat.eq_sub_of_add_eq
  unfold encodeExp44Raw
  rw [zeroCode44_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hb₁ := h₁.2.2 (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2)
  have hb₂ := h₂.2.2 (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2)
  have hdig :
      (e₁ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) +
        e₂ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat + 2 =
      (e₁ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat +
      (e₂ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat := by
    omega
  calc
    (e₁ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) +
      e₂ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat * 8 ^ k.1 +
      2 * 8 ^ k.1
        = ((e₁ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) +
            e₂ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat + 2) *
            8 ^ k.1 := by ring
    _ = ((e₁ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat +
          (e₂ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat) *
          8 ^ k.1 := by rw [hdig]
    _ = (e₁ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat * 8 ^ k.1 +
          (e₂ (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat * 8 ^ k.1 := by
          ring

private lemma encodeExp44Raw_edgeRatioExp_sum (I : LowerIdeal (dominoLe 4 4)) (x : Fin 10) :
    encodeExp44Raw (edgeRatioExp (dominoLe 4 4) I (domino44Equiv.symm x)) +
      (∑ k : Fin 16, if (incompPair44 k).2.1 = x.1 then (if hasBit (idealMask44 I) (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
    zeroCode44 +
      (∑ k : Fin 16, if (incompPair44 k).1.1 = x.1 then (if hasBit (idealMask44 I) (incompPair44 k).2.1 then pow8 k.1 else 0) else 0) := by
  have hpoint : ∀ k : Fin 16,
      (edgeRatioExp (dominoLe 4 4) I (domino44Equiv.symm x)
        (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) + 2).toNat * 8 ^ k.1 +
      (if (incompPair44 k).2.1 = x.1 then (if hasBit (idealMask44 I) (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      2 * 8 ^ k.1 +
      (if (incompPair44 k).1.1 = x.1 then (if hasBit (idealMask44 I) (incompPair44 k).2.1 then pow8 k.1 else 0) else 0) := by
    intro k
    rw [pow8_eq_eight_pow16 k]
    unfold edgeRatioExp
    have hinc : ¬ dominoLe 4 4 (domino44Equiv.symm (incompPair44 k).1) (domino44Equiv.symm (incompPair44 k).2) ∧
        ¬ dominoLe 4 4 (domino44Equiv.symm (incompPair44 k).2) (domino44Equiv.symm (incompPair44 k).1) := by
      rw [incomp44_iff]; simpa using pair44_incomp k
    rw [ite_eq_left hinc]
    simp only [Equiv.apply_eq_iff_eq, ← hasBit_idealMask44]
    have hlt : (incompPair44 k).1.1 < (incompPair44 k).2.1 := pair44_lt k
    have h1eq : (incompPair44 k).1 = x ↔ (incompPair44 k).1.1 = x.1 := Fin.ext_iff
    have h2eq : (incompPair44 k).2 = x ↔ (incompPair44 k).2.1 = x.1 := Fin.ext_iff
    by_cases hx1 : (incompPair44 k).1.1 = x.1
    · have hx2 : (incompPair44 k).2.1 ≠ x.1 := by omega
      rw [ite_eq_right hx2, ite_eq_left hx1]
      by_cases hb2 : hasBit (idealMask44 I) (incompPair44 k).2.1 = true
      · rw [ite_eq_left ⟨h1eq.mpr hx1, hb2⟩, ite_eq_left hb2]
        change 3 * 8 ^ k.1 + 0 = 2 * 8 ^ k.1 + 8 ^ k.1
        ring
      · rw [ite_eq_right (fun h => hb2 h.2), ite_eq_right (fun h => hx2 (h2eq.mp h.1)),
          ite_eq_right hb2]
        change 2 * 8 ^ k.1 + 0 = 2 * 8 ^ k.1 + 0
        rfl
    · rw [ite_eq_right hx1]
      by_cases hx2 : (incompPair44 k).2.1 = x.1
      · rw [ite_eq_left hx2]
        by_cases hb1 : hasBit (idealMask44 I) (incompPair44 k).1.1 = true
        · rw [ite_eq_right (fun h => hx1 (h1eq.mp h.1)),
            ite_eq_left ⟨h2eq.mpr hx2, hb1⟩, ite_eq_left hb1]
          change 1 * 8 ^ k.1 + 8 ^ k.1 = 2 * 8 ^ k.1 + 0
          ring
        · rw [ite_eq_right (fun h => hx1 (h1eq.mp h.1)),
            ite_eq_right (fun h => hb1 h.2), ite_eq_right hb1]
          change 2 * 8 ^ k.1 + 0 = 2 * 8 ^ k.1 + 0
          rfl
      · rw [ite_eq_right hx2, ite_eq_right (fun h => hx1 (h1eq.mp h.1)),
          ite_eq_right (fun h => hx2 (h2eq.mp h.1))]
        change 2 * 8 ^ k.1 + 0 = 2 * 8 ^ k.1 + 0
        rfl
  unfold encodeExp44Raw
  rw [zeroCode44_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => hpoint k

private lemma edgeSum44_eq_0 (E M : Nat)
    (hsum : E + (∑ k : Fin 16, if (incompPair44 k).2.1 = 0 then (if hasBit M (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      zeroCode44 + (∑ k : Fin 16, if (incompPair44 k).1.1 = 0 then (if hasBit M (incompPair44 k).2.1 then pow8 k.1 else 0) else 0)) :
    E = edgeCode44 M 0 := by
  unfold edgeCode44; apply Nat.eq_sub_of_add_eq
  rw [sum_fin16, sum_fin16] at hsum; simp [incompPair44, pow8] at hsum
  rw [Nat.add_zero]; exact hsum

private lemma edgeSum44_eq_1 (E M : Nat)
    (hsum : E + (∑ k : Fin 16, if (incompPair44 k).2.1 = 1 then (if hasBit M (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      zeroCode44 + (∑ k : Fin 16, if (incompPair44 k).1.1 = 1 then (if hasBit M (incompPair44 k).2.1 then pow8 k.1 else 0) else 0)) :
    E = edgeCode44 M 1 := by
  unfold edgeCode44; apply Nat.eq_sub_of_add_eq
  rw [sum_fin16, sum_fin16] at hsum; simp [incompPair44, pow8] at hsum
  rw [Nat.add_zero]; exact hsum

private lemma edgeSum44_eq_2 (E M : Nat)
    (hsum : E + (∑ k : Fin 16, if (incompPair44 k).2.1 = 2 then (if hasBit M (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      zeroCode44 + (∑ k : Fin 16, if (incompPair44 k).1.1 = 2 then (if hasBit M (incompPair44 k).2.1 then pow8 k.1 else 0) else 0)) :
    E = edgeCode44 M 2 := by
  unfold edgeCode44; apply Nat.eq_sub_of_add_eq
  rw [sum_fin16, sum_fin16] at hsum; simp [incompPair44, pow8] at hsum
  exact hsum

private lemma edgeSum44_eq_3 (E M : Nat)
    (hsum : E + (∑ k : Fin 16, if (incompPair44 k).2.1 = 3 then (if hasBit M (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      zeroCode44 + (∑ k : Fin 16, if (incompPair44 k).1.1 = 3 then (if hasBit M (incompPair44 k).2.1 then pow8 k.1 else 0) else 0)) :
    E = edgeCode44 M 3 := by
  unfold edgeCode44; apply Nat.eq_sub_of_add_eq
  rw [sum_fin16, sum_fin16] at hsum; simp [incompPair44, pow8] at hsum
  exact hsum

private lemma edgeSum44_eq_4 (E M : Nat)
    (hsum : E + (∑ k : Fin 16, if (incompPair44 k).2.1 = 4 then (if hasBit M (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      zeroCode44 + (∑ k : Fin 16, if (incompPair44 k).1.1 = 4 then (if hasBit M (incompPair44 k).2.1 then pow8 k.1 else 0) else 0)) :
    E = edgeCode44 M 4 := by
  unfold edgeCode44; apply Nat.eq_sub_of_add_eq
  rw [sum_fin16, sum_fin16] at hsum; simp [incompPair44, pow8] at hsum
  rw [Nat.add_zero, Nat.add_zero]; exact hsum

private lemma edgeSum44_eq_5 (E M : Nat)
    (hsum : E + (∑ k : Fin 16, if (incompPair44 k).2.1 = 5 then (if hasBit M (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      zeroCode44 + (∑ k : Fin 16, if (incompPair44 k).1.1 = 5 then (if hasBit M (incompPair44 k).2.1 then pow8 k.1 else 0) else 0)) :
    E = edgeCode44 M 5 := by
  unfold edgeCode44; apply Nat.eq_sub_of_add_eq
  rw [sum_fin16, sum_fin16] at hsum; simp [incompPair44, pow8] at hsum
  rw [Nat.add_zero, Nat.add_zero]; exact hsum

private lemma edgeSum44_eq_6 (E M : Nat)
    (hsum : E + (∑ k : Fin 16, if (incompPair44 k).2.1 = 6 then (if hasBit M (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      zeroCode44 + (∑ k : Fin 16, if (incompPair44 k).1.1 = 6 then (if hasBit M (incompPair44 k).2.1 then pow8 k.1 else 0) else 0)) :
    E = edgeCode44 M 6 := by
  unfold edgeCode44; apply Nat.eq_sub_of_add_eq
  rw [sum_fin16, sum_fin16] at hsum; simp [incompPair44, pow8] at hsum
  exact hsum

private lemma edgeSum44_eq_7 (E M : Nat)
    (hsum : E + (∑ k : Fin 16, if (incompPair44 k).2.1 = 7 then (if hasBit M (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      zeroCode44 + (∑ k : Fin 16, if (incompPair44 k).1.1 = 7 then (if hasBit M (incompPair44 k).2.1 then pow8 k.1 else 0) else 0)) :
    E = edgeCode44 M 7 := by
  unfold edgeCode44; apply Nat.eq_sub_of_add_eq
  rw [sum_fin16, sum_fin16] at hsum; simp [incompPair44, pow8] at hsum
  exact hsum

private lemma edgeSum44_eq_8 (E M : Nat)
    (hsum : E + (∑ k : Fin 16, if (incompPair44 k).2.1 = 8 then (if hasBit M (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      zeroCode44 + (∑ k : Fin 16, if (incompPair44 k).1.1 = 8 then (if hasBit M (incompPair44 k).2.1 then pow8 k.1 else 0) else 0)) :
    E = edgeCode44 M 8 := by
  unfold edgeCode44; apply Nat.eq_sub_of_add_eq
  rw [sum_fin16, sum_fin16] at hsum; simp [incompPair44, pow8] at hsum
  rw [Nat.add_zero]; exact hsum

private lemma edgeSum44_eq_9 (E M : Nat)
    (hsum : E + (∑ k : Fin 16, if (incompPair44 k).2.1 = 9 then (if hasBit M (incompPair44 k).1.1 then pow8 k.1 else 0) else 0) =
      zeroCode44 + (∑ k : Fin 16, if (incompPair44 k).1.1 = 9 then (if hasBit M (incompPair44 k).2.1 then pow8 k.1 else 0) else 0)) :
    E = edgeCode44 M 9 := by
  unfold edgeCode44; apply Nat.eq_sub_of_add_eq
  rw [sum_fin16, sum_fin16] at hsum; simp [incompPair44, pow8] at hsum
  rw [Nat.add_zero]; exact hsum

private lemma encodeExp44Raw_edgeRatioExp (I : LowerIdeal (dominoLe 4 4)) (x : Fin 10) :
    encodeExp44Raw (edgeRatioExp (dominoLe 4 4) I (domino44Equiv.symm x)) =
      edgeCode44 (idealMask44 I) x.1 := by
  have hsum := encodeExp44Raw_edgeRatioExp_sum I x
  generalize encodeExp44Raw (edgeRatioExp (dominoLe 4 4) I (domino44Equiv.symm x)) = E at hsum ⊢
  generalize idealMask44 I = M at hsum ⊢
  rcases x with ⟨x, hx⟩
  dsimp only at hsum ⊢
  match x, hx, hsum with
  | 0, _, hsum => exact edgeSum44_eq_0 E M hsum
  | 1, _, hsum => exact edgeSum44_eq_1 E M hsum
  | 2, _, hsum => exact edgeSum44_eq_2 E M hsum
  | 3, _, hsum => exact edgeSum44_eq_3 E M hsum
  | 4, _, hsum => exact edgeSum44_eq_4 E M hsum
  | 5, _, hsum => exact edgeSum44_eq_5 E M hsum
  | 6, _, hsum => exact edgeSum44_eq_6 E M hsum
  | 7, _, hsum => exact edgeSum44_eq_7 E M hsum
  | 8, _, hsum => exact edgeSum44_eq_8 E M hsum
  | 9, _, hsum => exact edgeSum44_eq_9 E M hsum
  | _ + 10, hx, _ => omega

private lemma cert14Gen_unit (j : Fin 14) : IsUnitSkew44 (cert14Gen j).2 := by
  unfold cert14Gen
  dsimp only
  split_ifs
  · exact isUnitSkew44_singleRatioExp _ _
  · exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

private lemma encodeExp44Raw_cert14Gen (j : Fin 14) :
    encodeExp44Raw (cert14Gen j).2 = cert14MultCode j := by
  unfold cert14Gen cert14MultCode cert14MultCodeNat cert14Spec
  dsimp only
  split_ifs
  · exact encodeExp44Raw_r79
  · exact encodeExp44Raw_zero

private lemma localLaurentCoeff_cert14_eq (j : Fin 14)
    {μ : Option (DominoElem 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ)}
    (hμ : IsBoundedSkew44 μ.2) :
    localLaurentCoeff (dominoLe 4 4) (cert14Gen j).1 (cert14Gen j).2 μ =
      cert14CoeffKey j (encodeMonom44 μ) := by
  have hmask : idealMask44 (cert14Gen j).1 = (cert14Spec j).1 :=
    idealMask44_idealOfMask44 (cert14Spec j).1 (cert14_masks_valid j)
  rcases μ with ⟨t, e⟩
  dsimp only at hμ
  cases t with
  | none =>
    have hnone_key : encodeMonom44 (none, e) = monomKey36 10 (encodeExp44Raw e) := rfl
    have hmod : monomKey36 10 (encodeExp44Raw e) % 16 = 10 := by
      unfold monomKey36; omega
    unfold cert14CoeffKey cert14CoeffKeyNat
    rw [hnone_key]; dsimp only
    have h10 : ((10 : Nat) == 10) = true := rfl
    rw [hmod, ite_eq_left h10]
    unfold localLaurentCoeff; dsimp only
    change _ = if (monomKey36 10 (encodeExp44Raw e) == monomKey36 10 (cert14MultCode j)) = true then
        (10 : ℤ) - 2 * Int.ofNat (idealCard36 (cert14Spec j).1) else 0
    have hiff : (∀ a b : DominoElem 4 4, e a b = (cert14Gen j).2 a b) ↔
        (monomKey36 10 (encodeExp44Raw e) == monomKey36 10 (cert14MultCode j)) = true := by
      rw [beq_iff_eq]
      constructor
      · intro h
        have heq : e = (cert14Gen j).2 := funext fun a => funext fun b => h a b
        rw [heq, encodeExp44Raw_cert14Gen]
      · intro hk
        unfold monomKey36 at hk
        have hrm : encodeExp44Raw e = encodeExp44Raw (cert14Gen j).2 := by
          rw [encodeExp44Raw_cert14Gen]; omega
        have heq := encodeExp44Raw_inj hμ (isUnitSkew44_to_bounded (cert14Gen_unit j)) hrm
        intro a b; rw [heq]
    rw [card_dominoElem_4x4, ← idealCard44_eq (cert14Gen j).1, hmask]
    by_cases hc : ∀ a b : DominoElem 4 4, e a b = (cert14Gen j).2 a b
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      have hcast : Int.ofNat (idealCard36 (cert14Spec j).1) = ((idealCard36 (cert14Spec j).1 : ℕ) : ℤ) := rfl
      rw [hcast]
      omega
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]
  | some y =>
    obtain ⟨k, rfl⟩ := domino44Equiv.symm.surjective y
    have hsome_key : encodeMonom44 (some (domino44Equiv.symm k), e) =
        monomKey36 k.1 (encodeExp44Raw e) := by
      unfold encodeMonom44; dsimp only; simp
    have hmod : monomKey36 k.1 (encodeExp44Raw e) % 16 = k.1 := by
      unfold monomKey36; have := k.2; omega
    have hne10 : ¬ ((k.1 == 10) = true) := by
      rw [beq_iff_eq]; have := k.2; omega
    unfold cert14CoeffKey cert14CoeffKeyNat
    rw [hsome_key]; dsimp only
    rw [hmod, ite_eq_right hne10, ite_eq_left k.2, localLaurentCoeff]; dsimp only
    have hiff :
        (∀ a b : DominoElem 4 4,
          e a b = (cert14Gen j).2 a b + edgeRatioExp (dominoLe 4 4) (cert14Gen j).1 (domino44Equiv.symm k) a b) ↔
        (monomKey36 k.1 (encodeExp44Raw e) == cert14RowKey j k.1) = true := by
      rw [beq_iff_eq]
      constructor
      · intro h
        have heq : e = fun a b => (cert14Gen j).2 a b +
            edgeRatioExp (dominoLe 4 4) (cert14Gen j).1 (domino44Equiv.symm k) a b :=
          funext fun a => funext fun b => h a b
        rw [heq, encodeExp44Raw_add (cert14Gen_unit j) (isUnitSkew44_edgeRatioExp _ _),
          encodeExp44Raw_cert14Gen, encodeExp44Raw_edgeRatioExp, hmask]
        rfl
      · intro hk
        unfold cert14RowKey cert14RowKeyNat monomKey36 at hk
        have hrm : encodeExp44Raw e =
            encodeExp44Raw (fun a b => (cert14Gen j).2 a b +
              edgeRatioExp (dominoLe 4 4) (cert14Gen j).1 (domino44Equiv.symm k) a b) := by
          rw [encodeExp44Raw_add (cert14Gen_unit j) (isUnitSkew44_edgeRatioExp _ _),
            encodeExp44Raw_cert14Gen, encodeExp44Raw_edgeRatioExp, hmask]
          unfold cert14MultCode cert14Spec
          omega
        have hb2 : IsBoundedSkew44 (fun a b => (cert14Gen j).2 a b +
            edgeRatioExp (dominoLe 4 4) (cert14Gen j).1 (domino44Equiv.symm k) a b) :=
          isBoundedSkew44_add (cert14Gen_unit j) (isUnitSkew44_edgeRatioExp (cert14Gen j).1 (domino44Equiv.symm k))
        have heq := encodeExp44Raw_inj hμ hb2 hrm
        intro a b; rw [heq]
    change _ = if isMax44 (cert14Spec j).1 k.1 then
        if (monomKey36 k.1 (encodeExp44Raw e) == cert14RowKey j k.1) = true then 1 else 0
      else if isAdd44 (cert14Spec j).1 k.1 then
        if (monomKey36 k.1 (encodeExp44Raw e) == cert14RowKey j k.1) = true then -1 else 0
      else 0
    rw [← hmask]
    by_cases hc : ∀ a b : DominoElem 4 4,
        e a b = (cert14Gen j).2 a b + edgeRatioExp (dominoLe 4 4) (cert14Gen j).1 (domino44Equiv.symm k) a b
    · rw [ite_eq_left hc]
      by_cases hmx : IsIdealMax (cert14Gen j).1 (domino44Equiv.symm k)
      · rw [ite_eq_left hmx, ite_eq_left ((isMax44_iff _ k).mpr hmx), ite_eq_left (hiff.mp hc)]
      · rw [ite_eq_right hmx, ite_eq_right (fun h => hmx ((isMax44_iff _ k).mp h))]
        by_cases had : IsAddable (cert14Gen j).1 (domino44Equiv.symm k)
        · rw [ite_eq_left had, ite_eq_left ((isAdd44_iff _ k).mpr had), ite_eq_left (hiff.mp hc)]
        · rw [ite_eq_right had, ite_eq_right (fun h => had ((isAdd44_iff _ k).mp h))]
    · rw [ite_eq_right hc]
      have hne := fun h => hc (hiff.mpr h)
      by_cases hmx : isMax44 (idealMask44 (cert14Gen j).1) k.1 = true
      · rw [ite_eq_left hmx, ite_eq_right hne]
      · rw [ite_eq_right hmx]
        by_cases had : isAdd44 (idealMask44 (cert14Gen j).1) k.1 = true
        · rw [ite_eq_left had, ite_eq_right hne]
        · rw [ite_eq_right had]

/-- **Proposition 7(3) (`4 × 4` 14-Term Degree-1 Local Laurent Primal Certificate):**
pure-kernel verification of the 14-term all-`(-1)` combination on `L(4, 4)` yielding nonnegative
coefficients everywhere, exactly 6 strictly positive monomials, and exact total positive weight `8`. -/
theorem domino4x4_localLaurent_primal_cert_proof :
    ∃ (S : Finset (LowerIdeal (dominoLe 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ)))
      (M : Finset (Option (DominoElem 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ))),
      S.card = 14 ∧
      (∀ g ∈ S, IsLocalLaurentMult (dominoLe 4 4) g.1 g.2) ∧
      (∀ μ, 0 ≤ ∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) ∧
      (∀ μ, (∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) ≠ 0 ↔ μ ∈ M) ∧
      M.card = 6 ∧
      (∑ μ ∈ M, ∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) = 8 := by
  classical
  have hgen_inj : Function.Injective cert14Gen := by
    intro j₁ j₂ h
    have hm1 := idealMask44_idealOfMask44 (cert14Spec j₁).1 (cert14_masks_valid j₁)
    have hm2 := idealMask44_idealOfMask44 (cert14Spec j₂).1 (cert14_masks_valid j₂)
    exact cert14_masks_inj (by dsimp only; rw [← hm1, ← hm2]; exact congrArg (fun g => idealMask44 g.1) h)
  let S := Finset.univ.image cert14Gen
  let M := Finset.univ.image posMonom44
  have hpos_bnd : ∀ i : Fin 6, IsBoundedSkew44 (posMonom44 i).2 := by
    intro i
    rcases h : posWit44 i with ⟨j, opt⟩
    simp only [posMonom44, h]
    cases opt with
    | none => exact isUnitSkew44_to_bounded (cert14Gen_unit j)
    | some x =>
      exact isBoundedSkew44_add (cert14Gen_unit j) (isUnitSkew44_edgeRatioExp (cert14Gen j).1 (domino44Equiv.symm x))
  have hpos_enc : ∀ i : Fin 6, encodeMonom44 (posMonom44 i) = posKey44 i := by
    intro i
    rcases h : posWit44 i with ⟨j, opt⟩
    simp only [posMonom44, posKey44, h]
    cases opt with
    | none =>
      unfold encodeMonom44; dsimp only
      rw [encodeExp44Raw_cert14Gen]
    | some x =>
      have hmask : idealMask44 (cert14Gen j).1 = (cert14Spec j).1 :=
        idealMask44_idealOfMask44 (cert14Spec j).1 (cert14_masks_valid j)
      unfold encodeMonom44 cert14RowKey cert14RowKeyNat; dsimp only
      simp only [Equiv.apply_symm_apply]
      rw [encodeExp44Raw_add (cert14Gen_unit j) (isUnitSkew44_edgeRatioExp _ _),
        encodeExp44Raw_cert14Gen, encodeExp44Raw_edgeRatioExp, hmask]
      rfl
  have hpos_inj : Function.Injective posMonom44 := by
    intro i₁ i₂ h
    exact cert14_touched_nonneg_and_pos.2.2.1 i₁ i₂ (by rw [← hpos_enc i₁, ← hpos_enc i₂, h])
  have hw_eq : ∀ μ, IsBoundedSkew44 μ.2 →
      (∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) =
        cert14WeightKey (encodeMonom44 μ) := by
    intro μ hμ
    rw [Finset.sum_image (fun a _ b _ h => hgen_inj h), cert14WeightKey_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [localLaurentCoeff_cert14_eq j hμ]
  have hw_unbnd : ∀ μ, ¬ IsBoundedSkew44 μ.2 →
      (∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) = 0 := by
    intro μ hnb
    refine Finset.sum_eq_zero fun g hg => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
    have hc0 : localLaurentCoeff (dominoLe 4 4) (cert14Gen j).1 (cert14Gen j).2 μ = 0 := by
      rcases μ with ⟨t, e⟩
      cases t with
      | none =>
        unfold localLaurentCoeff; dsimp only
        by_cases he : ∀ a b : DominoElem 4 4, e a b = (cert14Gen j).2 a b
        · exfalso; apply hnb
          have heq : e = (cert14Gen j).2 := funext fun a => funext fun b => he a b
          subst heq
          exact isUnitSkew44_to_bounded (cert14Gen_unit j)
        · rw [ite_eq_right he]
      | some x =>
        unfold localLaurentCoeff; dsimp only
        by_cases he : ∀ a b : DominoElem 4 4,
            e a b = (cert14Gen j).2 a b + edgeRatioExp (dominoLe 4 4) (cert14Gen j).1 x a b
        · exfalso; apply hnb
          have heq : e = fun a b => (cert14Gen j).2 a b + edgeRatioExp (dominoLe 4 4) (cert14Gen j).1 x a b :=
            funext fun a => funext fun b => he a b
          subst heq
          exact isBoundedSkew44_add (cert14Gen_unit j) (isUnitSkew44_edgeRatioExp (cert14Gen j).1 x)
        · rw [ite_eq_right he]
    rw [hc0, mul_zero]
  have hw_untouched : ∀ key, key ∉ touchedKeys44 → cert14WeightKey key = 0 := by
    intro key hnt
    rw [cert14WeightKey_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hc0 : cert14CoeffKey j key = 0 := by
      unfold cert14CoeffKey cert14CoeffKeyNat
      dsimp only
      by_cases h10 : (key % 16 == 10) = true
      · rw [ite_eq_left h10]
        by_cases hk10 : (key == monomKey36 10 (cert14MultCodeNat j.1)) = true
        · rw [ite_eq_left hk10]
          have heq : key = monomKey36 10 (cert14MultCode j) := beq_iff_eq.mp hk10
          subst heq
          by_cases h5 : idealCard36 (cert14Spec j).1 = 5
          · change (10 : ℤ) - 2 * Int.ofNat (idealCard36 (cert14Spec j).1) = 0
            rw [h5]; decide
          · exact absurd ((cert14_all_emitted_in_touched j).1 h5) hnt
        · rw [ite_eq_right hk10]
      · rw [ite_eq_right h10]
        by_cases hlt : key % 16 < 10
        · rw [ite_eq_left hlt]
          by_cases hmx : isMax44 (cert14SpecNat j.1).1 (key % 16) = true
          · rw [ite_eq_left hmx]
            by_cases hk : (key == cert14RowKeyNat j.1 (key % 16)) = true
            · have heq : key = cert14RowKey j (key % 16) := beq_iff_eq.mp hk
              have hmem := (cert14_all_emitted_in_touched j).2 ⟨key % 16, hlt⟩ (Or.inl hmx)
              exact absurd (heq.symm ▸ hmem) hnt
            · rw [ite_eq_right hk]
          · rw [ite_eq_right hmx]
            by_cases had : isAdd44 (cert14SpecNat j.1).1 (key % 16) = true
            · rw [ite_eq_left had]
              by_cases hk : (key == cert14RowKeyNat j.1 (key % 16)) = true
              · have heq : key = cert14RowKey j (key % 16) := beq_iff_eq.mp hk
                have hmem := (cert14_all_emitted_in_touched j).2 ⟨key % 16, hlt⟩ (Or.inr had)
                exact absurd (heq.symm ▸ hmem) hnt
              · rw [ite_eq_right hk]
            · rw [ite_eq_right had]
        · rw [ite_eq_right hlt]
    rw [hc0, mul_zero]
  refine ⟨S, M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hgen_inj, Finset.card_univ, Fintype.card_fin]
  · intro g hg
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
    unfold cert14Gen
    dsimp only
    by_cases hr : (cert14Spec j).2 = true
    · rw [ite_eq_left hr]
      obtain ⟨h9, h7, hinc⟩ := cert14_r79_valid j hr
      have hmask := idealMask44_idealOfMask44 (cert14Spec j).1 (cert14_masks_valid j)
      simp only [Bool.or_eq_true] at h9 h7
      rw [← hmask] at h9 h7
      refine Or.inr (Or.inr ⟨domino44Equiv.symm ⟨9, by omega⟩, domino44Equiv.symm ⟨7, by omega⟩, ?_, ?_, ?_, ?_, rfl⟩)
      · rcases h9 with h | h
        · exact Or.inl ((hasBit_idealMask44 _ ⟨9, by omega⟩).mp h)
        · exact Or.inr ((isAdd44_iff _ ⟨9, by omega⟩).mp h)
      · rcases h7 with h | h
        · exact Or.inl ((hasBit_idealMask44 _ ⟨7, by omega⟩).mp h)
        · exact Or.inr ((isAdd44_iff _ ⟨7, by omega⟩).mp h)
      · exact ((incomp44_iff (domino44Equiv.symm ⟨9, by omega⟩) (domino44Equiv.symm ⟨7, by omega⟩)).mpr
          (by simpa using hinc)).1
      · exact ((incomp44_iff (domino44Equiv.symm ⟨9, by omega⟩) (domino44Equiv.symm ⟨7, by omega⟩)).mpr
          (by simpa using hinc)).2
    · rw [ite_eq_right hr]; exact Or.inl rfl
  · intro μ
    by_cases hμ : IsBoundedSkew44 μ.2
    · rw [hw_eq μ hμ]
      by_cases ht : encodeMonom44 μ ∈ touchedKeys44
      · exact cert14_touched_nonneg_and_pos.1 _ ht
      · rw [hw_untouched _ ht]
    · rw [hw_unbnd μ hμ]
  · intro μ
    constructor
    · intro hne
      have hμ : IsBoundedSkew44 μ.2 := by
        by_contra hnb; exact hne (hw_unbnd μ hnb)
      rw [hw_eq μ hμ] at hne
      have ht : encodeMonom44 μ ∈ touchedKeys44 := by
        by_contra hnt; exact hne (hw_untouched _ hnt)
      obtain ⟨i, hi⟩ := (cert14_touched_nonneg_and_pos.2.1 _ ht).mp hne
      have heq : posMonom44 i = μ :=
        encodeMonom44_inj (hpos_bnd i) hμ ((hpos_enc i).trans hi)
      rw [← heq]
      exact Finset.mem_image_of_mem posMonom44 (Finset.mem_univ i)
    · intro hmem
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      rw [hw_eq (posMonom44 i) (hpos_bnd i), hpos_enc i]
      have ht : posKey44 i ∈ touchedKeys44 := (posKey44_eq i).symm ▸ posKey44Val_mem i
      exact (cert14_touched_nonneg_and_pos.2.1 _ ht).mpr ⟨i, rfl⟩
  · rw [Finset.card_image_of_injective _ hpos_inj, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.sum_image (fun a _ b _ h => hpos_inj h)]
    have hcongr :
        ∑ i : Fin 6, ∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 (posMonom44 i) =
          ∑ i : Fin 6, cert14WeightKey (posKey44 i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw_eq (posMonom44 i) (hpos_bnd i), hpos_enc i]
    rw [hcongr, sum_fin6]
    exact cert14_touched_nonneg_and_pos.2.2.2

end Primal44

end DominoLefschetz
