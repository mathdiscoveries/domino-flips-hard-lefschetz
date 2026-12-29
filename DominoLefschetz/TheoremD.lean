/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.Defs
public import DominoLefschetz.TheoremA

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Lemma D1 (Universal 4-Cube Identity), Theorem D (`4 × 4` Strictly Positive `sl_2` No-Go),
# and Non-Vacuity `{2, 5, 6}` Witness on `3 × 4`

This module proves unconditionally:
1. **Universal Diagonal `(D)` & Square Rule `(S)` (`coverSl2_diag_eq`, `coverSl2_square_rule`):**
   Over any commutative ring `R`, any cover-supported `sl_2` triple `(E, F, H)` on `OrderIdeal P`
   has edge products `π(I, J) = E J I * F I J` satisfying the diagonal balance law `(D)` and
   every 2-cube multiplicative diamond equation `(S)`.
2. **3-Cube Monomial Cross-Ratio Identity (`three_cube_cross_ratio`) & Lemma D1
   (`lemma_D1_four_cube`, `lemma_D1_two_cube`):**
   Over any linear ordered field `R` (`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`),
   for any cover-supported `sl_2` triple `(E, F)` with `π > 0` on all cover edges and any
   Boolean 4-cube `K₀ + 2^{a,b,c,d} ⊆ OrderIdeal P`, all 16 transversal-incident interior `π`-terms cancel in the
   positive linear combination:
   `r_ac * r_bd * ext({a,b}) + ext({c,d}) + r_bd * ext({b,c}) + r_ac * ext({a,d}) =`
   `(2 * (|K₀| + 2) - |P|) * (1 + r_ac) * (1 + r_bd)`.
3. **Theorem D (`theorem_D_no_pos_cover_sl2_4x4` / `theorem_D_no_pos_cover_sl2_4x4_rat`):**
   On `OrderIdeal (DominoPoset 4 4)`, **NO** cover-supported `sl_2` triple `(E, F, H)` over any
   linear ordered field `R` (in particular `ℚ` or `ℝ`) satisfies `E J I * F I J > 0` on every
   Hasse cover edge `I ⋖ J`.
4. **Non-Vacuity Certification (`sl2_pos_witness_3x4`):**
   Milestone 1's explicit rational cover-supported `sl_2` triple `(witnessE_3x4, witnessF_3x4)`
   on `OrderIdeal (DominoPoset 3 4)` is verified by pure kernel `decide` to satisfy the **exact
   same** predicate `IsCoverSl2Triple E F ∧ ∀ I J, Covers I J → 0 < E J I * F I J`, with edge
   products strictly in `{2, 5, 6}`.
-/

@[expose] public section

namespace DominoLefschetz

open Finset OrderIdeal

/-! ## 1. Edge Products, Diagonal Equation `(D)`, and Square Rule `(S)` -/

section EdgeProducts

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- Edge product `π(I, J) = E J I * F I J` along a Hasse cover edge `I ⋖ J`. -/
def edgeProd {R : Type*} [Mul R]
    (E F : Matrix (OrderIdeal P) (OrderIdeal P) R) (I J : OrderIdeal P) : R :=
  E J I * F I J

/-- **Diagonal Equation `(D)`:** For any cover-supported `sl_2` triple `(E, F)` over a
commutative ring `R`, at every ideal `I`, the sum of incoming lower-cover edge products minus
outgoing upper-cover edge products equals `2 |I| - |P|`. -/
theorem coverSl2_diag_eq {R : Type*} [CommRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (I : OrderIdeal P) :
    (∑ M ∈ Finset.univ.filter (fun M => Covers M I), edgeProd E F M I) -
      (∑ N ∈ Finset.univ.filter (fun N => Covers I N), edgeProd E F I N) =
      2 * (I.card : R) - (Fintype.card P : R) := by
  obtain ⟨hE, hF, hcomm⟩ := htriple
  have hdiag := hcomm I I
  simp only [↓reduceIte, Matrix.sub_apply] at hdiag
  have hEF : (E * F) I I = ∑ M ∈ Finset.univ.filter (fun M => Covers M I), edgeProd E F M I := by
    rw [Matrix.mul_apply, sum_filter]
    refine Finset.sum_congr rfl fun M _ => ?_
    split_ifs with hcov
    · rfl
    · by_cases hEM : E I M = 0
      · simp [hEM]
      · exact absurd (hE I M hEM) hcov
  have hFE : (F * E) I I = ∑ N ∈ Finset.univ.filter (fun N => Covers I N), edgeProd E F I N := by
    rw [Matrix.mul_apply, sum_filter]
    refine Finset.sum_congr rfl fun N _ => ?_
    split_ifs with hcov
    · exact mul_comm (F I N) (E N I)
    · by_cases hFN : F I N = 0
      · simp [hFN]
      · exact absurd (hF I N hFN) hcov
  rw [← hdiag, hEF, hFE]

/-- Off-diagonal diamond relation `(E * F - F * E) (K + x) (K + y) = 0`:
`E (K + x) K * F K (K + y) = F (K + x) (K + x + y) * E (K + x + y) (K + y)`. -/
theorem coverSl2_offdiag_diamond {R : Type*} [CommRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (K : OrderIdeal P) {x y : P} (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y) :
    let Kx := K.ins x hx
    let Ky := K.ins y hy
    let Kxy := Kx.ins y (addable_ins_of_ne hx hy hxy)
    E Kx K * F K Ky = F Kx Kxy * E Kxy Ky := by
  intro Kx Ky Kxy
  obtain ⟨hE, hF, hcomm⟩ := htriple
  have hne : Kx ≠ Ky := by
    intro heq
    have hxKy : x ∈ Ky.carrier := by rw [← heq]; exact mem_insert_self x K.carrier
    rcases mem_insert.mp hxKy with rfl | hxK
    · exact hxy rfl
    · exact hx.1 hxK
  have hoff := hcomm Kx Ky
  simp only [hne, ↓reduceIte, Matrix.sub_apply] at hoff
  have h1 : (E * F) Kx Ky = E Kx K * F K Ky := by
    rw [Matrix.mul_apply, Finset.sum_eq_single K]
    · intro M _ hMK
      by_cases hEM : E Kx M = 0
      · simp [hEM]
      · by_cases hFM : F M Ky = 0
        · simp [hFM]
        · exfalso
          have hc1 := hE Kx M hEM
          have hc2 := hF M Ky hFM
          have hsub : M.carrier ⊆ K.carrier := by
            intro z hzM
            rcases mem_insert.mp (hc1.1.subset hzM) with rfl | hzK
            · rcases mem_insert.mp (hc2.1.subset hzM) with rfl | hzK'
              · exact absurd rfl hxy
              · exact hzK'
            · exact hzK
          have hcard : M.carrier.card = K.carrier.card := by
            have e1 := hc1.2
            have e2 : Kx.card = K.card + 1 := card_ins K x hx
            change M.card = K.card
            omega
          exact hMK (OrderIdeal.ext (eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)))
    · exact fun h => absurd (mem_univ K) h
  have h2 : (F * E) Kx Ky = F Kx Kxy * E Kxy Ky := by
    rw [Matrix.mul_apply, Finset.sum_eq_single Kxy]
    · intro N _ hNKxy
      by_cases hFN : F Kx N = 0
      · simp [hFN]
      · by_cases hEN : E N Ky = 0
        · simp [hEN]
        · exfalso
          have hc1 := hF Kx N hFN
          have hc2 := hE N Ky hEN
          have hsub : Kxy.carrier ⊆ N.carrier := by
            intro z hz
            have hz' : z ∈ insert y (insert x K.carrier) := hz
            simp only [mem_insert] at hz'
            rcases hz' with hzy | hzx | hzK
            · subst hzy; exact hc2.1.subset (mem_insert_self _ K.carrier)
            · subst hzx; exact hc1.1.subset (mem_insert_self _ K.carrier)
            · exact hc1.1.subset (mem_insert_of_mem hzK)
          have hcard : N.carrier.card = Kxy.carrier.card := by
            have e1 := hc1.2
            have e2 : Kx.card = K.card + 1 := card_ins K x hx
            have e3 : Kxy.card = Kx.card + 1 := card_ins Kx y _
            change N.card = Kxy.card
            omega
          exact hNKxy (OrderIdeal.ext (eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm)
    · exact fun h => absurd (mem_univ Kxy) h
  rw [h1, h2, sub_eq_zero] at hoff
  exact hoff

/-- **Square Rule `(S)` (`coverSl2_square_rule`):**
Over any commutative ring `R`, on every 2-cube `K, K+x, K+y, K+x+y`,
`π(K, K+x) * π(K, K+y) = π(K+y, K+x+y) * π(K+x, K+x+y)`. -/
theorem coverSl2_square_rule {R : Type*} [CommRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (K : OrderIdeal P) {x y : P} (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y) :
    let Kx := K.ins x hx
    let Ky := K.ins y hy
    let Kxy := Kx.ins y (addable_ins_of_ne hx hy hxy)
    edgeProd E F K Kx * edgeProd E F K Ky = edgeProd E F Ky Kxy * edgeProd E F Kx Kxy := by
  intro Kx Ky Kxy
  have h1 : E Kx K * F K Ky = F Kx Kxy * E Kxy Ky := coverSl2_offdiag_diamond htriple K hx hy hxy
  have h2 : E Ky K * F K Kx =
      F Ky ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) *
        E ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) Kx :=
    coverSl2_offdiag_diamond htriple K hy hx hxy.symm
  have hKxy_eq : (K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm) = Kxy :=
    ins_comm_ideal hy hx hxy.symm
  rw [hKxy_eq] at h2
  simp only [edgeProd]
  calc
    (E Kx K * F K Kx) * (E Ky K * F K Ky)
      = (E Kx K * F K Ky) * (E Ky K * F K Kx) := by ring
    _ = (F Kx Kxy * E Kxy Ky) * (F Ky Kxy * E Kxy Kx) := by rw [h1, h2]
    _ = (E Kxy Ky * F Ky Kxy) * (E Kxy Kx * F Kx Kxy) := by ring

end EdgeProducts

/-! ## 2. Boolean Cubes `K₀ + 2^C` and Lemma D1 (Universal 4-Cube & 2-Cube Identities) -/

section FourCube

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- Total Boolean-cube embedding `S ↦ K₀ ∪ (S ∩ C)` into `OrderIdeal P` for `C ⊆ addables(K₀)`.
Intersecting with `C` avoids dependent subset proof obligations while matching `K₀ ∪ S` for every
`S ⊆ C`. -/
def cubeIdeal (K₀ : OrderIdeal P) (C : Finset P) (hC : ∀ x ∈ C, K₀.addable x)
    (S : Finset P) : OrderIdeal P where
  carrier := K₀.carrier ∪ (S ∩ C)
  isLower := fun z w hw hzw => by
    rcases mem_union.mp hw with hwK | hwSC
    · exact mem_union_left _ (K₀.isLower hwK hzw)
    · rcases eq_or_lt_of_le hzw with rfl | hlt
      · exact mem_union_right _ hwSC
      · exact mem_union_left _ ((hC w (mem_inter.mp hwSC).2).2 z hlt)

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem cubeIdeal_carrier_of_subset (K₀ : OrderIdeal P) {C : Finset P}
    (hC : ∀ x ∈ C, K₀.addable x) {S : Finset P} (hS : S ⊆ C) :
    (cubeIdeal K₀ C hC S).carrier = K₀.carrier ∪ S := by
  simp [cubeIdeal, inter_eq_left.mpr hS]

omit [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem cubeIdeal_disjoint (K₀ : OrderIdeal P) {C : Finset P}
    (hC : ∀ x ∈ C, K₀.addable x) {S : Finset P} (hS : S ⊆ C) :
    Disjoint K₀.carrier S :=
  disjoint_left.mpr fun z hzK hzS => (hC z (hS hzS)).1 hzK

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem cubeIdeal_card_of_subset (K₀ : OrderIdeal P) {C : Finset P}
    (hC : ∀ x ∈ C, K₀.addable x) {S : Finset P} (hS : S ⊆ C) :
    (cubeIdeal K₀ C hC S).card = K₀.card + S.card := by
  change (cubeIdeal K₀ C hC S).carrier.card = _
  rw [cubeIdeal_carrier_of_subset K₀ hC hS]
  exact card_union_of_disjoint (cubeIdeal_disjoint K₀ hC hS)

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem cubeIdeal_addable (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ x ∈ C, K₀.addable x)
    {S : Finset P} (hS : S ⊆ C) {x : P} (hxC : x ∈ C) (hxS : x ∉ S) :
    (cubeIdeal K₀ C hC S).addable x := by
  refine ⟨?_, fun z hzx => ?_⟩
  · rw [← mem_carrier, cubeIdeal_carrier_of_subset K₀ hC hS, mem_union]
    rintro (hxK | hx_in)
    · exact (hC x hxC).1 hxK
    · exact hxS hx_in
  · rw [← mem_carrier, cubeIdeal_carrier_of_subset K₀ hC hS]
    exact mem_union_left _ ((hC x hxC).2 z hzx)

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem cubeIdeal_ins_eq (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ x ∈ C, K₀.addable x)
    {S : Finset P} (hS : S ⊆ C) {x : P} (hxC : x ∈ C) (hxS : x ∉ S) :
    (cubeIdeal K₀ C hC S).ins x (cubeIdeal_addable K₀ hC hS hxC hxS) =
      cubeIdeal K₀ C hC (insert x S) := by
  ext z
  have hins_sub : insert x S ⊆ C := insert_subset_iff.mpr ⟨hxC, hS⟩
  simp only [ins_carrier, cubeIdeal_carrier_of_subset K₀ hC hS,
    cubeIdeal_carrier_of_subset K₀ hC hins_sub, mem_insert, mem_union]
  tauto

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem cubeIdeal_isMaximal (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ x ∈ C, K₀.addable x)
    {S : Finset P} (hS : S ⊆ C) {x : P} (hxS : x ∈ S) :
    (cubeIdeal K₀ C hC S).isMaximal x := by
  refine ⟨?_, fun y hy hxy => ?_⟩
  · rw [← mem_carrier, cubeIdeal_carrier_of_subset K₀ hC hS]
    exact mem_union_right _ hxS
  · rw [← mem_carrier, cubeIdeal_carrier_of_subset K₀ hC hS, mem_union] at hy
    rcases hy with hyK | hyS
    · exact (hC x (hS hxS)).1 (K₀.isLower hyK hxy.le)
    · exact (hC x (hS hxS)).1 ((hC y (hS hyS)).2 x hxy)

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem cubeIdeal_erase_eq (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ x ∈ C, K₀.addable x)
    {S : Finset P} (hS : S ⊆ C) {x : P} (hxS : x ∈ S) :
    (cubeIdeal K₀ C hC S).eraseMax x (cubeIdeal_isMaximal K₀ hC hS hxS) =
      cubeIdeal K₀ C hC (S.erase x) := by
  ext z
  have hxK : x ∉ K₀.carrier := (hC x (hS hxS)).1
  have her_sub : S.erase x ⊆ C := Subset.trans (erase_subset x S) hS
  rw [eraseMax_carrier, cubeIdeal_carrier_of_subset K₀ hC hS,
    cubeIdeal_carrier_of_subset K₀ hC her_sub]
  simp only [mem_erase, mem_union]
  constructor
  · rintro ⟨hne, hzK | hzS⟩
    · exact Or.inl hzK
    · exact Or.inr ⟨hne, hzS⟩
  · rintro (hzK | ⟨hne, hzS⟩)
    · exact ⟨fun hzx => hxK (hzx ▸ hzK), Or.inl hzK⟩
    · exact ⟨hne, Or.inr hzS⟩

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem cubeIdeal_covers (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ x ∈ C, K₀.addable x)
    {S : Finset P} (hS : S ⊆ C) {x : P} (hxC : x ∈ C) (hxS : x ∉ S) :
    Covers (cubeIdeal K₀ C hC S) (cubeIdeal K₀ C hC (insert x S)) := by
  rw [← cubeIdeal_ins_eq K₀ hC hS hxC hxS]
  exact covers_ins _ x _

/-- Exterior diagonal contribution `ext(S)` at vertex `K₀ ∪ S` of a Boolean cube `K₀ + 2^C`:
incoming edge products from lower covers outside `K₀ + 2^C` minus outgoing edge products to
upper covers outside `K₀ + 2^C`. -/
def cubeExt {R : Type*} [CommRing R]
    (E F : Matrix (OrderIdeal P) (OrderIdeal P) R)
    (K₀ : OrderIdeal P) (C : Finset P) (hC : ∀ x ∈ C, K₀.addable x) (S : Finset P) : R :=
  let IS := cubeIdeal K₀ C hC S
  (∑ M ∈ Finset.univ.filter (fun M => Covers M IS ∧
      ∀ x ∈ S, M ≠ cubeIdeal K₀ C hC (S.erase x)),
    edgeProd E F M IS) -
  (∑ N ∈ Finset.univ.filter (fun N => Covers IS N ∧
      ∀ x ∈ C \ S, N ≠ cubeIdeal K₀ C hC (insert x S)),
    edgeProd E F IS N)

/-- Splitting the diagonal balance equation `(D)` at `K₀ ∪ S` (`S ⊆ C`) into interior cube edges
(`x ∈ S` down, `x ∈ C \ S` up) plus `cubeExt`. -/
theorem cubeIdeal_diag_split {R : Type*} [CommRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ x ∈ C, K₀.addable x)
    {S : Finset P} (hS : S ⊆ C) :
    let IS := cubeIdeal K₀ C hC S
    (∑ x ∈ S, edgeProd E F (cubeIdeal K₀ C hC (S.erase x)) IS) -
      (∑ x ∈ C \ S, edgeProd E F IS (cubeIdeal K₀ C hC (insert x S))) +
      cubeExt E F K₀ C hC S =
      2 * ((K₀.card + S.card : ℕ) : R) - (Fintype.card P : R) := by
  intro IS
  have hdiag := coverSl2_diag_eq htriple IS
  rw [cubeIdeal_card_of_subset K₀ hC hS] at hdiag
  let lowAll := Finset.univ.filter (fun M => Covers M IS)
  let lowExt := Finset.univ.filter (fun M => Covers M IS ∧
      ∀ x ∈ S, M ≠ cubeIdeal K₀ C hC (S.erase x))
  let lowInt := Finset.univ.filter (fun M => Covers M IS ∧
      ¬ ∀ x ∈ S, M ≠ cubeIdeal K₀ C hC (S.erase x))
  have hlow_split : (∑ M ∈ lowAll, edgeProd E F M IS) =
      (∑ M ∈ lowInt, edgeProd E F M IS) + (∑ M ∈ lowExt, edgeProd E F M IS) := by
    rw [← sum_union (disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2)]
    congr 1
    ext M
    dsimp only [lowAll, lowInt, lowExt]
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hlow_bij : (∑ x ∈ S, edgeProd E F (cubeIdeal K₀ C hC (S.erase x)) IS) =
      ∑ M ∈ lowInt, edgeProd E F M IS := by
    refine Finset.sum_bij (fun x _ => cubeIdeal K₀ C hC (S.erase x)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hxS
      have hcov : Covers (cubeIdeal K₀ C hC (S.erase x)) IS := by
        rw [← cubeIdeal_erase_eq K₀ hC hS hxS]
        exact covers_eraseMax IS x (cubeIdeal_isMaximal K₀ hC hS hxS)
      exact mem_filter.mpr ⟨mem_univ _, hcov, fun hall => hall x hxS rfl⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      by_contra hne
      have hx₁_in : x₁ ∈ (cubeIdeal K₀ C hC (S.erase x₂)).carrier := by
        rw [cubeIdeal_carrier_of_subset K₀ hC (Subset.trans (erase_subset x₂ S) hS)]
        exact mem_union_right _ (mem_erase.mpr ⟨hne, hx₁⟩)
      rw [← heq, cubeIdeal_carrier_of_subset K₀ hC (Subset.trans (erase_subset x₁ S) hS)] at hx₁_in
      rcases mem_union.mp hx₁_in with hx₁K | hx₁_er
      · exact (hC x₁ (hS hx₁)).1 hx₁K
      · exact notMem_erase x₁ S hx₁_er
    · intro M hM
      obtain ⟨_, hnot⟩ := (mem_filter.mp hM).2
      push Not at hnot
      obtain ⟨x, hxS, hMeq⟩ := hnot
      exact ⟨x, hxS, hMeq.symm⟩
  let upAll := Finset.univ.filter (fun N => Covers IS N)
  let upExt := Finset.univ.filter (fun N => Covers IS N ∧
      ∀ x ∈ C \ S, N ≠ cubeIdeal K₀ C hC (insert x S))
  let upInt := Finset.univ.filter (fun N => Covers IS N ∧
      ¬ ∀ x ∈ C \ S, N ≠ cubeIdeal K₀ C hC (insert x S))
  have hup_split : (∑ N ∈ upAll, edgeProd E F IS N) =
      (∑ N ∈ upInt, edgeProd E F IS N) + (∑ N ∈ upExt, edgeProd E F IS N) := by
    rw [← sum_union (disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2)]
    congr 1
    ext N
    dsimp only [upAll, upInt, upExt]
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hup_bij : (∑ x ∈ C \ S, edgeProd E F IS (cubeIdeal K₀ C hC (insert x S))) =
      ∑ N ∈ upInt, edgeProd E F IS N := by
    refine Finset.sum_bij (fun x _ => cubeIdeal K₀ C hC (insert x S)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hxCS
      obtain ⟨hxC, hxS⟩ := mem_sdiff.mp hxCS
      exact mem_filter.mpr ⟨mem_univ _, cubeIdeal_covers K₀ hC hS hxC hxS,
        fun hall => hall x hxCS rfl⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hx₁C, hx₁S⟩ := mem_sdiff.mp hx₁
      obtain ⟨hx₂C, _⟩ := mem_sdiff.mp hx₂
      have hx₁_in : x₁ ∈ (cubeIdeal K₀ C hC (insert x₂ S)).carrier := by
        rw [← heq, cubeIdeal_carrier_of_subset K₀ hC (insert_subset_iff.mpr ⟨hx₁C, hS⟩)]
        exact mem_union_right _ (mem_insert_self x₁ S)
      rw [cubeIdeal_carrier_of_subset K₀ hC (insert_subset_iff.mpr ⟨hx₂C, hS⟩)] at hx₁_in
      rcases mem_union.mp hx₁_in with hx₁K | hx₁_ins
      · exact absurd hx₁K (hC x₁ hx₁C).1
      · rcases mem_insert.mp hx₁_ins with rfl | hx₁_in_S
        · rfl
        · exact absurd hx₁_in_S hx₁S
    · intro N hN
      obtain ⟨_, hnot⟩ := (mem_filter.mp hN).2
      push Not at hnot
      obtain ⟨x, hxCS, hNeq⟩ := hnot
      exact ⟨x, hxCS, hNeq.symm⟩
  rw [hlow_bij, hup_bij]
  change (∑ M ∈ lowInt, edgeProd E F M IS) - (∑ N ∈ upInt, edgeProd E F IS N) +
    ((∑ M ∈ lowExt, edgeProd E F M IS) - (∑ N ∈ upExt, edgeProd E F IS N)) = _
  change (∑ M ∈ lowAll, edgeProd E F M IS) - (∑ N ∈ upAll, edgeProd E F IS N) = _ at hdiag
  rw [hlow_split, hup_split] at hdiag
  rw [← hdiag]
  ring

/-- Square rule specialized to a 2-face `(S, x, y)` inside `cubeIdeal K₀ C hC`. -/
theorem cubeIdeal_square {R : Type*} [CommRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ z ∈ C, K₀.addable z)
    {S : Finset P} (hS : S ⊆ C) {x y : P}
    (hxC : x ∈ C) (hyC : y ∈ C) (hxS : x ∉ S) (hyS : y ∉ S) (hxy : x ≠ y) :
    edgeProd E F (cubeIdeal K₀ C hC S) (cubeIdeal K₀ C hC (insert x S)) *
      edgeProd E F (cubeIdeal K₀ C hC S) (cubeIdeal K₀ C hC (insert y S)) =
      edgeProd E F (cubeIdeal K₀ C hC (insert y S)) (cubeIdeal K₀ C hC (insert x (insert y S))) *
      edgeProd E F (cubeIdeal K₀ C hC (insert x S)) (cubeIdeal K₀ C hC (insert x (insert y S))) := by
  let IS := cubeIdeal K₀ C hC S
  have hx := cubeIdeal_addable K₀ hC hS hxC hxS
  have hy := cubeIdeal_addable K₀ hC hS hyC hyS
  have hsq := coverSl2_square_rule htriple IS hx hy hxy
  have hIx : IS.ins x hx = cubeIdeal K₀ C hC (insert x S) :=
    cubeIdeal_ins_eq K₀ hC hS hxC hxS
  have hIy : IS.ins y hy = cubeIdeal K₀ C hC (insert y S) :=
    cubeIdeal_ins_eq K₀ hC hS hyC hyS
  have hIxy : (IS.ins x hx).ins y (addable_ins_of_ne hx hy hxy) =
      cubeIdeal K₀ C hC (insert x (insert y S)) := by
    ext z
    have hxy_sub : insert x (insert y S) ⊆ C :=
      insert_subset_iff.mpr ⟨hxC, insert_subset_iff.mpr ⟨hyC, hS⟩⟩
    rw [ins_carrier, ins_carrier]
    dsimp only [IS]
    rw [cubeIdeal_carrier_of_subset K₀ hC hS, cubeIdeal_carrier_of_subset K₀ hC hxy_sub]
    simp only [mem_insert, mem_union]
    tauto
  dsimp only at hsq
  rw [hIxy, hIx, hIy] at hsq
  exact hsq

/-- **3-Cube Monomial Cross-Ratio Identity (`three_cube_cross_ratio`):**
Over any linear ordered commutative ring with `π > 0` on cover edges, the 6 square-face equations
on a 3-cube `{x, y, z}` force `π({y, z}, x) * π(∅, x) = π({y}, x) * π({z}, x)`. -/
theorem three_cube_cross_ratio {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < edgeProd E F I J)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
    {x y z : P} (hxC : x ∈ C) (hyC : y ∈ C) (hzC : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    edgeProd E F (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
      edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) =
      edgeProd E F (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
      edgeProd E F (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z}) := by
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
  have e1 : edgeProd E F I0 Ix * edgeProd E F I0 Iy = edgeProd E F Iy Ixy * edgeProd E F Ix Ixy :=
    cubeIdeal_square htriple K₀ hC (empty_subset C) hxC hyC (notMem_empty x) (notMem_empty y) hxy
  have e2 : edgeProd E F Iz Ixz * edgeProd E F Iz Iyz =
      edgeProd E F Iyz Ixyz * edgeProd E F Ixz Ixyz := by
    simpa only [eq_zy, eq_xzy] using
      cubeIdeal_square htriple K₀ hC (singleton_subset_iff.mpr hzC) hxC hyC
        (by simp [hxz]) (by simp [hyz]) hxy
  have e3 : edgeProd E F I0 Ix * edgeProd E F I0 Iz = edgeProd E F Iz Ixz * edgeProd E F Ix Ixz :=
    cubeIdeal_square htriple K₀ hC (empty_subset C) hxC hzC (notMem_empty x) (notMem_empty z) hxz
  have e4 : edgeProd E F Iy Ixy * edgeProd E F Iy Iyz =
      edgeProd E F Iyz Ixyz * edgeProd E F Ixy Ixyz := by
    simpa only [eq_zy, eq_xzy] using
      cubeIdeal_square htriple K₀ hC (singleton_subset_iff.mpr hyC) hxC hzC
        (by simp [hxy]) (by simp [hyz.symm]) hxz
  have e5 : edgeProd E F I0 Iy * edgeProd E F I0 Iz = edgeProd E F Iz Iyz * edgeProd E F Iy Iyz :=
    cubeIdeal_square htriple K₀ hC (empty_subset C) hyC hzC (notMem_empty y) (notMem_empty z) hyz
  have e6 : edgeProd E F Ix Ixy * edgeProd E F Ix Ixz =
      edgeProd E F Ixz Ixyz * edgeProd E F Ixy Ixyz := by
    simpa only [eq_yx, eq_zx, eq_yxz, eq_zxy] using
      cubeIdeal_square htriple K₀ hC (singleton_subset_iff.mpr hxC) hyC hzC
        (by simp [hxy.symm]) (by simp [hxz.symm]) hyz
  have p_0x : 0 < edgeProd E F I0 Ix :=
    hpos _ _ (cubeIdeal_covers K₀ hC (empty_subset C) hxC (notMem_empty x))
  have p_0y : 0 < edgeProd E F I0 Iy :=
    hpos _ _ (cubeIdeal_covers K₀ hC (empty_subset C) hyC (notMem_empty y))
  have p_0z : 0 < edgeProd E F I0 Iz :=
    hpos _ _ (cubeIdeal_covers K₀ hC (empty_subset C) hzC (notMem_empty z))
  have p_xy : 0 < edgeProd E F Ix Ixy := by
    have hc := cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hxC) hyC (by simp [hxy.symm])
    rw [eq_yx] at hc; exact hpos _ _ hc
  have p_yx : 0 < edgeProd E F Iy Ixy :=
    hpos _ _ (cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hyC) hxC (by simp [hxy]))
  have p_xz : 0 < edgeProd E F Ix Ixz := by
    have hc := cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hxC) hzC (by simp [hxz.symm])
    rw [eq_zx] at hc; exact hpos _ _ hc
  have p_zx : 0 < edgeProd E F Iz Ixz :=
    hpos _ _ (cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hzC) hxC (by simp [hxz]))
  have p_yz : 0 < edgeProd E F Iy Iyz := by
    have hc := cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hyC) hzC (by simp [hyz.symm])
    rw [eq_zy] at hc; exact hpos _ _ hc
  have p_zy : 0 < edgeProd E F Iz Iyz :=
    hpos _ _ (cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hzC) hyC (by simp [hyz]))
  have p_xyz_y : 0 < edgeProd E F Ixz Ixyz := by
    have hc := cubeIdeal_covers K₀ hC
      (insert_subset_iff.mpr ⟨hxC, singleton_subset_iff.mpr hzC⟩) hyC (by simp [hyz, hxy.symm])
    rw [eq_yxz] at hc; exact hpos _ _ hc
  have p_xyz_z : 0 < edgeProd E F Ixy Ixyz := by
    have hc := cubeIdeal_covers K₀ hC
      (insert_subset_iff.mpr ⟨hxC, singleton_subset_iff.mpr hyC⟩) hzC
      (by simp [hxz.symm, hyz.symm])
    rw [eq_zxy] at hc; exact hpos _ _ hc
  have p_xyz_x : 0 < edgeProd E F Iyz Ixyz :=
    hpos _ _ (cubeIdeal_covers K₀ hC
      (insert_subset_iff.mpr ⟨hyC, singleton_subset_iff.mpr hzC⟩) hxC (by simp [hxy, hxz]))
  let A := edgeProd E F Iyz Ixyz * edgeProd E F I0 Ix
  let B := edgeProd E F Iy Ixy * edgeProd E F Iz Ixz
  let M := edgeProd E F Iz Iyz * edgeProd E F Iy Iyz * edgeProd E F Ixz Ixyz *
    edgeProd E F Ixy Ixyz * edgeProd E F Ix Ixy * edgeProd E F Ix Ixz *
    edgeProd E F I0 Iy * edgeProd E F I0 Iz
  have hM_pos : 0 < M := by positivity
  have hsq_M : A ^ 2 * M = B ^ 2 * M := by
    change (edgeProd E F Iyz Ixyz * edgeProd E F I0 Ix) ^ 2 * _ =
      (edgeProd E F Iy Ixy * edgeProd E F Iz Ixz) ^ 2 * _
    calc
      (edgeProd E F Iyz Ixyz * edgeProd E F I0 Ix) ^ 2 *
          (edgeProd E F Iz Iyz * edgeProd E F Iy Iyz * edgeProd E F Ixz Ixyz *
            edgeProd E F Ixy Ixyz * edgeProd E F Ix Ixy * edgeProd E F Ix Ixz *
            edgeProd E F I0 Iy * edgeProd E F I0 Iz)
        = (edgeProd E F Iyz Ixyz * edgeProd E F Ixz Ixyz) *
          (edgeProd E F Iyz Ixyz * edgeProd E F Ixy Ixyz) *
          (edgeProd E F Ix Ixy * edgeProd E F Ix Ixz) *
          (edgeProd E F I0 Ix * edgeProd E F I0 Iy) *
          (edgeProd E F I0 Ix * edgeProd E F I0 Iz) *
          (edgeProd E F Iz Iyz * edgeProd E F Iy Iyz) := by ring
      _ = (edgeProd E F Iz Ixz * edgeProd E F Iz Iyz) *
          (edgeProd E F Iy Ixy * edgeProd E F Iy Iyz) *
          (edgeProd E F Ixz Ixyz * edgeProd E F Ixy Ixyz) *
          (edgeProd E F Iy Ixy * edgeProd E F Ix Ixy) *
          (edgeProd E F Iz Ixz * edgeProd E F Ix Ixz) *
          (edgeProd E F I0 Iy * edgeProd E F I0 Iz) := by
          rw [← e2, ← e4, e6, e1, e3, ← e5]
      _ = (edgeProd E F Iy Ixy * edgeProd E F Iz Ixz) ^ 2 *
          (edgeProd E F Iz Iyz * edgeProd E F Iy Iyz * edgeProd E F Ixz Ixyz *
            edgeProd E F Ixy Ixyz * edgeProd E F Ix Ixy * edgeProd E F Ix Ixz *
            edgeProd E F I0 Iy * edgeProd E F I0 Iz) := by ring
  have hsq : A ^ 2 = B ^ 2 := mul_right_cancel₀ (ne_of_gt hM_pos) hsq_M
  have hA_pos : 0 < A := mul_pos p_xyz_x p_0x
  have hB_pos : 0 < B := mul_pos p_yx p_zx
  nlinarith [sq_nonneg (A - B)]

/-- **Lemma D1(2) — Universal 2-Cube Identity (`lemma_D1_two_cube`):**
Over any linear ordered field `R`, for any cover-supported `sl_2` triple `(E, F)` with `π > 0`
on cover edges and any 2-cube `K₀ + 2^{a, b}`, with `r_ab = π({b}, {a,b}) / π(∅, {a}) > 0`:
`r_ab * ext({a}) + ext({b}) = (2(|K₀| + 1) - |P|) * (1 + r_ab)`. -/
theorem lemma_D1_two_cube {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < edgeProd E F I J)
    (K₀ : OrderIdeal P) {a b : P} (hab : a ≠ b)
    (ha : K₀.addable a) (hb : K₀.addable b) :
    let C : Finset P := {a, b}
    let hC : ∀ x ∈ C, K₀.addable x := fun x hx => by
      rcases mem_insert.mp hx with rfl | hxb
      · exact ha
      · rw [mem_singleton.mp hxb]; exact hb
    let r_ab := edgeProd E F (cubeIdeal K₀ C hC {b}) (cubeIdeal K₀ C hC {a, b}) /
      edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {a})
    0 < r_ab ∧
      r_ab * cubeExt E F K₀ C hC {a} + cubeExt E F K₀ C hC {b} =
        (2 * ((K₀.card + 1 : ℕ) : R) - (Fintype.card P : R)) * (1 + r_ab) := by
  intro C hC r_ab
  have hC_def : C = {a, b} := rfl
  have hr_ab_def : r_ab = edgeProd E F (cubeIdeal K₀ C hC {b}) (cubeIdeal K₀ C hC {a, b}) /
      edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {a}) := rfl
  have haC : a ∈ C := by rw [hC_def]; simp
  have hbC : b ∈ C := by rw [hC_def]; simp
  have eq_ba : ({b, a} : Finset P) = {a, b} := by ext w; simp [or_comm]
  let I0 := cubeIdeal K₀ C hC ∅
  let Ia := cubeIdeal K₀ C hC {a}
  let Ib := cubeIdeal K₀ C hC {b}
  let Iab := cubeIdeal K₀ C hC {a, b}
  have p_0a : 0 < edgeProd E F I0 Ia :=
    hpos _ _ (cubeIdeal_covers K₀ hC (empty_subset C) haC (notMem_empty a))
  have p_ba : 0 < edgeProd E F Ib Iab :=
    hpos _ _ (cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hbC) haC (by simp [hab]))
  refine ⟨div_pos p_ba p_0a, ?_⟩
  have hsq : edgeProd E F I0 Ia * edgeProd E F I0 Ib =
      edgeProd E F Ib Iab * edgeProd E F Ia Iab :=
    cubeIdeal_square htriple K₀ hC (empty_subset C) haC hbC
      (notMem_empty a) (notMem_empty b) hab
  have da := cubeIdeal_diag_split htriple K₀ hC (singleton_subset_iff.mpr haC)
  have db := cubeIdeal_diag_split htriple K₀ hC (singleton_subset_iff.mpr hbC)
  have cs_a : C \ {a} = {b} := by
    ext w; rw [hC_def]; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn, fun h => ⟨Or.inr h, h ▸ hab.symm⟩⟩
  have cs_b : C \ {b} = {a} := by
    ext w; rw [hC_def]; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hab⟩⟩
  simp only [cs_a, sum_singleton, erase_singleton, card_singleton, eq_ba] at da
  simp only [cs_b, sum_singleton, erase_singleton, card_singleton] at db
  change edgeProd E F I0 Ia - edgeProd E F Ia Iab + cubeExt E F K₀ C hC {a} = _ at da
  change edgeProd E F I0 Ib - edgeProd E F Ib Iab + cubeExt E F K₀ C hC {b} = _ at db
  have p_0a_ne : edgeProd E F I0 Ia ≠ 0 := ne_of_gt p_0a
  have hr_ab_mul : r_ab * edgeProd E F I0 Ia = edgeProd E F Ib Iab := by
    change (edgeProd E F Ib Iab / edgeProd E F I0 Ia) * edgeProd E F I0 Ia = _
    exact div_mul_cancel₀ _ p_0a_ne
  apply mul_right_cancel₀ p_0a_ne
  linear_combination
    edgeProd E F Ib Iab * da + edgeProd E F I0 Ia * db - hsq +
    (cubeExt E F K₀ C hC {a} - (2 * ((K₀.card + 1 : ℕ) : R) - (Fintype.card P : R))) * hr_ab_mul

private theorem finset_pair_comm {α : Type*} [DecidableEq α] (x y : α) :
    ({y, x} : Finset α) = {x, y} := by
  ext w; simp [or_comm]

private theorem finset_erase_left {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    ({x, y} : Finset α).erase x = {y} := by
  ext w; simp only [mem_erase, mem_insert, mem_singleton]
  exact ⟨fun ⟨hn, hw⟩ => hw.resolve_left hn, fun hw => ⟨hw ▸ h.symm, Or.inr hw⟩⟩

private theorem finset_erase_right {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    ({x, y} : Finset α).erase y = {x} := by
  ext w; simp only [mem_erase, mem_insert, mem_singleton]
  exact ⟨fun ⟨hn, hw⟩ => hw.resolve_right hn, fun hw => ⟨hw ▸ h, Or.inl hw⟩⟩

private theorem finset_ins_3 {α : Type*} [DecidableEq α] (x y z : α) :
    insert z ({x, y} : Finset α) = {x, y, z} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

private theorem finset_ins_2 {α : Type*} [DecidableEq α] (x y z : α) :
    insert y ({x, z} : Finset α) = {x, y, z} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

private theorem finset_tri_213 {α : Type*} [DecidableEq α] (x y z : α) :
    ({y, x, z} : Finset α) = {x, y, z} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

private theorem finset_tri_312 {α : Type*} [DecidableEq α] (x y z : α) :
    ({z, x, y} : Finset α) = {x, y, z} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

private theorem finset_sdiff_12 {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ({a, b, c, d} : Finset α) \ {a, b} = {c, d} := by
  ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, hn⟩; rcases h with rfl | rfl | rfl | rfl <;> simp at hn <;> tauto
  · rintro (rfl | rfl) <;> refine ⟨by tauto, ?_⟩ <;> simp [hac.symm, hbc.symm, had.symm, hbd.symm]

private theorem finset_sdiff_34 {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ({a, b, c, d} : Finset α) \ {c, d} = {a, b} := by
  ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, hn⟩; rcases h with rfl | rfl | rfl | rfl <;> simp at hn <;> tauto
  · rintro (rfl | rfl) <;> refine ⟨by tauto, ?_⟩ <;> simp [hac, had, hbc, hbd]

private theorem finset_sdiff_23 {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α) \ {b, c} = {a, d} := by
  ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, hn⟩; rcases h with rfl | rfl | rfl | rfl <;> simp at hn <;> tauto
  · rintro (rfl | rfl) <;> refine ⟨by tauto, ?_⟩ <;> simp [hab, hac, hbd.symm, hcd.symm]

private theorem finset_sdiff_14 {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α) \ {a, d} = {b, c} := by
  ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, hn⟩; rcases h with rfl | rfl | rfl | rfl <;> simp at hn <;> tauto
  · rintro (rfl | rfl) <;> refine ⟨by tauto, ?_⟩ <;> simp [hab.symm, hbd, hac.symm, hcd]

/-- **Lemma D1(1) — Universal 4-Cube Identity (`lemma_D1_four_cube`):**
Over any linear ordered field `R`, for any cover-supported `sl_2` triple `(E, F)` on
`OrderIdeal P` with `π > 0` on all cover edges and any 4-element antichain `C = {a, b, c, d}` of
addable elements above `K₀`, setting `r_ac = π({c}, {a,c}) / π(∅, {a}) > 0` and
`r_bd = π({d}, {b,d}) / π(∅, {b}) > 0`, all 16 interior edge products incident to the four transversals `{a,b}`, `{c,d}`, `{b,c}`, `{a,d}` cancel identically:
`r_ac * r_bd * ext({a,b}) + ext({c,d}) + r_bd * ext({b,c}) + r_ac * ext({a,d}) =`
`(2 * (|K₀| + 2) - |P|) * (1 + r_ac) * (1 + r_bd)`. -/
theorem lemma_D1_four_cube {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < edgeProd E F I J)
    (K₀ : OrderIdeal P) {a b c d : P}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : K₀.addable a) (hb : K₀.addable b) (hc : K₀.addable c) (hd : K₀.addable d) :
    let C : Finset P := {a, b, c, d}
    let hC : ∀ x ∈ C, K₀.addable x := fun x hx => by
      have hx' : x ∈ ({a, b, c, d} : Finset P) := hx
      simp only [mem_insert, mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    let r_ac := edgeProd E F (cubeIdeal K₀ C hC {c}) (cubeIdeal K₀ C hC {a, c}) /
      edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {a})
    let r_bd := edgeProd E F (cubeIdeal K₀ C hC {d}) (cubeIdeal K₀ C hC {b, d}) /
      edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {b})
    0 < r_ac ∧ 0 < r_bd ∧
      r_ac * r_bd * cubeExt E F K₀ C hC {a, b} +
        cubeExt E F K₀ C hC {c, d} +
        r_bd * cubeExt E F K₀ C hC {b, c} +
        r_ac * cubeExt E F K₀ C hC {a, d} =
        (2 * ((K₀.card + 2 : ℕ) : R) - (Fintype.card P : R)) * (1 + r_ac) * (1 + r_bd) := by
  intro C hC r_ac r_bd
  have hC_def : C = {a, b, c, d} := rfl
  have haC : a ∈ C := by rw [hC_def]; simp
  have hbC : b ∈ C := by rw [hC_def]; simp
  have hcC : c ∈ C := by rw [hC_def]; simp
  have hdC : d ∈ C := by rw [hC_def]; simp
  let I0 := cubeIdeal K₀ C hC ∅
  let Ia := cubeIdeal K₀ C hC {a}
  let Ib := cubeIdeal K₀ C hC {b}
  let Ic := cubeIdeal K₀ C hC {c}
  let Id := cubeIdeal K₀ C hC {d}
  let Iab := cubeIdeal K₀ C hC {a, b}
  let Iac := cubeIdeal K₀ C hC {a, c}
  let Iad := cubeIdeal K₀ C hC {a, d}
  let Ibc := cubeIdeal K₀ C hC {b, c}
  let Ibd := cubeIdeal K₀ C hC {b, d}
  let Icd := cubeIdeal K₀ C hC {c, d}
  let Iabc := cubeIdeal K₀ C hC {a, b, c}
  let Iabd := cubeIdeal K₀ C hC {a, b, d}
  let Iacd := cubeIdeal K₀ C hC {a, c, d}
  let Ibcd := cubeIdeal K₀ C hC {b, c, d}
  have p_0a : 0 < edgeProd E F I0 Ia :=
    hpos _ _ (cubeIdeal_covers K₀ hC (empty_subset C) haC (notMem_empty a))
  have p_0b : 0 < edgeProd E F I0 Ib :=
    hpos _ _ (cubeIdeal_covers K₀ hC (empty_subset C) hbC (notMem_empty b))
  have p_ca : 0 < edgeProd E F Ic Iac :=
    hpos _ _ (cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hcC) haC (by simp [hac]))
  have p_db : 0 < edgeProd E F Id Ibd :=
    hpos _ _ (cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hdC) hbC (by simp [hbd]))
  refine ⟨div_pos p_ca p_0a, div_pos p_db p_0b, ?_⟩
  have dab : (edgeProd E F Ib Iab + edgeProd E F Ia Iab) -
      (edgeProd E F Iab Iabc + edgeProd E F Iab Iabd) + cubeExt E F K₀ C hC {a, b} =
      2 * ((K₀.card + 2 : ℕ) : R) - (Fintype.card P : R) := by
    have h := cubeIdeal_diag_split htriple K₀ hC
      (insert_subset_iff.mpr ⟨haC, singleton_subset_iff.mpr hbC⟩)
    dsimp only at h
    have hcs : C \ {a, b} = {c, d} := by rw [hC_def]; exact finset_sdiff_12 hac had hbc hbd
    rw [hcs, sum_pair hab, sum_pair hcd, card_pair hab,
      finset_erase_left hab, finset_erase_right hab,
      finset_ins_3 a b c, finset_ins_3 a b d] at h
    exact h
  have dcd : (edgeProd E F Id Icd + edgeProd E F Ic Icd) -
      (edgeProd E F Icd Iacd + edgeProd E F Icd Ibcd) + cubeExt E F K₀ C hC {c, d} =
      2 * ((K₀.card + 2 : ℕ) : R) - (Fintype.card P : R) := by
    have h := cubeIdeal_diag_split htriple K₀ hC
      (insert_subset_iff.mpr ⟨hcC, singleton_subset_iff.mpr hdC⟩)
    dsimp only at h
    have hcs : C \ {c, d} = {a, b} := by rw [hC_def]; exact finset_sdiff_34 hac had hbc hbd
    rw [hcs, sum_pair hcd, sum_pair hab, card_pair hcd,
      finset_erase_left hcd, finset_erase_right hcd] at h
    exact h
  have dbc : (edgeProd E F Ic Ibc + edgeProd E F Ib Ibc) -
      (edgeProd E F Ibc Iabc + edgeProd E F Ibc Ibcd) + cubeExt E F K₀ C hC {b, c} =
      2 * ((K₀.card + 2 : ℕ) : R) - (Fintype.card P : R) := by
    have h := cubeIdeal_diag_split htriple K₀ hC
      (insert_subset_iff.mpr ⟨hbC, singleton_subset_iff.mpr hcC⟩)
    dsimp only at h
    have hcs : C \ {b, c} = {a, d} := by rw [hC_def]; exact finset_sdiff_23 hab hac hbd hcd
    rw [hcs, sum_pair hbc, sum_pair had, card_pair hbc,
      finset_erase_left hbc, finset_erase_right hbc, finset_ins_3 b c d] at h
    exact h
  have dad : (edgeProd E F Id Iad + edgeProd E F Ia Iad) -
      (edgeProd E F Iad Iabd + edgeProd E F Iad Iacd) + cubeExt E F K₀ C hC {a, d} =
      2 * ((K₀.card + 2 : ℕ) : R) - (Fintype.card P : R) := by
    have h := cubeIdeal_diag_split htriple K₀ hC
      (insert_subset_iff.mpr ⟨haC, singleton_subset_iff.mpr hdC⟩)
    dsimp only at h
    have hcs : C \ {a, d} = {b, c} := by rw [hC_def]; exact finset_sdiff_14 hab hac hbd hcd
    rw [hcs, sum_pair had, sum_pair hbc, card_pair had,
      finset_erase_left had, finset_erase_right had,
      finset_ins_2 a b d, finset_ins_2 a c d] at h
    exact h
  have cr_a1 : edgeProd E F Ibc Iabc * edgeProd E F I0 Ia =
      edgeProd E F Ib Iab * edgeProd E F Ic Iac :=
    three_cube_cross_ratio htriple hpos K₀ hC haC hbC hcC hab hac hbc
  have cr_a2 : edgeProd E F Icd Iacd * edgeProd E F I0 Ia =
      edgeProd E F Ic Iac * edgeProd E F Id Iad :=
    three_cube_cross_ratio htriple hpos K₀ hC haC hcC hdC hac had hcd
  have cr_b1 : edgeProd E F Iad Iabd * edgeProd E F I0 Ib =
      edgeProd E F Ia Iab * edgeProd E F Id Ibd := by
    have h := three_cube_cross_ratio htriple hpos K₀ hC hbC haC hdC hab.symm hbd had
    rw [finset_pair_comm a b, finset_tri_213 a b d] at h
    exact h
  have cr_b2 : edgeProd E F Icd Ibcd * edgeProd E F I0 Ib =
      edgeProd E F Ic Ibc * edgeProd E F Id Ibd :=
    three_cube_cross_ratio htriple hpos K₀ hC hbC hcC hdC hbc hbd hcd
  have cr_c1 : edgeProd E F Iab Iabc * edgeProd E F I0 Ic =
      edgeProd E F Ia Iac * edgeProd E F Ib Ibc := by
    have h := three_cube_cross_ratio htriple hpos K₀ hC hcC haC hbC hac.symm hbc.symm hab
    rw [finset_pair_comm a c, finset_pair_comm b c, finset_tri_312 a b c] at h
    exact h
  have cr_c2 : edgeProd E F Iad Iacd * edgeProd E F I0 Ic =
      edgeProd E F Ia Iac * edgeProd E F Id Icd := by
    have h := three_cube_cross_ratio htriple hpos K₀ hC hcC haC hdC hac.symm hcd had
    rw [finset_pair_comm a c, finset_tri_213 a c d] at h
    exact h
  have sq_ac : edgeProd E F I0 Ia * edgeProd E F I0 Ic =
      edgeProd E F Ic Iac * edgeProd E F Ia Iac :=
    cubeIdeal_square htriple K₀ hC (empty_subset C) haC hcC (notMem_empty a) (notMem_empty c) hac
  have cr_d1 : edgeProd E F Iab Iabd * edgeProd E F I0 Id =
      edgeProd E F Ia Iad * edgeProd E F Ib Ibd := by
    have h := three_cube_cross_ratio htriple hpos K₀ hC hdC haC hbC had.symm hbd.symm hab
    rw [finset_pair_comm a d, finset_pair_comm b d, finset_tri_312 a b d] at h
    exact h
  have cr_d2 : edgeProd E F Ibc Ibcd * edgeProd E F I0 Id =
      edgeProd E F Ib Ibd * edgeProd E F Ic Icd := by
    have h := three_cube_cross_ratio htriple hpos K₀ hC hdC hbC hcC hbd.symm hcd.symm hbc
    rw [finset_pair_comm b d, finset_pair_comm c d, finset_tri_312 b c d] at h
    exact h
  have sq_bd : edgeProd E F I0 Ib * edgeProd E F I0 Id =
      edgeProd E F Id Ibd * edgeProd E F Ib Ibd :=
    cubeIdeal_square htriple K₀ hC (empty_subset C) hbC hdC (notMem_empty b) (notMem_empty d) hbd
  have p_0c : 0 < edgeProd E F I0 Ic :=
    hpos _ _ (cubeIdeal_covers K₀ hC (empty_subset C) hcC (notMem_empty c))
  have p_0d : 0 < edgeProd E F I0 Id :=
    hpos _ _ (cubeIdeal_covers K₀ hC (empty_subset C) hdC (notMem_empty d))
  have hcleared :
      (edgeProd E F Ic Iac * edgeProd E F Id Ibd * cubeExt E F K₀ C hC {a, b} +
        edgeProd E F I0 Ia * edgeProd E F I0 Ib * cubeExt E F K₀ C hC {c, d} +
        edgeProd E F I0 Ia * edgeProd E F Id Ibd * cubeExt E F K₀ C hC {b, c} +
        edgeProd E F Ic Iac * edgeProd E F I0 Ib * cubeExt E F K₀ C hC {a, d}) *
        (edgeProd E F I0 Ic * edgeProd E F I0 Id) =
      (2 * ((K₀.card + 2 : ℕ) : R) - (Fintype.card P : R)) *
        (edgeProd E F I0 Ia + edgeProd E F Ic Iac) *
        (edgeProd E F I0 Ib + edgeProd E F Id Ibd) *
        (edgeProd E F I0 Ic * edgeProd E F I0 Id) := by
    linear_combination
      edgeProd E F Ic Iac * edgeProd E F Id Ibd * edgeProd E F I0 Ic * edgeProd E F I0 Id * dab
      + edgeProd E F I0 Ia * edgeProd E F I0 Ib * edgeProd E F I0 Ic * edgeProd E F I0 Id * dcd
      + edgeProd E F I0 Ia * edgeProd E F Id Ibd * edgeProd E F I0 Ic * edgeProd E F I0 Id * dbc
      + edgeProd E F Ic Iac * edgeProd E F I0 Ib * edgeProd E F I0 Ic * edgeProd E F I0 Id * dad
      + edgeProd E F Id Ibd * edgeProd E F I0 Ic * edgeProd E F I0 Id * cr_a1
      + edgeProd E F I0 Ib * edgeProd E F I0 Ic * edgeProd E F I0 Id * cr_a2
      + edgeProd E F Ic Iac * edgeProd E F I0 Ic * edgeProd E F I0 Id * cr_b1
      + edgeProd E F I0 Ia * edgeProd E F I0 Ic * edgeProd E F I0 Id * cr_b2
      + edgeProd E F Ic Iac * edgeProd E F Id Ibd * edgeProd E F I0 Id * cr_c1
      + edgeProd E F Ic Iac * edgeProd E F I0 Ib * edgeProd E F I0 Id * cr_c2
      - (edgeProd E F I0 Ib * edgeProd E F Id Icd + edgeProd E F Id Ibd * edgeProd E F Ib Ibc) *
          edgeProd E F I0 Id * sq_ac
      + edgeProd E F Ic Iac * edgeProd E F Id Ibd * edgeProd E F I0 Ic * cr_d1
      + edgeProd E F I0 Ia * edgeProd E F Id Ibd * edgeProd E F I0 Ic * cr_d2
      - (edgeProd E F I0 Ia * edgeProd E F Ic Icd + edgeProd E F Ic Iac * edgeProd E F Ia Iad) *
          edgeProd E F I0 Ic * sq_bd
  have hmain_cleared :
      edgeProd E F Ic Iac * edgeProd E F Id Ibd * cubeExt E F K₀ C hC {a, b} +
        edgeProd E F I0 Ia * edgeProd E F I0 Ib * cubeExt E F K₀ C hC {c, d} +
        edgeProd E F I0 Ia * edgeProd E F Id Ibd * cubeExt E F K₀ C hC {b, c} +
        edgeProd E F Ic Iac * edgeProd E F I0 Ib * cubeExt E F K₀ C hC {a, d} =
      (2 * ((K₀.card + 2 : ℕ) : R) - (Fintype.card P : R)) *
        (edgeProd E F I0 Ia + edgeProd E F Ic Iac) *
        (edgeProd E F I0 Ib + edgeProd E F Id Ibd) :=
    mul_right_cancel₀ (ne_of_gt (mul_pos p_0c p_0d)) hcleared
  have ne_0a : edgeProd E F I0 Ia ≠ 0 := ne_of_gt p_0a
  have ne_0b : edgeProd E F I0 Ib ≠ 0 := ne_of_gt p_0b
  have hr_ac_mul : edgeProd E F Ic Iac = r_ac * edgeProd E F I0 Ia := by
    change _ = (edgeProd E F Ic Iac / edgeProd E F I0 Ia) * edgeProd E F I0 Ia
    exact (div_mul_cancel₀ _ ne_0a).symm
  have hr_bd_mul : edgeProd E F Id Ibd = r_bd * edgeProd E F I0 Ib := by
    change _ = (edgeProd E F Id Ibd / edgeProd E F I0 Ib) * edgeProd E F I0 Ib
    exact (div_mul_cancel₀ _ ne_0b).symm
  rw [hr_ac_mul, hr_bd_mul] at hmain_cleared
  apply mul_right_cancel₀ (mul_ne_zero ne_0a ne_0b)
  linear_combination hmain_cleared

end FourCube

/-! ## 3. Theorem D: Unconditional `4 × 4` Strictly Positive Cover-Supported `sl_2` No-Go -/

section TheoremD4x4

/-- Explicit constructor for layer-`0` elements of `DominoPoset 4 4`. -/
def p44 (i j : ℕ) (hi : i + 1 < 4 := by decide) (hj : j + 1 < 4 := by decide)
    (hl : hMin 4 4 (i + 1) (j + 1) + 4 * ((0 : ℤ) + 1) ≤ hMax 4 4 (i + 1) (j + 1) := by decide) :
    DominoPoset 4 4 :=
  ⟨i, j, 0, hi, hj, hl⟩

def u01_44 : DominoPoset 4 4 := p44 0 1
def u11_44 : DominoPoset 4 4 := p44 1 1
def u21_44 : DominoPoset 4 4 := p44 2 1

def a_44 : DominoPoset 4 4 := p44 0 0
def b_44 : DominoPoset 4 4 := p44 0 2
def c_44 : DominoPoset 4 4 := p44 2 0
def d_44 : DominoPoset 4 4 := p44 2 2

/-- Rank-3 vertical-column order ideal `K₀ = {(0,1,0), (1,1,0), (2,1,0)}` of `DominoPoset 4 4`. -/
def baseIdeal4x4 : OrderIdeal (DominoPoset 4 4) where
  carrier := {u01_44, u11_44, u21_44}
  isLower := by decide

def corners4x4 : Finset (DominoPoset 4 4) := {a_44, b_44, c_44, d_44}

theorem corners4x4_addable : ∀ x ∈ corners4x4, baseIdeal4x4.addable x := by decide

def mab_44 : OrderIdeal (DominoPoset 4 4) where
  carrier := {u01_44, u11_44, a_44, b_44}
  isLower := by decide

def mcd_44 : OrderIdeal (DominoPoset 4 4) where
  carrier := {u11_44, u21_44, c_44, d_44}
  isLower := by decide

private theorem ext_ab_low_4x4 :
    Finset.univ.filter (fun M =>
      Covers M (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {a_44, b_44}) ∧
      ∀ x ∈ ({a_44, b_44} : Finset (DominoPoset 4 4)),
        M ≠ cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable
          (({a_44, b_44} : Finset (DominoPoset 4 4)).erase x)) = {mab_44} := by decide

private theorem ext_ab_up_4x4 :
    Finset.univ.filter (fun N =>
      Covers (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {a_44, b_44}) N ∧
      ∀ x ∈ corners4x4 \ {a_44, b_44},
        N ≠ cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable (insert x {a_44, b_44})) = ∅ := by
  decide

private theorem ext_cd_low_4x4 :
    Finset.univ.filter (fun M =>
      Covers M (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {c_44, d_44}) ∧
      ∀ x ∈ ({c_44, d_44} : Finset (DominoPoset 4 4)),
        M ≠ cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable
          (({c_44, d_44} : Finset (DominoPoset 4 4)).erase x)) = {mcd_44} := by decide

private theorem ext_cd_up_4x4 :
    Finset.univ.filter (fun N =>
      Covers (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {c_44, d_44}) N ∧
      ∀ x ∈ corners4x4 \ {c_44, d_44},
        N ≠ cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable (insert x {c_44, d_44})) = ∅ := by
  decide

private theorem ext_bc_low_4x4 :
    Finset.univ.filter (fun M =>
      Covers M (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {b_44, c_44}) ∧
      ∀ x ∈ ({b_44, c_44} : Finset (DominoPoset 4 4)),
        M ≠ cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable
          (({b_44, c_44} : Finset (DominoPoset 4 4)).erase x)) = ∅ := by decide

private theorem ext_bc_up_4x4 :
    Finset.univ.filter (fun N =>
      Covers (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {b_44, c_44}) N ∧
      ∀ x ∈ corners4x4 \ {b_44, c_44},
        N ≠ cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable (insert x {b_44, c_44})) = ∅ := by
  decide

private theorem ext_ad_low_4x4 :
    Finset.univ.filter (fun M =>
      Covers M (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {a_44, d_44}) ∧
      ∀ x ∈ ({a_44, d_44} : Finset (DominoPoset 4 4)),
        M ≠ cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable
          (({a_44, d_44} : Finset (DominoPoset 4 4)).erase x)) = ∅ := by decide

private theorem ext_ad_up_4x4 :
    Finset.univ.filter (fun N =>
      Covers (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {a_44, d_44}) N ∧
      ∀ x ∈ corners4x4 \ {a_44, d_44},
        N ≠ cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable (insert x {a_44, d_44})) = ∅ := by
  decide

private theorem covers_mab_4x4 :
    Covers mab_44 (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {a_44, b_44}) := by decide

private theorem covers_mcd_4x4 :
    Covers mcd_44 (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {c_44, d_44}) := by decide

/-- **Theorem D (`theorem_D_no_pos_cover_sl2_4x4`, General Linear Ordered Field Form):**
Over ANY linear ordered field `R` (`ℚ`, `ℝ`, etc.), there exists **NO** cover-supported `sl_2`
triple `(E, F, H)` on `OrderIdeal (DominoPoset 4 4)` satisfying `E J I * F I J > 0` on every
Hasse cover edge `I ⋖ J`. -/
theorem theorem_D_no_pos_cover_sl2_4x4
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ ∃ E F : Matrix (OrderIdeal (DominoPoset 4 4)) (OrderIdeal (DominoPoset 4 4)) R,
      IsCoverSl2Triple E F ∧
        ∀ I J : OrderIdeal (DominoPoset 4 4), Covers I J → 0 < E J I * F I J := by
  rintro ⟨E, F, htriple, hpos⟩
  have hab : a_44 ≠ b_44 := by decide
  have hac : a_44 ≠ c_44 := by decide
  have had : a_44 ≠ d_44 := by decide
  have hbc : b_44 ≠ c_44 := by decide
  have hbd : b_44 ≠ d_44 := by decide
  have hcd : c_44 ≠ d_44 := by decide
  have ha : baseIdeal4x4.addable a_44 := by decide
  have hb : baseIdeal4x4.addable b_44 := by decide
  have hc : baseIdeal4x4.addable c_44 := by decide
  have hd : baseIdeal4x4.addable d_44 := by decide
  obtain ⟨hr_ac, hr_bd, h4c⟩ :=
    lemma_D1_four_cube htriple hpos baseIdeal4x4 hab hac had hbc hbd hcd ha hb hc hd
  -- `corners4x4` equals `{a_44, b_44, c_44, d_44}` definitionally, and proof irrelevance equates `hC`
  change _ = _ at h4c
  have hcard_base : baseIdeal4x4.card = 3 := by decide
  have hcard_P : Fintype.card (DominoPoset 4 4) = 10 := card_dominoPoset_4x4
  have hext_ab : cubeExt E F baseIdeal4x4 corners4x4 corners4x4_addable {a_44, b_44} =
      edgeProd E F mab_44 (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {a_44, b_44}) := by
    simp only [cubeExt, ext_ab_low_4x4, ext_ab_up_4x4, sum_singleton, sum_empty, sub_zero]
  have hext_cd : cubeExt E F baseIdeal4x4 corners4x4 corners4x4_addable {c_44, d_44} =
      edgeProd E F mcd_44 (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {c_44, d_44}) := by
    simp only [cubeExt, ext_cd_low_4x4, ext_cd_up_4x4, sum_singleton, sum_empty, sub_zero]
  have hext_bc : cubeExt E F baseIdeal4x4 corners4x4 corners4x4_addable {b_44, c_44} = 0 := by
    simp only [cubeExt, ext_bc_low_4x4, ext_bc_up_4x4, sum_empty, sub_zero]
  have hext_ad : cubeExt E F baseIdeal4x4 corners4x4 corners4x4_addable {a_44, d_44} = 0 := by
    simp only [cubeExt, ext_ad_low_4x4, ext_ad_up_4x4, sum_empty, sub_zero]
  have hRHS_zero :
      (2 * ((baseIdeal4x4.card + 2 : ℕ) : R) - (Fintype.card (DominoPoset 4 4) : R)) = 0 := by
    rw [hcard_base, hcard_P]
    norm_num
  have hp_ab : 0 < edgeProd E F mab_44
      (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {a_44, b_44}) :=
    hpos _ _ covers_mab_4x4
  have hp_cd : 0 < edgeProd E F mcd_44
      (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {c_44, d_44}) :=
    hpos _ _ covers_mcd_4x4
  -- Rewrite `h4c` using `corners4x4`
  have h4c' : _ * _ * cubeExt E F baseIdeal4x4 corners4x4 corners4x4_addable {a_44, b_44} +
      cubeExt E F baseIdeal4x4 corners4x4 corners4x4_addable {c_44, d_44} +
      _ * cubeExt E F baseIdeal4x4 corners4x4 corners4x4_addable {b_44, c_44} +
      _ * cubeExt E F baseIdeal4x4 corners4x4 corners4x4_addable {a_44, d_44} =
      (2 * ((baseIdeal4x4.card + 2 : ℕ) : R) - (Fintype.card (DominoPoset 4 4) : R)) *
        _ * _ := h4c
  rw [hext_ab, hext_cd, hext_bc, hext_ad, hRHS_zero, zero_mul, zero_mul,
    mul_zero, mul_zero, add_zero, add_zero] at h4c'
  have hpos_lhs : 0 < _ * _ * edgeProd E F mab_44
      (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {a_44, b_44}) +
      edgeProd E F mcd_44
        (cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable {c_44, d_44}) :=
    add_pos (mul_pos (mul_pos hr_ac hr_bd) hp_ab) hp_cd
  exact (ne_of_gt hpos_lhs) h4c'

/-- **Theorem D (`theorem_D_no_pos_cover_sl2_4x4_rat`, Explicit `ℚ` Specialization):**
On `OrderIdeal (DominoPoset 4 4)`, no cover-supported `sl_2` triple `(E, F, H)` over `ℚ` has
`E J I * F I J > 0` on every Hasse cover edge `I ⋖ J`. -/
theorem theorem_D_no_pos_cover_sl2_4x4_rat :
    ¬ ∃ E F : Matrix (OrderIdeal (DominoPoset 4 4)) (OrderIdeal (DominoPoset 4 4)) ℚ,
      IsCoverSl2Triple E F ∧
        ∀ I J : OrderIdeal (DominoPoset 4 4), Covers I J → 0 < E J I * F I J :=
  theorem_D_no_pos_cover_sl2_4x4

end TheoremD4x4

/-! ## 4. Non-Vacuity Certification: Milestone 1's `{2, 5, 6}` Strictly Positive Witness on `3 × 4` -/

section NonVacuity3x4

def elem10_34 : DominoPoset 3 4 := ⟨1, 0, 0, by decide, by decide, by decide⟩
def elem12_34 : DominoPoset 3 4 := ⟨1, 2, 0, by decide, by decide, by decide⟩

/-- Explicit rational cover-supported raising operator `E` on `OrderIdeal (DominoPoset 3 4)`
realizing Milestone 1's `{2, 5, 6}` strictly positive `sl_2` edge-product witness. -/
def witnessE_3x4 : Matrix (OrderIdeal (DominoPoset 3 4)) (OrderIdeal (DominoPoset 3 4)) ℚ :=
  fun J I =>
    if Covers I J then
      if I.card = 3 ∧ ¬ (elem10_34 ∈ I ∨ elem12_34 ∈ I) then (5 : ℚ) / 2
      else 1
    else 0

/-- Explicit integer-valued cover-supported lowering operator `F` on `OrderIdeal (DominoPoset 3 4)`
realizing Milestone 1's `{2, 5, 6}` strictly positive `sl_2` edge-product witness. -/
def witnessF_3x4 : Matrix (OrderIdeal (DominoPoset 3 4)) (OrderIdeal (DominoPoset 3 4)) ℚ :=
  fun I J =>
    if Covers I J then
      if I.card = 0 ∨ I.card = 5 then 6
      else if I.card = 3 then 2
      else if I.card = 2 ∧ (elem10_34 ∈ J ∨ elem12_34 ∈ J) then 2
      else 5
    else 0

theorem witnessE_3x4_upCover : IsUpCoverSupported witnessE_3x4 := by
  intro J I hne
  simp only [witnessE_3x4, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
  exact hne.1

theorem witnessF_3x4_downCover : IsDownCoverSupported witnessF_3x4 := by
  intro I J hne
  simp only [witnessF_3x4, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
  exact hne.1

/-- Integer-scaled raising operator `2 E` on `OrderIdeal (DominoPoset 3 4)` (entries in `{0, 2, 5}`),
enabling pure-kernel `ℤ` `decide` reduction inside Lean 4's `module` system. -/
def twoWitnessE_3x4 : Matrix (OrderIdeal (DominoPoset 3 4)) (OrderIdeal (DominoPoset 3 4)) ℤ :=
  fun J I =>
    if Covers I J then
      if I.card = 3 ∧ ¬ (elem10_34 ∈ I ∨ elem12_34 ∈ I) then 5
      else 2
    else 0

/-- Integer-valued lowering operator `F` on `OrderIdeal (DominoPoset 3 4)` (entries in `{0, 2, 5, 6}`). -/
def intWitnessF_3x4 : Matrix (OrderIdeal (DominoPoset 3 4)) (OrderIdeal (DominoPoset 3 4)) ℤ :=
  fun I J =>
    if Covers I J then
      if I.card = 0 ∨ I.card = 5 then 6
      else if I.card = 3 then 2
      else if I.card = 2 ∧ (elem10_34 ∈ J ∨ elem12_34 ∈ J) then 2
      else 5
    else 0

private theorem twoWitnessE_3x4_cast (J I : OrderIdeal (DominoPoset 3 4)) :
    (twoWitnessE_3x4 J I : ℚ) = 2 * witnessE_3x4 J I := by
  simp only [twoWitnessE_3x4, witnessE_3x4]
  split_ifs <;> norm_num

private theorem intWitnessF_3x4_cast (I J : OrderIdeal (DominoPoset 3 4)) :
    (intWitnessF_3x4 I J : ℚ) = witnessF_3x4 I J := by
  simp only [intWitnessF_3x4, witnessF_3x4]
  split_ifs <;> norm_num

private theorem intWitness_3x4_comm_2H :
    ∀ I J : OrderIdeal (DominoPoset 3 4),
      (∑ K : OrderIdeal (DominoPoset 3 4), twoWitnessE_3x4 I K * intWitnessF_3x4 K J) -
        (∑ K : OrderIdeal (DominoPoset 3 4), intWitnessF_3x4 I K * twoWitnessE_3x4 K J) =
        (if I = J then 2 * (2 * (I.card : ℤ) - 6) else 0) := by decide

private theorem intWitness_3x4_edgeProd_in_4_10_12 :
    ∀ I J : OrderIdeal (DominoPoset 3 4), Covers I J →
      twoWitnessE_3x4 J I * intWitnessF_3x4 I J ∈ ({4, 10, 12} : Finset ℤ) := by decide

theorem witness_3x4_isCommutatorH : IsCommutatorH witnessE_3x4 witnessF_3x4 := by
  intro I J
  have hint : (((∑ K : OrderIdeal (DominoPoset 3 4), twoWitnessE_3x4 I K * intWitnessF_3x4 K J) -
      (∑ K : OrderIdeal (DominoPoset 3 4), intWitnessF_3x4 I K * twoWitnessE_3x4 K J) : ℤ) : ℚ) =
      ((if I = J then 2 * (2 * (I.card : ℤ) - 6) else 0 : ℤ) : ℚ) :=
    congrArg Int.cast (intWitness_3x4_comm_2H I J)
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul,
    twoWitnessE_3x4_cast, intWitnessF_3x4_cast] at hint
  have hEF : (∑ K : OrderIdeal (DominoPoset 3 4), 2 * witnessE_3x4 I K * witnessF_3x4 K J) =
      2 * (witnessE_3x4 * witnessF_3x4) I J := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ => by ring
  have hFE : (∑ K : OrderIdeal (DominoPoset 3 4), witnessF_3x4 I K * (2 * witnessE_3x4 K J)) =
      2 * (witnessF_3x4 * witnessE_3x4) I J := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ => by ring
  rw [hEF, hFE] at hint
  have hcardP : Fintype.card (DominoPoset 3 4) = 6 := card_dominoPoset_3x4
  rw [hcardP, Matrix.sub_apply]
  by_cases hIJ : I = J
  · simp only [hIJ, ↓reduceIte, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_ofNat, Nat.cast_ofNat] at hint ⊢
    linarith
  · simp only [hIJ, ↓reduceIte, Int.cast_zero] at hint ⊢
    linarith

theorem witness_3x4_isCoverSl2Triple : IsCoverSl2Triple witnessE_3x4 witnessF_3x4 :=
  ⟨witnessE_3x4_upCover, witnessF_3x4_downCover, witness_3x4_isCommutatorH⟩

theorem witness_3x4_edgeProd_in_2_5_6 :
    ∀ I J : OrderIdeal (DominoPoset 3 4), Covers I J →
      witnessE_3x4 J I * witnessF_3x4 I J ∈ ({2, 5, 6} : Finset ℚ) := by
  intro I J hcov
  have hm := intWitness_3x4_edgeProd_in_4_10_12 I J hcov
  have hprod : 2 * (witnessE_3x4 J I * witnessF_3x4 I J) =
      ((twoWitnessE_3x4 J I * intWitnessF_3x4 I J : ℤ) : ℚ) := by
    rw [Int.cast_mul, twoWitnessE_3x4_cast, intWitnessF_3x4_cast]
    ring
  simp only [mem_insert, mem_singleton] at hm ⊢
  rcases hm with h | h | h
  · left; rw [h] at hprod; norm_num at hprod; linarith
  · right; left; rw [h] at hprod; norm_num at hprod; linarith
  · right; right; rw [h] at hprod; norm_num at hprod; linarith

theorem witness_3x4_edgeProd_pos :
    ∀ I J : OrderIdeal (DominoPoset 3 4), Covers I J →
      0 < witnessE_3x4 J I * witnessF_3x4 I J := by
  intro I J hcov
  have hm := witness_3x4_edgeProd_in_2_5_6 I J hcov
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with h | h | h <;> (rw [h]; norm_num)

/-- **Non-Vacuity Certification (`sl2_pos_witness_3x4`):**
On `OrderIdeal (DominoPoset 3 4)`, there **DOES** exist a strictly positive rational
cover-supported `sl_2` triple `(E, F, H)` (with edge products `E J I * F I J ∈ {2, 5, 6}`),
certifying directly inside the Lean 4 kernel that `IsCoverSl2Triple` and Theorem D's positivity
hypothesis are genuine and non-vacuous. -/
theorem sl2_pos_witness_3x4 :
    ∃ E F : Matrix (OrderIdeal (DominoPoset 3 4)) (OrderIdeal (DominoPoset 3 4)) ℚ,
      IsCoverSl2Triple E F ∧
        (∀ I J : OrderIdeal (DominoPoset 3 4), Covers I J → 0 < E J I * F I J) ∧
        (∀ I J : OrderIdeal (DominoPoset 3 4), Covers I J →
          E J I * F I J ∈ ({2, 5, 6} : Finset ℚ)) :=
  ⟨witnessE_3x4, witnessF_3x4, witness_3x4_isCoverSl2Triple,
   witness_3x4_edgeProd_pos, witness_3x4_edgeProd_in_2_5_6⟩

end NonVacuity3x4

end DominoLefschetz

