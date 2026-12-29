/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.Defs
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Lemma B (1-Coboundary Gauge Equivalence) and Theorem A (All-`m, n ≥ 3` Cover-Supported `L` No-Go)

This module proves unconditionally:
1. **Lemma B (`coboundary_gauge_equiv` / `coboundary_gauge_equiv_units`):**
   For any finite poset `P` and any nonvanishing join-irreducible weight `a : P → ℚˣ`
   (more generally `a : P → Rˣ` over any commutative ring `R`), the join-irreducible weighted
   raising operator `weightedU a` satisfies `weightedU a = S_a * plainU P ℚ * S_a⁻¹` via the
   diagonal coboundary scaling `S_a(I, I) = ∏_{y ∈ I} a(y)`.
2. **Abstract Diamond Constancy & Alternating-Sum Obstruction (`abstract_no_cover_L`):**
   On any nonempty finite poset `P` over a characteristic-zero commutative ring, if every
   minimal element `u ∈ min(P)` admits distinct upper elements `x, y > u` whose strict
   predecessors are all minimal in `P`, with `u` their unique common strict predecessor and
   no `w > x, y` having `pred(w) \ (pred(x) ∪ pred(y)) = {x, y}`, then no down-cover-supported
   (nor Hasse-supported) operator `L` satisfies `[U, L] = H`.
3. **Exact Interior Flip-Height Poset `DominoPoset m n`, Lemma A1, Lemma A2, & Theorem A:**
   - Defines `ValidThurstonHeight m n`, closed-form `hMin m n` and `hMax m n`, and proves
     **Lemma A1** (`lemma_A1_hMin_valid`, `lemma_A1_hMin_le`) for all `m, n ≥ 3` with
     `Even (m * n)`.
   - Defines `DominoPoset m n` with pure-kernel `decide` verification on `3 × 4`
     (`|P| = 6`, `|J(P)| = 11`) and `4 × 4` (`|P| = 10`, `|J(P)| = 36`).
   - Proves **Lemma A2 (`lemma_A2_min_diamond`)** and **Theorem A (`theorem_A_no_cover_L`,
     `theorem_A_no_hasse_L`, and `corollary_B1_no_cover_L_weighted`)** unconditionally for ALL
     `m ≥ 3, n ≥ 3` with `Even (m * n)`.
-/

@[expose] public section

namespace DominoLefschetz

open Finset OrderIdeal

/-! ## 1. Lemma B: 1-Coboundary / Diagonal Gauge Equivalence on `OrderIdeal P` -/

section LemmaB

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- Join-irreducible weighted raising operator `U_a`:
for `Covers J I` (`I = insert x J` with `x ∉ J`), `(U_a) I J = a(x)`, and `0` otherwise. -/
def weightedU {R : Type*} [CommRing R] (a : P → Rˣ) :
    Matrix (OrderIdeal P) (OrderIdeal P) R :=
  fun I J => if Covers J I then ∏ x ∈ I.carrier \ J.carrier, (a x : R) else 0

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem weightedU_isUpCoverSupported {R : Type*} [CommRing R] (a : P → Rˣ) :
    IsUpCoverSupported (weightedU a) := by
  intro I J hne
  simp only [weightedU, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
  exact hne.1

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
@[simp]
theorem weightedU_apply_ins {R : Type*} [CommRing R] (a : P → Rˣ)
    (J : OrderIdeal P) (x : P) (hx : J.addable x) :
    weightedU a (J.ins x hx) J = (a x : R) := by
  have hcov : Covers J (J.ins x hx) := covers_ins J x hx
  have hsdiff : (J.ins x hx).carrier \ J.carrier = {x} := by
    ext z
    simp only [ins_carrier, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | hzJ, hnotJ⟩
      · rfl
      · exact absurd hzJ hnotJ
    · rintro rfl
      exact ⟨Or.inl rfl, hx.1⟩
  simp only [weightedU, hcov, ↓reduceIte]
  rw [hsdiff, prod_singleton]

/-- Diagonal coboundary scaling matrix `S_a` with diagonal entry `∏_{y ∈ I} a(y)`. -/
def diagGauge {R : Type*} [CommRing R] (a : P → Rˣ) :
    Matrix (OrderIdeal P) (OrderIdeal P) R :=
  Matrix.diagonal (fun I : OrderIdeal P => ∏ y ∈ I.carrier, (a y : R))

/-- Explicit diagonal inverse matrix `S_a⁻¹` with diagonal entry `∏_{y ∈ I} a(y)⁻¹`. -/
def diagGaugeInv {R : Type*} [CommRing R] (a : P → Rˣ) :
    Matrix (OrderIdeal P) (OrderIdeal P) R :=
  Matrix.diagonal (fun I : OrderIdeal P => ∏ y ∈ I.carrier, ((a y)⁻¹ : Rˣ))

theorem diagGauge_mul_inv {R : Type*} [CommRing R] (a : P → Rˣ) :
    diagGauge a * diagGaugeInv a = 1 := by
  simp only [diagGauge, diagGaugeInv, Matrix.diagonal_mul_diagonal]
  have h1 : (fun I : OrderIdeal P => (∏ y ∈ I.carrier, (a y : R)) *
      (∏ y ∈ I.carrier, ↑(a y)⁻¹)) = fun _ => (1 : R) := by
    ext I
    rw [← prod_mul_distrib]
    simp
  rw [h1, Matrix.diagonal_one]

theorem inv_mul_diagGauge {R : Type*} [CommRing R] (a : P → Rˣ) :
    diagGaugeInv a * diagGauge a = 1 := by
  simp only [diagGauge, diagGaugeInv, Matrix.diagonal_mul_diagonal]
  have h1 : (fun I : OrderIdeal P => (∏ y ∈ I.carrier, (↑(a y)⁻¹ : R)) *
      (∏ y ∈ I.carrier, (a y : R))) = fun _ => (1 : R) := by
    ext I
    rw [← prod_mul_distrib]
    simp
  rw [h1, Matrix.diagonal_one]

/-- Invertible coboundary scaling unit `S_a` in `(Matrix (OrderIdeal P) (OrderIdeal P) R)ˣ`. -/
def coboundaryGauge {R : Type*} [CommRing R] (a : P → Rˣ) :
    (Matrix (OrderIdeal P) (OrderIdeal P) R)ˣ where
  val := diagGauge a
  inv := diagGaugeInv a
  val_inv := diagGauge_mul_inv a
  inv_val := inv_mul_diagGauge a

/-- **Lemma B (Unit form over any commutative ring `R`):**
`U_a = S_a * U * S_a⁻¹` for any unit weight `a : P → Rˣ`. -/
theorem coboundary_gauge_equiv_units {R : Type*} [CommRing R] (a : P → Rˣ) :
    weightedU a = Units.val (coboundaryGauge a) * plainU P R *
      Units.val ((coboundaryGauge a)⁻¹) := by
  ext I J
  change weightedU a I J = (diagGauge a * plainU P R * diagGaugeInv a) I J
  simp only [diagGauge, diagGaugeInv, Matrix.diagonal_mul, Matrix.mul_diagonal, plainU, weightedU]
  split_ifs with hcov
  · obtain ⟨x, hx, hI⟩ := covers_iff_exists_addable.mp hcov
    have hsdiff : I.carrier \ J.carrier = {x} := by
      ext z
      rw [hI]
      simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hx.1⟩⟩
    rw [hsdiff, prod_singleton, hI, prod_insert hx.1, mul_one, mul_assoc, ← prod_mul_distrib]
    simp
  · simp

/-- **Lemma B (`coboundary_gauge_equiv` over `ℚ`):**
Diagonal similarity `U_a = S_a * U * S_a⁻¹` for any nonvanishing join-irreducible weight
`a : P → ℚˣ` on `OrderIdeal P`, using Mathlib's `Matrix` inverse `⁻¹`. -/
theorem coboundary_gauge_equiv (a : P → ℚˣ) :
    weightedU a = diagGauge a * plainU P ℚ * (diagGauge a)⁻¹ := by
  have hcoe : (Units.val (coboundaryGauge a))⁻¹ = Units.val ((coboundaryGauge a)⁻¹) :=
    (Matrix.coe_units_inv (coboundaryGauge a)).symm
  rw [coboundary_gauge_equiv_units a, ← hcoe]
  rfl

theorem isDownCoverSupported_conj_gauge {R : Type*} [CommRing R] (a : P → Rˣ)
    {L : Matrix (OrderIdeal P) (OrderIdeal P) R} (hL : IsDownCoverSupported L) :
    IsDownCoverSupported (diagGaugeInv a * L * diagGauge a) := by
  intro I J hne
  simp only [diagGauge, diagGaugeInv, Matrix.diagonal_mul, Matrix.mul_diagonal] at hne
  have hLIJ : L I J ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hne
    exact hne rfl
  exact hL I J hLIJ

theorem isCommutatorH_plainU_of_weightedU {R : Type*} [CommRing R] (a : P → Rˣ)
    {L : Matrix (OrderIdeal P) (OrderIdeal P) R}
    (hcomm : IsCommutatorH (weightedU a) L) :
    IsCommutatorH (plainU P R) (diagGaugeInv a * L * diagGauge a) := by
  rw [isCommutatorH_iff_eq_cartanH] at hcomm ⊢
  have hU : weightedU a = diagGauge a * plainU P R * diagGaugeInv a :=
    coboundary_gauge_equiv_units a
  rw [hU] at hcomm
  have hLHS : diagGaugeInv a * (diagGauge a * plainU P R * diagGaugeInv a * L -
      L * (diagGauge a * plainU P R * diagGaugeInv a)) * diagGauge a =
      plainU P R * (diagGaugeInv a * L * diagGauge a) -
      (diagGaugeInv a * L * diagGauge a) * plainU P R := by
    have h1 := inv_mul_diagGauge a
    calc
      diagGaugeInv a * (diagGauge a * plainU P R * diagGaugeInv a * L -
          L * (diagGauge a * plainU P R * diagGaugeInv a)) * diagGauge a
        = (diagGaugeInv a * diagGauge a) * plainU P R * (diagGaugeInv a * L * diagGauge a) -
          (diagGaugeInv a * L * diagGauge a) * plainU P R * (diagGaugeInv a * diagGauge a) := by
          noncomm_ring
      _ = plainU P R * (diagGaugeInv a * L * diagGauge a) -
          (diagGaugeInv a * L * diagGauge a) * plainU P R := by
          rw [h1, Matrix.one_mul, Matrix.mul_one]
  have hRHS : diagGaugeInv a * cartanH P R * diagGauge a = cartanH P R := by
    have hdiagH : cartanH P R = Matrix.diagonal (fun K : OrderIdeal P =>
        2 * (K.card : R) - (Fintype.card P : R)) := by
      ext _ _; rfl
    rw [hdiagH, diagGauge, diagGaugeInv, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext K
    calc
      (∏ y ∈ K.carrier, (↑(a y)⁻¹ : R)) * (2 * (K.card : R) - (Fintype.card P : R)) *
          (∏ y ∈ K.carrier, (a y : R))
        = ((∏ y ∈ K.carrier, (↑(a y)⁻¹ : R)) * (∏ y ∈ K.carrier, (a y : R))) *
          (2 * (K.card : R) - (Fintype.card P : R)) := by ring
      _ = 1 * (2 * (K.card : R) - (Fintype.card P : R)) := by
          rw [← prod_mul_distrib]; simp
      _ = 2 * (K.card : R) - (Fintype.card P : R) := one_mul _
  rw [← hLHS, hcomm, hRHS]

end LemmaB

/-! ## 2. Abstract Diamond Constancy & Alternating-Sum Obstruction -/

section AbstractDiamond

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- Strict principal order ideal `{z ∈ P : z < y}` (filtered via `z ≤ y ∧ z ≠ y`). -/
def strictPredIdeal (y : P) : OrderIdeal P where
  carrier := Finset.univ.filter (fun z => z ≤ y ∧ z ≠ y)
  isLower := fun z _ hw hzw => by
    rw [mem_filter] at hw ⊢
    exact ⟨mem_univ z, le_trans hzw hw.2.1, fun hzy => hw.2.2 (le_antisymm hw.2.1 (hzy ▸ hzw))⟩

@[simp]
theorem mem_strictPredIdeal_carrier {y z : P} :
    z ∈ (strictPredIdeal y).carrier ↔ z < y := by
  simp [strictPredIdeal, lt_iff_le_and_ne]

/-- Closed principal order ideal `{z ∈ P : z ≤ y}`. -/
def closedPredIdeal (y : P) : OrderIdeal P where
  carrier := Finset.univ.filter (· ≤ y)
  isLower := fun z _ hw hzw => by
    rw [mem_filter] at hw ⊢
    exact ⟨mem_univ z, le_trans hzw hw.2⟩

theorem strictPredIdeal_addable (y : P) : (strictPredIdeal y).addable y := by
  refine ⟨?_, fun z hzy => ?_⟩
  · rw [← mem_carrier, mem_strictPredIdeal_carrier]; exact lt_irrefl y
  · rw [← mem_carrier, mem_strictPredIdeal_carrier]; exact hzy

theorem strictPredIdeal_ins_eq_closed (y : P) :
    (strictPredIdeal y).ins y (strictPredIdeal_addable y) = closedPredIdeal y := by
  ext z
  simp only [ins_carrier, closedPredIdeal, mem_insert, mem_strictPredIdeal_carrier,
    mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.elim (fun h1 => h1.le) le_of_lt, fun h => eq_or_lt_of_le h⟩

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem addable_ins_of_ne {K : OrderIdeal P} {x y : P}
    (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y) :
    (K.ins x hx).addable y := by
  refine ⟨?_, fun z hzy => mem_insert_of_mem (hy.2 z hzy)⟩
  rw [← mem_carrier, ins_carrier, mem_insert]
  rintro (rfl | hyK)
  · exact hxy rfl
  · exact hy.1 hyK

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
theorem ins_comm_ideal {K : OrderIdeal P} {x y : P}
    (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y) :
    (K.ins x hx).ins y (addable_ins_of_ne hx hy hxy) =
      (K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm) := by
  ext z
  simp [ins_carrier, insert_comm]

/-- Off-diagonal diamond constancy: if `[U, L] = H` and `L` is down-cover-supported, then on
every 2-cube `K, K+x, K+y, K+x+y` (`x ≠ y` addable to `K`), `L K (K+y) = L (K+x) (K+x+y)`. -/
theorem downCover_diamond_eq {R : Type*} [CommRing R]
    {L : Matrix (OrderIdeal P) (OrderIdeal P) R}
    (hL : IsDownCoverSupported L) (hcomm : IsCommutatorH (plainU P R) L)
    (K : OrderIdeal P) {x y : P} (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y) :
    L K (K.ins y hy) = L (K.ins x hx) ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)) := by
  have hKxKy_ne : K.ins x hx ≠ K.ins y hy := by
    intro heq
    have hxKy : x ∈ (K.ins y hy).carrier := by
      rw [← heq]
      exact mem_insert_self x K.carrier
    rcases mem_insert.mp hxKy with rfl | hxK
    · exact hxy rfl
    · exact hx.1 hxK
  have hoff := hcomm (K.ins x hx) (K.ins y hy)
  simp only [hKxKy_ne, ↓reduceIte, Matrix.sub_apply] at hoff
  have hUL : (plainU P R * L) (K.ins x hx) (K.ins y hy) = L K (K.ins y hy) := by
    simp only [Matrix.mul_apply, plainU]
    rw [Finset.sum_eq_single K]
    · simp [covers_ins K x hx]
    · intro M _ hMK
      split_ifs with hcovM
      · by_cases hLM : L M (K.ins y hy) = 0
        · simp [hLM]
        · exfalso
          have hcovKy : Covers M (K.ins y hy) := hL M (K.ins y hy) hLM
          have hsub : M.carrier ⊆ K.carrier := by
            intro z hzM
            have hz1 : z ∈ insert x K.carrier := hcovM.1.subset hzM
            have hz2 : z ∈ insert y K.carrier := hcovKy.1.subset hzM
            rcases mem_insert.mp hz1 with rfl | hzK
            · rcases mem_insert.mp hz2 with rfl | hzK'
              · exact absurd rfl hxy
              · exact hzK'
            · exact hzK
          have hcardM : M.carrier.card = K.carrier.card := by
            have c1 := hcovM.2
            have c2 : (K.ins x hx).card = K.card + 1 := card_ins K x hx
            change M.card = K.card
            omega
          exact hMK (OrderIdeal.ext (eq_of_subset_of_card_le hsub (le_of_eq hcardM.symm)))
      · simp
    · intro hnotMem
      exact absurd (mem_univ K) hnotMem
  have hLU : (L * plainU P R) (K.ins x hx) (K.ins y hy) =
      L (K.ins x hx) ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)) := by
    simp only [Matrix.mul_apply, plainU]
    rw [Finset.sum_eq_single ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy))]
    · have hKxy_eq : (K.ins x hx).ins y (addable_ins_of_ne hx hy hxy) =
          (K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm) :=
        ins_comm_ideal hx hy hxy
      have hcovKy : Covers (K.ins y hy) ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)) := by
        rw [hKxy_eq]
        exact covers_ins (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm)
      simp [hcovKy]
    · intro N _ hNKxy
      split_ifs with hcovN
      · by_cases hLN : L (K.ins x hx) N = 0
        · simp [hLN]
        · exfalso
          have hcovKx : Covers (K.ins x hx) N := hL (K.ins x hx) N hLN
          have hsub : ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)).carrier ⊆ N.carrier := by
            intro z hz
            simp only [ins_carrier, mem_insert] at hz
            rcases hz with hzy | hzx | hzK
            · rw [hzy]; exact hcovN.1.subset (mem_insert_self y K.carrier)
            · rw [hzx]; exact hcovKx.1.subset (mem_insert_self x K.carrier)
            · exact hcovKx.1.subset (mem_insert_of_mem hzK)
          have hcardN : N.carrier.card =
              ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)).carrier.card := by
            have c1 := hcovKx.2
            have c2 : (K.ins x hx).card = K.card + 1 := card_ins K x hx
            have c3 : ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)).card =
                (K.ins x hx).card + 1 := card_ins (K.ins x hx) y _
            change N.card = ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)).card
            omega
          exact hNKxy (OrderIdeal.ext (eq_of_subset_of_card_le hsub (le_of_eq hcardN)).symm)
      · simp
    · intro hnotMem
      exact absurd (mem_univ _) hnotMem
  rw [hUL, hLU, sub_eq_zero] at hoff
  exact hoff

/-- Canonical join-irreducible lowering weight `f(y) = L(pred(y), pred(y) ∪ {y})`. -/
def edgeFn {R : Type*} [Zero R] (L : Matrix (OrderIdeal P) (OrderIdeal P) R) (y : P) : R :=
  L (strictPredIdeal y) (closedPredIdeal y)

/-- Strong induction across incomparable elements proves `L I (I + y) = edgeFn L y` for EVERY
order ideal `I` to which `y` is addable. -/
theorem downCover_eq_edgeFn {R : Type*} [CommRing R]
    {L : Matrix (OrderIdeal P) (OrderIdeal P) R}
    (hL : IsDownCoverSupported L) (hcomm : IsCommutatorH (plainU P R) L)
    (I : OrderIdeal P) (y : P) (hy : I.addable y) :
    L I (I.ins y hy) = edgeFn L y := by
  suffices ∀ n : ℕ, ∀ I : OrderIdeal P, ∀ hy : I.addable y,
      (I.carrier \ (strictPredIdeal y).carrier).card = n → L I (I.ins y hy) = edgeFn L y from
    this _ I hy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I hy hcard
    have hsub_pred : (strictPredIdeal y).carrier ⊆ I.carrier := by
      intro z hz
      exact hy.2 z (mem_strictPredIdeal_carrier.mp hz)
    by_cases hempty : (I.carrier \ (strictPredIdeal y).carrier).Nonempty
    · obtain ⟨x, hx_sdiff, hxmax⟩ := (I.carrier \ (strictPredIdeal y).carrier).exists_maximal hempty
      obtain ⟨hxI, hx_not_pred⟩ := mem_sdiff.mp hx_sdiff
      have hxy : x ≠ y := fun heq => hy.1 (heq ▸ hxI)
      have hx_maxI : I.isMaximal x := by
        refine ⟨hxI, fun z hzI hxz => ?_⟩
        by_cases hz_pred : z ∈ (strictPredIdeal y).carrier
        · exact hx_not_pred (mem_strictPredIdeal_carrier.mpr
            (lt_trans hxz (mem_strictPredIdeal_carrier.mp hz_pred)))
        · exact hxz.not_ge (hxmax (mem_sdiff.mpr ⟨hzI, hz_pred⟩) hxz.le)
      let K := I.eraseMax x hx_maxI
      have hxK : K.addable x := by
        refine ⟨notMem_erase x I.carrier, fun z hzx => ?_⟩
        exact mem_erase.mpr ⟨ne_of_lt hzx, I.isLower hxI hzx.le⟩
      have hyK : K.addable y := by
        refine ⟨fun hy_mem => hy.1 (erase_subset x I.carrier hy_mem), fun z hzy => ?_⟩
        have hz_pred : z ∈ (strictPredIdeal y).carrier :=
          mem_strictPredIdeal_carrier.mpr hzy
        exact mem_erase.mpr ⟨fun hzx => hx_not_pred (hzx ▸ hz_pred), hy.2 z hzy⟩
      have hK_ins_x : (I.eraseMax x hx_maxI).ins x hxK = I := by
        ext z
        simp [ins_carrier, eraseMax_carrier, insert_erase hxI]
      have hK_sdiff : (I.eraseMax x hx_maxI).carrier \ (strictPredIdeal y).carrier =
          (I.carrier \ (strictPredIdeal y).carrier).erase x := by
        ext z
        simp [eraseMax_carrier, mem_sdiff, mem_erase, and_assoc]
      have hcardK : ((I.eraseMax x hx_maxI).carrier \ (strictPredIdeal y).carrier).card < n := by
        rw [← hcard, hK_sdiff]
        exact card_erase_lt_of_mem hx_sdiff
      have hdiam := downCover_diamond_eq hL hcomm (I.eraseMax x hx_maxI) hxK hyK hxy
      have hins_eq : ((I.eraseMax x hx_maxI).ins x hxK).ins y (addable_ins_of_ne hxK hyK hxy) =
          I.ins y hy := by
        ext z
        simp [hK_ins_x]
      have hLHS_congr :
          L ((I.eraseMax x hx_maxI).ins x hxK)
            (((I.eraseMax x hx_maxI).ins x hxK).ins y (addable_ins_of_ne hxK hyK hxy)) =
          L I (I.ins y hy) := by
        rw [hins_eq, hK_ins_x]
      rw [← hLHS_congr, ← hdiam]
      exact ih _ hcardK (I.eraseMax x hx_maxI) hyK rfl
    · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
      have hI_eq : I = strictPredIdeal y :=
        OrderIdeal.ext (Subset.antisymm hempty hsub_pred)
      subst hI_eq
      have hins_closed : (strictPredIdeal y).ins y hy = closedPredIdeal y :=
        strictPredIdeal_ins_eq_closed y
      rw [hins_closed]
      rfl

/-- Indicator coefficient `c(I, z) ∈ {-1, 0, +1}` in the diagonal equation at ideal `I`. -/
def diagCoeff (I : OrderIdeal P) (z : P) : ℤ :=
  if I.isMaximal z then 1 else if I.addable z then -1 else 0

theorem diagCoeff_eq (I : OrderIdeal P) (z : P) :
    diagCoeff I z = if I.isMaximal z then 1 else if I.addable z then -1 else 0 := rfl

/-- Diagonal equation of `[U, L] = H` expressed as a single sum over `z : P`. -/
theorem diag_sum_edgeFn {R : Type*} [CommRing R]
    {L : Matrix (OrderIdeal P) (OrderIdeal P) R}
    (hL : IsDownCoverSupported L) (hcomm : IsCommutatorH (plainU P R) L)
    (I : OrderIdeal P) :
    (∑ z : P, (diagCoeff I z : R) * edgeFn L z) =
      2 * (I.card : R) - (Fintype.card P : R) := by
  have hdiag := hcomm I I
  simp only [↓reduceIte, Matrix.sub_apply] at hdiag
  have hUL : (plainU P R * L) I I =
      ∑ u ∈ Finset.univ.filter I.isMaximal, edgeFn L u := by
    simp only [Matrix.mul_apply, plainU, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun u hu => I.eraseMax u (mem_filter.mp hu).2) ?_ ?_ ?_ ?_
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _, covers_eraseMax I u (mem_filter.mp hu).2⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := (mem_filter.mp hu₁).2.1
      by_contra hne
      have hu₁_in : u₁ ∈ (I.eraseMax u₂ (mem_filter.mp hu₂).2).carrier :=
        mem_erase.mpr ⟨hne, h1⟩
      rw [← heq] at hu₁_in
      exact notMem_erase u₁ I.carrier hu₁_in
    · intro M hM
      obtain ⟨u, hu, hM_eq⟩ := covers_iff_exists_maximal.mp (mem_filter.mp hM).2
      exact ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩, OrderIdeal.ext hM_eq.symm⟩
    · intro u hu
      have humax : I.isMaximal u := (mem_filter.mp hu).2
      have huM : (I.eraseMax u humax).addable u := ⟨notMem_erase u I.carrier,
        fun z hzu => mem_erase.mpr ⟨ne_of_lt hzu, I.isLower humax.1 hzu.le⟩⟩
      have hI_eq : (I.eraseMax u humax).ins u huM = I := by
        ext z; simp [ins_carrier, eraseMax_carrier, insert_erase humax.1]
      symm
      have hev := downCover_eq_edgeFn hL hcomm (I.eraseMax u humax) u huM
      rw [hI_eq] at hev
      exact hev
  have hLU : (L * plainU P R) I I =
      ∑ w ∈ Finset.univ.filter I.addable, edgeFn L w := by
    simp only [Matrix.mul_apply, plainU, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun w hw => I.ins w (mem_filter.mp hw).2) ?_ ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, covers_ins I w (mem_filter.mp hw).2⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      exact unique_addable_of_covers (congrArg OrderIdeal.carrier heq).symm
        (mem_filter.mp hw₁).2.1 rfl (mem_filter.mp hw₂).2.1
    · intro N hN
      obtain ⟨w, hw, hN_eq⟩ := covers_iff_exists_addable.mp (mem_filter.mp hN).2
      exact ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩, OrderIdeal.ext hN_eq.symm⟩
    · intro w hw
      exact (downCover_eq_edgeFn hL hcomm I w (mem_filter.mp hw).2).symm
  rw [hUL, hLU] at hdiag
  rw [← hdiag, sum_filter, sum_filter, ← sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [diagCoeff_eq]
  by_cases hmax : I.isMaximal z
  · have hnadd : ¬ I.addable z := fun ha => ha.1 hmax.1
    simp [hmax, hnadd]
  · by_cases hadd : I.addable z
    · simp [hmax, hadd]
    · simp [hmax, hadd]

/-- Exact alternating-sum evaluation of `diagCoeff` around any 2-cube `K, K+x, K+y, K+x+y`. -/
theorem diamond_coeff_eval [DecidableRel (· < · : P → P → Prop)] (K : OrderIdeal P) {x y : P}
    (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y) (z : P) :
    let Kx := K.ins x hx
    let Ky := K.ins y hy
    let Kxy := Kx.ins y (addable_ins_of_ne hx hy hxy)
    diagCoeff Kxy z - diagCoeff Kx z - diagCoeff Ky z + diagCoeff K z =
      if K.isMaximal z ∧ z < x ∧ z < y then 1
      else if z ∉ Kxy ∧ x < z ∧ y < z ∧ (∀ t : P, t < z → t ∈ Kxy) then -1
      else 0 := by
  intro Kx Ky Kxy
  have hnx_lt_y : ¬ x < y := fun hlt => hx.1 (hy.2 x hlt)
  have hny_lt_x : ¬ y < x := fun hlt => hy.1 (hx.2 y hlt)
  have hnx_lt_K : ∀ w ∈ K, ¬ x < w := fun w hw hlt => hx.1 (K.isLower hw hlt.le)
  have hny_lt_K : ∀ w ∈ K, ¬ y < w := fun w hw hlt => hy.1 (K.isLower hw hlt.le)
  by_cases hzx : z = x
  · subst hzx
    have hnmaxK : ¬ K.isMaximal z := fun hm => hx.1 hm.1
    have hmaxKx : Kx.isMaximal z := by
      refine ⟨mem_insert_self z K.carrier, fun w hw hlt => ?_⟩
      rcases mem_insert.mp hw with rfl | hwK
      · exact lt_irrefl _ hlt
      · exact hnx_lt_K w hwK hlt
    have hnmaxKy : ¬ Ky.isMaximal z := by
      intro hm
      rcases mem_insert.mp hm.1 with rfl | hzK
      · exact hxy rfl
      · exact hx.1 hzK
    have haddKy : Ky.addable z := addable_ins_of_ne hy hx hxy.symm
    have hmaxKxy : Kxy.isMaximal z := by
      refine ⟨mem_insert_of_mem (mem_insert_self z K.carrier), fun w hw hlt => ?_⟩
      rcases mem_insert.mp hw with rfl | hwKx
      · exact hnx_lt_y hlt
      · rcases mem_insert.mp hwKx with rfl | hwK
        · exact lt_irrefl _ hlt
        · exact hnx_lt_K w hwK hlt
    have hzKxy : z ∈ Kxy := hmaxKxy.1
    rw [diagCoeff_eq, diagCoeff_eq, diagCoeff_eq, diagCoeff_eq]
    simp [hnmaxK, hx, hmaxKx, hnmaxKy, haddKy, hmaxKxy, hzKxy]
  · by_cases hzy : z = y
    · subst hzy
      have hnmaxK : ¬ K.isMaximal z := fun hm => hy.1 hm.1
      have hnmaxKx : ¬ Kx.isMaximal z := by
        intro hm
        rcases mem_insert.mp hm.1 with rfl | hzK
        · exact hxy rfl
        · exact hy.1 hzK
      have haddKx : Kx.addable z := addable_ins_of_ne hx hy hxy
      have hmaxKy : Ky.isMaximal z := by
        refine ⟨mem_insert_self z K.carrier, fun w hw hlt => ?_⟩
        rcases mem_insert.mp hw with rfl | hwK
        · exact lt_irrefl _ hlt
        · exact hny_lt_K w hwK hlt
      have hmaxKxy : Kxy.isMaximal z := by
        refine ⟨mem_insert_self z Kx.carrier, fun w hw hlt => ?_⟩
        rcases mem_insert.mp hw with rfl | hwKx
        · exact lt_irrefl _ hlt
        · rcases mem_insert.mp hwKx with rfl | hwK
          · exact hny_lt_x hlt
          · exact hny_lt_K w hwK hlt
      have hzKxy : z ∈ Kxy := hmaxKxy.1
      rw [diagCoeff_eq, diagCoeff_eq, diagCoeff_eq, diagCoeff_eq]
      simp [hnmaxK, hy, hnmaxKx, haddKx, hmaxKy, hmaxKxy, hzKxy]
    · by_cases hzK : z ∈ K
      · have hzKx : z ∈ Kx := mem_insert_of_mem hzK
        have hzKy : z ∈ Ky := mem_insert_of_mem hzK
        have hzKxy : z ∈ Kxy := mem_insert_of_mem hzKx
        have hnaddK : ¬ K.addable z := fun ha => ha.1 hzK
        have hnaddKx : ¬ Kx.addable z := fun ha => ha.1 hzKx
        have hnaddKy : ¬ Ky.addable z := fun ha => ha.1 hzKy
        have hnaddKxy : ¬ Kxy.addable z := fun ha => ha.1 hzKxy
        by_cases hmaxK : K.isMaximal z
        · have hmaxKx_iff : Kx.isMaximal z ↔ ¬ z < x := by
            refine ⟨fun hm hlt => hm.2 x (mem_insert_self x K.carrier) hlt, fun hnlt => ⟨hzKx, ?_⟩⟩
            intro w hw hzw
            rcases mem_insert.mp hw with rfl | hwK
            · exact hnlt hzw
            · exact hmaxK.2 w hwK hzw
          have hmaxKy_iff : Ky.isMaximal z ↔ ¬ z < y := by
            refine ⟨fun hm hlt => hm.2 y (mem_insert_self y K.carrier) hlt, fun hnlt => ⟨hzKy, ?_⟩⟩
            intro w hw hzw
            rcases mem_insert.mp hw with rfl | hwK
            · exact hnlt hzw
            · exact hmaxK.2 w hwK hzw
          have hmaxKxy_iff : Kxy.isMaximal z ↔ ¬ z < x ∧ ¬ z < y := by
            refine ⟨fun hm => ⟨fun hlt => hm.2 x (mem_insert_of_mem (mem_insert_self x K.carrier)) hlt,
              fun hlt => hm.2 y (mem_insert_self y Kx.carrier) hlt⟩, fun ⟨hnx, hny⟩ => ⟨hzKxy, ?_⟩⟩
            intro w hw hzw
            rcases mem_insert.mp hw with rfl | hwKx
            · exact hny hzw
            · rcases mem_insert.mp hwKx with rfl | hwK
              · exact hnx hzw
              · exact hmaxK.2 w hwK hzw
          by_cases hzx_lt : z < x <;> by_cases hzy_lt : z < y <;>
            (rw [diagCoeff_eq, diagCoeff_eq, diagCoeff_eq, diagCoeff_eq];
             simp [hmaxK, hnaddKx, hnaddKy, hnaddKxy, hzKxy,
               hmaxKx_iff, hmaxKy_iff, hmaxKxy_iff, hzx_lt, hzy_lt])
        · have hnmaxKx : ¬ Kx.isMaximal z := fun hm =>
            hmaxK ⟨hzK, fun w hwK => hm.2 w (mem_insert_of_mem hwK)⟩
          have hnmaxKy : ¬ Ky.isMaximal z := fun hm =>
            hmaxK ⟨hzK, fun w hwK => hm.2 w (mem_insert_of_mem hwK)⟩
          have hnmaxKxy : ¬ Kxy.isMaximal z := fun hm =>
            hmaxK ⟨hzK, fun w hwK => hm.2 w (mem_insert_of_mem (mem_insert_of_mem hwK))⟩
          rw [diagCoeff_eq, diagCoeff_eq, diagCoeff_eq, diagCoeff_eq]
          simp [hmaxK, hnmaxKx, hnmaxKy, hnmaxKxy,
            hnaddK, hnaddKx, hnaddKy, hnaddKxy, hzKxy]
      · have hzKx : z ∉ Kx := by
          rw [← mem_carrier, ins_carrier, mem_insert, not_or]; exact ⟨hzx, hzK⟩
        have hzKy : z ∉ Ky := by
          rw [← mem_carrier, ins_carrier, mem_insert, not_or]; exact ⟨hzy, hzK⟩
        have hzKxy : z ∉ Kxy := by
          rw [← mem_carrier, ins_carrier, mem_insert, not_or]; exact ⟨hzy, hzKx⟩
        have hnmaxK : ¬ K.isMaximal z := fun hm => hzK hm.1
        have hnmaxKx : ¬ Kx.isMaximal z := fun hm => hzKx hm.1
        have hnmaxKy : ¬ Ky.isMaximal z := fun hm => hzKy hm.1
        have hnmaxKxy : ¬ Kxy.isMaximal z := fun hm => hzKxy hm.1
        by_cases hall : ∀ t : P, t < z → t ∈ Kxy
        · have haddKxy : Kxy.addable z := ⟨hzKxy, hall⟩
          have haddKx_iff : Kx.addable z ↔ ¬ y < z := by
            refine ⟨fun ha hyz => (mem_insert.mp (ha.2 y hyz)).elim hxy.symm hy.1, fun hnyz => ⟨hzKx, ?_⟩⟩
            intro t htz
            rcases mem_insert.mp (hall t htz) with rfl | htKx
            · exact absurd htz hnyz
            · exact htKx
          have haddKy_iff : Ky.addable z ↔ ¬ x < z := by
            refine ⟨fun ha hxz => (mem_insert.mp (ha.2 x hxz)).elim hxy hx.1, fun hnxz => ⟨hzKy, ?_⟩⟩
            intro t htz
            rcases mem_insert.mp (hall t htz) with rfl | htKx
            · exact mem_insert_self t K.carrier
            · rcases mem_insert.mp htKx with rfl | htK
              · exact absurd htz hnxz
              · exact mem_insert_of_mem htK
          have haddK_iff : K.addable z ↔ ¬ x < z ∧ ¬ y < z := by
            refine ⟨fun ha => ⟨fun hxz => hx.1 (ha.2 x hxz), fun hyz => hy.1 (ha.2 y hyz)⟩,
              fun ⟨hnxz, hnyz⟩ => ⟨hzK, ?_⟩⟩
            intro t htz
            rcases mem_insert.mp (hall t htz) with rfl | htKx
            · exact absurd htz hnyz
            · rcases mem_insert.mp htKx with rfl | htK
              · exact absurd htz hnxz
              · exact htK
          by_cases hxz : x < z <;> by_cases hyz : y < z <;>
            (rw [diagCoeff_eq, diagCoeff_eq, diagCoeff_eq, diagCoeff_eq];
             simp only [hnmaxK, hnmaxKx, hnmaxKy, hnmaxKxy, hzKxy,
               haddKxy, haddKx_iff, haddKy_iff, haddK_iff, hxz, hyz,
               not_true_eq_false, not_false_eq_true, and_self, and_true, true_and,
               false_and, and_false, ↓reduceIte];
             (try split_ifs); omega)
        · have hnaddKxy : ¬ Kxy.addable z := fun ha => hall ha.2
          have hnaddKx : ¬ Kx.addable z := fun ha =>
            hall fun t htz => mem_insert_of_mem (ha.2 t htz)
          have hnaddKy : ¬ Ky.addable z := fun ha => hall fun t htz => by
            rcases mem_insert.mp (ha.2 t htz) with rfl | htK
            · exact mem_insert_self t Kx.carrier
            · exact mem_insert_of_mem (mem_insert_of_mem htK)
          have hnaddK : ¬ K.addable z := fun ha =>
            hall fun t htz => mem_insert_of_mem (mem_insert_of_mem (ha.2 t htz))
          rw [diagCoeff_eq, diagCoeff_eq, diagCoeff_eq, diagCoeff_eq]
          simp [hnmaxK, hnmaxKx, hnmaxKy, hnmaxKxy, hzKxy, hall,
            hnaddK, hnaddKx, hnaddKy, hnaddKxy]

/-- Poset minimality predicate `u ∈ min(P)`: no `z : P` satisfies `z < u`. -/
def IsPosetMin {Q : Type*} [Preorder Q] (u : Q) : Prop :=
  ∀ z : Q, ¬ z < u

/-- **Abstract Diamond-Kill Theorem (`abstract_no_cover_L`):**
In any nonempty finite poset `P`, if every minimal element `u` admits distinct `x, y > u`
whose strict predecessors are all minimal in `P`, with `u` their unique common strict
predecessor and no `w > x, y` having `pred(w) \ (pred(x) ∪ pred(y)) = {x, y}`, then no
down-cover-supported operator `L` over a characteristic-zero commutative ring satisfies
`[U, L] = H`. -/
theorem abstract_no_cover_L [DecidableRel (· < · : P → P → Prop)]
    {R : Type*} [CommRing R] [CharZero R]
    [Nonempty P]
    (hkill : ∀ u : P, IsPosetMin u →
      ∃ x y : P, x ≠ y ∧ u < x ∧ u < y ∧
        (∀ z : P, z < x → IsPosetMin z) ∧
        (∀ z : P, z < y → IsPosetMin z) ∧
        (∀ z : P, z < x → z < y → z = u) ∧
        (∀ w : P, x < w → y < w → ∃ t : P, t < w ∧ ¬ (t < x ∨ t < y) ∧ t ≠ x ∧ t ≠ y)) :
    ¬ ∃ L : Matrix (OrderIdeal P) (OrderIdeal P) R,
      IsDownCoverSupported L ∧ IsCommutatorH (plainU P R) L := by
  rintro ⟨L, hL, hcomm⟩
  have hfu_zero : ∀ u : P, IsPosetMin u → edgeFn L u = 0 := by
    intro u hu
    obtain ⟨x, y, hxy, hux, huy, hpx, hpy, huniq, hnow⟩ := hkill u hu
    let K : OrderIdeal P :=
      { carrier := Finset.univ.filter (fun z : P => (z ≤ x ∧ z ≠ x) ∨ (z ≤ y ∧ z ≠ y))
        isLower := fun z w hw hzw => by
          simp only [mem_filter, mem_univ, true_and, ← lt_iff_le_and_ne] at hw ⊢
          have hwmin : IsPosetMin w := hw.elim (hpx w) (hpy w)
          rcases eq_or_lt_of_le hzw with rfl | hlt
          · exact hw
          · exact absurd hlt (hwmin z) }
    have hK_car : K.carrier =
        Finset.univ.filter (fun z : P => (z ≤ x ∧ z ≠ x) ∨ (z ≤ y ∧ z ≠ y)) := rfl
    have hxK : K.addable x := by
      refine ⟨?_, fun z hzx => mem_filter.mpr ⟨mem_univ z, Or.inl (lt_iff_le_and_ne.mp hzx)⟩⟩
      rw [← mem_carrier, hK_car, mem_filter]
      rintro ⟨_, hxx | hxy_lt⟩
      · exact hxx.2 rfl
      · exact hpy x (lt_iff_le_and_ne.mpr hxy_lt) u hux
    have hyK : K.addable y := by
      refine ⟨?_, fun z hzy => mem_filter.mpr ⟨mem_univ z, Or.inr (lt_iff_le_and_ne.mp hzy)⟩⟩
      rw [← mem_carrier, hK_car, mem_filter]
      rintro ⟨_, hyx_lt | hyy⟩
      · exact hpx y (lt_iff_le_and_ne.mpr hyx_lt) u huy
      · exact hyy.2 rfl
    let Kx := K.ins x hxK
    let Ky := K.ins y hyK
    let Kxy := Kx.ins y (addable_ins_of_ne hxK hyK hxy)
    have hKx_def : Kx = K.ins x hxK := rfl
    have hKy_def : Ky = K.ins y hyK := rfl
    have hKxy_def : Kxy = Kx.ins y (addable_ins_of_ne hxK hyK hxy) := rfl
    have eqK := diag_sum_edgeFn hL hcomm K
    have eqKx := diag_sum_edgeFn hL hcomm Kx
    have eqKy := diag_sum_edgeFn hL hcomm Ky
    have eqKxy := diag_sum_edgeFn hL hcomm Kxy
    have hRHS_alt : (2 * (Kxy.card : R) - (Fintype.card P : R)) -
        (2 * (Kx.card : R) - (Fintype.card P : R)) -
        (2 * (Ky.card : R) - (Fintype.card P : R)) +
        (2 * (K.card : R) - (Fintype.card P : R)) = 0 := by
      have c1 : Kx.card = K.card + 1 := card_ins K x hxK
      have c2 : Ky.card = K.card + 1 := card_ins K y hyK
      have c3 : Kxy.card = Kx.card + 1 := card_ins Kx y _
      rw [c3, c1, c2]
      push_cast
      ring
    have hLHS_alt : (∑ z : P, ((diagCoeff Kxy z - diagCoeff Kx z -
        diagCoeff Ky z + diagCoeff K z : ℤ) : R) * edgeFn L z) = 0 := by
      calc
        (∑ z : P, ((diagCoeff Kxy z - diagCoeff Kx z -
            diagCoeff Ky z + diagCoeff K z : ℤ) : R) * edgeFn L z)
          = (∑ z : P, (diagCoeff Kxy z : R) * edgeFn L z) -
            (∑ z : P, (diagCoeff Kx z : R) * edgeFn L z) -
            (∑ z : P, (diagCoeff Ky z : R) * edgeFn L z) +
            (∑ z : P, (diagCoeff K z : R) * edgeFn L z) := by
            simp only [← sum_add_distrib, ← sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            push_cast
            ring
        _ = 0 := by rw [eqKxy, eqKx, eqKy, eqK, hRHS_alt]
    have hu_maxK : K.isMaximal u := by
      refine ⟨mem_filter.mpr ⟨mem_univ u, Or.inl (lt_iff_le_and_ne.mp hux)⟩, fun w hw huw => ?_⟩
      have hw_or : w < x ∨ w < y := by
        simpa only [← lt_iff_le_and_ne] using (mem_filter.mp hw).2
      have hwmin : IsPosetMin w := hw_or.elim (hpx w) (hpy w)
      exact hwmin u huw
    have hsingle : (∑ z : P, ((diagCoeff Kxy z - diagCoeff Kx z -
        diagCoeff Ky z + diagCoeff K z : ℤ) : R) * edgeFn L z) = edgeFn L u := by
      rw [Finset.sum_eq_single u]
      · have hcu : diagCoeff Kxy u - diagCoeff Kx u - diagCoeff Ky u + diagCoeff K u =
            if K.isMaximal u ∧ u < x ∧ u < y then 1
            else if u ∉ Kxy ∧ x < u ∧ y < u ∧ (∀ t : P, t < u → t ∈ Kxy) then -1
            else 0 := diamond_coeff_eval K hxK hyK hxy u
        rw [hcu]
        simp [hu_maxK, hux, huy]
      · intro z _ hzu
        have hcz : diagCoeff Kxy z - diagCoeff Kx z - diagCoeff Ky z + diagCoeff K z =
            if K.isMaximal z ∧ z < x ∧ z < y then 1
            else if z ∉ Kxy ∧ x < z ∧ y < z ∧ (∀ t : P, t < z → t ∈ Kxy) then -1
            else 0 := diamond_coeff_eval K hxK hyK hxy z
        rw [hcz]
        have hn1 : ¬ (K.isMaximal z ∧ z < x ∧ z < y) := by
          rintro ⟨_, hzx, hzy⟩
          exact hzu (huniq z hzx hzy)
        have hn2 : ¬ (z ∉ Kxy ∧ x < z ∧ y < z ∧ ∀ t : P, t < z → t ∈ Kxy) := by
          rintro ⟨_, hxz, hyz, hall⟩
          obtain ⟨t, htz, ht_notK, htx, hty⟩ := hnow z hxz hyz
          have ht_in : t ∈ Kxy.carrier := hall t htz
          rw [hKxy_def, ins_carrier, hKx_def, ins_carrier, hK_car] at ht_in
          simp only [mem_insert, mem_filter, mem_univ, true_and, ← lt_iff_le_and_ne] at ht_in
          rcases ht_in with rfl | rfl | htK
          · exact hty rfl
          · exact htx rfl
          · exact ht_notK htK
        simp [hn1, hn2]
      · intro hnotMem
        exact absurd (mem_univ u) hnotMem
    rw [← hsingle, hLHS_alt]
  have eqBot := diag_sum_edgeFn hL hcomm (⊥ : OrderIdeal P)
  have hBotLHS : (∑ z : P, (diagCoeff (⊥ : OrderIdeal P) z : R) * edgeFn L z) = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have hnmax : ¬ (⊥ : OrderIdeal P).isMaximal z := fun hm => notMem_bot z hm.1
    by_cases hadd : (⊥ : OrderIdeal P).addable z
    · have hzmin : IsPosetMin z := fun t htz => notMem_bot t (hadd.2 t htz)
      rw [hfu_zero z hzmin, mul_zero]
    · rw [diagCoeff_eq]; simp [hnmax, hadd]
  rw [hBotLHS, card_bot, Nat.cast_zero, mul_zero, zero_sub] at eqBot
  have hcard_zero : (Fintype.card P : R) = 0 := neg_eq_zero.mp eqBot.symm
  exact absurd (Nat.cast_eq_zero.mp hcard_zero) (Nat.ne_of_gt Fintype.card_pos)

end AbstractDiamond

/-! ## 3. Exact Interior Flip-Height Poset `DominoPoset m n`, Lemma A1, Lemma A2, & Theorem A -/

section DominoBoard

/-- Even floor `m' = 2 ⌊m / 2⌋` used in Lemma A1's minimum Thurston height formula. -/
def evenDown (m : ℕ) : ℕ := 2 * (m / 2)

/-- Even ceiling `n'' = 2 ⌈n / 2⌉` used in Lemma A1's minimum Thurston height formula. -/
def evenUp (n : ℕ) : ℕ := 2 * ((n + 1) / 2)

/-- Even ceiling `2 ⌈m / 2⌉` used in the dual maximum Thurston height formula. -/
def oddUp (m : ℕ) : ℕ := 2 * ((m + 1) / 2)

/-- Even floor `2 ⌊n / 2⌋` used in the dual maximum Thurston height formula. -/
def oddDown (n : ℕ) : ℕ := 2 * (n / 2)

/-- Grid vertex parity `p(r, c) = (r + c) mod 2 ∈ {0, 1}`. -/
def gridParity (r c : ℕ) : ℤ := ((r + c) % 2 : ℕ)

/-- **Lemma A1 closed-form minimum Thurston height function `h_min(r, c)`** on the
`(m + 1) × (n + 1)` vertex grid of an `m × n` rectangle. -/
def hMin (m n r c : ℕ) : ℤ :=
  max (-2 * min (r : ℤ) ((evenDown m : ℤ) - r) - gridParity r c)
      (-2 * min (c : ℤ) ((evenUp n : ℤ) - c) + gridParity r c)

/-- Closed-form maximum Thurston height function `h_max(r, c)` on the `(m + 1) × (n + 1)`
vertex grid of an `m × n` rectangle. -/
def hMax (m n r c : ℕ) : ℤ :=
  min (min (2 * (r : ℤ) - gridParity r c) (2 * ((oddUp m : ℤ) - r) - gridParity r c))
      (min (2 * (c : ℤ) + gridParity r c) (2 * ((oddDown n : ℤ) - c) + gridParity r c))

/-- Directed Thurston Lipschitz metric `d_Th((r₀, c₀), (r, c))` on `ℤ²`. -/
def dTh (r₀ c₀ r c : ℕ) : ℤ :=
  max (2 * max ((r : ℤ) - r₀) ((r₀ : ℤ) - r) + gridParity r₀ c₀ - gridParity r c)
      (2 * max ((c : ℤ) - c₀) ((c₀ : ℤ) - c) + gridParity r c - gridParity r₀ c₀)

theorem dTh_triangle (r₁ c₁ r₂ c₂ r₃ c₃ : ℕ) :
    dTh r₁ c₁ r₃ c₃ ≤ dTh r₁ c₁ r₂ c₂ + dTh r₂ c₂ r₃ c₃ := by
  refine max_le ?_ ?_
  · have h1 : 2 * max ((r₂ : ℤ) - r₁) ((r₁ : ℤ) - r₂) + gridParity r₁ c₁ - gridParity r₂ c₂ ≤
        dTh r₁ c₁ r₂ c₂ := le_max_left _ _
    have h2 : 2 * max ((r₃ : ℤ) - r₂) ((r₂ : ℤ) - r₃) + gridParity r₂ c₂ - gridParity r₃ c₃ ≤
        dTh r₂ c₂ r₃ c₃ := le_max_left _ _
    omega
  · have h1 : 2 * max ((c₂ : ℤ) - c₁) ((c₁ : ℤ) - c₂) + gridParity r₂ c₂ - gridParity r₁ c₁ ≤
        dTh r₁ c₁ r₂ c₂ := le_max_right _ _
    have h2 : 2 * max ((c₃ : ℤ) - c₂) ((c₂ : ℤ) - c₃) + gridParity r₃ c₃ - gridParity r₂ c₂ ≤
        dTh r₂ c₂ r₃ c₃ := le_max_right _ _
    omega

theorem even_or_even_of_even_mul {m n : ℕ} (h : Even (m * n)) :
    m % 2 = 0 ∨ n % 2 = 0 := by
  rcases Nat.even_mul.mp h with hm | hn
  · exact Or.inl (Nat.even_iff.mp hm)
  · exact Or.inr (Nat.even_iff.mp hn)

/-! ### Lemma A1: Validity and Pointwise Minimality of `hMin m n` -/

/-- Exact validity predicate for a Thurston height function `h` on the `(m + 1) × (n + 1)`
grid of an `m × n` domino board: fixed boundary heights around `∂([0, m] × [0, n])` and
`Δh ∈ {+1, -3}` along every directed grid edge with a black cell on the left. -/
structure ValidThurstonHeight (m n : ℕ) (h : ℕ → ℕ → ℤ) : Prop where
  top_bd : ∀ c ≤ n, h 0 c = -gridParity 0 c
  left_bd : ∀ r ≤ m, h r 0 = gridParity r 0
  bot_bd : ∀ c ≤ n, h m c = 2 * ((m % 2 : ℕ) : ℤ) - gridParity m c
  right_bd : ∀ r ≤ m, h r n = -2 * ((n % 2 : ℕ) : ℤ) + gridParity r n
  horiz_step : ∀ r ≤ m, ∀ c < n,
    h r (c + 1) - h r c = 2 * gridParity r c - 1 ∨
      h r (c + 1) - h r c = 3 - 6 * gridParity r c
  vert_step : ∀ r < m, ∀ c ≤ n,
    h (r + 1) c - h r c = 1 - 2 * gridParity r c ∨
      h (r + 1) c - h r c = 6 * gridParity r c - 3

/-- **Lemma A1 (Part 1 — Validity):** For every `m, n ≥ 3` with `Even (m * n)`, `hMin m n` is a
valid Thurston height function on the `m × n` rectangle. -/
theorem lemma_A1_hMin_valid {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    ValidThurstonHeight m n (hMin m n) := by
  have hpar := even_or_even_of_even_mul hev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc; simp only [hMin, gridParity, evenDown, evenUp]; omega
  · intro r hr; simp only [hMin, gridParity, evenDown, evenUp]; omega
  · intro c hc; simp only [hMin, gridParity, evenDown, evenUp]; omega
  · intro r hr; simp only [hMin, gridParity, evenDown, evenUp]; omega
  · intro r hr c hc; simp only [hMin, gridParity, evenDown, evenUp]; omega
  · intro r hr c hc; simp only [hMin, gridParity, evenDown, evenUp]; omega

/-- **Lemma A1 (Part 2 — Pointwise Minimality):** Every valid Thurston height function `h` on an
`m × n` rectangle (`m, n ≥ 3`, `Even (m * n)`) satisfies `hMin m n r c ≤ h r c` at every grid
vertex `(r, c) ∈ [0, m] × [0, n]`. -/
theorem lemma_A1_hMin_le {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    {h : ℕ → ℕ → ℤ} (hh : ValidThurstonHeight m n h)
    {r c : ℕ} (hr : r ≤ m) (hc : c ≤ n) :
    hMin m n r c ≤ h r c := by
  have hpar := even_or_even_of_even_mul hev
  have hT : -2 * (r : ℤ) - gridParity r c ≤ h r c := by
    induction r with
    | zero => rw [hh.top_bd c hc]; omega
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hr
      have ihk := ih (le_of_lt hk_lt)
      have hstep := hh.vert_step k hk_lt c hc
      simp only [gridParity] at ihk hstep ⊢
      omega
  have hB : -2 * ((evenDown m : ℤ) - r) - gridParity r c ≤ h r c := by
    clear hT
    suffices ∀ d : ℕ, ∀ r' ≤ m, m - r' = d →
        -2 * ((evenDown m : ℤ) - r') - gridParity r' c ≤ h r' c from
      this (m - r) r hr rfl
    intro d
    induction d with
    | zero =>
      intro r' hr' hd
      have hr_eq : r' = m := by omega
      subst hr_eq
      rw [hh.bot_bd c hc]
      simp only [gridParity, evenDown]
      omega
    | succ d ih =>
      intro r' hr' hd
      have hr'_lt : r' < m := by omega
      have ih_next := ih (r' + 1) hr'_lt (by omega)
      have hstep := hh.vert_step r' hr'_lt c hc
      simp only [gridParity, evenDown] at ih_next hstep ⊢
      omega
  have hL : -2 * (c : ℤ) + gridParity r c ≤ h r c := by
    clear hT hB
    induction c with
    | zero => rw [hh.left_bd r hr]; omega
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hc
      have ihk := ih (le_of_lt hk_lt)
      have hstep := hh.horiz_step r hr k hk_lt
      simp only [gridParity] at ihk hstep ⊢
      omega
  have hR : -2 * ((evenUp n : ℤ) - c) + gridParity r c ≤ h r c := by
    clear hT hB hL
    suffices ∀ d : ℕ, ∀ c' ≤ n, n - c' = d →
        -2 * ((evenUp n : ℤ) - c') + gridParity r c' ≤ h r c' from
      this (n - c) c hc rfl
    intro d
    induction d with
    | zero =>
      intro c' hc' hd
      have hc_eq : c' = n := by omega
      subst hc_eq
      rw [hh.right_bd r hr]
      simp only [gridParity, evenUp]
      omega
    | succ d ih =>
      intro c' hc' hd
      have hc'_lt : c' < n := by omega
      have ih_next := ih (c' + 1) hc'_lt (by omega)
      have hstep := hh.horiz_step r hr c' hc'_lt
      simp only [gridParity, evenUp] at ih_next hstep ⊢
      omega
  simp only [hMin]
  omega

/-! ### Definition and PartialOrder / Fintype Instances of `DominoPoset m n` -/

/-- The Birkhoff join-irreducible flip-height poset `P_{m, n}` of the checkerboard-oriented
domino flip lattice `L(m, n) = J(P_{m, n})`. Each element `(i, j, layer)` represents the
`(layer + 1)`-th up-flip of interior `2 × 2` plaquette `(i, j)` (`0 ≤ i ≤ m - 2`,
`0 ≤ j ≤ n - 2`), raising the center vertex `(i + 1, j + 1)` from `hMin + 4 * layer` to
`hMin + 4 * (layer + 1) ≤ hMax`. -/
@[ext]
structure DominoPoset (m n : ℕ) where
  i : ℕ
  j : ℕ
  layer : ℕ
  hi : i + 1 < m
  hj : j + 1 < n
  hlayer : hMin m n (i + 1) (j + 1) + 4 * ((layer : ℤ) + 1) ≤ hMax m n (i + 1) (j + 1)
  deriving DecidableEq

namespace DominoPoset

/-- Thurston height level `H(i, j, ℓ) = h_min(i + 1, j + 1) + 4ℓ` at which the flip occurs. -/
def heightLevel {m n : ℕ} (x : DominoPoset m n) : ℤ :=
  hMin m n (x.i + 1) (x.j + 1) + 4 * (x.layer : ℤ)

theorem layer_lt_pred_rows {m n : ℕ} (x : DominoPoset m n) : x.layer < m - 1 := by
  have h := x.hlayer
  have hi := x.hi
  simp only [hMin, hMax, gridParity, evenDown, evenUp, oddUp, oddDown] at h
  omega

instance instPartialOrder (m n : ℕ) : PartialOrder (DominoPoset m n) where
  le x y := dTh (x.i + 1) (x.j + 1) (y.i + 1) (y.j + 1) ≤ y.heightLevel - x.heightLevel
  le_refl x := by
    simp only [dTh, heightLevel]
    omega
  le_trans x y z hxy hyz := by
    have htri := dTh_triangle (x.i + 1) (x.j + 1) (y.i + 1) (y.j + 1) (z.i + 1) (z.j + 1)
    linarith
  le_antisymm x y hxy hyx := by
    have hsum : dTh (x.i + 1) (x.j + 1) (y.i + 1) (y.j + 1) +
        dTh (y.i + 1) (y.j + 1) (x.i + 1) (x.j + 1) ≤ 0 := by linarith
    have hi_eq : x.i = y.i := by
      have h1 : 2 * max ((y.i + 1 : ℕ) - (x.i + 1 : ℕ) : ℤ) ((x.i + 1 : ℕ) - (y.i + 1 : ℕ) : ℤ) +
          gridParity (x.i + 1) (x.j + 1) - gridParity (y.i + 1) (y.j + 1) ≤
          dTh (x.i + 1) (x.j + 1) (y.i + 1) (y.j + 1) := le_max_left _ _
      have h2 : 2 * max ((x.i + 1 : ℕ) - (y.i + 1 : ℕ) : ℤ) ((y.i + 1 : ℕ) - (x.i + 1 : ℕ) : ℤ) +
          gridParity (y.i + 1) (y.j + 1) - gridParity (x.i + 1) (x.j + 1) ≤
          dTh (y.i + 1) (y.j + 1) (x.i + 1) (x.j + 1) := le_max_left _ _
      omega
    have hj_eq : x.j = y.j := by
      have h1 : 2 * max ((y.j + 1 : ℕ) - (x.j + 1 : ℕ) : ℤ) ((x.j + 1 : ℕ) - (y.j + 1 : ℕ) : ℤ) +
          gridParity (y.i + 1) (y.j + 1) - gridParity (x.i + 1) (x.j + 1) ≤
          dTh (x.i + 1) (x.j + 1) (y.i + 1) (y.j + 1) := le_max_right _ _
      have h2 : 2 * max ((x.j + 1 : ℕ) - (y.j + 1 : ℕ) : ℤ) ((y.j + 1 : ℕ) - (x.j + 1 : ℕ) : ℤ) +
          gridParity (x.i + 1) (x.j + 1) - gridParity (y.i + 1) (y.j + 1) ≤
          dTh (y.i + 1) (y.j + 1) (x.i + 1) (x.j + 1) := le_max_right _ _
      omega
    have hl_eq : x.layer = y.layer := by
      simp only [dTh, heightLevel, hi_eq, hj_eq] at hxy hyx
      omega
    exact DominoPoset.ext hi_eq hj_eq hl_eq

theorem le_def {m n : ℕ} {x y : DominoPoset m n} :
    x ≤ y ↔ dTh (x.i + 1) (x.j + 1) (y.i + 1) (y.j + 1) ≤ y.heightLevel - x.heightLevel :=
  Iff.rfl

theorem lt_of_le_of_heightLevel_lt {m n : ℕ} {x y : DominoPoset m n}
    (hle : x ≤ y) (hh : x.heightLevel < y.heightLevel) : x < y :=
  lt_of_le_of_ne hle (fun h => by rw [h] at hh; exact lt_irrefl _ hh)

instance instDecidableLE (m n : ℕ) : DecidableRel (· ≤ · : DominoPoset m n → DominoPoset m n → Prop) :=
  fun x y => inferInstanceAs
    (Decidable (dTh (x.i + 1) (x.j + 1) (y.i + 1) (y.j + 1) ≤ y.heightLevel - x.heightLevel))

instance instDecidableLT (m n : ℕ) : DecidableRel (· < · : DominoPoset m n → DominoPoset m n → Prop) :=
  fun x y => decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Decidable validity test for `(i, j, layer)` inside `Fin (m - 1) × Fin (n - 1) × Fin (m - 1)`. -/
def isValidTriple (m n : ℕ) (t : Fin (m - 1) × Fin (n - 1) × Fin (m - 1)) : Bool :=
  decide (hMin m n (t.1.1 + 1) (t.2.1.1 + 1) + 4 * ((t.2.2.1 : ℤ) + 1) ≤
    hMax m n (t.1.1 + 1) (t.2.1.1 + 1))

/-- Fast computable `Fintype (DominoPoset m n)` embedding into the tight box
`Fin (m - 1) × Fin (n - 1) × Fin (m - 1)` (`12` points on `3 × 4`, `27` points on `4 × 4`). -/
instance instFintype (m n : ℕ) : Fintype (DominoPoset m n) where
  elems := ((Finset.univ : Finset (Fin (m - 1) × Fin (n - 1) × Fin (m - 1))).filter
    (fun t => isValidTriple m n t = true)).attach.map
    ⟨fun s =>
      { i := s.1.1.1
        j := s.1.2.1.1
        layer := s.1.2.2.1
        hi := by have := s.1.1.2; omega
        hj := by have := s.1.2.1.2; omega
        hlayer := by
          have hs : isValidTriple m n s.1 = true := (Finset.mem_filter.mp s.2).2
          exact of_decide_eq_true hs },
     fun s₁ s₂ h => by
       apply Subtype.ext
       rcases s₁ with ⟨⟨i₁, j₁, l₁⟩, _⟩
       rcases s₂ with ⟨⟨i₂, j₂, l₂⟩, _⟩
       have hi : i₁ = i₂ := Fin.ext (congrArg DominoPoset.i h)
       have hj : j₁ = j₂ := Fin.ext (congrArg DominoPoset.j h)
       have hl : l₁ = l₂ := Fin.ext (congrArg DominoPoset.layer h)
       simp [hi, hj, hl]⟩
  complete x := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and]
    have hlt_i : x.i < m - 1 := by have := x.hi; omega
    have hlt_j : x.j < n - 1 := by have := x.hj; omega
    have hlt_l : x.layer < m - 1 := x.layer_lt_pred_rows
    refine ⟨⟨(⟨x.i, hlt_i⟩, ⟨x.j, hlt_j⟩, ⟨x.layer, hlt_l⟩), ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true x.hlayer⟩
    · ext <;> rfl

/-- Every interior plaquette `(i, j)` (`i + 1 < m`, `j + 1 < n`) has at least layer `0` in
`DominoPoset m n` for all `m, n ≥ 3` with `Even (m * n)`. -/
def mkLayer0 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < n) : DominoPoset m n where
  i := i
  j := j
  layer := 0
  hi := hi
  hj := hj
  hlayer := by
    have hpar := even_or_even_of_even_mul hev
    simp only [hMin, hMax, gridParity, evenDown, evenUp, oddUp, oddDown]
    omega

theorem dominoPoset_nonempty {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    Nonempty (DominoPoset m n) :=
  ⟨mkLayer0 hm hn hev 0 0 (by omega) (by omega)⟩

end DominoPoset

/-! ### Pure-Kernel `decide` Checks on `3 × 4` and `4 × 4` -/

/-- Pure-kernel check: `|P_{3, 4}| = 6`. -/
theorem card_dominoPoset_3x4 : Fintype.card (DominoPoset 3 4) = 6 := by decide

/-- Pure-kernel check: `|L(3, 4)| = |J(P_{3, 4})| = 11`. -/
theorem card_orderIdeal_3x4 : Fintype.card (OrderIdeal (DominoPoset 3 4)) = 11 := by decide

/-- Pure-kernel check: `|P_{4, 4}| = 10`. -/
theorem card_dominoPoset_4x4 : Fintype.card (DominoPoset 4 4) = 10 := by decide

/-- Pure-kernel check: `|L(4, 4)| = |J(P_{4, 4})| = 36`. -/
theorem card_orderIdeal_4x4 : Fintype.card (OrderIdeal (DominoPoset 4 4)) = 36 := by decide

/-! ### Lemma A2: Classification of Minimal Elements & Opposite-Neighbor Diamond Obstruction -/

section LemmaA2

open DominoPoset

private theorem adj_layer0_lt_of_hMin_lt {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ + 1 < m) (hj₁ : j₁ + 1 < n)
    (hi₂ : i₂ + 1 < m) (hj₂ : j₂ + 1 < n)
    (hadj : (i₁ = i₂ ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁)) ∨
            (j₁ = j₂ ∧ (i₁ + 1 = i₂ ∨ i₂ + 1 = i₁)))
    (hlt : hMin m n (i₁ + 1) (j₁ + 1) < hMin m n (i₂ + 1) (j₂ + 1)) :
    mkLayer0 hm hn hev i₁ j₁ hi₁ hj₁ < mkLayer0 hm hn hev i₂ j₂ hi₂ hj₂ := by
  have hv := lemma_A1_hMin_valid hm hn hev
  refine lt_of_le_of_heightLevel_lt ?_ ?_
  · rw [le_def]
    simp only [mkLayer0, heightLevel, Nat.cast_zero, mul_zero, add_zero]
    rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · have hstep := hv.horiz_step (i₁ + 1) (by omega) (j₁ + 1) (by omega)
      simp only [dTh, gridParity] at hstep ⊢; omega
    · have hstep := hv.horiz_step (i₁ + 1) (by omega) (j₂ + 1) (by omega)
      simp only [dTh, gridParity] at hstep ⊢; omega
    · have hstep := hv.vert_step (i₁ + 1) (by omega) (j₁ + 1) (by omega)
      simp only [dTh, gridParity] at hstep ⊢; omega
    · have hstep := hv.vert_step (i₂ + 1) (by omega) (j₁ + 1) (by omega)
      simp only [dTh, gridParity] at hstep ⊢; omega
  · simp only [mkLayer0, heightLevel, Nat.cast_zero, mul_zero, add_zero]
    exact hlt

private theorem isPosetMin_case1_coords {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (hcase : evenDown m < evenUp n) {u : DominoPoset m n} (hmin : IsPosetMin u) :
    u.layer = 0 ∧ u.i + 1 = m / 2 ∧ (u.i + 1 + (u.j + 1)) % 2 = 1 ∧
      m / 2 + 1 ≤ u.j + 1 ∧ u.j + 1 + m / 2 + 1 ≤ evenUp n ∧
      u.heightLevel = -(evenDown m : ℤ) - 1 := by
  have hpar := even_or_even_of_even_mul hev
  have hu_hi := u.hi
  have hu_hj := u.hj
  have hl0 : u.layer = 0 := by
    by_contra hne
    have hzu : mkLayer0 hm hn hev u.i u.j u.hi u.hj < u := by
      refine lt_of_le_of_heightLevel_lt ?_ ?_
      · rw [le_def]
        simp only [mkLayer0, dTh, heightLevel]
        omega
      · simp only [mkLayer0, heightLevel]
        omega
    exact hmin _ hzu
  have hlow : -(evenDown m : ℤ) - 1 ≤ hMin m n (u.i + 1) (u.j + 1) := by
    simp only [hMin, gridParity, evenDown, evenUp]
    omega
  have hval : hMin m n (u.i + 1) (u.j + 1) = -(evenDown m : ℤ) - 1 := by
    by_contra hne
    have hgt : -(evenDown m : ℤ) - 1 < hMin m n (u.i + 1) (u.j + 1) :=
      lt_of_le_of_ne hlow (Ne.symm hne)
    have hu_eq : u = mkLayer0 hm hn hev u.i u.j u.hi u.hj := by ext <;> simp [mkLayer0, hl0]
    by_cases hbranch :
        (-2 * min ((u.j + 1 : ℕ) : ℤ) ((evenUp n : ℤ) - (u.j + 1 : ℕ)) +
            gridParity (u.i + 1) (u.j + 1) >
          -2 * min ((u.i + 1 : ℕ) : ℤ) ((evenDown m : ℤ) - (u.i + 1 : ℕ)) -
            gridParity (u.i + 1) (u.j + 1)) ∨
        (-2 * min ((u.j + 1 : ℕ) : ℤ) ((evenUp n : ℤ) - (u.j + 1 : ℕ)) +
            gridParity (u.i + 1) (u.j + 1) =
          -2 * min ((u.i + 1 : ℕ) : ℤ) ((evenDown m : ℤ) - (u.i + 1 : ℕ)) -
            gridParity (u.i + 1) (u.j + 1) ∧
          gridParity (u.i + 1) (u.j + 1) = 0) ∨
        u.i + 1 = m / 2
    · by_cases hc_half : u.j + 1 < evenUp n / 2
      · have hcj : u.j + 1 + 1 < n := by
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hc_half hcase
          omega
        have hdrop : hMin m n (u.i + 1) (u.j + 1 + 1) < hMin m n (u.i + 1) (u.j + 1) := by
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hc_half hcase ⊢
          omega
        rw [hu_eq] at hmin
        exact hmin _ (adj_layer0_lt_of_hMin_lt hm hn hev u.hi hcj u.hi u.hj
          (Or.inl ⟨rfl, Or.inr rfl⟩) hdrop)
      · have hcj_pos : 1 ≤ u.j := by
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hc_half hcase
          omega
        have hdrop : hMin m n (u.i + 1) (u.j - 1 + 1) < hMin m n (u.i + 1) (u.j + 1) := by
          rw [Nat.sub_add_cancel hcj_pos]
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hc_half hcase ⊢
          omega
        rw [hu_eq] at hmin
        exact hmin _ (adj_layer0_lt_of_hMin_lt hm hn hev u.hi (by omega) u.hi u.hj
          (Or.inl ⟨rfl, Or.inl (by omega)⟩) hdrop)
    · by_cases hr_half : u.i + 1 < m / 2
      · have hri : u.i + 1 + 1 < m := by omega
        have hdrop : hMin m n (u.i + 1 + 1) (u.j + 1) < hMin m n (u.i + 1) (u.j + 1) := by
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hr_half hcase ⊢
          omega
        rw [hu_eq] at hmin
        exact hmin _ (adj_layer0_lt_of_hMin_lt hm hn hev hri u.hj u.hi u.hj
          (Or.inr ⟨rfl, Or.inr rfl⟩) hdrop)
      · have hri_pos : 1 ≤ u.i := by omega
        have hdrop : hMin m n (u.i - 1 + 1) (u.j + 1) < hMin m n (u.i + 1) (u.j + 1) := by
          rw [Nat.sub_add_cancel hri_pos]
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hr_half hcase ⊢
          omega
        rw [hu_eq] at hmin
        exact hmin _ (adj_layer0_lt_of_hMin_lt hm hn hev (by omega) u.hj u.hi u.hj
          (Or.inr ⟨rfl, Or.inl (by omega)⟩) hdrop)
  refine ⟨hl0, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hMin, gridParity, evenDown, evenUp] at hval hcase ⊢; omega
  · simp only [hMin, gridParity, evenDown, evenUp] at hval hcase ⊢; omega
  · simp only [hMin, gridParity, evenDown, evenUp] at hval hcase ⊢; omega
  · simp only [hMin, gridParity, evenDown, evenUp] at hval hcase ⊢; omega
  · simp only [heightLevel, hl0, Nat.cast_zero, mul_zero, add_zero, hval]

private theorem isPosetMin_case2_coords {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (hcase : evenUp n ≤ evenDown m) {u : DominoPoset m n} (hmin : IsPosetMin u) :
    u.layer = 0 ∧ u.j + 1 = (n + 1) / 2 ∧ (u.i + 1 + (u.j + 1)) % 2 = 0 ∧
      (n + 1) / 2 ≤ u.i + 1 ∧ u.i + 1 + (n + 1) / 2 ≤ evenDown m ∧
      u.heightLevel = -(evenUp n : ℤ) := by
  have hpar := even_or_even_of_even_mul hev
  have hu_hi := u.hi
  have hu_hj := u.hj
  have hl0 : u.layer = 0 := by
    by_contra hne
    have hzu : mkLayer0 hm hn hev u.i u.j u.hi u.hj < u := by
      refine lt_of_le_of_heightLevel_lt ?_ ?_
      · rw [le_def]
        simp only [mkLayer0, dTh, heightLevel]
        omega
      · simp only [mkLayer0, heightLevel]
        omega
    exact hmin _ hzu
  have hlow : -(evenUp n : ℤ) ≤ hMin m n (u.i + 1) (u.j + 1) := by
    simp only [hMin, gridParity, evenDown, evenUp]
    omega
  have hval : hMin m n (u.i + 1) (u.j + 1) = -(evenUp n : ℤ) := by
    by_contra hne
    have hgt : -(evenUp n : ℤ) < hMin m n (u.i + 1) (u.j + 1) :=
      lt_of_le_of_ne hlow (Ne.symm hne)
    have hu_eq : u = mkLayer0 hm hn hev u.i u.j u.hi u.hj := by ext <;> simp [mkLayer0, hl0]
    by_cases hbranch :
        (-2 * min ((u.i + 1 : ℕ) : ℤ) ((evenDown m : ℤ) - (u.i + 1 : ℕ)) -
            gridParity (u.i + 1) (u.j + 1) >
          -2 * min ((u.j + 1 : ℕ) : ℤ) ((evenUp n : ℤ) - (u.j + 1 : ℕ)) +
            gridParity (u.i + 1) (u.j + 1)) ∨
        (-2 * min ((u.i + 1 : ℕ) : ℤ) ((evenDown m : ℤ) - (u.i + 1 : ℕ)) -
            gridParity (u.i + 1) (u.j + 1) =
          -2 * min ((u.j + 1 : ℕ) : ℤ) ((evenUp n : ℤ) - (u.j + 1 : ℕ)) +
            gridParity (u.i + 1) (u.j + 1) ∧
          gridParity (u.i + 1) (u.j + 1) = 1) ∨
        u.j + 1 = evenUp n / 2
    · by_cases hr_half : u.i + 1 < m / 2
      · have hri : u.i + 1 + 1 < m := by omega
        have hdrop : hMin m n (u.i + 1 + 1) (u.j + 1) < hMin m n (u.i + 1) (u.j + 1) := by
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hr_half hcase ⊢
          omega
        rw [hu_eq] at hmin
        exact hmin _ (adj_layer0_lt_of_hMin_lt hm hn hev hri u.hj u.hi u.hj
          (Or.inr ⟨rfl, Or.inr rfl⟩) hdrop)
      · have hri_pos : 1 ≤ u.i := by
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hr_half hcase
          omega
        have hdrop : hMin m n (u.i - 1 + 1) (u.j + 1) < hMin m n (u.i + 1) (u.j + 1) := by
          rw [Nat.sub_add_cancel hri_pos]
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hr_half hcase ⊢
          omega
        rw [hu_eq] at hmin
        exact hmin _ (adj_layer0_lt_of_hMin_lt hm hn hev (by omega) u.hj u.hi u.hj
          (Or.inr ⟨rfl, Or.inl (by omega)⟩) hdrop)
    · by_cases hc_half : u.j + 1 < evenUp n / 2
      · have hcj : u.j + 1 + 1 < n := by
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hc_half hcase
          omega
        have hdrop : hMin m n (u.i + 1) (u.j + 1 + 1) < hMin m n (u.i + 1) (u.j + 1) := by
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hc_half hcase ⊢
          omega
        rw [hu_eq] at hmin
        exact hmin _ (adj_layer0_lt_of_hMin_lt hm hn hev u.hi hcj u.hi u.hj
          (Or.inl ⟨rfl, Or.inr rfl⟩) hdrop)
      · have hcj_pos : 1 ≤ u.j := by
          simp only [evenUp] at hbranch hc_half
          omega
        have hdrop : hMin m n (u.i + 1) (u.j - 1 + 1) < hMin m n (u.i + 1) (u.j + 1) := by
          rw [Nat.sub_add_cancel hcj_pos]
          simp only [hMin, gridParity, evenDown, evenUp] at hgt hbranch hc_half hcase ⊢
          omega
        rw [hu_eq] at hmin
        exact hmin _ (adj_layer0_lt_of_hMin_lt hm hn hev u.hi (by omega) u.hi u.hj
          (Or.inl ⟨rfl, Or.inl (by omega)⟩) hdrop)
  refine ⟨hl0, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hMin, gridParity, evenDown, evenUp] at hval hcase ⊢; omega
  · simp only [hMin, gridParity, evenDown, evenUp] at hval hcase ⊢; omega
  · simp only [hMin, gridParity, evenDown, evenUp] at hval hcase ⊢; omega
  · simp only [hMin, gridParity, evenDown, evenUp] at hval hcase ⊢; omega
  · simp only [heightLevel, hl0, Nat.cast_zero, mul_zero, add_zero, hval]

private theorem hex_between_case1 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (hcase : evenDown m < evenUp n) {u : DominoPoset m n} (hmin : IsPosetMin u)
    (hj_pos : 1 ≤ u.j) (hj_next : u.j + 1 + 1 < n)
    {w : DominoPoset m n}
    (hxw : mkLayer0 hm hn hev u.i (u.j - 1) u.hi (by have := u.hj; omega) < w)
    (hyw : mkLayer0 hm hn hev u.i (u.j + 1) u.hi hj_next < w) :
    ∃ t : DominoPoset m n,
      mkLayer0 hm hn hev u.i (u.j - 1) u.hi (by have := u.hj; omega) < t ∧
      t < w ∧ t.heightLevel = -(evenDown m : ℤ) + 1 := by
  obtain ⟨hl0, hru, hp_odd, hcu_lo, hcu_hi, hHu⟩ :=
    isPosetMin_case1_coords hm hn hev hcase hmin
  have hu_hi := u.hi
  have hu_hj := u.hj
  have hHx : (mkLayer0 hm hn hev u.i (u.j - 1) u.hi (by omega)).heightLevel =
      -(evenDown m : ℤ) := by
    simp only [heightLevel, mkLayer0]
    rw [Nat.sub_add_cancel hj_pos]
    simp only [hMin, gridParity, evenDown, evenUp] at hcase hcu_hi ⊢
    omega
  have hHy : (mkLayer0 hm hn hev u.i (u.j + 1) u.hi hj_next).heightLevel =
      -(evenDown m : ℤ) := by
    simp only [heightLevel, mkLayer0, hMin, gridParity, evenDown, evenUp] at hcase hcu_hi ⊢
    omega
  have h1 := hxw.le
  rw [le_def, hHx] at h1
  simp only [mkLayer0] at h1
  rw [Nat.sub_add_cancel hj_pos] at h1
  have h2 := hyw.le
  rw [le_def, hHy] at h2
  simp only [mkLayer0] at h2
  have hr1 := (le_max_left _ _).trans h1
  have hc1 := (le_max_right _ _).trans h1
  have hc2 := (le_max_right _ _).trans h2
  clear h1 h2 hxw hyw
  by_cases hrw : u.i ≤ w.i
  · have hui_next : u.i + 1 + 1 < m := by omega
    have hHt : (mkLayer0 hm hn hev (u.i + 1) (u.j - 1) hui_next (by omega)).heightLevel =
        -(evenDown m : ℤ) + 1 := by
      simp only [heightLevel, mkLayer0]
      rw [Nat.sub_add_cancel hj_pos]
      simp only [hMin, gridParity, evenDown, evenUp] at hcase hcu_hi ⊢
      omega
    have hxt : mkLayer0 hm hn hev u.i (u.j - 1) u.hi (by omega) <
        mkLayer0 hm hn hev (u.i + 1) (u.j - 1) hui_next (by omega) := by
      refine lt_of_le_of_heightLevel_lt ?_ (by rw [hHx, hHt]; omega)
      rw [le_def, hHx, hHt]
      simp only [mkLayer0]
      rw [Nat.sub_add_cancel hj_pos]
      simp only [dTh, gridParity]
      omega
    have htw_ne : mkLayer0 hm hn hev (u.i + 1) (u.j - 1) hui_next (by omega) ≠ w := by
      intro heq
      rw [← heq, hHt] at hc2
      simp only [mkLayer0] at hc2
      rw [Nat.sub_add_cancel hj_pos] at hc2
      simp only [gridParity] at hc2
      omega
    have htw : mkLayer0 hm hn hev (u.i + 1) (u.j - 1) hui_next (by omega) < w := by
      refine lt_of_le_of_ne ?_ htw_ne
      rw [le_def, hHt]
      simp only [mkLayer0]
      rw [Nat.sub_add_cancel hj_pos]
      rcases eq_or_lt_of_le hrw with hwi_eq | hwi_gt
      · rw [← hwi_eq] at hc1 hc2 ⊢
        clear hr1
        rcases lt_trichotomy w.j u.j with hwj_lt | hwj_eq | hwj_gt
        · clear hc1
          refine max_le ?_ ?_ <;> (simp only [gridParity] at hc2 ⊢; omega)
        · have hwl_pos : 1 ≤ w.layer := by
            by_contra hwl0
            have hw_eq_u : w = u := DominoPoset.ext hwi_eq.symm hwj_eq (by omega)
            rw [hw_eq_u, hHu] at hc1
            simp only [gridParity] at hc1
            omega
          have hHw_ge : -(evenDown m : ℤ) + 3 ≤ w.heightLevel := by
            simp only [heightLevel, ← hwi_eq, hwj_eq] at hHu ⊢
            omega
          rw [hwj_eq]
          simp only [dTh, gridParity]
          omega
        · clear hc2
          refine max_le ?_ ?_ <;> (simp only [gridParity] at hc1 ⊢; omega)
      · refine max_le ?_ ?_
        · clear hc1 hc2
          simp only [gridParity] at hr1 ⊢
          omega
        · clear hr1
          by_cases hwj : w.j ≤ u.j
          · clear hc1
            simp only [gridParity] at hc2 ⊢
            omega
          · clear hc2
            simp only [gridParity] at hc1 ⊢
            omega
    exact ⟨mkLayer0 hm hn hev (u.i + 1) (u.j - 1) hui_next (by omega), hxt, htw, hHt⟩
  · have hui_pos : 1 ≤ u.i := by omega
    have hHt : (mkLayer0 hm hn hev (u.i - 1) (u.j - 1) (by omega) (by omega)).heightLevel =
        -(evenDown m : ℤ) + 1 := by
      simp only [heightLevel, mkLayer0]
      rw [Nat.sub_add_cancel hui_pos, Nat.sub_add_cancel hj_pos]
      simp only [hMin, gridParity, evenDown, evenUp] at hcase hcu_hi ⊢
      omega
    have hxt : mkLayer0 hm hn hev u.i (u.j - 1) u.hi (by omega) <
        mkLayer0 hm hn hev (u.i - 1) (u.j - 1) (by omega) (by omega) := by
      refine lt_of_le_of_heightLevel_lt ?_ (by rw [hHx, hHt]; omega)
      rw [le_def, hHx, hHt]
      simp only [mkLayer0]
      rw [Nat.sub_add_cancel hui_pos, Nat.sub_add_cancel hj_pos]
      simp only [dTh, gridParity]
      omega
    have htw_ne : mkLayer0 hm hn hev (u.i - 1) (u.j - 1) (by omega) (by omega) ≠ w := by
      intro heq
      rw [← heq, hHt] at hc2
      simp only [mkLayer0] at hc2
      rw [Nat.sub_add_cancel hui_pos, Nat.sub_add_cancel hj_pos] at hc2
      simp only [gridParity] at hc2
      omega
    have htw : mkLayer0 hm hn hev (u.i - 1) (u.j - 1) (by omega) (by omega) < w := by
      refine lt_of_le_of_ne ?_ htw_ne
      rw [le_def, hHt]
      simp only [mkLayer0]
      rw [Nat.sub_add_cancel hui_pos, Nat.sub_add_cancel hj_pos]
      refine max_le ?_ ?_
      · clear hc1 hc2
        simp only [gridParity] at hr1 ⊢
        omega
      · clear hr1
        by_cases hwj : w.j ≤ u.j
        · clear hc1
          simp only [gridParity] at hc2 ⊢
          omega
        · clear hc2
          simp only [gridParity] at hc1 ⊢
          omega
    exact ⟨mkLayer0 hm hn hev (u.i - 1) (u.j - 1) (by omega) (by omega), hxt, htw, hHt⟩

private theorem lemma_A2_case1 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (hcase : evenDown m < evenUp n) (u : DominoPoset m n) (hmin : IsPosetMin u) :
    ∃ x y : DominoPoset m n, x ≠ y ∧ u < x ∧ u < y ∧ u ⋖ x ∧ u ⋖ y ∧
      (¬ ∃ w : DominoPoset m n, x ⋖ w ∧ y ⋖ w) ∧
      (∀ z : DominoPoset m n, z < x → IsPosetMin z) ∧
      (∀ z : DominoPoset m n, z < y → IsPosetMin z) ∧
      (∀ z : DominoPoset m n, z < x → z < y → z = u) ∧
      (∀ w : DominoPoset m n, x < w → y < w →
        ∃ t : DominoPoset m n, t < w ∧ ¬ (t < x ∨ t < y) ∧ t ≠ x ∧ t ≠ y) := by
  have hpar := even_or_even_of_even_mul hev
  have hu_hi := u.hi
  have hu_hj := u.hj
  obtain ⟨hl0, hru, hp_odd, hcu_lo, hcu_hi, hHu⟩ :=
    isPosetMin_case1_coords hm hn hev hcase hmin
  have hj_pos : 1 ≤ u.j := by omega
  have hj_next : u.j + 1 + 1 < n := by
    simp only [evenDown, evenUp] at hcase hcu_hi hpar
    omega
  let x := mkLayer0 hm hn hev u.i (u.j - 1) u.hi (by omega)
  let y := mkLayer0 hm hn hev u.i (u.j + 1) u.hi hj_next
  have hx_i : x.i = u.i := rfl
  have hx_j : x.j = u.j - 1 := rfl
  have hx_l : x.layer = 0 := rfl
  have hy_i : y.i = u.i := rfl
  have hy_j : y.j = u.j + 1 := rfl
  have hy_l : y.layer = 0 := rfl
  have hHx : x.heightLevel = -(evenDown m : ℤ) := by
    simp only [heightLevel, hx_i, hx_j, hx_l]
    rw [Nat.sub_add_cancel hj_pos]
    simp only [hMin, gridParity, evenDown, evenUp] at hcase hcu_hi ⊢
    omega
  have hHy : y.heightLevel = -(evenDown m : ℤ) := by
    simp only [heightLevel, hy_i, hy_j, hy_l, hMin, gridParity, evenDown, evenUp] at hcase hcu_hi ⊢
    omega
  have hglobal : ∀ z : DominoPoset m n, -(evenDown m : ℤ) - 1 ≤ z.heightLevel := by
    intro z
    simp only [heightLevel, hMin, gridParity, evenDown, evenUp]
    omega
  have hxy : x ≠ y := by
    intro heq
    have h := congrArg DominoPoset.j heq
    rw [hx_j, hy_j] at h
    omega
  have hux : u < x := by
    refine lt_of_le_of_heightLevel_lt ?_ (by omega)
    rw [le_def, hHu, hHx, hx_i, hx_j, Nat.sub_add_cancel hj_pos]
    simp only [dTh, gridParity]
    omega
  have huy : u < y := by
    refine lt_of_le_of_heightLevel_lt ?_ (by omega)
    rw [le_def, hHu, hHy, hy_i, hy_j]
    simp only [dTh, gridParity]
    omega
  have hz_lt_x : ∀ z : DominoPoset m n, z < x → z.heightLevel = -(evenDown m : ℤ) - 1 := by
    intro z hzx
    have hle := hzx.le
    rw [le_def, hHx] at hle
    have hlow := hglobal z
    by_cases hsame : z.i = x.i ∧ z.j = x.j
    · exfalso
      have hzl : z.layer = x.layer := by
        simp only [heightLevel, hsame.1, hsame.2, hx_l, dTh] at hle hHx
        omega
      exact hzx.ne (DominoPoset.ext hsame.1 hsame.2 hzl)
    · rw [hx_i, hx_j] at hle hsame
      simp only [dTh, gridParity] at hle
      omega
  have hz_lt_y : ∀ z : DominoPoset m n, z < y → z.heightLevel = -(evenDown m : ℤ) - 1 := by
    intro z hzy
    have hle := hzy.le
    rw [le_def, hHy] at hle
    have hlow := hglobal z
    by_cases hsame : z.i = y.i ∧ z.j = y.j
    · exfalso
      have hzl : z.layer = y.layer := by
        simp only [heightLevel, hsame.1, hsame.2, hy_l, dTh] at hle hHy
        omega
      exact hzy.ne (DominoPoset.ext hsame.1 hsame.2 hzl)
    · rw [hy_i, hy_j] at hle hsame
      simp only [dTh, gridParity] at hle
      omega
  have hmin_of_H : ∀ z : DominoPoset m n,
      z.heightLevel = -(evenDown m : ℤ) - 1 → IsPosetMin z := by
    intro z hzH t htz
    have hle := htz.le
    rw [le_def, hzH] at hle
    have hlow := hglobal t
    by_cases hsame : t.i = z.i ∧ t.j = z.j
    · have htl : t.layer = z.layer := by
        simp only [heightLevel, hsame.1, hsame.2, dTh] at hle hzH hlow
        omega
      exact htz.ne (DominoPoset.ext hsame.1 hsame.2 htl)
    · simp only [dTh, gridParity] at hle
      omega
  have hpx : ∀ z : DominoPoset m n, z < x → IsPosetMin z :=
    fun z hzx => hmin_of_H z (hz_lt_x z hzx)
  have hpy : ∀ z : DominoPoset m n, z < y → IsPosetMin z :=
    fun z hzy => hmin_of_H z (hz_lt_y z hzy)
  have hcov_ux : u ⋖ x := ⟨hux, fun z huz hzx => hpx z hzx u huz⟩
  have hcov_uy : u ⋖ y := ⟨huy, fun z huz hzy => hpy z hzy u huz⟩
  have huniq : ∀ z : DominoPoset m n, z < x → z < y → z = u := by
    intro z hzx hzy
    have hzH := hz_lt_x z hzx
    have h1 := hzx.le; rw [le_def, hHx, hzH, hx_i, hx_j, Nat.sub_add_cancel hj_pos] at h1
    have h2 := hzy.le; rw [le_def, hHy, hzH, hy_i, hy_j] at h2
    have hzl0 : z.layer = 0 := (isPosetMin_case1_coords hm hn hev hcase (hpx z hzx)).1
    have hzi : z.i = u.i := by simp only [dTh, gridParity] at h1 h2; omega
    have hzj : z.j = u.j := by simp only [dTh, gridParity] at h1 h2; omega
    exact DominoPoset.ext hzi hzj (hzl0.trans hl0.symm)
  have hnocov : ¬ ∃ w : DominoPoset m n, x ⋖ w ∧ y ⋖ w := by
    rintro ⟨w, hcw_x, hcw_y⟩
    obtain ⟨t, hxt, htw, _⟩ := hex_between_case1 hm hn hev hcase hmin hj_pos hj_next hcw_x.lt hcw_y.lt
    exact hcw_x.2 hxt htw
  have hnow : ∀ w : DominoPoset m n, x < w → y < w →
      ∃ t : DominoPoset m n, t < w ∧ ¬ (t < x ∨ t < y) ∧ t ≠ x ∧ t ≠ y := by
    intro w hxw hyw
    obtain ⟨t, hxt, htw, hHt⟩ := hex_between_case1 hm hn hev hcase hmin hj_pos hj_next hxw hyw
    refine ⟨t, htw, ?_, ne_of_gt hxt, ?_⟩
    · rintro (htx | hty)
      · have := hz_lt_x t htx; omega
      · have := hz_lt_y t hty; omega
    · intro heq; rw [heq, hHy] at hHt; omega
  exact ⟨x, y, hxy, hux, huy, hcov_ux, hcov_uy, hnocov, hpx, hpy, huniq, hnow⟩

private theorem hex_between_case2 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (hcase2 : evenUp n ≤ evenDown m) {u : DominoPoset m n} (hmin : IsPosetMin u)
    (hi_pos : 1 ≤ u.i) (hi_next : u.i + 1 + 1 < m)
    {w : DominoPoset m n}
    (hxw : mkLayer0 hm hn hev (u.i - 1) u.j (by have := u.hi; omega) u.hj < w)
    (hyw : mkLayer0 hm hn hev (u.i + 1) u.j hi_next u.hj < w) :
    ∃ t : DominoPoset m n,
      mkLayer0 hm hn hev (u.i - 1) u.j (by have := u.hi; omega) u.hj < t ∧
      t < w ∧ t.heightLevel = -(evenUp n : ℤ) + 2 := by
  obtain ⟨hl0, hcu, hp_even, hru_lo, hru_hi, hHu⟩ :=
    isPosetMin_case2_coords hm hn hev hcase2 hmin
  have hu_hi := u.hi
  have hu_hj := u.hj
  have hHx : (mkLayer0 hm hn hev (u.i - 1) u.j (by omega) u.hj).heightLevel =
      -(evenUp n : ℤ) + 1 := by
    simp only [heightLevel, mkLayer0]
    rw [Nat.sub_add_cancel hi_pos]
    simp only [hMin, gridParity, evenDown, evenUp] at hcase2 hru_hi ⊢
    omega
  have hHy : (mkLayer0 hm hn hev (u.i + 1) u.j hi_next u.hj).heightLevel =
      -(evenUp n : ℤ) + 1 := by
    simp only [heightLevel, mkLayer0, hMin, gridParity, evenDown, evenUp] at hcase2 hru_hi ⊢
    omega
  have h1 := hxw.le
  rw [le_def, hHx] at h1
  simp only [mkLayer0] at h1
  rw [Nat.sub_add_cancel hi_pos] at h1
  have h2 := hyw.le
  rw [le_def, hHy] at h2
  simp only [mkLayer0] at h2
  have hr1 := (le_max_left _ _).trans h1
  have hr2 := (le_max_left _ _).trans h2
  have hc1 := (le_max_right _ _).trans h1
  clear h1 h2 hxw hyw
  by_cases hcw : w.j ≤ u.j
  · have huj_pos : 1 ≤ u.j := by omega
    have hHt : (mkLayer0 hm hn hev (u.i - 1) (u.j - 1) (by omega) (by omega)).heightLevel =
        -(evenUp n : ℤ) + 2 := by
      simp only [heightLevel, mkLayer0]
      rw [Nat.sub_add_cancel hi_pos, Nat.sub_add_cancel huj_pos]
      simp only [hMin, gridParity, evenDown, evenUp] at hcase2 hru_hi ⊢
      omega
    have hxt : mkLayer0 hm hn hev (u.i - 1) u.j (by omega) u.hj <
        mkLayer0 hm hn hev (u.i - 1) (u.j - 1) (by omega) (by omega) := by
      refine lt_of_le_of_heightLevel_lt ?_ (by rw [hHx, hHt]; omega)
      rw [le_def, hHx, hHt]
      simp only [mkLayer0]
      rw [Nat.sub_add_cancel hi_pos, Nat.sub_add_cancel huj_pos]
      simp only [dTh, gridParity]
      omega
    have htw_ne : mkLayer0 hm hn hev (u.i - 1) (u.j - 1) (by omega) (by omega) ≠ w := by
      intro heq
      rw [← heq, hHt] at hr2
      simp only [mkLayer0] at hr2
      rw [Nat.sub_add_cancel hi_pos, Nat.sub_add_cancel huj_pos] at hr2
      simp only [gridParity] at hr2
      omega
    have htw : mkLayer0 hm hn hev (u.i - 1) (u.j - 1) (by omega) (by omega) < w := by
      refine lt_of_le_of_ne ?_ htw_ne
      rw [le_def, hHt]
      simp only [mkLayer0]
      rw [Nat.sub_add_cancel hi_pos, Nat.sub_add_cancel huj_pos]
      rcases eq_or_lt_of_le hcw with hwj_eq | hwj_lt
      · rw [hwj_eq] at hr1 hr2 ⊢
        clear hc1
        rcases lt_trichotomy w.i u.i with hwi_lt | hwi_eq | hwi_gt
        · clear hr1
          refine max_le ?_ ?_ <;> (simp only [gridParity] at hr2 ⊢; omega)
        · have hwl_pos : 1 ≤ w.layer := by
            by_contra hwl0
            have hw_eq_u : w = u := DominoPoset.ext hwi_eq hwj_eq (by omega)
            rw [hw_eq_u, hHu] at hr1
            simp only [gridParity] at hr1; omega
          have hHw_ge : -(evenUp n : ℤ) + 4 ≤ w.heightLevel := by
            simp only [heightLevel, hwi_eq, hwj_eq] at hHu ⊢; omega
          rw [hwi_eq]
          simp only [dTh, gridParity]
          omega
        · clear hr2
          refine max_le ?_ ?_ <;> (simp only [gridParity] at hr1 ⊢; omega)
      · refine max_le ?_ ?_
        · clear hc1
          by_cases hwi : w.i ≤ u.i
          · clear hr1
            simp only [gridParity] at hr2 ⊢
            omega
          · clear hr2
            simp only [gridParity] at hr1 ⊢
            omega
        · clear hr1 hr2
          simp only [gridParity] at hc1 ⊢
          omega
    exact ⟨mkLayer0 hm hn hev (u.i - 1) (u.j - 1) (by omega) (by omega), hxt, htw, hHt⟩
  · have huj_next : u.j + 1 + 1 < n := by have := w.hj; omega
    have hHt : (mkLayer0 hm hn hev (u.i - 1) (u.j + 1) (by omega) huj_next).heightLevel =
        -(evenUp n : ℤ) + 2 := by
      simp only [heightLevel, mkLayer0]
      rw [Nat.sub_add_cancel hi_pos]
      simp only [hMin, gridParity, evenDown, evenUp] at hcase2 hru_hi ⊢
      omega
    have hxt : mkLayer0 hm hn hev (u.i - 1) u.j (by omega) u.hj <
        mkLayer0 hm hn hev (u.i - 1) (u.j + 1) (by omega) huj_next := by
      refine lt_of_le_of_heightLevel_lt ?_ (by rw [hHx, hHt]; omega)
      rw [le_def, hHx, hHt]
      simp only [mkLayer0]
      rw [Nat.sub_add_cancel hi_pos]
      simp only [dTh, gridParity]
      omega
    have htw_ne : mkLayer0 hm hn hev (u.i - 1) (u.j + 1) (by omega) huj_next ≠ w := by
      intro heq
      rw [← heq, hHt] at hr2
      simp only [mkLayer0] at hr2
      rw [Nat.sub_add_cancel hi_pos] at hr2
      simp only [gridParity] at hr2
      omega
    have htw : mkLayer0 hm hn hev (u.i - 1) (u.j + 1) (by omega) huj_next < w := by
      refine lt_of_le_of_ne ?_ htw_ne
      rw [le_def, hHt]
      simp only [mkLayer0]
      rw [Nat.sub_add_cancel hi_pos]
      refine max_le ?_ ?_
      · clear hc1
        by_cases hwi : w.i ≤ u.i
        · clear hr1
          simp only [gridParity] at hr2 ⊢
          omega
        · clear hr2
          simp only [gridParity] at hr1 ⊢
          omega
      · clear hr1 hr2
        simp only [gridParity] at hc1 ⊢
        omega
    exact ⟨mkLayer0 hm hn hev (u.i - 1) (u.j + 1) (by omega) huj_next, hxt, htw, hHt⟩

private theorem lemma_A2_case2 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (hcase2 : evenUp n ≤ evenDown m) (u : DominoPoset m n) (hmin : IsPosetMin u) :
    ∃ x y : DominoPoset m n, x ≠ y ∧ u < x ∧ u < y ∧ u ⋖ x ∧ u ⋖ y ∧
      (¬ ∃ w : DominoPoset m n, x ⋖ w ∧ y ⋖ w) ∧
      (∀ z : DominoPoset m n, z < x → IsPosetMin z) ∧
      (∀ z : DominoPoset m n, z < y → IsPosetMin z) ∧
      (∀ z : DominoPoset m n, z < x → z < y → z = u) ∧
      (∀ w : DominoPoset m n, x < w → y < w →
        ∃ t : DominoPoset m n, t < w ∧ ¬ (t < x ∨ t < y) ∧ t ≠ x ∧ t ≠ y) := by
  have hpar := even_or_even_of_even_mul hev
  have hu_hi := u.hi
  have hu_hj := u.hj
  obtain ⟨hl0, hcu, hp_even, hru_lo, hru_hi, hHu⟩ :=
    isPosetMin_case2_coords hm hn hev hcase2 hmin
  have hi_pos : 1 ≤ u.i := by omega
  have hi_next : u.i + 1 + 1 < m := by
    simp only [evenDown, evenUp] at hcase2 hru_hi hpar
    omega
  let x := mkLayer0 hm hn hev (u.i - 1) u.j (by omega) u.hj
  let y := mkLayer0 hm hn hev (u.i + 1) u.j hi_next u.hj
  have hx_i : x.i = u.i - 1 := rfl
  have hx_j : x.j = u.j := rfl
  have hx_l : x.layer = 0 := rfl
  have hy_i : y.i = u.i + 1 := rfl
  have hy_j : y.j = u.j := rfl
  have hy_l : y.layer = 0 := rfl
  have hHx : x.heightLevel = -(evenUp n : ℤ) + 1 := by
    simp only [heightLevel, hx_i, hx_j, hx_l]
    rw [Nat.sub_add_cancel hi_pos]
    simp only [hMin, gridParity, evenDown, evenUp] at hcase2 hru_hi ⊢
    omega
  have hHy : y.heightLevel = -(evenUp n : ℤ) + 1 := by
    simp only [heightLevel, hy_i, hy_j, hy_l, hMin, gridParity, evenDown, evenUp] at hcase2 hru_hi ⊢
    omega
  have hglobal : ∀ z : DominoPoset m n, -(evenUp n : ℤ) ≤ z.heightLevel := by
    intro z
    simp only [heightLevel, hMin, gridParity, evenDown, evenUp]
    omega
  have hxy : x ≠ y := by
    intro heq
    have h := congrArg DominoPoset.i heq
    rw [hx_i, hy_i] at h
    omega
  have hux : u < x := by
    refine lt_of_le_of_heightLevel_lt ?_ (by omega)
    rw [le_def, hHu, hHx, hx_i, hx_j, Nat.sub_add_cancel hi_pos]
    simp only [dTh, gridParity]
    omega
  have huy : u < y := by
    refine lt_of_le_of_heightLevel_lt ?_ (by omega)
    rw [le_def, hHu, hHy, hy_i, hy_j]
    simp only [dTh, gridParity]
    omega
  have hz_lt_x : ∀ z : DominoPoset m n, z < x → z.heightLevel = -(evenUp n : ℤ) := by
    intro z hzx
    have hle := hzx.le; rw [le_def, hHx] at hle
    have hlow := hglobal z
    by_cases hsame : z.i = x.i ∧ z.j = x.j
    · exfalso
      have hzl : z.layer = x.layer := by
        simp only [heightLevel, hsame.1, hsame.2, hx_l, dTh] at hle hHx; omega
      exact hzx.ne (DominoPoset.ext hsame.1 hsame.2 hzl)
    · rw [hx_i, hx_j] at hle hsame
      simp only [dTh, gridParity] at hle; omega
  have hz_lt_y : ∀ z : DominoPoset m n, z < y → z.heightLevel = -(evenUp n : ℤ) := by
    intro z hzy
    have hle := hzy.le; rw [le_def, hHy] at hle
    have hlow := hglobal z
    by_cases hsame : z.i = y.i ∧ z.j = y.j
    · exfalso
      have hzl : z.layer = y.layer := by
        simp only [heightLevel, hsame.1, hsame.2, hy_l, dTh] at hle hHy; omega
      exact hzy.ne (DominoPoset.ext hsame.1 hsame.2 hzl)
    · rw [hy_i, hy_j] at hle hsame
      simp only [dTh, gridParity] at hle; omega
  have hmin_of_H : ∀ z : DominoPoset m n,
      z.heightLevel = -(evenUp n : ℤ) → IsPosetMin z := by
    intro z hzH t htz
    have hle := htz.le; rw [le_def, hzH] at hle
    have hlow := hglobal t
    by_cases hsame : t.i = z.i ∧ t.j = z.j
    · have htl : t.layer = z.layer := by
        simp only [heightLevel, hsame.1, hsame.2, dTh] at hle hzH hlow; omega
      exact htz.ne (DominoPoset.ext hsame.1 hsame.2 htl)
    · simp only [dTh, gridParity] at hle; omega
  have hpx : ∀ z : DominoPoset m n, z < x → IsPosetMin z :=
    fun z hzx => hmin_of_H z (hz_lt_x z hzx)
  have hpy : ∀ z : DominoPoset m n, z < y → IsPosetMin z :=
    fun z hzy => hmin_of_H z (hz_lt_y z hzy)
  have hcov_ux : u ⋖ x := ⟨hux, fun z huz hzx => hpx z hzx u huz⟩
  have hcov_uy : u ⋖ y := ⟨huy, fun z huz hzy => hpy z hzy u huz⟩
  have huniq : ∀ z : DominoPoset m n, z < x → z < y → z = u := by
    intro z hzx hzy
    have hzH := hz_lt_x z hzx
    have h1 := hzx.le; rw [le_def, hHx, hzH, hx_i, hx_j, Nat.sub_add_cancel hi_pos] at h1
    have h2 := hzy.le; rw [le_def, hHy, hzH, hy_i, hy_j] at h2
    have hzl0 : z.layer = 0 := (isPosetMin_case2_coords hm hn hev hcase2 (hpx z hzx)).1
    have hzi : z.i = u.i := by simp only [dTh, gridParity] at h1 h2; omega
    have hzj : z.j = u.j := by simp only [dTh, gridParity] at h1 h2; omega
    exact DominoPoset.ext hzi hzj (hzl0.trans hl0.symm)
  have hnocov : ¬ ∃ w : DominoPoset m n, x ⋖ w ∧ y ⋖ w := by
    rintro ⟨w, hcw_x, hcw_y⟩
    obtain ⟨t, hxt, htw, _⟩ := hex_between_case2 hm hn hev hcase2 hmin hi_pos hi_next hcw_x.lt hcw_y.lt
    exact hcw_x.2 hxt htw
  have hnow : ∀ w : DominoPoset m n, x < w → y < w →
      ∃ t : DominoPoset m n, t < w ∧ ¬ (t < x ∨ t < y) ∧ t ≠ x ∧ t ≠ y := by
    intro w hxw hyw
    obtain ⟨t, hxt, htw, hHt⟩ := hex_between_case2 hm hn hev hcase2 hmin hi_pos hi_next hxw hyw
    refine ⟨t, htw, ?_, ne_of_gt hxt, ?_⟩
    · rintro (htx | hty)
      · have := hz_lt_x t htx; omega
      · have := hz_lt_y t hty; omega
    · intro heq; rw [heq, hHy] at hHt; omega
  exact ⟨x, y, hxy, hux, huy, hcov_ux, hcov_uy, hnocov, hpx, hpy, huniq, hnow⟩

/-- **Lemma A2 (`lemma_A2_min_diamond`):**
For every `m ≥ 3, n ≥ 3` with `Even (m * n)`, every minimal element `u` of `DominoPoset m n`
admits opposite-neighbor upper covers `x, y` satisfying the four diamond-obstruction properties
(in particular `u ⋖ x`, `u ⋖ y`, and `x, y` share no common upper cover `w`). -/
theorem lemma_A2_min_diamond {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (u : DominoPoset m n) (hmin : IsPosetMin u) :
    ∃ x y : DominoPoset m n, x ≠ y ∧ u < x ∧ u < y ∧ u ⋖ x ∧ u ⋖ y ∧
      (¬ ∃ w : DominoPoset m n, x ⋖ w ∧ y ⋖ w) ∧
      (∀ z : DominoPoset m n, z < x → IsPosetMin z) ∧
      (∀ z : DominoPoset m n, z < y → IsPosetMin z) ∧
      (∀ z : DominoPoset m n, z < x → z < y → z = u) ∧
      (∀ w : DominoPoset m n, x < w → y < w →
        ∃ t : DominoPoset m n, t < w ∧ ¬ (t < x ∨ t < y) ∧ t ≠ x ∧ t ≠ y) := by
  by_cases hcase : evenDown m < evenUp n
  · exact lemma_A2_case1 hm hn hev hcase u hmin
  · exact lemma_A2_case2 hm hn hev (le_of_not_gt hcase) u hmin

end LemmaA2

/-! ### Theorem A and Corollary B1 (All `m ≥ 3, n ≥ 3` with `Even (m * n)`) -/

/-- **Theorem A (`theorem_A_no_cover_L`):**
For EVERY rectangular domino board `m × n` with `m ≥ 3`, `n ≥ 3`, and `Even (m * n)`,
there exists **NO** down-cover-supported lowering operator `L` over `ℚ` satisfying
`[U, L] = H` (`IsCommutatorH (plainU (DominoPoset m n) ℚ) L`) on `OrderIdeal (DominoPoset m n)`. -/
theorem theorem_A_no_cover_L {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    ¬ ∃ L : Matrix (OrderIdeal (DominoPoset m n)) (OrderIdeal (DominoPoset m n)) ℚ,
      IsDownCoverSupported L ∧ IsCommutatorH (plainU (DominoPoset m n) ℚ) L := by
  have : Nonempty (DominoPoset m n) := DominoPoset.dominoPoset_nonempty hm hn hev
  refine abstract_no_cover_L fun u hu => ?_
  obtain ⟨x, y, hxy, hux, huy, _, _, _, hpx, hpy, huniq, hnow⟩ :=
    lemma_A2_min_diamond hm hn hev u hu
  exact ⟨x, y, hxy, hux, huy, hpx, hpy, huniq, hnow⟩

/-- **Theorem A (Undirected Hasse-Support Form, `theorem_A_no_hasse_L`):**
Even without assuming `L` is homogeneous of degree `-1`, **NO** operator `L` supported on the
Hasse cover graph (`Covers I J ∨ Covers J I`) over `ℚ` satisfies `[U, L] = H` on
`OrderIdeal (DominoPoset m n)` for any `m ≥ 3, n ≥ 3` with `Even (m * n)`. -/
theorem theorem_A_no_hasse_L {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    ¬ ∃ L : Matrix (OrderIdeal (DominoPoset m n)) (OrderIdeal (DominoPoset m n)) ℚ,
      IsHasseSupported L ∧ IsCommutatorH (plainU (DominoPoset m n) ℚ) L := by
  rintro ⟨L, hL, hcomm⟩
  exact theorem_A_no_cover_L hm hn hev
    ⟨downCoverPart L, downCoverPart_isDownCoverSupported L,
     comm_downCoverPart_of_isHasseSupported
       (plainU_isUpCoverSupported (P := DominoPoset m n) ℚ) hL hcomm⟩

/-- **Corollary B1 (`corollary_B1_no_cover_L_weighted`):**
For EVERY `m ≥ 3, n ≥ 3` with `Even (m * n)` and EVERY nonvanishing join-irreducible weight
`a : DominoPoset m n → ℚˣ` (including every nonzero plaquette-position or height-layer weight),
there exists **NO** down-cover-supported operator `L` over `ℚ` satisfying `[U_a, L] = H`. -/
theorem corollary_B1_no_cover_L_weighted {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) (a : DominoPoset m n → ℚˣ) :
    ¬ ∃ L : Matrix (OrderIdeal (DominoPoset m n)) (OrderIdeal (DominoPoset m n)) ℚ,
      IsDownCoverSupported L ∧ IsCommutatorH (weightedU a) L := by
  rintro ⟨L, hL, hcomm⟩
  exact theorem_A_no_cover_L hm hn hev
    ⟨diagGaugeInv a * L * diagGauge a,
     isDownCoverSupported_conj_gauge a hL,
     isCommutatorH_plainU_of_weightedU a hcomm⟩

end DominoBoard

end DominoLefschetz
