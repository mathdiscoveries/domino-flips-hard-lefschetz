/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.FreeDerivation
public import DominoLefschetz.MainTheorems
public import Mathlib.LinearAlgebra.FreeAlgebra

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# Words and Weight Pieces of the Free Algebra on `V_1 ⊕ W_2`

Words are linearly independent, derivations shift the weight pieces, and the dimensions of the
pieces of degrees `2` and `3` are counted for a finite weight basis of `W_2`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.TransferIdeal
open DominoLefschetz.Statement Module

section Words
variable {α : Type}

/-- The monomial of a word. -/
noncomputable def mon (w : List α) : FreeAlgebra ℂ α := (w.map (FreeAlgebra.ι ℂ)).prod

theorem mon_nil : mon ([] : List α) = 1 := rfl
theorem mon_cons (a : α) (w : List α) : mon (a :: w) = FreeAlgebra.ι ℂ a * mon w := by
  simp [mon]
theorem mon_append (v w : List α) : mon (v ++ w) = mon v * mon w := by simp [mon]

theorem equiv_mon (w : List α) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (mon w : FreeAlgebra ℂ α) =
      MonoidAlgebra.of ℂ (FreeMonoid α) (FreeMonoid.ofList w) := by
  induction w with
  | nil => rw [mon_nil, map_one]; exact (map_one _).symm
  | cons a w ih =>
    have h1 : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℂ a : FreeAlgebra ℂ α) =
        MonoidAlgebra.of ℂ (FreeMonoid α) (FreeMonoid.of a) := by
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    rw [mon_cons, map_mul, ih, h1, ← map_mul]
    rfl

theorem linearIndependent_mon : LinearIndependent ℂ (mon : List α → FreeAlgebra ℂ α) := by
  have h := (FreeAlgebra.basisFreeMonoid ℂ α).linearIndependent
  have e : (⇑(FreeAlgebra.basisFreeMonoid ℂ α) : FreeMonoid α → FreeAlgebra ℂ α) =
      fun w => mon (FreeMonoid.toList w) := by
    funext w
    simp only [FreeAlgebra.basisFreeMonoid, Basis.map_apply, Finsupp.coe_basisSingleOne]
    apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := α)).injective
    rw [equiv_mon]
    change FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm _) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  rw [e] at h
  exact h
end Words

section Pieces
variable {ι : Type}

def wdeg (w : List (Fin 12 ⊕ ι)) : ℕ := (w.map letterDegree).sum
def wwt (wt : ι → ℤ) (w : List (Fin 12 ⊕ ι)) : ℤ := (w.map (letterWeight wt)).sum

theorem piece_eq (wt : ι → ℤ) (n : ℕ) (μ : ℤ) :
    tensorWeightPiece wt n μ = Submodule.span ℂ (mon '' {w | wdeg w = n ∧ wwt wt w = μ}) := by
  unfold tensorWeightPiece
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, and_assoc]
  rfl

theorem mon_mem {wt : ι → ℤ} {n : ℕ} {μ : ℤ} {w : List (Fin 12 ⊕ ι)} (h1 : wdeg w = n)
    (h2 : wwt wt w = μ) : mon w ∈ tensorWeightPiece wt n μ :=
  Submodule.subset_span ⟨w, h1, h2, rfl⟩

theorem piece_cons {wt : ι → ℤ} {n : ℕ} {μ : ℤ} (a : Fin 12 ⊕ ι) {x}
    (hx : x ∈ tensorWeightPiece wt n μ) :
    FreeAlgebra.ι ℂ a * x ∈ tensorWeightPiece wt (letterDegree a + n) (letterWeight wt a + μ) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w, h1, h2, rfl⟩ := h
    exact Submodule.subset_span ⟨a :: w, by simp [h1], by simp [h2], by simp⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

/-- `M` keeps degrees and shifts weights by `s`. -/
def Shifts (wt : ι → ℤ) (s : ℤ) (M : Matrix (Fin 12 ⊕ ι) (Fin 12 ⊕ ι) ℂ) : Prop :=
  ∀ b a, M b a ≠ 0 → letterDegree b = letterDegree a ∧ letterWeight wt b = letterWeight wt a + s

theorem derL_mem [Fintype ι] {wt : ι → ℤ} {s : ℤ} {M : Matrix (Fin 12 ⊕ ι) (Fin 12 ⊕ ι) ℂ}
    (hM : Shifts wt s M) {n : ℕ} {μ : ℤ} {x} (hx : x ∈ tensorWeightPiece wt n μ) :
    derL M x ∈ tensorWeightPiece wt n (μ + s) := by
  have key : ∀ w : List (Fin 12 ⊕ ι),
      derL M (mon w) ∈ tensorWeightPiece wt (wdeg w) (wwt wt w + s) := by
    intro w
    induction w with
    | nil => rw [mon_nil, derL_one]; exact Submodule.zero_mem _
    | cons a w ih =>
      rw [mon_cons, derL_mul, derL_ι]
      refine Submodule.add_mem _ ?_ ?_
      · have := piece_cons a ih
        rwa [← add_assoc] at this
      · rw [Finset.sum_mul]
        refine Submodule.sum_mem _ fun b _ => ?_
        by_cases hb : M b a = 0
        · rw [hb, zero_smul, zero_mul]; exact Submodule.zero_mem _
        · obtain ⟨h1, h2⟩ := hM b a hb
          rw [smul_mul_assoc]
          refine Submodule.smul_mem _ _ ?_
          rw [← mon_cons]
          refine mon_mem ?_ ?_
          · simp [wdeg, h1]
          · simp [wwt, h2]; ring
  rw [piece_eq] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := h
    rw [← h1, ← h2]; exact key w
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem derL_diagonal [Fintype ι] [DecidableEq ι] {wt : ι → ℤ} {n : ℕ} {μ : ℤ} {x}
    (hx : x ∈ tensorWeightPiece wt n μ) :
    derL (Matrix.diagonal fun a => (letterWeight wt a : ℂ)) x = (μ : ℂ) • x := by
  have key : ∀ w : List (Fin 12 ⊕ ι),
      derL (Matrix.diagonal fun a => (letterWeight wt a : ℂ)) (mon w) =
        ((wwt wt w : ℤ) : ℂ) • mon w := by
    intro w
    induction w with
    | nil => rw [mon_nil, derL_one]; simp [wwt]
    | cons a w ih =>
      have h1 : derL (Matrix.diagonal fun a => (letterWeight wt a : ℂ)) (FreeAlgebra.ι ℂ a) =
          (letterWeight wt a : ℂ) • FreeAlgebra.ι ℂ a := by
        rw [derL_ι, Finset.sum_eq_single a]
        · rw [Matrix.diagonal_apply_eq]
        · intro b _ hb; rw [Matrix.diagonal_apply_ne _ hb, zero_smul]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [mon_cons, derL_mul, h1, ih, mul_smul_comm, smul_mul_assoc, ← add_smul]
      congr 1
      simp [wwt]; ring
  rw [piece_eq] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := h
    rw [← h2]; exact key w
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

theorem finrank_piece {X : Type} [Fintype X] [DecidableEq X] (wt : ι → ℤ) (n : ℕ)
    (m : X → List (Fin 12 ⊕ ι)) (hinj : Function.Injective m)
    (hm : ∀ w, wdeg w = n ↔ ∃ x, m x = w) (μ : ℤ) :
    finrank ℂ (tensorWeightPiece wt n μ) =
      (Finset.univ.filter fun x => wwt wt (m x) = μ).card := by
  have hset : mon '' {w | wdeg w = n ∧ wwt wt w = μ} =
      Set.range (fun x : { x : X // wwt wt (m x) = μ } => mon (m x.1)) := by
    ext y
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      obtain ⟨x, rfl⟩ := (hm w).1 h1
      exact ⟨⟨x, h2⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨m x.1, ⟨(hm _).2 ⟨_, rfl⟩, x.2⟩, rfl⟩
  rw [piece_eq, hset, finrank_span_eq_card, Fintype.card_subtype]
  exact linearIndependent_mon.comp _ (hinj.comp Subtype.val_injective)

theorem finite_piece {X : Type} [Finite X] (wt : ι → ℤ) (n : ℕ)
    (m : X → List (Fin 12 ⊕ ι)) (hm : ∀ w, wdeg w = n ↔ ∃ x, m x = w) (μ : ℤ) :
    FiniteDimensional ℂ (tensorWeightPiece wt n μ) := by
  rw [piece_eq]
  refine FiniteDimensional.span_of_finite ℂ (Set.Finite.image _ ?_)
  refine (Set.finite_range m).subset ?_
  rintro w ⟨h, -⟩
  exact (hm w).1 h

/-! ### enumeration -/
abbrev X2 (ι : Type) := (Fin 12 × Fin 12) ⊕ ι
abbrev X3 (ι : Type) := (Fin 12 × Fin 12 × Fin 12) ⊕ ((Fin 12 × ι) ⊕ (ι × Fin 12))
def m2 : X2 ι → List (Fin 12 ⊕ ι)
  | .inl p => [.inl p.1, .inl p.2]
  | .inr x => [.inr x]
def m3 : X3 ι → List (Fin 12 ⊕ ι)
  | .inl p => [.inl p.1, .inl p.2.1, .inl p.2.2]
  | .inr (.inl p) => [.inl p.1, .inr p.2]
  | .inr (.inr p) => [.inr p.1, .inl p.2]

theorem m2_inj : Function.Injective (m2 : X2 ι → _) := by
  rintro (⟨a, b⟩ | x) (⟨c, d⟩ | y) h <;> simp_all [m2]
theorem m3_inj : Function.Injective (m3 : X3 ι → _) := by
  rintro (⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩) (⟨d, e, f⟩ | ⟨d, e⟩ | ⟨d, e⟩) h <;> simp_all [m3]

theorem wdeg_cons (a : Fin 12 ⊕ ι) (w) : wdeg (a :: w) = letterDegree a + wdeg w := by simp [wdeg]
theorem wdeg_nil : wdeg ([] : List (Fin 12 ⊕ ι)) = 0 := rfl
theorem deg_inl (i : Fin 12) : letterDegree (.inl i : Fin 12 ⊕ ι) = 1 := rfl
theorem deg_inr (i : ι) : letterDegree (.inr i : Fin 12 ⊕ ι) = 2 := rfl

theorem wdeg_eq_zero {w : List (Fin 12 ⊕ ι)} : wdeg w = 0 ↔ w = [] := by
  constructor
  · rcases w with _ | ⟨a | a, w⟩
    · intro; rfl
    · rw [wdeg_cons, deg_inl]; omega
    · rw [wdeg_cons, deg_inr]; omega
  · rintro rfl; rfl

theorem wdeg_eq_one {w : List (Fin 12 ⊕ ι)} : wdeg w = 1 ↔ ∃ i, w = [.inl i] := by
  constructor
  · rcases w with _ | ⟨a | a, w⟩
    · rw [wdeg_nil]; omega
    · rw [wdeg_cons, deg_inl]
      intro h
      exact ⟨a, by rw [wdeg_eq_zero.1 (show wdeg w = 0 by omega)]⟩
    · rw [wdeg_cons, deg_inr]; omega
  · rintro ⟨i, rfl⟩; rfl

theorem m2_range (w : List (Fin 12 ⊕ ι)) : wdeg w = 2 ↔ ∃ x, m2 x = w := by
  constructor
  · rcases w with _ | ⟨a | a, w⟩
    · rw [wdeg_nil]; omega
    · rw [wdeg_cons, deg_inl]
      intro h
      obtain ⟨j, rfl⟩ := wdeg_eq_one.1 (show wdeg w = 1 by omega)
      exact ⟨.inl (a, j), rfl⟩
    · rw [wdeg_cons, deg_inr]
      intro h
      rw [wdeg_eq_zero.1 (show wdeg w = 0 by omega)]
      exact ⟨.inr a, rfl⟩
  · rintro ⟨_ | _, rfl⟩ <;> rfl

theorem m3_range (w : List (Fin 12 ⊕ ι)) : wdeg w = 3 ↔ ∃ x, m3 x = w := by
  constructor
  · rcases w with _ | ⟨a | a, w⟩
    · rw [wdeg_nil]; omega
    · rw [wdeg_cons, deg_inl]
      intro h
      obtain ⟨x, rfl⟩ := (m2_range w).1 (by omega)
      rcases x with p | x
      · exact ⟨.inl (a, p.1, p.2), rfl⟩
      · exact ⟨.inr (.inl (a, x)), rfl⟩
    · rw [wdeg_cons, deg_inr]
      intro h
      obtain ⟨j, rfl⟩ := wdeg_eq_one.1 (show wdeg w = 1 by omega)
      exact ⟨.inr (.inr (a, j)), rfl⟩
  · rintro ⟨_ | _ | _, rfl⟩ <;> rfl

/-- Number of basis vectors of `W₂` of weight `μ`. -/
def wcount [Fintype ι] (wt : ι → ℤ) (μ : ℤ) : ℕ := (Finset.univ.filter fun x => wt x = μ).card

theorem finrank_two [Fintype ι] [DecidableEq ι] (wt : ι → ℤ) (μ : ℤ) :
    finrank ℂ (tensorWeightPiece wt 2 μ) =
      (Finset.univ.filter fun p : Fin 12 × Fin 12 => v1Weight p.1 + v1Weight p.2 = μ).card +
        wcount wt μ := by
  rw [finrank_piece wt 2 m2 m2_inj m2_range μ]
  simp only [wcount, Finset.card_filter, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;> simp [m2, wwt, letterWeight]

theorem finrank_three [Fintype ι] [DecidableEq ι] (wt : ι → ℤ) (μ : ℤ) :
    finrank ℂ (tensorWeightPiece wt 3 μ) =
      (Finset.univ.filter fun p : Fin 12 × Fin 12 × Fin 12 =>
        v1Weight p.1 + v1Weight p.2.1 + v1Weight p.2.2 = μ).card +
        2 * ∑ i : Fin 12, wcount wt (μ - v1Weight i) := by
  rw [finrank_piece wt 3 m3 m3_inj m3_range μ]
  simp only [wcount, Finset.card_filter, Fintype.sum_sum_type]
  rw [two_mul]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp [m3, wwt, letterWeight, add_assoc]
  · · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
      simp only [m3, wwt, letterWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Sum.elim_inl, Sum.elim_inr]
      congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
      simp only [m3, wwt, letterWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Sum.elim_inl, Sum.elim_inr]
      congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩

/-! ### the weight data -/
theorem v1E (b a : Fin 12) (h : sl2E1 b a ≠ 0) : v1Weight b = v1Weight a + 2 := by
  have hc : b.1 + 1 = a.1 ∧ b.1 ≠ 8 ∧ b.1 ≠ 11 := by
    by_contra hc
    exact h (ite_eq_right hc)
  unfold v1Weight
  split_ifs <;> omega
theorem v1F (b a : Fin 12) (h : sl2F1 b a ≠ 0) : v1Weight b = v1Weight a + -2 := by
  have hc : a.1 + 1 = b.1 ∧ a.1 ≠ 8 ∧ a.1 ≠ 11 := by
    by_contra hc
    exact h (ite_eq_right hc)
  unfold v1Weight
  split_ifs <;> omega
theorem v1W : ∀ a : Fin 12, |v1Weight a| ≤ 8 := by decide

section Data
variable [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ}

theorem shifts_E (h : IsSl2WeightModule E F wt) : Shifts wt 2 (letterMatrix sl2E1 E) := by
  rintro (b | b) (a | a) hne
  · refine ⟨rfl, ?_⟩
    have : sl2E1 b a ≠ 0 := by
      intro h0; exact hne (by simp [letterMatrix, h0])
    exact v1E b a this
  · exact absurd (by simp [letterMatrix]) hne
  · exact absurd (by simp [letterMatrix]) hne
  · exact ⟨rfl, h.2.1 b a (by simpa [letterMatrix] using hne)⟩

theorem shifts_F (h : IsSl2WeightModule E F wt) : Shifts wt (-2) (letterMatrix sl2F1 F) := by
  rintro (b | b) (a | a) hne
  · refine ⟨rfl, ?_⟩
    have : sl2F1 b a ≠ 0 := by
      intro h0; exact hne (by simp [letterMatrix, h0])
    exact v1F b a this
  · exact absurd (by simp [letterMatrix]) hne
  · exact absurd (by simp [letterMatrix]) hne
  · have := h.2.2 b a (by simpa [letterMatrix] using hne)
    exact ⟨rfl, by change wt b = wt a + -2; omega⟩

theorem letter_comm (h : IsSl2WeightModule E F wt) :
    letterMatrix sl2E1 E * letterMatrix sl2F1 F - letterMatrix sl2F1 F * letterMatrix sl2E1 E =
      Matrix.diagonal fun a => (letterWeight wt a : ℂ) := by
  have h1 := transfer_sl2_chevalley_and_hw11_generators.1.1
  have h2 : sl2E1.map (Int.cast : ℤ → ℂ) * sl2F1.map (Int.cast : ℤ → ℂ) -
      sl2F1.map (Int.cast : ℤ → ℂ) * sl2E1.map (Int.cast : ℤ → ℂ) =
      sl2H1.map (Int.cast : ℤ → ℂ) := by
    rw [← h1]
    ext i j
    simp [Matrix.mul_apply]
  unfold letterMatrix
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j)
  · have := congrFun (congrFun h2 i) j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.mul_zero, add_zero, this]
    by_cases hij : i = j
    · subst hij; simp [sl2H1, letterWeight]
    · simp [sl2H1, hij]
  · simp
  · simp
  · have := congrFun (congrFun h.1 i) j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_mul, zero_add, this]
    by_cases hij : i = j
    · subst hij; simp [letterWeight]
    · simp [hij]

theorem weight_bound (wt : ι → ℤ) : ∃ c : ℕ, ∀ w : List (Fin 12 ⊕ ι),
    |wwt wt w| ≤ (c : ℤ) * wdeg w := by
  refine ⟨8 + ∑ i, (wt i).natAbs, fun w => ?_⟩
  induction w with
  | nil => simp [wwt, wdeg]
  | cons a w ih =>
    have h1 : wwt wt (a :: w) = letterWeight wt a + wwt wt w := by simp [wwt]
    have h2 : |letterWeight wt a| ≤ ((8 + ∑ i, (wt i).natAbs : ℕ) : ℤ) * letterDegree a := by
      rcases a with a | a
      · have h8 := v1W a
        rw [deg_inl]
        change |v1Weight a| ≤ _
        push_cast
        have : (0 : ℤ) ≤ ∑ i, |wt i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      · rw [deg_inr]
        change |wt a| ≤ _
        push_cast
        have h3 : |wt a| ≤ ∑ i, |wt i| :=
          Finset.single_le_sum (f := fun i => |wt i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
        have h4 := abs_nonneg (wt a)
        linarith
    rw [h1, wdeg_cons]
    push_cast at h2 ih ⊢
    rw [mul_add]
    exact (abs_add_le _ _).trans (add_le_add h2 ih)

theorem piece_eq_bot (wt : ι → ℤ) (n : ℕ) : ∃ N : ℕ, ∀ μ : ℤ, (N : ℤ) < |μ| →
    tensorWeightPiece wt n μ = ⊥ := by
  obtain ⟨c, hc⟩ := weight_bound wt
  refine ⟨c * n, fun μ hμ => ?_⟩
  rw [piece_eq, Submodule.span_eq_bot]
  rintro x ⟨w, ⟨h1, h2⟩, -⟩
  have := hc w
  rw [h1, h2] at this
  push_cast at hμ
  omega

theorem weightData {X : Type} [Finite X] (h : IsSl2WeightModule E F wt) (n : ℕ)
    (m : X → List (Fin 12 ⊕ ι)) (hm : ∀ w, wdeg w = n ↔ ∃ x, m x = w) :
    WeightData (derL (letterMatrix sl2E1 E)) (derL (letterMatrix sl2F1 F))
      (tensorWeightPiece wt n) where
  fin μ := finite_piece wt n m hm μ
  e _ _ hu := derL_mem (shifts_E h) hu
  f _ _ hu := derL_mem (shifts_F h) hu
  h _ _ hu := by rw [derL_comm, letter_comm h, derL_diagonal hu]
  bdd := (piece_eq_bot wt n).imp fun N hN μ hμ => hN μ (lt_of_lt_of_le hμ (le_abs_self μ))
end Data
end Pieces
end DominoLefschetz.TransferIdeal
