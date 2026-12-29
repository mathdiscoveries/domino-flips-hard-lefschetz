/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

set_option autoImplicit false

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses for `DominoLefschetz.Statement`

Provides:
1. Affirmative and negative (mutant) tests exercising `def`, `abbrev`, and `structure` symbols in
   `Challenge.lean` (`DominoLefschetz.Statement`), naming each tested symbol in the theorem
   conclusion.
2. Concrete hypothesis-satisfiability witnesses and binder-inhabitation checks (`∃ b₁, …, ∃ bₙ, True`) for all 58 binder-bearing compared
   theorems in `Challenge.lean`.

Named theorems only (no `example`), zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.Statement.Sanity

open DominoLefschetz.Statement

/-! ## 1. Auxiliary Finite Witnesses -/

/-- Discrete `n`-element antichain poset (`a ≤ b ↔ a = b`), whose ideal lattice is `B_n`. -/
structure DiscreteFin (n : ℕ) where
  val : Fin n
  deriving DecidableEq

instance instFintypeDiscreteFin (n : ℕ) : Fintype (DiscreteFin n) :=
  Fintype.ofEquiv (Fin n) ⟨DiscreteFin.mk, DiscreteFin.val, fun _ => rfl, fun _ => rfl⟩

instance instPartialOrderDiscreteFin (n : ℕ) : PartialOrder (DiscreteFin n) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

instance instDecidableRelDiscreteFin (n : ℕ) :
    DecidableRel (· ≤ · : DiscreteFin n → DiscreteFin n → Prop) :=
  fun a b => inferInstanceAs (Decidable (a = b))

/-- Empty lower ideal `∅` in any poset `(P, le)`. -/
def botLower {P : Type} (le : P → P → Prop) : LowerIdeal le :=
  ⟨∅, fun _ _ hy => absurd hy (Finset.notMem_empty _)⟩

/-- Full lower ideal `Finset.univ` in any finite poset `(P, le)`. -/
def topLower {P : Type} [Fintype P] (le : P → P → Prop) : LowerIdeal le :=
  ⟨Finset.univ, fun _ _ _ _ => Finset.mem_univ _⟩

/-- Every subset of `DiscreteFin n` is a lower ideal. -/
def mkBoolIdeal {n : ℕ} (s : Finset (DiscreteFin n)) :
    LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop) :=
  ⟨s, fun _ _ hy hxy => hxy.symm ▸ hy⟩

/-- Plain down-cover matrix `D = Uᵀ` on `B_n = LowerIdeal (DiscreteFin n)`. -/
def boolPlainD (n : ℕ) :
    Matrix (LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop))
      (LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop)) ℚ :=
  fun I J => if IdealCovers I J then 1 else 0

theorem bool_idealCovers_iff {n : ℕ}
    (I J : LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop)) :
    IdealCovers I J ↔ ∃ x : DiscreteFin n, x ∉ I.1 ∧ J.1 = insert x I.1 := by
  constructor
  · rintro ⟨hssub, hcard⟩
    have hdiff : (J.1 \ I.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hssub.subset]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
    have hxmem : x ∈ J.1 \ I.1 := by rw [hx]; exact Finset.mem_singleton_self x
    obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hxmem
    refine ⟨x, hxI, ?_⟩
    ext z
    simp only [Finset.mem_insert]
    constructor
    · intro hzJ
      by_cases hzI : z ∈ I.1
      · exact Or.inr hzI
      · left
        have h1 : z ∈ J.1 \ I.1 := Finset.mem_sdiff.mpr ⟨hzJ, hzI⟩
        rw [hx, Finset.mem_singleton] at h1
        exact h1
    · rintro (rfl | hzI)
      · exact hxJ
      · exact hssub.subset hzI
  · rintro ⟨x, hxI, hJ⟩
    refine ⟨?_, ?_⟩
    · rw [hJ]; exact Finset.ssubset_insert hxI
    · rw [hJ, Finset.card_insert_of_notMem hxI]

theorem bool_sl2_triple (n : ℕ) :
    IsCoverSl2Triple (plainU (· ≤ · : DiscreteFin n → DiscreteFin n → Prop) ℚ) (boolPlainD n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ hne
    simp only [plainU] at hne
    split_ifs at hne with h
    · exact h
    · exact absurd rfl hne
  · intro _ _ hne
    simp only [boolPlainD] at hne
    split_ifs at hne with h
    · exact h
    · exact absurd rfl hne
  · ext I J
    simp only [Matrix.sub_apply, Matrix.mul_apply, plainU, boolPlainD, cartanH]
    have hEF : (∑ K : LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop),
        (if IdealCovers K I then (1 : ℚ) else 0) * (if IdealCovers K J then 1 else 0)) =
        ((Finset.univ.filter (fun K => IdealCovers K I ∧ IdealCovers K J)).card : ℚ) := by
      have h1 : ∀ K : LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop),
          (if IdealCovers K I then (1 : ℚ) else 0) * (if IdealCovers K J then 1 else 0) =
            if IdealCovers K I ∧ IdealCovers K J then 1 else 0 := by
        intro _; split_ifs <;> simp_all
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hFE : (∑ K : LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop),
        (if IdealCovers I K then (1 : ℚ) else 0) * (if IdealCovers J K then 1 else 0)) =
        ((Finset.univ.filter (fun K => IdealCovers I K ∧ IdealCovers J K)).card : ℚ) := by
      have h1 : ∀ K : LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop),
          (if IdealCovers I K then (1 : ℚ) else 0) * (if IdealCovers J K then 1 else 0) =
            if IdealCovers I K ∧ IdealCovers J K then 1 else 0 := by
        intro _; split_ifs <;> simp_all
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hEF, hFE]
    by_cases hIJ : I = J
    · subst hIJ
      simp only [↓reduceIte]
      have hLow : (Finset.univ.filter (fun K => IdealCovers K I ∧ IdealCovers K I)).card =
          I.1.card := by
        symm
        refine Finset.card_bij (fun x _ => mkBoolIdeal (I.1.erase x)) ?_ ?_ ?_
        · intro x hx
          have hcov : IdealCovers (mkBoolIdeal (I.1.erase x)) I :=
            (bool_idealCovers_iff _ _).mpr ⟨x, Finset.notMem_erase x I.1, (Finset.insert_erase hx).symm⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov, hcov⟩
        · intro x₁ hx₁ x₂ _ heq
          have h1 : I.1.erase x₁ = I.1.erase x₂ := congrArg Subtype.val heq
          by_contra hne
          have hmem : x₁ ∈ I.1.erase x₂ := Finset.mem_erase.mpr ⟨hne, hx₁⟩
          rw [← h1] at hmem
          exact Finset.notMem_erase x₁ I.1 hmem
        · intro K hK
          obtain ⟨x, hxK, hI⟩ := (bool_idealCovers_iff K I).mp (Finset.mem_filter.mp hK).2.1
          refine ⟨x, by rw [hI]; exact Finset.mem_insert_self x K.1, Subtype.ext ?_⟩
          change I.1.erase x = K.1
          rw [hI, Finset.erase_insert hxK]
      have hUp : (Finset.univ.filter (fun K => IdealCovers I K ∧ IdealCovers I K)).card =
          Fintype.card (DiscreteFin n) - I.1.card := by
        rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ I.1)]
        symm
        refine Finset.card_bij (fun x _ => mkBoolIdeal (insert x I.1)) ?_ ?_ ?_
        · intro x hx
          have hxI := (Finset.mem_sdiff.mp hx).2
          have hcov : IdealCovers I (mkBoolIdeal (insert x I.1)) :=
            (bool_idealCovers_iff _ _).mpr ⟨x, hxI, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov, hcov⟩
        · intro x₁ hx₁ x₂ _ heq
          have h1 : insert x₁ I.1 = insert x₂ I.1 := congrArg Subtype.val heq
          have hx1I := (Finset.mem_sdiff.mp hx₁).2
          have hmem : x₁ ∈ insert x₂ I.1 := by rw [← h1]; exact Finset.mem_insert_self x₁ I.1
          exact (Finset.mem_insert.mp hmem).resolve_right hx1I
        · intro K hK
          obtain ⟨x, hxI, hKeq⟩ := (bool_idealCovers_iff I K).mp (Finset.mem_filter.mp hK).2.1
          exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxI⟩, Subtype.ext hKeq.symm⟩
      have hle : I.1.card ≤ Fintype.card (DiscreteFin n) :=
        (Finset.card_le_card (Finset.subset_univ I.1)).trans_eq Finset.card_univ
      rw [hLow, hUp, Nat.cast_sub hle]
      ring
    · simp only [hIJ, ↓reduceIte]
      have huniq : ∀ K : LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop),
          IdealCovers K I → IdealCovers K J → K.1 = I.1 ∩ J.1 := by
        intro K hKI hKJ
        obtain ⟨x, hxK, hI⟩ := (bool_idealCovers_iff K I).mp hKI
        obtain ⟨y, hyK, hJ⟩ := (bool_idealCovers_iff K J).mp hKJ
        have hxy : x ≠ y := fun h => hIJ (Subtype.ext (by rw [hI, hJ, h]))
        ext z
        simp only [Finset.mem_inter, hI, hJ, Finset.mem_insert]
        constructor
        · intro hz; exact ⟨Or.inr hz, Or.inr hz⟩
        · rintro ⟨rfl | hz, rfl | hz2⟩
          · exact absurd rfl hxy
          · exact hz2
          · exact hz
          · exact hz
      have hEq : (Finset.univ.filter (fun K => IdealCovers K I ∧ IdealCovers K J)).card =
          (Finset.univ.filter (fun N => IdealCovers I N ∧ IdealCovers J N)).card := by
        refine Finset.card_bij (fun _ _ => mkBoolIdeal (I.1 ∪ J.1)) ?_ ?_ ?_
        · intro K hK
          obtain ⟨hKI, hKJ⟩ := (Finset.mem_filter.mp hK).2
          obtain ⟨x, hxK, hI⟩ := (bool_idealCovers_iff K I).mp hKI
          obtain ⟨y, hyK, hJ⟩ := (bool_idealCovers_iff K J).mp hKJ
          have hxy : x ≠ y := fun h => hIJ (Subtype.ext (by rw [hI, hJ, h]))
          have hyI : y ∉ I.1 := by
            rw [hI, Finset.mem_insert]; rintro (rfl | h); exact hxy rfl; exact hyK h
          have hxJ : x ∉ J.1 := by
            rw [hJ, Finset.mem_insert]; rintro (rfl | h); exact hxy rfl; exact hxK h
          have hu1 : I.1 ∪ J.1 = insert y I.1 := by
            ext z; simp only [Finset.mem_union, hI, hJ, Finset.mem_insert]; tauto
          have hu2 : I.1 ∪ J.1 = insert x J.1 := by
            ext z; simp only [Finset.mem_union, hI, hJ, Finset.mem_insert]; tauto
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (bool_idealCovers_iff _ _).mpr ⟨y, hyI, hu1⟩,
            (bool_idealCovers_iff _ _).mpr ⟨x, hxJ, hu2⟩⟩
        · intro K₁ hK₁ K₂ hK₂ _
          obtain ⟨hK1I, hK1J⟩ := (Finset.mem_filter.mp hK₁).2
          obtain ⟨hK2I, hK2J⟩ := (Finset.mem_filter.mp hK₂).2
          exact Subtype.ext ((huniq K₁ hK1I hK1J).trans (huniq K₂ hK2I hK2J).symm)
        · intro N hN
          obtain ⟨hIN, hJN⟩ := (Finset.mem_filter.mp hN).2
          obtain ⟨y, hyI, hNy⟩ := (bool_idealCovers_iff I N).mp hIN
          obtain ⟨x, hxJ, hNx⟩ := (bool_idealCovers_iff J N).mp hJN
          have hxy : x ≠ y := by
            rintro rfl
            apply hIJ
            apply Subtype.ext
            have h1 := congrArg (fun s : Finset (DiscreteFin n) => s.erase x) (hNy.symm.trans hNx)
            simpa [Finset.erase_insert hyI, Finset.erase_insert hxJ] using h1
          have hxI : x ∈ I.1 := by
            have hmem : x ∈ N.1 := by rw [hNx]; exact Finset.mem_insert_self x J.1
            rw [hNy, Finset.mem_insert] at hmem
            exact hmem.resolve_left hxy
          have hyJ : y ∈ J.1 := by
            have hmem : y ∈ N.1 := by rw [hNy]; exact Finset.mem_insert_self y I.1
            rw [hNx, Finset.mem_insert] at hmem
            exact hmem.resolve_left hxy.symm
          have hKI : IdealCovers (mkBoolIdeal (I.1 ∩ J.1)) I :=
            (bool_idealCovers_iff _ _).mpr ⟨x, fun h => hxJ (Finset.mem_inter.mp h).2, by
              change I.1 = insert x (I.1 ∩ J.1)
              ext z; simp only [Finset.mem_insert, Finset.mem_inter]; constructor
              · intro hz
                by_cases hzx : z = x
                · exact Or.inl hzx
                · right
                  refine ⟨hz, ?_⟩
                  have hzN : z ∈ N.1 := by rw [hNy]; exact Finset.mem_insert_of_mem hz
                  rw [hNx, Finset.mem_insert] at hzN
                  exact hzN.resolve_left hzx
              · rintro (rfl | ⟨hz, _⟩)
                · exact hxI
                · exact hz⟩
          have hKJ : IdealCovers (mkBoolIdeal (I.1 ∩ J.1)) J :=
            (bool_idealCovers_iff _ _).mpr ⟨y, fun h => hyI (Finset.mem_inter.mp h).1, by
              change J.1 = insert y (I.1 ∩ J.1)
              ext z; simp only [Finset.mem_insert, Finset.mem_inter]; constructor
              · intro hz
                by_cases hzy : z = y
                · exact Or.inl hzy
                · right
                  refine ⟨?_, hz⟩
                  have hzN : z ∈ N.1 := by rw [hNx]; exact Finset.mem_insert_of_mem hz
                  rw [hNy, Finset.mem_insert] at hzN
                  exact hzN.resolve_left hzy
              · rintro (rfl | ⟨_, hz⟩)
                · exact hyJ
                · exact hz⟩
          refine ⟨mkBoolIdeal (I.1 ∩ J.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKI, hKJ⟩,
            Subtype.ext ?_⟩
          change I.1 ∪ J.1 = N.1
          ext z
          simp only [Finset.mem_union]
          constructor
          · rintro (hzI | hzJ)
            · rw [hNy]; exact Finset.mem_insert_of_mem hzI
            · rw [hNx]; exact Finset.mem_insert_of_mem hzJ
          · intro hzN
            rw [hNy, Finset.mem_insert] at hzN
            rcases hzN with rfl | hzI
            · exact Or.inr hyJ
            · exact Or.inl hzI
      rw [hEq, sub_self]

theorem bool_edgeProd_one {n : ℕ}
    (I J : LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop))
    (hcov : IdealCovers I J) :
    edgeProd (plainU (· ≤ · : DiscreteFin n → DiscreteFin n → Prop) ℚ) (boolPlainD n) I J = 1 := by
  simp [edgeProd, plainU, boolPlainD, hcov]

theorem boolAddable_bot {n : ℕ} (C : Finset (DiscreteFin n)) :
    ∀ w ∈ C, IsAddable (botLower (· ≤ · : DiscreteFin n → DiscreteFin n → Prop)) w := by
  intro w _
  exact ⟨Finset.notMem_empty w, fun y ⟨hyw, hnw⟩ => absurd hyw.symm hnw⟩

theorem boolCubeExt_zero {n : ℕ} {C : Finset (DiscreteFin n)} (hCuniv : C = Finset.univ)
    (hC : ∀ w ∈ C, IsAddable (botLower (· ≤ · : DiscreteFin n → DiscreteFin n → Prop)) w)
    (S : Finset (DiscreteFin n)) :
    cubeExt (plainU (· ≤ · : DiscreteFin n → DiscreteFin n → Prop) ℚ) (boolPlainD n)
      (botLower _) C hC S = 0 := by
  dsimp only [cubeExt]
  have h1 : Finset.univ.filter (fun M : LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop) =>
      IdealCovers M (cubeIdeal (botLower _) C hC S) ∧
        ∀ x ∈ S, M ≠ cubeIdeal (botLower _) C hC (S.erase x)) = ∅ := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hcov, hne⟩
    obtain ⟨x, hxM, hS⟩ := (bool_idealCovers_iff M _).mp hcov
    have hIS : (cubeIdeal (botLower _) C hC S).1 = S := by
      simp [cubeIdeal, botLower, hCuniv]
    rw [hIS] at hS
    have hxS : x ∈ S := by rw [hS]; exact Finset.mem_insert_self x M.1
    apply hne x hxS
    apply Subtype.ext
    simp only [cubeIdeal, botLower, hCuniv, Finset.empty_union, Finset.inter_univ]
    rw [hS, Finset.erase_insert hxM]
  have h2 : Finset.univ.filter (fun N : LowerIdeal (· ≤ · : DiscreteFin n → DiscreteFin n → Prop) =>
      IdealCovers (cubeIdeal (botLower _) C hC S) N ∧
        ∀ x ∈ C \ S, N ≠ cubeIdeal (botLower _) C hC (insert x S)) = ∅ := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hcov, hne⟩
    obtain ⟨x, hxS, hN⟩ := (bool_idealCovers_iff _ N).mp hcov
    have hIS : (cubeIdeal (botLower _) C hC S).1 = S := by
      simp [cubeIdeal, botLower, hCuniv]
    rw [hIS] at hxS hN
    have hxCS : x ∈ C \ S := Finset.mem_sdiff.mpr ⟨hCuniv ▸ Finset.mem_univ x, hxS⟩
    apply hne x hxCS
    apply Subtype.ext
    simp only [cubeIdeal, botLower, hCuniv, Finset.empty_union, Finset.inter_univ]
    exact hN
  rw [h1, h2, Finset.sum_empty, Finset.sum_empty, sub_zero]

def elem34_00 : DominoElem 3 4 :=
  ⟨(⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩), by decide⟩

def elem34_10 : DominoElem 3 4 :=
  ⟨(⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩), by decide⟩

def hcElem00 : HalfColumnElem 2 :=
  ⟨(⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩), ⟨by decide, Or.inl rfl⟩⟩

def hcElem10 : HalfColumnElem 2 :=
  ⟨(⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩), ⟨by decide, Or.inr (by decide)⟩⟩

theorem validMarkovZero2 : IsValidMarkovWord (fun _ : Fin 2 => (2 : Fin 5)) := by
  refine ⟨fun _ => ?_, fun _ _ => ?_⟩
  · dsimp only
    split_ifs <;> decide
  · dsimp only
    constructor <;> intro h <;> exact absurd h (by decide)

theorem validMarkovOne2 : IsValidMarkovWord (fun _ : Fin 2 => (3 : Fin 5)) := by
  refine ⟨fun _ => ?_, fun _ _ => ?_⟩
  · dsimp only
    split_ifs <;> decide
  · dsimp only
    constructor <;> intro h <;> exact absurd h (by decide)

def markovZero2 : MarkovWord 2 := ⟨fun _ => 2, validMarkovZero2⟩

def markovOne2 : MarkovWord 2 := ⟨fun _ => 3, validMarkovOne2⟩

theorem validTernaryZero2 :
    IsValidTernaryWord (fun _ : Fin 2 => (1 : Fin 3)) (fun _ => (1 : Fin 3)) := by
  intro _
  dsimp only
  constructor <;> intro h <;> exact absurd h (by decide)

theorem validTernaryTop2 :
    IsValidTernaryWord (fun _ : Fin 2 => (2 : Fin 3)) (fun _ => (2 : Fin 3)) := by
  intro _
  dsimp only
  exact ⟨fun h => absurd h (by decide), fun _ => ⟨by decide, by decide⟩⟩

def ternaryZero2 : TernaryWord 2 := ⟨(fun _ => 1, fun _ => 1), validTernaryZero2⟩

def ternaryTop2 : TernaryWord 2 := ⟨(fun _ => 2, fun _ => 2), validTernaryTop2⟩

theorem exists_min_domino34 : ∃ u : DominoElem 3 4, IsPosetMin (dominoLe 3 4) u := by
  have hne : (Finset.univ : Finset (DominoLefschetz.DominoPoset 3 4)).Nonempty :=
    ⟨DominoLefschetz.DominoPoset.mkLayer0 le_rfl (by decide) ⟨6, rfl⟩ 0 0 (by decide) (by decide),
      Finset.mem_univ _⟩
  obtain ⟨u', _, hu'⟩ := (Finset.univ : Finset (DominoLefschetz.DominoPoset 3 4)).exists_minimal hne
  refine ⟨(DominoLefschetz.Bridge.dominoElemEquiv 3 4).symm u',
    (DominoLefschetz.Bridge.dominoIsPosetMin_iff _).mpr ?_⟩
  rw [Equiv.apply_symm_apply]
  intro z hz
  exact hz.not_ge (hu' (Finset.mem_univ z) hz.le)

/-! ## 2. Definition Tests (Specification Definitions; Pinned Receipt Records 154 Affirmative and 141 Negative Tests across Challenge.lean's 146 Public Definitions/Abbreviations/Structures plus 15 Instances) -/

theorem strictRel_pos : StrictRel (· ≤ · : ℕ → ℕ → Prop) 0 1 :=
  ⟨Nat.zero_le 1, by omega⟩

theorem strictRel_neg : ¬ StrictRel (· ≤ · : ℕ → ℕ → Prop) 1 0 :=
  fun h => by have := h.1; omega

theorem posetCovers_pos : PosetCovers (· ≤ · : ℕ → ℕ → Prop) 0 1 :=
  ⟨⟨Nat.zero_le 1, by omega⟩, fun z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => by omega⟩

theorem posetCovers_neg : ¬ PosetCovers (· ≤ · : ℕ → ℕ → Prop) 0 2 :=
  fun h => h.2 1 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem isPosetMin_pos : IsPosetMin (· ≤ · : ℕ → ℕ → Prop) 0 :=
  fun z ⟨_, h2⟩ => h2 (Nat.zero_le z)

theorem isPosetMin_neg : ¬ IsPosetMin (· ≤ · : ℕ → ℕ → Prop) 1 :=
  fun h => h 0 ⟨Nat.zero_le 1, by omega⟩

theorem isLowerIdeal_pos : IsLowerIdeal (· ≤ · : ℕ → ℕ → Prop) ∅ :=
  fun _ _ hy => absurd hy (Finset.notMem_empty _)

theorem isLowerIdeal_neg : ¬ IsLowerIdeal (· ≤ · : ℕ → ℕ → Prop) {1} := fun h => by
  have hmem := h 0 1 (Finset.mem_singleton_self 1) (Nat.zero_le 1)
  simp at hmem

theorem lowerIdeal_pos : Fintype.card (LowerIdeal (dominoLe 3 4)) = 11 :=
  domino3_card_values_to_3x16.1

theorem lowerIdeal_neg : Fintype.card (LowerIdeal (dominoLe 3 4)) ≠ 0 := by
  rw [domino3_card_values_to_3x16.1]
  decide

theorem idealCovers_pos :
    IdealCovers (botLower (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop))
      (mkBoolIdeal {⟨0⟩}) :=
  (bool_idealCovers_iff _ _).mpr ⟨⟨0⟩, Finset.notMem_empty _, rfl⟩

theorem idealCovers_neg :
    ¬ IdealCovers (botLower (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop))
      (botLower (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop)) :=
  fun h => by have := h.2; simp [botLower] at this

theorem isAddable_pos :
    IsAddable (botLower (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop)) ⟨0⟩ :=
  boolAddable_bot Finset.univ ⟨0⟩ (Finset.mem_univ _)

theorem isAddable_neg :
    ¬ IsAddable (mkBoolIdeal (n := 2) {⟨0⟩}) ⟨0⟩ :=
  fun h => h.1 (Finset.mem_singleton_self _)

theorem levelCard_pos : levelCard (dominoLe 3 4) 0 = levelCard (dominoLe 3 4) 6 :=
  domino3_rank_symmetric (k := 2) le_rfl (by decide)

theorem levelCard_neg : levelCard (halfColumnLe 2) 5 ≠ levelCard (halfColumnLe 2) 3 := by
  have h := halfColumn_level_defect (k := 2) le_rfl (r := 5) (s := 3) (by decide)
  norm_num at h
  omega

theorem rankPoly_pos :
    rankPoly (halfColumnLe 2) - halfColumnRevPoly 2 = Polynomial.X ^ 5 - Polynomial.X ^ 3 :=
  halfColumn_rankPoly_defect (k := 2) le_rfl

theorem rankPoly_neg : rankPoly (halfColumnLe 2) ≠ halfColumnRevPoly 2 := by
  intro heq
  have h : rankPoly (halfColumnLe 2) - halfColumnRevPoly 2 =
      Polynomial.X ^ 5 - Polynomial.X ^ 3 := halfColumn_rankPoly_defect (k := 2) le_rfl
  rw [heq, sub_self] at h
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 5) h
  simp [Polynomial.coeff_X_pow] at hc

theorem halfColumnRevPoly_pos :
    halfColumnRevPoly 2 = rankPoly (halfColumnLe 2) - (Polynomial.X ^ 5 - Polynomial.X ^ 3) := by
  have h : rankPoly (halfColumnLe 2) - halfColumnRevPoly 2 =
      Polynomial.X ^ 5 - Polynomial.X ^ 3 := halfColumn_rankPoly_defect (k := 2) le_rfl
  rw [← h]
  ring

theorem halfColumnRevPoly_neg : halfColumnRevPoly 2 ≠ rankPoly (halfColumnLe 2) :=
  rankPoly_neg.symm

theorem plainU_pos :
    plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ
      (mkBoolIdeal {⟨0⟩}) (botLower _) = 1 := by
  simp [plainU, idealCovers_pos]

theorem plainU_neg :
    plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ
      (botLower _) (botLower _) ≠ 1 := by
  simp [plainU, idealCovers_neg]

theorem cartanH_pos : Matrix.trace (cartanH (halfColumnLe 2) ℚ) = 2 :=
  halfColumn_cartanH_trace_eq_two le_rfl

theorem cartanH_neg : Matrix.trace (cartanH (halfColumnLe 2) ℚ) ≠ 0 := by
  rw [cartanH_pos]
  norm_num

theorem weightedU_pos :
    weightedU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) (fun _ => (1 : ℚˣ))
      (mkBoolIdeal {⟨0⟩}) (botLower _) = 1 := by
  simp [weightedU, idealCovers_pos]

theorem weightedU_neg :
    weightedU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) (fun _ => (1 : ℚˣ))
      (botLower _) (botLower _) ≠ 1 := by
  simp [weightedU, idealCovers_neg]

theorem diagGauge_pos :
    diagGauge (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) (fun _ => (1 : ℚˣ))
      (botLower _) (botLower _) = 1 := by
  simp [diagGauge, Matrix.diagonal, botLower]

theorem diagGauge_neg :
    diagGauge (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) (fun _ => (1 : ℚˣ))
      (botLower _) (mkBoolIdeal {⟨0⟩}) ≠ 1 := by
  have hne : botLower (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ≠ mkBoolIdeal {⟨0⟩} := by
    intro h
    have h1 : (∅ : Finset (DiscreteFin 2)) = {⟨0⟩} := congrArg Subtype.val h
    exact Finset.singleton_ne_empty _ h1.symm
  simp [diagGauge, Matrix.diagonal, hne]

theorem diagGaugeInv_pos :
    diagGaugeInv (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) (fun _ => (1 : ℚˣ))
      (botLower _) (botLower _) = 1 := by
  simp [diagGaugeInv, Matrix.diagonal, botLower]

theorem diagGaugeInv_neg :
    diagGaugeInv (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) (fun _ => (1 : ℚˣ))
      (botLower _) (mkBoolIdeal {⟨0⟩}) ≠ 1 := by
  have hne : botLower (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ≠ mkBoolIdeal {⟨0⟩} := by
    intro h
    have h1 : (∅ : Finset (DiscreteFin 2)) = {⟨0⟩} := congrArg Subtype.val h
    exact Finset.singleton_ne_empty _ h1.symm
  simp [diagGaugeInv, Matrix.diagonal, hne]

theorem isUpCoverSupported_pos :
    IsUpCoverSupported (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) :=
  (bool_sl2_triple 2).1

theorem isUpCoverSupported_neg :
    ¬ IsUpCoverSupported
      (1 : Matrix (LowerIdeal (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop))
        (LowerIdeal (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop)) ℚ) := fun h =>
  idealCovers_neg (h (botLower _) (botLower _) (by simp))

theorem isDownCoverSupported_pos : IsDownCoverSupported (boolPlainD 2) :=
  (bool_sl2_triple 2).2.1

theorem isDownCoverSupported_neg :
    ¬ IsDownCoverSupported
      (1 : Matrix (LowerIdeal (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop))
        (LowerIdeal (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop)) ℚ) := fun h =>
  idealCovers_neg (h (botLower _) (botLower _) (by simp))

theorem isHasseSupported_pos :
    IsHasseSupported (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) :=
  fun I J hne => Or.inr ((bool_sl2_triple 2).1 I J hne)

theorem isHasseSupported_neg :
    ¬ IsHasseSupported
      (1 : Matrix (LowerIdeal (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop))
        (LowerIdeal (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop)) ℚ) := fun h =>
  (h (botLower _) (botLower _) (by simp)).elim idealCovers_neg idealCovers_neg

theorem isCommutatorH_pos :
    IsCommutatorH (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) (boolPlainD 2) :=
  (bool_sl2_triple 2).2.2

theorem isCommutatorH_neg :
    ¬ IsCommutatorH
      (0 : Matrix (LowerIdeal (halfColumnLe 2)) (LowerIdeal (halfColumnLe 2)) ℚ) 0 :=
  halfColumn_no_any_matrix_sl2 (R := ℚ) (by norm_num) le_rfl 0 0

theorem isCoverSl2Triple_pos :
    IsCoverSl2Triple (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) (boolPlainD 2) :=
  bool_sl2_triple 2

theorem isCoverSl2Triple_neg :
    ¬ IsCoverSl2Triple
      (0 : Matrix (LowerIdeal (halfColumnLe 2)) (LowerIdeal (halfColumnLe 2)) ℚ) 0 :=
  fun h => halfColumn_no_any_matrix_sl2 (R := ℚ) (by norm_num) le_rfl 0 0 h.2.2

theorem edgeProd_pos :
    edgeProd (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) (boolPlainD 2)
      (botLower _) (mkBoolIdeal {⟨0⟩}) = 1 :=
  bool_edgeProd_one _ _ idealCovers_pos

theorem edgeProd_neg :
    edgeProd (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) (boolPlainD 2)
      (botLower _) (botLower _) ≠ 1 := by
  simp [edgeProd, plainU, boolPlainD, idealCovers_neg]

theorem cubeIdeal_pos :
    (cubeIdeal (botLower (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop))
      Finset.univ (boolAddable_bot Finset.univ) {⟨0⟩}).1 = {⟨0⟩} := by
  simp [cubeIdeal, botLower]

theorem cubeIdeal_neg :
    (cubeIdeal (botLower (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop))
      Finset.univ (boolAddable_bot Finset.univ) {⟨0⟩}).1 ≠ ∅ := by
  rw [cubeIdeal_pos]
  exact Finset.singleton_ne_empty _

theorem cubeExt_pos :
    cubeExt (plainU (· ≤ · : DiscreteFin 1 → DiscreteFin 1 → Prop) ℚ) (boolPlainD 1)
      (botLower (· ≤ · : DiscreteFin 1 → DiscreteFin 1 → Prop))
      (Finset.univ : Finset (DiscreteFin 1)) (boolAddable_bot (n := 1) Finset.univ) ∅ = 0 :=
  boolCubeExt_zero (n := 1) (C := (Finset.univ : Finset (DiscreteFin 1))) rfl
    (boolAddable_bot (n := 1) Finset.univ) ∅

theorem cubeExt_neg :
    cubeExt (plainU (· ≤ · : DiscreteFin 1 → DiscreteFin 1 → Prop) ℚ) (boolPlainD 1)
      (botLower (· ≤ · : DiscreteFin 1 → DiscreteFin 1 → Prop))
      (Finset.univ : Finset (DiscreteFin 1)) (boolAddable_bot (n := 1) Finset.univ) ∅ ≠ 1 := by
  rw [cubeExt_pos]
  norm_num

theorem cubeBase_pos :
    cubeBase (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) (boolPlainD 2)
      (botLower _) Finset.univ (boolAddable_bot Finset.univ) ⟨0⟩ = 1 := by
  unfold cubeBase
  refine bool_edgeProd_one _ _ ((bool_idealCovers_iff _ _).mpr ⟨⟨0⟩, ?_, ?_⟩)
  · simp [cubeIdeal, botLower]
  · simp [cubeIdeal, botLower]

theorem cubeBase_neg :
    cubeBase (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) (boolPlainD 2)
      (botLower _) Finset.univ (boolAddable_bot Finset.univ) ⟨0⟩ ≠ 0 := by
  rw [cubeBase_pos]
  norm_num

theorem cubeRatio_pos :
    cubeRatio (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) (boolPlainD 2)
      (botLower _) Finset.univ (boolAddable_bot Finset.univ) ⟨0⟩ ⟨1⟩ = 1 := by
  unfold cubeRatio
  have hcov : IdealCovers
      (cubeIdeal (botLower (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop))
        Finset.univ (boolAddable_bot Finset.univ) {⟨1⟩})
      (cubeIdeal (botLower (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop))
        Finset.univ (boolAddable_bot Finset.univ) {⟨0⟩, ⟨1⟩}) := by
    refine (bool_idealCovers_iff _ _).mpr ⟨⟨0⟩, ?_, ?_⟩
    · simp only [cubeIdeal, botLower, Finset.empty_union, Finset.inter_univ, Finset.mem_singleton]
      decide
    · simp [cubeIdeal, botLower]
  rw [bool_edgeProd_one _ _ hcov, cubeBase_pos, div_one]

theorem cubeRatio_neg :
    cubeRatio (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) (boolPlainD 2)
      (botLower _) Finset.univ (boolAddable_bot Finset.univ) ⟨0⟩ ⟨1⟩ ≠ 0 := by
  rw [cubeRatio_pos]
  norm_num

theorem transSet_pos :
    transSet (fun _ : Fin 1 => (⟨0⟩ : DiscreteFin 2)) (fun _ => ⟨1⟩) (fun _ => true) = {⟨0⟩} := by
  ext x
  simp only [transSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, ↓reduceIte]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem transSet_neg :
    transSet (fun _ : Fin 1 => (⟨0⟩ : DiscreteFin 2)) (fun _ => ⟨1⟩) (fun _ => true) ≠ {⟨1⟩} := by
  rw [transSet_pos]
  intro h
  have hmem : (⟨0⟩ : DiscreteFin 2) ∈ ({⟨1⟩} : Finset (DiscreteFin 2)) :=
    h ▸ Finset.mem_singleton_self _
  rw [Finset.mem_singleton] at hmem
  exact absurd hmem (by decide)

theorem transWeight_pos :
    transWeight (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) (boolPlainD 2)
      (botLower _) Finset.univ (boolAddable_bot Finset.univ)
      (fun _ : Fin 1 => (⟨0⟩ : DiscreteFin 2)) (fun _ => ⟨1⟩) (fun _ => true) = 1 := by
  simp [transWeight, cubeRatio_pos]

theorem transWeight_neg :
    transWeight (plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ) (boolPlainD 2)
      (botLower _) Finset.univ (boolAddable_bot Finset.univ)
      (fun _ : Fin 1 => (⟨0⟩ : DiscreteFin 2)) (fun _ => ⟨1⟩) (fun _ => true) ≠ 0 := by
  rw [transWeight_pos]
  norm_num

theorem b3Sign_pos : b3Sign ∅ Finset.univ = -1 := by decide

theorem b3Sign_neg : b3Sign ∅ ∅ ≠ -1 := by decide

theorem gridParity_pos : gridParity 1 0 = 1 := rfl

theorem gridParity_neg : gridParity 1 1 ≠ 1 := by decide

theorem hMin_pos : hMin 3 4 0 0 = 0 := by decide

theorem hMin_neg : hMin 3 4 1 1 ≠ 1 := by decide

theorem hMax_pos : hMax 3 4 0 0 = 0 := by decide

theorem hMax_neg : hMax 3 4 1 1 ≠ 0 := by decide

theorem dTh_pos : dTh 1 1 1 1 = 0 := by decide

theorem dTh_neg : dTh 1 1 1 2 ≠ 0 := by decide

theorem validThurstonHeight_pos : ValidThurstonHeight 3 4 (hMin 3 4) :=
  hMin_valid_thurston le_rfl (by decide) ⟨6, rfl⟩

theorem validThurstonHeight_neg : ¬ ValidThurstonHeight 3 4 (fun _ _ => 0) := fun h => by
  have h01 := h.top_bd 1 (by decide)
  norm_num [gridParity] at h01

theorem isDominoElem_pos :
    IsDominoElem 3 4 (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) := by decide

theorem isDominoElem_neg :
    ¬ IsDominoElem 3 4 (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) := by decide

theorem dominoElem_pos : Fintype.card (DominoElem 3 4) + 2 = 8 :=
  domino3_poset_card (k := 2) le_rfl

theorem dominoElem_neg : Fintype.card (DominoElem 3 4) ≠ 0 := by
  have h : Fintype.card (DominoElem 3 4) + 2 = 8 := dominoElem_pos
  omega

theorem dominoHeight_pos : dominoHeight elem34_00 = -2 := by decide

theorem dominoHeight_neg : dominoHeight elem34_00 ≠ 0 := by decide

theorem dominoLe_pos : dominoLe 3 4 elem34_00 elem34_10 := by decide

theorem dominoLe_neg : ¬ dominoLe 3 4 elem34_10 elem34_00 := by decide

theorem isTransposeIdeal_pos :
    ∃ tI : LowerIdeal (dominoLe 4 3), IsTransposeIdeal (botLower (dominoLe 3 4)) tI := by
  obtain ⟨tI, ⟨htI, _⟩, _⟩ :=
    domino_transpose_exists_unique le_rfl (by decide) ⟨6, rfl⟩ (botLower (dominoLe 3 4))
  exact ⟨tI, htI⟩

theorem isTransposeIdeal_neg :
    ¬ IsTransposeIdeal (botLower (dominoLe 3 4)) (botLower (dominoLe 4 3)) := by
  intro htr
  obtain ⟨tI, ⟨htI, hcard⟩, _⟩ :=
    domino_transpose_exists_unique le_rfl (by decide) ⟨6, rfl⟩ (botLower (dominoLe 3 4))
  have hbot : botLower (dominoLe 4 3) = tI := by
    have h1 := (DominoLefschetz.Bridge.isTransposeIdeal_iff le_rfl (by decide) ⟨6, rfl⟩
      (botLower (dominoLe 3 4)) (botLower (dominoLe 4 3))).mp htr
    have h2 := (DominoLefschetz.Bridge.isTransposeIdeal_iff le_rfl (by decide) ⟨6, rfl⟩
      (botLower (dominoLe 3 4)) tI).mp htI
    exact (DominoLefschetz.Bridge.dominoIdealEquiv 4 3).injective (h1.trans h2.symm)
  rw [← hbot] at hcard
  have hpos : Fintype.card (DominoElem 3 4) + 2 = 8 := dominoElem_pos
  simp [botLower] at hcard
  omega

theorem dipoleX_pos : dipoleX (botLower (dominoLe 3 4)) = 0 := rfl

theorem dipoleX_neg : dipoleX (botLower (dominoLe 3 4)) ≠ 1 := by
  rw [dipoleX_pos]
  decide

theorem dipoleY_pos : dipoleY (botLower (dominoLe 3 4)) = 0 := rfl

theorem dipoleY_neg : dipoleY (botLower (dominoLe 3 4)) ≠ 1 := by
  rw [dipoleY_pos]
  decide

theorem dipoleXBar_pos : dipoleXBar (topLower (dominoLe 3 4)) = 0 := by
  simp [dipoleXBar, topLower]

theorem dipoleXBar_neg : dipoleXBar (topLower (dominoLe 3 4)) ≠ 1 := by
  rw [dipoleXBar_pos]
  decide

theorem dipoleYBar_pos : dipoleYBar (topLower (dominoLe 3 4)) = 0 := by
  simp [dipoleYBar, topLower]

theorem dipoleYBar_neg : dipoleYBar (topLower (dominoLe 3 4)) ≠ 1 := by
  rw [dipoleYBar_pos]
  decide

theorem opUtc_pos : opUtc 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) = 0 := by
  simp [opUtc, IdealCovers, botLower]

theorem opUtc_neg : opUtc 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) ≠ 1 := by
  rw [opUtc_pos]
  decide

theorem opUsd_pos : opUsd 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) = 0 := by
  simp [opUsd, IdealCovers, botLower]

theorem opUsd_neg : opUsd 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) ≠ 1 := by
  rw [opUsd_pos]
  decide

theorem markovLetter_pos : markovLetter 2 = 0 := rfl

theorem markovLetter_neg : markovLetter 0 ≠ 0 := by decide

theorem isValidMarkovWord_pos : IsValidMarkovWord (fun _ : Fin 2 => (2 : Fin 5)) :=
  validMarkovZero2

theorem isValidMarkovWord_neg : ¬ IsValidMarkovWord (fun _ : Fin 2 => (0 : Fin 5)) := fun h => by
  have h0 := h.1 0
  have hlt : markovLetter (0 : Fin 5) = -2 := rfl
  simp only [Fin.val_zero, ↓reduceIte, hlt] at h0
  omega

theorem markovWord_pos : Nonempty (MarkovWord 2) := ⟨markovZero2⟩

theorem markovWord_neg : (markovZero2 : MarkovWord 2) ≠ markovOne2 := fun h => by
  have h0 := congrFun (congrArg Subtype.val h) 0
  exact absurd h0 (by decide)

theorem markovLe_pos : markovLe markovZero2 markovOne2 :=
  fun _ => by simp only [markovZero2, markovOne2, markovLetter]; decide

theorem markovLe_neg : ¬ markovLe markovOne2 markovZero2 := fun h => by
  have h0 := h 0
  simp only [markovOne2, markovZero2, markovLetter] at h0
  exact absurd h0 (by decide)

theorem markovRank_pos : markovRank markovZero2 = 3 := by
  have h2 : markovLetter (2 : Fin 5) = 0 := rfl
  simp only [markovRank, markovZero2, h2, Fin.sum_univ_two]
  decide

theorem markovRank_neg : markovRank markovZero2 ≠ 0 := by
  rw [markovRank_pos]
  decide

theorem ternaryLetter_pos : ternaryLetter 1 = 0 := rfl

theorem ternaryLetter_neg : ternaryLetter 0 ≠ 0 := by decide

theorem isValidTernaryWord_pos :
    IsValidTernaryWord (fun _ : Fin 2 => (1 : Fin 3)) (fun _ => (1 : Fin 3)) :=
  validTernaryZero2

theorem isValidTernaryWord_neg :
    ¬ IsValidTernaryWord (fun _ : Fin 2 => (1 : Fin 3)) (fun _ => (2 : Fin 3)) := fun h => by
  have h0 := (h ⟨⟨0, by decide⟩, by decide⟩).2 (by decide)
  have h1 : ternaryLetter (1 : Fin 3) = 0 := rfl
  simp only [h1] at h0
  omega

theorem ternaryWord_pos : Nonempty (TernaryWord 2) := ⟨ternaryZero2⟩

theorem ternaryWord_neg : (ternaryZero2 : TernaryWord 2) ≠ ternaryTop2 := fun h => by
  have h0 := congrFun (congrArg (fun u : TernaryWord 2 => u.1.1) h) 0
  exact absurd h0 (by decide)

theorem ternaryLe_pos : ternaryLe ternaryZero2 ternaryTop2 :=
  ⟨fun _ => by simp only [ternaryZero2, ternaryTop2, ternaryLetter]; decide,
   fun _ => by simp only [ternaryZero2, ternaryTop2, ternaryLetter]; decide⟩

theorem ternaryLe_neg : ¬ ternaryLe ternaryTop2 ternaryZero2 := fun h => by
  have h0 := h.1 0
  simp only [ternaryTop2, ternaryZero2, ternaryLetter] at h0
  exact absurd h0 (by decide)

theorem ternaryCenteredRank_pos : ternaryCenteredRank ternaryZero2 = 0 := by
  have h1 : ternaryLetter (1 : Fin 3) = 0 := rfl
  simp [ternaryCenteredRank, ternaryZero2, h1]

theorem ternaryCenteredRank_neg : ternaryCenteredRank ternaryZero2 ≠ 1 := by
  rw [ternaryCenteredRank_pos]
  decide

theorem isHalfColumnElem_pos :
    IsHalfColumnElem 2 (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) := by decide

theorem isHalfColumnElem_neg :
    ¬ IsHalfColumnElem 2 (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩) := by decide

theorem halfColumnElem_pos : Fintype.card (HalfColumnElem 2) = 8 :=
  (Fintype.card_congr (DominoLefschetz.Bridge.halfColumnElemEquiv 2)).trans
    (DominoLefschetz.card_halfColumnPoset le_rfl)

theorem halfColumnElem_neg : Fintype.card (HalfColumnElem 2) ≠ 0 := by
  rw [halfColumnElem_pos]
  decide

theorem halfColumnLe_pos : halfColumnLe 2 hcElem00 hcElem10 := by decide

theorem halfColumnLe_neg : ¬ halfColumnLe 2 hcElem10 hcElem00 := by decide

theorem isDomino3Tau_pos :
    IsDomino3Tau (k := 2) (botLower (dominoLe 3 4)) (topLower (dominoLe 3 4)) :=
  fun _ _ _ _ => by simp [botLower, topLower]

theorem isDomino3Tau_neg :
    ¬ IsDomino3Tau (k := 2) (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) := fun h => by
  have hmem := (h elem34_00 elem34_10 rfl rfl).mpr (Finset.notMem_empty _)
  exact Finset.notMem_empty _ hmem

theorem isSymmetricChain_pos :
    IsSymmetricChain (· ≤ · : DiscreteFin 1 → DiscreteFin 1 → Prop) Finset.univ := by
  have hcard1 : Fintype.card (DiscreteFin 1) = 1 :=
    (Fintype.card_congr ⟨DiscreteFin.val, DiscreteFin.mk, fun _ => rfl, fun _ => rfl⟩).trans
      (Fintype.card_fin 1)
  refine ⟨⟨botLower _, Finset.mem_univ _⟩, ?_, 0, 1, by decide, by rw [hcard1], ?_, ?_⟩
  · intro I _ J _
    by_cases hI : (⟨0⟩ : DiscreteFin 1) ∈ I.1
    · right
      intro x _
      have hx0 : x = ⟨0⟩ := by
        rcases x with ⟨v⟩
        exact congrArg DiscreteFin.mk (Subsingleton.elim v 0)
      exact hx0 ▸ hI
    · left
      intro x hx
      have hx0 : x = ⟨0⟩ := by
        rcases x with ⟨v⟩
        exact congrArg DiscreteFin.mk (Subsingleton.elim v 0)
      exact absurd (hx0 ▸ hx) hI
  · intro r _ hr1
    have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with rfl | rfl
    · exact ⟨botLower _, Finset.mem_univ _, rfl⟩
    · exact ⟨topLower _, Finset.mem_univ _, by simp [topLower, hcard1]⟩
  · intro I _
    refine ⟨Nat.zero_le _, ?_⟩
    have hle := (Finset.card_le_card (Finset.subset_univ I.1)).trans_eq Finset.card_univ
    rw [hcard1] at hle
    exact hle

theorem isSymmetricChain_neg :
    ¬ IsSymmetricChain (· ≤ · : DiscreteFin 1 → DiscreteFin 1 → Prop) ∅ := fun h => by
  obtain ⟨I, hI⟩ := h.1
  exact Finset.notMem_empty I hI

theorem isSCD_pos :
    IsSCD (· ≤ · : DiscreteFin 1 → DiscreteFin 1 → Prop) {Finset.univ} := by
  refine ⟨fun C hC => ?_, fun C₁ hC₁ C₂ hC₂ hne => ?_, fun I => ?_⟩
  · rw [Finset.mem_singleton.mp hC]
    exact isSymmetricChain_pos
  · exact absurd ((Finset.mem_singleton.mp hC₁).trans (Finset.mem_singleton.mp hC₂).symm) hne
  · exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ I⟩

theorem isSCD_neg :
    ¬ IsSCD (· ≤ · : DiscreteFin 1 → DiscreteFin 1 → Prop) ∅ := fun h => by
  obtain ⟨C, hC, _⟩ := h.2.2 (botLower _)
  exact Finset.notMem_empty C hC

theorem isTauPairedSCD_pos :
    IsTauPairedSCD (k := 0) {{botLower (dominoLe 3 (2 * 0))}} := by
  have hcard0 : Fintype.card (DominoElem 3 (2 * 0)) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun x => Fin.elim0 x.1.2.1⟩
  have hall0 : ∀ I : LowerIdeal (dominoLe 3 (2 * 0)), I = botLower (dominoLe 3 (2 * 0)) := fun I => by
    apply Subtype.ext
    ext x
    exact Fin.elim0 x.1.2.1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro C hC
    rw [Finset.mem_singleton.mp hC]
    refine ⟨Finset.singleton_nonempty _, ?_, 0, 0, le_rfl, hcard0.symm, ?_, ?_⟩
    · intro I hI J hJ
      rw [Finset.mem_singleton.mp hI, Finset.mem_singleton.mp hJ]
      exact Or.inl Finset.Subset.rfl
    · intro r hr1 hr2
      have hr0 : r = 0 := by omega
      exact ⟨botLower _, Finset.mem_singleton_self _, hr0.symm⟩
    · intro I hI
      rw [Finset.mem_singleton.mp hI]
      exact ⟨le_rfl, le_rfl⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    exact absurd ((Finset.mem_singleton.mp hC₁).trans (Finset.mem_singleton.mp hC₂).symm) hne
  · intro I
    exact ⟨{botLower _}, Finset.mem_singleton_self _, by rw [hall0 I]; exact Finset.mem_singleton_self _⟩
  · intro C hC
    rw [Finset.mem_singleton.mp hC]
    refine ⟨{botLower _}, Finset.mem_singleton_self _, fun I J _ => ?_⟩
    exact (hall0 I).symm ▸ (hall0 J).symm ▸ Iff.rfl

theorem isTauPairedSCD_neg :
    ¬ IsTauPairedSCD (k := 2) ∅ := fun h =>
  domino3_no_tau_paired_SCD le_rfl ⟨∅, h⟩

/-- Singleton lower ideal `{x}` in `B_3 = LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)`. -/
def b3Singleton (x : B3Elem) : LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop) :=
  ⟨{x}, fun _ _ hy h => by rw [h]; exact hy⟩

theorem satisfiesSquareRule_pos : SatisfiesSquareRule (b3SignVal ℚ) :=
  (b3_squareRule_sharpness (R := ℚ) (by norm_num)).2.1

theorem satisfiesSquareRule_neg :
    ¬ SatisfiesSquareRule
        (fun (_I J : LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)) =>
          if J.1 = ({⟨0⟩} : Finset B3Elem) then (2 : ℚ) else 1) := fun hsq => by
  have hadd : ∀ w ∈ ({⟨0⟩, ⟨1⟩} : Finset B3Elem),
      IsAddable (botLower (· ≤ · : B3Elem → B3Elem → Prop)) w :=
    fun w _ => ⟨Finset.notMem_empty w, fun z hz => absurd hz.1.symm hz.2⟩
  have h := hsq (botLower _) ⟨0⟩ ⟨1⟩ hadd (by decide)
  have h0 : (cubeIdeal (botLower (· ≤ · : B3Elem → B3Elem → Prop))
      {⟨0⟩, ⟨1⟩} hadd {⟨0⟩}).1 = {⟨0⟩} := by
    ext z
    simp only [cubeIdeal, botLower, Finset.empty_union, Finset.mem_inter,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h1 : (cubeIdeal (botLower (· ≤ · : B3Elem → B3Elem → Prop))
      {⟨0⟩, ⟨1⟩} hadd {⟨1⟩}).1 ≠ {⟨0⟩} := fun heq => by
    have hmem : (⟨1⟩ : B3Elem) ∈ ({⟨0⟩} : Finset B3Elem) := by
      rw [← heq]; simp [cubeIdeal, botLower]
    exact absurd (Finset.mem_singleton.mp hmem) (by decide)
  have h01 : (cubeIdeal (botLower (· ≤ · : B3Elem → B3Elem → Prop))
      {⟨0⟩, ⟨1⟩} hadd {⟨0⟩, ⟨1⟩}).1 ≠ {⟨0⟩} := fun heq => by
    have hmem : (⟨1⟩ : B3Elem) ∈ ({⟨0⟩} : Finset B3Elem) := by
      rw [← heq]; simp [cubeIdeal, botLower]
    exact absurd (Finset.mem_singleton.mp hmem) (by decide)
  dsimp only at h
  simp only [h0, h1, h01, ↓reduceIte] at h
  norm_num at h

theorem squareRuleParam_pos :
    squareRuleParam (P := B3Elem) (fun _ => (3 : ℚ)) (fun _ _ => 1)
      (botLower _) (b3Singleton ⟨0⟩) = 3 := by
  have hcov : IdealCovers (botLower (· ≤ · : B3Elem → B3Elem → Prop)) (b3Singleton ⟨0⟩) :=
    ⟨Finset.empty_ssubset.mpr (Finset.singleton_nonempty _), by simp [botLower, b3Singleton]⟩
  unfold squareRuleParam
  simp only [hcov, ↓reduceIte]
  simp [botLower, b3Singleton]

theorem squareRuleParam_neg :
    squareRuleParam (P := B3Elem) (fun _ => (3 : ℚ)) (fun _ _ => 1)
      (botLower _) (b3Singleton ⟨0⟩) ≠ 0 := by
  rw [squareRuleParam_pos]
  norm_num

theorem b3Elem_pos : Fintype.card B3Elem = 3 :=
  (Fintype.card_congr ⟨B3Elem.val, B3Elem.mk, fun _ => rfl, fun _ => rfl⟩).trans
    (Fintype.card_fin 3)

theorem b3Elem_neg : (⟨0⟩ : B3Elem) ≠ ⟨1⟩ := by decide

theorem instDecidableEqB3Elem_decEq_pos :
    @decide (B3Elem.mk 0 = B3Elem.mk 0)
      (DominoLefschetz.Statement.instDecidableEqB3Elem.decEq (B3Elem.mk 0) (B3Elem.mk 0)) = true := by
  decide

theorem instDecidableEqB3Elem_decEq_neg :
    @decide (B3Elem.mk 0 = B3Elem.mk 1)
      (DominoLefschetz.Statement.instDecidableEqB3Elem.decEq (B3Elem.mk 0) (B3Elem.mk 1)) ≠ true := by
  decide

theorem b3SignVal_pos :
    b3SignVal ℚ (botLower (· ≤ · : B3Elem → B3Elem → Prop))
      (topLower (· ≤ · : B3Elem → B3Elem → Prop)) = -1 := by
  simp [b3SignVal, topLower]

theorem b3SignVal_neg :
    b3SignVal ℚ (botLower (· ≤ · : B3Elem → B3Elem → Prop))
      (botLower (· ≤ · : B3Elem → B3Elem → Prop)) ≠ -1 := by
  have hne : (botLower (· ≤ · : B3Elem → B3Elem → Prop)).1 ≠ Finset.univ := fun h => by
    have hmem : (⟨0⟩ : B3Elem) ∈ (botLower (· ≤ · : B3Elem → B3Elem → Prop)).1 := by
      rw [h]; exact Finset.mem_univ _
    exact Finset.notMem_empty _ hmem
  unfold b3SignVal
  rw [ite_eq_right hne]
  norm_num

theorem dipoleD_pos :
    dipoleD (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) = 0 := by
  simp [dipoleD, botLower]

theorem dipoleD_neg :
    dipoleD (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) ≠ 1 := by
  rw [dipoleD_pos]
  decide

theorem dipoleDBar_pos :
    dipoleDBar (topLower (dominoLe 3 4)) (topLower (dominoLe 3 4)) = 0 := by
  simp [dipoleDBar, topLower]

theorem dipoleDBar_neg :
    dipoleDBar (topLower (dominoLe 3 4)) (topLower (dominoLe 3 4)) ≠ 1 := by
  rw [dipoleDBar_pos]
  decide

theorem opUdip_pos :
    opUdip 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) = 0 := by
  simp [opUdip, IdealCovers, botLower]

theorem opUdip_neg :
    opUdip 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) ≠ 1 := by
  rw [opUdip_pos]
  decide

theorem opUlin_pos :
    opUlin 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) = 0 := by
  simp [opUlin, IdealCovers, botLower]

theorem opUlin_neg :
    opUlin 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) ≠ 1 := by
  rw [opUlin_pos]
  decide

theorem opUsdx_pos :
    opUsdx 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) = 0 := by
  simp [opUsdx, IdealCovers, botLower]

theorem opUsdx_neg :
    opUsdx 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) ≠ 1 := by
  rw [opUsdx_pos]
  decide

theorem opUsdp_pos :
    opUsdp 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) = 0 := by
  simp [opUsdp, IdealCovers, botLower]

theorem opUsdp_neg :
    opUsdp 3 4 (botLower (dominoLe 3 4)) (botLower (dominoLe 3 4)) ≠ 1 := by
  rw [opUsdp_pos]
  decide

theorem v1Weight_pos : v1Weight 0 = 8 := by decide

theorem v1Weight_neg : v1Weight 9 ≠ 8 := by decide

theorem sl2E1Step_pos : sl2E1Step 1 = 8 := by decide

theorem sl2E1Step_neg : sl2E1Step 9 ≠ 8 := by decide

theorem sl2E1_pos : sl2E1 0 1 = 8 := by decide

theorem sl2E1_neg : sl2E1 8 9 ≠ 8 := by decide

theorem sl2F1_pos : sl2F1 1 0 = 1 := by decide

theorem sl2F1_neg : sl2F1 9 8 ≠ 1 := by decide

theorem sl2H1_pos : sl2H1 0 0 = 8 := by decide

theorem sl2H1_neg : sl2H1 0 1 ≠ 8 := by decide

theorem applyF2_pos : applyF2 (K := ℤ) relHW13 (1, 2) = -3 := by decide

theorem applyF2_neg : applyF2 (K := ℤ) relHW13 (0, 0) ≠ -3 := by decide

theorem iterF2_pos : iterF2 (K := ℤ) 1 relHW13 (1, 2) = -3 := by decide

theorem iterF2_neg : iterF2 (K := ℤ) 0 relHW13 (1, 2) ≠ -3 := by decide

theorem applyE3_pos :
    applyE3 (K := ℤ) (fun p : Fin 12 × Fin 12 × Fin 12 => if p = (1, 0, 0) then 1 else 0)
      (0, 0, 0) = 8 := by decide

theorem applyE3_neg :
    applyE3 (K := ℤ) (fun p : Fin 12 × Fin 12 × Fin 12 => if p = (1, 0, 0) then 1 else 0)
      (0, 0, 0) ≠ 0 := by decide

theorem relHW13_pos : relHW13 (K := ℤ) (0, 2) = 4 := by decide

theorem relHW13_neg : relHW13 (K := ℤ) (0, 0) ≠ 4 := by decide

theorem relHW11_pos : relHW11 (K := ℤ) 1 0 0 (0, 3) = -4 := by decide

theorem relHW11_neg : relHW11 (K := ℤ) 1 0 0 (0, 0) ≠ -4 := by decide

theorem relHW7_pos : relHW7 (K := ℤ) 1 0 0 (0, 5) = -14 := by decide

theorem relHW7_neg : relHW7 (K := ℤ) 1 0 0 (0, 0) ≠ -14 := by decide

theorem relHW5_pos : relHW5 (K := ℤ) 1 0 (0, 6) = 28 := by decide

theorem relHW5_neg : relHW5 (K := ℤ) 1 0 (0, 0) ≠ 28 := by decide

theorem tensorCG_RV_pos :
    tensorCG_RV (K := ℤ) [(0, 0, 5)] relHW13 (0, 2, 0) = 20 := by decide

theorem tensorCG_RV_neg :
    tensorCG_RV (K := ℤ) [(0, 0, 5)] relHW13 (0, 2, 1) ≠ 20 := by decide

theorem tensorCG_VR_pos :
    tensorCG_VR (K := ℤ) [(0, 0, 5)] relHW13 (0, 0, 2) = 20 := by decide

theorem tensorCG_VR_neg :
    tensorCG_VR (K := ℤ) [(0, 0, 5)] relHW13 (1, 0, 2) ≠ 20 := by decide

theorem transferGen11_pos :
    transferGen11 (K := ℤ) 1 0 0 1 0 0 1 0 0 (0, 2, 5) = -396 := by decide

theorem transferGen11_neg :
    transferGen11 (K := ℤ) 1 0 0 1 0 0 1 0 0 (0, 0, 0) ≠ -396 := by decide

theorem cgMult_pos : cgMult 9 3 11 = 1 := by decide

theorem cgMult_neg : cgMult 9 3 12 ≠ 1 := by decide

theorem sl2CharMul_pos :
    sl2CharMul 4 (fun d => if d = 3 then 1 else 0) (fun d => if d = 3 then 1 else 0) 5 = 1 := by
  decide

theorem sl2CharMul_neg :
    sl2CharMul 4 (fun d => if d = 3 then 1 else 0) (fun d => if d = 3 then 1 else 0) 4 ≠ 1 := by
  decide

theorem sl2CharDim_pos : sl2CharDim 10 transferV1 = 12 := by decide

theorem sl2CharDim_neg : sl2CharDim 10 transferV1 ≠ 0 := by decide

theorem transferV1_pos : transferV1 9 = 1 := by decide

theorem transferV1_neg : transferV1 5 ≠ 1 := by decide

theorem transferQ1_pos : transferQ1 1 = -1 := by decide

theorem transferQ1_neg : transferQ1 5 ≠ -1 := by decide

theorem transferQ2_pos : transferQ2 9 = -1 := by decide

theorem transferQ2_neg : transferQ2 9 ≠ 0 := by decide

theorem transferSym2V1_pos : transferSym2V1 9 = 2 := by decide

theorem transferSym2V1_neg : transferSym2V1 15 ≠ 2 := by decide

/-! ### 2b. Section 6b Sanity Tests (Thurston Bijection & Complex Square-Rule Group) -/

def bot2 : LowerIdeal (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) :=
  botLower _

def sing0_2 : LowerIdeal (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) :=
  ⟨{⟨0⟩}, fun _ _ hy hxy => hxy.symm ▸ hy⟩

def sing1_2 : LowerIdeal (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) :=
  ⟨{⟨1⟩}, fun _ _ hy hxy => hxy.symm ▸ hy⟩

def top2 : LowerIdeal (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) :=
  topLower _

def edge0_2 : CoverEdge (DiscreteFin 2) := ⟨(bot2, sing0_2), by decide⟩

def edge1_2 : CoverEdge (DiscreteFin 2) := ⟨(bot2, sing1_2), by decide⟩

def diam_2 : SquareDiamond (DiscreteFin 2) := ⟨(bot2, ⟨0⟩, ⟨1⟩), by decide⟩

def incomp_2 : IncompPair (DiscreteFin 2) := ⟨{⟨0⟩, ⟨1⟩}, by decide⟩

theorem thurstonToIdealSet_pos :
    thurstonToIdealSet 3 4 (hMin 3 4) = ∅ := by
  ext x
  simp only [thurstonToIdealSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  unfold dominoHeight
  omega

theorem thurstonToIdealSet_neg :
    thurstonToIdealSet 3 4 (hMax 3 4) ≠ ∅ := fun h => by
  obtain ⟨x, _⟩ := exists_min_domino34
  have hmem : x ∈ thurstonToIdealSet 3 4 (hMax 3 4) := by
    simp only [thurstonToIdealSet, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold dominoHeight
    have hx := x.2.2.2
    omega
  rw [h] at hmem
  exact Finset.notMem_empty x hmem

theorem idealToThurston_pos :
    idealToThurston 3 4 (botLower (dominoLe 3 4)) 0 0 = 0 := by
  unfold idealToThurston botLower
  rw [Finset.filter_empty, Finset.card_empty]
  decide

theorem idealToThurston_neg :
    idealToThurston 3 4 (botLower (dominoLe 3 4)) 0 1 ≠ 0 := by
  unfold idealToThurston botLower
  rw [Finset.filter_empty, Finset.card_empty]
  decide

theorem extendGridHeight_pos :
    extendGridHeight (m := 3) (n := 4) (fun r c => (r.1 : ℤ) + c.1) 1 2 = 3 := by decide

theorem extendGridHeight_neg :
    extendGridHeight (m := 3) (n := 4) (fun r c => (r.1 : ℤ) + c.1) 5 2 ≠ 7 := by decide

theorem thurstonHeightGrid_pos : Nonempty (ThurstonHeightGrid 3 4) := by
  obtain ⟨_, _, e, _⟩ := thurston_poset_bijection (m := 3) (n := 4) le_rfl (by decide) ⟨6, rfl⟩
  exact ⟨e.symm (botLower (dominoLe 3 4))⟩

theorem thurstonHeightGrid_neg : ¬ Nonempty (ThurstonHeightGrid 1 1) := by
  rintro ⟨⟨h, hh⟩⟩
  have h1 := hh.bot_bd 1 le_rfl
  have h2 := hh.right_bd 1 le_rfl
  rw [h1] at h2
  norm_num [gridParity] at h2

theorem coverEdge_pos : Nonempty (CoverEdge (DiscreteFin 2)) := ⟨edge0_2⟩

theorem coverEdge_neg : (edge0_2 : CoverEdge (DiscreteFin 2)) ≠ edge1_2 := fun h => by
  have h1 := congrArg (fun e : CoverEdge (DiscreteFin 2) => e.1.2.1) h
  exact absurd h1 (by decide)

theorem isSquareDiamond_pos :
    IsSquareDiamond (P := DiscreteFin 2) (bot2, ⟨0⟩, ⟨1⟩) := by decide

theorem isSquareDiamond_neg :
    ¬ IsSquareDiamond (P := DiscreteFin 2) (bot2, ⟨0⟩, ⟨0⟩) := by decide

theorem squareDiamond_pos : Nonempty (SquareDiamond (DiscreteFin 2)) := ⟨diam_2⟩

theorem squareDiamond_neg :
    (diam_2 : SquareDiamond (DiscreteFin 2)) ≠ ⟨(bot2, ⟨1⟩, ⟨0⟩), by decide⟩ := fun h => by
  have h1 := congrArg (fun d : SquareDiamond (DiscreteFin 2) => d.1.2.1) h
  exact absurd h1 (by decide)

theorem isIncompPair_pos :
    IsIncompPair ({⟨0⟩, ⟨1⟩} : Finset (DiscreteFin 2)) := by decide

theorem isIncompPair_neg :
    ¬ IsIncompPair ({⟨0⟩} : Finset (DiscreteFin 2)) := by decide

theorem incompPair_pos : Nonempty (IncompPair (DiscreteFin 2)) := ⟨incomp_2⟩

theorem incompPair_neg : ¬ Nonempty (IncompPair (DiscreteFin 1)) := by
  rintro ⟨⟨s, hcard, _⟩⟩
  have hle : s.card ≤ Fintype.card (DiscreteFin 1) := Finset.card_le_univ s
  have h1 : Fintype.card (DiscreteFin 1) = 1 :=
    (Fintype.card_congr ⟨DiscreteFin.val, DiscreteFin.mk, fun _ => rfl, fun _ => rfl⟩).trans
      (Fintype.card_fin 1)
  omega

theorem squareRuleMatrix_pos :
    squareRuleMatrix (DiscreteFin 2) diam_2 edge0_2 = 1 := by decide

theorem squareRuleMatrix_neg :
    squareRuleMatrix (DiscreteFin 2) diam_2 edge0_2 ≠ 0 := by decide

theorem isSquareRuleSol_pos :
    IsSquareRuleSol (DiscreteFin 2) (fun _ => 1) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem isSquareRuleSol_neg :
    ¬ IsSquareRuleSol (DiscreteFin 2) (fun e => if e = edge0_2 then -1 else 1) := by
  intro h
  let e3 : CoverEdge (DiscreteFin 2) := ⟨(sing0_2, top2), by decide⟩
  let e4 : CoverEdge (DiscreteFin 2) := ⟨(sing1_2, top2), by decide⟩
  have heq := h diam_2 edge0_2 edge1_2 e3 e4
    rfl rfl rfl rfl rfl (by decide) rfl (by decide)
  have h01 : edge1_2 ≠ edge0_2 := fun he => by
    have h1 := congrArg (fun e : CoverEdge (DiscreteFin 2) => e.1.2.1) he
    exact absurd h1 (by decide)
  have h03 : e3 ≠ edge0_2 := fun he => by
    have h1 := congrArg (fun e : CoverEdge (DiscreteFin 2) => e.1.1.1) he
    exact absurd h1 (by decide)
  have h04 : e4 ≠ edge0_2 := fun he => by
    have h1 := congrArg (fun e : CoverEdge (DiscreteFin 2) => e.1.1.1) he
    exact absurd h1 (by decide)
  dsimp only at heq
  rw [ite_eq_left rfl, ite_eq_right h01, ite_eq_right h03, ite_eq_right h04, mul_one, mul_one] at heq
  have hv : (-1 : ℂ) = 1 := by simpa using congrArg Units.val heq
  exact absurd hv (by norm_num)

theorem squareRuleGroup_pos :
    (fun _ => 1) ∈ squareRuleGroup (DiscreteFin 2) :=
  (squareRuleGroup (DiscreteFin 2)).one_mem

theorem squareRuleGroup_neg :
    ¬ ((fun e : CoverEdge (DiscreteFin 2) => if e = edge0_2 then -1 else 1) ∈
      squareRuleGroup (DiscreteFin 2)) :=
  isSquareRuleSol_neg

theorem squareRuleParamUnits_pos :
    squareRuleParamUnits (P := DiscreteFin 2) (fun _ => 1) (fun _ _ => 1) edge0_2 = 1 := by
  unfold squareRuleParamUnits
  simp

theorem squareRuleParamUnits_neg :
    squareRuleParamUnits (P := DiscreteFin 2) (fun _ => -1) (fun _ _ => 1) edge0_2 ≠ 1 := by
  have hsdiff : edge0_2.1.2.1 \ edge0_2.1.1.1 = {⟨0⟩} := by decide
  unfold squareRuleParamUnits
  rw [hsdiff, Finset.prod_singleton]
  simp only [Finset.prod_const_one, mul_one]
  intro h
  have hv : (-1 : ℂ) = 1 := by simpa using congrArg Units.val h
  exact absurd hv (by norm_num)

theorem inSquareRuleTorus_pos :
    InSquareRuleTorus (DiscreteFin 2) (fun _ => 1) :=
  ⟨fun _ => 1, fun _ _ => 1, fun _ _ _ _ => mul_one 1, fun e => by
    unfold squareRuleParamUnits; simp⟩

theorem inSquareRuleTorus_neg :
    ¬ InSquareRuleTorus (DiscreteFin 2) (fun e => if e = edge0_2 then -1 else 1) := fun h => by
  obtain ⟨_, T, _, _, _, hT_iff, hTG, _, _, _⟩ :=
    squareRule_complex_group_decomp (P := DiscreteFin 2)
  exact isSquareRuleSol_neg (hTG ((hT_iff _).mpr h))

/-! ### 2c. Section 6c Sanity Tests (Local Degree-1 Laurent Cone & Abstract Five-Slice Fiber Model `markovFiberSet m p`) -/

theorem isIdealMax_pos :
    IsIdealMax sing0_2 (⟨0⟩ : DiscreteFin 2) := by
  decide

theorem isIdealMax_neg :
    ¬ IsIdealMax bot2 (⟨0⟩ : DiscreteFin 2) := by
  decide

theorem singleRatioExp_pos :
    singleRatioExp (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ⟨0⟩ ⟨1⟩ ⟨0⟩ ⟨1⟩ = 1 := by
  decide

theorem singleRatioExp_neg :
    singleRatioExp (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ⟨0⟩ ⟨1⟩ ⟨0⟩ ⟨1⟩ ≠ -1 := by
  decide

theorem edgeRatioExp_pos :
    edgeRatioExp (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) sing1_2 ⟨0⟩ ⟨0⟩ ⟨1⟩ = 1 := by
  decide

theorem edgeRatioExp_neg :
    edgeRatioExp (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) bot2 ⟨0⟩ ⟨0⟩ ⟨1⟩ ≠ 1 := by
  decide

theorem isLocalLaurentMult_pos :
    IsLocalLaurentMult (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) bot2 (fun _ _ => 0) :=
  Or.inl rfl

theorem isLocalLaurentMult_neg :
    ¬ IsLocalLaurentMult (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) bot2 (fun _ _ => 2) := by
  rintro (h | ⟨x, _, h⟩ | ⟨a, b, _, _, _, _, h⟩)
  · have h0 := congrFun (congrFun h ⟨0⟩) ⟨0⟩
    omega
  · have h0 := congrFun (congrFun h ⟨0⟩) ⟨0⟩
    dsimp only [edgeRatioExp] at h0
    split_ifs at h0 <;> omega
  · have h0 := congrFun (congrFun h ⟨0⟩) ⟨0⟩
    dsimp only [singleRatioExp] at h0
    split_ifs at h0 <;> omega

theorem localLaurentCoeff_pos :
    localLaurentCoeff (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) bot2
      (fun _ _ => 0) (none, fun _ _ => 0) = 2 := by
  unfold localLaurentCoeff
  dsimp only
  rw [ite_eq_left (fun _ _ => rfl)]
  have hcard : Fintype.card (DiscreteFin 2) = 2 :=
    (Fintype.card_congr ⟨DiscreteFin.val, DiscreteFin.mk, fun _ => rfl, fun _ => rfl⟩).trans
      (Fintype.card_fin 2)
  have hzero : bot2.1.card = 0 := rfl
  rw [hcard, hzero]
  norm_num

theorem localLaurentCoeff_neg :
    localLaurentCoeff (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) bot2
      (fun _ _ => 0) (none, fun _ _ => 0) ≠ 0 := by
  rw [localLaurentCoeff_pos]
  decide

theorem localLaurentRowEval_pos :
    localLaurentRowEval (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) (R := ℤ) bot2
      (fun _ _ => 0) (fun _ => 1) = 0 := by
  unfold localLaurentRowEval
  have hmax : Finset.univ.filter (fun x : DiscreteFin 2 => IsIdealMax bot2 x) = ∅ := by
    ext x; simp [IsIdealMax, bot2, botLower]
  have hadd : Finset.univ.filter (fun w : DiscreteFin 2 => IsAddable bot2 w) = Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨Finset.notMem_empty w, fun _ hy => absurd hy.1.symm hy.2⟩
  have hcard : Fintype.card (DiscreteFin 2) = 2 :=
    (Fintype.card_congr ⟨DiscreteFin.val, DiscreteFin.mk, fun _ => rfl, fun _ => rfl⟩).trans
      (Fintype.card_fin 2)
  have hzero : bot2.1.card = 0 := rfl
  rw [hmax, hadd, Finset.sum_empty, Finset.sum_const, Finset.card_univ, hcard, hzero]
  simp only [nsmul_eq_mul, Int.cast_id]
  norm_num

theorem localLaurentRowEval_neg :
    localLaurentRowEval (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) (R := ℤ) bot2
      (fun _ _ => 0) (fun _ => 1) ≠ 1 := by
  rw [localLaurentRowEval_pos]
  decide

theorem isMarkovFiberElem_pos :
    IsMarkovFiberElem 0 0 (0, 0) := by
  decide

theorem isMarkovFiberElem_neg :
    ¬ IsMarkovFiberElem 0 0 (0, 2) := by
  decide

theorem markovFiberSet_pos :
    (0, 0) ∈ markovFiberSet 0 0 := by
  unfold markovFiberSet
  rw [Finset.mem_filter]
  refine ⟨?_, isMarkovFiberElem_pos⟩
  change (0, 0) ∈ Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) ×ˢ Finset.Icc (-2 : ℤ) 2
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  dsimp only
  omega

theorem markovFiberSet_neg :
    ¬ ((0, 2) ∈ markovFiberSet 0 0) := by
  unfold markovFiberSet
  rw [Finset.mem_filter]
  intro h
  exact isMarkovFiberElem_neg h.2

theorem markovFiberLe_pos :
    markovFiberLe (0, -1) (0, 1) :=
  ⟨le_rfl, by omega⟩

theorem markovFiberLe_neg :
    ¬ markovFiberLe (0, 1) (0, -1) := fun h => by
  unfold markovFiberLe at h
  dsimp only at h
  omega

theorem markovFiberRank_pos :
    markovFiberRank (2, -1) = 1 := by
  decide

theorem markovFiberRank_neg :
    markovFiberRank (2, -1) ≠ 0 := by
  decide

theorem markovFiberLevelCard_pos :
    markovFiberLevelCard 4 4 3 = 4 := by
  have h := ((markovFiber_scd_unimodal_iff (m := 4) (p := 4) le_rfl).2.2.2.2 le_rfl).2.2
  norm_num at h
  exact h

theorem markovFiberLevelCard_neg :
    markovFiberLevelCard 4 4 0 ≠ 4 := by
  have h := ((markovFiber_scd_unimodal_iff (m := 4) (p := 4) le_rfl).2.2.2.2 le_rfl).2.1
  omega

theorem isMarkovFiberUnimodal_pos :
    IsMarkovFiberUnimodal 0 0 :=
  ((markovFiber_scd_unimodal_iff (m := 0) (p := 0) le_rfl).2.2.1).mpr (by omega)

theorem isMarkovFiberUnimodal_neg :
    ¬ IsMarkovFiberUnimodal 4 4 := fun h => by
  have hp := ((markovFiber_scd_unimodal_iff (m := 4) (p := 4) le_rfl).2.2.1).mp h
  omega

theorem isMarkovFiberSymChain_pos :
    IsMarkovFiberSymChain 0 0 {(0, -1), (0, 0), (0, 1)} := by
  refine ⟨⟨(0, 0), by simp⟩, ?_, ?_, 1, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    unfold markovFiberSet
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · change x ∈ Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) ×ˢ Finset.Icc (-2 : ℤ) 2
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      rcases hx with rfl | rfl | rfl <;> (dsimp only; omega)
    · rcases hx with rfl | rfl | rfl <;> decide
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      unfold markovFiberLe <;> decide
  · intro s hlo hhi
    have hs : s = -1 ∨ s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl | rfl
    · exact ⟨(0, -1), by simp, by decide⟩
    · exact ⟨(0, 0), by simp, by decide⟩
    · exact ⟨(0, 1), by simp, by decide⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> unfold markovFiberRank <;> decide

theorem isMarkovFiberSymChain_neg :
    ¬ IsMarkovFiberSymChain 0 0 ∅ :=
  fun h => h.1.ne_empty rfl

theorem isMarkovFiberSCD_pos :
    ∃ S, IsMarkovFiberSCD 0 0 S :=
  ((markovFiber_scd_unimodal_iff (m := 0) (p := 0) le_rfl).2.1).mpr (by omega)

theorem isMarkovFiberSCD_neg :
    ¬ IsMarkovFiberSCD 0 0 ∅ := fun h => by
  obtain ⟨C, hC, _⟩ := h.2.2 (0, 0) markovFiberSet_pos
  exact Finset.notMem_empty C hC

/-! ### 2d. Section 6d Sanity Tests (Balanced Chains, Torsion Exponents, Invariant Ideals) -/

theorem validMarkov1 (t : Fin 5) (h1 : 1 ≤ t.1) (h2 : t.1 ≤ 3) :
    IsValidMarkovWord (fun _ : Fin 1 => t) := by
  revert t
  unfold IsValidMarkovWord markovLetter
  decide

def markovOne1 : MarkovWord 1 := ⟨fun _ => 3, validMarkov1 3 (by decide) (by decide)⟩

/-- All three words of length one. -/
def chain1 : Finset (MarkovWord 1) :=
  {⟨fun _ => 1, validMarkov1 1 (by decide) (by decide)⟩,
    ⟨fun _ => 2, validMarkov1 2 (by decide) (by decide)⟩, markovOne1}

theorem markovCentered_pos : markovCentered markovOne2 = 2 := by
  simp [markovCentered, markovOne2, markovLetter]

theorem markovCentered_neg : markovCentered markovOne2 ≠ markovCentered markovZero2 := by
  simp [markovCentered, markovOne2, markovZero2, markovLetter]

theorem markovInit_pos : markovInit markovOne2 = markovOne1 := rfl

theorem markovInit_neg : markovInit markovZero2 ≠ markovOne1 := fun h =>
  absurd (congrFun (congrArg Subtype.val h) 0) (by decide)

theorem markovLast_pos : markovLast markovOne2 = 1 := by
  simp [markovLast, markovOne2, markovLetter]

theorem markovLast_neg : markovLast markovZero2 ≠ 1 := by
  simp [markovLast, markovZero2, markovLetter]

theorem isBalancedChain_pos : IsBalancedChain 1 1 chain1 := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · simp [chain1, markovOne1, markovLe, markovLetter]
  · simp [chain1, markovOne1, markovCentered, markovLetter]
  · intro r h1 h2
    have : r = -1 ∨ r = 0 ∨ r = 1 := by push_cast at h1 h2; omega
    rcases this with rfl | rfl | rfl <;> simp [chain1, markovOne1, markovCentered, markovLetter]
  · simp [chain1, markovOne1, markovCentered, markovLetter, markovLast]

theorem isBalancedChain_neg : ¬ IsBalancedChain 1 0 chain1 := fun h => by
  have h2 := (h.2.2.2.2 markovOne1 (by simp [chain1])).2.1
  simp [markovOne1, markovCentered, markovLetter, markovLast] at h2

theorem inExtensionFiber_pos : InExtensionFiber chain1 markovOne2 := by
  change markovInit markovOne2 ∈ chain1
  rw [markovInit_pos]
  simp [chain1]

theorem inExtensionFiber_neg : ¬ InExtensionFiber (∅ : Finset (MarkovWord 1)) markovOne2 :=
  Finset.notMem_empty _

theorem extensionLevelCard_pos : extensionLevelCard chain1 0 = 3 := by
  rw [ExtensionFiber.levelCard_eq isBalancedChain_pos]
  decide +kernel

theorem extensionLevelCard_neg : extensionLevelCard chain1 2 ≠ extensionLevelCard chain1 0 := by
  rw [ExtensionFiber.levelCard_eq isBalancedChain_pos,
    ExtensionFiber.levelCard_eq isBalancedChain_pos]
  decide +kernel

theorem isExtensionUnimodal_pos : IsExtensionUnimodal chain1 :=
  (balancedChain_extension_classification isBalancedChain_pos).2.2.1.2 (by norm_num)

instance instDecidableIsValidMarkovWord {k : ℕ} (w : Fin k → Fin 5) :
    Decidable (IsValidMarkovWord w) := by
  unfold IsValidMarkovWord
  infer_instance

/-- The two extreme words of length two. -/
def farPair : Finset (MarkovWord 2) :=
  Finset.univ.filter fun w => markovCentered w = -3 ∨ markovCentered w = 3

theorem isExtensionUnimodal_neg : ¬ IsExtensionUnimodal farPair := by
  rintro ⟨s, h1, h2⟩
  have e (s : ℤ) : extensionLevelCard farPair s = (Finset.univ.filter fun v : MarkovWord 3 =>
      markovInit v ∈ farPair ∧ markovCentered v = s).card := by
    unfold extensionLevelCard InExtensionFiber
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a : extensionLevelCard farPair (-3) = 1 := by rw [e]; decide +kernel
  have b : extensionLevelCard farPair 0 = 0 := by rw [e]; decide +kernel
  have c : extensionLevelCard farPair 3 = 1 := by rw [e]; decide +kernel
  rcases le_total 0 s with h | h
  · have := h1 (-3) 0 (by norm_num) h; omega
  · have := h2 0 3 h (by norm_num); omega

theorem isExtensionSymChain_pos : ∃ C, IsExtensionSymChain chain1 C := by
  obtain ⟨S, hS⟩ :=
    (balancedChain_extension_classification isBalancedChain_pos).2.1.2 (by norm_num)
  obtain ⟨C, hC, -⟩ := hS.2.2 markovOne2 inExtensionFiber_pos
  exact ⟨C, hS.1 C hC⟩

theorem isExtensionSymChain_neg : ¬ IsExtensionSymChain chain1 ∅ := fun h =>
  Finset.not_nonempty_empty h.1

theorem isExtensionSCD_pos : ∃ S, IsExtensionSCD chain1 S :=
  (balancedChain_extension_classification isBalancedChain_pos).2.1.2 (by norm_num)

theorem isExtensionSCD_neg : ¬ IsExtensionSCD chain1 ∅ := fun h => by
  obtain ⟨C, hC, -⟩ := h.2.2 markovOne2 inExtensionFiber_pos
  exact Finset.notMem_empty C hC

theorem hasSquareRuleRanks_pos : HasSquareRuleRanks B3Elem 6 5 6 1 :=
  squareRule_torsion_values.1

theorem hasSquareRuleRanks_neg : ¬ HasSquareRuleRanks B3Elem 6 6 6 0 := fun h => by
  have h1 := h.2.1.symm.trans hasSquareRuleRanks_pos.2.1
  omega

theorem dominoOrder_pos (h) (x y : DominoElem 3 4) :
    (dominoOrder 3 4 h).le x y ↔ dominoLe 3 4 x y := Iff.rfl

theorem dominoOrder_neg (h) (x : DominoElem 3 4) : ¬ (dominoOrder 3 4 h).lt x x :=
  fun hx => hx.2 hx.1

theorem hasDominoRanks_pos : HasDominoRanks 3 4 4 4 10 0 :=
  squareRule_torsion_values.2.1

theorem hasDominoRanks_neg : ¬ HasDominoRanks 3 4 4 3 10 1 := by
  rintro ⟨h, h1⟩
  obtain ⟨h', h2⟩ := hasDominoRanks_pos
  have h3 := h1.2.1.symm.trans h2.2.1
  omega

theorem letterDegree_pos : letterDegree (.inl 0 : Fin 12 ⊕ Fin 5) = 1 := rfl

theorem letterDegree_neg : letterDegree (.inr 0 : Fin 12 ⊕ Fin 5) ≠ 1 := by decide

/-- Weights `4, 2, 0, -2, -4` of `[5]`. -/
def wt5 (i : Fin 5) : ℤ := 4 - 2 * (i.1 : ℤ)

/-- Raising matrix of `[5]`. -/
def E5 : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 4, 0, 0, 0; 0, 0, 3, 0, 0; 0, 0, 0, 2, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0]

/-- Lowering matrix of `[5]`. -/
def F5 : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 2, 0, 0, 0; 0, 0, 3, 0, 0; 0, 0, 0, 4, 0]

theorem letterWeight_pos : letterWeight wt5 (.inr 1) = 2 := by decide

theorem letterWeight_neg : letterWeight wt5 (.inl 0) ≠ letterWeight wt5 (.inr 0) := by decide

theorem isSl2WeightModule_pos : IsSl2WeightModule E5 F5 wt5 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E5, F5, wt5] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [E5, wt5]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [F5, wt5]

theorem isSl2WeightModule_neg :
    ¬ IsSl2WeightModule (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 (fun _ => 1) := fun h => by
  have h1 := congrFun (congrFun h.1 0) 0
  simp at h1

/-- The trivial module `[1]`. -/
theorem trivialModule : IsSl2WeightModule (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 (fun _ => 0) :=
  ⟨by ext i j; simp [Matrix.diagonal_apply], fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩

theorem letterMatrix_pos : letterMatrix sl2E1 E5 (.inr 0) (.inr 1) = 4 := by
  simp [letterMatrix, E5]

theorem letterMatrix_neg :
    letterMatrix sl2E1 E5 (.inr 0) (.inr 1) ≠ letterMatrix sl2E1 E5 (.inl 0) (.inr 1) := by
  rw [letterMatrix_pos]
  simp [letterMatrix]

theorem freeDerivation_pos : freeDerivation (1 : Matrix (Fin 1) (Fin 1) ℂ) (FreeAlgebra.ι ℂ 0) =
    FreeAlgebra.ι ℂ 0 := by
  rw [← TransferIdeal.derL_apply, TransferIdeal.derL_ι]
  simp

theorem freeDerivation_neg :
    freeDerivation (1 : Matrix (Fin 1) (Fin 1) ℂ) (FreeAlgebra.ι ℂ 0) ≠ 0 := by
  rw [freeDerivation_pos]
  exact FreeAlgebra.ι_ne_zero _

theorem top_invariant {ι : Type} [Fintype ι] (E F : Matrix ι ι ℂ) :
    IsSl2InvariantIdeal E F (⊤ : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) :=
  ⟨fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩

theorem bot_invariant {ι : Type} [Fintype ι] (E F : Matrix ι ι ℂ) :
    IsSl2InvariantIdeal E F (⊥ : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) := by
  refine ⟨fun a x hx => ?_, fun x hx => ?_⟩ <;> rw [Submodule.mem_bot] at hx <;> subst hx
  · simp
  · rw [← TransferIdeal.derL_apply, ← TransferIdeal.derL_apply]
    simp

theorem isSl2InvariantIdeal_pos :
    IsSl2InvariantIdeal E5 F5 (⊥ : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Fin 5))) :=
  bot_invariant E5 F5

theorem isSl2InvariantIdeal_neg :
    ¬ IsSl2InvariantIdeal E5 F5 (Submodule.span ℂ {(1 : FreeAlgebra ℂ (Fin 12 ⊕ Fin 5))}) :=
  fun h => by
    have h1 := (h.1 (FreeAlgebra.ι ℂ (.inl 0)) 1 (Submodule.mem_span_singleton_self _)).1
    rw [mul_one, Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    rw [← Algebra.algebraMap_eq_smul_one] at hc
    exact FreeAlgebra.ι_ne_algebraMap _ c hc.symm

theorem tensorWeightPiece_pos :
    (FreeAlgebra.ι ℂ (.inl 0) : FreeAlgebra ℂ (Fin 12 ⊕ Fin 5)) ∈ tensorWeightPiece wt5 1 8 :=
  Submodule.subset_span ⟨[.inl 0], by decide, by decide, by simp⟩

theorem tensorWeightPiece_neg :
    (1 : FreeAlgebra ℂ (Fin 12 ⊕ Fin 5)) ∉ tensorWeightPiece wt5 1 8 := fun h => by
  let φ : FreeAlgebra ℂ (Fin 12 ⊕ Fin 5) →ₐ[ℂ] ℂ := FreeAlgebra.lift ℂ fun _ => 0
  have hle : tensorWeightPiece wt5 1 8 ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, -, rfl⟩
    rcases w with _ | ⟨a, w⟩
    · simp at hw
    · simp [φ]
  have h1 : φ 1 = 0 := hle h
  rw [map_one] at h1
  exact one_ne_zero h1

theorem isMinimalExtension_pos :
    IsMinimalExtension (⊥ : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Fin 5))) := by
  intro w q hq h
  rw [Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨u, rfl⟩ := hq
  have h1 : TransferIdeal.lin (Fin 5) (u, w) = TransferIdeal.lin (Fin 5) 0 := by
    rw [map_zero, TransferIdeal.lin_apply, TransferIdeal.t2_apply]
    rw [Submodule.mem_bot, Fintype.sum_prod_type] at h
    exact h
  exact congrArg Prod.snd (TransferIdeal.lin_injective h1)

theorem isMinimalExtension_neg :
    ¬ IsMinimalExtension (⊤ : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Fin 5))) := fun h => by
  have h1 := congrFun (h (fun _ => 1) 0 (Submodule.zero_mem _) trivial) 0
  exact one_ne_zero h1

theorem quotientWeightDim_pos (n : ℕ) (μ : ℤ) :
    quotientWeightDim wt5 (⊤ : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Fin 5))) n μ = 0 := by
  unfold quotientWeightDim
  rw [show (⊤ : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Fin 5))).mkQ = 0 from
    LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 trivial, Submodule.map_zero]
  exact finrank_bot ℂ _

theorem quotientWeightDim_neg :
    quotientWeightDim wt5 (⊥ : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Fin 5))) 2 4 ≠ 0 := by
  have := TransferIdeal.finite_piece wt5 2 TransferIdeal.m2 TransferIdeal.m2_range 4
  unfold quotientWeightDim
  intro h
  have h2 : (FreeAlgebra.ι ℂ (.inr 0) : FreeAlgebra ℂ (Fin 12 ⊕ Fin 5)) ∈
      tensorWeightPiece wt5 2 4 := Submodule.subset_span ⟨[.inr 0], by decide, by decide, by simp⟩
  have h3 := Submodule.mem_map_of_mem (f := (⊥ : Submodule ℂ _).mkQ) h2
  rw [Submodule.finrank_eq_zero.1 h, Submodule.mem_bot, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_bot] at h3
  exact FreeAlgebra.ι_ne_zero _ h3

theorem characterWeightDim_pos : characterWeightDim transferV1 0 = 2 := by decide +kernel

theorem characterWeightDim_neg : characterWeightDim transferV1 8 ≠ characterWeightDim transferV1 0 := by
  decide +kernel

theorem targetSeriesC_pos : targetSeriesC 3 11 = 12 ∧ sl2CharDim 36 (targetSeriesC 3) = 888 := by
  decide +kernel

theorem targetSeriesC_neg : targetSeriesC 2 13 ≠ 1 := by decide +kernel

theorem targetSeriesH_pos : targetSeriesH 3 11 = 12 ∧ sl2CharDim 36 (targetSeriesH 3) = 900 := by
  decide +kernel

theorem targetSeriesH_neg : targetSeriesH 2 1 ≠ targetSeriesC 2 1 := by decide +kernel

theorem matchesThroughThree_pos :
    MatchesThroughThree wt5 (⊤ : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Fin 5))) (fun _ _ => 0) := by
  intro n _ _ μ
  rw [quotientWeightDim_pos]
  simp [characterWeightDim]

theorem matchesThroughThree_neg : ¬ MatchesThroughThree wt5
    (⊥ : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Fin 5))) targetSeriesC :=
  (transfer_five_seven_extension_no_go isSl2WeightModule_pos (by decide) (by decide) _
    isSl2InvariantIdeal_pos isMinimalExtension_pos).1

/-! ## 3. Hypothesis-Satisfiability Witnesses and Binder-Inhabitation Checks for All 58 Binder-Bearing Compared Theorems -/

theorem dominoLe_isPartialOrder_nonvacuous :
    ∃ (_m _n : ℕ), True :=
  ⟨3, 4, trivial⟩

theorem hMin_valid_thurston_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n)), True :=
  ⟨3, 4, le_rfl, by decide, ⟨6, rfl⟩, trivial⟩

theorem hMin_le_valid_thurston_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n))
      (h : ℕ → ℕ → ℤ) (_ : ValidThurstonHeight m n h)
      (r c : ℕ) (_ : r ≤ m) (_ : c ≤ n), True :=
  ⟨3, 4, le_rfl, by decide, ⟨6, rfl⟩, hMin 3 4, validThurstonHeight_pos, 0, 0,
    Nat.zero_le 3, Nat.zero_le 4, trivial⟩

theorem domino_min_opposite_covers_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n))
      (u : DominoElem m n) (_ : IsPosetMin (dominoLe m n) u), True := by
  obtain ⟨u, hu⟩ := exists_min_domino34
  exact ⟨3, 4, le_rfl, by decide, ⟨6, rfl⟩, u, hu, trivial⟩

theorem abstract_diamond_no_cover_L_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop)) (_iNe : Nonempty P)
      (R : Type) (_iR : CommRing R) (_iCZ : CharZero R)
      (_hkill : ∀ u : P, IsPosetMin (· ≤ · : P → P → Prop) u →
        ∃ x y : P, x ≠ y ∧ u < x ∧ u < y ∧
          (∀ z : P, z < x → IsPosetMin (· ≤ · : P → P → Prop) z) ∧
          (∀ z : P, z < y → IsPosetMin (· ≤ · : P → P → Prop) z) ∧
          (∀ z : P, z < x → z < y → z = u) ∧
          (∀ w : P, x < w → y < w → ∃ t : P, t < w ∧ ¬ (t < x ∨ t < y) ∧ t ≠ x ∧ t ≠ y)), True := by
  have hne : Nonempty (DominoLefschetz.DominoPoset 3 4) :=
    DominoLefschetz.DominoPoset.dominoPoset_nonempty le_rfl (by decide) ⟨6, rfl⟩
  refine ⟨DominoLefschetz.DominoPoset 3 4, inferInstance, inferInstance, inferInstance,
    inferInstance, hne, ℚ, inferInstance, inferInstance, ?_, trivial⟩
  intro u hu
  have hmin_iff : ∀ z : DominoLefschetz.DominoPoset 3 4,
      IsPosetMin (· ≤ · : DominoLefschetz.DominoPoset 3 4 → DominoLefschetz.DominoPoset 3 4 → Prop) z ↔
        DominoLefschetz.IsPosetMin z := by
    intro z
    unfold IsPosetMin StrictRel DominoLefschetz.IsPosetMin
    simp only [← lt_iff_le_not_ge]
  obtain ⟨x, y, hxy, hux, huy, _, _, _, hpx, hpy, huniq, hnow⟩ :=
    DominoLefschetz.lemma_A2_min_diamond le_rfl (by decide) ⟨6, rfl⟩ u ((hmin_iff u).mp hu)
  exact ⟨x, y, hxy, hux, huy,
    fun z hz => (hmin_iff z).mpr (hpx z hz),
    fun z hz => (hmin_iff z).mpr (hpy z hz), huniq, hnow⟩

theorem no_cover_L_plainU_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n)), True :=
  hMin_valid_thurston_nonvacuous

theorem no_hasse_L_plainU_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n)), True :=
  hMin_valid_thurston_nonvacuous

theorem weightedU_eq_conj_plainU_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop))
      (R : Type) (_iR : CommRing R) (a : P → Rˣ), True :=
  ⟨DiscreteFin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    ℚ, inferInstance, fun _ => 1, trivial⟩

theorem no_cover_L_weightedU_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n)) (a : DominoElem m n → ℚˣ), True :=
  ⟨3, 4, le_rfl, by decide, ⟨6, rfl⟩, fun _ => 1, trivial⟩

theorem weightedU_pow_ker_iff_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop))
      (R : Type) (_iR : CommRing R) (a : P → Rˣ) (d r : ℕ), True :=
  ⟨DiscreteFin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    ℚ, inferInstance, fun _ => 1, 1, 0, trivial⟩

theorem no_plaquette_HL_4x4_nonvacuous :
    ∃ (R : Type) (_iR : CommRing R) (_iNT : Nontrivial R) (a : DominoElem 4 4 → Rˣ), True :=
  ⟨ℚ, inferInstance, inferInstance, fun _ => 1, trivial⟩

theorem twoS_cube_identity_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop))
      (R : Type) (_iField : Field R) (_iLO : LinearOrder R) (_iSO : IsStrictOrderedRing R)
      (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R)
      (_htriple : IsCoverSl2Triple E F)
      (_hpos : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → 0 < edgeProd E F I J)
      (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (s : ℕ) (a b : Fin s → P)
      (_ha : Function.Injective a) (_hb : Function.Injective b)
      (_hab : ∀ t u : Fin s, a t ≠ b u)
      (_hC : ∀ w ∈ Finset.univ.image a ∪ Finset.univ.image b, IsAddable K₀ w), True := by
  let a : Fin 1 → DiscreteFin 2 := fun _ => ⟨0⟩
  let b : Fin 1 → DiscreteFin 2 := fun _ => ⟨1⟩
  refine ⟨DiscreteFin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    ℚ, inferInstance, inferInstance, inferInstance,
    plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ, boolPlainD 2,
    bool_sl2_triple 2, fun I J hcov => by rw [bool_edgeProd_one I J hcov]; norm_num,
    botLower _, 1, a, b,
    fun t₁ t₂ _ => Subsingleton.elim t₁ t₂,
    fun t₁ t₂ _ => Subsingleton.elim t₁ t₂,
    fun _ _ => by dsimp only [a, b]; decide,
    boolAddable_bot _, trivial⟩

theorem twoS_cube_pos_nogo_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop))
      (R : Type) (_iField : Field R) (_iLO : LinearOrder R) (_iSO : IsStrictOrderedRing R)
      (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R)
      (_htriple : IsCoverSl2Triple E F)
      (_hpos : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → 0 < edgeProd E F I J)
      (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (s : ℕ) (a b : Fin s → P)
      (_ha : Function.Injective a) (_hb : Function.Injective b)
      (_hab : ∀ t u : Fin s, a t ≠ b u)
      (hC : ∀ w ∈ Finset.univ.image a ∪ Finset.univ.image b, IsAddable K₀ w)
      (_hrk : 2 * (K₀.1.card + s) ≤ Fintype.card P)
      (_hge : ∀ T : Fin s → Bool,
        0 ≤ cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T)), True := by
  let a : Fin 1 → DiscreteFin 2 := fun _ => ⟨0⟩
  let b : Fin 1 → DiscreteFin 2 := fun _ => ⟨1⟩
  have hCuniv : Finset.univ.image a ∪ Finset.univ.image b = (Finset.univ : Finset (DiscreteFin 2)) := by
    ext ⟨⟨i, hi⟩⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true, a, b]
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
  refine ⟨DiscreteFin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    ℚ, inferInstance, inferInstance, inferInstance,
    plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ, boolPlainD 2,
    bool_sl2_triple 2, fun I J hcov => by rw [bool_edgeProd_one I J hcov]; norm_num,
    botLower _, 1, a, b,
    fun t₁ t₂ _ => Subsingleton.elim t₁ t₂,
    fun t₁ t₂ _ => Subsingleton.elim t₁ t₂,
    fun _ _ => by dsimp only [a, b]; decide,
    boolAddable_bot _,
    by
      have hcard2 : Fintype.card (DiscreteFin 2) = 2 :=
        (Fintype.card_congr ⟨DiscreteFin.val, DiscreteFin.mk, fun _ => rfl, fun _ => rfl⟩).trans
          (Fintype.card_fin 2)
      rw [hcard2]; simp [botLower],
    fun T => le_of_eq (boolCubeExt_zero hCuniv (boolAddable_bot _) (transSet a b T)).symm,
    trivial⟩

theorem no_pos_cover_sl2_4x4_nonvacuous :
    ∃ (R : Type) (_iField : Field R) (_iLO : LinearOrder R) (_iSO : IsStrictOrderedRing R), True :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, trivial⟩

theorem cube3_squared_cross_ratio_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop))
      (R : Type) (_iR : CommRing R) (_iDom : IsDomain R)
      (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R)
      (_htriple : IsCoverSl2Triple E F)
      (_hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → edgeProd E F I J ≠ 0)
      (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P) (_hC : ∀ w ∈ C, IsAddable K₀ w)
      (x y z : P) (_hxC : x ∈ C) (_hyC : y ∈ C) (_hzC : z ∈ C)
      (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z), True :=
  ⟨DiscreteFin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    ℚ, inferInstance, inferInstance,
    plainU (· ≤ · : DiscreteFin 3 → DiscreteFin 3 → Prop) ℚ, boolPlainD 3,
    bool_sl2_triple 3, fun I J hcov => by rw [bool_edgeProd_one I J hcov]; norm_num,
    botLower _, Finset.univ, boolAddable_bot Finset.univ,
    ⟨0⟩, ⟨1⟩, ⟨2⟩, Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _,
    by decide, by decide, by decide, trivial⟩

theorem domino3_antichain_card_le_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (A : Finset (DominoElem 3 (2 * k)))
      (_ : ∀ x ∈ A, ∀ y ∈ A, dominoLe 3 (2 * k) x y → x = y), True := by
  obtain ⟨A, _, hanti⟩ := domino3_exists_antichain_card_k (k := 2) le_rfl
  exact ⟨2, le_rfl, A, hanti, trivial⟩

theorem domino3_exists_antichain_card_k_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem domino3x6_no_four_cube_nonvacuous :
    ∃ (K₀ : LowerIdeal (dominoLe 3 6)) (C : Finset (DominoElem 3 6))
      (_ : ∀ x ∈ C, IsAddable K₀ x), True :=
  ⟨botLower (dominoLe 3 6), ∅, fun _ hx => absurd hx (Finset.notMem_empty _), trivial⟩

theorem domino_transpose_exists_unique_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n)) (I : LowerIdeal (dominoLe m n)), True :=
  ⟨3, 4, le_rfl, by decide, ⟨6, rfl⟩, botLower (dominoLe 3 4), trivial⟩

theorem even_square_rank_symmetric_nonvacuous :
    ∃ (m : ℕ) (_ : 3 ≤ m) (_ : Even m) (r s : ℕ)
      (_ : r + s = Fintype.card (DominoElem m m)), True :=
  ⟨4, by decide, ⟨2, rfl⟩, 0, Fintype.card (DominoElem 4 4), zero_add _, trivial⟩

theorem opUtc_transpose_covariant_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n))
      (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m))
      (_ : IsTransposeIdeal I tI) (_ : IsTransposeIdeal J tJ), True := by
  obtain ⟨tI, htI⟩ := isTransposeIdeal_pos
  exact ⟨3, 4, le_rfl, by decide, ⟨6, rfl⟩,
    botLower (dominoLe 3 4), botLower (dominoLe 3 4), tI, tI, htI, htI, trivial⟩

theorem opUsd_transpose_discrepancy_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n))
      (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m))
      (_ : IsTransposeIdeal I tI) (_ : IsTransposeIdeal J tJ)
      (x : DominoElem m n) (_ : x ∉ I.1) (_ : J.1 = insert x I.1), True := by
  obtain ⟨I, J, tI, tJ, ⟨hssub, hcard⟩, htI, htJ, _⟩ := opUsd_not_transpose_covariant_3x4
  have hdiff : (J.1 \ I.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset hssub.subset]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
  have hxmem : x ∈ J.1 \ I.1 := by rw [hx]; exact Finset.mem_singleton_self x
  obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hxmem
  have hJeq : J.1 = insert x I.1 := by
    ext z
    simp only [Finset.mem_insert]
    constructor
    · intro hzJ
      by_cases hzI : z ∈ I.1
      · exact Or.inr hzI
      · left
        have h1 : z ∈ J.1 \ I.1 := Finset.mem_sdiff.mpr ⟨hzJ, hzI⟩
        rw [hx, Finset.mem_singleton] at h1
        exact h1
    · rintro (rfl | hzI)
      · exact hxJ
      · exact hssub.subset hzI
  exact ⟨3, 4, le_rfl, by decide, ⟨6, rfl⟩, I, J, tI, tJ, htI, htJ, x, hxI, hJeq, trivial⟩

theorem domino3_poset_card_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem domino3_orderIso_markovWords_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem domino3_orderIso_ternaryWords_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem domino3_rank_symmetric_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (r s : ℕ) (_ : r + s + 2 = 4 * k), True :=
  ⟨2, le_rfl, 3, 3, by decide, trivial⟩

theorem domino3_card_recurrence_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem domino3_rankPoly_recurrence_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem domino3_rank_unimodal_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem halfColumn_rankPoly_defect_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem halfColumn_level_defect_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (r s : ℕ) (_ : r + s = 4 * k), True :=
  ⟨2, le_rfl, 4, 4, by decide, trivial⟩

theorem halfColumn_cartanH_trace_eq_two_nonvacuous :
    ∃ (R : Type) (_iR : CommRing R) (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨ℚ, inferInstance, 2, le_rfl, trivial⟩

theorem halfColumn_no_any_matrix_sl2_nonvacuous :
    ∃ (R : Type) (_iR : CommRing R) (_ : (2 : R) ≠ 0) (k : ℕ) (_ : 2 ≤ k)
      (E F : Matrix (LowerIdeal (halfColumnLe k)) (LowerIdeal (halfColumnLe k)) R), True :=
  ⟨ℚ, inferInstance, by norm_num, 2, le_rfl, 0, 0, trivial⟩

theorem halfColumn_no_symmetric_chain_decomp_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem domino3_no_tau_paired_SCD_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem even_rect_rank1_asymmetry_nonvacuous :
    ∃ (a b : ℕ) (_ : 2 ≤ a) (_ : a < b), True :=
  ⟨2, 3, le_rfl, by decide, trivial⟩

theorem even_rect_no_sl2_triple_nonvacuous :
    ∃ (K : Type) (_iField : Field K) (_iCZ : CharZero K)
      (a b : ℕ) (_ : 2 ≤ a) (_ : a < b), True :=
  ⟨ℚ, inferInstance, inferInstance, 2, 3, le_rfl, by decide, trivial⟩

theorem squareRule_cube3_squared_cross_ratio_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop))
      (R : Type) (_iR : CommRing R) (_iDom : IsDomain R)
      (π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R)
      (_hsq : SatisfiesSquareRule π)
      (_hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → π I J ≠ 0)
      (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P) (_hC : ∀ w ∈ C, IsAddable K₀ w)
      (x y z : P) (_hxC : x ∈ C) (_hyC : y ∈ C) (_hzC : z ∈ C)
      (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z), True :=
  ⟨B3Elem, inferInstance, inferInstance, inferInstance, inferInstance,
    ℚ, inferInstance, inferInstance,
    b3SignVal ℚ,
    (b3_squareRule_sharpness (R := ℚ) (by norm_num)).2.1,
    (b3_squareRule_sharpness (R := ℚ) (by norm_num)).1,
    botLower _, Finset.univ,
    fun w _ => ⟨Finset.notMem_empty w, fun z hz => absurd hz.1.symm hz.2⟩,
    ⟨0⟩, ⟨1⟩, ⟨2⟩, Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _,
    by decide, by decide, by decide, trivial⟩

theorem b3_squareRule_sharpness_nonvacuous :
    ∃ (R : Type) (_iR : CommRing R) (_iDom : IsDomain R) (_h2 : (-1 : R) ≠ 1), True :=
  ⟨ℚ, inferInstance, inferInstance, by norm_num, trivial⟩

theorem squareRuleParam_spec_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop))
      (R : Type) (_iR : CommRing R) (_iDom : IsDomain R), True :=
  ⟨B3Elem, inferInstance, inferInstance, inferInstance, inferInstance,
    ℚ, inferInstance, inferInstance, trivial⟩

theorem squareRule_sq_factors_through_phi_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop))
      (R : Type) (_iField : Field R)
      (π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R)
      (_hsq : SatisfiesSquareRule π)
      (_hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → π I J ≠ 0), True :=
  ⟨B3Elem, inferInstance, inferInstance, inferInstance, inferInstance,
    ℚ, inferInstance, b3SignVal ℚ,
    (b3_squareRule_sharpness (R := ℚ) (by norm_num)).2.1,
    (b3_squareRule_sharpness (R := ℚ) (by norm_num)).1, trivial⟩

theorem squareRule_pos_factors_through_phi_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop))
      (R : Type) (_iField : Field R) (_iLO : LinearOrder R) (_iSO : IsStrictOrderedRing R)
      (π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R)
      (_hsq : SatisfiesSquareRule π)
      (_hpos : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → 0 < π I J), True :=
  ⟨B3Elem, inferInstance, inferInstance, inferInstance, inferInstance,
    ℚ, inferInstance, inferInstance, inferInstance,
    fun _ _ => (1 : ℚ), fun _ _ _ _ _ => rfl, fun _ _ _ => zero_lt_one, trivial⟩

theorem coverSl2_edgeProd_factors_through_phi_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop))
      (R : Type) (_iField : Field R)
      (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R)
      (_htriple : IsCoverSl2Triple E F)
      (_hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → edgeProd E F I J ≠ 0),
      True :=
  ⟨DiscreteFin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    ℚ, inferInstance,
    plainU (· ≤ · : DiscreteFin 2 → DiscreteFin 2 → Prop) ℚ, boolPlainD 2,
    bool_sl2_triple 2, fun I J hcov => by rw [bool_edgeProd_one I J hcov]; norm_num, trivial⟩

theorem dipole_transpose_swap_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n))
      (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m))
      (_ : IsTransposeIdeal I tI) (_ : IsTransposeIdeal J tJ), True := by
  obtain ⟨tI, htI⟩ := isTransposeIdeal_pos
  exact ⟨3, 4, le_rfl, by decide, ⟨6, rfl⟩,
    botLower (dominoLe 3 4), botLower (dominoLe 3 4), tI, tI, htI, htI, trivial⟩

theorem opUlin_coboundary_identity_nonvacuous :
    ∃ (_m _n : ℕ), True :=
  ⟨3, 4, trivial⟩

theorem opUsdx_opUsdp_transpose_covariant_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n)), True :=
  ⟨3, 4, le_rfl, by decide, ⟨6, rfl⟩, trivial⟩

theorem transfer_M5_generators_linearIndependent_nonvacuous :
    ∃ (K : Type) (_iR : CommRing K) (_iDom : IsDomain K) (_iCZ : CharZero K)
      (a0 a1 a2 b0 b1 b2 c0 c1 : K)
      (_ha : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0)
      (_hb : b0 ≠ 0 ∨ b1 ≠ 0 ∨ b2 ≠ 0)
      (_hc : c0 ≠ 0 ∨ c1 ≠ 0)
      (w : Fin 12 → K)
      (_hlin : ∀ p : Fin 12 × Fin 12 × Fin 12,
        ∑ g : Fin 12, w g * transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g p = 0)
      (_g : Fin 12), True :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance,
    1, 0, 0, 1, 0, 0, 1, 0,
    Or.inl one_ne_zero, Or.inl one_ne_zero, Or.inl one_ne_zero,
    fun _ => 0, fun _ => by simp, (0 : Fin 12), trivial⟩

theorem thurston_poset_bijection_nonvacuous :
    ∃ (m n : ℕ) (_ : 3 ≤ m) (_ : 3 ≤ n) (_ : Even (m * n)), True :=
  ⟨3, 4, le_rfl, by decide, ⟨6, rfl⟩, trivial⟩

theorem squareRule_complex_group_decomp_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop)), True :=
  ⟨DiscreteFin 2, inferInstance, inferInstance, inferInstance, inferInstance, trivial⟩

theorem markovFiber_scd_unimodal_iff_nonvacuous :
    ∃ (m p : ℕ) (_hpm : p ≤ m), True :=
  ⟨4, 4, le_rfl, trivial⟩

theorem balancedChain_extension_orderIso_nonvacuous :
    ∃ (n m p : ℕ) (B : Finset (MarkovWord (n + 1))) (_hB : IsBalancedChain m p B), True :=
  ⟨0, 1, 1, chain1, isBalancedChain_pos, trivial⟩

theorem balancedChain_extension_classification_nonvacuous :
    ∃ (n m p : ℕ) (B : Finset (MarkovWord (n + 1))) (_hB : IsBalancedChain m p B), True :=
  ⟨0, 1, 1, chain1, isBalancedChain_pos, trivial⟩

theorem transfer_no_invariant_ideal_nonvacuous :
    ∃ (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Empty)))
      (_hI : IsSl2InvariantIdeal (0 : Matrix Empty Empty ℂ) 0 I), True :=
  ⟨⊥, bot_invariant 0 0, trivial⟩

theorem transfer_low_weight_extension_no_go_nonvacuous :
    ∃ (ι : Type) (_iF : Fintype ι) (_iD : DecidableEq ι) (E F : Matrix ι ι ℂ) (wt : ι → ℤ)
      (_hW : IsSl2WeightModule E F wt) (_hlow : ∀ x, wt x ≤ 1)
      (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (_hI : IsSl2InvariantIdeal E F I), True :=
  ⟨Fin 1, inferInstance, inferInstance, 0, 0, fun _ => 0, trivialModule, fun _ => zero_le_one,
    ⊥, bot_invariant 0 0, trivial⟩

theorem transfer_small_extension_no_go_nonvacuous :
    ∃ (ι : Type) (_iF : Fintype ι) (_iD : DecidableEq ι) (E F : Matrix ι ι ℂ) (wt : ι → ℤ)
      (_hW : IsSl2WeightModule E F wt) (_hcard : Fintype.card ι ≤ 3) (_h2 : ∀ x, wt x ≠ 2)
      (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (_hI : IsSl2InvariantIdeal E F I), True :=
  ⟨Fin 1, inferInstance, inferInstance, 0, 0, fun _ => 0, trivialModule, by decide,
    fun _ => by norm_num, ⊥, bot_invariant 0 0, trivial⟩

theorem transfer_five_seven_extension_no_go_nonvacuous :
    ∃ (ι : Type) (_iF : Fintype ι) (_iD : DecidableEq ι) (E F : Matrix ι ι ℂ) (wt : ι → ℤ)
      (_hW : IsSl2WeightModule E F wt) (_h6 : ∀ x, wt x ≤ 6)
      (_h24 : (Finset.univ.filter fun x => wt x = 2).card =
        (Finset.univ.filter fun x => wt x = 4).card)
      (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (_hI : IsSl2InvariantIdeal E F I)
      (_hmin : IsMinimalExtension I), True :=
  ⟨Fin 5, inferInstance, inferInstance, E5, F5, wt5, isSl2WeightModule_pos, by decide, by decide,
    ⊥, isSl2InvariantIdeal_pos, isMinimalExtension_pos, trivial⟩

theorem transfer_commutative_extension_bound_nonvacuous :
    ∃ (ι : Type) (_iF : Fintype ι) (_iD : DecidableEq ι) (E F : Matrix ι ι ℂ) (wt : ι → ℤ)
      (_hW : IsSl2WeightModule E F wt) (_hcard : Fintype.card ι < 48)
      (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (_hI : IsSl2InvariantIdeal E F I)
      (_hcomm : ∀ a b : FreeAlgebra ℂ (Fin 12 ⊕ ι), a * b - b * a ∈ I), True :=
  ⟨Fin 5, inferInstance, inferInstance, E5, F5, wt5, isSl2WeightModule_pos, by decide,
    ⊤, top_invariant E5 F5, fun _ _ => trivial, trivial⟩

theorem squareRule_torsion_formula_nonvacuous :
    ∃ (P : Type) (_iPO : PartialOrder P) (_iF : Fintype P) (_iD : DecidableEq P)
      (_iDR : DecidableRel (· ≤ · : P → P → Prop)), True :=
  ⟨B3Elem, inferInstance, inferInstance, inferInstance, inferInstance, trivial⟩

end DominoLefschetz.Statement.Sanity
