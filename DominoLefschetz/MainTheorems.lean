/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.Statements
public import DominoLefschetz.Defs
public import DominoLefschetz.TheoremA
public import DominoLefschetz.TheoremD
public import DominoLefschetz.MarkovWords
public import DominoLefschetz.BeyondBaseline
public import DominoLefschetz.AlgebraicGlue
public import DominoLefschetz.ThurstonBijection
public import DominoLefschetz.SquareRuleGroup
public import DominoLefschetz.LocalLaurent
public import DominoLefschetz.FiberSCD

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

set_option autoImplicit false

/-!
# Main Theorems in the Statement Layer (`DominoLefschetz.Statement`)

Bridges the pure term-mode statement definitions of `DominoLefschetz.Statements`
(`Challenge.lean`) to the audited `DominoLefschetz` proof library and proves the 59
compared theorems of its sections 1–6c under the exact same names and types as `Challenge.lean`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.Bridge

open Finset

/-! ## 1. Matrix Conjugation by Index Bijection -/

/-- Reindex a square matrix along an index equivalence `e : α ≃ β`. -/
def conjMat {α β R : Type} (e : α ≃ β) (M : Matrix α α R) : Matrix β β R :=
  fun i j => M (e.symm i) (e.symm j)

theorem conjMat_apply {α β R : Type} (e : α ≃ β) (M : Matrix α α R) (i j : β) :
    conjMat e M i j = M (e.symm i) (e.symm j) := rfl

theorem conjMat_symm_conjMat {α β R : Type} (e : α ≃ β) (M : Matrix α α R) :
    conjMat e.symm (conjMat e M) = M := by
  ext i j
  simp [conjMat]

theorem conjMat_one {α β R : Type} [DecidableEq α] [DecidableEq β] [Zero R] [One R]
    (e : α ≃ β) :
    conjMat e (1 : Matrix α α R) = (1 : Matrix β β R) := by
  ext i j
  simp [conjMat, Matrix.one_apply, e.symm.apply_eq_iff_eq]

theorem conjMat_mul {α β R : Type} [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (e : α ≃ β) (A B : Matrix α α R) :
    conjMat e (A * B) = conjMat e A * conjMat e B := by
  ext i j
  simp only [conjMat, Matrix.mul_apply]
  exact Fintype.sum_equiv e (fun k => A (e.symm i) k * B k (e.symm j))
    (fun k => A (e.symm i) (e.symm k) * B (e.symm k) (e.symm j))
    (fun k => by rw [e.symm_apply_apply])

theorem conjMat_pow {α β R : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Semiring R] (e : α ≃ β) (A : Matrix α α R) (d : ℕ) :
    conjMat e (A ^ d) = (conjMat e A) ^ d := by
  induction d with
  | zero => simp [conjMat_one]
  | succ d ih => rw [pow_succ, pow_succ, conjMat_mul, ih]

theorem conjMat_sub {α β R : Type} [Sub R] (e : α ≃ β) (A B : Matrix α α R) :
    conjMat e (A - B) = conjMat e A - conjMat e B := rfl

theorem conjMat_mulVec {α β R : Type} [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (e : α ≃ β) (A : Matrix α α R) (v : α → R) (i : β) :
    (conjMat e A).mulVec (fun j => v (e.symm j)) i = (A.mulVec v) (e.symm i) := by
  simp only [Matrix.mulVec, dotProduct, conjMat]
  exact (Fintype.sum_equiv e (fun k => A (e.symm i) k * v k)
    (fun k => A (e.symm i) (e.symm k) * v (e.symm k))
    (fun k => by rw [e.symm_apply_apply])).symm

theorem conjMat_trace {α β R : Type} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ≃ β) (A : Matrix α α R) :
    Matrix.trace (conjMat e A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, conjMat]
  exact (Fintype.sum_equiv e (fun k => A k k) (fun k => A (e.symm k) (e.symm k))
    (fun k => by rw [e.symm_apply_apply])).symm

theorem conjMat_smul {α β R : Type} [Ring R] (e : α ≃ β) (c : R) (A : Matrix α α R) :
    conjMat e (c • A) = c • conjMat e A := rfl

/-! ## 2. Abstract Poset Order-Ideal Equivalence -/

/-- Canonical equivalence `Statement.LowerIdeal (· ≤ ·) ≃ OrderIdeal P` for any partial order `P`. -/
def abstractIdealEquiv (P : Type) [PartialOrder P] :
    Statement.LowerIdeal (· ≤ · : P → P → Prop) ≃ OrderIdeal P where
  toFun I := ⟨I.1, fun _ _ hy hxy => I.2 _ _ hy hxy⟩
  invFun I := ⟨I.carrier, fun _ _ hy hxy => I.isLower hy hxy⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem abstractIdealEquiv_covers {P : Type} [PartialOrder P] [DecidableEq P]
    (I J : Statement.LowerIdeal (· ≤ · : P → P → Prop)) :
    Statement.IdealCovers I J ↔
      OrderIdeal.Covers (abstractIdealEquiv P I) (abstractIdealEquiv P J) :=
  Iff.rfl

theorem abstractIdealEquiv_addable {P : Type} [PartialOrder P]
    (I : Statement.LowerIdeal (· ≤ · : P → P → Prop)) (x : P) :
    Statement.IsAddable I x ↔ (abstractIdealEquiv P I).addable x := by
  unfold Statement.IsAddable Statement.StrictRel OrderIdeal.addable
  constructor
  · rintro ⟨hx, hlt⟩
    exact ⟨hx, fun y hy => hlt y (lt_iff_le_not_ge.mp hy)⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨hx, fun y hy => hlt y (lt_iff_le_not_ge.mpr hy)⟩

theorem abstractIdealEquiv_plainU {P : Type} [PartialOrder P] [DecidableEq P]
    (R : Type) [Zero R] [One R] :
    conjMat (abstractIdealEquiv P) (Statement.plainU (· ≤ · : P → P → Prop) R) =
      DominoLefschetz.plainU P R := by
  ext I J
  simp only [conjMat, Statement.plainU, DominoLefschetz.plainU]
  by_cases h : OrderIdeal.Covers J I
  · have h' : Statement.IdealCovers ((abstractIdealEquiv P).symm J) ((abstractIdealEquiv P).symm I) :=
      h
    simp [h, h']
  · have h' : ¬ Statement.IdealCovers ((abstractIdealEquiv P).symm J) ((abstractIdealEquiv P).symm I) :=
      h
    simp [h, h']

theorem abstractIdealEquiv_cartanH {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (R : Type) [Ring R] :
    conjMat (abstractIdealEquiv P) (Statement.cartanH (· ≤ · : P → P → Prop) R) =
      DominoLefschetz.cartanH P R := by
  ext I J
  simp only [conjMat, Statement.cartanH, DominoLefschetz.cartanH]
  by_cases h : I = J
  · subst h
    simp [abstractIdealEquiv]
  · have h' : (abstractIdealEquiv P).symm I ≠ (abstractIdealEquiv P).symm J :=
      fun heq => h ((abstractIdealEquiv P).symm.injective heq)
    simp [h, h']

theorem abstractIdealEquiv_weightedU {P : Type} [PartialOrder P] [DecidableEq P]
    {R : Type} [CommRing R] (a : P → Rˣ) :
    conjMat (abstractIdealEquiv P) (Statement.weightedU (· ≤ · : P → P → Prop) a) =
      DominoLefschetz.weightedU a := by
  ext I J
  simp only [conjMat, Statement.weightedU, DominoLefschetz.weightedU]
  by_cases h : OrderIdeal.Covers J I
  · have h' : Statement.IdealCovers ((abstractIdealEquiv P).symm J) ((abstractIdealEquiv P).symm I) :=
      h
    simp only [h, h', ↓reduceIte]
    rfl
  · have h' : ¬ Statement.IdealCovers ((abstractIdealEquiv P).symm J) ((abstractIdealEquiv P).symm I) :=
      h
    simp [h, h']

theorem abstractIdealEquiv_diagGauge {P : Type} [PartialOrder P] [DecidableEq P]
    {R : Type} [CommRing R] (a : P → Rˣ) :
    conjMat (abstractIdealEquiv P) (Statement.diagGauge (· ≤ · : P → P → Prop) a) =
      DominoLefschetz.diagGauge a := by
  ext I J
  simp only [conjMat, Statement.diagGauge, DominoLefschetz.diagGauge, Matrix.diagonal]
  by_cases h : I = J
  · subst h
    simp [abstractIdealEquiv]
  · have h' : (abstractIdealEquiv P).symm I ≠ (abstractIdealEquiv P).symm J :=
      fun heq => h ((abstractIdealEquiv P).symm.injective heq)
    simp [h, h']

theorem abstractIdealEquiv_diagGaugeInv {P : Type} [PartialOrder P] [DecidableEq P]
    {R : Type} [CommRing R] (a : P → Rˣ) :
    conjMat (abstractIdealEquiv P) (Statement.diagGaugeInv (· ≤ · : P → P → Prop) a) =
      DominoLefschetz.diagGaugeInv a := by
  ext I J
  simp only [conjMat, Statement.diagGaugeInv, DominoLefschetz.diagGaugeInv, Matrix.diagonal]
  by_cases h : I = J
  · subst h
    simp [abstractIdealEquiv]
  · have h' : (abstractIdealEquiv P).symm I ≠ (abstractIdealEquiv P).symm J :=
      fun heq => h ((abstractIdealEquiv P).symm.injective heq)
    simp [h, h']

theorem abstractIdealEquiv_cubeIdeal {P : Type} [PartialOrder P] [DecidableEq P]
    (K₀ : Statement.LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P)
    (hC : ∀ x ∈ C, Statement.IsAddable K₀ x) (S : Finset P) :
    abstractIdealEquiv P (Statement.cubeIdeal K₀ C hC S) =
      DominoLefschetz.cubeIdeal (abstractIdealEquiv P K₀) C
        (fun x hx => (abstractIdealEquiv_addable K₀ x).mp (hC x hx)) S :=
  rfl

theorem abstractIdealEquiv_cubeExt {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R]
    (E F : Matrix (Statement.LowerIdeal (· ≤ · : P → P → Prop))
      (Statement.LowerIdeal (· ≤ · : P → P → Prop)) R)
    (K₀ : Statement.LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P)
    (hC : ∀ x ∈ C, Statement.IsAddable K₀ x) (S : Finset P) :
    Statement.cubeExt E F K₀ C hC S =
      DominoLefschetz.cubeExt (conjMat (abstractIdealEquiv P) E) (conjMat (abstractIdealEquiv P) F)
        (abstractIdealEquiv P K₀) C
        (fun x hx => (abstractIdealEquiv_addable K₀ x).mp (hC x hx)) S := by
  dsimp only [Statement.cubeExt, DominoLefschetz.cubeExt]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_bij (fun M _ => abstractIdealEquiv P M) ?_ ?_ ?_ ?_
    · intro M hM
      simp only [mem_filter, mem_univ, true_and] at hM ⊢
      refine ⟨(abstractIdealEquiv_covers _ _).mp hM.1, fun x hx heq => hM.2 x hx ?_⟩
      exact (abstractIdealEquiv P).injective (heq.trans (abstractIdealEquiv_cubeIdeal K₀ C hC _).symm)
    · intro M₁ _ M₂ _ h; exact (abstractIdealEquiv P).injective h
    · intro M hM
      simp only [mem_filter, mem_univ, true_and] at hM
      refine ⟨(abstractIdealEquiv P).symm M, ?_, (abstractIdealEquiv P).apply_symm_apply M⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨(abstractIdealEquiv_covers _ _).mpr hM.1, fun x hx heq => hM.2 x hx ?_⟩
      have h1 := congrArg (abstractIdealEquiv P) heq
      simpa [abstractIdealEquiv_cubeIdeal] using h1
    · intro M _; rfl
  · refine Finset.sum_bij (fun N _ => abstractIdealEquiv P N) ?_ ?_ ?_ ?_
    · intro N hN
      simp only [mem_filter, mem_univ, true_and] at hN ⊢
      refine ⟨(abstractIdealEquiv_covers _ _).mp hN.1, fun x hx heq => hN.2 x hx ?_⟩
      exact (abstractIdealEquiv P).injective (heq.trans (abstractIdealEquiv_cubeIdeal K₀ C hC _).symm)
    · intro N₁ _ N₂ _ h; exact (abstractIdealEquiv P).injective h
    · intro N hN
      simp only [mem_filter, mem_univ, true_and] at hN
      refine ⟨(abstractIdealEquiv P).symm N, ?_, (abstractIdealEquiv P).apply_symm_apply N⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨(abstractIdealEquiv_covers _ _).mpr hN.1, fun x hx heq => hN.2 x hx ?_⟩
      have h1 := congrArg (abstractIdealEquiv P) heq
      simpa [abstractIdealEquiv_cubeIdeal] using h1
    · intro N _; rfl

/-! ## 3. DominoPoset and HalfColumnPoset Equivalences -/

/-- Order-preserving bijection `Statement.DominoElem m n ≃ DominoPoset m n`. -/
def dominoElemEquiv (m n : ℕ) : Statement.DominoElem m n ≃ DominoPoset m n where
  toFun x := ⟨x.1.1.1, x.1.2.1.1, x.1.2.2.1, x.2.1, x.2.2.1, x.2.2.2⟩
  invFun x :=
    ⟨(⟨x.i, by have := x.hi; omega⟩,
      ⟨x.j, by have := x.hj; omega⟩,
      ⟨x.layer, by have h1 := x.layer_lt_pred_rows; have h2 := x.hi; omega⟩),
     ⟨x.hi, x.hj, x.hlayer⟩⟩
  left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl

theorem dominoLe_iff_posetLe {m n : ℕ} (x y : Statement.DominoElem m n) :
    Statement.dominoLe m n x y ↔ dominoElemEquiv m n x ≤ dominoElemEquiv m n y := Iff.rfl

theorem dominoStrictRel_iff_lt {m n : ℕ} (x y : Statement.DominoElem m n) :
    Statement.StrictRel (Statement.dominoLe m n) x y ↔
      dominoElemEquiv m n x < dominoElemEquiv m n y := by
  unfold Statement.StrictRel
  rw [dominoLe_iff_posetLe, dominoLe_iff_posetLe, lt_iff_le_not_ge]

theorem dominoPosetCovers_iff_covBy {m n : ℕ} (x y : Statement.DominoElem m n) :
    Statement.PosetCovers (Statement.dominoLe m n) x y ↔
      dominoElemEquiv m n x ⋖ dominoElemEquiv m n y := by
  unfold Statement.PosetCovers
  rw [dominoStrictRel_iff_lt]
  constructor
  · rintro ⟨hlt, hno⟩
    refine ⟨hlt, fun z hxz hzy => ?_⟩
    exact hno ((dominoElemEquiv m n).symm z)
      ⟨(dominoStrictRel_iff_lt _ _).mpr (by simpa using hxz),
       (dominoStrictRel_iff_lt _ _).mpr (by simpa using hzy)⟩
  · intro hcov
    refine ⟨hcov.lt, fun z ⟨hxz, hzy⟩ => ?_⟩
    exact hcov.2 ((dominoStrictRel_iff_lt _ _).mp hxz) ((dominoStrictRel_iff_lt _ _).mp hzy)

theorem dominoIsPosetMin_iff {m n : ℕ} (u : Statement.DominoElem m n) :
    Statement.IsPosetMin (Statement.dominoLe m n) u ↔
      DominoLefschetz.IsPosetMin (dominoElemEquiv m n u) := by
  unfold Statement.IsPosetMin DominoLefschetz.IsPosetMin
  constructor
  · intro h z hz
    exact h ((dominoElemEquiv m n).symm z) ((dominoStrictRel_iff_lt _ _).mpr (by simpa using hz))
  · intro h z hz
    exact h (dominoElemEquiv m n z) ((dominoStrictRel_iff_lt _ _).mp hz)

/-- Order- and rank-preserving bijection
`Statement.LowerIdeal (Statement.dominoLe m n) ≃ OrderIdeal (DominoPoset m n)`. -/
def dominoIdealEquiv (m n : ℕ) :
    Statement.LowerIdeal (Statement.dominoLe m n) ≃ OrderIdeal (DominoPoset m n) where
  toFun I :=
    { carrier := I.1.map (dominoElemEquiv m n).toEmbedding
      isLower := fun x y hy hxy => by
        rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
        refine Finset.mem_map.mpr ⟨(dominoElemEquiv m n).symm x, I.2 _ _ hy' ?_,
          (dominoElemEquiv m n).apply_symm_apply x⟩
        change dominoElemEquiv m n ((dominoElemEquiv m n).symm x) ≤ dominoElemEquiv m n y'
        simpa using hxy }
  invFun I :=
    ⟨I.carrier.map (dominoElemEquiv m n).symm.toEmbedding, fun x y hy hxy => by
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      refine Finset.mem_map.mpr ⟨dominoElemEquiv m n x, I.isLower hy' ?_,
        (dominoElemEquiv m n).symm_apply_apply x⟩
      have h1 : dominoElemEquiv m n x ≤ dominoElemEquiv m n ((dominoElemEquiv m n).symm y') := hxy
      simpa using h1⟩
  left_inv I := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
      have hzx : z = x := by simpa using hy
      exact hzx ▸ hz
    · intro hx
      exact ⟨dominoElemEquiv m n x, ⟨x, hx, rfl⟩, (dominoElemEquiv m n).symm_apply_apply x⟩
  right_inv I := by
    apply OrderIdeal.ext
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
      have hzx : z = x := by simpa using hy
      exact hzx ▸ hz
    · intro hx
      exact ⟨(dominoElemEquiv m n).symm x, ⟨x, hx, rfl⟩, (dominoElemEquiv m n).apply_symm_apply x⟩

theorem dominoIdealEquiv_card {m n : ℕ} (I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    (dominoIdealEquiv m n I).card = I.1.card :=
  Finset.card_map _

theorem dominoIdealEquiv_mem {m n : ℕ} (I : Statement.LowerIdeal (Statement.dominoLe m n))
    (x : Statement.DominoElem m n) :
    dominoElemEquiv m n x ∈ dominoIdealEquiv m n I ↔ x ∈ I.1 := by
  change dominoElemEquiv m n x ∈ I.1.map (dominoElemEquiv m n).toEmbedding ↔ x ∈ I.1
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hy, heq⟩
    exact ((dominoElemEquiv m n).injective heq) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem dominoIdealEquiv_subset_iff {m n : ℕ}
    (I J : Statement.LowerIdeal (Statement.dominoLe m n)) :
    I.1 ⊆ J.1 ↔ dominoIdealEquiv m n I ≤ dominoIdealEquiv m n J := by
  constructor
  · intro h x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_map.mpr ⟨y, h hy, rfl⟩
  · intro h x hx
    have hx' : dominoElemEquiv m n x ∈ dominoIdealEquiv m n J :=
      h ((dominoIdealEquiv_mem I x).mpr hx)
    exact (dominoIdealEquiv_mem J x).mp hx'

theorem dominoIdealEquiv_covers {m n : ℕ}
    (I J : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.IdealCovers I J ↔
      OrderIdeal.Covers (dominoIdealEquiv m n I) (dominoIdealEquiv m n J) := by
  unfold Statement.IdealCovers OrderIdeal.Covers
  rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne, dominoIdealEquiv_card,
    dominoIdealEquiv_card]
  have hsub : I.1 ⊆ J.1 ↔ (dominoIdealEquiv m n I).carrier ⊆ (dominoIdealEquiv m n J).carrier :=
    dominoIdealEquiv_subset_iff I J
  have hne : I.1 ≠ J.1 ↔ (dominoIdealEquiv m n I).carrier ≠ (dominoIdealEquiv m n J).carrier := by
    constructor
    · intro h heq
      exact h (congrArg Subtype.val ((dominoIdealEquiv m n).injective (OrderIdeal.ext heq)))
    · intro h heq
      exact h (congrArg OrderIdeal.carrier (congrArg (dominoIdealEquiv m n) (Subtype.ext heq)))
  rw [hsub, hne]

theorem dominoIdealEquiv_plainU {m n : ℕ} (R : Type) [Zero R] [One R] :
    conjMat (dominoIdealEquiv m n) (Statement.plainU (Statement.dominoLe m n) R) =
      DominoLefschetz.plainU (DominoPoset m n) R := by
  ext I J
  simp only [conjMat, Statement.plainU, DominoLefschetz.plainU]
  have hcov : Statement.IdealCovers ((dominoIdealEquiv m n).symm J) ((dominoIdealEquiv m n).symm I) ↔
      OrderIdeal.Covers J I := by
    have h := dominoIdealEquiv_covers ((dominoIdealEquiv m n).symm J) ((dominoIdealEquiv m n).symm I)
    simpa using h
  by_cases h : OrderIdeal.Covers J I
  · simp [h, hcov.mpr h]
  · simp [h, mt hcov.mp h]

theorem dominoIdealEquiv_cartanH {m n : ℕ} (R : Type) [Ring R] :
    conjMat (dominoIdealEquiv m n) (Statement.cartanH (Statement.dominoLe m n) R) =
      DominoLefschetz.cartanH (DominoPoset m n) R := by
  ext I J
  simp only [conjMat, Statement.cartanH, DominoLefschetz.cartanH]
  have hcardP : Fintype.card (Statement.DominoElem m n) = Fintype.card (DominoPoset m n) :=
    Fintype.card_congr (dominoElemEquiv m n)
  have hcardI : ((dominoIdealEquiv m n).symm I).1.card = I.card := by
    have h := dominoIdealEquiv_card ((dominoIdealEquiv m n).symm I)
    simpa using h.symm
  by_cases h : I = J
  · subst h
    simp [hcardP, hcardI]
  · have h' : (dominoIdealEquiv m n).symm I ≠ (dominoIdealEquiv m n).symm J :=
      fun heq => h ((dominoIdealEquiv m n).symm.injective heq)
    simp [h, h']

theorem dominoIdealEquiv_weightedU {m n : ℕ} {R : Type} [CommRing R]
    (a : Statement.DominoElem m n → Rˣ) :
    conjMat (dominoIdealEquiv m n) (Statement.weightedU (Statement.dominoLe m n) a) =
      DominoLefschetz.weightedU (fun x => a ((dominoElemEquiv m n).symm x)) := by
  ext I J
  simp only [conjMat, Statement.weightedU, DominoLefschetz.weightedU]
  have hcov : Statement.IdealCovers ((dominoIdealEquiv m n).symm J) ((dominoIdealEquiv m n).symm I) ↔
      OrderIdeal.Covers J I := by
    have h := dominoIdealEquiv_covers ((dominoIdealEquiv m n).symm J) ((dominoIdealEquiv m n).symm I)
    simpa using h
  by_cases h : OrderIdeal.Covers J I
  · simp only [h, hcov.mpr h, ↓reduceIte]
    refine Finset.prod_bij (fun x _ => dominoElemEquiv m n x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxI, hxJ⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · have h1 := (dominoIdealEquiv_mem ((dominoIdealEquiv m n).symm I) x).mpr hxI
        simpa using h1
      · intro hmem
        exact hxJ ((dominoIdealEquiv_mem ((dominoIdealEquiv m n).symm J) x).mp (by simpa using hmem))
    · intro x₁ _ x₂ _ heq; exact (dominoElemEquiv m n).injective heq
    · intro y hy
      obtain ⟨hyI, hyJ⟩ := Finset.mem_sdiff.mp hy
      refine ⟨(dominoElemEquiv m n).symm y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
        (dominoElemEquiv m n).apply_symm_apply y⟩
      · exact (dominoIdealEquiv_mem ((dominoIdealEquiv m n).symm I) _).mp (by simpa using hyI)
      · intro hmem
        have h1 := (dominoIdealEquiv_mem ((dominoIdealEquiv m n).symm J) _).mpr hmem
        exact hyJ (by simpa using h1)
    · intro x _; simp
  · simp [h, mt hcov.mp h]

theorem dominoIdealEquiv_levelCard {m n : ℕ} (r : ℕ) :
    Statement.levelCard (Statement.dominoLe m n) r =
      (Finset.univ.filter (fun I : OrderIdeal (DominoPoset m n) => I.card = r)).card := by
  unfold Statement.levelCard
  refine Finset.card_bij (fun I _ => dominoIdealEquiv m n I) ?_ ?_ ?_
  · intro I hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (dominoIdealEquiv_card I).trans (Finset.mem_filter.mp hI).2⟩
  · intro I₁ _ I₂ _ heq; exact (dominoIdealEquiv m n).injective heq
  · intro I hI
    refine ⟨(dominoIdealEquiv m n).symm I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (dominoIdealEquiv m n).apply_symm_apply I⟩
    have hcard := dominoIdealEquiv_card ((dominoIdealEquiv m n).symm I)
    simp only [Equiv.apply_symm_apply] at hcard
    exact hcard.symm.trans (Finset.mem_filter.mp hI).2

/-- Order-preserving bijection `Statement.HalfColumnElem k ≃ HalfColumnPoset k`. -/
def halfColumnElemEquiv (k : ℕ) : Statement.HalfColumnElem k ≃ HalfColumnPoset k where
  toFun x := ⟨dominoElemEquiv 3 (2 * (k + 1)) ⟨x.1, x.2.1⟩, x.2.2⟩
  invFun y :=
    ⟨((dominoElemEquiv 3 (2 * (k + 1))).symm y.1).1,
     ⟨((dominoElemEquiv 3 (2 * (k + 1))).symm y.1).2, y.2⟩⟩
  left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _, _, _⟩, _⟩ => rfl

/-- Order- and rank-preserving bijection
`Statement.LowerIdeal (Statement.halfColumnLe k) ≃ OrderIdeal (HalfColumnPoset k)`. -/
def halfColumnIdealEquiv (k : ℕ) :
    Statement.LowerIdeal (Statement.halfColumnLe k) ≃ OrderIdeal (HalfColumnPoset k) where
  toFun I :=
    { carrier := I.1.map (halfColumnElemEquiv k).toEmbedding
      isLower := fun x y hy hxy => by
        rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
        refine Finset.mem_map.mpr ⟨(halfColumnElemEquiv k).symm x, I.2 _ _ hy' ?_,
          (halfColumnElemEquiv k).apply_symm_apply x⟩
        change halfColumnElemEquiv k ((halfColumnElemEquiv k).symm x) ≤ halfColumnElemEquiv k y'
        simpa using hxy }
  invFun I :=
    ⟨I.carrier.map (halfColumnElemEquiv k).symm.toEmbedding, fun x y hy hxy => by
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      refine Finset.mem_map.mpr ⟨halfColumnElemEquiv k x, I.isLower hy' ?_,
        (halfColumnElemEquiv k).symm_apply_apply x⟩
      have h1 : halfColumnElemEquiv k x ≤ halfColumnElemEquiv k ((halfColumnElemEquiv k).symm y') :=
        hxy
      simpa using h1⟩
  left_inv I := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
      have hzx : z = x := by simpa using hy
      exact hzx ▸ hz
    · intro hx
      exact ⟨halfColumnElemEquiv k x, ⟨x, hx, rfl⟩, (halfColumnElemEquiv k).symm_apply_apply x⟩
  right_inv I := by
    apply OrderIdeal.ext
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
      have hzx : z = x := by simpa using hy
      exact hzx ▸ hz
    · intro hx
      exact ⟨(halfColumnElemEquiv k).symm x, ⟨x, hx, rfl⟩, (halfColumnElemEquiv k).apply_symm_apply x⟩

theorem halfColumnIdealEquiv_card {k : ℕ}
    (I : Statement.LowerIdeal (Statement.halfColumnLe k)) :
    (halfColumnIdealEquiv k I).card = I.1.card :=
  Finset.card_map _

theorem halfColumnIdealEquiv_subset_iff {k : ℕ}
    (I J : Statement.LowerIdeal (Statement.halfColumnLe k)) :
    I.1 ⊆ J.1 ↔ halfColumnIdealEquiv k I ≤ halfColumnIdealEquiv k J := by
  constructor
  · intro h x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_map.mpr ⟨y, h hy, rfl⟩
  · intro h x hx
    have hx' : halfColumnElemEquiv k x ∈ (halfColumnIdealEquiv k J).carrier :=
      h (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    rcases Finset.mem_map.mp hx' with ⟨y, hy, heq⟩
    exact ((halfColumnElemEquiv k).injective heq) ▸ hy

theorem halfColumnIdealEquiv_cartanH {k : ℕ} (R : Type) [Ring R] :
    conjMat (halfColumnIdealEquiv k) (Statement.cartanH (Statement.halfColumnLe k) R) =
      DominoLefschetz.cartanH (HalfColumnPoset k) R := by
  ext I J
  simp only [conjMat, Statement.cartanH, DominoLefschetz.cartanH]
  have hcardP : Fintype.card (Statement.HalfColumnElem k) = Fintype.card (HalfColumnPoset k) :=
    Fintype.card_congr (halfColumnElemEquiv k)
  have hcardI : ((halfColumnIdealEquiv k).symm I).1.card = I.card := by
    have h := halfColumnIdealEquiv_card ((halfColumnIdealEquiv k).symm I)
    simpa using h.symm
  by_cases h : I = J
  · subst h
    simp [hcardP, hcardI]
  · have h' : (halfColumnIdealEquiv k).symm I ≠ (halfColumnIdealEquiv k).symm J :=
      fun heq => h ((halfColumnIdealEquiv k).symm.injective heq)
    simp [h, h']

theorem halfColumnIdealEquiv_levelCard {k : ℕ} (r : ℕ) :
    Statement.levelCard (Statement.halfColumnLe k) r =
      (Finset.univ.filter (fun I : OrderIdeal (HalfColumnPoset k) => I.card = r)).card := by
  unfold Statement.levelCard
  refine Finset.card_bij (fun I _ => halfColumnIdealEquiv k I) ?_ ?_ ?_
  · intro I hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (halfColumnIdealEquiv_card I).trans (Finset.mem_filter.mp hI).2⟩
  · intro I₁ _ I₂ _ heq; exact (halfColumnIdealEquiv k).injective heq
  · intro I hI
    refine ⟨(halfColumnIdealEquiv k).symm I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (halfColumnIdealEquiv k).apply_symm_apply I⟩
    have hcard := halfColumnIdealEquiv_card ((halfColumnIdealEquiv k).symm I)
    simp only [Equiv.apply_symm_apply] at hcard
    exact hcard.symm.trans (Finset.mem_filter.mp hI).2

/-! ## 4. MarkovWord and TernaryWord Equivalences -/

/-- Bijection `Statement.MarkovWord k ≃ MarkovWords k`. -/
def markovWordEquiv (k : ℕ) : Statement.MarkovWord k ≃ MarkovWords k where
  toFun w := ⟨fun j => Statement.markovLetter (w.1 j), w.2⟩
  invFun w :=
    ⟨fun j => ⟨(w.val j + 2).toNat, by
      have h1 := w.val_ge_neg_two j
      have h2 := w.val_le_two j
      omega⟩, by
      have hdec : ∀ j : Fin k, Statement.markovLetter ⟨(w.val j + 2).toNat, by
          have := w.val_ge_neg_two j; have := w.val_le_two j; omega⟩ = w.val j := by
        intro j
        have h1 := w.val_ge_neg_two j
        simp only [Statement.markovLetter]
        omega
      refine ⟨fun j => ?_, fun j hj => ?_⟩
      · simpa [hdec] using w.valid.1 j
      · simpa [hdec] using w.valid.2 j hj⟩
  left_inv w := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    simp only [Statement.markovLetter]
    omega
  right_inv w := by
    apply MarkovWords.ext
    funext j
    have h1 := w.val_ge_neg_two j
    simp only [Statement.markovLetter]
    omega

theorem markovWordEquiv_le_iff {k : ℕ} (u v : Statement.MarkovWord k) :
    Statement.markovLe u v ↔ markovWordEquiv k u ≤ markovWordEquiv k v := Iff.rfl

theorem markovWordEquiv_rank {k : ℕ} (w : Statement.MarkovWord k) :
    Statement.markovRank w = ((markovWordEquiv k w).rank : ℤ) := by
  unfold Statement.markovRank MarkovWords.rank
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ((markovWordEquiv k w).sliceCard_coe j).symm

/-- Bijection `Statement.TernaryWord k ≃ TernaryWords k`. -/
def ternaryWordEquiv (k : ℕ) : Statement.TernaryWord k ≃ TernaryWords k where
  toFun u :=
    { m := fun j => Statement.ternaryLetter (u.1.1 j)
      β := fun j =>
        let hj1 : j.1 + 1 < k := by have := j.2; omega
        Statement.ternaryLetter (u.1.2 ⟨⟨j.1, by omega⟩, hj1⟩)
      valid := by
        refine ⟨fun j => ?_, fun j => ?_, fun j hj0 hj1 => ?_⟩
        · have := (u.1.1 j).2; simp only [Statement.ternaryLetter]; omega
        · have hj1 : j.1 + 1 < k := by have := j.2; omega
          have := (u.1.2 ⟨⟨j.1, by omega⟩, hj1⟩).2
          simp only [Statement.ternaryLetter]; omega
        · exact u.2 ⟨⟨j.1, hj0⟩, hj1⟩ }
  invFun v :=
    ⟨(fun j => ⟨(v.m j + 1).toNat, by have := v.valid.1 j; omega⟩,
      fun j => ⟨(v.β ⟨j.1.1, by have := j.2; omega⟩ + 1).toNat,
        by have := v.valid.2.1 ⟨j.1.1, by have := j.2; omega⟩; omega⟩), by
      intro j
      have hm0 : Statement.ternaryLetter ⟨(v.m j.1 + 1).toNat, by have := v.valid.1 j.1; omega⟩ =
          v.m j.1 := by
        have := v.valid.1 j.1; simp only [Statement.ternaryLetter]; omega
      have hm1 : Statement.ternaryLetter ⟨(v.m ⟨j.1.1 + 1, j.2⟩ + 1).toNat,
          by have := v.valid.1 ⟨j.1.1 + 1, j.2⟩; omega⟩ = v.m ⟨j.1.1 + 1, j.2⟩ := by
        have := v.valid.1 ⟨j.1.1 + 1, j.2⟩; simp only [Statement.ternaryLetter]; omega
      have hbj : Statement.ternaryLetter ⟨(v.β ⟨j.1.1, by have := j.2; omega⟩ + 1).toNat,
          by have := v.valid.2.1 ⟨j.1.1, by have := j.2; omega⟩; omega⟩ =
          v.β ⟨j.1.1, by have := j.2; omega⟩ := by
        have := v.valid.2.1 ⟨j.1.1, by have := j.2; omega⟩
        simp only [Statement.ternaryLetter]; omega
      rw [hm0, hm1, hbj]
      exact v.valid.2.2 ⟨j.1.1, by have := j.2; omega⟩ j.1.2 j.2⟩
  left_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · funext j
      apply Fin.ext
      change (((u.1.1 j).1 : ℤ) - 1 + 1).toNat = (u.1.1 j).1
      omega
    · funext j
      apply Fin.ext
      change (((u.1.2 j).1 : ℤ) - 1 + 1).toNat = (u.1.2 j).1
      omega
  right_inv v := by
    apply TernaryWords.ext
    · funext j
      have := v.valid.1 j
      change (((v.m j + 1).toNat : ℕ) : ℤ) - 1 = v.m j
      omega
    · funext j
      have := v.valid.2.1 j
      change (((v.β j + 1).toNat : ℕ) : ℤ) - 1 = v.β j
      omega

theorem ternaryWordEquiv_le_iff {k : ℕ} (u v : Statement.TernaryWord k) :
    Statement.ternaryLe u v ↔ ternaryWordEquiv k u ≤ ternaryWordEquiv k v := by
  unfold Statement.ternaryLe
  change ((∀ j : Fin k, Statement.ternaryLetter (u.1.1 j) ≤ Statement.ternaryLetter (v.1.1 j)) ∧
      (∀ j : { j : Fin k // j.1 + 1 < k },
        Statement.ternaryLetter (u.1.2 j) ≤ Statement.ternaryLetter (v.1.2 j))) ↔
    ((∀ j : Fin k, (ternaryWordEquiv k u).m j ≤ (ternaryWordEquiv k v).m j) ∧
      (∀ j : Fin (k - 1), (ternaryWordEquiv k u).β j ≤ (ternaryWordEquiv k v).β j))
  constructor
  · rintro ⟨hm, hβ⟩
    refine ⟨hm, fun j => ?_⟩
    have hj1 : j.1 + 1 < k := by have := j.2; omega
    exact hβ ⟨⟨j.1, by omega⟩, hj1⟩
  · rintro ⟨hm, hβ⟩
    refine ⟨hm, fun j => ?_⟩
    exact hβ ⟨j.1.1, by have := j.2; omega⟩

theorem ternaryWordEquiv_centeredRank {k : ℕ} (u : Statement.TernaryWord k) :
    Statement.ternaryCenteredRank u = (ternaryWordEquiv k u).centeredRank := by
  unfold Statement.ternaryCenteredRank TernaryWords.centeredRank
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_bij (fun j _ => (⟨j.1.1, by have := j.2; omega⟩ : Fin (k - 1))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ heq
    exact Subtype.ext (Fin.ext (Fin.mk.inj heq))
  · intro j _
    have hj1 : j.1 + 1 < k := by have := j.2; omega
    exact ⟨⟨⟨j.1, by omega⟩, hj1⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _; rfl

/-! ## 5. Transpose Ideal, Dipole Moments, and Width-3 `τ` Bridges -/

theorem isTransposeIdeal_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : Statement.LowerIdeal (Statement.dominoLe m n))
    (J : Statement.LowerIdeal (Statement.dominoLe n m)) :
    Statement.IsTransposeIdeal I J ↔
      dominoIdealEquiv n m J = transposeIdeal hm hn hev (dominoIdealEquiv m n I) := by
  have hev' : Even (n * m) := by rwa [mul_comm]
  constructor
  · intro htr
    apply OrderIdeal.ext_mem
    intro y'
    rw [mem_transposeIdeal]
    let y : Statement.DominoElem n m := (dominoElemEquiv n m).symm y'
    let x' : DominoPoset m n := transposePoset hn hm hev' y'
    let x : Statement.DominoElem m n := (dominoElemEquiv m n).symm x'
    have hy_eq : dominoElemEquiv n m y = y' := (dominoElemEquiv n m).apply_symm_apply y'
    have hx_eq : dominoElemEquiv m n x = x' := (dominoElemEquiv m n).apply_symm_apply x'
    have hinv : transposePoset hm hn hev x' = y' := transposePoset_involutive hn hm hev' y'
    have hyi : y.1.1.1 = x.1.2.1.1 := (congrArg DominoPoset.i hinv).symm
    have hyj : y.1.2.1.1 = x.1.1.1 := (congrArg DominoPoset.j hinv).symm
    have hyh : Statement.dominoHeight y = -Statement.dominoHeight x - 4 := by
      have h := transposePoset_heightLevel hm hn hev x'
      rw [hinv] at h
      exact h
    have hiff := htr x y hyi hyj hyh
    rw [show y' ∈ dominoIdealEquiv n m J ↔ y ∈ J.1 by rw [← hy_eq, dominoIdealEquiv_mem],
      hiff, ← dominoIdealEquiv_mem, hx_eq]
  · intro heq x y hyi hyj hyh
    rw [← dominoIdealEquiv_mem J y, heq, mem_transposeIdeal, ← dominoIdealEquiv_mem I x]
    have hx_tr : transposePoset hn hm hev' (dominoElemEquiv n m y) = dominoElemEquiv m n x := by
      have h1 := transposePoset_heightLevel hn hm hev' (dominoElemEquiv n m y)
      apply DominoPoset.ext
      · exact hyj
      · exact hyi
      · have hlev : (transposePoset hn hm hev' (dominoElemEquiv n m y)).heightLevel =
            (dominoElemEquiv m n x).heightLevel := by
          have h2 : (dominoElemEquiv n m y).heightLevel =
              -(dominoElemEquiv m n x).heightLevel - 4 := hyh
          omega
        simp only [DominoPoset.heightLevel] at hlev
        have hi' : (transposePoset hn hm hev' (dominoElemEquiv n m y)).i =
            (dominoElemEquiv m n x).i := hyj
        have hj' : (transposePoset hn hm hev' (dominoElemEquiv n m y)).j =
            (dominoElemEquiv m n x).j := hyi
        rw [hi', hj'] at hlev
        omega
    rw [hx_tr]

theorem dipoleX_eq {m n : ℕ} (I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.dipoleX I = DominoLefschetz.dipoleX (dominoIdealEquiv m n I) := by
  unfold Statement.dipoleX DominoLefschetz.dipoleX
  exact (Finset.sum_map I.1 (dominoElemEquiv m n).toEmbedding (fun z => (z.i : ℤ))).symm

theorem dipoleY_eq {m n : ℕ} (I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.dipoleY I = DominoLefschetz.dipoleY (dominoIdealEquiv m n I) := by
  unfold Statement.dipoleY DominoLefschetz.dipoleY
  exact (Finset.sum_map I.1 (dominoElemEquiv m n).toEmbedding (fun z => (z.j : ℤ))).symm

theorem dipoleXBar_eq {m n : ℕ} (I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.dipoleXBar I = DominoLefschetz.dipoleXBar (dominoIdealEquiv m n I) := by
  unfold Statement.dipoleXBar DominoLefschetz.dipoleXBar
  refine Finset.sum_bij (fun z _ => dominoElemEquiv m n z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨_, hnotI⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hmem => hnotI ((dominoIdealEquiv_mem I z).mp hmem)⟩
  · intro z₁ _ z₂ _ heq; exact (dominoElemEquiv m n).injective heq
  · intro z hz
    obtain ⟨_, hnotI⟩ := Finset.mem_sdiff.mp hz
    refine ⟨(dominoElemEquiv m n).symm z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩,
      (dominoElemEquiv m n).apply_symm_apply z⟩
    intro hmem
    have h1 := (dominoIdealEquiv_mem I _).mpr hmem
    exact hnotI (by simpa using h1)
  · intro z _; rfl

theorem dipoleYBar_eq {m n : ℕ} (I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.dipoleYBar I = DominoLefschetz.dipoleYBar (dominoIdealEquiv m n I) := by
  unfold Statement.dipoleYBar DominoLefschetz.dipoleYBar
  refine Finset.sum_bij (fun z _ => dominoElemEquiv m n z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨_, hnotI⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hmem => hnotI ((dominoIdealEquiv_mem I z).mp hmem)⟩
  · intro z₁ _ z₂ _ heq; exact (dominoElemEquiv m n).injective heq
  · intro z hz
    obtain ⟨_, hnotI⟩ := Finset.mem_sdiff.mp hz
    refine ⟨(dominoElemEquiv m n).symm z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩,
      (dominoElemEquiv m n).apply_symm_apply z⟩
    intro hmem
    have h1 := (dominoIdealEquiv_mem I _).mpr hmem
    exact hnotI (by simpa using h1)
  · intro z _; rfl

theorem opUtc_eq {m n : ℕ} (J I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.opUtc m n J I =
      DominoLefschetz.opUtc m n (dominoIdealEquiv m n J) (dominoIdealEquiv m n I) := by
  unfold Statement.opUtc DominoLefschetz.opUtc
  by_cases hcov : Statement.IdealCovers I J
  · have hcov' := (dominoIdealEquiv_covers I J).mp hcov
    simp only [hcov, hcov', ↓reduceIte, dipoleX_eq, dipoleYBar_eq]
    have hsi : (∑ x ∈ J.1 \ I.1, (x.1.1.1 : ℤ)) =
        ∑ x ∈ (dominoIdealEquiv m n J).carrier \ (dominoIdealEquiv m n I).carrier, (x.i : ℤ) := by
      refine Finset.sum_bij (fun x _ => dominoElemEquiv m n x) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨(dominoIdealEquiv_mem J x).mpr hxJ,
          fun h => hxI ((dominoIdealEquiv_mem I x).mp h)⟩
      · intro x₁ _ x₂ _ h; exact (dominoElemEquiv m n).injective h
      · intro y hy
        obtain ⟨hyJ, hyI⟩ := Finset.mem_sdiff.mp hy
        refine ⟨(dominoElemEquiv m n).symm y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
          (dominoElemEquiv m n).apply_symm_apply y⟩
        · exact (dominoIdealEquiv_mem J _).mp (by simpa using hyJ)
        · intro h; exact hyI (by simpa using (dominoIdealEquiv_mem I _).mpr h)
      · intro x _; rfl
    have hsj : (∑ x ∈ J.1 \ I.1, (x.1.2.1.1 : ℤ)) =
        ∑ x ∈ (dominoIdealEquiv m n J).carrier \ (dominoIdealEquiv m n I).carrier, (x.j : ℤ) := by
      refine Finset.sum_bij (fun x _ => dominoElemEquiv m n x) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨(dominoIdealEquiv_mem J x).mpr hxJ,
          fun h => hxI ((dominoIdealEquiv_mem I x).mp h)⟩
      · intro x₁ _ x₂ _ h; exact (dominoElemEquiv m n).injective h
      · intro y hy
        obtain ⟨hyJ, hyI⟩ := Finset.mem_sdiff.mp hy
        refine ⟨(dominoElemEquiv m n).symm y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
          (dominoElemEquiv m n).apply_symm_apply y⟩
        · exact (dominoIdealEquiv_mem J _).mp (by simpa using hyJ)
        · intro h; exact hyI (by simpa using (dominoIdealEquiv_mem I _).mpr h)
      · intro x _; rfl
    rw [hsi, hsj]
  · have hcov' : ¬ OrderIdeal.Covers (dominoIdealEquiv m n I) (dominoIdealEquiv m n J) :=
      fun h => hcov ((dominoIdealEquiv_covers I J).mpr h)
    simp only [hcov, hcov', ↓reduceIte]

theorem opUsd_eq {m n : ℕ} (J I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.opUsd m n J I =
      DominoLefschetz.opUsd m n (dominoIdealEquiv m n J) (dominoIdealEquiv m n I) := by
  unfold Statement.opUsd DominoLefschetz.opUsd
  by_cases hcov : Statement.IdealCovers I J
  · have hcov' := (dominoIdealEquiv_covers I J).mp hcov
    simp only [hcov, hcov', ↓reduceIte, dipoleX_eq, dipoleY_eq, dipoleXBar_eq, dipoleYBar_eq]
    have hsi : (∑ x ∈ J.1 \ I.1, (x.1.1.1 : ℤ)) =
        ∑ x ∈ (dominoIdealEquiv m n J).carrier \ (dominoIdealEquiv m n I).carrier, (x.i : ℤ) := by
      refine Finset.sum_bij (fun x _ => dominoElemEquiv m n x) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨(dominoIdealEquiv_mem J x).mpr hxJ,
          fun h => hxI ((dominoIdealEquiv_mem I x).mp h)⟩
      · intro x₁ _ x₂ _ h; exact (dominoElemEquiv m n).injective h
      · intro y hy
        obtain ⟨hyJ, hyI⟩ := Finset.mem_sdiff.mp hy
        refine ⟨(dominoElemEquiv m n).symm y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
          (dominoElemEquiv m n).apply_symm_apply y⟩
        · exact (dominoIdealEquiv_mem J _).mp (by simpa using hyJ)
        · intro h; exact hyI (by simpa using (dominoIdealEquiv_mem I _).mpr h)
      · intro x _; rfl
    have hsj : (∑ x ∈ J.1 \ I.1, (x.1.2.1.1 : ℤ)) =
        ∑ x ∈ (dominoIdealEquiv m n J).carrier \ (dominoIdealEquiv m n I).carrier, (x.j : ℤ) := by
      refine Finset.sum_bij (fun x _ => dominoElemEquiv m n x) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨(dominoIdealEquiv_mem J x).mpr hxJ,
          fun h => hxI ((dominoIdealEquiv_mem I x).mp h)⟩
      · intro x₁ _ x₂ _ h; exact (dominoElemEquiv m n).injective h
      · intro y hy
        obtain ⟨hyJ, hyI⟩ := Finset.mem_sdiff.mp hy
        refine ⟨(dominoElemEquiv m n).symm y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
          (dominoElemEquiv m n).apply_symm_apply y⟩
        · exact (dominoIdealEquiv_mem J _).mp (by simpa using hyJ)
        · intro h; exact hyI (by simpa using (dominoIdealEquiv_mem I _).mpr h)
      · intro x _; rfl
    rw [hsi, hsj]
  · have hcov' : ¬ OrderIdeal.Covers (dominoIdealEquiv m n I) (dominoIdealEquiv m n J) :=
      fun h => hcov ((dominoIdealEquiv_covers I J).mpr h)
    simp only [hcov, hcov', ↓reduceIte]

theorem rankPoly_domino3_eq_polyR {k : ℕ} (hk : 2 ≤ k) :
    Statement.rankPoly (Statement.dominoLe 3 (2 * k)) = polyR k := by
  unfold Statement.rankPoly polyR
  let e : Statement.LowerIdeal (Statement.dominoLe 3 (2 * k)) ≃ MarkovWords k :=
    (dominoIdealEquiv 3 (2 * k)).trans (prop_E1_orderIso_markovWords hk).toEquiv
  refine Fintype.sum_equiv e (fun I => Polynomial.X ^ I.1.card)
    (fun w => Polynomial.X ^ w.rank) (fun I => ?_)
  have h1 : (prop_E1_orderIso_markovWords hk (dominoIdealEquiv 3 (2 * k) I)).rank =
      (dominoIdealEquiv 3 (2 * k) I).card := prop_E1_rank_eq hk _
  rw [show e I = prop_E1_orderIso_markovWords hk (dominoIdealEquiv 3 (2 * k) I) from rfl,
    h1, dominoIdealEquiv_card]

theorem domino3Tau_involutive {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (DominoPoset 3 (2 * k))) :
    domino3Tau hk (domino3Tau hk I) = I := by
  unfold domino3Tau
  rw [OrderIso.apply_symm_apply, MarkovWords.tau_involutive, OrderIso.symm_apply_apply]

theorem isDomino3Tau_iff {k : ℕ} (hk : 2 ≤ k)
    (I J : Statement.LowerIdeal (Statement.dominoLe 3 (2 * k))) :
    Statement.IsDomino3Tau I J ↔
      dominoIdealEquiv 3 (2 * k) J = domino3Tau hk (dominoIdealEquiv 3 (2 * k) I) := by
  have hmem_tau : ∀ (I' : OrderIdeal (DominoPoset 3 (2 * k)))
      (x' y' : DominoPoset 3 (2 * k)),
      x'.i + y'.i = 1 → x'.j = y'.j →
      (y' ∈ domino3Tau hk I' ↔ x' ∉ I') := by
    intro I' x' y' hi hj
    rw [mem_iff_chainThresh_le_idealToMarkov hk (domino3Tau hk I') y',
      mem_iff_chainThresh_le_idealToMarkov hk I' x']
    have hmark : idealToMarkov hk (domino3Tau hk I') = (idealToMarkov hk I').tau := by
      change prop_E1_orderIso_markovWords hk (domino3Tau hk I') =
        (prop_E1_orderIso_markovWords hk I').tau
      unfold domino3Tau
      exact (prop_E1_orderIso_markovWords hk).apply_symm_apply _
    rw [hmark]
    have hcol : chainCol y' = chainCol x' := by
      apply Fin.ext
      simp only [chainCol, hj]
    have hth : chainThresh x' + chainThresh y' = 1 := by
      simp only [chainThresh, DominoLefschetz.gridParity]
      omega
    rw [hcol]
    change chainThresh y' ≤ -(idealToMarkov hk I').val (chainCol x') ↔
      ¬ chainThresh x' ≤ (idealToMarkov hk I').val (chainCol x')
    omega
  constructor
  · intro htau
    apply OrderIdeal.ext_mem
    intro y'
    have hyi := y'.hi
    have hyj := y'.hj
    let x' : DominoPoset 3 (2 * k) :=
      DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two k)
        (1 - y'.i) y'.j (by omega) hyj
    have hxyi : x'.i + y'.i = 1 := by simp only [x', DominoPoset.mkLayer0]; omega
    have hxyj : x'.j = y'.j := rfl
    rw [hmem_tau (dominoIdealEquiv 3 (2 * k) I) x' y' hxyi hxyj]
    let x := (dominoElemEquiv 3 (2 * k)).symm x'
    let y := (dominoElemEquiv 3 (2 * k)).symm y'
    have h1 := htau x y hxyi hxyj
    have hxmem : x' ∈ dominoIdealEquiv 3 (2 * k) I ↔ x ∈ I.1 := by
      rw [← (dominoElemEquiv 3 (2 * k)).apply_symm_apply x']
      exact dominoIdealEquiv_mem I x
    have hymem : y' ∈ dominoIdealEquiv 3 (2 * k) J ↔ y ∈ J.1 := by
      rw [← (dominoElemEquiv 3 (2 * k)).apply_symm_apply y']
      exact dominoIdealEquiv_mem J y
    rw [hymem, hxmem]
    exact h1
  · intro heq x y hxyi hxyj
    rw [← dominoIdealEquiv_mem J y, heq, ← dominoIdealEquiv_mem I x]
    exact hmem_tau (dominoIdealEquiv 3 (2 * k) I) (dominoElemEquiv 3 (2 * k) x)
      (dominoElemEquiv 3 (2 * k) y) hxyi hxyj

theorem abstractIdealEquiv_satisfiesSquareRule {P : Type} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [Mul R]
    (π : Statement.LowerIdeal (· ≤ · : P → P → Prop) →
      Statement.LowerIdeal (· ≤ · : P → P → Prop) → R) :
    Statement.SatisfiesSquareRule π ↔
      DominoLefschetz.IdealSquareRule
        (fun I J => π ((abstractIdealEquiv P).symm I) ((abstractIdealEquiv P).symm J)) := by
  constructor
  · intro hsq K x y hx hy hxy
    let K' : Statement.LowerIdeal (· ≤ · : P → P → Prop) := (abstractIdealEquiv P).symm K
    have hC : ∀ w ∈ ({x, y} : Finset P), Statement.IsAddable K' w := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (abstractIdealEquiv_addable K' w).mpr hx
      · exact (abstractIdealEquiv_addable K' w).mpr hy
    have h := hsq K' x y hC hxy
    have h1 : (abstractIdealEquiv P).symm (K.ins x hx) = Statement.cubeIdeal K' {x, y} hC {x} := by
      apply Subtype.ext
      ext z
      change z ∈ insert x K.carrier ↔ z ∈ K.carrier ∪ ({x} ∩ {x, y})
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
      tauto
    have h2 : (abstractIdealEquiv P).symm (K.ins y hy) = Statement.cubeIdeal K' {x, y} hC {y} := by
      apply Subtype.ext
      ext z
      change z ∈ insert y K.carrier ↔ z ∈ K.carrier ∪ ({y} ∩ {x, y})
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
      tauto
    have h3 : (abstractIdealEquiv P).symm ((K.ins x hx).ins y (DominoLefschetz.addable_ins_of_ne hx hy hxy)) =
        Statement.cubeIdeal K' {x, y} hC {x, y} := by
      apply Subtype.ext
      ext z
      change z ∈ insert y (insert x K.carrier) ↔ z ∈ K.carrier ∪ ({x, y} ∩ {x, y})
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
      tauto
    dsimp only
    rw [h1, h2, h3]
    exact h
  · intro hsq K x y hC hxy
    let K' := abstractIdealEquiv P K
    have hx : K'.addable x := (abstractIdealEquiv_addable K x).mp (hC x (by simp))
    have hy : K'.addable y := (abstractIdealEquiv_addable K y).mp (hC y (by simp))
    have h := hsq K' hx hy hxy
    have h1 : (abstractIdealEquiv P).symm (K'.ins x hx) = Statement.cubeIdeal K {x, y} hC {x} := by
      apply Subtype.ext
      ext z
      change z ∈ insert x K.1 ↔ z ∈ K.1 ∪ ({x} ∩ {x, y})
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
      tauto
    have h2 : (abstractIdealEquiv P).symm (K'.ins y hy) = Statement.cubeIdeal K {x, y} hC {y} := by
      apply Subtype.ext
      ext z
      change z ∈ insert y K.1 ↔ z ∈ K.1 ∪ ({y} ∩ {x, y})
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
      tauto
    have h3 : (abstractIdealEquiv P).symm ((K'.ins x hx).ins y (DominoLefschetz.addable_ins_of_ne hx hy hxy)) =
        Statement.cubeIdeal K {x, y} hC {x, y} := by
      apply Subtype.ext
      ext z
      change z ∈ insert y (insert x K.1) ↔ z ∈ K.1 ∪ ({x, y} ∩ {x, y})
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
      tauto
    dsimp only at h
    rw [show (abstractIdealEquiv P).symm K' = K from rfl, h1, h2, h3] at h
    exact h

theorem abstractIdealEquiv_squareRuleParam {P : Type} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R]
    (f : P → R) (r : P → P → R)
    (I J : Statement.LowerIdeal (· ≤ · : P → P → Prop)) :
    Statement.squareRuleParam f r I J =
      DominoLefschetz.idealPhi f r (abstractIdealEquiv P I) (abstractIdealEquiv P J) := by
  unfold Statement.squareRuleParam DominoLefschetz.idealPhi
  by_cases h : OrderIdeal.Covers (abstractIdealEquiv P I) (abstractIdealEquiv P J)
  · have h' : Statement.IdealCovers I J := h
    simp only [h, h', ↓reduceIte]
    rfl
  · have h' : ¬ Statement.IdealCovers I J := h
    simp [h, h']

private theorem dominoSdiff_sum_i {m n : ℕ}
    (I J : Statement.LowerIdeal (Statement.dominoLe m n)) :
    (∑ x ∈ J.1 \ I.1, (x.1.1.1 : ℤ)) =
      ∑ x ∈ (dominoIdealEquiv m n J).carrier \ (dominoIdealEquiv m n I).carrier, (x.i : ℤ) := by
  refine Finset.sum_bij (fun x _ => dominoElemEquiv m n x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(dominoIdealEquiv_mem J x).mpr hxJ,
      fun h => hxI ((dominoIdealEquiv_mem I x).mp h)⟩
  · intro x₁ _ x₂ _ h; exact (dominoElemEquiv m n).injective h
  · intro y hy
    obtain ⟨hyJ, hyI⟩ := Finset.mem_sdiff.mp hy
    refine ⟨(dominoElemEquiv m n).symm y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
      (dominoElemEquiv m n).apply_symm_apply y⟩
    · exact (dominoIdealEquiv_mem J _).mp (by simpa using hyJ)
    · intro h; exact hyI (by simpa using (dominoIdealEquiv_mem I _).mpr h)
  · intro x _; rfl

private theorem dominoSdiff_sum_j {m n : ℕ}
    (I J : Statement.LowerIdeal (Statement.dominoLe m n)) :
    (∑ x ∈ J.1 \ I.1, (x.1.2.1.1 : ℤ)) =
      ∑ x ∈ (dominoIdealEquiv m n J).carrier \ (dominoIdealEquiv m n I).carrier, (x.j : ℤ) := by
  refine Finset.sum_bij (fun x _ => dominoElemEquiv m n x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(dominoIdealEquiv_mem J x).mpr hxJ,
      fun h => hxI ((dominoIdealEquiv_mem I x).mp h)⟩
  · intro x₁ _ x₂ _ h; exact (dominoElemEquiv m n).injective h
  · intro y hy
    obtain ⟨hyJ, hyI⟩ := Finset.mem_sdiff.mp hy
    refine ⟨(dominoElemEquiv m n).symm y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
      (dominoElemEquiv m n).apply_symm_apply y⟩
    · exact (dominoIdealEquiv_mem J _).mp (by simpa using hyJ)
    · intro h; exact hyI (by simpa using (dominoIdealEquiv_mem I _).mpr h)
  · intro x _; rfl

theorem dipoleD_eq {m n : ℕ} (I J : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.dipoleD I J =
      DominoLefschetz.idealDipoleD (dominoIdealEquiv m n I) (dominoIdealEquiv m n J) := by
  unfold Statement.dipoleD DominoLefschetz.idealDipoleD
  rw [dominoSdiff_sum_i, dominoSdiff_sum_j, dipoleX_eq, dipoleY_eq]

theorem dipoleDBar_eq {m n : ℕ} (I J : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.dipoleDBar I J =
      DominoLefschetz.idealDipoleDBar (dominoIdealEquiv m n I) (dominoIdealEquiv m n J) := by
  unfold Statement.dipoleDBar DominoLefschetz.idealDipoleDBar
  rw [dominoSdiff_sum_i, dominoSdiff_sum_j, dipoleXBar_eq, dipoleYBar_eq]

end DominoLefschetz.Bridge

/-! ## 6. Proofs of 59 Compared Theorems in `DominoLefschetz.Statement` -/

namespace DominoLefschetz.Statement

theorem dominoLe_isPartialOrder (m n : ℕ) :
    (∀ x : DominoElem m n, dominoLe m n x x) ∧
    (∀ x y z : DominoElem m n, dominoLe m n x y → dominoLe m n y z → dominoLe m n x z) ∧
    (∀ x y : DominoElem m n, dominoLe m n x y → dominoLe m n y x → x = y) :=
  ⟨fun x => (Bridge.dominoLe_iff_posetLe x x).mpr (le_refl _),
   fun x y z hxy hyz =>
     (Bridge.dominoLe_iff_posetLe x z).mpr
       (le_trans ((Bridge.dominoLe_iff_posetLe x y).mp hxy)
         ((Bridge.dominoLe_iff_posetLe y z).mp hyz)),
   fun x y hxy hyx =>
     (Bridge.dominoElemEquiv m n).injective
       (le_antisymm ((Bridge.dominoLe_iff_posetLe x y).mp hxy)
         ((Bridge.dominoLe_iff_posetLe y x).mp hyx))⟩

theorem hMin_valid_thurston {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    ValidThurstonHeight m n (hMin m n) := by
  have h := DominoLefschetz.lemma_A1_hMin_valid hm hn hev
  exact ⟨h.top_bd, h.left_bd, h.bot_bd, h.right_bd, h.horiz_step, h.vert_step⟩

theorem hMin_le_valid_thurston {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    {h : ℕ → ℕ → ℤ} (hh : ValidThurstonHeight m n h)
    {r c : ℕ} (hr : r ≤ m) (hc : c ≤ n) :
    hMin m n r c ≤ h r c :=
  DominoLefschetz.lemma_A1_hMin_le hm hn hev
    ⟨hh.top_bd, hh.left_bd, hh.bot_bd, hh.right_bd, hh.horiz_step, hh.vert_step⟩ hr hc

theorem domino_min_opposite_covers {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (u : DominoElem m n) (hmin : IsPosetMin (dominoLe m n) u) :
    ∃ x y : DominoElem m n, x ≠ y ∧
      PosetCovers (dominoLe m n) u x ∧ PosetCovers (dominoLe m n) u y ∧
      (¬ ∃ w : DominoElem m n, PosetCovers (dominoLe m n) x w ∧ PosetCovers (dominoLe m n) y w) ∧
      (∀ z : DominoElem m n, StrictRel (dominoLe m n) z x → IsPosetMin (dominoLe m n) z) ∧
      (∀ z : DominoElem m n, StrictRel (dominoLe m n) z y → IsPosetMin (dominoLe m n) z) ∧
      (∀ z : DominoElem m n, StrictRel (dominoLe m n) z x → StrictRel (dominoLe m n) z y → z = u) ∧
      (∀ w : DominoElem m n, StrictRel (dominoLe m n) x w → StrictRel (dominoLe m n) y w →
        ∃ t : DominoElem m n, StrictRel (dominoLe m n) t w ∧
          ¬ (StrictRel (dominoLe m n) t x ∨ StrictRel (dominoLe m n) t y) ∧ t ≠ x ∧ t ≠ y) := by
  obtain ⟨x', y', hxy, _, _, hcov_x, hcov_y, hnocov, hpx, hpy, huniq, hnow⟩ :=
    DominoLefschetz.lemma_A2_min_diamond hm hn hev
      (Bridge.dominoElemEquiv m n u) ((Bridge.dominoIsPosetMin_iff u).mp hmin)
  let x := (Bridge.dominoElemEquiv m n).symm x'
  let y := (Bridge.dominoElemEquiv m n).symm y'
  have hx : Bridge.dominoElemEquiv m n x = x' := (Bridge.dominoElemEquiv m n).apply_symm_apply x'
  have hy : Bridge.dominoElemEquiv m n y = y' := (Bridge.dominoElemEquiv m n).apply_symm_apply y'
  refine ⟨x, y, fun h => hxy (hx ▸ hy ▸ congrArg (Bridge.dominoElemEquiv m n) h),
    (Bridge.dominoPosetCovers_iff_covBy u x).mpr (hx ▸ hcov_x),
    (Bridge.dominoPosetCovers_iff_covBy u y).mpr (hy ▸ hcov_y), ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨w, hxw, hyw⟩
    exact hnocov ⟨Bridge.dominoElemEquiv m n w,
      hx ▸ (Bridge.dominoPosetCovers_iff_covBy x w).mp hxw,
      hy ▸ (Bridge.dominoPosetCovers_iff_covBy y w).mp hyw⟩
  · intro z hz
    exact (Bridge.dominoIsPosetMin_iff z).mpr
      (hpx _ (hx ▸ (Bridge.dominoStrictRel_iff_lt z x).mp hz))
  · intro z hz
    exact (Bridge.dominoIsPosetMin_iff z).mpr
      (hpy _ (hy ▸ (Bridge.dominoStrictRel_iff_lt z y).mp hz))
  · intro z hzx hzy
    exact (Bridge.dominoElemEquiv m n).injective
      (huniq _ (hx ▸ (Bridge.dominoStrictRel_iff_lt z x).mp hzx)
        (hy ▸ (Bridge.dominoStrictRel_iff_lt z y).mp hzy))
  · intro w hxw hyw
    obtain ⟨t', htw, hnt, htx, hty⟩ :=
      hnow _ (hx ▸ (Bridge.dominoStrictRel_iff_lt x w).mp hxw)
        (hy ▸ (Bridge.dominoStrictRel_iff_lt y w).mp hyw)
    refine ⟨(Bridge.dominoElemEquiv m n).symm t',
      (Bridge.dominoStrictRel_iff_lt _ _).mpr (by simpa using htw), ?_,
      fun h => htx (by simpa [x] using congrArg (Bridge.dominoElemEquiv m n) h),
      fun h => hty (by simpa [y] using congrArg (Bridge.dominoElemEquiv m n) h)⟩
    rintro (h1 | h2)
    · exact hnt (Or.inl (by simpa [hx] using (Bridge.dominoStrictRel_iff_lt _ _).mp h1))
    · exact hnt (Or.inr (by simpa [hy] using (Bridge.dominoStrictRel_iff_lt _ _).mp h2))

theorem abstract_diamond_no_cover_L {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] [Nonempty P]
    {R : Type} [CommRing R] [CharZero R]
    (hkill : ∀ u : P, IsPosetMin (· ≤ · : P → P → Prop) u →
      ∃ x y : P, x ≠ y ∧ u < x ∧ u < y ∧
        (∀ z : P, z < x → IsPosetMin (· ≤ · : P → P → Prop) z) ∧
        (∀ z : P, z < y → IsPosetMin (· ≤ · : P → P → Prop) z) ∧
        (∀ z : P, z < x → z < y → z = u) ∧
        (∀ w : P, x < w → y < w → ∃ t : P, t < w ∧ ¬ (t < x ∨ t < y) ∧ t ≠ x ∧ t ≠ y)) :
    ¬ ∃ L : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R,
      IsDownCoverSupported L ∧ IsCommutatorH (plainU (· ≤ · : P → P → Prop) R) L := by
  rintro ⟨L, hL, hcomm⟩
  let : DecidableRel (· < · : P → P → Prop) :=
    fun x y => decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm
  have hmin_iff : ∀ u : P, IsPosetMin (· ≤ · : P → P → Prop) u ↔ DominoLefschetz.IsPosetMin u := by
    intro u
    unfold IsPosetMin StrictRel DominoLefschetz.IsPosetMin
    simp only [← lt_iff_le_not_ge]
  apply DominoLefschetz.abstract_no_cover_L (P := P) (R := R)
  · intro u hu
    obtain ⟨x, y, hxy, hux, huy, hpx, hpy, huniq, hnow⟩ := hkill u ((hmin_iff u).mpr hu)
    exact ⟨x, y, hxy, hux, huy,
      fun z hz => (hmin_iff z).mp (hpx z hz),
      fun z hz => (hmin_iff z).mp (hpy z hz), huniq, hnow⟩
  · refine ⟨Bridge.conjMat (Bridge.abstractIdealEquiv P) L, fun I J hne => hL _ _ hne, ?_⟩
    rw [DominoLefschetz.isCommutatorH_iff_eq_cartanH, ← Bridge.abstractIdealEquiv_plainU R,
      ← Bridge.abstractIdealEquiv_cartanH R, ← Bridge.conjMat_mul, ← Bridge.conjMat_mul,
      ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat (Bridge.abstractIdealEquiv P)) hcomm

theorem no_cover_L_plainU {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    ¬ ∃ L : Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℚ,
      IsDownCoverSupported L ∧ IsCommutatorH (plainU (dominoLe m n) ℚ) L := by
  rintro ⟨L, hL, hcomm⟩
  apply DominoLefschetz.theorem_A_no_cover_L hm hn hev
  refine ⟨Bridge.conjMat (Bridge.dominoIdealEquiv m n) L, ?_, ?_⟩
  · intro I J hne
    have hcov := hL ((Bridge.dominoIdealEquiv m n).symm I) ((Bridge.dominoIdealEquiv m n).symm J) hne
    simpa using (Bridge.dominoIdealEquiv_covers _ _).mp hcov
  · rw [DominoLefschetz.isCommutatorH_iff_eq_cartanH, ← Bridge.dominoIdealEquiv_plainU ℚ,
      ← Bridge.dominoIdealEquiv_cartanH ℚ, ← Bridge.conjMat_mul, ← Bridge.conjMat_mul,
      ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat (Bridge.dominoIdealEquiv m n)) hcomm

theorem no_hasse_L_plainU {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    ¬ ∃ L : Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℚ,
      IsHasseSupported L ∧ IsCommutatorH (plainU (dominoLe m n) ℚ) L := by
  rintro ⟨L, hL, hcomm⟩
  apply DominoLefschetz.theorem_A_no_hasse_L hm hn hev
  refine ⟨Bridge.conjMat (Bridge.dominoIdealEquiv m n) L, ?_, ?_⟩
  · intro I J hne
    rcases hL ((Bridge.dominoIdealEquiv m n).symm I) ((Bridge.dominoIdealEquiv m n).symm J) hne with
      h | h
    · exact Or.inl (by simpa using (Bridge.dominoIdealEquiv_covers _ _).mp h)
    · exact Or.inr (by simpa using (Bridge.dominoIdealEquiv_covers _ _).mp h)
  · rw [DominoLefschetz.isCommutatorH_iff_eq_cartanH, ← Bridge.dominoIdealEquiv_plainU ℚ,
      ← Bridge.dominoIdealEquiv_cartanH ℚ, ← Bridge.conjMat_mul, ← Bridge.conjMat_mul,
      ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat (Bridge.dominoIdealEquiv m n)) hcomm

theorem weightedU_eq_conj_plainU {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R] (a : P → Rˣ) :
    weightedU (· ≤ · : P → P → Prop) a =
      diagGauge (· ≤ · : P → P → Prop) a * plainU (· ≤ · : P → P → Prop) R *
        diagGaugeInv (· ≤ · : P → P → Prop) a := by
  have h := DominoLefschetz.coboundary_gauge_equiv_units (P := P) (R := R) a
  change DominoLefschetz.weightedU a =
    DominoLefschetz.diagGauge a * DominoLefschetz.plainU P R * DominoLefschetz.diagGaugeInv a at h
  rw [← Bridge.abstractIdealEquiv_weightedU a, ← Bridge.abstractIdealEquiv_diagGauge a,
    ← Bridge.abstractIdealEquiv_plainU R, ← Bridge.abstractIdealEquiv_diagGaugeInv a,
    ← Bridge.conjMat_mul, ← Bridge.conjMat_mul] at h
  have h2 := congrArg (Bridge.conjMat (Bridge.abstractIdealEquiv P).symm) h
  simpa [Bridge.conjMat_symm_conjMat] using h2

theorem no_cover_L_weightedU {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (a : DominoElem m n → ℚˣ) :
    ¬ ∃ L : Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℚ,
      IsDownCoverSupported L ∧ IsCommutatorH (weightedU (dominoLe m n) a) L := by
  rintro ⟨L, hL, hcomm⟩
  apply DominoLefschetz.corollary_B1_no_cover_L_weighted hm hn hev
    (fun x => a ((Bridge.dominoElemEquiv m n).symm x))
  refine ⟨Bridge.conjMat (Bridge.dominoIdealEquiv m n) L, ?_, ?_⟩
  · intro I J hne
    have hcov := hL ((Bridge.dominoIdealEquiv m n).symm I) ((Bridge.dominoIdealEquiv m n).symm J) hne
    simpa using (Bridge.dominoIdealEquiv_covers _ _).mp hcov
  · rw [DominoLefschetz.isCommutatorH_iff_eq_cartanH, ← Bridge.dominoIdealEquiv_weightedU a,
      ← Bridge.dominoIdealEquiv_cartanH ℚ, ← Bridge.conjMat_mul, ← Bridge.conjMat_mul,
      ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat (Bridge.dominoIdealEquiv m n)) hcomm

theorem weightedU_pow_ker_iff {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R] (a : P → Rˣ) (d r : ℕ) :
    (∃ v : LowerIdeal (· ≤ · : P → P → Prop) → R, v ≠ 0 ∧ (∀ I, I.1.card ≠ r → v I = 0) ∧
      ((weightedU (· ≤ · : P → P → Prop) a) ^ d).mulVec v = 0) ↔
    (∃ v : LowerIdeal (· ≤ · : P → P → Prop) → R, v ≠ 0 ∧ (∀ I, I.1.card ≠ r → v I = 0) ∧
      ((plainU (· ≤ · : P → P → Prop) R) ^ d).mulVec v = 0) := by
  have h := DominoLefschetz.corollary_B2_weightedU_ker_iff (P := P) (R := R) a d r
  have htransfer : ∀ (A : Matrix (LowerIdeal (· ≤ · : P → P → Prop))
        (LowerIdeal (· ≤ · : P → P → Prop)) R),
      (∃ v : LowerIdeal (· ≤ · : P → P → Prop) → R, v ≠ 0 ∧ (∀ I, I.1.card ≠ r → v I = 0) ∧
        (A ^ d).mulVec v = 0) ↔
      (∃ v : DominoLefschetz.OrderIdeal P → R, v ≠ 0 ∧ (∀ I, I.card ≠ r → v I = 0) ∧
        ((Bridge.conjMat (Bridge.abstractIdealEquiv P) A) ^ d).mulVec v = 0) := by
    intro A
    constructor
    · rintro ⟨v, hne, hsupp, hker⟩
      refine ⟨fun I => v ((Bridge.abstractIdealEquiv P).symm I), ?_, fun I hIr => hsupp _ hIr, ?_⟩
      · intro h0; apply hne; funext I
        have := congrFun h0 (Bridge.abstractIdealEquiv P I); simpa using this
      · funext I
        rw [← Bridge.conjMat_pow, Bridge.conjMat_mulVec, hker]
        rfl
    · rintro ⟨v, hne, hsupp, hker⟩
      refine ⟨fun I => v (Bridge.abstractIdealEquiv P I), ?_, fun I hIr => hsupp _ hIr, ?_⟩
      · intro h0; apply hne; funext I
        have := congrFun h0 ((Bridge.abstractIdealEquiv P).symm I); simpa using this
      · funext I
        have h1 := congrFun hker (Bridge.abstractIdealEquiv P I)
        rw [← Bridge.conjMat_pow] at h1
        have h2 := Bridge.conjMat_mulVec (Bridge.abstractIdealEquiv P) (A ^ d)
          (fun J => v (Bridge.abstractIdealEquiv P J)) (Bridge.abstractIdealEquiv P I)
        simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h2
        rw [← h2]
        exact h1
  rw [htransfer (weightedU (· ≤ · : P → P → Prop) a),
    htransfer (plainU (· ≤ · : P → P → Prop) R),
    Bridge.abstractIdealEquiv_weightedU a, Bridge.abstractIdealEquiv_plainU R]
  exact h

theorem no_plaquette_HL_4x4 {R : Type} [CommRing R] [Nontrivial R]
    (a : DominoElem 4 4 → Rˣ) :
    (∃ v : LowerIdeal (dominoLe 4 4) → R, v ≠ 0 ∧ (∀ I, I.1.card ≠ 4 → v I = 0) ∧
      ((weightedU (dominoLe 4 4) a) ^ 2).mulVec v = 0) ∧
    (∃ v : LowerIdeal (dominoLe 4 4) → R, v ≠ 0 ∧ (∀ I, I.1.card ≠ 2 → v I = 0) ∧
      ((weightedU (dominoLe 4 4) a) ^ 6).mulVec v = 0) := by
  have h := DominoLefschetz.corollary_B2_no_plaquette_HL_4x4 (R := R)
    (fun x => a ((Bridge.dominoElemEquiv 4 4).symm x))
  have hpull : ∀ (d r : ℕ),
      (∃ v : DominoLefschetz.OrderIdeal (DominoLefschetz.DominoPoset 4 4) → R,
        v ≠ 0 ∧ (∀ I, I.card ≠ r → v I = 0) ∧
        ((DominoLefschetz.weightedU (fun x => a ((Bridge.dominoElemEquiv 4 4).symm x))) ^ d).mulVec v = 0) →
      (∃ v : LowerIdeal (dominoLe 4 4) → R, v ≠ 0 ∧ (∀ I, I.1.card ≠ r → v I = 0) ∧
        ((weightedU (dominoLe 4 4) a) ^ d).mulVec v = 0) := by
    rintro d r ⟨v, hne, hsupp, hker⟩
    refine ⟨fun I => v (Bridge.dominoIdealEquiv 4 4 I), ?_, ?_, ?_⟩
    · intro h0; apply hne; funext I
      have := congrFun h0 ((Bridge.dominoIdealEquiv 4 4).symm I); simpa using this
    · intro I hIr
      exact hsupp _ (by rw [Bridge.dominoIdealEquiv_card]; exact hIr)
    · funext I
      have h1 := congrFun hker (Bridge.dominoIdealEquiv 4 4 I)
      rw [← Bridge.dominoIdealEquiv_weightedU a, ← Bridge.conjMat_pow] at h1
      have h2 := Bridge.conjMat_mulVec (Bridge.dominoIdealEquiv 4 4)
        ((weightedU (dominoLe 4 4) a) ^ d)
        (fun J => v (Bridge.dominoIdealEquiv 4 4 J)) (Bridge.dominoIdealEquiv 4 4 I)
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h2
      rw [← h2]
      exact h1
  exact ⟨hpull 2 4 h.1, hpull 6 2 h.2⟩

theorem twoS_cube_identity {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R}
    (htriple : IsCoverSl2Triple E F)
    (hpos : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → 0 < edgeProd E F I J)
    (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) {s : ℕ} (a b : Fin s → P)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab : ∀ t u : Fin s, a t ≠ b u)
    (hC : ∀ w ∈ Finset.univ.image a ∪ Finset.univ.image b, IsAddable K₀ w) :
    (∑ T : Fin s → Bool,
      transWeight E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC a b T *
        cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T)) =
      (2 * ((K₀.1.card + s : ℕ) : R) - (Fintype.card P : R)) *
        ∏ t : Fin s,
          (1 + cubeRatio E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (a t) (b t)) := by
  let E' := Bridge.conjMat (Bridge.abstractIdealEquiv P) E
  let F' := Bridge.conjMat (Bridge.abstractIdealEquiv P) F
  let C := Finset.univ.image a ∪ Finset.univ.image b
  have htriple' : DominoLefschetz.IsCoverSl2Triple E' F' := by
    refine ⟨fun I J hne => htriple.1 _ _ hne, fun I J hne => htriple.2.1 _ _ hne, ?_⟩
    rw [DominoLefschetz.isCommutatorH_iff_eq_cartanH, ← Bridge.abstractIdealEquiv_cartanH R,
      ← Bridge.conjMat_mul, ← Bridge.conjMat_mul, ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat (Bridge.abstractIdealEquiv P)) htriple.2.2
  have hpos' : ∀ I J : DominoLefschetz.OrderIdeal P,
      DominoLefschetz.OrderIdeal.Covers I J → 0 < DominoLefschetz.edgeProd E' F' I J :=
    fun I J hcov => hpos _ _ hcov
  have hC' : ∀ w ∈ C, (Bridge.abstractIdealEquiv P K₀).addable w :=
    fun w hw => (Bridge.abstractIdealEquiv_addable K₀ w).mp (hC w hw)
  have hid := DominoLefschetz.theorem_F1_twoS_cube_identity (P := P) (R := R) htriple' hpos'
    (Bridge.abstractIdealEquiv P K₀) a b ha_inj hb_inj hab hC'
  dsimp only at hid
  have hratio : ∀ x y : P,
      cubeRatio E F K₀ C hC x y =
        DominoLefschetz.cubeRatio E' F' (Bridge.abstractIdealEquiv P K₀) C hC' x y :=
    fun _ _ => rfl
  have hweight : ∀ T : Fin s → Bool,
      transWeight E F K₀ C hC a b T =
        DominoLefschetz.transWeight E' F' (Bridge.abstractIdealEquiv P K₀) C hC' a b T :=
    fun _ => rfl
  have hext : ∀ T : Fin s → Bool,
      cubeExt E F K₀ C hC (transSet a b T) =
        DominoLefschetz.cubeExt E' F' (Bridge.abstractIdealEquiv P K₀) C hC'
          (DominoLefschetz.transSet a b T) :=
    fun T => Bridge.abstractIdealEquiv_cubeExt E F K₀ C hC _
  change (∑ T : Fin s → Bool,
      transWeight E F K₀ C hC a b T * cubeExt E F K₀ C hC (transSet a b T)) =
    (2 * ((K₀.1.card + s : ℕ) : R) - (Fintype.card P : R)) *
      ∏ t : Fin s, (1 + cubeRatio E F K₀ C hC (a t) (b t))
  simp only [hratio, hweight, hext]
  exact hid

theorem twoS_cube_pos_nogo {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R}
    (htriple : IsCoverSl2Triple E F)
    (hpos : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → 0 < edgeProd E F I J)
    (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) {s : ℕ} (a b : Fin s → P)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab : ∀ t u : Fin s, a t ≠ b u)
    (hC : ∀ w ∈ Finset.univ.image a ∪ Finset.univ.image b, IsAddable K₀ w)
    (hrk : 2 * (K₀.1.card + s) ≤ Fintype.card P)
    (hge : ∀ T : Fin s → Bool,
      0 ≤ cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T)) :
    ¬ ∃ T : Fin s → Bool,
      0 < cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T) := by
  intro hgt
  let E' := Bridge.conjMat (Bridge.abstractIdealEquiv P) E
  let F' := Bridge.conjMat (Bridge.abstractIdealEquiv P) F
  have htriple' : DominoLefschetz.IsCoverSl2Triple E' F' := by
    refine ⟨fun I J hne => htriple.1 _ _ hne, fun I J hne => htriple.2.1 _ _ hne, ?_⟩
    rw [DominoLefschetz.isCommutatorH_iff_eq_cartanH, ← Bridge.abstractIdealEquiv_cartanH R,
      ← Bridge.conjMat_mul, ← Bridge.conjMat_mul, ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat (Bridge.abstractIdealEquiv P)) htriple.2.2
  have hpos' : ∀ I J : DominoLefschetz.OrderIdeal P,
      DominoLefschetz.OrderIdeal.Covers I J → 0 < DominoLefschetz.edgeProd E' F' I J :=
    fun I J hcov => hpos _ _ hcov
  have hC' : ∀ w ∈ Finset.univ.image a ∪ Finset.univ.image b,
      (Bridge.abstractIdealEquiv P K₀).addable w :=
    fun w hw => (Bridge.abstractIdealEquiv_addable K₀ w).mp (hC w hw)
  have hext : ∀ T : Fin s → Bool,
      cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T) =
        DominoLefschetz.cubeExt E' F' (Bridge.abstractIdealEquiv P K₀)
          (Finset.univ.image a ∪ Finset.univ.image b) hC' (DominoLefschetz.transSet a b T) :=
    fun T => Bridge.abstractIdealEquiv_cubeExt E F K₀ _ hC _
  exact DominoLefschetz.theorem_F1_twoS_cube_pos_nogo (P := P) (R := R) htriple' hpos'
    (Bridge.abstractIdealEquiv P K₀) a b ha_inj hb_inj hab hC' hrk
    (fun T => hext T ▸ hge T)
    (let ⟨T, hT⟩ := hgt; ⟨T, hext T ▸ hT⟩)

theorem no_pos_cover_sl2_4x4
    {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ ∃ E F : Matrix (LowerIdeal (dominoLe 4 4)) (LowerIdeal (dominoLe 4 4)) R,
      IsCoverSl2Triple E F ∧
        ∀ I J : LowerIdeal (dominoLe 4 4), IdealCovers I J → 0 < edgeProd E F I J := by
  rintro ⟨E, F, htriple, hpos⟩
  apply DominoLefschetz.theorem_D_no_pos_cover_sl2_4x4 (R := R)
  refine ⟨Bridge.conjMat (Bridge.dominoIdealEquiv 4 4) E,
    Bridge.conjMat (Bridge.dominoIdealEquiv 4 4) F, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro I J hne
    have hcov := htriple.1 ((Bridge.dominoIdealEquiv 4 4).symm I)
      ((Bridge.dominoIdealEquiv 4 4).symm J) hne
    simpa using (Bridge.dominoIdealEquiv_covers _ _).mp hcov
  · intro I J hne
    have hcov := htriple.2.1 ((Bridge.dominoIdealEquiv 4 4).symm I)
      ((Bridge.dominoIdealEquiv 4 4).symm J) hne
    simpa using (Bridge.dominoIdealEquiv_covers _ _).mp hcov
  · rw [DominoLefschetz.isCommutatorH_iff_eq_cartanH, ← Bridge.dominoIdealEquiv_cartanH R,
      ← Bridge.conjMat_mul, ← Bridge.conjMat_mul, ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat (Bridge.dominoIdealEquiv 4 4)) htriple.2.2
  · intro I J hcov
    have hcov' : IdealCovers ((Bridge.dominoIdealEquiv 4 4).symm I)
        ((Bridge.dominoIdealEquiv 4 4).symm J) := by
      have h := Bridge.dominoIdealEquiv_covers ((Bridge.dominoIdealEquiv 4 4).symm I)
        ((Bridge.dominoIdealEquiv 4 4).symm J)
      exact h.mpr (by simpa using hcov)
    exact hpos _ _ hcov'

theorem pos_cover_sl2_witness_3x4 :
    ∃ E F : Matrix (LowerIdeal (dominoLe 3 4)) (LowerIdeal (dominoLe 3 4)) ℚ,
      IsCoverSl2Triple E F ∧
        (∀ I J : LowerIdeal (dominoLe 3 4), IdealCovers I J → 0 < edgeProd E F I J) ∧
        (∀ I J : LowerIdeal (dominoLe 3 4), IdealCovers I J →
          edgeProd E F I J ∈ ({2, 5, 6} : Finset ℚ)) := by
  obtain ⟨E', F', htriple', hpos', hset'⟩ := DominoLefschetz.sl2_pos_witness_3x4
  let E := Bridge.conjMat (Bridge.dominoIdealEquiv 3 4).symm E'
  let F := Bridge.conjMat (Bridge.dominoIdealEquiv 3 4).symm F'
  refine ⟨E, F, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro I J hne
    exact (Bridge.dominoIdealEquiv_covers J I).mpr (htriple'.1 _ _ hne)
  · intro I J hne
    exact (Bridge.dominoIdealEquiv_covers I J).mpr (htriple'.2.1 _ _ hne)
  · have hcomm' : E' * F' - F' * E' = DominoLefschetz.cartanH (DominoLefschetz.DominoPoset 3 4) ℚ :=
      (DominoLefschetz.isCommutatorH_iff_eq_cartanH E' F').mp htriple'.2.2
    have h1 := congrArg (Bridge.conjMat (Bridge.dominoIdealEquiv 3 4).symm) hcomm'
    rw [Bridge.conjMat_sub, Bridge.conjMat_mul, Bridge.conjMat_mul,
      ← Bridge.dominoIdealEquiv_cartanH ℚ, Bridge.conjMat_symm_conjMat] at h1
    exact h1
  · intro I J hcov
    exact hpos' _ _ ((Bridge.dominoIdealEquiv_covers I J).mp hcov)
  · intro I J hcov
    exact hset' _ _ ((Bridge.dominoIdealEquiv_covers I J).mp hcov)

theorem cube3_squared_cross_ratio {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    {R : Type} [CommRing R] [IsDomain R]
    {E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R}
    (htriple : IsCoverSl2Triple E F)
    (hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → edgeProd E F I J ≠ 0)
    (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) {C : Finset P} (hC : ∀ w ∈ C, IsAddable K₀ w)
    {x y z : P} (hxC : x ∈ C) (hyC : y ∈ C) (hzC : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (edgeProd E F (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
      edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x})) ^ 2 =
    (edgeProd E F (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
      edgeProd E F (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) ^ 2 := by
  let E' := Bridge.conjMat (Bridge.abstractIdealEquiv P) E
  let F' := Bridge.conjMat (Bridge.abstractIdealEquiv P) F
  have htriple' : DominoLefschetz.IsCoverSl2Triple E' F' := by
    refine ⟨fun I J hne => htriple.1 _ _ hne, fun I J hne => htriple.2.1 _ _ hne, ?_⟩
    rw [DominoLefschetz.isCommutatorH_iff_eq_cartanH, ← Bridge.abstractIdealEquiv_cartanH R,
      ← Bridge.conjMat_mul, ← Bridge.conjMat_mul, ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat (Bridge.abstractIdealEquiv P)) htriple.2.2
  have hnz' : ∀ I J : DominoLefschetz.OrderIdeal P,
      DominoLefschetz.OrderIdeal.Covers I J → DominoLefschetz.edgeProd E' F' I J ≠ 0 :=
    fun I J hcov => hnz _ _ hcov
  have hC' : ∀ w ∈ C, (Bridge.abstractIdealEquiv P K₀).addable w :=
    fun w hw => (Bridge.abstractIdealEquiv_addable K₀ w).mp (hC w hw)
  exact DominoLefschetz.three_cube_squared_cross_ratio (P := P) (R := R) htriple' hnz'
    (Bridge.abstractIdealEquiv P K₀) hC' hxC hyC hzC hxy hxz hyz

theorem b3_two_torsion_separation :
    (∀ I J : Finset (Fin 3), b3Sign I J = 1 ∨ b3Sign I J = -1) ∧
    (∀ (K : Finset (Fin 3)) (x y : Fin 3), x ∉ K → y ∉ K → x ≠ y →
      b3Sign K (insert x K) * b3Sign K (insert y K) =
        b3Sign (insert y K) (insert y (insert x K)) *
          b3Sign (insert x K) (insert y (insert x K))) ∧
    b3Sign ({1, 2} : Finset (Fin 3)) ({0, 1, 2} : Finset (Fin 3)) *
        b3Sign (∅ : Finset (Fin 3)) ({0} : Finset (Fin 3)) ≠
      b3Sign ({1} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) *
        b3Sign ({2} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) := by
  refine ⟨fun I J => by unfold b3Sign; split_ifs <;> simp, ?_, ?_⟩
  · intro K x y hx hy hxy
    have hne_x : insert x K ≠ Finset.univ := by
      intro heq
      have hmem : y ∈ insert x K := heq.symm ▸ Finset.mem_univ y
      rcases Finset.mem_insert.mp hmem with rfl | hyK
      · exact hxy rfl
      · exact hy hyK
    have hne_y : insert y K ≠ Finset.univ := by
      intro heq
      have hmem : x ∈ insert y K := heq.symm ▸ Finset.mem_univ x
      rcases Finset.mem_insert.mp hmem with rfl | hxK
      · exact hxy rfl
      · exact hx hxK
    unfold b3Sign
    simp only [hne_x, hne_y, ↓reduceIte]
    split_ifs <;> norm_num
  · unfold b3Sign
    decide

theorem domino3_antichain_card_le {k : ℕ} (hk : 2 ≤ k)
    (A : Finset (DominoElem 3 (2 * k)))
    (hanti : ∀ x ∈ A, ∀ y ∈ A, dominoLe 3 (2 * k) x y → x = y) :
    A.card ≤ k := by
  have hle := DominoLefschetz.antichain_card_le_k_domino3 hk
    (A.map (Bridge.dominoElemEquiv 3 (2 * k)).toEmbedding) (by
      intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      exact congrArg (Bridge.dominoElemEquiv 3 (2 * k)) (hanti x' hx' y' hy' hxy))
  simpa using hle

theorem domino3_exists_antichain_card_k {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Finset (DominoElem 3 (2 * k)),
      A.card = k ∧ (∀ x ∈ A, ∀ y ∈ A, dominoLe 3 (2 * k) x y → x = y) := by
  obtain ⟨A', hcard, hanti⟩ := DominoLefschetz.exists_antichain_card_k_domino3 hk
  refine ⟨A'.map (Bridge.dominoElemEquiv 3 (2 * k)).symm.toEmbedding, by simpa using hcard, ?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
  rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
  have hxy' : x' ≤ y' := by
    have h1 : Bridge.dominoElemEquiv 3 (2 * k) ((Bridge.dominoElemEquiv 3 (2 * k)).symm x') ≤
        Bridge.dominoElemEquiv 3 (2 * k) ((Bridge.dominoElemEquiv 3 (2 * k)).symm y') := hxy
    simpa using h1
  exact congrArg (Bridge.dominoElemEquiv 3 (2 * k)).symm (hanti x' hx' y' hy' hxy')

theorem domino3x6_no_four_cube (K₀ : LowerIdeal (dominoLe 3 6))
    (C : Finset (DominoElem 3 6)) (hC : ∀ x ∈ C, IsAddable K₀ x) :
    C.card ≠ 4 := by
  have hne := DominoLefschetz.no_four_cube_domino3x6 (Bridge.dominoIdealEquiv 3 6 K₀)
    (C.map (Bridge.dominoElemEquiv 3 6).toEmbedding) (by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      obtain ⟨hnot, hlt⟩ := hC x' hx'
      refine ⟨fun hmem => hnot ((Bridge.dominoIdealEquiv_mem K₀ x').mp hmem), fun y hy => ?_⟩
      have h1 := hlt ((Bridge.dominoElemEquiv 3 6).symm y)
        ((Bridge.dominoStrictRel_iff_lt _ _).mpr (by simpa using hy))
      have h2 := (Bridge.dominoIdealEquiv_mem K₀ _).mpr h1
      simpa using h2)
  simpa using hne

theorem domino_transpose_exists_unique {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : LowerIdeal (dominoLe m n)) :
    ∃! tI : LowerIdeal (dominoLe n m),
      IsTransposeIdeal I tI ∧ tI.1.card + I.1.card = Fintype.card (DominoElem m n) := by
  let tI := (Bridge.dominoIdealEquiv n m).symm
    (DominoLefschetz.transposeIdeal hm hn hev (Bridge.dominoIdealEquiv m n I))
  refine ⟨tI, ⟨?_, ?_⟩, ?_⟩
  · exact (Bridge.isTransposeIdeal_iff hm hn hev I tI).mpr (by simp [tI])
  · have h1 := DominoLefschetz.transposeIdeal_card hm hn hev (Bridge.dominoIdealEquiv m n I)
    have h2 : tI.1.card =
        (DominoLefschetz.transposeIdeal hm hn hev (Bridge.dominoIdealEquiv m n I)).card := by
      have h := Bridge.dominoIdealEquiv_card tI
      simpa [tI] using h.symm
    have h3 : (Bridge.dominoIdealEquiv m n I).card = I.1.card := Bridge.dominoIdealEquiv_card I
    have h4 : Fintype.card (DominoElem m n) = Fintype.card (DominoLefschetz.DominoPoset m n) :=
      Fintype.card_congr (Bridge.dominoElemEquiv m n)
    have hle : I.1.card ≤ Fintype.card (DominoElem m n) :=
      (Finset.card_le_card (Finset.subset_univ I.1)).trans_eq Finset.card_univ
    omega
  · rintro J ⟨hJ, _⟩
    have heq := (Bridge.isTransposeIdeal_iff hm hn hev I J).mp hJ
    exact (Bridge.dominoIdealEquiv n m).injective (heq.trans (by simp [tI]))

theorem even_square_rank_symmetric {m : ℕ} (hm : 3 ≤ m) (hev : Even m)
    {r s : ℕ} (hrs : r + s = Fintype.card (DominoElem m m)) :
    levelCard (dominoLe m m) r = levelCard (dominoLe m m) s := by
  rw [Bridge.dominoIdealEquiv_levelCard, Bridge.dominoIdealEquiv_levelCard]
  have hcard : Fintype.card (DominoElem m m) = Fintype.card (DominoLefschetz.DominoPoset m m) :=
    Fintype.card_congr (Bridge.dominoElemEquiv m m)
  have hr : r ≤ Fintype.card (DominoLefschetz.DominoPoset m m) := by omega
  have hs : s = Fintype.card (DominoLefschetz.DominoPoset m m) - r := by omega
  rw [hs]
  exact DominoLefschetz.rank_symmetry_even_square hm hev hr

theorem opUtc_transpose_covariant {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m))
    (htI : IsTransposeIdeal I tI) (htJ : IsTransposeIdeal J tJ) :
    opUtc n m tI tJ = opUtc m n J I := by
  rw [Bridge.opUtc_eq, Bridge.opUtc_eq,
    (Bridge.isTransposeIdeal_iff hm hn hev I tI).mp htI,
    (Bridge.isTransposeIdeal_iff hm hn hev J tJ).mp htJ]
  exact DominoLefschetz.theorem_G2_Utc_transpose_covariant hm hn hev
    (Bridge.dominoIdealEquiv m n I) (Bridge.dominoIdealEquiv m n J)

theorem opUsd_transpose_discrepancy {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m))
    (htI : IsTransposeIdeal I tI) (htJ : IsTransposeIdeal J tJ)
    (x : DominoElem m n) (hx : x ∉ I.1) (hJ : J.1 = insert x I.1) :
    opUsd n m tI tJ - opUsd m n J I =
      ((x.1.2.1.1 : ℤ) - (x.1.1.1 : ℤ)) *
        ((dipoleX I + dipoleYBar J) - (dipoleY I + dipoleXBar J)) := by
  let I' := Bridge.dominoIdealEquiv m n I
  let J' := Bridge.dominoIdealEquiv m n J
  let x' := Bridge.dominoElemEquiv m n x
  have hJ'_car : J'.carrier = insert x' I'.carrier := by
    ext y
    change y ∈ J.1.map (Bridge.dominoElemEquiv m n).toEmbedding ↔
      y ∈ insert (Bridge.dominoElemEquiv m n x) (I.1.map (Bridge.dominoElemEquiv m n).toEmbedding)
    rw [hJ]
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert]
    constructor
    · rintro ⟨z, rfl | hzI, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨z, hzI, rfl⟩
    · rintro (rfl | ⟨z, hzI, rfl⟩)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨z, Or.inr hzI, rfl⟩
  have hx' : I'.addable x' := by
    refine ⟨fun hmem => hx ((Bridge.dominoIdealEquiv_mem I x).mp hmem), fun y hy => ?_⟩
    have hxJ : x' ∈ J'.carrier := by rw [hJ'_car]; exact Finset.mem_insert_self x' I'.carrier
    have hyJ : y ∈ J'.carrier := J'.isLower hxJ hy.le
    rw [hJ'_car, Finset.mem_insert] at hyJ
    rcases hyJ with rfl | hyI
    · exact absurd hy (lt_irrefl _)
    · exact hyI
  have hJ'_eq : J' = I'.ins x' hx' := DominoLefschetz.OrderIdeal.ext hJ'_car
  rw [Bridge.opUsd_eq, Bridge.opUsd_eq,
    (Bridge.isTransposeIdeal_iff hm hn hev I tI).mp htI,
    (Bridge.isTransposeIdeal_iff hm hn hev J tJ).mp htJ,
    Bridge.dipoleX_eq, Bridge.dipoleYBar_eq, Bridge.dipoleY_eq, Bridge.dipoleXBar_eq]
  change DominoLefschetz.opUsd n m
      (DominoLefschetz.transposeIdeal hm hn hev I')
      (DominoLefschetz.transposeIdeal hm hn hev J') -
      DominoLefschetz.opUsd m n J' I' =
    ((x'.j : ℤ) - (x'.i : ℤ)) *
      ((DominoLefschetz.dipoleX I' + DominoLefschetz.dipoleYBar J') -
        (DominoLefschetz.dipoleY I' + DominoLefschetz.dipoleXBar J'))
  rw [hJ'_eq]
  exact DominoLefschetz.prop_G1_Usd_discrepancy hm hn hev I' x' hx'

theorem opUsd_not_transpose_covariant_3x4 :
    ∃ (I J : LowerIdeal (dominoLe 3 4)) (tI tJ : LowerIdeal (dominoLe 4 3)),
      IdealCovers I J ∧ IsTransposeIdeal I tI ∧ IsTransposeIdeal J tJ ∧
        opUsd 4 3 tI tJ ≠ opUsd 3 4 J I := by
  obtain ⟨I', J', hcov', hne'⟩ := DominoLefschetz.prop_G1_Usd_not_transpose_covariant_3x4
  let I := (Bridge.dominoIdealEquiv 3 4).symm I'
  let J := (Bridge.dominoIdealEquiv 3 4).symm J'
  let tI := (Bridge.dominoIdealEquiv 4 3).symm
    (DominoLefschetz.transposeIdeal (by decide) (by decide) (by decide) I')
  let tJ := (Bridge.dominoIdealEquiv 4 3).symm
    (DominoLefschetz.transposeIdeal (by decide) (by decide) (by decide) J')
  refine ⟨I, J, tI, tJ, ?_, ?_, ?_, ?_⟩
  · exact (Bridge.dominoIdealEquiv_covers I J).mpr (by simpa [I, J] using hcov')
  · exact (Bridge.isTransposeIdeal_iff (by decide) (by decide) (by decide) I tI).mpr
      (by simp [I, tI])
  · exact (Bridge.isTransposeIdeal_iff (by decide) (by decide) (by decide) J tJ).mpr
      (by simp [J, tJ])
  · rw [Bridge.opUsd_eq, Bridge.opUsd_eq]
    simpa [I, J, tI, tJ] using hne'

theorem domino3_poset_card {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (DominoElem 3 (2 * k)) + 2 = 4 * k := by
  rw [Fintype.card_congr (Bridge.dominoElemEquiv 3 (2 * k)),
    DominoLefschetz.card_dominoPoset_3_2k hk]
  omega

theorem domino3_orderIso_markovWords {k : ℕ} (hk : 2 ≤ k) :
    ∃ f : LowerIdeal (dominoLe 3 (2 * k)) ≃ MarkovWord k,
      (∀ I J, I.1 ⊆ J.1 ↔ markovLe (f I) (f J)) ∧
      (∀ I, markovRank (f I) = (I.1.card : ℤ)) := by
  let f : LowerIdeal (dominoLe 3 (2 * k)) ≃ MarkovWord k :=
    ((Bridge.dominoIdealEquiv 3 (2 * k)).trans
      (DominoLefschetz.prop_E1_orderIso_markovWords hk).toEquiv).trans
      (Bridge.markovWordEquiv k).symm
  have hf : ∀ I : LowerIdeal (dominoLe 3 (2 * k)),
      Bridge.markovWordEquiv k (f I) =
        DominoLefschetz.prop_E1_orderIso_markovWords hk (Bridge.dominoIdealEquiv 3 (2 * k) I) :=
    fun I => (Bridge.markovWordEquiv k).apply_symm_apply _
  refine ⟨f, ?_, ?_⟩
  · intro I J
    rw [Bridge.dominoIdealEquiv_subset_iff, Bridge.markovWordEquiv_le_iff, hf I, hf J]
    exact (DominoLefschetz.prop_E1_orderIso_markovWords hk).map_rel_iff.symm
  · intro I
    rw [Bridge.markovWordEquiv_rank, hf I, DominoLefschetz.prop_E1_rank_eq hk,
      Bridge.dominoIdealEquiv_card]

theorem domino3_orderIso_ternaryWords {k : ℕ} (hk : 2 ≤ k) :
    ∃ f : LowerIdeal (dominoLe 3 (2 * k)) ≃ TernaryWord k,
      (∀ I J, I.1 ⊆ J.1 ↔ ternaryLe (f I) (f J)) ∧
      (∀ I, ternaryCenteredRank (f I) = (I.1.card : ℤ) - (2 * (k : ℤ) - 1)) := by
  let f : LowerIdeal (dominoLe 3 (2 * k)) ≃ TernaryWord k :=
    ((Bridge.dominoIdealEquiv 3 (2 * k)).trans
      (DominoLefschetz.prop_H2_orderIso_ternaryWords hk).toEquiv).trans
      (Bridge.ternaryWordEquiv k).symm
  have hf : ∀ I : LowerIdeal (dominoLe 3 (2 * k)),
      Bridge.ternaryWordEquiv k (f I) =
        DominoLefschetz.prop_H2_orderIso_ternaryWords hk (Bridge.dominoIdealEquiv 3 (2 * k) I) :=
    fun I => (Bridge.ternaryWordEquiv k).apply_symm_apply _
  refine ⟨f, ?_, ?_⟩
  · intro I J
    rw [Bridge.dominoIdealEquiv_subset_iff, Bridge.ternaryWordEquiv_le_iff, hf I, hf J]
    exact (DominoLefschetz.prop_H2_orderIso_ternaryWords hk).map_rel_iff.symm
  · intro I
    rw [Bridge.ternaryWordEquiv_centeredRank, hf I, DominoLefschetz.prop_H2_rank_eq hk,
      Bridge.dominoIdealEquiv_card]

theorem domino3_rank_symmetric {k : ℕ} (hk : 2 ≤ k) {r s : ℕ} (hrs : r + s + 2 = 4 * k) :
    levelCard (dominoLe 3 (2 * k)) r = levelCard (dominoLe 3 (2 * k)) s := by
  rw [Bridge.dominoIdealEquiv_levelCard, Bridge.dominoIdealEquiv_levelCard]
  have hr : r ≤ 4 * k - 2 := by omega
  have hs : s = 4 * k - 2 - r := by omega
  rw [hs]
  exact DominoLefschetz.rank_symmetry_domino3 hk hr

theorem domino3_card_recurrence {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (LowerIdeal (dominoLe 3 (2 * (k + 2)))) +
      Fintype.card (LowerIdeal (dominoLe 3 (2 * k))) =
      4 * Fintype.card (LowerIdeal (dominoLe 3 (2 * (k + 1)))) := by
  rw [Fintype.card_congr (Bridge.dominoIdealEquiv 3 (2 * (k + 2))),
    Fintype.card_congr (Bridge.dominoIdealEquiv 3 (2 * k)),
    Fintype.card_congr (Bridge.dominoIdealEquiv 3 (2 * (k + 1)))]
  exact DominoLefschetz.card_domino3_recurrence hk

theorem domino3_card_values_to_3x16 :
    Fintype.card (LowerIdeal (dominoLe 3 4)) = 11 ∧
    Fintype.card (LowerIdeal (dominoLe 3 6)) = 41 ∧
    Fintype.card (LowerIdeal (dominoLe 3 8)) = 153 ∧
    Fintype.card (LowerIdeal (dominoLe 3 10)) = 571 ∧
    Fintype.card (LowerIdeal (dominoLe 3 12)) = 2131 ∧
    Fintype.card (LowerIdeal (dominoLe 3 14)) = 7953 ∧
    Fintype.card (LowerIdeal (dominoLe 3 16)) = 29681 := by
  obtain ⟨h8, h10, h12, h14, h16⟩ := DominoLefschetz.card_domino3_values_to_3x16
  exact ⟨(Fintype.card_congr (Bridge.dominoIdealEquiv 3 4)).trans DominoLefschetz.card_orderIdeal_3x4,
    (Fintype.card_congr (Bridge.dominoIdealEquiv 3 6)).trans DominoLefschetz.card_orderIdeal_3x6,
    (Fintype.card_congr (Bridge.dominoIdealEquiv 3 8)).trans h8,
    (Fintype.card_congr (Bridge.dominoIdealEquiv 3 10)).trans h10,
    (Fintype.card_congr (Bridge.dominoIdealEquiv 3 12)).trans h12,
    (Fintype.card_congr (Bridge.dominoIdealEquiv 3 14)).trans h14,
    (Fintype.card_congr (Bridge.dominoIdealEquiv 3 16)).trans h16⟩

theorem domino3_rankPoly_recurrence {k : ℕ} (hk : 2 ≤ k) :
    rankPoly (dominoLe 3 (2 * (k + 2))) -
        (1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) *
          rankPoly (dominoLe 3 (2 * (k + 1))) +
        Polynomial.X ^ 4 * rankPoly (dominoLe 3 (2 * k)) =
      -(Polynomial.X ^ (2 * k + 1) * (1 - Polynomial.X ^ 2) ^ 2) := by
  rw [Bridge.rankPoly_domino3_eq_polyR (by omega), Bridge.rankPoly_domino3_eq_polyR (by omega),
    Bridge.rankPoly_domino3_eq_polyR hk]
  exact DominoLefschetz.polyR_second_order_recurrence hk

theorem domino3_rank_unimodal {k : ℕ} (hk : 2 ≤ k) :
    (∀ r : ℕ, r + 1 < 2 * k →
      levelCard (dominoLe 3 (2 * k)) r ≤ levelCard (dominoLe 3 (2 * k)) (r + 1)) ∧
    (∀ r : ℕ, 2 * k ≤ r + 1 → r + 2 < 4 * k →
      levelCard (dominoLe 3 (2 * k)) (r + 1) ≤ levelCard (dominoLe 3 (2 * k)) r) := by
  obtain ⟨hup, hdn⟩ := DominoLefschetz.rank_unimodal_domino3 hk
  refine ⟨fun r hr => ?_, fun r hr1 hr2 => ?_⟩
  · rw [Bridge.dominoIdealEquiv_levelCard, Bridge.dominoIdealEquiv_levelCard]
    exact hup r (by omega)
  · rw [Bridge.dominoIdealEquiv_levelCard, Bridge.dominoIdealEquiv_levelCard]
    exact hdn r (by omega) (by omega)

theorem halfColumn_rankPoly_defect {k : ℕ} (hk : 2 ≤ k) :
    rankPoly (halfColumnLe k) - halfColumnRevPoly k =
      Polynomial.X ^ (2 * k + 1) - Polynomial.X ^ (2 * k - 1) := by
  have hp : rankPoly (halfColumnLe k) = DominoLefschetz.halfColumnPoly k := by
    unfold rankPoly DominoLefschetz.halfColumnPoly
    exact Fintype.sum_equiv (Bridge.halfColumnIdealEquiv k) _ _
      (fun I => by rw [Bridge.halfColumnIdealEquiv_card])
  have hr : halfColumnRevPoly k = DominoLefschetz.halfColumnRevPoly k := by
    unfold halfColumnRevPoly DominoLefschetz.halfColumnRevPoly
    exact Fintype.sum_equiv (Bridge.halfColumnIdealEquiv k) _ _
      (fun I => by rw [Bridge.halfColumnIdealEquiv_card])
  rw [hp, hr]
  exact DominoLefschetz.prop_E2_half_column_defect hk

theorem halfColumn_level_defect {k : ℕ} (hk : 2 ≤ k) {r s : ℕ} (hrs : r + s = 4 * k) :
    (levelCard (halfColumnLe k) r : ℤ) - (levelCard (halfColumnLe k) s : ℤ) =
      (if r = 2 * k + 1 then 1 else 0) - (if r + 1 = 2 * k then 1 else 0) := by
  rw [Bridge.halfColumnIdealEquiv_levelCard, Bridge.halfColumnIdealEquiv_levelCard]
  have hr : r ≤ 4 * k := by omega
  have hs : s = 4 * k - r := by omega
  rw [hs, DominoLefschetz.prop_E2_half_column_level_defect hk hr]
  congr 1
  split_ifs <;> omega

theorem halfColumn_cartanH_trace_eq_two {R : Type} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    Matrix.trace (cartanH (halfColumnLe k) R) = 2 := by
  rw [← Bridge.conjMat_trace (Bridge.halfColumnIdealEquiv k), Bridge.halfColumnIdealEquiv_cartanH R]
  exact DominoLefschetz.halfColumn_trace_cartanH_eq_two hk

theorem halfColumn_no_any_matrix_sl2 {R : Type} [CommRing R] (h2 : (2 : R) ≠ 0)
    {k : ℕ} (hk : 2 ≤ k)
    (E F : Matrix (LowerIdeal (halfColumnLe k)) (LowerIdeal (halfColumnLe k)) R) :
    E * F - F * E ≠ cartanH (halfColumnLe k) R := by
  intro heq
  apply DominoLefschetz.halfColumn_no_sl2_any_matrix h2 hk
    (Bridge.conjMat (Bridge.halfColumnIdealEquiv k) E)
    (Bridge.conjMat (Bridge.halfColumnIdealEquiv k) F)
  rw [← Bridge.conjMat_mul, ← Bridge.conjMat_mul, ← Bridge.conjMat_sub,
    ← Bridge.halfColumnIdealEquiv_cartanH R]
  exact congrArg (Bridge.conjMat (Bridge.halfColumnIdealEquiv k)) heq

theorem halfColumn_no_symmetric_chain_decomp {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ S : Finset (Finset (LowerIdeal (halfColumnLe k))), IsSCD (halfColumnLe k) S := by
  rintro ⟨S, hchains, hdisj, hcov⟩
  let e := Bridge.halfColumnIdealEquiv k
  have hcardP : Fintype.card (HalfColumnElem k) = 4 * k :=
    (Fintype.card_congr (Bridge.halfColumnElemEquiv k)).trans
      (DominoLefschetz.card_halfColumnPoset hk)
  apply DominoLefschetz.halfColumn_no_SCD hk
  refine ⟨S.image (Finset.image e), ?_, ?_, ?_⟩
  · intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hCS, rfl⟩
    obtain ⟨hne, hlin, a, b, hab, hsum, hspan, hbd⟩ := hchains C hCS
    have ha : a ≤ 2 * k := by omega
    have hb : b = 4 * k - a := by omega
    refine ⟨hne.image e, ?_, a, ha, ?_, ?_⟩
    · intro I' hI' J' hJ'
      rcases Finset.mem_image.mp hI' with ⟨I, hIC, rfl⟩
      rcases Finset.mem_image.mp hJ' with ⟨J, hJC, rfl⟩
      rcases hlin I hIC J hJC with hle | hle
      · exact Or.inl ((Bridge.halfColumnIdealEquiv_subset_iff I J).mp hle)
      · exact Or.inr ((Bridge.halfColumnIdealEquiv_subset_iff J I).mp hle)
    · intro r hr1 hr2
      obtain ⟨I, hIC, hIr⟩ := hspan r hr1 (hb ▸ hr2)
      exact ⟨e I, Finset.mem_image_of_mem e hIC, (Bridge.halfColumnIdealEquiv_card I).trans hIr⟩
    · intro I' hI'
      rcases Finset.mem_image.mp hI' with ⟨I, hIC, rfl⟩
      rw [Bridge.halfColumnIdealEquiv_card]
      exact ⟨(hbd I hIC).1, hb ▸ (hbd I hIC).2⟩
  · intro C₁' hC₁' C₂' hC₂' hne
    rcases Finset.mem_image.mp hC₁' with ⟨C₁, hC₁S, rfl⟩
    rcases Finset.mem_image.mp hC₂' with ⟨C₂, hC₂S, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr fun I' h1 h2 => ?_
    rcases Finset.mem_image.mp h1 with ⟨I₁, hI₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨I₂, hI₂, heq⟩
    have hIeq : I₁ = I₂ := e.injective heq.symm
    exact Finset.disjoint_left.mp (hdisj C₁ hC₁S C₂ hC₂S hCne) hI₁ (hIeq ▸ hI₂)
  · intro I'
    obtain ⟨C, hCS, hIC⟩ := hcov (e.symm I')
    refine ⟨C.image e, Finset.mem_image_of_mem _ hCS, ?_⟩
    rw [← e.apply_symm_apply I']
    exact Finset.mem_image_of_mem e hIC

theorem domino3_no_tau_paired_SCD {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ S : Finset (Finset (LowerIdeal (dominoLe 3 (2 * k)))), IsTauPairedSCD S := by
  rintro ⟨S, ⟨hchains, hdisj, hcov⟩, htau⟩
  let e := Bridge.dominoIdealEquiv 3 (2 * k)
  have hcardP : Fintype.card (DominoElem 3 (2 * k)) = 4 * k - 2 :=
    (Fintype.card_congr (Bridge.dominoElemEquiv 3 (2 * k))).trans
      (DominoLefschetz.card_dominoPoset_3_2k hk)
  apply DominoLefschetz.theorem_H1_no_tau_paired_SCD hk
  refine ⟨S.image (Finset.image e), ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hCS, rfl⟩
    obtain ⟨hne, hlin, a, b, hab, hsum, hspan, hbd⟩ := hchains C hCS
    have ha : a ≤ 2 * k - 1 := by omega
    have hb : b = 4 * k - 2 - a := by omega
    refine ⟨hne.image e, ?_, a, ha, ?_, ?_⟩
    · intro I' hI' J' hJ'
      rcases Finset.mem_image.mp hI' with ⟨I, hIC, rfl⟩
      rcases Finset.mem_image.mp hJ' with ⟨J, hJC, rfl⟩
      rcases hlin I hIC J hJC with hle | hle
      · exact Or.inl ((Bridge.dominoIdealEquiv_subset_iff I J).mp hle)
      · exact Or.inr ((Bridge.dominoIdealEquiv_subset_iff J I).mp hle)
    · intro r hr1 hr2
      obtain ⟨I, hIC, hIr⟩ := hspan r hr1 (hb ▸ hr2)
      exact ⟨e I, Finset.mem_image_of_mem e hIC, (Bridge.dominoIdealEquiv_card I).trans hIr⟩
    · intro I' hI'
      rcases Finset.mem_image.mp hI' with ⟨I, hIC, rfl⟩
      rw [Bridge.dominoIdealEquiv_card]
      exact ⟨(hbd I hIC).1, hb ▸ (hbd I hIC).2⟩
  · intro C₁' hC₁' C₂' hC₂' hne
    rcases Finset.mem_image.mp hC₁' with ⟨C₁, hC₁S, rfl⟩
    rcases Finset.mem_image.mp hC₂' with ⟨C₂, hC₂S, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr fun I' h1 h2 => ?_
    rcases Finset.mem_image.mp h1 with ⟨I₁, hI₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨I₂, hI₂, heq⟩
    have hIeq : I₁ = I₂ := e.injective heq.symm
    exact Finset.disjoint_left.mp (hdisj C₁ hC₁S C₂ hC₂S hCne) hI₁ (hIeq ▸ hI₂)
  · intro I'
    obtain ⟨C, hCS, hIC⟩ := hcov (e.symm I')
    refine ⟨C.image e, Finset.mem_image_of_mem _ hCS, ?_⟩
    rw [← e.apply_symm_apply I']
    exact Finset.mem_image_of_mem e hIC
  · intro C₁ hC₁
    rcases Finset.mem_image.mp hC₁ with ⟨C, hCS, rfl⟩
    obtain ⟨C', hC'S, hpair⟩ := htau C hCS
    have heq : (C.image e).image (DominoLefschetz.domino3Tau hk) = C'.image e := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨I, hIC, rfl⟩, rfl⟩
        let J := e.symm (DominoLefschetz.domino3Tau hk (e I))
        have hIJ : IsDomino3Tau I J := (Bridge.isDomino3Tau_iff hk I J).mpr (by simp [J, e])
        exact ⟨J, (hpair I J hIJ).mp hIC, by simp [J]⟩
      · rintro ⟨J, hJC', rfl⟩
        let I := e.symm (DominoLefschetz.domino3Tau hk (e J))
        have hIJ : IsDomino3Tau I J := by
          rw [Bridge.isDomino3Tau_iff hk I J]
          simp [I, e, Bridge.domino3Tau_involutive]
        exact ⟨e I, ⟨I, (hpair I J hIJ).mpr hJC', rfl⟩,
          by simp [I, e, Bridge.domino3Tau_involutive]⟩
    rw [heq]
    exact Finset.mem_image_of_mem _ hC'S

theorem signed_cover_sl2_witness_3x4 :
    ∃ E F : Matrix (LowerIdeal (dominoLe 3 4)) (LowerIdeal (dominoLe 3 4)) ℚ,
      IsCoverSl2Triple E F ∧
        cartanH (dominoLe 3 4) ℚ * E - E * cartanH (dominoLe 3 4) ℚ = (2 : ℚ) • E ∧
        cartanH (dominoLe 3 4) ℚ * F - F * cartanH (dominoLe 3 4) ℚ = (-2 : ℚ) • F ∧
        (∀ I J : LowerIdeal (dominoLe 3 4), IdealCovers I J →
          ∃ k : ℤ, k ≠ 0 ∧ edgeProd E F I J = (k : ℚ)) ∧
        (∀ I J : LowerIdeal (dominoLe 3 4), IdealCovers I J →
          edgeProd E F I J ∈ ({-8, -2, 2, 6, 8, 18} : Finset ℚ)) ∧
        (∃ I J : LowerIdeal (dominoLe 3 4), IdealCovers I J ∧ edgeProd E F I J < 0) := by
  obtain ⟨E', F', htriple', hHE', hHF', hint', hset', hneg'⟩ :=
    DominoLefschetz.signed_sl2_witness_3x4
  let e := Bridge.dominoIdealEquiv 3 4
  let E := Bridge.conjMat e.symm E'
  let F := Bridge.conjMat e.symm F'
  have hH_symm : Bridge.conjMat e.symm (DominoLefschetz.cartanH (DominoLefschetz.DominoPoset 3 4) ℚ) =
      cartanH (dominoLe 3 4) ℚ := by
    rw [← Bridge.dominoIdealEquiv_cartanH ℚ, Bridge.conjMat_symm_conjMat]
  refine ⟨E, F, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro I J hne
    exact (Bridge.dominoIdealEquiv_covers J I).mpr (htriple'.1 _ _ hne)
  · intro I J hne
    exact (Bridge.dominoIdealEquiv_covers I J).mpr (htriple'.2.1 _ _ hne)
  · have hcomm' : E' * F' - F' * E' = DominoLefschetz.cartanH (DominoLefschetz.DominoPoset 3 4) ℚ :=
      (DominoLefschetz.isCommutatorH_iff_eq_cartanH E' F').mp htriple'.2.2
    have h1 := congrArg (Bridge.conjMat e.symm) hcomm'
    rw [Bridge.conjMat_sub, Bridge.conjMat_mul, Bridge.conjMat_mul, hH_symm] at h1
    exact h1
  · have h1 := congrArg (Bridge.conjMat e.symm) hHE'
    rw [Bridge.conjMat_sub, Bridge.conjMat_mul, Bridge.conjMat_mul, Bridge.conjMat_smul, hH_symm] at h1
    exact h1
  · have h1 := congrArg (Bridge.conjMat e.symm) hHF'
    rw [Bridge.conjMat_sub, Bridge.conjMat_mul, Bridge.conjMat_mul, Bridge.conjMat_smul, hH_symm] at h1
    exact h1
  · intro I J hcov
    exact hint' _ _ ((Bridge.dominoIdealEquiv_covers I J).mp hcov)
  · intro I J hcov
    exact hset' _ _ ((Bridge.dominoIdealEquiv_covers I J).mp hcov)
  · obtain ⟨I', J', hcov', hlt'⟩ := hneg'
    refine ⟨e.symm I', e.symm J', (Bridge.dominoIdealEquiv_covers _ _).mpr (by simpa [e] using hcov'), ?_⟩
    simpa [E, F, edgeProd, DominoLefschetz.edgeProd, Bridge.conjMat, e] using hlt'

theorem even_rect_rank1_asymmetry {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    levelCard (dominoLe (2 * a) (2 * b)) 1 = b - a ∧
    levelCard (dominoLe (2 * a) (2 * b)) (Fintype.card (DominoElem (2 * a) (2 * b)) - 1) =
      b - a + 1 ∧
    levelCard (dominoLe (2 * a) (2 * b)) 1 ≠
      levelCard (dominoLe (2 * a) (2 * b)) (Fintype.card (DominoElem (2 * a) (2 * b)) - 1) := by
  obtain ⟨h1, hN1⟩ := DominoLefschetz.evenRect_rank1_asymmetry ha hab
  have hcard : Fintype.card (DominoElem (2 * a) (2 * b)) =
      Fintype.card (DominoLefschetz.DominoPoset (2 * a) (2 * b)) :=
    Fintype.card_congr (Bridge.dominoElemEquiv (2 * a) (2 * b))
  rw [Bridge.dominoIdealEquiv_levelCard, Bridge.dominoIdealEquiv_levelCard, hcard, h1, hN1]
  exact ⟨rfl, rfl, by omega⟩

theorem even_rect_no_sl2_triple {K : Type} [Field K] [CharZero K]
    {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    ¬ ∃ E F : Matrix (LowerIdeal (dominoLe (2 * a) (2 * b)))
        (LowerIdeal (dominoLe (2 * a) (2 * b))) K,
      E * F - F * E = cartanH (dominoLe (2 * a) (2 * b)) K ∧
      cartanH (dominoLe (2 * a) (2 * b)) K * E - E * cartanH (dominoLe (2 * a) (2 * b)) K =
        (2 : K) • E ∧
      cartanH (dominoLe (2 * a) (2 * b)) K * F - F * cartanH (dominoLe (2 * a) (2 * b)) K =
        (-2 : K) • F := by
  rintro ⟨E, F, hEF, hHE, hHF⟩
  let e := Bridge.dominoIdealEquiv (2 * a) (2 * b)
  apply DominoLefschetz.evenRect_no_sl2_triple (K := K) ha hab
  refine ⟨Bridge.conjMat e E, Bridge.conjMat e F, ?_, ?_, ?_⟩
  · rw [← Bridge.dominoIdealEquiv_cartanH K, ← Bridge.conjMat_mul, ← Bridge.conjMat_mul,
      ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat e) hEF
  · rw [← Bridge.dominoIdealEquiv_cartanH K, ← Bridge.conjMat_mul, ← Bridge.conjMat_mul,
      ← Bridge.conjMat_sub, ← Bridge.conjMat_smul]
    exact congrArg (Bridge.conjMat e) hHE
  · rw [← Bridge.dominoIdealEquiv_cartanH K, ← Bridge.conjMat_mul, ← Bridge.conjMat_mul,
      ← Bridge.conjMat_sub, ← Bridge.conjMat_smul]
    exact congrArg (Bridge.conjMat e) hHF

theorem squareRule_cube3_squared_cross_ratio {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    {R : Type} [CommRing R] [IsDomain R]
    {π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R}
    (hsq : SatisfiesSquareRule π)
    (hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → π I J ≠ 0)
    (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) {C : Finset P} (hC : ∀ w ∈ C, IsAddable K₀ w)
    {x y z : P} (hxC : x ∈ C) (hyC : y ∈ C) (hzC : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (π (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
      π (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x})) ^ 2 =
    (π (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
      π (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) ^ 2 := by
  let π' : DominoLefschetz.OrderIdeal P → DominoLefschetz.OrderIdeal P → R :=
    fun I J => π ((Bridge.abstractIdealEquiv P).symm I) ((Bridge.abstractIdealEquiv P).symm J)
  have hsq' : DominoLefschetz.IdealSquareRule π' :=
    (Bridge.abstractIdealEquiv_satisfiesSquareRule π).mp hsq
  have hnz' : ∀ I J : DominoLefschetz.OrderIdeal P,
      DominoLefschetz.OrderIdeal.Covers I J → π' I J ≠ 0 := fun I J hcov => hnz _ _ hcov
  have hC' : ∀ w ∈ C, (Bridge.abstractIdealEquiv P K₀).addable w :=
    fun w hw => (Bridge.abstractIdealEquiv_addable K₀ w).mp (hC w hw)
  exact DominoLefschetz.squareRule_cube3_squared (P := P) (R := R) hsq' hnz'
    (Bridge.abstractIdealEquiv P K₀) hC' hxC hyC hzC hxy hxz hyz

theorem b3_squareRule_sharpness {R : Type} [CommRing R] [IsDomain R] (h2 : (-1 : R) ≠ 1) :
    (∀ I J : LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop),
      IdealCovers I J → b3SignVal R I J ≠ 0) ∧
    SatisfiesSquareRule (b3SignVal R) ∧
    (∃ (K₀ : LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)) (C : Finset B3Elem)
        (hC : ∀ w ∈ C, IsAddable K₀ w) (x y z : B3Elem),
      x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      b3SignVal R (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
        b3SignVal R (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) ≠
      b3SignVal R (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
        b3SignVal R (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) ∧
    (∀ c : R, c ≠ 0 →
      ¬ ∃ E F : Matrix (LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop))
          (LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)) R,
        IsCoverSl2Triple E F ∧
          ∀ I J : LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop),
            IdealCovers I J → edgeProd E F I J = c * b3SignVal R I J) := by
  obtain ⟨hnz, hsq, ⟨K₀', C, hC', x, y, z, hxC, hyC, hzC, hxy, hxz, hyz, hfail⟩, hnolift⟩ :=
    DominoLefschetz.b3_squareRule_sharpness_ideal h2
  refine ⟨fun I J hcov => hnz (Bridge.abstractIdealEquiv B3Elem I) (Bridge.abstractIdealEquiv B3Elem J) hcov,
    (Bridge.abstractIdealEquiv_satisfiesSquareRule (b3SignVal R)).mpr hsq,
    ⟨(Bridge.abstractIdealEquiv B3Elem).symm K₀', C,
      fun w hw => (Bridge.abstractIdealEquiv_addable _ w).mpr (hC' w hw),
      x, y, z, hxC, hyC, hzC, hxy, hxz, hyz, hfail⟩, ?_⟩
  rintro c hc ⟨E, F, htriple, hlift⟩
  let E' := Bridge.conjMat (Bridge.abstractIdealEquiv B3Elem) E
  let F' := Bridge.conjMat (Bridge.abstractIdealEquiv B3Elem) F
  apply hnolift c hc
  refine ⟨E', F', ⟨fun I J hne => htriple.1 _ _ hne, fun I J hne => htriple.2.1 _ _ hne, ?_⟩, ?_⟩
  · rw [DominoLefschetz.isCommutatorH_iff_eq_cartanH, ← Bridge.abstractIdealEquiv_cartanH R,
      ← Bridge.conjMat_mul, ← Bridge.conjMat_mul, ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat (Bridge.abstractIdealEquiv B3Elem)) htriple.2.2
  · intro I J hcov
    exact hlift _ _ hcov

theorem squareRuleParam_spec {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R] [IsDomain R] :
    (∀ (f : P → R) (r : P → P → R),
      (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y * r y x = 1) →
      SatisfiesSquareRule (squareRuleParam f r) ∧
        ((∀ x : P, f x ≠ 0) → (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0) →
          ∀ I J : LowerIdeal (· ≤ · : P → P → Prop),
            IdealCovers I J → squareRuleParam f r I J ≠ 0)) ∧
    (∀ (f₁ f₂ : P → R) (r₁ r₂ : P → P → R),
      (∀ x : P, f₁ x ≠ 0) → (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r₁ x y ≠ 0) →
      (∀ I J : LowerIdeal (· ≤ · : P → P → Prop),
        IdealCovers I J → squareRuleParam f₁ r₁ I J = squareRuleParam f₂ r₂ I J) →
      (∀ x : P, f₁ x = f₂ x) ∧
        (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r₁ x y = r₂ x y)) := by
  obtain ⟨hsound, hinj⟩ := DominoLefschetz.idealPhi_sound_and_inj (P := P) (R := R)
  have hphi_eq : ∀ (f : P → R) (r : P → P → R),
      (fun I J => squareRuleParam f r ((Bridge.abstractIdealEquiv P).symm I)
        ((Bridge.abstractIdealEquiv P).symm J)) = DominoLefschetz.idealPhi f r := fun f r =>
    funext fun I => funext fun J =>
      (Bridge.abstractIdealEquiv_squareRuleParam f r
        ((Bridge.abstractIdealEquiv P).symm I) ((Bridge.abstractIdealEquiv P).symm J))
  refine ⟨fun f r hsym => ?_, fun f₁ f₂ r₁ r₂ hf₁ hr₁ heq => ?_⟩
  · obtain ⟨hsq, hnz⟩ := hsound f r hsym
    refine ⟨(Bridge.abstractIdealEquiv_satisfiesSquareRule (squareRuleParam f r)).mpr ?_,
      fun hf hr I J hcov => ?_⟩
    · rw [hphi_eq]; exact hsq
    · rw [Bridge.abstractIdealEquiv_squareRuleParam]
      exact hnz hf hr (Bridge.abstractIdealEquiv P I) (Bridge.abstractIdealEquiv P J) hcov
  · exact hinj f₁ f₂ r₁ r₂ hf₁ hr₁ (fun I J hcov => by
      have h := heq ((Bridge.abstractIdealEquiv P).symm I) ((Bridge.abstractIdealEquiv P).symm J) hcov
      rwa [Bridge.abstractIdealEquiv_squareRuleParam, Bridge.abstractIdealEquiv_squareRuleParam] at h)

theorem squareRule_sq_factors_through_phi {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [Field R]
    {π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R}
    (hsq : SatisfiesSquareRule π)
    (hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → π I J ≠ 0) :
    ∃ (f : P → R) (r : P → P → R),
      (∀ x : P, f x ≠ 0) ∧
      (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0 ∧ r x y * r y x = 1) ∧
      ∀ I J : LowerIdeal (· ≤ · : P → P → Prop),
        IdealCovers I J → (π I J) ^ 2 = squareRuleParam f r I J := by
  obtain ⟨f, r, hf, hr, hfac⟩ := DominoLefschetz.squareRule_sq_factors (P := P) (R := R)
    ((Bridge.abstractIdealEquiv_satisfiesSquareRule π).mp hsq) (fun I J hcov => hnz _ _ hcov)
  exact ⟨f, r, hf, hr, fun I J hcov => by
    rw [Bridge.abstractIdealEquiv_squareRuleParam]
    exact hfac (Bridge.abstractIdealEquiv P I) (Bridge.abstractIdealEquiv P J) hcov⟩

theorem squareRule_pos_factors_through_phi {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R}
    (hsq : SatisfiesSquareRule π)
    (hpos : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → 0 < π I J) :
    ∃ (f : P → R) (r : P → P → R),
      (∀ x : P, 0 < f x) ∧
      (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → 0 < r x y ∧ r x y * r y x = 1) ∧
      ∀ I J : LowerIdeal (· ≤ · : P → P → Prop),
        IdealCovers I J → π I J = squareRuleParam f r I J := by
  obtain ⟨f, r, hf, hr, hfac⟩ := DominoLefschetz.squareRule_pos_factors (P := P) (R := R)
    ((Bridge.abstractIdealEquiv_satisfiesSquareRule π).mp hsq) (fun I J hcov => hpos _ _ hcov)
  exact ⟨f, r, hf, hr, fun I J hcov => by
    rw [Bridge.abstractIdealEquiv_squareRuleParam]
    exact hfac (Bridge.abstractIdealEquiv P I) (Bridge.abstractIdealEquiv P J) hcov⟩

theorem coverSl2_edgeProd_factors_through_phi {P : Type} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [Field R]
    {E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R}
    (htriple : IsCoverSl2Triple E F)
    (hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → edgeProd E F I J ≠ 0) :
    ∃ (f : P → R) (r : P → P → R),
      (∀ x : P, f x ≠ 0) ∧
      (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0 ∧ r x y * r y x = 1) ∧
      ∀ I J : LowerIdeal (· ≤ · : P → P → Prop),
        IdealCovers I J → edgeProd E F I J = squareRuleParam f r I J := by
  let E' := Bridge.conjMat (Bridge.abstractIdealEquiv P) E
  let F' := Bridge.conjMat (Bridge.abstractIdealEquiv P) F
  have htriple' : DominoLefschetz.IsCoverSl2Triple E' F' := by
    refine ⟨fun I J hne => htriple.1 _ _ hne, fun I J hne => htriple.2.1 _ _ hne, ?_⟩
    rw [DominoLefschetz.isCommutatorH_iff_eq_cartanH, ← Bridge.abstractIdealEquiv_cartanH R,
      ← Bridge.conjMat_mul, ← Bridge.conjMat_mul, ← Bridge.conjMat_sub]
    exact congrArg (Bridge.conjMat (Bridge.abstractIdealEquiv P)) htriple.2.2
  obtain ⟨f, r, hf, hr, hfac⟩ := DominoLefschetz.coverSl2_edgeProd_factors (P := P) (R := R)
    htriple' (fun I J hcov => hnz _ _ hcov)
  exact ⟨f, r, hf, hr, fun I J hcov => by
    rw [Bridge.abstractIdealEquiv_squareRuleParam]
    exact hfac (Bridge.abstractIdealEquiv P I) (Bridge.abstractIdealEquiv P J) hcov⟩

theorem dipole_transpose_swap {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m))
    (htI : IsTransposeIdeal I tI) (htJ : IsTransposeIdeal J tJ) :
    dipoleX tI = dipoleYBar I ∧ dipoleY tI = dipoleXBar I ∧
    dipoleXBar tI = dipoleY I ∧ dipoleYBar tI = dipoleX I ∧
    dipoleD tJ tI = dipoleDBar I J ∧ dipoleDBar tJ tI = dipoleD I J := by
  have heqI := (Bridge.isTransposeIdeal_iff hm hn hev I tI).mp htI
  have heqJ := (Bridge.isTransposeIdeal_iff hm hn hev J tJ).mp htJ
  rw [Bridge.dipoleX_eq, Bridge.dipoleY_eq, Bridge.dipoleXBar_eq, Bridge.dipoleYBar_eq,
    Bridge.dipoleX_eq, Bridge.dipoleY_eq, Bridge.dipoleXBar_eq, Bridge.dipoleYBar_eq,
    Bridge.dipoleD_eq, Bridge.dipoleDBar_eq, Bridge.dipoleD_eq, Bridge.dipoleDBar_eq,
    heqI, heqJ]
  obtain ⟨hD, hDB⟩ := DominoLefschetz.idealDipole_transpose_swap hm hn hev
    (Bridge.dominoIdealEquiv m n I) (Bridge.dominoIdealEquiv m n J)
  exact ⟨DominoLefschetz.dipoleX_transpose hm hn hev _,
    DominoLefschetz.dipoleY_transpose hm hn hev _,
    DominoLefschetz.dipoleXBar_transpose hm hn hev _,
    DominoLefschetz.dipoleYBar_transpose hm hn hev _, hD, hDB⟩

theorem opUlin_coboundary_identity (m n : ℕ) :
    (∀ (I J : LowerIdeal (dominoLe m n)) (x : DominoElem m n),
      x ∉ I.1 → J.1 = insert x I.1 →
      opUlin m n J I =
        1 + (x.1.1.1 : ℤ) * ((∑ z : DominoElem m n, (z.1.1.1 : ℤ)) - (x.1.1.1 : ℤ)) +
          (x.1.2.1.1 : ℤ) * ((∑ z : DominoElem m n, (z.1.2.1.1 : ℤ)) - (x.1.2.1.1 : ℤ))) ∧
    (∃ a : DominoElem m n → ℚˣ,
      ∀ J I : LowerIdeal (dominoLe m n),
        (opUlin m n J I : ℚ) = weightedU (dominoLe m n) a J I) ∧
    (∃ v : LowerIdeal (dominoLe 4 4) → ℚ, v ≠ 0 ∧ (∀ I, I.1.card ≠ 4 → v I = 0) ∧
      Matrix.mulVec (((opUlin 4 4).map (Int.cast : ℤ → ℚ)) ^ 2) v = 0) ∧
    (∃ v : LowerIdeal (dominoLe 4 4) → ℚ, v ≠ 0 ∧ (∀ I, I.1.card ≠ 2 → v I = 0) ∧
      Matrix.mulVec (((opUlin 4 4).map (Int.cast : ℤ → ℚ)) ^ 6) v = 0) := by
  have hcob_all : ∀ (p q : ℕ) (I J : LowerIdeal (dominoLe p q)) (x : DominoElem p q),
      x ∉ I.1 → J.1 = insert x I.1 →
      opUlin p q J I =
        1 + (x.1.1.1 : ℤ) * ((∑ z : DominoElem p q, (z.1.1.1 : ℤ)) - (x.1.1.1 : ℤ)) +
          (x.1.2.1.1 : ℤ) * ((∑ z : DominoElem p q, (z.1.2.1.1 : ℤ)) - (x.1.2.1.1 : ℤ)) := by
    intro p q I J x hx hJ
    have hcov : IdealCovers I J := by
      refine ⟨by rw [hJ]; exact Finset.ssubset_insert hx, ?_⟩
      rw [hJ, Finset.card_insert_of_notMem hx]
    unfold opUlin
    simp only [hcov, ↓reduceIte, Bridge.dipoleD_eq, Bridge.dipoleDBar_eq]
    have hx' : Bridge.dominoElemEquiv p q x ∉ (Bridge.dominoIdealEquiv p q I).carrier :=
      fun hm => hx ((Bridge.dominoIdealEquiv_mem I x).mp hm)
    have hJ' : (Bridge.dominoIdealEquiv p q J).carrier =
        insert (Bridge.dominoElemEquiv p q x) (Bridge.dominoIdealEquiv p q I).carrier := by
      ext y
      change y ∈ J.1.map (Bridge.dominoElemEquiv p q).toEmbedding ↔
        y ∈ insert (Bridge.dominoElemEquiv p q x) (I.1.map (Bridge.dominoElemEquiv p q).toEmbedding)
      rw [hJ]
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert]
      constructor
      · rintro ⟨z, rfl | hzI, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨z, hzI, rfl⟩
      · rintro (rfl | ⟨z, hzI, rfl⟩)
        · exact ⟨x, Or.inl rfl, rfl⟩
        · exact ⟨z, Or.inr hzI, rfl⟩
    rw [DominoLefschetz.idealDipole_lin_coboundary _ _ (Bridge.dominoElemEquiv p q x) hx' hJ']
    have hsi : (∑ z : DominoLefschetz.DominoPoset p q, (z.i : ℤ)) =
        ∑ z : DominoElem p q, (z.1.1.1 : ℤ) :=
      (Fintype.sum_equiv (Bridge.dominoElemEquiv p q) _ _ (fun _ => rfl)).symm
    have hsj : (∑ z : DominoLefschetz.DominoPoset p q, (z.j : ℤ)) =
        ∑ z : DominoElem p q, (z.1.2.1.1 : ℤ) :=
      (Fintype.sum_equiv (Bridge.dominoElemEquiv p q) _ _ (fun _ => rfl)).symm
    rw [hsi, hsj]
    rfl
  have hex_unit : ∀ p q : ℕ, ∃ a : DominoElem p q → ℚˣ,
      ∀ J I : LowerIdeal (dominoLe p q), (opUlin p q J I : ℚ) = weightedU (dominoLe p q) a J I := by
    intro p q
    let wVal : DominoElem p q → ℤ := fun x =>
      1 + (x.1.1.1 : ℤ) * ((∑ z : DominoElem p q, (z.1.1.1 : ℤ)) - (x.1.1.1 : ℤ)) +
        (x.1.2.1.1 : ℤ) * ((∑ z : DominoElem p q, (z.1.2.1.1 : ℤ)) - (x.1.2.1.1 : ℤ))
    have hw_pos : ∀ x : DominoElem p q, 1 ≤ wVal x := by
      intro x
      have h1 : (x.1.1.1 : ℤ) ≤ ∑ z : DominoElem p q, (z.1.1.1 : ℤ) :=
        Finset.single_le_sum (f := fun z : DominoElem p q => (z.1.1.1 : ℤ))
          (fun z _ => Int.natCast_nonneg z.1.1.1) (Finset.mem_univ x)
      have h2 : (x.1.2.1.1 : ℤ) ≤ ∑ z : DominoElem p q, (z.1.2.1.1 : ℤ) :=
        Finset.single_le_sum (f := fun z : DominoElem p q => (z.1.2.1.1 : ℤ))
          (fun z _ => Int.natCast_nonneg z.1.2.1.1) (Finset.mem_univ x)
      have hp1 : 0 ≤ (x.1.1.1 : ℤ) * ((∑ z : DominoElem p q, (z.1.1.1 : ℤ)) - (x.1.1.1 : ℤ)) :=
        mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr h1)
      have hp2 : 0 ≤ (x.1.2.1.1 : ℤ) * ((∑ z : DominoElem p q, (z.1.2.1.1 : ℤ)) - (x.1.2.1.1 : ℤ)) :=
        mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr h2)
      dsimp only [wVal]
      omega
    let a : DominoElem p q → ℚˣ := fun x =>
      Units.mk0 ((wVal x : ℤ) : ℚ) (Int.cast_ne_zero.mpr (by have := hw_pos x; omega))
    refine ⟨a, fun J I => ?_⟩
    by_cases hcov : IdealCovers I J
    · have hcov' := (Bridge.dominoIdealEquiv_covers I J).mp hcov
      obtain ⟨x', hx', hJ'⟩ := DominoLefschetz.OrderIdeal.covers_iff_exists_addable.mp hcov'
      let x : DominoElem p q := (Bridge.dominoElemEquiv p q).symm x'
      have hx_not : x ∉ I.1 := fun hm =>
        hx'.1 (by simpa [x] using (Bridge.dominoIdealEquiv_mem I x).mpr hm)
      have hJ_ins : J.1 = insert x I.1 := by
        ext z
        rw [← Bridge.dominoIdealEquiv_mem J z, Finset.mem_insert,
          ← Bridge.dominoIdealEquiv_mem I z]
        change Bridge.dominoElemEquiv p q z ∈ (Bridge.dominoIdealEquiv p q J).carrier ↔ _
        rw [hJ', Finset.mem_insert]
        constructor
        · rintro (heq | hzI)
          · exact Or.inl ((Bridge.dominoElemEquiv p q).injective (by simpa [x] using heq))
          · exact Or.inr hzI
        · rintro (rfl | hzI)
          · exact Or.inl (by simp [x])
          · exact Or.inr hzI
      have hsdiff : J.1 \ I.1 = {x} := by
        ext z; rw [hJ_ins]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, by rw [h]; exact hx_not⟩⟩
      rw [hcob_all p q I J x hx_not hJ_ins]
      unfold weightedU
      simp only [hcov, ↓reduceIte, hsdiff, Finset.prod_singleton, a, Units.val_mk0, wVal]
    · simp [opUlin, weightedU, hcov]
  obtain ⟨a4, ha4⟩ := hex_unit 4 4
  have hmat4 : (opUlin 4 4).map (Int.cast : ℤ → ℚ) = weightedU (dominoLe 4 4) a4 :=
    Matrix.ext ha4
  obtain ⟨hker4, hker2⟩ := no_plaquette_HL_4x4 (R := ℚ) a4
  rw [← hmat4] at hker4 hker2
  exact ⟨hcob_all m n, hex_unit m n, hker4, hker2⟩

theorem opUsdx_opUsdp_transpose_covariant {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hev : Even (m * n)) :
    (∀ (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m)),
      IsTransposeIdeal I tI → IsTransposeIdeal J tJ →
      opUsdx n m tI tJ = opUsdx m n J I ∧ opUsdp n m tI tJ = opUsdp m n J I) ∧
    (∃ (I J : LowerIdeal (dominoLe 3 4)) (tI tJ : LowerIdeal (dominoLe 4 3)),
      IdealCovers I J ∧ IsTransposeIdeal I tI ∧ IsTransposeIdeal J tJ ∧
        opUdip 4 3 tI tJ ≠ opUdip 3 4 J I) := by
  constructor
  · intro I J tI tJ htI htJ
    have hswap := dipole_transpose_swap hm hn hev I J tI tJ htI htJ
    have heqI := (Bridge.isTransposeIdeal_iff hm hn hev I tI).mp htI
    have heqJ := (Bridge.isTransposeIdeal_iff hm hn hev J tJ).mp htJ
    have hcov_iff : IdealCovers tJ tI ↔ IdealCovers I J := by
      rw [Bridge.dominoIdealEquiv_covers, Bridge.dominoIdealEquiv_covers, heqI, heqJ]
      exact DominoLefschetz.transposeIdeal_covers hm hn hev _ _
    constructor
    · unfold opUsdx
      by_cases hcov : IdealCovers I J
      · simp only [hcov, hcov_iff.mpr hcov, ↓reduceIte, hswap.2.2.2.2.1, hswap.2.2.2.2.2]
        ring
      · simp only [hcov, mt hcov_iff.mp hcov, ↓reduceIte]
    · unfold opUsdp
      by_cases hcov : IdealCovers I J
      · simp only [hcov, hcov_iff.mpr hcov, ↓reduceIte, hswap.2.2.2.2.1, hswap.2.2.2.2.2]
        ring
      · simp only [hcov, mt hcov_iff.mp hcov, ↓reduceIte]
  · obtain ⟨I', J', hcov', hne'⟩ := DominoLefschetz.idealUdip_not_transpose_covariant_3x4
    let I := (Bridge.dominoIdealEquiv 3 4).symm I'
    let J := (Bridge.dominoIdealEquiv 3 4).symm J'
    let tI := (Bridge.dominoIdealEquiv 4 3).symm
      (DominoLefschetz.transposeIdeal (by decide) (by decide) (by decide) I')
    let tJ := (Bridge.dominoIdealEquiv 4 3).symm
      (DominoLefschetz.transposeIdeal (by decide) (by decide) (by decide) J')
    have hcovIJ : IdealCovers I J :=
      (Bridge.dominoIdealEquiv_covers I J).mpr (by simpa [I, J] using hcov')
    have htI : IsTransposeIdeal I tI :=
      (Bridge.isTransposeIdeal_iff (by decide) (by decide) (by decide) I tI).mpr (by simp [I, tI])
    have htJ : IsTransposeIdeal J tJ :=
      (Bridge.isTransposeIdeal_iff (by decide) (by decide) (by decide) J tJ).mpr (by simp [J, tJ])
    have hcov_tr : IdealCovers tJ tI := by
      rw [Bridge.dominoIdealEquiv_covers,
        (Bridge.isTransposeIdeal_iff (by decide) (by decide) (by decide) I tI).mp htI,
        (Bridge.isTransposeIdeal_iff (by decide) (by decide) (by decide) J tJ).mp htJ]
      exact (DominoLefschetz.transposeIdeal_covers (by decide) (by decide) (by decide) _ _).mpr
        ((Bridge.dominoIdealEquiv_covers I J).mp hcovIJ)
    refine ⟨I, J, tI, tJ, hcovIJ, htI, htJ, ?_⟩
    unfold opUdip
    simp only [hcovIJ, hcov_tr, ↓reduceIte, Bridge.dipoleD_eq]
    simpa [I, J, tI, tJ] using hne'

theorem transfer_sl2_chevalley_and_hw11_generators :
    (sl2E1 * sl2F1 - sl2F1 * sl2E1 = sl2H1 ∧
     sl2H1 * sl2E1 - sl2E1 * sl2H1 = (2 : ℤ) • sl2E1 ∧
     sl2H1 * sl2F1 - sl2F1 * sl2H1 = (-2 : ℤ) • sl2F1) ∧
    (∀ {K : Type} [CommRing K] (a0 a1 a2 b0 b1 b2 c0 c1 : K) (g : Fin 12)
        (p : Fin 12 × Fin 12 × Fin 12),
      applyE3 (transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g) p = 0 ∧
      (transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g p ≠ 0 →
        v1Weight p.1 + v1Weight p.2.1 + v1Weight p.2.2 = 10)) :=
  ⟨DominoLefschetz.transfer_sl2_chevalley,
   fun a0 a1 a2 b0 b1 b2 c0 c1 g p =>
     DominoLefschetz.transfer_gen11_hw_and_weight a0 a1 a2 b0 b1 b2 c0 c1 g p⟩

theorem transfer_M5_generators_linearIndependent {K : Type} [CommRing K] [IsDomain K] [CharZero K]
    (a0 a1 a2 b0 b1 b2 c0 c1 : K)
    (ha : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0)
    (hb : b0 ≠ 0 ∨ b1 ≠ 0 ∨ b2 ≠ 0)
    (hc : c0 ≠ 0 ∨ c1 ≠ 0)
    (w : Fin 12 → K)
    (hlin : ∀ p : Fin 12 × Fin 12 × Fin 12,
      ∑ g : Fin 12, w g * transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g p = 0) :
    ∀ g : Fin 12, w g = 0 :=
  DominoLefschetz.transfer_M5_linearIndependent a0 a1 a2 b0 b1 b2 c0 c1 ha hb hc w hlin

theorem transfer_character_dimensions_and_deficits :
    ∃ c0 c1 c2 c3 c4 h0 h1 h2 h3 h4 : ℕ → ℤ,
      (∀ d < 36, c0 d = if d = 1 then 1 else 0) ∧
      (∀ d < 36, c1 d = (if d = 1 then 1 else 0) + sl2CharMul 36 transferQ1 c0 d ∧
        c1 d = transferV1 d) ∧
      (∀ d < 36, c2 d = sl2CharMul 36 transferQ1 c1 d - sl2CharMul 36 transferQ2 c0 d) ∧
      (∀ d < 36, c3 d = sl2CharMul 36 transferQ1 c2 d - sl2CharMul 36 transferQ2 c1 d +
        sl2CharMul 36 transferQ1 c0 d) ∧
      (∀ d < 36, c4 d = sl2CharMul 36 transferQ1 c3 d - sl2CharMul 36 transferQ2 c2 d +
        sl2CharMul 36 transferQ1 c1 d - c0 d) ∧
      (∀ d < 36, h0 d = c0 d) ∧
      (∀ d < 36, h1 d = c1 d) ∧
      (∀ d < 36, h2 d = c2 d + h0 d) ∧
      (∀ d < 36, h3 d = c3 d + h1 d) ∧
      (∀ d < 36, h4 d = c4 d + h2 d) ∧
      (sl2CharDim 36 c0 = 1 ∧ sl2CharDim 36 c1 = 12 ∧ sl2CharDim 36 c2 = 107 ∧
       sl2CharDim 36 c3 = 888 ∧ sl2CharDim 36 c4 = 7224) ∧
      (sl2CharDim 36 h0 = 1 ∧ sl2CharDim 36 h1 = 12 ∧ sl2CharDim 36 h2 = 108 ∧
       sl2CharDim 36 h3 = 900 ∧ sl2CharDim 36 h4 = 7332) ∧
      (∀ d < 36, sl2CharMul 36 transferV1 transferV1 d - h2 d =
        if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 then 1 else 0) ∧
      (∀ d < 36, sl2CharMul 36 transferV1 transferV1 d - c2 d =
        if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 ∨ d = 1 then 1 else 0) ∧
      (sl2CharDim 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - h2 d) = 36 ∧
       sl2CharDim 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - c2 d) = 37) ∧
      (sl2CharMul 36 (sl2CharMul 36 transferV1 transferV1) transferV1 13 = 19 ∧
       sl2CharMul 36 (sl2CharMul 36 transferV1 transferV1) transferV1 11 = 23 ∧
       sl2CharMul 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - h2 d) transferV1 13 = 6 ∧
       sl2CharMul 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - h2 d) transferV1 11 = 6 ∧
       sl2CharMul 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - c2 d) transferV1 13 = 6 ∧
       sl2CharMul 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - c2 d) transferV1 11 = 6 ∧
       c3 13 = 8 ∧ c3 11 = 12 ∧ h3 13 = 8 ∧ h3 11 = 12) ∧
      (sl2CharDim 36 transferSym2V1 = 78 ∧
       (∀ d < 36, max 0 (c2 d - transferSym2V1 d) = max 0 (h2 d - transferSym2V1 d)) ∧
       (∀ d < 36, max 0 (c2 d - transferSym2V1 d) =
         if d = 15 ∨ d = 11 ∨ d = 9 ∨ d = 7 then 1 else if d = 3 then 2 else 0) ∧
       sl2CharDim 36 (fun d => max 0 (c2 d - transferSym2V1 d)) = 48) ∧
      (c4 33 = 1 ∧ c4 31 = 3 ∧ c4 29 = 3 ∧ c4 27 = 5 ∧ c4 25 = 13 ∧ c4 23 = 18 ∧ c4 21 = 22 ∧
       h4 33 = 1 ∧ h4 31 = 3 ∧ h4 29 = 3 ∧ h4 27 = 5 ∧ h4 25 = 13 ∧ h4 23 = 18 ∧ h4 21 = 22) :=
  DominoLefschetz.transfer_character_summary

theorem thurston_poset_bijection {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    (∀ h : ℕ → ℕ → ℤ, ValidThurstonHeight m n h →
      (∀ r₀ ≤ m, ∀ c₀ ≤ n, ∀ r ≤ m, ∀ c ≤ n,
        h r c - h r₀ c₀ ≤ dTh r₀ c₀ r c) ∧
      (∀ r ≤ m, ∀ c ≤ n,
        hMin m n r c ≤ h r c ∧ h r c ≤ hMax m n r c ∧
          (h r c - hMin m n r c) % 4 = 0) ∧
      IsLowerIdeal (dominoLe m n) (thurstonToIdealSet m n h)) ∧
    (∀ I : LowerIdeal (dominoLe m n),
      ValidThurstonHeight m n (idealToThurston m n I) ∧
      thurstonToIdealSet m n (idealToThurston m n I) = I.1) ∧
    (∃ e : ThurstonHeightGrid m n ≃ LowerIdeal (dominoLe m n),
      (∀ h : ThurstonHeightGrid m n,
        (e h).1 = thurstonToIdealSet m n (extendGridHeight h.1)) ∧
      (∀ I : LowerIdeal (dominoLe m n),
        ∀ (r : Fin (m + 1)) (c : Fin (n + 1)),
          (e.symm I).1 r c = idealToThurston m n I r.1 c.1) ∧
      (∀ h₁ h₂ : ThurstonHeightGrid m n,
        (∀ r c, h₁.1 r c ≤ h₂.1 r c) ↔ (e h₁).1 ⊆ (e h₂).1) ∧
      (∀ (I J : LowerIdeal (dominoLe m n)),
        IdealCovers I J ↔
          ∃ (i : Fin m) (j : Fin n), i.1 + 1 < m ∧ j.1 + 1 < n ∧
            ∀ (r : Fin (m + 1)) (c : Fin (n + 1)),
              (e.symm J).1 r c =
                (e.symm I).1 r c + if r.1 = i.1 + 1 ∧ c.1 = j.1 + 1 then 4 else 0)) :=
  DominoLefschetz.thurston_poset_bijection_proof hm hn hev

theorem squareRule_complex_group_decomp {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] :
    ∃ (t : ℕ) (T : Subgroup (CoverEdge P → ℂˣ)),
      (Fintype.card P + Fintype.card (IncompPair P)) +
          Module.finrank ℚ
            (LinearMap.range ((squareRuleMatrix P).map (Int.cast : ℤ → ℚ)).mulVecLin) =
        Fintype.card (CoverEdge P) ∧
      t + Module.finrank (ZMod 2)
            (LinearMap.range ((squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) =
          Module.finrank ℚ
            (LinearMap.range ((squareRuleMatrix P).map (Int.cast : ℤ → ℚ)).mulVecLin) ∧
      (Fintype.card P + Fintype.card (IncompPair P)) + t =
        Module.finrank (ZMod 2)
          (LinearMap.ker ((squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) ∧
      (∀ π : CoverEdge P → ℂˣ, π ∈ T ↔ InSquareRuleTorus P π) ∧
      T ≤ squareRuleGroup P ∧
      Nonempty ((Fin (Fintype.card P + Fintype.card (IncompPair P)) → ℂˣ) ≃* T) ∧
      Nonempty (squareRuleGroup P ≃* T × (Fin t → Multiplicative (ZMod 2))) ∧
      Nonempty
        (squareRuleGroup P ≃*
          (Fin (Fintype.card P + Fintype.card (IncompPair P)) → ℂˣ) ×
            (Fin t → Multiplicative (ZMod 2))) :=
  DominoLefschetz.squareRule_complex_group_decomp_proof

theorem domino3x6_localLaurent_gordan_nogo :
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
      ∀ μ, ∑ g ∈ S, c g * (localLaurentCoeff (dominoLe 3 6) g.1 g.2 μ : R) = 0) :=
  DominoLefschetz.domino3x6_localLaurent_gordan_nogo_proof

theorem domino4x4_localLaurent_primal_cert :
    ∃ (S : Finset (LowerIdeal (dominoLe 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ)))
      (M : Finset (Option (DominoElem 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ))),
      S.card = 14 ∧
      (∀ g ∈ S, IsLocalLaurentMult (dominoLe 4 4) g.1 g.2) ∧
      (∀ μ, 0 ≤ ∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) ∧
      (∀ μ, (∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) ≠ 0 ↔ μ ∈ M) ∧
      M.card = 6 ∧
      (∑ μ ∈ M, ∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) = 8 :=
  DominoLefschetz.domino4x4_localLaurent_primal_cert_proof

theorem markovFiber_scd_unimodal_iff {m p : ℕ} (hpm : p ≤ m) :
    (∀ s : ℤ, markovFiberLevelCard m p (-s) = markovFiberLevelCard m p s) ∧
    ((∃ S : Finset (Finset (ℤ × ℤ)), IsMarkovFiberSCD m p S) ↔ p ≤ 3) ∧
    (IsMarkovFiberUnimodal m p ↔ p ≤ 3) ∧
    (IsMarkovFiberUnimodal m p ↔ ∃ S : Finset (Finset (ℤ × ℤ)), IsMarkovFiberSCD m p S) ∧
    (4 ≤ p →
      markovFiberLevelCard m p (-((m : ℤ) - 1)) = 4 ∧
      markovFiberLevelCard m p 0 = 3 ∧
      markovFiberLevelCard m p ((m : ℤ) - 1) = 4) :=
  DominoLefschetz.markovFiber_scd_unimodal_iff_proof hpm

end DominoLefschetz.Statement
