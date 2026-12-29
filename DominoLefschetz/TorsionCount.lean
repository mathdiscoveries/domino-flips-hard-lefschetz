/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.TorsionFormula

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

/-!
# Counting Ideals and Cover Edges by a Recursion on Bit Masks

For an element `x` of a finite poset, the ideals without `x` and the ideals with `x` are counted by
the ideals of two smaller posets. `cnt` runs this recursion on natural-number masks. The theorems
`card_ideals` and `card_edges` express the numbers of ideals and of covers by its output.
`two_mul_card_inc` does not use the recursion: it says that there are twice as many ordered as
unordered incomparable pairs.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.Torsion

open Finset

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- The ideals of the subposet `S`. -/
def idealsIn (S : Finset P) : Finset (Finset P) :=
  S.powerset.filter fun I => ∀ a ∈ S, ∀ b ∈ I, a ≤ b → a ∈ I

theorem mem_idealsIn {S I : Finset P} :
    I ∈ idealsIn S ↔ I ⊆ S ∧ ∀ a ∈ S, ∀ b ∈ I, a ≤ b → a ∈ I := by
  simp [idealsIn]

theorem card_idealsIn_split {S : Finset P} {x : P} (hx : x ∈ S) :
    (idealsIn S).card =
      (idealsIn (S.filter fun y => ¬ x ≤ y)).card + (idealsIn (S.filter fun y => ¬ y ≤ x)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := idealsIn S) (fun I => x ∉ I)]
  congr 1
  · congr 1
    ext I
    simp only [Finset.mem_filter, mem_idealsIn]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun b hb => Finset.mem_filter.2 ⟨h1 hb, fun h => h3 (h2 x hx b hb h)⟩, ?_⟩
      intro a ha b hb hab
      exact h2 a ha.1 b hb hab
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun b hb => (Finset.mem_filter.1 (h1 hb)).1, fun a ha b hb hab => ?_⟩, fun h =>
        (Finset.mem_filter.1 (h1 h)).2 le_rfl⟩
      exact h2 a ⟨ha, fun h => (Finset.mem_filter.1 (h1 hb)).2 (h.trans hab)⟩ b hb hab
  · refine Finset.card_bij' (fun I _ => I.filter fun y => ¬ y ≤ x)
      (fun K _ => K ∪ S.filter fun y => y ≤ x) ?_ ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, mem_idealsIn, not_not] at hI ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hI
      refine ⟨fun b hb => ?_, fun a ha b hb hab => ⟨h2 a ha.1 b hb.1 hab, ha.2⟩⟩
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      exact Finset.mem_filter.2 ⟨h1 hb1, hb2⟩
    · intro K hK
      simp only [Finset.mem_filter, mem_idealsIn, not_not, Finset.mem_union] at hK ⊢
      obtain ⟨h1, h2⟩ := hK
      refine ⟨⟨fun b hb => ?_, fun a ha b hb hab => ?_⟩, Or.inr ⟨hx, le_rfl⟩⟩
      · rcases Finset.mem_union.1 hb with hb | hb
        · exact (Finset.mem_filter.1 (h1 hb)).1
        · exact (Finset.mem_filter.1 hb).1
      · by_cases hax : a ≤ x
        · exact Or.inr ⟨ha, hax⟩
        · rcases hb with hb | hb
          · exact Or.inl (h2 a ⟨ha, hax⟩ b hb hab)
          · exact absurd (hab.trans hb.2) hax
    · intro I hI
      simp only [Finset.mem_filter, mem_idealsIn, not_not] at hI
      obtain ⟨⟨h1, h2⟩, h3⟩ := hI
      ext y
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h2 y h.1 x h3 h.2
      · intro h
        by_cases hy : y ≤ x
        · exact Or.inr ⟨h1 h, hy⟩
        · exact Or.inl ⟨h, hy⟩
    · intro K hK
      simp only [mem_idealsIn] at hK
      ext y
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hy⟩
        · exact h
        · exact absurd h.2 hy
      · intro h
        exact ⟨Or.inl h, (Finset.mem_filter.1 (hK.1 h)).2⟩

/-- The recursion on masks. An entry `(i, u, d)` holds the bit of an element, the mask of the
elements above it and the mask of the elements below it. -/
def cnt : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | t :: l, m =>
    bif m.testBit t.1 then cnt l (m ^^^ (m &&& t.2.1)) + cnt l (m ^^^ (m &&& t.2.2)) else cnt l m

/-- A numbering of the poset with its comparability masks. -/
structure Table (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] where
  /-- the elements -/
  els : List P
  /-- the bit of an element -/
  idx : P → ℕ
  /-- the elements above -/
  up : P → ℕ
  /-- the elements below -/
  dn : P → ℕ
  /-- the mask of all elements -/
  full : ℕ
  nodup : els.Nodup
  complete : ∀ x, x ∈ els
  hup : ∀ x y, (up x).testBit (idx y) = decide (x ≤ y)
  hdn : ∀ x y, (dn x).testBit (idx y) = decide (y ≤ x)
  hfull : ∀ x, full.testBit (idx x) = true

namespace Table
variable (T : Table P)

/-- The entry of an element. -/
def entry (x : P) : ℕ × ℕ × ℕ := (T.idx x, T.up x, T.dn x)

/-- The elements whose bits are set. -/
def setOf (m : ℕ) : Finset P := Finset.univ.filter fun x => m.testBit (T.idx x) = true

theorem cnt_eq (l : List P) (m : ℕ) (h : ∀ x, m.testBit (T.idx x) = true → x ∈ l) :
    cnt (l.map T.entry) m = (idealsIn (T.setOf m)).card := by
  induction l generalizing m with
  | nil =>
    have hS : T.setOf m = ∅ := by
      ext x; simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hx => absurd (h x hx) List.not_mem_nil
    rw [hS]
    change 1 = _
    symm
    rw [Finset.card_eq_one]
    refine ⟨∅, ?_⟩
    ext I
    rw [mem_idealsIn, Finset.subset_empty, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, fun a ha => absurd ha (Finset.notMem_empty a)⟩⟩
  | cons x l ih =>
    have e1 : T.setOf (m ^^^ (m &&& T.up x)) = (T.setOf m).filter fun y => ¬ x ≤ y := by
      ext y
      simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_xor,
        Nat.testBit_and, T.hup]
      by_cases h1 : x ≤ y <;> simp [h1]
    have e2 : T.setOf (m ^^^ (m &&& T.dn x)) = (T.setOf m).filter fun y => ¬ y ≤ x := by
      ext y
      simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_xor,
        Nat.testBit_and, T.hdn]
      by_cases h1 : y ≤ x <;> simp [h1]
    rw [List.map_cons, cnt]
    by_cases hx : m.testBit (T.idx x) = true
    · have hxS : x ∈ T.setOf m := by simp [setOf, hx]
      rw [show (T.entry x).1 = T.idx x from rfl, hx, Bool.cond_true, card_idealsIn_split hxS, ← e1, ← e2]
      congr 1
      · refine ih _ fun y hy => ?_
        have hy' : y ∈ T.setOf (m ^^^ (m &&& T.up x)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
        rw [e1, Finset.mem_filter] at hy'
        have hm : m.testBit (T.idx y) = true := by simpa [setOf] using hy'.1
        exact (List.mem_cons.1 (h y hm)).resolve_left fun he => hy'.2 (he ▸ le_rfl)
      · refine ih _ fun y hy => ?_
        have hy' : y ∈ T.setOf (m ^^^ (m &&& T.dn x)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
        rw [e2, Finset.mem_filter] at hy'
        have hm : m.testBit (T.idx y) = true := by simpa [setOf] using hy'.1
        exact (List.mem_cons.1 (h y hm)).resolve_left fun he => hy'.2 (he ▸ le_rfl)
    · have hx' : m.testBit (T.idx x) = false := by simpa using hx
      rw [show (T.entry x).1 = T.idx x from rfl, hx', Bool.cond_false]
      refine ih _ fun y hy => (List.mem_cons.1 (h y hy)).resolve_left ?_
      rintro rfl; exact hx hy

theorem card_ideals :
    Fintype.card (Statement.LowerIdeal (· ≤ · : P → P → Prop)) = cnt (T.els.map T.entry) T.full := by
  rw [T.cnt_eq T.els T.full fun x _ => T.complete x]
  have hS : T.setOf T.full = Finset.univ := by
    ext x; simp [setOf, T.hfull]
  rw [hS, Fintype.card_subtype]
  congr 1
  ext I
  rw [Finset.mem_filter, mem_idealsIn]
  exact ⟨fun h => ⟨Finset.subset_univ _, fun a _ b hb hab => h.2 a b hb hab⟩,
    fun h => ⟨Finset.mem_univ _, fun a b hb hab => h.2 a (Finset.mem_univ a) b hb hab⟩⟩

/-- Needed to count the covers that add `x`. Removing the elements below `x` is a bijection from the
ideals to which `x` can be added onto the ideals of the subposet of elements incomparable to `x`. -/
theorem card_addable (x : P) :
    (Finset.univ.filter fun I : Statement.LowerIdeal (· ≤ · : P → P → Prop) =>
      Statement.IsAddable I x).card =
    (idealsIn (Finset.univ.filter fun y => ¬ x ≤ y ∧ ¬ y ≤ x)).card := by
  refine Finset.card_bij' (fun I _ => I.1.filter fun y => ¬ y ≤ x)
    (fun K _ => if h : Statement.IsLowerIdeal (· ≤ · : P → P → Prop)
        (K ∪ Finset.univ.filter fun y => y ≤ x ∧ y ≠ x) then ⟨_, h⟩ else ⟨∅, fun _ _ h _ => absurd h (Finset.notMem_empty _)⟩)
    ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hI).2
    refine mem_idealsIn.2 ⟨fun y hy => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => h1 (I.2 _ _ hy1 h), hy2⟩
    · exact Finset.mem_filter.2 ⟨I.2 _ _ (Finset.mem_filter.1 hb).1 hab, (Finset.mem_filter.1 ha).2.2⟩
  all_goals
    have low : ∀ K ∈ idealsIn (Finset.univ.filter fun y => ¬ x ≤ y ∧ ¬ y ≤ x),
        Statement.IsLowerIdeal (· ≤ · : P → P → Prop) (K ∪ Finset.univ.filter fun y => y ≤ x ∧ y ≠ x) := by
      intro K hK a b hb hab
      obtain ⟨h1, h2⟩ := mem_idealsIn.1 hK
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rcases hb with hb | hb
      · by_cases hax : a ≤ x
        · refine Or.inr ⟨hax, ?_⟩
          rintro rfl
          exact (Finset.mem_filter.1 (h1 hb)).2.1 hab
        · exact Or.inl (h2 a (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            fun h => (Finset.mem_filter.1 (h1 hb)).2.1 (h.trans hab), hax⟩) b hb hab)
      · refine Or.inr ⟨hab.trans hb.1, ?_⟩
        rintro rfl
        exact hb.2 (le_antisymm hb.1 hab)
  · intro K hK
    rw [dite_eq_left (low K hK)]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun y hy => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        not_true_eq_false, and_false, or_false]
      exact fun h => (Finset.mem_filter.1 ((mem_idealsIn.1 hK).1 h)).2.1 le_rfl
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy.1,
        fun h => hy.2 h.ge⟩)
  · intro I hI
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hI).2
    have e : (I.1.filter fun y => ¬ y ≤ x) ∪ (Finset.univ.filter fun y => y ≤ x ∧ y ≠ x) = I.1 := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h2 y ⟨h.1, fun h3 => h.2 (le_antisymm h.1 h3)⟩
      · intro h
        by_cases hy : y ≤ x
        · exact Or.inr ⟨hy, by rintro rfl; exact h1 h⟩
        · exact Or.inl ⟨h, hy⟩
    have hl : Statement.IsLowerIdeal (· ≤ · : P → P → Prop)
        ((I.1.filter fun y => ¬ y ≤ x) ∪ (Finset.univ.filter fun y => y ≤ x ∧ y ≠ x)) := by
      rw [e]; exact I.2
    rw [dite_eq_left hl]
    exact Subtype.ext e
  · intro K hK
    rw [dite_eq_left (low K hK)]
    ext y
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h | h, hy⟩
      · exact h
      · exact absurd h.1 hy
    · intro h
      exact ⟨Or.inl h, (Finset.mem_filter.1 ((mem_idealsIn.1 hK).1 h)).2.2⟩

theorem card_edges : Fintype.card (Statement.CoverEdge P) =
    (T.els.map fun x => cnt (T.els.map T.entry)
      ((T.full ^^^ (T.full &&& T.up x)) ^^^ ((T.full ^^^ (T.full &&& T.up x)) &&& T.dn x))).sum := by
  classical
  have h1 : Fintype.card (Statement.CoverEdge P) =
      ∑ x : P, (Finset.univ.filter fun I : Statement.LowerIdeal (· ≤ · : P → P → Prop) =>
        Statement.IsAddable I x).card := by
    have e : (Σ x : P, { I : Statement.LowerIdeal (· ≤ · : P → P → Prop) // Statement.IsAddable I x })
        ≃ Statement.CoverEdge P := by
      refine Equiv.ofBijective (fun p => edge (idealEquiv p.2.1) p.1
        ⟨p.2.2.1, fun y hy => p.2.2.2 y (lt_iff_le_not_ge.1 hy)⟩) ⟨?_, ?_⟩
      · rintro ⟨x, I, hI⟩ ⟨y, J, hJ⟩ h
        have h2 : I = J := congrArg (fun e : Statement.CoverEdge P => e.1.1) h
        subst h2
        have h3 : insert x I.1 = insert y I.1 :=
          congrArg (fun e : Statement.CoverEdge P => e.1.2.1) h
        have h4 : x = y := by
          have : x ∈ insert y I.1 := h3 ▸ Finset.mem_insert_self _ _
          exact (Finset.mem_insert.1 this).resolve_right hI.1
        subst h4; rfl
      · intro e
        obtain ⟨K, x, hx, rfl⟩ := exists_edge e
        exact ⟨⟨x, idealEquiv.symm K, hx.1, fun y hy => hx.2 y (lt_iff_le_not_ge.2 hy)⟩, rfl⟩
    rw [← Fintype.card_congr e, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun x _ => Fintype.card_subtype _
  have h2 : (Finset.univ : Finset P) = T.els.toFinset := by
    ext x; simp [T.complete x]
  rw [h1, h2, List.sum_toFinset _ T.nodup]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [T.cnt_eq T.els _ fun x _ => T.complete x]
  rw [card_addable]
  congr 2
  ext y
  simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_xor, Nat.testBit_and,
    T.hup, T.hdn, T.hfull]
  by_cases a : x ≤ y <;> by_cases b : y ≤ x <;> simp [a, b]

end Table

theorem two_mul_card_inc : 2 * Fintype.card (Statement.IncompPair P) =
    (Finset.univ.filter fun p : P × P => ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1).card := by
  classical
  let f : P × P → Finset P := fun p => {p.1, p.2}
  have hf : ∀ p ∈ (Finset.univ.filter fun p : P × P => ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1),
      f p ∈ Finset.univ.filter fun s : Finset P => Statement.IsIncompPair s := by
    intro p hp
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hp).2
    have hne : p.1 ≠ p.2 := fun h => h1 h.le
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.card_pair hne, ?_⟩
    intro x hx y hy hxy
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
    · exact absurd rfl hxy
  rw [Finset.card_eq_sum_card_fiberwise hf, Fintype.card_subtype, mul_comm]
  symm
  apply Finset.sum_const_nat
  intro s hs
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hs).2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h1
  have h3 := h2 a (by simp) b (by simp) hab
  have e : ((Finset.univ.filter fun p : P × P => ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1).filter
      fun p => f p = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, f]
    constructor
    · rintro ⟨⟨h4, h5⟩, h6⟩
      have hx : x ∈ ({a, b} : Finset P) := h6 ▸ Finset.mem_insert_self _ _
      have hy : y ∈ ({a, b} : Finset P) := h6 ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd le_rfl h4
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd le_rfl h4
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨h3, rfl⟩
      · exact ⟨h3.symm, Finset.pair_comm _ _⟩
  rw [e, Finset.card_pair]
  intro h; exact hab (congrArg Prod.fst h)

end DominoLefschetz.Torsion
