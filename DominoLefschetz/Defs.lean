/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Cover
public import Mathlib.Order.Hom.Basic

import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Foundations of Birkhoff Distributive Lattices and Cover-Supported `sl_2` Operators

Core definitions and structural lemmas for the `DominoLefschetz` library:
- `OrderIdeal P`: downward-closed finite subsets of a finite poset `(P, ≤)`, forming the
  Birkhoff distributive lattice `J(P)` graded by cardinality `I.rank = I.card`.
- Fast pure-kernel computable `Fintype (OrderIdeal P)` via pruned list-to-multiset lifting
  (`Quot.liftOn`), enabling zero-`native_decide` kernel `decide` enumeration on posets such
  as `DominoPoset 3 4` (`|J(P)| = 11`), `DominoPoset 4 4` (`|J(P)| = 36`), and
  `DominoPoset 3 6` (`|J(P)| = 41`).
- Hasse cover relation `Covers I J` (`I ⊂ J ∧ J.card = I.card + 1`), proved equivalent both
  to single minimal-exterior-element insertion (`covers_iff_exists_addable`), single
  maximal-element deletion (`covers_iff_exists_maximal`), and Mathlib's `CovBy` (`I ⋖ J`,
  `covers_iff_covBy`).
- Plain unweighted raising operator `plainU`, centered Cartan grading operator `cartanH`
  (`H_I = 2 |I| - |P|`), cover-support predicates `IsUpCoverSupported`,
  `IsDownCoverSupported`, `IsHasseSupported`, and the exact `sl_2` commutator equation
  `IsCommutatorH E F` (`[E, F] = H`, together with `[H, E] = 2E` and `[H, F] = -2F`).
-/

@[expose] public section

namespace DominoLefschetz

open Finset

/-- An order ideal (downward-closed finite subset) of a poset `P`. When `P` is finite,
`OrderIdeal P` is the Birkhoff distributive lattice `J(P)` graded by cardinality. -/
@[ext]
structure OrderIdeal (P : Type*) [PartialOrder P] where
  carrier : Finset P
  isLower : ∀ ⦃x y : P⦄, y ∈ carrier → x ≤ y → x ∈ carrier

namespace OrderIdeal

section Basic

variable {P : Type*} [PartialOrder P]

instance : Membership P (OrderIdeal P) := ⟨fun I x => x ∈ I.carrier⟩

@[simp]
theorem mem_carrier {I : OrderIdeal P} {x : P} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

theorem ext_mem {I J : OrderIdeal P} (h : ∀ x : P, x ∈ I ↔ x ∈ J) : I = J := by
  ext x
  exact h x

instance [DecidableEq P] (I : OrderIdeal P) (x : P) : Decidable (x ∈ I) :=
  inferInstanceAs (Decidable (x ∈ I.carrier))

instance [DecidableEq P] : DecidableEq (OrderIdeal P) := fun I J =>
  if h : I.carrier = J.carrier then
    isTrue (OrderIdeal.ext h)
  else
    isFalse (fun heq => h (congrArg OrderIdeal.carrier heq))

/-- Cardinality of the underlying order ideal. -/
def card (I : OrderIdeal P) : ℕ := I.carrier.card

/-- Grading rank of an order ideal in `J(P)`, equal to its cardinality `|I|`. -/
abbrev rank (I : OrderIdeal P) : ℕ := I.card

@[simp]
theorem card_def (I : OrderIdeal P) : I.card = I.carrier.card := rfl

instance : PartialOrder (OrderIdeal P) where
  le I J := I.carrier ⊆ J.carrier
  lt I J := I.carrier ⊂ J.carrier
  le_refl I := Subset.refl I.carrier
  le_trans _ _ _ hIJ hJK := Subset.trans hIJ hJK
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_not_subset
  le_antisymm _ _ hIJ hJI := OrderIdeal.ext (Subset.antisymm hIJ hJI)

@[simp]
theorem le_iff_subset {I J : OrderIdeal P} : I ≤ J ↔ I.carrier ⊆ J.carrier := Iff.rfl

@[simp]
theorem lt_iff_ssubset {I J : OrderIdeal P} : I < J ↔ I.carrier ⊂ J.carrier := Iff.rfl

instance [DecidableEq P] : DecidableRel (· ≤ · : OrderIdeal P → OrderIdeal P → Prop) :=
  fun I J => inferInstanceAs (Decidable (I.carrier ⊆ J.carrier))

instance [DecidableEq P] : DecidableRel (· < · : OrderIdeal P → OrderIdeal P → Prop) :=
  fun I J => inferInstanceAs (Decidable (I.carrier ⊂ J.carrier))

/-- Empty order ideal `∅`, the unique minimum element of `OrderIdeal P`. -/
def botIdeal : OrderIdeal P where
  carrier := ∅
  isLower := by intro _ _ hy; exact absurd hy (notMem_empty _)

instance : OrderBot (OrderIdeal P) where
  bot := botIdeal
  bot_le I := empty_subset I.carrier

@[simp]
theorem bot_carrier : (⊥ : OrderIdeal P).carrier = ∅ := rfl

@[simp]
theorem notMem_bot (x : P) : x ∉ (⊥ : OrderIdeal P) := notMem_empty x

@[simp]
theorem card_bot : (⊥ : OrderIdeal P).card = 0 := card_empty

instance [DecidableEq P] : DistribLattice (OrderIdeal P) where
  sup I J :=
    { carrier := I.carrier ∪ J.carrier
      isLower := fun _ _ hy hxy => by
        rcases mem_union.mp hy with hI | hJ
        · exact mem_union_left _ (I.isLower hI hxy)
        · exact mem_union_right _ (J.isLower hJ hxy) }
  le_sup_left I J := subset_union_left
  le_sup_right I J := subset_union_right
  sup_le _ _ _ hIK hJK := union_subset hIK hJK
  inf I J :=
    { carrier := I.carrier ∩ J.carrier
      isLower := fun _ _ hy hxy => by
        rcases mem_inter.mp hy with ⟨hI, hJ⟩
        exact mem_inter.mpr ⟨I.isLower hI hxy, J.isLower hJ hxy⟩ }
  inf_le_left I J := inter_subset_left
  inf_le_right I J := inter_subset_right
  le_inf _ _ _ hKI hKJ := subset_inter hKI hKJ
  le_sup_inf I J K := by
    change (I.carrier ∪ J.carrier) ∩ (I.carrier ∪ K.carrier) ⊆ I.carrier ∪ (J.carrier ∩ K.carrier)
    rw [← union_inter_distrib_left]

@[simp]
theorem sup_carrier [DecidableEq P] (I J : OrderIdeal P) :
    (I ⊔ J).carrier = I.carrier ∪ J.carrier := rfl

@[simp]
theorem inf_carrier [DecidableEq P] (I J : OrderIdeal P) :
    (I ⊓ J).carrier = I.carrier ∩ J.carrier := rfl

instance [Fintype P] : OrderTop (OrderIdeal P) where
  top :=
    { carrier := Finset.univ
      isLower := fun _ _ _ _ => mem_univ _ }
  le_top I := subset_univ I.carrier

instance [Fintype P] : BoundedOrder (OrderIdeal P) where

@[simp]
theorem top_carrier [Fintype P] : (⊤ : OrderIdeal P).carrier = Finset.univ := rfl

@[simp]
theorem card_top [Fintype P] : (⊤ : OrderIdeal P).card = Fintype.card P := card_univ

end Basic

/-! ### Pruned Computable `Fintype (OrderIdeal P)` -/

section FintypeInstance

variable {P : Type*} [PartialOrder P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- Pruned enumeration of subsets of `l` that are downward-closed within `l`.
Handles duplicate list entries cleanly so it lifts directly to `Multiset P` via `Quot.liftOn`. -/
def enumSubIdeals : List P → List (Finset P)
  | [] => [∅]
  | x :: xs =>
    if x ∈ xs then
      enumSubIdeals xs
    else
      let subs := enumSubIdeals xs
      let withoutX := subs.filter (fun s => ∀ y ∈ s, ¬ x ≤ y)
      let withX := (subs.filter (fun s => ∀ y ∈ xs, y ≤ x → y ∈ s)).map (insert x)
      withoutX ++ withX

theorem mem_enumSubIdeals {l : List P} {s : Finset P} :
    s ∈ enumSubIdeals l ↔
      (∀ z ∈ s, z ∈ l) ∧ (∀ a ∈ l, ∀ b ∈ s, a ≤ b → a ∈ s) := by
  induction l generalizing s with
  | nil =>
    simp only [enumSubIdeals, List.mem_singleton, List.not_mem_nil, imp_false]
    constructor
    · rintro rfl
      exact ⟨fun _ hz => absurd hz (notMem_empty _), fun _ ha => absurd ha id⟩
    · rintro ⟨hsub, _⟩
      ext z
      simp only [notMem_empty, iff_false]
      exact hsub z
  | cons x xs ih =>
    simp only [enumSubIdeals]
    split_ifs with hx
    · rw [ih]
      constructor
      · rintro ⟨hsub, hlow⟩
        refine ⟨fun z hz => List.mem_cons_of_mem x (hsub z hz), fun a ha b hb hab => ?_⟩
        rcases List.mem_cons.mp ha with rfl | haxs
        · exact hlow a hx b hb hab
        · exact hlow a haxs b hb hab
      · rintro ⟨hsub, hlow⟩
        refine ⟨fun z hz => ?_, fun a ha b hb hab => hlow a (List.mem_cons_of_mem x ha) b hb hab⟩
        rcases List.mem_cons.mp (hsub z hz) with rfl | hzxs
        · exact hx
        · exact hzxs
    · simp only [List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq]
      constructor
      · rintro (⟨hmem, hno⟩ | ⟨t, ⟨htmem, hall⟩, rfl⟩)
        · obtain ⟨hsub, hlow⟩ := ih.mp hmem
          refine ⟨fun z hz => List.mem_cons_of_mem x (hsub z hz), fun a ha b hb hab => ?_⟩
          rcases List.mem_cons.mp ha with rfl | haxs
          · exact absurd hab (hno b hb)
          · exact hlow a haxs b hb hab
        · obtain ⟨hsub, hlow⟩ := ih.mp htmem
          refine ⟨fun z hz => ?_, fun a ha b hb hab => ?_⟩
          · rcases mem_insert.mp hz with rfl | hzt
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (hsub z hzt)
          · rcases List.mem_cons.mp ha with rfl | haxs
            · exact mem_insert_self a t
            · rcases mem_insert.mp hb with rfl | hbt
              · exact mem_insert_of_mem (hall a haxs hab)
              · exact mem_insert_of_mem (hlow a haxs b hbt hab)
      · rintro ⟨hsub, hlow⟩
        by_cases hxs : x ∈ s
        · right
          refine ⟨s.erase x, ⟨?_, ?_⟩, insert_erase hxs⟩
          · rw [ih]
            refine ⟨fun z hz => ?_, fun a ha b hb hab => ?_⟩
            · obtain ⟨hne, hzs⟩ := mem_erase.mp hz
              rcases List.mem_cons.mp (hsub z hzs) with rfl | hzxs
              · exact absurd rfl hne
              · exact hzxs
            · obtain ⟨_, hbs⟩ := mem_erase.mp hb
              have has : a ∈ s := hlow a (List.mem_cons_of_mem x ha) b hbs hab
              exact mem_erase.mpr ⟨fun hax => hx (hax ▸ ha), has⟩
          · intro y hy hyx
            have hys : y ∈ s := hlow y (List.mem_cons_of_mem x hy) x hxs hyx
            exact mem_erase.mpr ⟨fun hyx' => hx (hyx' ▸ hy), hys⟩
        · left
          refine ⟨?_, fun y hy hxy => hxs (hlow x List.mem_cons_self y hy hxy)⟩
          rw [ih]
          refine ⟨fun z hz => ?_, fun a ha b hb hab => hlow a (List.mem_cons_of_mem x ha) b hb hab⟩
          rcases List.mem_cons.mp (hsub z hz) with rfl | hzxs
          · exact absurd hz hxs
          · exact hzxs

theorem nodup_enumSubIdeals (l : List P) : (enumSubIdeals l).Nodup := by
  induction l with
  | nil => simp [enumSubIdeals]
  | cons x xs ih =>
    simp only [enumSubIdeals]
    split_ifs with hx
    · exact ih
    · have h0 : ((enumSubIdeals xs).filter (fun s => decide (∀ y ∈ s, ¬ x ≤ y))).Nodup :=
        ih.filter _
      have h1_sub : ((enumSubIdeals xs).filter (fun s => decide (∀ y ∈ xs, y ≤ x → y ∈ s))).Nodup :=
        ih.filter _
      have hnotMem : ∀ s ∈ enumSubIdeals xs, x ∉ s := by
        intro s hs hxs
        exact hx ((mem_enumSubIdeals.mp hs).1 x hxs)
      have h1 : (((enumSubIdeals xs).filter
          (fun s => decide (∀ y ∈ xs, y ≤ x → y ∈ s))).map (insert x)).Nodup := by
        refine h1_sub.map_on ?_
        intro s₁ hs₁ s₂ hs₂ hins
        have hx₁ : x ∉ s₁ := hnotMem s₁ (List.mem_of_mem_filter hs₁)
        have hx₂ : x ∉ s₂ := hnotMem s₂ (List.mem_of_mem_filter hs₂)
        have heq := congrArg (fun t : Finset P => t.erase x) hins
        simpa [erase_insert hx₁, erase_insert hx₂] using heq
      refine List.nodup_append.mpr ⟨h0, h1, ?_⟩
      intro s hs₀ s' hs₁ heq
      subst heq
      have hxs₀ : x ∉ s := hnotMem s (List.mem_of_mem_filter hs₀)
      rcases List.mem_map.mp hs₁ with ⟨t, _, rfl⟩
      exact hxs₀ (mem_insert_self x t)

/-- Underlying multiset of downward-closed subsets lifted from `Multiset P` via `Quot.liftOn`. -/
def enumIdealsVal (m : Multiset P) : Multiset (Finset P) :=
  Quot.liftOn m (fun l => (enumSubIdeals l : Multiset (Finset P))) (by
    intro l₁ l₂ hp
    exact Quot.sound ((List.perm_ext_iff_of_nodup
      (nodup_enumSubIdeals l₁) (nodup_enumSubIdeals l₂)).mpr fun s => by
      simp only [mem_enumSubIdeals, hp.mem_iff]))

theorem nodup_enumIdealsVal (m : Multiset P) : (enumIdealsVal m).Nodup :=
  Quot.inductionOn m (fun l => Multiset.coe_nodup.mpr (nodup_enumSubIdeals l))

theorem mem_enumIdealsVal {m : Multiset P} {s : Finset P} :
    s ∈ enumIdealsVal m ↔ (∀ z ∈ s, z ∈ m) ∧ (∀ a ∈ m, ∀ b ∈ s, a ≤ b → a ∈ s) := by
  rcases m with ⟨l⟩
  change s ∈ (enumSubIdeals l : Multiset (Finset P)) ↔
    (∀ z ∈ s, z ∈ (l : Multiset P)) ∧ (∀ a ∈ (l : Multiset P), ∀ b ∈ s, a ≤ b → a ∈ s)
  simp only [Multiset.mem_coe, mem_enumSubIdeals]

/-- Lift `enumSubIdeals` to a `Finset (Finset P)` from `Multiset P`. -/
def enumIdealsMultiset (m : Multiset P) : Finset (Finset P) :=
  ⟨enumIdealsVal m, nodup_enumIdealsVal m⟩

theorem mem_enumIdealsMultiset [Fintype P] {s : Finset P} :
    s ∈ enumIdealsMultiset (Finset.univ : Finset P).val ↔
      ∀ ⦃x y : P⦄, y ∈ s → x ≤ y → x ∈ s := by
  rw [enumIdealsMultiset, Finset.mem_mk, mem_enumIdealsVal]
  constructor
  · intro h x y hy hxy
    exact h.2 x (Finset.mem_val.mpr (mem_univ x)) y hy hxy
  · intro h
    exact ⟨fun z _ => Finset.mem_val.mpr (mem_univ z), fun a _ b hb hab => h hb hab⟩

instance instFintype [Fintype P] : Fintype (OrderIdeal P) where
  elems := (enumIdealsMultiset (Finset.univ : Finset P).val).attach.map
    ⟨fun s => ⟨s.1, mem_enumIdealsMultiset.mp s.2⟩,
     fun s₁ s₂ h => Subtype.ext (congrArg OrderIdeal.carrier h)⟩
  complete I := by
    simp only [mem_map, mem_attach, true_and]
    exact ⟨⟨I.carrier, mem_enumIdealsMultiset.mpr I.isLower⟩, rfl⟩

end FintypeInstance

/-! ### Hasse Cover Relation, Addable Elements, and Maximal Elements -/

section Covers

variable {P : Type*} [PartialOrder P]

/-- Hasse cover relation on `OrderIdeal P`: `I ⊂ J` and `|J| = |I| + 1`. -/
def Covers (I J : OrderIdeal P) : Prop :=
  I.carrier ⊂ J.carrier ∧ J.card = I.card + 1

instance [DecidableEq P] : DecidableRel (@Covers P _) :=
  fun I J => inferInstanceAs (Decidable (I.carrier ⊂ J.carrier ∧ J.card = I.card + 1))

/-- An element `x : P` is addable to `I` (`x ∈ min(P \ I)`) iff `x ∉ I` and every strict
predecessor `y < x` already belongs to `I`. -/
def addable (I : OrderIdeal P) (x : P) : Prop :=
  x ∉ I ∧ ∀ y : P, y < x → y ∈ I

/-- An element `u : P` is maximal in `I` (`u ∈ max(I)`) iff `u ∈ I` and no `y ∈ I` has `u < y`. -/
def isMaximal (I : OrderIdeal P) (u : P) : Prop :=
  u ∈ I ∧ ∀ y ∈ I, ¬ u < y

instance [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (I : OrderIdeal P) (x : P) : Decidable (I.addable x) :=
  decidable_of_iff (x ∉ I ∧ ∀ y : P, (y ≤ x ∧ ¬ x ≤ y) → y ∈ I)
    (by simp only [addable, lt_iff_le_not_ge])

instance [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (I : OrderIdeal P) (u : P) : Decidable (I.isMaximal u) :=
  decidable_of_iff (u ∈ I ∧ ∀ y ∈ I, ¬ (u ≤ y ∧ ¬ y ≤ u))
    (by simp only [isMaximal, lt_iff_le_not_ge])

/-- Insert an addable element `x` into an order ideal `I`. -/
def ins [DecidableEq P] (I : OrderIdeal P) (x : P) (hx : I.addable x) : OrderIdeal P where
  carrier := insert x I.carrier
  isLower := fun z y hy hzy => by
    rcases mem_insert.mp hy with rfl | hyI
    · rcases eq_or_lt_of_le hzy with rfl | hlt
      · exact mem_insert_self z I.carrier
      · exact mem_insert_of_mem (hx.2 z hlt)
    · exact mem_insert_of_mem (I.isLower hyI hzy)

@[simp]
theorem ins_carrier [DecidableEq P] (I : OrderIdeal P) (x : P) (hx : I.addable x) :
    (I.ins x hx).carrier = insert x I.carrier := rfl

@[simp]
theorem card_ins [DecidableEq P] (I : OrderIdeal P) (x : P) (hx : I.addable x) :
    (I.ins x hx).card = I.card + 1 := card_insert_of_notMem hx.1

/-- Delete a maximal element `u` from an order ideal `I`. -/
def eraseMax [DecidableEq P] (I : OrderIdeal P) (u : P) (hu : I.isMaximal u) : OrderIdeal P where
  carrier := I.carrier.erase u
  isLower := fun z y hy hzy => by
    obtain ⟨hyu, hyI⟩ := mem_erase.mp hy
    refine mem_erase.mpr ⟨?_, I.isLower hyI hzy⟩
    rintro rfl
    exact hu.2 y hyI (lt_of_le_of_ne hzy hyu.symm)

@[simp]
theorem eraseMax_carrier [DecidableEq P] (I : OrderIdeal P) (u : P) (hu : I.isMaximal u) :
    (I.eraseMax u hu).carrier = I.carrier.erase u := rfl

theorem covers_ins [DecidableEq P] (I : OrderIdeal P) (x : P) (hx : I.addable x) :
    Covers I (I.ins x hx) :=
  ⟨ssubset_insert hx.1, card_insert_of_notMem hx.1⟩

theorem covers_eraseMax [DecidableEq P] (I : OrderIdeal P) (u : P) (hu : I.isMaximal u) :
    Covers (I.eraseMax u hu) I := by
  refine ⟨erase_ssubset hu.1, ?_⟩
  have hpos : 0 < I.carrier.card := card_pos.mpr ⟨u, hu.1⟩
  have herase : (I.carrier.erase u).card = I.carrier.card - 1 := card_erase_of_mem hu.1
  change I.carrier.card = (I.carrier.erase u).card + 1
  omega

/-- `Covers I J` holds iff `J` is obtained from `I` by inserting a single addable element `x`. -/
theorem covers_iff_exists_addable [DecidableEq P] {I J : OrderIdeal P} :
    Covers I J ↔ ∃ x : P, I.addable x ∧ J.carrier = insert x I.carrier := by
  constructor
  · rintro ⟨hssub, hcard⟩
    have hdiff_card : (J.carrier \ I.carrier).card = 1 := by
      rw [card_sdiff_of_subset hssub.subset]
      change J.card - I.card = 1
      omega
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp hdiff_card
    have hx_mem : x ∈ J.carrier \ I.carrier := by rw [hx_eq]; exact mem_singleton_self x
    obtain ⟨hxJ, hxI⟩ := mem_sdiff.mp hx_mem
    have hJ_eq : J.carrier = insert x I.carrier := by
      ext z
      simp only [mem_insert]
      constructor
      · intro hzJ
        by_cases hzI : z ∈ I.carrier
        · exact Or.inr hzI
        · have hz_sdiff : z ∈ J.carrier \ I.carrier := mem_sdiff.mpr ⟨hzJ, hzI⟩
          rw [hx_eq, mem_singleton] at hz_sdiff
          exact Or.inl hz_sdiff
      · rintro (rfl | hzI)
        · exact hxJ
        · exact hssub.subset hzI
    refine ⟨x, ⟨hxI, fun y hyx => ?_⟩, hJ_eq⟩
    have hyJ : y ∈ J.carrier := J.isLower hxJ hyx.le
    rw [hJ_eq, mem_insert] at hyJ
    rcases hyJ with rfl | hyI
    · exact absurd hyx (lt_irrefl y)
    · exact hyI
  · rintro ⟨x, hx, hJ⟩
    have hsub : I.carrier ⊂ J.carrier := by
      rw [hJ]
      exact ssubset_insert hx.1
    refine ⟨hsub, ?_⟩
    change J.carrier.card = I.carrier.card + 1
    rw [hJ, card_insert_of_notMem hx.1]

/-- `Covers I J` holds iff `I` is obtained from `J` by erasing a maximal element `u ∈ max(J)`. -/
theorem covers_iff_exists_maximal [DecidableEq P] {I J : OrderIdeal P} :
    Covers I J ↔ ∃ u : P, J.isMaximal u ∧ I.carrier = J.carrier.erase u := by
  rw [covers_iff_exists_addable]
  constructor
  · rintro ⟨u, hu, hJ⟩
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · rw [← mem_carrier, hJ]; exact mem_insert_self u I.carrier
    · intro y hyJ huy
      rw [← mem_carrier, hJ, mem_insert] at hyJ
      rcases hyJ with rfl | hyI
      · exact lt_irrefl y huy
      · exact hu.1 (I.isLower hyI huy.le)
    · rw [hJ, erase_insert hu.1]
  · rintro ⟨u, hu, hI⟩
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · rw [← mem_carrier, hI]; exact notMem_erase u J.carrier
    · intro y hyu
      rw [← mem_carrier, hI, mem_erase]
      exact ⟨ne_of_lt hyu, J.isLower hu.1 hyu.le⟩
    · rw [hI, insert_erase hu.1]

/-- `Covers I J` is equivalent to Mathlib's lattice cover relation `I ⋖ J` (`CovBy I J`). -/
theorem covers_iff_covBy [DecidableEq P] {I J : OrderIdeal P} :
    Covers I J ↔ I ⋖ J := by
  constructor
  · rintro ⟨hssub, hcard⟩
    refine ⟨hssub, fun K hIK hKJ => ?_⟩
    have h1 : I.card < K.card := card_lt_card hIK
    have h2 : K.card < J.card := card_lt_card hKJ
    omega
  · intro hcov
    have hssub : I.carrier ⊂ J.carrier := hcov.lt
    -- Pick a minimal element of `J \ I` so `insert x I` is an order ideal inside `J`
    have hnonempty : (J.carrier \ I.carrier).Nonempty :=
      sdiff_nonempty.mpr (ssubset_iff_subset_not_subset.mp hssub).2
    obtain ⟨x, hx_sdiff, hxmin⟩ := (J.carrier \ I.carrier).exists_minimal hnonempty
    obtain ⟨hxJ, hxI⟩ := mem_sdiff.mp hx_sdiff
    have hx_add : I.addable x := by
      refine ⟨hxI, fun y hyx => ?_⟩
      by_contra hyI
      have hy_sdiff : y ∈ J.carrier \ I.carrier :=
        mem_sdiff.mpr ⟨J.isLower hxJ hyx.le, hyI⟩
      exact hyx.not_ge (hxmin hy_sdiff hyx.le)
    let K := I.ins x hx_add
    have hIK : I < K := ssubset_insert hxI
    have hKJ_le : K ≤ J := insert_subset_iff.mpr ⟨hxJ, hssub.subset⟩
    rcases eq_or_lt_of_le hKJ_le with rfl | hKJ
    · exact ⟨hssub, card_insert_of_notMem hxI⟩
    · exact absurd (hcov.2 hIK hKJ) False.elim

theorem unique_addable_of_covers [DecidableEq P] {I J : OrderIdeal P} {x y : P}
    (hx : J.carrier = insert x I.carrier) (hxI : x ∉ I)
    (hy : J.carrier = insert y I.carrier) (hyI : y ∉ I) : x = y := by
  have hxJ : x ∈ insert y I.carrier := by rw [← hy, hx]; exact mem_insert_self x I.carrier
  rcases mem_insert.mp hxJ with rfl | hx_in
  · rfl
  · exact absurd hx_in hxI

end Covers

end OrderIdeal

/-! ### Operators `U`, `E`, `F`, `H` and the `sl_2` Commutator Equation -/

section Operators

open OrderIdeal

variable (P : Type*) [PartialOrder P]

/-- Plain unweighted raising operator `U` on `OrderIdeal P`:
`(U e_J)_I = U I J = 1` iff `Covers J I` (`J ⋖ I`), and `0` otherwise. -/
def plainU [DecidableEq P] (R : Type*) [Zero R] [One R] :
    Matrix (OrderIdeal P) (OrderIdeal P) R :=
  fun I J => if Covers J I then 1 else 0

/-- Centered Cartan grading operator `H` on `OrderIdeal P`:
`(H e_I)_I = 2 |I| - |P|`, and `0` off the diagonal. -/
def cartanH [Fintype P] [DecidableEq P] (R : Type*) [Ring R] :
    Matrix (OrderIdeal P) (OrderIdeal P) R :=
  fun I J => if I = J then (2 * (I.card : R) - (Fintype.card P : R)) else 0

variable {P}

/-- Raising cover-support predicate: `E` is supported exclusively on Hasse up-steps `J ⋖ I`
(matrix entry `E I J` maps column `J` to row `I`). -/
def IsUpCoverSupported {R : Type*} [Zero R]
    (E : Matrix (OrderIdeal P) (OrderIdeal P) R) : Prop :=
  ∀ I J : OrderIdeal P, E I J ≠ 0 → Covers J I

/-- Lowering cover-support predicate: `F` is supported exclusively on Hasse down-steps `I ⋖ J`
(matrix entry `F I J` maps column `J` down to row `I`). -/
def IsDownCoverSupported {R : Type*} [Zero R]
    (F : Matrix (OrderIdeal P) (OrderIdeal P) R) : Prop :=
  ∀ I J : OrderIdeal P, F I J ≠ 0 → Covers I J

/-- Undirected Hasse-diagram support predicate: every nonzero entry `M I J` lies on a Hasse
cover edge (`Covers I J` or `Covers J I`). -/
def IsHasseSupported {R : Type*} [Zero R]
    (M : Matrix (OrderIdeal P) (OrderIdeal P) R) : Prop :=
  ∀ I J : OrderIdeal P, M I J ≠ 0 → Covers I J ∨ Covers J I

theorem IsDownCoverSupported.isHasseSupported {R : Type*} [Zero R]
    {F : Matrix (OrderIdeal P) (OrderIdeal P) R} (hF : IsDownCoverSupported F) :
    IsHasseSupported F :=
  fun I J hne => Or.inl (hF I J hne)

theorem IsUpCoverSupported.isHasseSupported {R : Type*} [Zero R]
    {E : Matrix (OrderIdeal P) (OrderIdeal P) R} (hE : IsUpCoverSupported E) :
    IsHasseSupported E :=
  fun I J hne => Or.inr (hE I J hne)

theorem plainU_isUpCoverSupported [DecidableEq P] (R : Type*) [Zero R] [One R] :
    IsUpCoverSupported (plainU P R) := by
  intro I J hne
  simp only [plainU, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
  exact hne.1

/-- Exact `sl_2` commutator equation `[E, F] = H` on `OrderIdeal P`:
for all order ideals `I, J`, `(E * F - F * E) I J = 2 |I| - |P|` if `I = J` and `0` otherwise. -/
def IsCommutatorH [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type*} [Ring R]
    (E F : Matrix (OrderIdeal P) (OrderIdeal P) R) : Prop :=
  ∀ I J : OrderIdeal P,
    (E * F - F * E) I J = if I = J then (2 * (I.card : R) - (Fintype.card P : R)) else 0

theorem isCommutatorH_iff_eq_cartanH [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type*} [Ring R]
    (E F : Matrix (OrderIdeal P) (OrderIdeal P) R) :
    IsCommutatorH E F ↔ E * F - F * E = cartanH P R :=
  ⟨fun h => Matrix.ext h, fun h I J => congrFun (congrFun h I) J⟩

/-- A cover-supported `sl_2` triple `(E, F, H)` on `OrderIdeal P`. -/
def IsCoverSl2Triple [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type*} [Ring R]
    (E F : Matrix (OrderIdeal P) (OrderIdeal P) R) : Prop :=
  IsUpCoverSupported E ∧ IsDownCoverSupported F ∧ IsCommutatorH E F

/-- Any up-cover-supported operator `E` automatically satisfies `[H, E] = 2 E`. -/
theorem cartanH_comm_of_upCover [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type*} [CommRing R]
    {E : Matrix (OrderIdeal P) (OrderIdeal P) R} (hE : IsUpCoverSupported E) :
    cartanH P R * E - E * cartanH P R = (2 : R) • E := by
  ext I J
  simp only [Matrix.sub_apply, Matrix.mul_apply, cartanH, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hIJ : E I J = 0
  · simp [hIJ]
  · have hcov : Covers J I := hE I J hIJ
    have hcard : (I.card : R) = (J.card : R) + 1 := by
      rw [hcov.2, Nat.cast_add, Nat.cast_one]
    rw [hcard]
    ring

/-- Any down-cover-supported operator `F` automatically satisfies `[H, F] = -2 F`. -/
theorem cartanH_comm_of_downCover [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type*} [CommRing R]
    {F : Matrix (OrderIdeal P) (OrderIdeal P) R} (hF : IsDownCoverSupported F) :
    cartanH P R * F - F * cartanH P R = (-2 : R) • F := by
  ext I J
  simp only [Matrix.sub_apply, Matrix.mul_apply, cartanH, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hIJ : F I J = 0
  · simp [hIJ]
  · have hcov : Covers I J := hF I J hIJ
    have hcard : (J.card : R) = (I.card : R) + 1 := by
      rw [hcov.2, Nat.cast_add, Nat.cast_one]
    rw [hcard]
    ring

/-- Projecting an arbitrary Hasse-supported operator `M` onto its down-cover part `M⁻` preserves
all degree-`0` entries of `[E, M]` for any up-cover-supported `E`. Consequently, if `[E, M] = H`
for any `IsHasseSupported M`, then `[E, M⁻] = H` for the strictly down-cover-supported `M⁻`. -/
def downCoverPart [DecidableEq P] {R : Type*} [Zero R]
    (M : Matrix (OrderIdeal P) (OrderIdeal P) R) :
    Matrix (OrderIdeal P) (OrderIdeal P) R :=
  fun I J => if Covers I J then M I J else 0

theorem downCoverPart_isDownCoverSupported [DecidableEq P] {R : Type*} [Zero R]
    (M : Matrix (OrderIdeal P) (OrderIdeal P) R) :
    IsDownCoverSupported (downCoverPart M) := by
  intro I J hne
  simp only [downCoverPart, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
  exact hne.1

theorem comm_downCoverPart_of_isHasseSupported [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type*} [Ring R]
    {E M : Matrix (OrderIdeal P) (OrderIdeal P) R}
    (hE : IsUpCoverSupported E) (hM : IsHasseSupported M)
    (hcomm : IsCommutatorH E M) :
    IsCommutatorH E (downCoverPart M) := by
  intro I J
  by_cases hcard : I.card = J.card
  · have heq1 : (E * downCoverPart M) I J = (E * M) I J := by
      simp only [Matrix.mul_apply, downCoverPart]
      refine Finset.sum_congr rfl fun K _ => ?_
      by_cases hEK : E I K = 0
      · simp [hEK]
      · have hKI : Covers K I := hE I K hEK
        by_cases hMKJ : M K J = 0
        · simp [hMKJ]
        · rcases hM K J hMKJ with hcov | hcov
          · simp [hcov]
          · exfalso
            have h1 := hKI.2
            have h2 := hcov.2
            omega
    have heq2 : (downCoverPart M * E) I J = (M * E) I J := by
      simp only [Matrix.mul_apply, downCoverPart]
      refine Finset.sum_congr rfl fun K _ => ?_
      by_cases hEKJ : E K J = 0
      · simp [hEKJ]
      · have hJK : Covers J K := hE K J hEKJ
        by_cases hMIK : M I K = 0
        · simp [hMIK]
        · rcases hM I K hMIK with hcov | hcov
          · simp [hcov]
          · exfalso
            have h1 := hJK.2
            have h2 := hcov.2
            omega
    have h := hcomm I J
    simp only [Matrix.sub_apply] at h ⊢
    rw [heq1, heq2, h]
  · have hIJ : I ≠ J := fun heq => hcard (heq ▸ rfl)
    simp only [hIJ, ↓reduceIte, Matrix.sub_apply]
    have h1 : (E * downCoverPart M) I J = 0 := by
      simp only [Matrix.mul_apply, downCoverPart]
      refine Finset.sum_eq_zero fun K _ => ?_
      by_cases hEK : E I K = 0
      · simp [hEK]
      · have hKI := (hE I K hEK).2
        by_cases hKJ : Covers K J
        · exfalso; have := hKJ.2; omega
        · simp [hKJ]
    have h2 : (downCoverPart M * E) I J = 0 := by
      simp only [Matrix.mul_apply, downCoverPart]
      refine Finset.sum_eq_zero fun K _ => ?_
      by_cases hEKJ : E K J = 0
      · simp [hEKJ]
      · have hJK := (hE K J hEKJ).2
        by_cases hIK : Covers I K
        · exfalso; have := hIK.2; omega
        · simp [hIK]
    rw [h1, h2, sub_zero]

end Operators

end DominoLefschetz
