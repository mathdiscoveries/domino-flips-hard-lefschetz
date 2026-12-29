/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.ExtendedStatements
public import DominoLefschetz.MainTheorems

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# One-Step Extensions of a Balanced Chain of Markov Words

The map `v ↦ (centered rank of v without its last letter, last letter of v)` identifies the one-step
extension fiber of a balanced chain `B(m, p)` with the five-slice set `markovFiberSet m p`. The
classification `markovFiber_scd_unimodal_iff` is then carried over to the words.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.ExtensionFiber
open DominoLefschetz.Statement

theorem centered_eq_init_add_last {n : ℕ} (v : MarkovWord (n + 2)) :
    markovCentered v = markovCentered (markovInit v) + markovLast v := by
  unfold markovCentered markovInit markovLast
  exact Fin.sum_univ_castSucc _

theorem letter_inj {a b : Fin 5} (h : markovLetter a = markovLetter b) : a = b := by
  simp only [markovLetter] at h
  exact Fin.ext (by omega)

theorem centered_mono {k : ℕ} {u v : MarkovWord k} (h : markovLe u v) :
    markovCentered u ≤ markovCentered v :=
  Finset.sum_le_sum fun j _ => h j

theorem eq_of_le_of_centered {k : ℕ} {u v : MarkovWord k} (h : markovLe u v)
    (hc : markovCentered u = markovCentered v) : u = v := by
  have h2 := (Finset.sum_eq_sum_iff_of_le (fun j (_ : j ∈ Finset.univ) => h j)).1 hc
  exact Subtype.ext (funext fun j => letter_inj (h2 j (Finset.mem_univ j)))

theorem chain_le_iff {n m p : ℕ} {B : Finset (MarkovWord (n + 1))} (hB : IsBalancedChain m p B)
    {u v : MarkovWord (n + 1)} (hu : u ∈ B) (hv : v ∈ B) :
    markovLe u v ↔ markovCentered u ≤ markovCentered v := by
  refine ⟨centered_mono, fun h => ?_⟩
  rcases hB.2.1 u hu v hv with h1 | h1
  · exact h1
  · have := eq_of_le_of_centered h1 (le_antisymm (centered_mono h1) h)
    subst this
    exact h1

theorem chain_centered_inj {n m p : ℕ} {B : Finset (MarkovWord (n + 1))}
    (hB : IsBalancedChain m p B) {u v : MarkovWord (n + 1)} (hu : u ∈ B) (hv : v ∈ B)
    (h : markovCentered u = markovCentered v) : u = v :=
  eq_of_le_of_centered ((chain_le_iff hB hu hv).2 h.le) h

theorem last_bounds {n : ℕ} (v : MarkovWord (n + 2)) :
    -2 ≤ markovLast v ∧ markovLast v ≤ 2 := by
  have h := v.2.1 (Fin.last (n + 1))
  simpa [markovLast] using h

theorem last_transition {n : ℕ} (v : MarkovWord (n + 2)) :
    (markovLast v = -2 → markovLast (markovInit v) ≤ -1) ∧
    (markovLast v = 2 → 1 ≤ markovLast (markovInit v)) :=
  v.2.2 ⟨n, by omega⟩ (by simp)

/-- Append a letter. -/
def snoc {n : ℕ} (u : MarkovWord (n + 1)) (t : ℤ) (hb : -2 ≤ t ∧ t ≤ 2)
    (h1 : t = -2 → markovLast u ≤ -1) (h2 : t = 2 → 1 ≤ markovLast u) : MarkovWord (n + 2) :=
  ⟨Fin.snoc (α := fun _ => Fin 5) u.1 ⟨(t + 2).toNat, by omega⟩, by
    have hl : markovLetter ⟨(t + 2).toNat, by omega⟩ = t := by
      simp only [markovLetter]; omega
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last, hl]; simpa using hb
      · rw [Fin.snoc_castSucc]; exact u.2.1 i
    · obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), j = i.castSucc := ⟨⟨j.1, by omega⟩, rfl⟩
      subst hi
      rw [Fin.snoc_castSucc]
      by_cases hin : i.1 + 1 < n + 1
      · have e : (⟨i.castSucc.1 + 1, hj⟩ : Fin (n + 2)) = Fin.castSucc ⟨i.1 + 1, hin⟩ := rfl
        rw [e, Fin.snoc_castSucc]
        exact u.2.2 i hin
      · have hi : i = Fin.last n := Fin.ext (by have := i.2; simp; omega)
        subst hi
        have e : (⟨(Fin.last n).castSucc.1 + 1, hj⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
        rw [e, Fin.snoc_last, hl]
        exact ⟨h1, h2⟩⟩

theorem init_snoc {n : ℕ} (u : MarkovWord (n + 1)) (t : ℤ) (hb h1 h2) :
    markovInit (snoc u t hb h1 h2) = u := by
  apply Subtype.ext
  funext j
  simp [markovInit, snoc]

theorem last_snoc {n : ℕ} (u : MarkovWord (n + 1)) (t : ℤ) (hb h1 h2) :
    markovLast (snoc u t hb h1 h2) = t := by
  simp only [markovLast, snoc, Fin.snoc_last, markovLetter]
  omega

theorem word_ext {n : ℕ} {v w : MarkovWord (n + 2)} (h1 : markovInit v = markovInit w)
    (h2 : markovLast v = markovLast w) : v = w := by
  apply Subtype.ext
  funext j
  refine Fin.lastCases (letter_inj h2) (fun i => ?_) j
  exact congrFun (congrArg Subtype.val h1) i

theorem le_iff_init_last {n : ℕ} (v w : MarkovWord (n + 2)) :
    markovLe v w ↔ markovLe (markovInit v) (markovInit w) ∧ markovLast v ≤ markovLast w := by
  constructor
  · intro h
    exact ⟨fun j => h j.castSucc, h (Fin.last _)⟩
  · rintro ⟨h1, h2⟩ j
    exact Fin.lastCases h2 h1 j

theorem mem_fiberSet_iff {m p : ℕ} (x : ℤ × ℤ) :
    x ∈ markovFiberSet m p ↔ IsMarkovFiberElem m p x := by
  unfold markovFiberSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, Finset.mem_Icc.2 ?_⟩
  split_ifs at h3 h4 <;> constructor <;> omega

theorem appendable_neg_two_iff {n m p : ℕ} {B : Finset (MarkovWord (n + 1))}
    (hB : IsBalancedChain m p B) {u : MarkovWord (n + 1)} (hu : u ∈ B) :
    (∃ v, markovInit v = u ∧ markovLast v = -2) ↔ markovCentered u < -(m : ℤ) + p := by
  constructor
  · rintro ⟨v, rfl, hv⟩
    have h := (last_transition v).1 hv
    by_contra hc
    have h3 := hB.2.2.2.2 _ hu
    by_cases h4 : markovCentered (markovInit v) ≤ (m : ℤ) - p
    · have := h3.2.1 (by omega) h4; omega
    · have := h3.2.2 (by omega); omega
  · intro h
    exact ⟨snoc u (-2) (by omega) (fun _ => (hB.2.2.2.2 u hu).1 h) (by omega),
      init_snoc .., last_snoc ..⟩

theorem appendable_two_iff {n m p : ℕ} {B : Finset (MarkovWord (n + 1))}
    (hB : IsBalancedChain m p B) {u : MarkovWord (n + 1)} (hu : u ∈ B) :
    (∃ v, markovInit v = u ∧ markovLast v = 2) ↔ (m : ℤ) - p < markovCentered u := by
  constructor
  · rintro ⟨v, rfl, hv⟩
    have h := (last_transition v).2 hv
    by_contra hc
    have h3 := hB.2.2.2.2 _ hu
    by_cases h4 : -(m : ℤ) + p ≤ markovCentered (markovInit v)
    · have := h3.2.1 h4 (by omega); omega
    · have := h3.1 (by omega); omega
  · intro h
    exact ⟨snoc u 2 (by omega) (by omega) (fun _ => (hB.2.2.2.2 u hu).2.2 h),
      init_snoc .., last_snoc ..⟩

theorem image_mem {n m p : ℕ} {B : Finset (MarkovWord (n + 1))} (hB : IsBalancedChain m p B)
    {v : MarkovWord (n + 2)} (hv : InExtensionFiber B v) :
    (markovCentered (markovInit v), markovLast v) ∈ markovFiberSet m p := by
  rw [mem_fiberSet_iff]
  have hr := hB.2.2.1 _ hv
  have hb := last_bounds v
  have ha := appendable_neg_two_iff hB hv
  have hc := appendable_two_iff hB hv
  refine ⟨hr.1, hr.2, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hb.1
    · have : markovLast v ≠ -2 := fun h2 => h (ha.1 ⟨v, rfl, h2⟩)
      omega
  · dsimp only
    split_ifs with h
    · exact hb.2
    · have : markovLast v ≠ 2 := fun h2 => h (hc.1 ⟨v, rfl, h2⟩)
      omega

theorem orderIso_exists {n m p : ℕ} {B : Finset (MarkovWord (n + 1))}
    (hB : IsBalancedChain m p B) :
    ∃ f : { v : MarkovWord (n + 2) // InExtensionFiber B v } ≃ { x // x ∈ markovFiberSet m p },
      (∀ v, (f v).1 = (markovCentered (markovInit v.1), markovLast v.1)) ∧
      (∀ v w, markovLe v.1 w.1 ↔ markovFiberLe (f v).1 (f w).1) ∧
      (∀ v, markovCentered v.1 = markovFiberRank (f v).1) := by
  let g : { v : MarkovWord (n + 2) // InExtensionFiber B v } → { x // x ∈ markovFiberSet m p } :=
    fun v => ⟨(markovCentered (markovInit v.1), markovLast v.1), image_mem hB v.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro v w h
      have h' := congrArg Subtype.val h
      have h1 : markovCentered (markovInit v.1) = markovCentered (markovInit w.1) :=
        congrArg Prod.fst h'
      exact Subtype.ext (word_ext (chain_centered_inj hB v.2 w.2 h1) (congrArg Prod.snd h'))
    · rintro ⟨⟨r, y⟩, hx⟩
      obtain ⟨h1, h2, h3, h4⟩ := (mem_fiberSet_iff _).1 hx
      dsimp only at h1 h2 h3 h4
      obtain ⟨u, hu, hur⟩ := hB.2.2.2.1 r h1 h2
      have hs := hB.2.2.2.2 u hu
      rw [hur] at hs
      have hb : -2 ≤ y ∧ y ≤ 2 := by split_ifs at h3 h4 <;> constructor <;> omega
      let v := snoc u y hb
        (fun hy => hs.1 (by by_contra hc; rw [ite_eq_right hc] at h3; omega))
        (fun hy => hs.2.2 (by by_contra hc; rw [ite_eq_right hc] at h4; omega))
      have hi : markovInit v = u := init_snoc ..
      have hl : markovLast v = y := last_snoc ..
      refine ⟨⟨v, by unfold InExtensionFiber; rw [hi]; exact hu⟩, Subtype.ext ?_⟩
      change (markovCentered (markovInit v), markovLast v) = (r, y)
      rw [hi, hl, hur]
  refine ⟨Equiv.ofBijective g hg, fun v => rfl, fun v w => ?_, fun v => ?_⟩
  · rw [le_iff_init_last, chain_le_iff hB v.2 w.2]; rfl
  · exact centered_eq_init_add_last v.1

theorem levelCard_eq {n m p : ℕ} {B : Finset (MarkovWord (n + 1))}
    (hB : IsBalancedChain m p B) (s : ℤ) :
    extensionLevelCard B s = markovFiberLevelCard m p s := by
  obtain ⟨f, -, -, hr⟩ := orderIso_exists hB
  unfold extensionLevelCard markovFiberLevelCard
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun v => ⟨(f ⟨v.1, v.2.1⟩).1, Finset.mem_filter.2
        ⟨(f ⟨v.1, v.2.1⟩).2, (hr ⟨v.1, v.2.1⟩).symm.trans v.2.2⟩⟩
      invFun := fun x => ⟨(f.symm ⟨x.1, (Finset.mem_filter.1 x.2).1⟩).1,
        (f.symm ⟨x.1, (Finset.mem_filter.1 x.2).1⟩).2, by
          rw [hr, Equiv.apply_symm_apply]; exact (Finset.mem_filter.1 x.2).2⟩
      left_inv := fun v => by simp
      right_inv := fun x => by simp }

theorem scd_iff {n m p : ℕ} {B : Finset (MarkovWord (n + 1))} (hB : IsBalancedChain m p B) :
    (∃ S, IsExtensionSCD B S) ↔ ∃ S, IsMarkovFiberSCD m p S := by
  classical
  obtain ⟨f, -, ho, hr⟩ := orderIso_exists hB
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    let F : Finset (MarkovWord (n + 2)) → Finset (ℤ × ℤ) := fun C =>
      (C.subtype (InExtensionFiber B)).image fun v => (f v).1
    have hF : ∀ C x, x ∈ F C ↔ ∃ v, v.1 ∈ C ∧ (f v).1 = x := by
      intro C x; simp [F]
    refine ⟨S.image F, ?_, ?_, ?_⟩
    · intro D hD
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hD
      obtain ⟨⟨v, hv⟩, hin, hch, L, hL1, hL2⟩ := h1 C hC
      refine ⟨⟨_, (hF C _).2 ⟨⟨v, hin v hv⟩, hv, rfl⟩⟩, ?_, ?_, L, ?_, ?_⟩
      · intro x hx
        obtain ⟨v, -, rfl⟩ := (hF C x).1 hx
        exact (f v).2
      · intro x hx y hy
        obtain ⟨v, hv, rfl⟩ := (hF C x).1 hx
        obtain ⟨w, hw, rfl⟩ := (hF C y).1 hy
        exact (hch v.1 hv w.1 hw).imp (ho v w).1 (ho w v).1
      · intro s hs1 hs2
        obtain ⟨v, hv, hvs⟩ := hL1 s hs1 hs2
        exact ⟨_, (hF C _).2 ⟨⟨v, hin v hv⟩, hv, rfl⟩, by rw [← hr]; exact hvs⟩
      · intro x hx
        obtain ⟨v, hv, rfl⟩ := (hF C x).1 hx
        rw [← hr]; exact hL2 v.1 hv
    · intro D₁ hD₁ D₂ hD₂ hne
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.1 hD₁
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.1 hD₂
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨v, hv, rfl⟩ := (hF C₁ x).1 hx1
      obtain ⟨w, hw, hwv⟩ := (hF C₂ _).1 hx2
      have : w = v := f.injective (Subtype.ext hwv)
      subst this
      exact Finset.disjoint_left.1 (h2 C₁ hC₁ C₂ hC₂ fun h => hne (by rw [h])) hv hw
    · intro x hx
      obtain ⟨C, hC, hvC⟩ := h3 (f.symm ⟨x, hx⟩).1 (f.symm ⟨x, hx⟩).2
      exact ⟨F C, Finset.mem_image_of_mem F hC, (hF C x).2 ⟨_, hvC, by simp⟩⟩
  · rintro ⟨S, h1, h2, h3⟩
    let F : Finset (ℤ × ℤ) → Finset (MarkovWord (n + 2)) := fun D =>
      (D.subtype (· ∈ markovFiberSet m p)).image fun x => (f.symm x).1
    have hF : ∀ D (v : { v // InExtensionFiber B v }), v.1 ∈ F D ↔ (f v).1 ∈ D := by
      intro D v
      simp only [F, Finset.mem_image, Finset.mem_subtype]
      constructor
      · rintro ⟨x, hx, hxv⟩
        have : f.symm x = v := Subtype.ext hxv
        rw [← this]; simpa using hx
      · intro h; exact ⟨f v, h, by simp⟩
    have hF' : ∀ D w, w ∈ F D → InExtensionFiber B w := by
      intro D w hw
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
      exact (f.symm x).2
    refine ⟨S.image F, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨⟨x, hx⟩, hin, hch, L, hL1, hL2⟩ := h1 D hD
      have back : ∀ y (hy : y ∈ D), (f.symm ⟨y, hin hy⟩).1 ∈ F D := fun y hy =>
        (hF D _).2 (by simpa using hy)
      refine ⟨⟨_, back x hx⟩, hF' D, ?_, L, ?_, ?_⟩
      · intro v hv w hw
        exact (hch _ ((hF D ⟨v, hF' D v hv⟩).1 hv) _ ((hF D ⟨w, hF' D w hw⟩).1 hw)).imp
          (ho _ _).2 (ho _ _).2
      · intro s hs1 hs2
        obtain ⟨y, hy, hys⟩ := hL1 s hs1 hs2
        exact ⟨_, back y hy, by rw [hr]; simpa using hys⟩
      · intro v hv
        have := hL2 _ ((hF D ⟨v, hF' D v hv⟩).1 hv)
        rw [← hr] at this; exact this
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.1 hC₁
      obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.1 hC₂
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact Finset.disjoint_left.1 (h2 D₁ hD₁ D₂ hD₂ fun h => hne (by rw [h]))
        ((hF D₁ ⟨v, hF' _ v hv1⟩).1 hv1) ((hF D₂ ⟨v, hF' _ v hv1⟩).1 hv2)
    · intro v hv
      obtain ⟨D, hD, hvD⟩ := h3 _ (f ⟨v, hv⟩).2
      exact ⟨F D, Finset.mem_image_of_mem F hD, (hF D ⟨v, hv⟩).2 hvD⟩

theorem classification {n m p : ℕ} {B : Finset (MarkovWord (n + 1))}
    (hB : IsBalancedChain m p B) :
    (∀ s : ℤ, extensionLevelCard B (-s) = extensionLevelCard B s) ∧
    ((∃ S, IsExtensionSCD B S) ↔ p ≤ 3) ∧
    (IsExtensionUnimodal B ↔ p ≤ 3) ∧
    (4 ≤ p → extensionLevelCard B (-((m : ℤ) - 1)) = 4 ∧ extensionLevelCard B 0 = 3 ∧
      extensionLevelCard B ((m : ℤ) - 1) = 4) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := markovFiber_scd_unimodal_iff hB.1
  have hl : extensionLevelCard B = markovFiberLevelCard m p := funext (levelCard_eq hB)
  refine ⟨by rw [hl]; exact h1, (scd_iff hB).trans h2, ?_, by rw [hl]; exact h5⟩
  rw [← h3]
  unfold IsExtensionUnimodal IsMarkovFiberUnimodal
  rw [hl]

end DominoLefschetz.ExtensionFiber
