/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.MarkovWords

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

set_option autoImplicit false

/-!
# Cutting `L(3, 2k)` at an Inner Column

Let `m, n ≥ 2` and `k = m + n`. The poset `P_{3, 2k}` consists of a copy of `P_{3, 2m}` on the left,
a copy of `P_{3, 2n}` on the right, and the two elements `a_m < d_m` between them. An order ideal
contains neither of the two, or `a_m` only, or both, and this splits `L(3, 2k)` into three pieces:

- `cutIso00`: the ideals with neither are `S_0^{(m)} × S_0^{(n)}`, with equal ranks;
- `cutIso10`: the ideals with `a_m` only are `L(3, 2m) × L(3, 2n)`, with ranks raised by `1`;
- `cutIso11`: the ideals with both are `S_2^{(m)} × S_2^{(n)}`, with ranks raised by `2`.

Here `S_0^{(k)}` and `S_2^{(k)}` are the Markov words of length `k` whose last letter is `≤ -1`,
or `≥ 1`, with the componentwise order. Exactly `2 |S_0^{(m)}| |S_0^{(n)}|` covers of `L(3, 2k)`
join different pieces (`card_cutEdges`): `32` on `3 × 8` and `120` on `3 × 10`. The numbers
`s_k = |S_0^{(k)}|` satisfy `s_{k+2} = 4 s_{k+1} - s_k` for `k ≥ 2`, with `s_2 = 4` and `s_3 = 15`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.InnerCut

open Finset OrderIdeal

/-! ## 1. The two copies and the two elements between them -/

/-- The element `b_{k-1}` of `P_{3, 2k}`. -/
def bLast {k : ℕ} (hk : 2 ≤ k) : DominoPoset 3 (2 * k) := elemB hk ⟨k - 1, by omega⟩
/-- The element `c_{k-1}` of `P_{3, 2k}`. -/
def cLast {k : ℕ} (hk : 2 ≤ k) : DominoPoset 3 (2 * k) := elemC hk ⟨k - 1, by omega⟩
/-- The element `b_0` of `P_{3, 2k}`. -/
def bFirst {k : ℕ} (hk : 2 ≤ k) : DominoPoset 3 (2 * k) := elemB hk ⟨0, by omega⟩
/-- The element `c_0` of `P_{3, 2k}`. -/
def cFirst {k : ℕ} (hk : 2 ≤ k) : DominoPoset 3 (2 * k) := elemC hk ⟨0, by omega⟩

section Elements

variable {m n : ℕ}

/-- `P_{3, 2m} → P_{3, 2(m+n)}`, which keeps rows and columns. -/
def cutL (hm : 2 ≤ m) (x : DominoPoset 3 (2 * m)) : DominoPoset 3 (2 * (m + n)) :=
  DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two (m + n))
    x.i x.j x.hi (by have := x.hj; omega)

/-- `P_{3, 2n} → P_{3, 2(m+n)}`, which moves every element `2m` columns to the right. -/
def cutR (hn : 2 ≤ n) (x : DominoPoset 3 (2 * n)) : DominoPoset 3 (2 * (m + n)) :=
  DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two (m + n))
    x.i (x.j + 2 * m) x.hi (by have := x.hj; omega)

/-- The element `a_m` of `P_{3, 2(m+n)}`. -/
def cutA (hm : 2 ≤ m) (hn : 2 ≤ n) : DominoPoset 3 (2 * (m + n)) :=
  elemA (by omega) ⟨m, by omega⟩ (by change 0 < m; omega)

/-- The element `d_m` of `P_{3, 2(m+n)}`. -/
def cutD (hm : 2 ≤ m) (hn : 2 ≤ n) : DominoPoset 3 (2 * (m + n)) :=
  elemD (by omega) ⟨m, by omega⟩ (by change 0 < m; omega)

variable (hm : 2 ≤ m) (hn : 2 ≤ n)

theorem col_cutL (x : DominoPoset 3 (2 * m)) :
    (chainCol (cutL (n := n) hm x)).1 = (chainCol x).1 := rfl

theorem thresh_cutL (x : DominoPoset 3 (2 * m)) :
    chainThresh (cutL (n := n) hm x) = chainThresh x := rfl

theorem col_cutR (x : DominoPoset 3 (2 * n)) :
    (chainCol (cutR (m := m) hn x)).1 = (chainCol x).1 + m := by
  simp only [chainCol, cutR, DominoPoset.mkLayer0]; omega

theorem thresh_cutR (x : DominoPoset 3 (2 * n)) :
    chainThresh (cutR (m := m) hn x) = chainThresh x := by
  simp only [chainThresh, cutR, DominoPoset.mkLayer0, gridParity]; omega

theorem col_cutA : (chainCol (cutA hm hn)).1 = m := by simp [cutA]
theorem thresh_cutA : chainThresh (cutA hm hn) = -1 := by simp [cutA]
theorem col_cutD : (chainCol (cutD hm hn)).1 = m := by simp [cutD]
theorem thresh_cutD : chainThresh (cutD hm hn) = 2 := by simp [cutD]

theorem thresh_range (x : DominoPoset 3 (2 * m)) :
    -1 ≤ chainThresh x ∧ chainThresh x ≤ 2 ∧
      ((chainCol x).1 = 0 → 0 ≤ chainThresh x ∧ chainThresh x ≤ 1) := by
  have h := chainThresh_bounds x
  split_ifs at h with h0
  · exact ⟨by omega, by omega, fun _ => h⟩
  · exact ⟨h.1, h.2, fun h' => absurd h' h0⟩

theorem cutL_le_iff (x y : DominoPoset 3 (2 * m)) :
    cutL (n := n) hm x ≤ cutL hm y ↔ x ≤ y := by
  rw [domino3_le_iff (by omega), domino3_le_iff hm]
  simp only [col_cutL, thresh_cutL]

theorem cutR_le_iff (x y : DominoPoset 3 (2 * n)) :
    cutR (m := m) hn x ≤ cutR hn y ↔ x ≤ y := by
  rw [domino3_le_iff (by omega), domino3_le_iff hn]
  simp only [col_cutR, thresh_cutR]
  omega

theorem not_cutL_le_cutR (x : DominoPoset 3 (2 * m)) (y : DominoPoset 3 (2 * n)) :
    ¬ cutL hm x ≤ cutR hn y := by
  rw [domino3_le_iff (by omega)]
  simp only [col_cutL, thresh_cutL, col_cutR, thresh_cutR]
  have := (chainCol x).2; have := thresh_range y
  omega

theorem not_cutR_le_cutL (x : DominoPoset 3 (2 * m)) (y : DominoPoset 3 (2 * n)) :
    ¬ cutR hn y ≤ cutL hm x := by
  rw [domino3_le_iff (by omega)]
  simp only [col_cutL, thresh_cutL, col_cutR, thresh_cutR]
  have := (chainCol x).2; have := thresh_range y
  omega

theorem cutA_le_cutL_iff (x : DominoPoset 3 (2 * m)) :
    cutA hm hn ≤ cutL hm x ↔ bLast hm ≤ x := by
  rw [domino3_le_iff (by omega), domino3_le_iff hm]
  simp only [col_cutL, thresh_cutL, col_cutA, thresh_cutA, bLast, chainCol_elemB,
    chainThresh_elemB]
  have := (chainCol x).2
  constructor
  · intro h; left; omega
  · intro h; exact Or.inr (Or.inr ⟨by omega, trivial, by omega⟩)

theorem cutA_le_cutR_iff (y : DominoPoset 3 (2 * n)) :
    cutA hm hn ≤ cutR hn y ↔ bFirst hn ≤ y := by
  rw [domino3_le_iff (by omega), domino3_le_iff hn]
  simp only [col_cutR, thresh_cutR, col_cutA, thresh_cutA, bFirst, chainCol_elemB,
    chainThresh_elemB]
  have := thresh_range y
  omega

theorem cutL_le_cutD_iff (x : DominoPoset 3 (2 * m)) :
    cutL hm x ≤ cutD hm hn ↔ x ≤ cLast hm := by
  rw [domino3_le_iff (by omega), domino3_le_iff hm]
  simp only [col_cutL, thresh_cutL, col_cutD, thresh_cutD, cLast, chainCol_elemC,
    chainThresh_elemC]
  have := (chainCol x).2
  constructor
  · intro h; left; omega
  · intro h; exact Or.inr (Or.inl ⟨by omega, by omega, trivial⟩)

theorem cutR_le_cutD_iff (y : DominoPoset 3 (2 * n)) :
    cutR hn y ≤ cutD hm hn ↔ y ≤ cFirst hn := by
  rw [domino3_le_iff (by omega), domino3_le_iff hn]
  simp only [col_cutR, thresh_cutR, col_cutD, thresh_cutD, cFirst, chainCol_elemC,
    chainThresh_elemC]
  have := thresh_range y
  omega

/-- `a_m` is minimal. -/
theorem le_cutA_iff (x : DominoPoset 3 (2 * (m + n))) : x ≤ cutA hm hn ↔ x = cutA hm hn := by
  refine ⟨fun h => ?_, fun h => h.le⟩
  have hk : 2 ≤ m + n := by omega
  rw [domino3_le_iff hk] at h
  simp only [col_cutA, thresh_cutA] at h
  have := thresh_range x
  refine domino3_ext_chain hk (Fin.ext ?_) ?_
  · rw [col_cutA]; omega
  · rw [thresh_cutA]; omega

/-- `d_m` is maximal. -/
theorem cutD_le_iff (x : DominoPoset 3 (2 * (m + n))) : cutD hm hn ≤ x ↔ x = cutD hm hn := by
  refine ⟨fun h => ?_, fun h => h.ge⟩
  have hk : 2 ≤ m + n := by omega
  rw [domino3_le_iff hk] at h
  simp only [col_cutD, thresh_cutD] at h
  have := thresh_range x
  refine domino3_ext_chain hk (Fin.ext ?_) ?_
  · rw [col_cutD]; omega
  · rw [thresh_cutD]; omega

theorem cutA_le_cutD : cutA hm hn ≤ cutD hm hn := by
  rw [domino3_le_iff (by omega)]
  exact Or.inl ⟨(col_cutA hm hn).trans (col_cutD hm hn).symm, by
    rw [thresh_cutA, thresh_cutD]; omega⟩

theorem cutA_ne_cutD : cutA hm hn ≠ cutD hm hn := fun h => by
  have := congrArg chainThresh h
  rw [thresh_cutA, thresh_cutD] at this
  omega

theorem cutL_injective : Function.Injective (cutL (n := n) hm) := fun x y h =>
  le_antisymm ((cutL_le_iff hm x y).mp h.le) ((cutL_le_iff hm y x).mp h.ge)

theorem cutR_injective : Function.Injective (cutR (m := m) hn) := fun x y h =>
  le_antisymm ((cutR_le_iff hn x y).mp h.le) ((cutR_le_iff hn y x).mp h.ge)

theorem cutL_ne_cutA (x : DominoPoset 3 (2 * m)) : cutL hm x ≠ cutA hm hn := fun h => by
  have := congrArg (fun z => (chainCol z).1) h
  simp only [col_cutL, col_cutA] at this
  have := (chainCol x).2
  omega

theorem cutL_ne_cutD (x : DominoPoset 3 (2 * m)) : cutL hm x ≠ cutD hm hn := fun h => by
  have := congrArg (fun z => (chainCol z).1) h
  simp only [col_cutL, col_cutD] at this
  have := (chainCol x).2
  omega

theorem cutR_ne_cutA (y : DominoPoset 3 (2 * n)) : cutR hn y ≠ cutA hm hn := fun h => by
  have h1 := congrArg (fun z => (chainCol z).1) h
  have h2 := congrArg chainThresh h
  simp only [col_cutR, col_cutA] at h1
  rw [thresh_cutR, thresh_cutA] at h2
  have := thresh_range y
  omega

theorem cutR_ne_cutD (y : DominoPoset 3 (2 * n)) : cutR hn y ≠ cutD hm hn := fun h => by
  have h1 := congrArg (fun z => (chainCol z).1) h
  have h2 := congrArg chainThresh h
  simp only [col_cutR, col_cutD] at h1
  rw [thresh_cutR, thresh_cutD] at h2
  have := thresh_range y
  omega

/-- The two copies and the two elements between them cover `P_{3, 2(m+n)}`. -/
theorem cut_cases (z : DominoPoset 3 (2 * (m + n))) :
    (∃ x, z = cutL hm x) ∨ (∃ y, z = cutR hn y) ∨ z = cutA hm hn ∨ z = cutD hm hn := by
  have hi := z.hi
  have hj := z.hj
  have hl := domino3_layer_zero (by omega) z
  rcases Nat.lt_trichotomy z.j (2 * m - 1) with h | h | h
  · exact Or.inl ⟨DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two m)
      z.i z.j hi (by omega), DominoPoset.ext rfl rfl hl⟩
  · rcases (by omega : z.i = 0 ∨ z.i = 1) with h0 | h0
    · exact Or.inr (Or.inr (Or.inl (DominoPoset.ext h0 h hl)))
    · exact Or.inr (Or.inr (Or.inr (DominoPoset.ext h0 h hl)))
  · exact Or.inr (Or.inl ⟨DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two n)
      z.i (z.j - 2 * m) hi (by omega),
      DominoPoset.ext rfl (by simp only [cutR, DominoPoset.mkLayer0]; omega) hl⟩)

end Elements

/-! ## 2. Restriction and gluing of order ideals -/

section Glue

variable {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)

/-- The part of an ideal in the left copy. -/
def leftPart (I : OrderIdeal (DominoPoset 3 (2 * (m + n)))) :
    OrderIdeal (DominoPoset 3 (2 * m)) where
  carrier := univ.filter fun x => cutL hm x ∈ I
  isLower x y hy hxy := by
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact I.isLower hy ((cutL_le_iff hm x y).mpr hxy)

/-- The part of an ideal in the right copy. -/
def rightPart (I : OrderIdeal (DominoPoset 3 (2 * (m + n)))) :
    OrderIdeal (DominoPoset 3 (2 * n)) where
  carrier := univ.filter fun x => cutR hn x ∈ I
  isLower x y hy hxy := by
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact I.isLower hy ((cutR_le_iff hn x y).mpr hxy)

theorem mem_leftPart {I : OrderIdeal (DominoPoset 3 (2 * (m + n)))} {x : DominoPoset 3 (2 * m)} :
    x ∈ leftPart hm I ↔ cutL hm x ∈ I := by simp [← mem_carrier, leftPart]

theorem mem_rightPart {I : OrderIdeal (DominoPoset 3 (2 * (m + n)))} {x : DominoPoset 3 (2 * n)} :
    x ∈ rightPart hn I ↔ cutR hn x ∈ I := by simp [← mem_carrier, rightPart]

/-- An ideal is determined by its two parts and by the elements `a_m`, `d_m` that it contains. -/
theorem le_iff_parts (I J : OrderIdeal (DominoPoset 3 (2 * (m + n)))) :
    I ≤ J ↔ leftPart hm I ≤ leftPart hm J ∧ rightPart hn I ≤ rightPart hn J ∧
      (cutA hm hn ∈ I → cutA hm hn ∈ J) ∧ (cutD hm hn ∈ I → cutD hm hn ∈ J) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun ha => h ha, fun hd => h hd⟩
    · exact (mem_leftPart hm).mpr (h ((mem_leftPart hm).mp hx))
    · exact (mem_rightPart hn).mpr (h ((mem_rightPart hn).mp hx))
  · rintro ⟨hl, hr, ha, hd⟩ z hz
    rcases cut_cases hm hn z with ⟨x, rfl⟩ | ⟨y, rfl⟩ | rfl | rfl
    · exact (mem_leftPart hm).mp (hl ((mem_leftPart hm).mpr hz))
    · exact (mem_rightPart hn).mp (hr ((mem_rightPart hn).mpr hz))
    · exact ha hz
    · exact hd hz

/-- The ideal with given parts that contains exactly the elements `e` of `{a_m, d_m}`. -/
def glue (A : OrderIdeal (DominoPoset 3 (2 * m))) (B : OrderIdeal (DominoPoset 3 (2 * n)))
    (e : Finset (DominoPoset 3 (2 * (m + n)))) (he : e ⊆ {cutA hm hn, cutD hm hn})
    (ha : cutA hm hn ∉ e → bLast hm ∉ A ∧ bFirst hn ∉ B)
    (hd : cutD hm hn ∈ e → cutA hm hn ∈ e ∧ cLast hm ∈ A ∧ cFirst hn ∈ B) :
    OrderIdeal (DominoPoset 3 (2 * (m + n))) where
  carrier := A.carrier.image (cutL hm) ∪ B.carrier.image (cutR hn) ∪ e
  isLower z w hw hzw := by
    simp only [mem_union, mem_image] at hw ⊢
    rcases hw with (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | hw
    · rcases cut_cases hm hn z with ⟨x', rfl⟩ | ⟨y', rfl⟩ | rfl | rfl
      · exact Or.inl (Or.inl ⟨x', A.isLower hx ((cutL_le_iff hm x' x).mp hzw), rfl⟩)
      · exact absurd hzw (not_cutR_le_cutL hm hn x y')
      · by_contra hne
        exact (ha fun h => hne (Or.inr h)).1
          (A.isLower hx ((cutA_le_cutL_iff hm hn x).mp hzw))
      · exact absurd ((cutD_le_iff hm hn _).mp hzw) (cutL_ne_cutD hm hn x)
    · rcases cut_cases hm hn z with ⟨x', rfl⟩ | ⟨y', rfl⟩ | rfl | rfl
      · exact absurd hzw (not_cutL_le_cutR hm hn x' y)
      · exact Or.inl (Or.inr ⟨y', B.isLower hy ((cutR_le_iff hn y' y).mp hzw), rfl⟩)
      · by_contra hne
        exact (ha fun h => hne (Or.inr h)).2
          (B.isLower hy ((cutA_le_cutR_iff hm hn y).mp hzw))
      · exact absurd ((cutD_le_iff hm hn _).mp hzw) (cutR_ne_cutD hm hn y)
    · rcases mem_insert.mp (he hw) with rfl | hw'
      · rw [(le_cutA_iff hm hn z).mp hzw]; exact Or.inr hw
      · obtain rfl := mem_singleton.mp hw'
        obtain ⟨h1, h2, h3⟩ := hd hw
        rcases cut_cases hm hn z with ⟨x', rfl⟩ | ⟨y', rfl⟩ | rfl | rfl
        · exact Or.inl (Or.inl ⟨x', A.isLower h2 ((cutL_le_cutD_iff hm hn x').mp hzw), rfl⟩)
        · exact Or.inl (Or.inr ⟨y', B.isLower h3 ((cutR_le_cutD_iff hm hn y').mp hzw), rfl⟩)
        · exact Or.inr h1
        · exact Or.inr hw

section
variable {A : OrderIdeal (DominoPoset 3 (2 * m))} {B : OrderIdeal (DominoPoset 3 (2 * n))}
    {e : Finset (DominoPoset 3 (2 * (m + n)))} (he : e ⊆ {cutA hm hn, cutD hm hn})
    (ha : cutA hm hn ∉ e → bLast hm ∉ A ∧ bFirst hn ∉ B)
    (hd : cutD hm hn ∈ e → cutA hm hn ∈ e ∧ cLast hm ∈ A ∧ cFirst hn ∈ B)

include he in
theorem cutL_notMem (x : DominoPoset 3 (2 * m)) : cutL hm x ∉ e := fun h => by
  rcases mem_insert.mp (he h) with h | h
  · exact cutL_ne_cutA hm hn x h
  · exact cutL_ne_cutD hm hn x (mem_singleton.mp h)

include he in
theorem cutR_notMem (y : DominoPoset 3 (2 * n)) : cutR hn y ∉ e := fun h => by
  rcases mem_insert.mp (he h) with h | h
  · exact cutR_ne_cutA hm hn y h
  · exact cutR_ne_cutD hm hn y (mem_singleton.mp h)

theorem cutL_ne_cutR (x : DominoPoset 3 (2 * m)) (y : DominoPoset 3 (2 * n)) :
    cutL hm x ≠ cutR hn y := fun h => not_cutL_le_cutR hm hn x y h.le

theorem leftPart_glue : leftPart hm (glue hm hn A B e he ha hd) = A := by
  refine ext_mem fun x => ?_
  rw [mem_leftPart, ← mem_carrier]
  simp only [glue, mem_union, mem_image]
  constructor
  · rintro ((⟨x', hx', h⟩ | ⟨y, _, h⟩) | h)
    · rwa [← cutL_injective hm h]
    · exact absurd h.symm (cutL_ne_cutR hm hn x y)
    · exact absurd h (cutL_notMem hm hn he x)
  · exact fun h => Or.inl (Or.inl ⟨x, h, rfl⟩)

theorem rightPart_glue : rightPart hn (glue hm hn A B e he ha hd) = B := by
  refine ext_mem fun y => ?_
  rw [mem_rightPart, ← mem_carrier]
  simp only [glue, mem_union, mem_image]
  constructor
  · rintro ((⟨x, _, h⟩ | ⟨y', hy', h⟩) | h)
    · exact absurd h (cutL_ne_cutR hm hn x y)
    · rwa [← cutR_injective hn h]
    · exact absurd h (cutR_notMem hm hn he y)
  · exact fun h => Or.inl (Or.inr ⟨y, h, rfl⟩)

theorem cutA_mem_glue : cutA hm hn ∈ glue hm hn A B e he ha hd ↔ cutA hm hn ∈ e := by
  rw [← mem_carrier]
  simp only [glue, mem_union, mem_image]
  refine ⟨?_, Or.inr⟩
  rintro ((⟨x, _, h⟩ | ⟨y, _, h⟩) | h)
  · exact absurd h (cutL_ne_cutA hm hn x)
  · exact absurd h (cutR_ne_cutA hm hn y)
  · exact h

theorem cutD_mem_glue : cutD hm hn ∈ glue hm hn A B e he ha hd ↔ cutD hm hn ∈ e := by
  rw [← mem_carrier]
  simp only [glue, mem_union, mem_image]
  refine ⟨?_, Or.inr⟩
  rintro ((⟨x, _, h⟩ | ⟨y, _, h⟩) | h)
  · exact absurd h (cutL_ne_cutD hm hn x)
  · exact absurd h (cutR_ne_cutD hm hn y)
  · exact h

theorem card_glue : (glue hm hn A B e he ha hd).card = A.card + B.card + e.card := by
  change (A.carrier.image (cutL hm) ∪ B.carrier.image (cutR hn) ∪ e).card = _
  rw [card_union_of_disjoint, card_union_of_disjoint, card_image_of_injective _ (cutL_injective hm),
    card_image_of_injective _ (cutR_injective hn)]
  · rfl
  · rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, h⟩ := mem_image.mp hz'
    exact cutL_ne_cutR hm hn x y h.symm
  · rw [disjoint_left]
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨x, _, rfl⟩ := mem_image.mp h
      exact cutL_notMem hm hn he x
    · obtain ⟨y, _, rfl⟩ := mem_image.mp h
      exact cutR_notMem hm hn he y

end

theorem not_mem_of_cutA {I : OrderIdeal (DominoPoset 3 (2 * (m + n)))} (h : cutA hm hn ∉ I) :
    bLast hm ∉ leftPart hm I ∧ bFirst hn ∉ rightPart hn I :=
  ⟨fun hb => h (I.isLower ((mem_leftPart hm).mp hb) ((cutA_le_cutL_iff hm hn _).mpr le_rfl)),
   fun hb => h (I.isLower ((mem_rightPart hn).mp hb) ((cutA_le_cutR_iff hm hn _).mpr le_rfl))⟩

theorem mem_of_cutD {I : OrderIdeal (DominoPoset 3 (2 * (m + n)))} (h : cutD hm hn ∈ I) :
    cutA hm hn ∈ I ∧ cLast hm ∈ leftPart hm I ∧ cFirst hn ∈ rightPart hn I :=
  ⟨I.isLower h (cutA_le_cutD hm hn),
   (mem_leftPart hm).mpr (I.isLower h ((cutL_le_cutD_iff hm hn _).mpr le_rfl)),
   (mem_rightPart hn).mpr (I.isLower h ((cutR_le_cutD_iff hm hn _).mpr le_rfl))⟩

/-- The ideals of one piece, given by the set `e` of elements of `{a_m, d_m}` in them, are the pairs
of ideals that satisfy the conditions of `glue`. -/
def pieceIso (e : Finset (DominoPoset 3 (2 * (m + n)))) (he : e ⊆ {cutA hm hn, cutD hm hn}) :
    {I : OrderIdeal (DominoPoset 3 (2 * (m + n))) //
      (cutA hm hn ∈ I ↔ cutA hm hn ∈ e) ∧ (cutD hm hn ∈ I ↔ cutD hm hn ∈ e)} ≃o
    {p : OrderIdeal (DominoPoset 3 (2 * m)) × OrderIdeal (DominoPoset 3 (2 * n)) //
      (cutA hm hn ∉ e → bLast hm ∉ p.1 ∧ bFirst hn ∉ p.2) ∧
      (cutD hm hn ∈ e → cutA hm hn ∈ e ∧ cLast hm ∈ p.1 ∧ cFirst hn ∈ p.2)} where
  toFun I := ⟨(leftPart hm I.1, rightPart hn I.1),
    fun h => not_mem_of_cutA hm hn fun h' => h (I.2.1.mp h'),
    fun h => by
      have := mem_of_cutD hm hn (I.2.2.mpr h)
      exact ⟨I.2.1.mp this.1, this.2⟩⟩
  invFun p := ⟨glue hm hn p.1.1 p.1.2 e he p.2.1 p.2.2,
    cutA_mem_glue hm hn he p.2.1 p.2.2, cutD_mem_glue hm hn he p.2.1 p.2.2⟩
  left_inv I := by
    refine Subtype.ext (le_antisymm ?_ ?_) <;> rw [le_iff_parts hm hn] <;>
      simp only [leftPart_glue, rightPart_glue, cutA_mem_glue, cutD_mem_glue, I.2.1, I.2.2] <;>
      exact ⟨le_rfl, le_rfl, id, id⟩
  right_inv p := Subtype.ext (Prod.ext (leftPart_glue hm hn he p.2.1 p.2.2)
    (rightPart_glue hm hn he p.2.1 p.2.2))
  map_rel_iff' {I J} := by
    change (leftPart hm I.1 ≤ leftPart hm J.1 ∧ rightPart hn I.1 ≤ rightPart hn J.1) ↔ I.1 ≤ J.1
    rw [le_iff_parts hm hn I.1 J.1, I.2.1, I.2.2, J.2.1, J.2.2]
    tauto

theorem card_pieceIso (e : Finset (DominoPoset 3 (2 * (m + n))))
    (he : e ⊆ {cutA hm hn, cutD hm hn}) (I) :
    I.1.card = (pieceIso hm hn e he I).1.1.card + (pieceIso hm hn e he I).1.2.card + e.card :=
  (congrArg (fun K => K.1.card) ((pieceIso hm hn e he).symm_apply_apply I)).symm.trans
    (card_glue hm hn he (pieceIso hm hn e he I).2.1 (pieceIso hm hn e he I).2.2)

end Glue

/-! ## 3. Reflection of the columns -/

section Reflection

variable {n : ℕ} (hn : 2 ≤ n)

/-- The reflection of the columns of `P_{3, 2n}`. -/
def reflPoset (x : DominoPoset 3 (2 * n)) : DominoPoset 3 (2 * n) :=
  DominoPoset.mkLayer0 (by omega) (by omega) (even_three_mul_two n)
    x.i (2 * n - 2 - x.j) x.hi (by omega)

theorem reflPoset_reflPoset (x : DominoPoset 3 (2 * n)) : reflPoset hn (reflPoset hn x) = x := by
  have hj := x.hj
  exact DominoPoset.ext rfl (by simp only [reflPoset, DominoPoset.mkLayer0]; omega)
    (domino3_layer_zero hn x).symm

theorem thresh_reflPoset (x : DominoPoset 3 (2 * n)) :
    chainThresh (reflPoset hn x) = chainThresh x := by
  have hj := x.hj
  simp only [chainThresh, reflPoset, DominoPoset.mkLayer0, gridParity]; omega

theorem col_reflPoset (x : DominoPoset 3 (2 * n)) :
    (chainThresh x = 0 ∨ chainThresh x = 1 →
      (chainCol (reflPoset hn x)).1 + (chainCol x).1 = n - 1) ∧
    (chainThresh x = -1 ∨ chainThresh x = 2 →
      (chainCol (reflPoset hn x)).1 + (chainCol x).1 = n) := by
  have hj := x.hj
  have hi := x.hi
  simp only [chainThresh, chainCol, reflPoset, DominoPoset.mkLayer0, gridParity]
  constructor <;> intro h <;> omega

theorem reflPoset_le {x y : DominoPoset 3 (2 * n)} (h : x ≤ y) :
    reflPoset hn x ≤ reflPoset hn y := by
  rw [domino3_le_iff hn] at h ⊢
  rw [thresh_reflPoset, thresh_reflPoset]
  have h1 := col_reflPoset hn x
  have h2 := col_reflPoset hn y
  have := thresh_range x
  have := thresh_range y
  have := (chainCol x).2
  have := (chainCol y).2
  omega

/-- The image of an ideal under the reflection of the columns. -/
def reflIdeal (I : OrderIdeal (DominoPoset 3 (2 * n))) : OrderIdeal (DominoPoset 3 (2 * n)) where
  carrier := I.carrier.image (reflPoset hn)
  isLower x y hy hxy := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨reflPoset hn x, I.isLower hz ?_, reflPoset_reflPoset hn x⟩
    simpa only [reflPoset_reflPoset] using reflPoset_le hn hxy

theorem mem_reflIdeal {I : OrderIdeal (DominoPoset 3 (2 * n))} {x : DominoPoset 3 (2 * n)} :
    x ∈ reflIdeal hn I ↔ reflPoset hn x ∈ I := by
  rw [← mem_carrier]
  simp only [reflIdeal, mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [reflPoset_reflPoset]
  · exact fun h => ⟨_, h, reflPoset_reflPoset hn x⟩

theorem card_reflIdeal (I : OrderIdeal (DominoPoset 3 (2 * n))) :
    (reflIdeal hn I).card = I.card :=
  card_image_of_injective _ (Function.LeftInverse.injective (reflPoset_reflPoset hn))

/-- The automorphism of `L(3, 2n)` given by the reflection of the columns. -/
def reflIso : OrderIdeal (DominoPoset 3 (2 * n)) ≃o OrderIdeal (DominoPoset 3 (2 * n)) where
  toFun := reflIdeal hn
  invFun := reflIdeal hn
  left_inv I := ext_mem fun x => by rw [mem_reflIdeal, mem_reflIdeal, reflPoset_reflPoset]
  right_inv I := ext_mem fun x => by rw [mem_reflIdeal, mem_reflIdeal, reflPoset_reflPoset]
  map_rel_iff' {I J} := by
    refine ⟨fun h x hx => ?_, fun h => image_subset_image h⟩
    have hx' : reflPoset hn x ∈ reflIdeal hn I := by rwa [mem_reflIdeal, reflPoset_reflPoset]
    have := (mem_reflIdeal hn).mp (h hx')
    rwa [reflPoset_reflPoset] at this

theorem reflPoset_bLast : reflPoset hn (bLast hn) = bFirst hn :=
  DominoPoset.ext rfl
    (by simp only [reflPoset, bLast, bFirst, elemB, DominoPoset.mkLayer0]; omega) rfl

theorem reflPoset_cLast : reflPoset hn (cLast hn) = cFirst hn :=
  DominoPoset.ext rfl
    (by simp only [reflPoset, cLast, cFirst, elemC, DominoPoset.mkLayer0]; omega) rfl

end Reflection

/-! ## 4. The three pieces -/

section Pieces

/-- The slice `S_0^{(k)}`: the Markov words whose last letter is at most `-1`. -/
abbrev SliceS0 (k : ℕ) (hk : 2 ≤ k) : Type :=
  {w : MarkovWords k // w.val ⟨k - 1, by omega⟩ ≤ -1}

/-- The slice `S_2^{(k)}`: the Markov words whose last letter is at least `1`. -/
abbrev SliceS2 (k : ℕ) (hk : 2 ≤ k) : Type :=
  {w : MarkovWords k // 1 ≤ w.val ⟨k - 1, by omega⟩}

/-- `S_0^{(k)}` consists of the words of the ideals without `b_{k-1}`. -/
theorem last_le_iff {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (DominoPoset 3 (2 * k))) :
    (prop_E1_orderIso_markovWords hk I).val ⟨k - 1, by omega⟩ ≤ -1 ↔ bLast hk ∉ I := by
  rw [mem_iff_chainThresh_le_idealToMarkov hk I (bLast hk), prop_E1_orderIso_markovWords_apply]
  simp only [bLast, chainCol_elemB, chainThresh_elemB]
  omega

/-- `S_2^{(k)}` consists of the words of the ideals with `c_{k-1}`. -/
theorem one_le_last_iff {k : ℕ} (hk : 2 ≤ k) (I : OrderIdeal (DominoPoset 3 (2 * k))) :
    1 ≤ (prop_E1_orderIso_markovWords hk I).val ⟨k - 1, by omega⟩ ↔ cLast hk ∈ I := by
  rw [mem_iff_chainThresh_le_idealToMarkov hk I (cLast hk), prop_E1_orderIso_markovWords_apply]
  simp only [cLast, chainCol_elemC, chainThresh_elemC]

/-- An order isomorphism of a product restricts to the pairs whose entries satisfy given
conditions. -/
def prodSubtypeIso {α β γ δ : Type*} [PartialOrder α] [PartialOrder β] [PartialOrder γ]
    [PartialOrder δ] (f : α ≃o γ) (g : β ≃o δ) {p : α × β → Prop} {q : γ → Prop} {r : δ → Prop}
    (h : ∀ x : α × β, p x ↔ q (f x.1) ∧ r (g x.2)) :
    {x : α × β // p x} ≃o {c : γ // q c} × {d : δ // r d} where
  toFun x := (⟨f x.1.1, ((h x.1).mp x.2).1⟩, ⟨g x.1.2, ((h x.1).mp x.2).2⟩)
  invFun y := ⟨(f.symm y.1.1, g.symm y.2.1), (h _).mpr (by simpa using ⟨y.1.2, y.2.2⟩)⟩
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' {x y} := by
    change (f x.1.1 ≤ f y.1.1 ∧ g x.1.2 ≤ g y.1.2) ↔ (x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2)
    rw [f.le_iff_le, g.le_iff_le]

/-- Renames the condition of a subtype. -/
def subtypeIso {α : Type*} [PartialOrder α] {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    {x // p x} ≃o {x // q x} where
  toEquiv := Equiv.subtypeEquivRight h
  map_rel_iff' := Iff.rfl

variable {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)

/-- The words of an ideal of the right copy after reflection. -/
def reflWord : OrderIdeal (DominoPoset 3 (2 * n)) ≃o MarkovWords n :=
  (reflIso hn).trans (prop_E1_orderIso_markovWords hn)

theorem rank_reflWord (I : OrderIdeal (DominoPoset 3 (2 * n))) :
    (reflWord hn I).rank = I.card :=
  (prop_E1_rank_eq hn _).trans (card_reflIdeal hn I)

/-- The piece `F_{0,0}` of `L(3, 2(m+n))`, the ideals with neither `a_m` nor `d_m`, is
`S_0^{(m)} × S_0^{(n)}`. -/
def cutIso00 :
    {I : OrderIdeal (DominoPoset 3 (2 * (m + n))) // cutA hm hn ∉ I ∧ cutD hm hn ∉ I} ≃o
      SliceS0 m hm × SliceS0 n hn :=
  (subtypeIso fun I => by simp).trans <| (pieceIso hm hn ∅ (by simp)).trans <|
    prodSubtypeIso (prop_E1_orderIso_markovWords hm) (reflWord hn) fun x => by
      rw [last_le_iff, reflWord, OrderIso.trans_apply, last_le_iff]
      change _ ↔ _ ∧ ¬ bLast hn ∈ reflIdeal hn x.2
      rw [mem_reflIdeal, reflPoset_bLast]
      simp

/-- The piece `F_{1,0}` of `L(3, 2(m+n))`, the ideals with `a_m` and without `d_m`, is
`L(3, 2m) × L(3, 2n)`. -/
def cutIso10 :
    {I : OrderIdeal (DominoPoset 3 (2 * (m + n))) // cutA hm hn ∈ I ∧ cutD hm hn ∉ I} ≃o
      OrderIdeal (DominoPoset 3 (2 * m)) × OrderIdeal (DominoPoset 3 (2 * n)) :=
  (subtypeIso fun I => by simp [(cutA_ne_cutD hm hn).symm]).trans <|
    (pieceIso hm hn {cutA hm hn} (by simp)).trans
    { toFun := Subtype.val
      invFun := fun p => ⟨p, by simp [(cutA_ne_cutD hm hn).symm]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

/-- The piece `F_{1,1}` of `L(3, 2(m+n))`, the ideals with `a_m` and `d_m`, is
`S_2^{(m)} × S_2^{(n)}`. -/
def cutIso11 :
    {I : OrderIdeal (DominoPoset 3 (2 * (m + n))) // cutA hm hn ∈ I ∧ cutD hm hn ∈ I} ≃o
      SliceS2 m hm × SliceS2 n hn :=
  (subtypeIso fun I => by simp).trans <|
    (pieceIso hm hn {cutA hm hn, cutD hm hn} (Subset.refl _)).trans <|
    prodSubtypeIso (prop_E1_orderIso_markovWords hm) (reflWord hn) fun x => by
      rw [one_le_last_iff, reflWord, OrderIso.trans_apply, one_le_last_iff]
      change _ ↔ _ ∧ cLast hn ∈ reflIdeal hn x.2
      rw [mem_reflIdeal, reflPoset_cLast]
      simp

theorem rank_cutIso00 (I) :
    I.1.card = (cutIso00 hm hn I).1.1.rank + (cutIso00 hm hn I).2.1.rank := by
  have h := card_pieceIso hm hn ∅ (by simp) (subtypeIso (fun I => by simp) I)
  refine h.trans ?_
  rw [card_empty, add_zero]
  exact congrArg₂ (· + ·) (prop_E1_rank_eq hm _).symm (rank_reflWord hn _).symm

theorem rank_cutIso10 (I) :
    I.1.card = (cutIso10 hm hn I).1.card + (cutIso10 hm hn I).2.card + 1 :=
  card_pieceIso hm hn {cutA hm hn} (by simp)
    (subtypeIso (fun I => by simp [(cutA_ne_cutD hm hn).symm]) I)

theorem rank_cutIso11 (I) :
    I.1.card = (cutIso11 hm hn I).1.1.rank + (cutIso11 hm hn I).2.1.rank + 2 := by
  have h := card_pieceIso hm hn {cutA hm hn, cutD hm hn} (Subset.refl _)
    (subtypeIso (fun I => by simp) I)
  refine h.trans ?_
  rw [card_pair (cutA_ne_cutD hm hn)]
  exact congrArg (· + 2)
    (congrArg₂ (· + ·) (prop_E1_rank_eq hm _).symm (rank_reflWord hn _).symm)

/-- Every ideal lies in one of the three pieces. -/
theorem cut_exhaustive (I : OrderIdeal (DominoPoset 3 (2 * (m + n)))) :
    (cutA hm hn ∉ I ∧ cutD hm hn ∉ I) ∨ (cutA hm hn ∈ I ∧ cutD hm hn ∉ I) ∨
      (cutA hm hn ∈ I ∧ cutD hm hn ∈ I) := by
  have : cutD hm hn ∈ I → cutA hm hn ∈ I := fun h => (mem_of_cutD hm hn h).1
  tauto

end Pieces

/-! ## 5. The joining edges -/

theorem card_sliceS0_2 : Fintype.card (SliceS0 2 (by decide)) = 4 := by decide
theorem card_sliceS0_3 : Fintype.card (SliceS0 3 (by decide)) = 15 := by decide

section Edges

variable {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)

/-- The covers `I ⋖ J` of `L(3, 2(m+n))` with `I` and `J` in different pieces. -/
def cutEdges : Finset (OrderIdeal (DominoPoset 3 (2 * (m + n))) ×
    OrderIdeal (DominoPoset 3 (2 * (m + n)))) :=
  univ.filter fun p => Covers p.1 p.2 ∧
    ¬ ((cutA hm hn ∈ p.1 ↔ cutA hm hn ∈ p.2) ∧ (cutD hm hn ∈ p.1 ↔ cutD hm hn ∈ p.2))

/-- Negation of words exchanges the two slices. -/
theorem card_sliceS2 {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (SliceS2 k hk) = Fintype.card (SliceS0 k hk) :=
  Fintype.card_congr
    { toFun := fun w => ⟨w.1.tau, by have := w.2; simp only [MarkovWords.tau]; omega⟩
      invFun := fun w => ⟨w.1.tau, by have := w.2; simp only [MarkovWords.tau]; omega⟩
      left_inv := fun w => Subtype.ext w.1.tau_involutive
      right_inv := fun w => Subtype.ext w.1.tau_involutive }

theorem addable_cutA {I : OrderIdeal (DominoPoset 3 (2 * (m + n)))} (h : cutA hm hn ∉ I) :
    I.addable (cutA hm hn) :=
  ⟨h, fun y hy => absurd ((le_cutA_iff hm hn y).mp hy.le) hy.ne⟩

theorem isMaximal_cutD {I : OrderIdeal (DominoPoset 3 (2 * (m + n)))} (h : cutD hm hn ∈ I) :
    I.isMaximal (cutD hm hn) :=
  ⟨h, fun y _ hy => absurd ((cutD_le_iff hm hn y).mp hy.le) hy.ne'⟩

/-- The covers that add `a_m` correspond to their lower ends, which are the ideals of `F_{0,0}`. -/
theorem card_edgesA :
    (univ.filter fun p : OrderIdeal (DominoPoset 3 (2 * (m + n))) ×
      OrderIdeal (DominoPoset 3 (2 * (m + n))) =>
        Covers p.1 p.2 ∧ cutA hm hn ∉ p.1 ∧ cutA hm hn ∈ p.2).card =
    Fintype.card (SliceS0 m hm) * Fintype.card (SliceS0 n hn) := by
  rw [← Fintype.card_prod, ← Fintype.card_congr (cutIso00 hm hn).toEquiv, Fintype.card_subtype]
  have hD : ∀ I : OrderIdeal (DominoPoset 3 (2 * (m + n))), cutA hm hn ∉ I → cutD hm hn ∉ I :=
    fun I h h' => h (mem_of_cutD hm hn h').1
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨-, -, h, -⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _, h, hD _ h⟩
  · rintro ⟨I, J⟩ hp ⟨I', J'⟩ hp' (rfl : I = I')
    obtain ⟨-, hc, h, hJ⟩ := mem_filter.mp hp
    obtain ⟨-, hc', -, hJ'⟩ := mem_filter.mp hp'
    have key : ∀ K : OrderIdeal (DominoPoset 3 (2 * (m + n))), Covers I K → cutA hm hn ∈ K →
        K.carrier = insert (cutA hm hn) I.carrier := by
      intro K hK hKa
      obtain ⟨x, -, hx⟩ := covers_iff_exists_addable.mp hK
      rw [← mem_carrier, hx, mem_insert] at hKa
      rcases hKa with rfl | hKa
      · exact hx
      · exact absurd hKa h
    exact Prod.ext rfl (OrderIdeal.ext ((key J hc hJ).trans (key J' hc' hJ').symm))
  · intro I hI
    obtain ⟨-, h, -⟩ := mem_filter.mp hI
    exact ⟨(I, I.ins _ (addable_cutA hm hn h)), mem_filter.mpr
      ⟨mem_univ _, covers_ins I _ (addable_cutA hm hn h), h, mem_insert_self _ _⟩, rfl⟩

/-- The covers that add `d_m` correspond to their upper ends, which are the ideals of `F_{1,1}`. -/
theorem card_edgesD :
    (univ.filter fun p : OrderIdeal (DominoPoset 3 (2 * (m + n))) ×
      OrderIdeal (DominoPoset 3 (2 * (m + n))) =>
        Covers p.1 p.2 ∧ cutD hm hn ∉ p.1 ∧ cutD hm hn ∈ p.2).card =
    Fintype.card (SliceS0 m hm) * Fintype.card (SliceS0 n hn) := by
  rw [← card_sliceS2 hm, ← card_sliceS2 hn, ← Fintype.card_prod,
    ← Fintype.card_congr (cutIso11 hm hn).toEquiv, Fintype.card_subtype]
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨-, -, -, h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_of_cutD hm hn h).1, h⟩
  · rintro ⟨I, J⟩ hp ⟨I', J'⟩ hp' (rfl : J = J')
    obtain ⟨-, hc, hI, h⟩ := mem_filter.mp hp
    obtain ⟨-, hc', hI', -⟩ := mem_filter.mp hp'
    have key : ∀ K : OrderIdeal (DominoPoset 3 (2 * (m + n))), Covers K J → cutD hm hn ∉ K →
        K.carrier = J.carrier.erase (cutD hm hn) := by
      intro K hK hKd
      obtain ⟨u, -, hu⟩ := covers_iff_exists_maximal.mp hK
      by_cases hud : u = cutD hm hn
      · rwa [hud] at hu
      · exact absurd (by rw [← mem_carrier, hu]; exact mem_erase.mpr ⟨Ne.symm hud, h⟩) hKd
    exact Prod.ext (OrderIdeal.ext ((key I hc hI).trans (key I' hc' hI').symm)) rfl
  · intro J hJ
    obtain ⟨-, -, h⟩ := mem_filter.mp hJ
    exact ⟨(J.eraseMax _ (isMaximal_cutD hm hn h), J), mem_filter.mpr
      ⟨mem_univ _, covers_eraseMax J _ (isMaximal_cutD hm hn h), notMem_erase _ _, h⟩, rfl⟩

/-- **The joining edges.** Exactly `2 |S_0^{(m)}| |S_0^{(n)}|` covers of `L(3, 2(m+n))` join
different pieces. -/
theorem card_cutEdges :
    (cutEdges hm hn).card = 2 * Fintype.card (SliceS0 m hm) * Fintype.card (SliceS0 n hn) := by
  rw [mul_assoc, two_mul (Fintype.card (SliceS0 m hm) * Fintype.card (SliceS0 n hn))]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (card_edgesA hm hn) (card_edgesD hm hn))
  rw [← card_union_of_disjoint]
  · congr 1
    ext ⟨I, J⟩
    simp only [cutEdges, mem_filter, mem_union, mem_univ, true_and]
    constructor
    · rintro ⟨hc, h⟩
      have hs : ∀ x, x ∈ I → x ∈ J := fun x hx => hc.1.subset hx
      have h1 := hs (cutA hm hn)
      have h2 := hs (cutD hm hn)
      tauto
    · rintro (⟨hc, h1, h2⟩ | ⟨hc, h1, h2⟩) <;> exact ⟨hc, by tauto⟩
  · rw [disjoint_left]
    rintro ⟨I, J⟩ h1 h2
    obtain ⟨-, hc, ha, -⟩ := mem_filter.mp h1
    obtain ⟨-, -, hd, hd'⟩ := mem_filter.mp h2
    obtain ⟨x, -, hx⟩ := covers_iff_exists_addable.mp hc
    have ha' := (mem_of_cutD hm hn hd').1
    rw [← mem_carrier, hx, mem_insert] at ha' hd'
    exact cutA_ne_cutD hm hn ((ha'.resolve_right ha).trans (hd'.resolve_right hd).symm)

theorem eval_polyS0 {k : ℕ} (hk : 2 ≤ k) :
    (polyS0 k hk).eval 1 = (Fintype.card (SliceS0 k hk) : ℤ) := by
  rw [Fintype.card_subtype]
  simp [polyS0, Polynomial.eval_finsetSum]

theorem eval_polyS2 {k : ℕ} (hk : 2 ≤ k) :
    (polyS2 k hk).eval 1 = (Fintype.card (SliceS0 k hk) : ℤ) := by
  rw [← card_sliceS2, Fintype.card_subtype]
  simp [polyS2, Polynomial.eval_finsetSum]

/-- The recurrence of the sizes of the slices. -/
theorem card_sliceS0_recurrence {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (SliceS0 (k + 2) (by omega)) + Fintype.card (SliceS0 k hk) =
      4 * Fintype.card (SliceS0 (k + 1) (by omega)) := by
  have h1 := congrArg (Polynomial.eval 1) (polyS0_succ hk)
  have h2 := congrArg (Polynomial.eval 1) (polyS0_succ (m := k + 1) (by omega))
  have h3 := congrArg (Polynomial.eval 1) (polyR_succ hk)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, one_mul, eval_polyS0, eval_polyS2] at h1 h2 h3
  have h2' : (Fintype.card (SliceS0 (k + 2) (by omega)) : ℤ) =
      Fintype.card (SliceS0 (k + 1) (by omega)) + (polyR (k + 1)).eval 1 := h2
  zify
  linarith

end Edges

/-- `L(3, 8)` cut at `m = 2` has 32 joining edges. -/
theorem card_cutEdges_3x8 : (cutEdges (m := 2) (n := 2) le_rfl le_rfl).card = 32 := by
  rw [card_cutEdges, card_sliceS0_2]

/-- `L(3, 10)` cut at `m = 2` or at `m = 3` has 120 joining edges. -/
theorem card_cutEdges_3x10 :
    (cutEdges (m := 2) (n := 3) le_rfl (by omega)).card = 120 ∧
      (cutEdges (m := 3) (n := 2) (by omega) le_rfl).card = 120 := by
  rw [card_cutEdges, card_cutEdges, card_sliceS0_2, card_sliceS0_3]
  exact ⟨rfl, rfl⟩

end DominoLefschetz.InnerCut
