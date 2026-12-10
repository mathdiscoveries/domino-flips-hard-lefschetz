/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.Statements

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Universal `0 ≤ p ≤ m` Classification of the Abstract Five-Slice Fiber Model `markovFiberSet m p`

Proves Proposition 13's universal intra-fiber symmetric chain decomposition and rank-unimodality
classification for ALL natural numbers `0 ≤ p ≤ m` (including the endpoint cases `p = 0` and
`m = p = 0`) on the abstract five-slice graded poset model `markovFiberSet m p ⊂ [-m, m] × [-2, 2]`
unconditionally in pure-kernel Lean 4 + Mathlib (zero `sorry`, zero `native_decide`, standard
axioms only). In the companion paper this five-slice model represents the one-step extension fiber
`Φ(B(m, p))` of a balanced symmetric chain; defining the balanced-chain condition inside
`MarkovWords k` and proving the rank-preserving order isomorphism between actual `MarkovWords`
extensions and `markovFiberSet m p` are proved in the companion paper outside Lean:

1. Exact 5-term rank-level identity `markovFiberLevelCard_eq_five` and unconditional rank symmetry
   `d_{-s} = d_s` (`markovFiberLevelCard_neg`).
2. General implication `IsMarkovFiberSCD m p S → IsMarkovFiberUnimodal m p` with peak at `s₀ = 0`
   (`markovFiber_unimodal_of_scd`).
3. Explicit closed-form partition `fiberChainOf` into 1 symmetric chain (`m = p = 0`) or 3
   symmetric chains (`m ≥ 1`, `0 ≤ p ≤ min 3 m`) with closed-form rank inverses (`fiberChainElem`),
   establishing coverage, disjointness, total order (hence automatic cover-step saturation), and
   symmetric rank intervals `[-L, L]` (`markovFiber_exists_scd_of_le_three`).
4. Explicit bimodal rank dip `d_{-(m-1)} = 4`, `d_0 = 3`, `d_{m-1} = 4` for all `4 ≤ p ≤ m`,
   refuting rank unimodality and hence every intra-fiber SCD (`markovFiber_bimodal_dip`,
   `markovFiber_not_unimodal_of_four_le`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz

open DominoLefschetz.Statement

/-! ## 1. Exact Rank-Level Formula, Symmetry, and Bimodal Dip -/

private lemma mem_markovFiberSet {m p : ℕ} {x : ℤ × ℤ} :
    x ∈ markovFiberSet m p ↔ IsMarkovFiberElem m p x := by
  unfold markovFiberSet
  rw [Finset.mem_filter]
  change (x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-2 : ℤ) 2 ∧
    IsMarkovFiberElem m p x) ↔ IsMarkovFiberElem m p x
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro hx
    refine ⟨⟨⟨hx.1, hx.2.1⟩, ?_, ?_⟩, hx⟩
    · have h := hx.2.2.1; split_ifs at h <;> omega
    · have h := hx.2.2.2; split_ifs at h <;> omega

/-- Exact 5-slice rank cardinality formula for `markovFiberSet m p` at every centered rank `s : ℤ`. -/
theorem markovFiberLevelCard_eq_five (m p : ℕ) (s : ℤ) :
    markovFiberLevelCard m p s =
      (if IsMarkovFiberElem m p (s + 2, -2) then 1 else 0) +
      (if IsMarkovFiberElem m p (s + 1, -1) then 1 else 0) +
      (if IsMarkovFiberElem m p (s, 0) then 1 else 0) +
      (if IsMarkovFiberElem m p (s - 1, 1) then 1 else 0) +
      (if IsMarkovFiberElem m p (s - 2, 2) then 1 else 0) := by
  have hbij :
      markovFiberLevelCard m p s =
        (({-2, -1, 0, 1, 2} : Finset ℤ).filter (fun y => IsMarkovFiberElem m p (s - y, y))).card := by
    unfold markovFiberLevelCard
    symm
    refine Finset.card_bij (fun y _ => (s - y, y)) ?_ ?_ ?_
    · intro y hy
      have hel : IsMarkovFiberElem m p (s - y, y) := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨mem_markovFiberSet.mpr hel, ?_⟩
      unfold markovFiberRank; dsimp only; ring
    · intro y₁ _ y₂ _ h
      exact (Prod.mk.inj h).2
    · intro x hx
      obtain ⟨hxmem, hxr⟩ := Finset.mem_filter.mp hx
      have hel : IsMarkovFiberElem m p x := mem_markovFiberSet.mp hxmem
      have hy_lo : (-2 : ℤ) ≤ x.2 := by have h := hel.2.2.1; split_ifs at h <;> omega
      have hy_hi : x.2 ≤ (2 : ℤ) := by have h := hel.2.2.2; split_ifs at h <;> omega
      have hx1 : s - x.2 = x.1 := by unfold markovFiberRank at hxr; omega
      refine ⟨x.2, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · rw [hx1]; exact hel
      · exact Prod.ext hx1 rfl
  rw [hbij, Finset.card_filter]
  have h1 : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ) := by decide
  have h2 : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ) := by decide
  have h3 : (0 : ℤ) ∉ ({1, 2} : Finset ℤ) := by decide
  have h4 : (1 : ℤ) ∉ ({2} : Finset ℤ) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_singleton]
  have e1 : s - (-2 : ℤ) = s + 2 := by ring
  have e2 : s - (-1 : ℤ) = s + 1 := by ring
  have e3 : s - (0 : ℤ) = s := by ring
  rw [e1, e2, e3]
  omega

private lemma isMarkovFiberElem_neg (m p : ℕ) (r y : ℤ) :
    IsMarkovFiberElem m p (-r, -y) ↔ IsMarkovFiberElem m p (r, y) := by
  unfold IsMarkovFiberElem
  dsimp only
  constructor <;> (intro h; split_ifs at h ⊢ <;> omega)

/-- Unconditional rank symmetry `d_{-s} = d_s` of the abstract five-slice model `markovFiberSet m p` for all `m, p : ℕ` and `s : ℤ`. -/
theorem markovFiberLevelCard_neg (m p : ℕ) (s : ℤ) :
    markovFiberLevelCard m p (-s) = markovFiberLevelCard m p s := by
  rw [markovFiberLevelCard_eq_five, markovFiberLevelCard_eq_five]
  have h1 : IsMarkovFiberElem m p (-s + 2, -2) ↔ IsMarkovFiberElem m p (s - 2, 2) := by
    have := isMarkovFiberElem_neg m p (s - 2) 2
    have hr : -(s - 2) = -s + 2 := by ring
    rwa [hr] at this
  have h2 : IsMarkovFiberElem m p (-s + 1, -1) ↔ IsMarkovFiberElem m p (s - 1, 1) := by
    have := isMarkovFiberElem_neg m p (s - 1) 1
    have hr : -(s - 1) = -s + 1 := by ring
    rwa [hr] at this
  have h3 : IsMarkovFiberElem m p (-s, 0) ↔ IsMarkovFiberElem m p (s, 0) := by
    simpa using isMarkovFiberElem_neg m p s 0
  have h4 : IsMarkovFiberElem m p (-s - 1, 1) ↔ IsMarkovFiberElem m p (s + 1, -1) := by
    have := isMarkovFiberElem_neg m p (s + 1) (-1)
    have hr : -(s + 1) = -s - 1 := by ring
    have hy : -(-1 : ℤ) = 1 := by ring
    rwa [hr, hy] at this
  have h5 : IsMarkovFiberElem m p (-s - 2, 2) ↔ IsMarkovFiberElem m p (s + 2, -2) := by
    have := isMarkovFiberElem_neg m p (s + 2) (-2)
    have hr : -(s + 2) = -s - 2 := by ring
    have hy : -(-2 : ℤ) = 2 := by ring
    rwa [hr, hy] at this
  simp only [h1, h2, h3, h4, h5]
  omega

/-- Explicit bimodal rank dip `d_{-(m-1)} = 4`, `d_0 = 3`, `d_{m-1} = 4` whenever `4 ≤ p ≤ m`. -/
theorem markovFiber_bimodal_dip {m p : ℕ} (hpm : p ≤ m) (hp4 : 4 ≤ p) :
    markovFiberLevelCard m p (-((m : ℤ) - 1)) = 4 ∧
    markovFiberLevelCard m p 0 = 3 ∧
    markovFiberLevelCard m p ((m : ℤ) - 1) = 4 := by
  have hm1 : markovFiberLevelCard m p ((m : ℤ) - 1) = 4 := by
    rw [markovFiberLevelCard_eq_five]
    have h1 : ¬ IsMarkovFiberElem m p ((m : ℤ) - 1 + 2, -2) := by
      unfold IsMarkovFiberElem; dsimp only; intro h; omega
    have h2 : IsMarkovFiberElem m p ((m : ℤ) - 1 + 1, -1) := by
      unfold IsMarkovFiberElem; dsimp only; split_ifs <;> omega
    have h3 : IsMarkovFiberElem m p ((m : ℤ) - 1, 0) := by
      unfold IsMarkovFiberElem; dsimp only; split_ifs <;> omega
    have h4 : IsMarkovFiberElem m p ((m : ℤ) - 1 - 1, 1) := by
      unfold IsMarkovFiberElem; dsimp only; split_ifs <;> omega
    have h5 : IsMarkovFiberElem m p ((m : ℤ) - 1 - 2, 2) := by
      unfold IsMarkovFiberElem; dsimp only; split_ifs <;> omega
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_left h5]
  have h0 : markovFiberLevelCard m p 0 = 3 := by
    rw [markovFiberLevelCard_eq_five]
    have h1 : ¬ IsMarkovFiberElem m p ((0 : ℤ) + 2, -2) := by
      unfold IsMarkovFiberElem; dsimp only; intro h; split_ifs at h <;> omega
    have h2 : IsMarkovFiberElem m p ((0 : ℤ) + 1, -1) := by
      unfold IsMarkovFiberElem; dsimp only; split_ifs <;> omega
    have h3 : IsMarkovFiberElem m p (0, 0) := by
      unfold IsMarkovFiberElem; dsimp only; split_ifs <;> omega
    have h4 : IsMarkovFiberElem m p ((0 : ℤ) - 1, 1) := by
      unfold IsMarkovFiberElem; dsimp only; split_ifs <;> omega
    have h5 : ¬ IsMarkovFiberElem m p ((0 : ℤ) - 2, 2) := by
      unfold IsMarkovFiberElem; dsimp only; intro h; split_ifs at h <;> omega
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5]
  exact ⟨by rw [markovFiberLevelCard_neg, hm1], h0, hm1⟩

/-- Non-unimodality of the abstract five-slice model `markovFiberSet m p` for every `4 ≤ p ≤ m` (ruling out any peak `s₀ : ℤ`). -/
theorem markovFiber_not_unimodal_of_four_le {m p : ℕ} (hpm : p ≤ m) (hp4 : 4 ≤ p) :
    ¬ IsMarkovFiberUnimodal m p := by
  rintro ⟨s₀, hinc, hdec⟩
  obtain ⟨hdneg, hd0, hdpos⟩ := markovFiber_bimodal_dip hpm hp4
  by_cases hs : s₀ ≤ 0
  · have h := hdec 0 ((m : ℤ) - 1) hs (by omega)
    omega
  · have h := hinc (-((m : ℤ) - 1)) 0 (by omega) (by omega)
    omega

/-! ## 2. Intra-Fiber SCD Implies Rank Unimodality -/

private lemma chain_rank_filter_card {m p : ℕ} {C : Finset (ℤ × ℤ)}
    (hC : IsMarkovFiberSymChain m p C) :
    ∃ L : ℕ, ∀ s : ℤ,
      (C.filter (fun x => markovFiberRank x = s)).card =
        if -(L : ℤ) ≤ s ∧ s ≤ (L : ℤ) then 1 else 0 := by
  obtain ⟨_, _, htot, L, hspan, hbd⟩ := hC
  refine ⟨L, fun s => ?_⟩
  by_cases hs : -(L : ℤ) ≤ s ∧ s ≤ (L : ℤ)
  · rw [ite_eq_left hs]
    obtain ⟨x, hxC, hxr⟩ := hspan s hs.1 hs.2
    have heq : C.filter (fun y => markovFiberRank y = s) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyC, hyr⟩
        rcases htot x hxC y hyC with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · unfold markovFiberRank at hxr hyr; exact Prod.ext (by omega) (by omega)
        · unfold markovFiberRank at hxr hyr; exact Prod.ext (by omega) (by omega)
      · rintro rfl
        exact ⟨hxC, hxr⟩
    rw [heq, Finset.card_singleton]
  · rw [ite_eq_right hs]
    have heq : C.filter (fun y => markovFiberRank y = s) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hyC hyr
      exact hs (hyr ▸ hbd y hyC)
    rw [heq, Finset.card_empty]

/-- Any symmetric chain decomposition of the abstract five-slice model `markovFiberSet m p` implies rank unimodality
(with centered peak `s₀ = 0`). -/
theorem markovFiber_unimodal_of_scd {m p : ℕ} {S : Finset (Finset (ℤ × ℤ))}
    (hS : IsMarkovFiberSCD m p S) : IsMarkovFiberUnimodal m p := by
  obtain ⟨hchains, hdisj, hcov⟩ := hS
  have hlevel_sum : ∀ s : ℤ,
      markovFiberLevelCard m p s =
        ∑ C ∈ S, (C.filter (fun x => markovFiberRank x = s)).card := by
    intro s
    unfold markovFiberLevelCard
    have heq :
        (markovFiberSet m p).filter (fun x => markovFiberRank x = s) =
          S.biUnion (fun C => C.filter (fun x => markovFiberRank x = s)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hxF, hxr⟩
        obtain ⟨C, hCS, hxC⟩ := hcov x hxF
        exact ⟨C, hCS, hxC, hxr⟩
      · rintro ⟨C, hCS, hxC, hxr⟩
        exact ⟨(hchains C hCS).2.1 hxC, hxr⟩
    rw [heq, Finset.card_biUnion]
    intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp (hdisj C₁ hC₁ C₂ hC₂ hne)
      (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1
  refine ⟨0, ?_, ?_⟩
  · intro a b hab hb0
    rw [hlevel_sum a, hlevel_sum b]
    refine Finset.sum_le_sum fun C hCS => ?_
    obtain ⟨L, hL⟩ := chain_rank_filter_card (hchains C hCS)
    rw [hL a, hL b]
    split_ifs <;> omega
  · intro a b ha0 hab
    rw [hlevel_sum b, hlevel_sum a]
    refine Finset.sum_le_sum fun C hCS => ?_
    obtain ⟨L, hL⟩ := chain_rank_filter_card (hchains C hCS)
    rw [hL b, hL a]
    split_ifs <;> omega

/-! ## 3. Explicit Intra-Fiber SCD Construction for All `0 ≤ p ≤ 3`, `p ≤ m` -/

/-- Closed-form chain label `0, 1, 2` partitioning the abstract five-slice model `markovFiberSet m p` for `0 ≤ p ≤ 3`, `p ≤ m`. -/
private def fiberChainOf (m p : ℕ) (x : ℤ × ℤ) : Fin 3 :=
  if x.2 = -2 then (0 : Fin 3)
  else if x.2 = -1 then
    if x.1 < -(m : ℤ) + (p : ℤ) - 1 then (1 : Fin 3) else (0 : Fin 3)
  else if x.2 = 0 then
    if x.1 = (m : ℤ) then (0 : Fin 3)
    else if p = 3 then
      if x.1 = -(m : ℤ) then (2 : Fin 3) else (1 : Fin 3)
    else (1 : Fin 3)
  else if x.2 = 1 then
    if x.1 = (m : ℤ) then (0 : Fin 3)
    else if x.1 = (m : ℤ) - 1 then (1 : Fin 3)
    else (2 : Fin 3)
  else
    if x.1 = (m : ℤ) then (0 : Fin 3)
    else if x.1 = (m : ℤ) - 1 then (1 : Fin 3)
    else (2 : Fin 3)

private lemma fiberChainOf_y_m2 (m p : ℕ) (r : ℤ) :
    fiberChainOf m p (r, -2) = (0 : Fin 3) := by
  unfold fiberChainOf; simp

private lemma fiberChainOf_y_m1 (m p : ℕ) (r : ℤ) :
    fiberChainOf m p (r, -1) =
      if r < -(m : ℤ) + (p : ℤ) - 1 then (1 : Fin 3) else (0 : Fin 3) := by
  unfold fiberChainOf; simp

private lemma fiberChainOf_y_0 (m p : ℕ) (r : ℤ) :
    fiberChainOf m p (r, 0) =
      if r = (m : ℤ) then (0 : Fin 3)
      else if p = 3 then
        if r = -(m : ℤ) then (2 : Fin 3) else (1 : Fin 3)
      else (1 : Fin 3) := by
  unfold fiberChainOf; simp

private lemma fiberChainOf_y_1 (m p : ℕ) (r : ℤ) :
    fiberChainOf m p (r, 1) =
      if r = (m : ℤ) then (0 : Fin 3)
      else if r = (m : ℤ) - 1 then (1 : Fin 3)
      else (2 : Fin 3) := by
  unfold fiberChainOf; simp

private lemma fiberChainOf_y_2 (m p : ℕ) (r : ℤ) :
    fiberChainOf m p (r, 2) =
      if r = (m : ℤ) then (0 : Fin 3)
      else if r = (m : ℤ) - 1 then (1 : Fin 3)
      else (2 : Fin 3) := by
  unfold fiberChainOf; simp

private lemma isMarkovFiberElem_of_bounds {m p : ℕ} {r y : ℤ}
    (hrlo : -(m : ℤ) ≤ r) (hrhi : r ≤ (m : ℤ))
    (hylo : -1 ≤ y ∨ (y = -2 ∧ r < -(m : ℤ) + (p : ℤ)))
    (hyhi : y ≤ 1 ∨ (y = 2 ∧ (m : ℤ) - (p : ℤ) < r)) :
    IsMarkovFiberElem m p (r, y) := by
  refine ⟨hrlo, hrhi, ?_, ?_⟩
  · dsimp only; split_ifs <;> rcases hylo with h | ⟨rfl, h⟩ <;> omega
  · dsimp only; split_ifs <;> rcases hyhi with h | ⟨rfl, h⟩ <;> omega

private lemma isMarkovFiberElem_bounds {m p : ℕ} {r y : ℤ}
    (h : IsMarkovFiberElem m p (r, y)) :
    -(m : ℤ) ≤ r ∧ r ≤ (m : ℤ) ∧ (-2 : ℤ) ≤ y ∧ y ≤ 2 ∧
    (y = -2 → r < -(m : ℤ) + (p : ℤ)) ∧
    (y = 2 → (m : ℤ) - (p : ℤ) < r) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · split_ifs at h3 <;> omega
  · split_ifs at h4 <;> omega
  · intro hy; subst hy; split_ifs at h3 <;> omega
  · intro hy; subst hy; split_ifs at h4 <;> omega

private def fiberChainSet (m p : ℕ) (c : Fin 3) : Finset (ℤ × ℤ) :=
  (markovFiberSet m p).filter (fun x => fiberChainOf m p x = c)

private def fiberChainHalfLenNat (m p : ℕ) : ℕ → ℕ
  | 0 => if p = 0 then m + 1 else m + 2
  | 1 => if p ≤ 1 then m else m + 1
  | 2 => if p ≤ 2 then m - 1 else m
  | _ => 0

private def fiberChainHalfLen (m p : ℕ) (c : Fin 3) : ℕ :=
  fiberChainHalfLenNat m p c.1

/-- Closed-form rank inverse realizing every centered rank `s ∈ [-L_c, L_c]` inside chain `c`. -/
private def fiberChainElemNat (m p : ℕ) : ℕ → ℤ → ℤ × ℤ
  | 0, s =>
    if s = (m : ℤ) + 2 then ((m : ℤ), 2)
    else if s = (m : ℤ) + 1 then ((m : ℤ), 1)
    else if s = (m : ℤ) then ((m : ℤ), 0)
    else if -(m : ℤ) + (p : ℤ) - 2 ≤ s then (s + 1, -1)
    else (s + 2, -2)
  | 1, s =>
    if s = (m : ℤ) + 1 then ((m : ℤ) - 1, 2)
    else if s = (m : ℤ) then ((m : ℤ) - 1, 1)
    else if s < -(m : ℤ) + (p : ℤ) - 2 then (s + 1, -1)
    else (s, 0)
  | 2, s =>
    if s = (m : ℤ) then ((m : ℤ) - 2, 2)
    else if s = -(m : ℤ) then (-(m : ℤ), 0)
    else (s - 1, 1)
  | _, _ => (0, 0)

private def fiberChainElem (m p : ℕ) (c : Fin 3) (s : ℤ) : ℤ × ℤ :=
  fiberChainElemNat m p c.1 s

private lemma fiberChainElem_rank (m p : ℕ) (c : Fin 3) (s : ℤ) :
    markovFiberRank (fiberChainElem m p c s) = s := by
  rcases c with ⟨c, hc⟩
  interval_cases c <;>
    (unfold markovFiberRank fiberChainElem; dsimp only; simp only [fiberChainElemNat];
     split_ifs <;> (try dsimp only) <;> omega)

private lemma fiberChainElem_mem_0 {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3) {s : ℤ}
    (hlo : -((fiberChainHalfLenNat m p 0 : ℕ) : ℤ) ≤ s)
    (hhi : s ≤ ((fiberChainHalfLenNat m p 0 : ℕ) : ℤ)) :
    IsMarkovFiberElem m p (fiberChainElemNat m p 0 s) ∧
      fiberChainOf m p (fiberChainElemNat m p 0 s) = (0 : Fin 3) := by
  simp only [fiberChainHalfLenNat] at hlo hhi
  have hlo1 : -(m : ℤ) - 2 ≤ s := by split_ifs at hlo <;> omega
  have hlo0 : p = 0 → -(m : ℤ) - 1 ≤ s := fun hp => by rw [ite_eq_left hp] at hlo; omega
  have hhi1 : s ≤ (m : ℤ) + 2 := by split_ifs at hhi <;> omega
  have hhi0 : p = 0 → s ≤ (m : ℤ) + 1 := fun hp => by rw [ite_eq_left hp] at hhi; omega
  simp only [fiberChainElemNat]
  by_cases h1 : s = (m : ℤ) + 2
  · rw [ite_eq_left h1]
    have hppos : 1 ≤ p := by by_contra hp; have := hhi0 (by omega); omega
    exact ⟨isMarkovFiberElem_of_bounds (by omega) le_rfl (Or.inl (by omega))
        (Or.inr ⟨rfl, by omega⟩),
      by rw [fiberChainOf_y_2, ite_eq_left rfl]⟩
  · rw [ite_eq_right h1]
    by_cases h2 : s = (m : ℤ) + 1
    · rw [ite_eq_left h2]
      exact ⟨isMarkovFiberElem_of_bounds (by omega) le_rfl (Or.inl (by omega))
          (Or.inl le_rfl),
        by rw [fiberChainOf_y_1, ite_eq_left rfl]⟩
    · rw [ite_eq_right h2]
      by_cases h3 : s = (m : ℤ)
      · rw [ite_eq_left h3]
        exact ⟨isMarkovFiberElem_of_bounds (by omega) le_rfl (Or.inl (by omega))
            (Or.inl (by omega)),
          by rw [fiberChainOf_y_0, ite_eq_left rfl]⟩
      · rw [ite_eq_right h3]
        by_cases h4 : -(m : ℤ) + (p : ℤ) - 2 ≤ s
        · rw [ite_eq_left h4]
          have hslo : -(m : ℤ) - 1 ≤ s := by
            by_cases hp : p = 0
            · exact hlo0 hp
            · omega
          exact ⟨isMarkovFiberElem_of_bounds (by omega) (by omega) (Or.inl le_rfl)
              (Or.inl (by omega)),
            by rw [fiberChainOf_y_m1, ite_eq_right (by omega)]⟩
        · rw [ite_eq_right h4]
          exact ⟨isMarkovFiberElem_of_bounds (by omega) (by omega)
              (Or.inr ⟨rfl, by omega⟩) (Or.inl (by omega)),
            fiberChainOf_y_m2 m p (s + 2)⟩

private lemma fiberChainElem_mem_1 {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3) (hm1 : 1 ≤ m) {s : ℤ}
    (hlo : -((fiberChainHalfLenNat m p 1 : ℕ) : ℤ) ≤ s)
    (hhi : s ≤ ((fiberChainHalfLenNat m p 1 : ℕ) : ℤ)) :
    IsMarkovFiberElem m p (fiberChainElemNat m p 1 s) ∧
      fiberChainOf m p (fiberChainElemNat m p 1 s) = (1 : Fin 3) := by
  simp only [fiberChainHalfLenNat] at hlo hhi
  have hlo1 : -(m : ℤ) - 1 ≤ s := by split_ifs at hlo <;> omega
  have hlo0 : p ≤ 1 → -(m : ℤ) ≤ s := fun hp => by rw [ite_eq_left hp] at hlo; omega
  have hhi1 : s ≤ (m : ℤ) + 1 := by split_ifs at hhi <;> omega
  have hhi0 : p ≤ 1 → s ≤ (m : ℤ) := fun hp => by rw [ite_eq_left hp] at hhi; omega
  simp only [fiberChainElemNat]
  by_cases h1 : s = (m : ℤ) + 1
  · rw [ite_eq_left h1]
    have hp2 : 2 ≤ p := by by_contra hp; have := hhi0 (by omega); omega
    exact ⟨isMarkovFiberElem_of_bounds (by omega) (by omega) (Or.inl (by omega))
        (Or.inr ⟨rfl, by omega⟩),
      by rw [fiberChainOf_y_2, ite_eq_right (by omega), ite_eq_left rfl]⟩
  · rw [ite_eq_right h1]
    by_cases h2 : s = (m : ℤ)
    · rw [ite_eq_left h2]
      exact ⟨isMarkovFiberElem_of_bounds (by omega) (by omega) (Or.inl (by omega))
          (Or.inl le_rfl),
        by rw [fiberChainOf_y_1, ite_eq_right (by omega), ite_eq_left rfl]⟩
    · rw [ite_eq_right h2]
      by_cases h3 : s < -(m : ℤ) + (p : ℤ) - 2
      · rw [ite_eq_left h3]
        exact ⟨isMarkovFiberElem_of_bounds (by omega) (by omega) (Or.inl le_rfl)
            (Or.inl (by omega)),
          by rw [fiberChainOf_y_m1, ite_eq_left (by omega)]⟩
      · rw [ite_eq_right h3]
        have hslo : -(m : ℤ) ≤ s := by
          by_cases hp : p ≤ 1
          · exact hlo0 hp
          · omega
        refine ⟨isMarkovFiberElem_of_bounds hslo (by omega) (Or.inl (by omega))
            (Or.inl (by omega)), ?_⟩
        rw [fiberChainOf_y_0, ite_eq_right (by omega)]
        by_cases hp3eq : p = 3
        · rw [ite_eq_left hp3eq, ite_eq_right (by omega)]
        · rw [ite_eq_right hp3eq]

private lemma fiberChainElem_mem_2 {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3) (hm1 : 1 ≤ m) {s : ℤ}
    (hlo : -((fiberChainHalfLenNat m p 2 : ℕ) : ℤ) ≤ s)
    (hhi : s ≤ ((fiberChainHalfLenNat m p 2 : ℕ) : ℤ)) :
    IsMarkovFiberElem m p (fiberChainElemNat m p 2 s) ∧
      fiberChainOf m p (fiberChainElemNat m p 2 s) = (2 : Fin 3) := by
  simp only [fiberChainHalfLenNat] at hlo hhi
  have hlo1 : -(m : ℤ) ≤ s := by split_ifs at hlo <;> omega
  have hlo0 : p ≤ 2 → -(m : ℤ) + 1 ≤ s := fun hp => by rw [ite_eq_left hp] at hlo; omega
  have hhi1 : s ≤ (m : ℤ) := by split_ifs at hhi <;> omega
  have hhi0 : p ≤ 2 → s ≤ (m : ℤ) - 1 := fun hp => by rw [ite_eq_left hp] at hhi; omega
  simp only [fiberChainElemNat]
  by_cases h1 : s = (m : ℤ)
  · rw [ite_eq_left h1]
    have hp3eq : p = 3 := by by_contra hp; have := hhi0 (by omega); omega
    exact ⟨isMarkovFiberElem_of_bounds (by omega) (by omega) (Or.inl (by omega))
        (Or.inr ⟨rfl, by omega⟩),
      by rw [fiberChainOf_y_2, ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  · rw [ite_eq_right h1]
    by_cases h2 : s = -(m : ℤ)
    · rw [ite_eq_left h2]
      have hp3eq : p = 3 := by by_contra hp; have := hlo0 (by omega); omega
      exact ⟨isMarkovFiberElem_of_bounds le_rfl (by omega) (Or.inl (by omega))
          (Or.inl (by omega)),
        by rw [fiberChainOf_y_0, ite_eq_right (by omega), ite_eq_left hp3eq, ite_eq_left rfl]⟩
    · rw [ite_eq_right h2]
      exact ⟨isMarkovFiberElem_of_bounds (by omega) (by omega) (Or.inl (by omega))
          (Or.inl le_rfl),
        by rw [fiberChainOf_y_1, ite_eq_right (by omega), ite_eq_right (by omega)]⟩

private lemma fiberChainElem_mem {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3)
    (c : Fin 3) (hmc : c.1 = 0 ∨ 1 ≤ m) {s : ℤ}
    (hlo : -((fiberChainHalfLen m p c : ℕ) : ℤ) ≤ s)
    (hhi : s ≤ ((fiberChainHalfLen m p c : ℕ) : ℤ)) :
    fiberChainElem m p c s ∈ fiberChainSet m p c := by
  simp only [fiberChainSet, Finset.mem_filter, mem_markovFiberSet]
  rcases c with ⟨c, hc⟩
  interval_cases c
  · exact fiberChainElem_mem_0 hpm hp3 hlo hhi
  · dsimp only at hmc
    exact fiberChainElem_mem_1 hpm hp3 (hmc.resolve_left (by decide)) hlo hhi
  · dsimp only at hmc
    exact fiberChainElem_mem_2 hpm hp3 (hmc.resolve_left (by decide)) hlo hhi

private lemma fiberChainSet_char_0 {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3)
    {x : ℤ × ℤ} (hel : IsMarkovFiberElem m p x) (hch : fiberChainOf m p x = (0 : Fin 3)) :
    (x.2 = -2 ∧ -(m : ℤ) ≤ x.1 ∧ x.1 ≤ -(m : ℤ) + (p : ℤ) - 1 ∧ 1 ≤ p) ∨
    (x.2 = -1 ∧ -(m : ℤ) ≤ x.1 ∧ -(m : ℤ) + (p : ℤ) - 1 ≤ x.1 ∧ x.1 ≤ (m : ℤ)) ∨
    (0 ≤ x.2 ∧ x.2 ≤ 2 ∧ x.1 = (m : ℤ) ∧ (x.2 = 2 → 1 ≤ p)) := by
  rcases x with ⟨r, y⟩
  obtain ⟨hrlo, hrhi, hylo, hyhi, hm2, hp2⟩ := isMarkovFiberElem_bounds hel
  have hy_cases : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hy_cases with rfl | rfl | rfl | rfl | rfl
  · have := hm2 rfl; exact Or.inl ⟨rfl, hrlo, by omega, by omega⟩
  · rw [fiberChainOf_y_m1] at hch
    by_cases hlt : r < -(m : ℤ) + (p : ℤ) - 1
    · rw [ite_eq_left hlt] at hch; exact absurd hch (by decide)
    · exact Or.inr (Or.inl ⟨rfl, hrlo, by omega, hrhi⟩)
  · rw [fiberChainOf_y_0] at hch
    by_cases hm : r = (m : ℤ)
    · exact Or.inr (Or.inr ⟨by omega, by omega, hm, fun h => by omega⟩)
    · rw [ite_eq_right hm] at hch; split_ifs at hch <;> exact absurd hch (by decide)
  · rw [fiberChainOf_y_1] at hch
    by_cases hm : r = (m : ℤ)
    · exact Or.inr (Or.inr ⟨by omega, by omega, hm, fun h => by omega⟩)
    · rw [ite_eq_right hm] at hch; split_ifs at hch <;> exact absurd hch (by decide)
  · rw [fiberChainOf_y_2] at hch
    by_cases hm : r = (m : ℤ)
    · have := hp2 rfl; exact Or.inr (Or.inr ⟨by omega, by omega, hm, fun _ => by omega⟩)
    · rw [ite_eq_right hm] at hch; split_ifs at hch <;> exact absurd hch (by decide)

private lemma fiberChainSet_char_1 {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3)
    {x : ℤ × ℤ} (hel : IsMarkovFiberElem m p x) (hch : fiberChainOf m p x = (1 : Fin 3)) :
    (x.2 = -1 ∧ -(m : ℤ) ≤ x.1 ∧ x.1 ≤ -(m : ℤ) + (p : ℤ) - 2 ∧ 2 ≤ p) ∨
    (x.2 = 0 ∧ (if p = 3 then -(m : ℤ) + 1 else -(m : ℤ)) ≤ x.1 ∧ x.1 ≤ (m : ℤ) - 1) ∨
    (1 ≤ x.2 ∧ x.2 ≤ 2 ∧ x.1 = (m : ℤ) - 1 ∧ (x.2 = 2 → 2 ≤ p)) := by
  rcases x with ⟨r, y⟩
  obtain ⟨hrlo, hrhi, hylo, hyhi, _, hp2⟩ := isMarkovFiberElem_bounds hel
  have hy_cases : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hy_cases with rfl | rfl | rfl | rfl | rfl
  · rw [fiberChainOf_y_m2] at hch; exact absurd hch (by decide)
  · rw [fiberChainOf_y_m1] at hch
    by_cases hlt : r < -(m : ℤ) + (p : ℤ) - 1
    · exact Or.inl ⟨rfl, hrlo, by omega, by omega⟩
    · rw [ite_eq_right hlt] at hch; exact absurd hch (by decide)
  · rw [fiberChainOf_y_0] at hch
    by_cases hm : r = (m : ℤ)
    · rw [ite_eq_left hm] at hch; exact absurd hch (by decide)
    · rw [ite_eq_right hm] at hch
      by_cases hp3eq : p = 3
      · rw [ite_eq_left hp3eq] at hch
        by_cases hnm : r = -(m : ℤ)
        · rw [ite_eq_left hnm] at hch; exact absurd hch (by decide)
        · exact Or.inr (Or.inl ⟨rfl, by rw [ite_eq_left hp3eq]; omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, by rw [ite_eq_right hp3eq]; omega, by omega⟩)
  · rw [fiberChainOf_y_1] at hch
    by_cases hm : r = (m : ℤ)
    · rw [ite_eq_left hm] at hch; exact absurd hch (by decide)
    · rw [ite_eq_right hm] at hch
      by_cases hm1 : r = (m : ℤ) - 1
      · exact Or.inr (Or.inr ⟨by omega, by omega, hm1, fun h => by omega⟩)
      · rw [ite_eq_right hm1] at hch; exact absurd hch (by decide)
  · rw [fiberChainOf_y_2] at hch
    by_cases hm : r = (m : ℤ)
    · rw [ite_eq_left hm] at hch; exact absurd hch (by decide)
    · rw [ite_eq_right hm] at hch
      by_cases hm1 : r = (m : ℤ) - 1
      · have := hp2 rfl; exact Or.inr (Or.inr ⟨by omega, by omega, hm1, fun _ => by omega⟩)
      · rw [ite_eq_right hm1] at hch; exact absurd hch (by decide)

private lemma fiberChainSet_char_2 {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3)
    {x : ℤ × ℤ} (hel : IsMarkovFiberElem m p x) (hch : fiberChainOf m p x = (2 : Fin 3)) :
    (x.2 = 0 ∧ p = 3 ∧ x.1 = -(m : ℤ)) ∨
    (x.2 = 1 ∧ -(m : ℤ) ≤ x.1 ∧ x.1 ≤ (m : ℤ) - 2) ∨
    (x.2 = 2 ∧ p = 3 ∧ x.1 = (m : ℤ) - 2) := by
  rcases x with ⟨r, y⟩
  obtain ⟨hrlo, hrhi, hylo, hyhi, _, hp2⟩ := isMarkovFiberElem_bounds hel
  have hy_cases : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hy_cases with rfl | rfl | rfl | rfl | rfl
  · rw [fiberChainOf_y_m2] at hch; exact absurd hch (by decide)
  · rw [fiberChainOf_y_m1] at hch; split_ifs at hch <;> exact absurd hch (by decide)
  · rw [fiberChainOf_y_0] at hch
    by_cases hm : r = (m : ℤ)
    · rw [ite_eq_left hm] at hch; exact absurd hch (by decide)
    · rw [ite_eq_right hm] at hch
      by_cases hp3eq : p = 3
      · rw [ite_eq_left hp3eq] at hch
        by_cases hnm : r = -(m : ℤ)
        · exact Or.inl ⟨rfl, hp3eq, hnm⟩
        · rw [ite_eq_right hnm] at hch; exact absurd hch (by decide)
      · rw [ite_eq_right hp3eq] at hch; exact absurd hch (by decide)
  · rw [fiberChainOf_y_1] at hch
    by_cases hm : r = (m : ℤ)
    · rw [ite_eq_left hm] at hch; exact absurd hch (by decide)
    · rw [ite_eq_right hm] at hch
      by_cases hm1 : r = (m : ℤ) - 1
      · rw [ite_eq_left hm1] at hch; exact absurd hch (by decide)
      · exact Or.inr (Or.inl ⟨rfl, hrlo, by omega⟩)
  · rw [fiberChainOf_y_2] at hch
    by_cases hm : r = (m : ℤ)
    · rw [ite_eq_left hm] at hch; exact absurd hch (by decide)
    · rw [ite_eq_right hm] at hch
      by_cases hm1 : r = (m : ℤ) - 1
      · rw [ite_eq_left hm1] at hch; exact absurd hch (by decide)
      · have := hp2 rfl; exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)

private lemma fiberChainSet_rank_bounds {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3)
    (c : Fin 3) (hmc : c.1 = 0 ∨ 1 ≤ m) {x : ℤ × ℤ} (hx : x ∈ fiberChainSet m p c) :
    -((fiberChainHalfLen m p c : ℕ) : ℤ) ≤ markovFiberRank x ∧
      markovFiberRank x ≤ ((fiberChainHalfLen m p c : ℕ) : ℤ) := by
  simp only [fiberChainSet, Finset.mem_filter, mem_markovFiberSet] at hx
  obtain ⟨hel, hch⟩ := hx
  unfold markovFiberRank fiberChainHalfLen
  rcases c with ⟨c, hc⟩
  interval_cases c
  · dsimp only; simp only [fiberChainHalfLenNat]
    rcases fiberChainSet_char_0 hpm hp3 hel hch with h | h | h
    · split_ifs <;> exact ⟨by omega, by omega⟩
    · split_ifs <;> exact ⟨by omega, by omega⟩
    · by_cases hx2 : x.2 = 2
      · have := h.2.2.2 hx2; split_ifs <;> exact ⟨by omega, by omega⟩
      · split_ifs <;> exact ⟨by omega, by omega⟩
  · dsimp only at hmc ⊢
    have hm1 : 1 ≤ m := hmc.resolve_left (by decide)
    simp only [fiberChainHalfLenNat]
    rcases fiberChainSet_char_1 hpm hp3 hel hch with h | h | h
    · split_ifs <;> exact ⟨by omega, by omega⟩
    · split_ifs at h ⊢ <;> exact ⟨by omega, by omega⟩
    · by_cases hx2 : x.2 = 2
      · have := h.2.2.2 hx2; split_ifs <;> exact ⟨by omega, by omega⟩
      · split_ifs <;> exact ⟨by omega, by omega⟩
  · dsimp only at hmc ⊢
    have hm1 : 1 ≤ m := hmc.resolve_left (by decide)
    simp only [fiberChainHalfLenNat]
    rcases fiberChainSet_char_2 hpm hp3 hel hch with h | h | h <;> split_ifs <;> exact ⟨by omega, by omega⟩

private lemma fiberChainSet_total {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3)
    (c : Fin 3) {x y : ℤ × ℤ}
    (hx : x ∈ fiberChainSet m p c) (hy : y ∈ fiberChainSet m p c) :
    markovFiberLe x y ∨ markovFiberLe y x := by
  simp only [fiberChainSet, Finset.mem_filter, mem_markovFiberSet] at hx hy
  obtain ⟨hxel, hxch⟩ := hx
  obtain ⟨hyel, hych⟩ := hy
  unfold markovFiberLe
  rcases c with ⟨c, hc⟩
  interval_cases c
  · rcases fiberChainSet_char_0 hpm hp3 hxel hxch with h1 | h1 | h1 <;>
      rcases fiberChainSet_char_0 hpm hp3 hyel hych with h2 | h2 | h2 <;>
      (rcases le_or_gt x.1 y.1 with hle1 | hgt1
       · rcases le_or_gt x.2 y.2 with hle2 | hgt2
         · exact Or.inl ⟨hle1, hle2⟩
         · exact Or.inr ⟨by omega, by omega⟩
       · exact Or.inr ⟨by omega, by omega⟩)
  · by_cases hp3eq : p = 3
    · have hx1' := fiberChainSet_char_1 hpm hp3 hxel hxch
      have hy1' := fiberChainSet_char_1 hpm hp3 hyel hych
      rw [ite_eq_left hp3eq] at hx1' hy1'
      rcases hx1' with h1 | h1 | h1 <;> rcases hy1' with h2 | h2 | h2 <;>
        (rcases le_or_gt x.1 y.1 with hle1 | hgt1
         · rcases le_or_gt x.2 y.2 with hle2 | hgt2
           · exact Or.inl ⟨hle1, hle2⟩
           · exact Or.inr ⟨by omega, by omega⟩
         · exact Or.inr ⟨by omega, by omega⟩)
    · have hx1' := fiberChainSet_char_1 hpm hp3 hxel hxch
      have hy1' := fiberChainSet_char_1 hpm hp3 hyel hych
      rw [ite_eq_right hp3eq] at hx1' hy1'
      rcases hx1' with h1 | h1 | h1 <;> rcases hy1' with h2 | h2 | h2 <;>
        (rcases le_or_gt x.1 y.1 with hle1 | hgt1
         · rcases le_or_gt x.2 y.2 with hle2 | hgt2
           · exact Or.inl ⟨hle1, hle2⟩
           · exact Or.inr ⟨by omega, by omega⟩
         · exact Or.inr ⟨by omega, by omega⟩)
  · rcases fiberChainSet_char_2 hpm hp3 hxel hxch with h1 | h1 | h1 <;>
      rcases fiberChainSet_char_2 hpm hp3 hyel hych with h2 | h2 | h2 <;>
      (rcases le_or_gt x.1 y.1 with hle1 | hgt1
       · rcases le_or_gt x.2 y.2 with hle2 | hgt2
         · exact Or.inl ⟨hle1, hle2⟩
         · exact Or.inr ⟨by omega, by omega⟩
       · exact Or.inr ⟨by omega, by omega⟩)

private lemma fiberChainSet_isSymChain {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3)
    (c : Fin 3) (hmc : c.1 = 0 ∨ 1 ≤ m) :
    IsMarkovFiberSymChain m p (fiberChainSet m p c) := by
  refine ⟨?_, Finset.filter_subset _ _, fun x hx y hy => fiberChainSet_total hpm hp3 c hx hy,
    fiberChainHalfLen m p c, ?_, fun x hx => fiberChainSet_rank_bounds hpm hp3 c hmc hx⟩
  · exact ⟨fiberChainElem m p c 0,
      fiberChainElem_mem hpm hp3 c hmc (by omega) (by omega)⟩
  · intro s hlo hhi
    exact ⟨fiberChainElem m p c s, fiberChainElem_mem hpm hp3 c hmc hlo hhi,
      fiberChainElem_rank m p c s⟩

/-- Explicit symmetric chain decomposition of the abstract five-slice model `markovFiberSet m p` for every `0 ≤ p ≤ 3` with `p ≤ m`. -/
theorem markovFiber_exists_scd_of_le_three {m p : ℕ} (hpm : p ≤ m) (hp3 : p ≤ 3) :
    ∃ S : Finset (Finset (ℤ × ℤ)), IsMarkovFiberSCD m p S := by
  by_cases hm0 : m = 0
  · subst hm0
    have hp0 : p = 0 := by omega
    subst hp0
    refine ⟨{fiberChainSet 0 0 (0 : Fin 3)}, ?_, ?_, ?_⟩
    · intro C hC
      rw [Finset.mem_singleton.mp hC]
      exact fiberChainSet_isSymChain (le_rfl) (by omega) (0 : Fin 3) (Or.inl rfl)
    · intro C₁ hC₁ C₂ hC₂ hne
      rw [Finset.mem_singleton.mp hC₁, Finset.mem_singleton.mp hC₂] at hne
      exact absurd rfl hne
    · intro x hx
      refine ⟨fiberChainSet 0 0 (0 : Fin 3), Finset.mem_singleton_self _, ?_⟩
      simp only [fiberChainSet, Finset.mem_filter]
      refine ⟨hx, ?_⟩
      rcases x with ⟨r, y⟩
      obtain ⟨hrlo, hrhi, hylo, hyhi, hm2, hp2⟩ :=
        isMarkovFiberElem_bounds (mem_markovFiberSet.mp hx)
      have hr0 : r = 0 := by omega
      subst hr0
      have hy_cases : y = -1 ∨ y = 0 ∨ y = 1 := by
        have : y ≠ -2 := fun h => by have := hm2 h; omega
        have : y ≠ 2 := fun h => by have := hp2 h; omega
        omega
      rcases hy_cases with rfl | rfl | rfl
      · rw [fiberChainOf_y_m1, ite_eq_right (by omega)]
      · rw [fiberChainOf_y_0, ite_eq_left (by omega)]
      · rw [fiberChainOf_y_1, ite_eq_left (by omega)]
  · have hm1 : 1 ≤ m := by omega
    let S : Finset (Finset (ℤ × ℤ)) :=
      {fiberChainSet m p (0 : Fin 3), fiberChainSet m p (1 : Fin 3),
       fiberChainSet m p (2 : Fin 3)}
    refine ⟨S, ?_, ?_, ?_⟩
    · intro C hC
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · exact fiberChainSet_isSymChain hpm hp3 (0 : Fin 3) (Or.inl rfl)
      · exact fiberChainSet_isSymChain hpm hp3 (1 : Fin 3) (Or.inr hm1)
      · exact fiberChainSet_isSymChain hpm hp3 (2 : Fin 3) (Or.inr hm1)
    · intro C₁ hC₁ C₂ hC₂ hne
      have hdisj_c : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ →
          Disjoint (fiberChainSet m p c₁) (fiberChainSet m p c₂) := by
        intro c₁ c₂ hc
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hc ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hC₁ hC₂
      rcases hC₁ with rfl | rfl | rfl <;> rcases hC₂ with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hdisj_c _ _ (by decide)
      · exact hdisj_c _ _ (by decide)
      · exact hdisj_c _ _ (by decide)
      · exact absurd rfl hne
      · exact hdisj_c _ _ (by decide)
      · exact hdisj_c _ _ (by decide)
      · exact hdisj_c _ _ (by decide)
      · exact absurd rfl hne
    · intro x hx
      refine ⟨fiberChainSet m p (fiberChainOf m p x), ?_,
        Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      generalize fiberChainOf m p x = c
      rcases c with ⟨c, hc⟩
      interval_cases c
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-! ## 4. Main Universal Classification Theorem (Proposition 13) -/

/-- **Proposition 13 (Universal `0 ≤ p ≤ m` Abstract Five-Slice Fiber Model `markovFiberSet m p` Classification):**
for all natural numbers `0 ≤ p ≤ m`, the abstract five-slice graded poset model `markovFiberSet m p`
has symmetric ranks, admits an intra-fiber SCD iff `p ≤ 3`, is rank-unimodal iff `p ≤ 3`, and
exhibits the exact bimodal dip `d_{±(m-1)} = 4 > 3 = d_0` whenever `4 ≤ p ≤ m`. (The companion
paper's balanced-chain definition and rank-preserving order isomorphism identifying actual one-step
`MarkovWords` extensions with `markovFiberSet m p` remain outside Lean.) -/
theorem markovFiber_scd_unimodal_iff_proof {m p : ℕ} (hpm : p ≤ m) :
    (∀ s : ℤ, markovFiberLevelCard m p (-s) = markovFiberLevelCard m p s) ∧
    ((∃ S : Finset (Finset (ℤ × ℤ)), IsMarkovFiberSCD m p S) ↔ p ≤ 3) ∧
    (IsMarkovFiberUnimodal m p ↔ p ≤ 3) ∧
    (IsMarkovFiberUnimodal m p ↔ ∃ S : Finset (Finset (ℤ × ℤ)), IsMarkovFiberSCD m p S) ∧
    (4 ≤ p →
      markovFiberLevelCard m p (-((m : ℤ) - 1)) = 4 ∧
      markovFiberLevelCard m p 0 = 3 ∧
      markovFiberLevelCard m p ((m : ℤ) - 1) = 4) := by
  have hscd_iff : (∃ S : Finset (Finset (ℤ × ℤ)), IsMarkovFiberSCD m p S) ↔ p ≤ 3 := by
    constructor
    · rintro ⟨S, hS⟩
      by_contra hgt
      exact markovFiber_not_unimodal_of_four_le hpm (by omega) (markovFiber_unimodal_of_scd hS)
    · exact markovFiber_exists_scd_of_le_three hpm
  have hunim_iff : IsMarkovFiberUnimodal m p ↔ p ≤ 3 := by
    constructor
    · intro hu
      by_contra hgt
      exact markovFiber_not_unimodal_of_four_le hpm (by omega) hu
    · intro hp3
      obtain ⟨S, hS⟩ := markovFiber_exists_scd_of_le_three hpm hp3
      exact markovFiber_unimodal_of_scd hS
  exact ⟨markovFiberLevelCard_neg m p, hscd_iff, hunim_iff,
    hunim_iff.trans hscd_iff.symm, fun hp4 => markovFiber_bimodal_dip hpm hp4⟩

end DominoLefschetz
