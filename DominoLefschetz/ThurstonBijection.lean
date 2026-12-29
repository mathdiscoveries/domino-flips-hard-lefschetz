/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.BeyondBaseline
public import DominoLefschetz.Statements

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# Universally Quantified Thurston Height-Function to Order-Ideal Bijection

Proves Proposition 19 unconditionally for all integers `m, n ≥ 3` with `Even (m * n)`:
1. Pointwise bounds `h_min ≤ h ≤ h_max`, residue congruence `h ≡ h_min (mod 4)`, and the
   explicit attaining-path Lipschitz bound `h(r, c) - h(r₀, c₀) ≤ d_Th((r₀, c₀), (r, c))`
   (taking diagonal pairs of orthogonal steps in the cheaper parity order, followed by the
   residual straight horizontal or vertical segment).
2. Well-definedness of both maps `Ψ(h) = {(i, j, ℓ) ∈ P_{m, n} : H(i, j, ℓ) + 4 ≤ h(i + 1, j + 1)}`
   and `Φ(I)(r, c) = h_min(r, c) + 4 |{ℓ : (r - 1, c - 1, ℓ) ∈ I}|`, proving `Φ(I)` satisfies
   all boundary and step constraints of `ValidThurstonHeight m n` for every order ideal `I`.
3. Mutual-inverse finite-grid bijection `ThurstonHeightGrid m n ≃ LowerIdeal (dominoLe m n)`,
   pointwise order isomorphism, and exact correspondence between Hasse covers `I ⋖ J` and
   single `+4` interior plaquette flips.

Pure-kernel Lean 4 + Mathlib only (zero `sorry`, zero `native_decide`, standard axioms only).
Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz

open Finset

section ThurstonBijection

private theorem hMin_valid_stmt {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    Statement.ValidThurstonHeight m n (Statement.hMin m n) := by
  have h := lemma_A1_hMin_valid hm hn hev
  exact ⟨h.top_bd, h.left_bd, h.bot_bd, h.right_bd, h.horiz_step, h.vert_step⟩

private theorem hMin_le_stmt {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    {h : ℕ → ℕ → ℤ} (hh : Statement.ValidThurstonHeight m n h)
    {r c : ℕ} (hr : r ≤ m) (hc : c ≤ n) :
    Statement.hMin m n r c ≤ h r c :=
  lemma_A1_hMin_le hm hn hev
    ⟨hh.top_bd, hh.left_bd, hh.bot_bd, hh.right_bd, hh.horiz_step, hh.vert_step⟩ hr hc

private theorem valid_transpose {m n : ℕ} {h : ℕ → ℕ → ℤ}
    (hh : Statement.ValidThurstonHeight m n h) :
    Statement.ValidThurstonHeight n m (fun c r => -h r c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [hh.left_bd r hr]
    simp only [Statement.gridParity]
    omega
  · intro c hc
    rw [hh.top_bd c hc]
    simp only [Statement.gridParity]
    omega
  · intro r hr
    rw [hh.right_bd r hr]
    simp only [Statement.gridParity]
    omega
  · intro c hc
    rw [hh.bot_bd c hc]
    simp only [Statement.gridParity]
    omega
  · intro c hc r hr
    have hv := hh.vert_step r hr c hc
    simp only [Statement.gridParity] at hv ⊢
    omega
  · intro c hc r hr
    have hv := hh.horiz_step r hr c hc
    simp only [Statement.gridParity] at hv ⊢
    omega

/-- Dual validity: `hMax m n` is a valid checkerboard Thurston height function for all
`m, n ≥ 3` with `Even (m * n)`. -/
theorem hMax_valid_thurston_proof {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    Statement.ValidThurstonHeight m n (Statement.hMax m n) := by
  have hev' : Even (n * m) := by rwa [mul_comm]
  have htr := valid_transpose (hMin_valid_stmt hn hm hev')
  have heq : (fun r c => -Statement.hMin n m c r) = Statement.hMax m n := by
    funext r c
    have h1 : Statement.hMin n m c r = -Statement.hMax m n r c :=
      hMin_transpose_eq_neg_hMax m n r c
    omega
  rwa [heq] at htr

/-- Dual pointwise maximality: every valid Thurston height function obeys `h r c ≤ hMax m n r c`
on `[0, m] × [0, n]`. -/
theorem valid_thurston_le_hMax_proof {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    {h : ℕ → ℕ → ℤ} (hh : Statement.ValidThurstonHeight m n h)
    {r c : ℕ} (hr : r ≤ m) (hc : c ≤ n) :
    h r c ≤ Statement.hMax m n r c := by
  have hev' : Even (n * m) := by rwa [mul_comm]
  have hle : Statement.hMin n m c r ≤ -h r c :=
    hMin_le_stmt hn hm hev' (valid_transpose hh) hc hr
  have h1 : Statement.hMin n m c r = -Statement.hMax m n r c :=
    hMin_transpose_eq_neg_hMax m n r c
  omega

/-- Residue congruence: every valid Thurston height function satisfies `h r c ≡ hMin m n r c (mod 4)`
on `[0, m] × [0, n]`. -/
theorem valid_thurston_mod4_hMin {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    {h : ℕ → ℕ → ℤ} (hh : Statement.ValidThurstonHeight m n h)
    {r c : ℕ} (hr : r ≤ m) (hc : c ≤ n) :
    (h r c - Statement.hMin m n r c) % 4 = 0 := by
  have hmv := hMin_valid_stmt hm hn hev
  induction c with
  | zero =>
    rw [hh.left_bd r hr, hmv.left_bd r hr]
    simp
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hc
    have ihk := ih (le_of_lt hk_lt)
    have hs1 := hh.horiz_step r hr k hk_lt
    have hs2 := hmv.horiz_step r hr k hk_lt
    simp only [Statement.gridParity] at hs1 hs2
    omega

private theorem valid_horiz_step_le {m n : ℕ} {h : ℕ → ℕ → ℤ}
    (hh : Statement.ValidThurstonHeight m n h) {r c : ℕ} (hr : r ≤ m) (hc : c < n) :
    h r (c + 1) - h r c ≤ 2 + Statement.gridParity r (c + 1) - Statement.gridParity r c ∧
    h r c - h r (c + 1) ≤ 2 + Statement.gridParity r c - Statement.gridParity r (c + 1) := by
  have hs := hh.horiz_step r hr c hc
  simp only [Statement.gridParity] at hs ⊢
  omega

private theorem valid_vert_step_le {m n : ℕ} {h : ℕ → ℕ → ℤ}
    (hh : Statement.ValidThurstonHeight m n h) {r c : ℕ} (hr : r < m) (hc : c ≤ n) :
    h (r + 1) c - h r c ≤ 2 + Statement.gridParity r c - Statement.gridParity (r + 1) c ∧
    h r c - h (r + 1) c ≤ 2 + Statement.gridParity (r + 1) c - Statement.gridParity r c := by
  have hs := hh.vert_step r hr c hc
  simp only [Statement.gridParity] at hs ⊢
  omega

/-- Single diagonal pair of orthogonal grid steps taken in the cheaper parity order increases
a valid Thurston height by at most `2` (while preserving vertex parity). -/
private theorem valid_diag_step_le {m n : ℕ} {h : ℕ → ℕ → ℤ}
    (hh : Statement.ValidThurstonHeight m n h)
    {r₀ c₀ r₁ c₁ : ℕ} (hr₀ : r₀ ≤ m) (hc₀ : c₀ ≤ n) (hr₁ : r₁ ≤ m) (hc₁ : c₁ ≤ n)
    (hdr : r₁ = r₀ + 1 ∨ r₀ = r₁ + 1) (hdc : c₁ = c₀ + 1 ∨ c₀ = c₁ + 1) :
    h r₁ c₁ - h r₀ c₀ ≤ 2 := by
  have hv1 : h r₁ c₀ - h r₀ c₀ ≤ 2 + Statement.gridParity r₀ c₀ - Statement.gridParity r₁ c₀ := by
    rcases hdr with rfl | rfl
    · exact (valid_vert_step_le hh (by omega) hc₀).1
    · exact (valid_vert_step_le hh (by omega) hc₀).2
  have hh1 : h r₁ c₁ - h r₁ c₀ ≤ 2 + Statement.gridParity r₁ c₁ - Statement.gridParity r₁ c₀ := by
    rcases hdc with rfl | rfl
    · exact (valid_horiz_step_le hh hr₁ (by omega)).1
    · exact (valid_horiz_step_le hh hr₁ (by omega)).2
  have hh2 : h r₀ c₁ - h r₀ c₀ ≤ 2 + Statement.gridParity r₀ c₁ - Statement.gridParity r₀ c₀ := by
    rcases hdc with rfl | rfl
    · exact (valid_horiz_step_le hh hr₀ (by omega)).1
    · exact (valid_horiz_step_le hh hr₀ (by omega)).2
  have hv2 : h r₁ c₁ - h r₀ c₁ ≤ 2 + Statement.gridParity r₀ c₁ - Statement.gridParity r₁ c₁ := by
    rcases hdr with rfl | rfl
    · exact (valid_vert_step_le hh (by omega) hc₁).1
    · exact (valid_vert_step_le hh (by omega) hc₁).2
  simp only [Statement.gridParity] at hv1 hh1 hh2 hv2
  omega

private theorem valid_same_row_le {m n : ℕ} {h : ℕ → ℕ → ℤ}
    (hh : Statement.ValidThurstonHeight m n h)
    {r c₀ c : ℕ} (hr : r ≤ m) (hc₀ : c₀ ≤ n) (hc : c ≤ n) :
    h r c - h r c₀ ≤
      2 * max ((c : ℤ) - c₀) ((c₀ : ℤ) - c) + Statement.gridParity r c -
        Statement.gridParity r c₀ := by
  suffices ∀ d : ℕ, ∀ a b : ℕ, a ≤ n → b ≤ n → (a + d = b ∨ b + d = a) →
      h r b - h r a ≤ 2 * (d : ℤ) + Statement.gridParity r b - Statement.gridParity r a by
    have hmain := this (if c₀ ≤ c then c - c₀ else c₀ - c) c₀ c hc₀ hc (by split_ifs <;> omega)
    split_ifs at hmain <;> omega
  intro d
  induction d with
  | zero =>
    intro a b _ _ hEq
    have hab : a = b := by omega
    subst hab
    omega
  | succ d ih =>
    intro a b ha hb hdist
    rcases hdist with h1 | h2
    · have hs := (valid_horiz_step_le hh hr (by omega : a < n)).1
      have hrest := ih (a + 1) b (by omega) hb (Or.inl (by omega))
      omega
    · have hs := (valid_horiz_step_le hh hr (by omega : b + d < n)).2
      have ha_eq : b + d + 1 = a := by omega
      rw [ha_eq] at hs
      have hrest := ih (b + d) b (by omega) hb (Or.inr rfl)
      omega

private theorem valid_same_col_le {m n : ℕ} {h : ℕ → ℕ → ℤ}
    (hh : Statement.ValidThurstonHeight m n h)
    {r₀ r c : ℕ} (hr₀ : r₀ ≤ m) (hr : r ≤ m) (hc : c ≤ n) :
    h r c - h r₀ c ≤
      2 * max ((r : ℤ) - r₀) ((r₀ : ℤ) - r) + Statement.gridParity r₀ c -
        Statement.gridParity r c := by
  suffices ∀ d : ℕ, ∀ a b : ℕ, a ≤ m → b ≤ m → (a + d = b ∨ b + d = a) →
      h b c - h a c ≤ 2 * (d : ℤ) + Statement.gridParity a c - Statement.gridParity b c by
    have hmain := this (if r₀ ≤ r then r - r₀ else r₀ - r) r₀ r hr₀ hr (by split_ifs <;> omega)
    split_ifs at hmain <;> omega
  intro d
  induction d with
  | zero =>
    intro a b _ _ hEq
    have hab : a = b := by omega
    subst hab
    omega
  | succ d ih =>
    intro a b ha hb hdist
    rcases hdist with h1 | h2
    · have hs := (valid_vert_step_le hh (by omega : a < m) hc).1
      have hrest := ih (a + 1) b (by omega) hb (Or.inl (by omega))
      omega
    · have hs := (valid_vert_step_le hh (by omega : b + d < m) hc).2
      have ha_eq : b + d + 1 = a := by omega
      rw [ha_eq] at hs
      have hrest := ih (b + d) b (by omega) hb (Or.inr rfl)
      omega

/-- **Attaining-Path Lipschitz Bound:** Every valid Thurston height function on `[0, m] × [0, n]`
satisfies `h r c - h r₀ c₀ ≤ dTh r₀ c₀ r c` for all pairs `(r₀, c₀), (r, c) ∈ [0, m] × [0, n]`.
Proved by taking `min(|r - r₀|, |c - c₀|)` diagonal pairs of orthogonal steps in the cheaper
parity order (each costing `≤ 2` and reducing `dTh` by `2`), followed by the residual straight
horizontal or vertical segment. -/
theorem valid_thurston_lip_dTh {m n : ℕ} {h : ℕ → ℕ → ℤ}
    (hh : Statement.ValidThurstonHeight m n h)
    {r₀ c₀ r c : ℕ} (hr₀ : r₀ ≤ m) (hc₀ : c₀ ≤ n) (hr : r ≤ m) (hc : c ≤ n) :
    h r c - h r₀ c₀ ≤ Statement.dTh r₀ c₀ r c := by
  suffices ∀ k : ℕ, ∀ a b : ℕ, a ≤ m → b ≤ n →
      min (if a ≤ r then r - a else a - r) (if b ≤ c then c - b else b - c) = k →
      h r c - h a b ≤ Statement.dTh a b r c from
    this _ r₀ c₀ hr₀ hc₀ rfl
  intro k
  induction k with
  | zero =>
    intro a b ha hb hk
    have hor : a = r ∨ b = c := by split_ifs at hk <;> omega
    rcases hor with rfl | rfl
    · exact (valid_same_row_le hh ha hb hc).trans (le_max_right _ _)
    · exact (valid_same_col_le hh ha hr hb).trans (le_max_left _ _)
  | succ k ih =>
    intro a b ha hb hk
    have hane : a ≠ r := by split_ifs at hk <;> omega
    have hbne : b ≠ c := by split_ifs at hk <;> omega
    rcases lt_or_gt_of_ne hane with hal | hag <;> rcases lt_or_gt_of_ne hbne with hbl | hbg
    · have hdiag := valid_diag_step_le hh ha hb (by omega : a + 1 ≤ m) (by omega : b + 1 ≤ n)
        (Or.inl rfl) (Or.inl rfl)
      have hrest := ih (a + 1) (b + 1) (by omega) (by omega) (by split_ifs at hk ⊢ <;> omega)
      have hdth : Statement.dTh (a + 1) (b + 1) r c + 2 = Statement.dTh a b r c := by
        simp only [Statement.dTh, Statement.gridParity]; omega
      omega
    · have hb1 : 1 ≤ b := by omega
      have hdiag := valid_diag_step_le hh ha hb (by omega : a + 1 ≤ m) (by omega : b - 1 ≤ n)
        (Or.inl rfl) (Or.inr (by omega))
      have hrest := ih (a + 1) (b - 1) (by omega) (by omega) (by split_ifs at hk ⊢ <;> omega)
      have hdth : Statement.dTh (a + 1) (b - 1) r c + 2 = Statement.dTh a b r c := by
        simp only [Statement.dTh, Statement.gridParity]; omega
      omega
    · have ha1 : 1 ≤ a := by omega
      have hdiag := valid_diag_step_le hh ha hb (by omega : a - 1 ≤ m) (by omega : b + 1 ≤ n)
        (Or.inr (by omega)) (Or.inl rfl)
      have hrest := ih (a - 1) (b + 1) (by omega) (by omega) (by split_ifs at hk ⊢ <;> omega)
      have hdth : Statement.dTh (a - 1) (b + 1) r c + 2 = Statement.dTh a b r c := by
        simp only [Statement.dTh, Statement.gridParity]; omega
      omega
    · have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have hdiag := valid_diag_step_le hh ha hb (by omega : a - 1 ≤ m) (by omega : b - 1 ≤ n)
        (Or.inr (by omega)) (Or.inr (by omega))
      have hrest := ih (a - 1) (b - 1) (by omega) (by omega) (by split_ifs at hk ⊢ <;> omega)
      have hdth : Statement.dTh (a - 1) (b - 1) r c + 2 = Statement.dTh a b r c := by
        simp only [Statement.dTh, Statement.gridParity]; omega
      omega

/-- Forward map soundness: `Ψ(h) = thurstonToIdealSet m n h` is a lower ideal of `DominoElem m n`
for every valid Thurston height function `h`. -/
theorem thurstonToIdealSet_isLowerIdeal {m n : ℕ} {h : ℕ → ℕ → ℤ}
    (hh : Statement.ValidThurstonHeight m n h) :
    Statement.IsLowerIdeal (Statement.dominoLe m n) (Statement.thurstonToIdealSet m n h) := by
  intro x y hy hle
  rw [Statement.thurstonToIdealSet, Finset.mem_filter] at hy ⊢
  refine ⟨Finset.mem_univ x, ?_⟩
  have hlip := valid_thurston_lip_dTh hh
    (by have := x.2.1; omega : x.1.1.1 + 1 ≤ m)
    (by have := x.2.2.1; omega : x.1.2.1.1 + 1 ≤ n)
    (by have := y.2.1; omega : y.1.1.1 + 1 ≤ m)
    (by have := y.2.2.1; omega : y.1.2.1.1 + 1 ≤ n)
  have hle' : Statement.dTh (x.1.1.1 + 1) (x.1.2.1.1 + 1) (y.1.1.1 + 1) (y.1.2.1.1 + 1) ≤
      Statement.dominoHeight y - Statement.dominoHeight x := hle
  have hy' := hy.2
  omega

private theorem layer_lt_m_of_le_hMax {m n i j l : ℕ} (hi : i + 1 < m)
    (hl : Statement.hMin m n (i + 1) (j + 1) + 4 * ((l : ℤ) + 1) ≤
      Statement.hMax m n (i + 1) (j + 1)) : l < m := by
  simp only [Statement.hMin, Statement.hMax, Statement.gridParity] at hl
  omega

private theorem finset_nat_downClosed_eq_range {S : Finset ℕ}
    (hdown : ∀ a b : ℕ, b ∈ S → a < b → a ∈ S) :
    S = Finset.range S.card := by
  refine (Finset.eq_of_subset_of_card_le ?_ (Finset.card_range S.card).ge).symm
  intro a ha
  rw [Finset.mem_range] at ha
  by_contra haS
  have hsub : S ⊆ Finset.range a := by
    intro b hb
    rw [Finset.mem_range]
    by_contra hba
    rcases eq_or_lt_of_le (not_lt.mp hba) with rfl | hlt
    · exact haS hb
    · exact haS (hdown a b hb hlt)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  omega

private theorem ideal_fiber_spec {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : Statement.LowerIdeal (Statement.dominoLe m n))
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n) :
    (I.1.filter (fun x : Statement.DominoElem m n =>
      x.1.1.1 + 1 = i + 1 ∧ x.1.2.1.1 + 1 = j + 1)).card ≤ plaquetteDepth m n i j ∧
    (∀ x : Statement.DominoElem m n, x.1.1.1 = i → x.1.2.1.1 = j →
      (x ∈ I.1 ↔ x.1.2.2.1 < (I.1.filter (fun z : Statement.DominoElem m n =>
        z.1.1.1 + 1 = i + 1 ∧ z.1.2.1.1 + 1 = j + 1)).card)) := by
  let fib := I.1.filter (fun x : Statement.DominoElem m n =>
    x.1.1.1 + 1 = i + 1 ∧ x.1.2.1.1 + 1 = j + 1)
  change fib.card ≤ plaquetteDepth m n i j ∧
    (∀ x : Statement.DominoElem m n, x.1.1.1 = i → x.1.2.1.1 = j →
      (x ∈ I.1 ↔ x.1.2.2.1 < fib.card))
  let S : Finset ℕ := fib.image (fun x : Statement.DominoElem m n => x.1.2.2.1)
  have hinj : Set.InjOn (fun x : Statement.DominoElem m n => x.1.2.2.1) (fib : Set _) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (by omega)
    · apply Prod.ext
      · exact Fin.ext (by omega)
      · exact Fin.ext hxy
  have hScard : S.card = fib.card := Finset.card_image_of_injOn hinj
  have hSdown : ∀ a b : ℕ, b ∈ S → a < b → a ∈ S := by
    intro a b hb hab
    rcases Finset.mem_image.mp hb with ⟨y, hyfib, rfl⟩
    obtain ⟨hyI, hyi, hyj⟩ := Finset.mem_filter.mp hyfib
    have hyh := y.2.2.2
    have ha_le : Statement.hMin m n (i + 1) (j + 1) + 4 * ((a : ℤ) + 1) ≤
        Statement.hMax m n (i + 1) (j + 1) := by
      have hi_eq : y.1.1.1 = i := by omega
      have hj_eq : y.1.2.1.1 = j := by omega
      rw [hi_eq, hj_eq] at hyh
      omega
    have ha_lt : a < m := layer_lt_m_of_le_hMax hi ha_le
    let x : Statement.DominoElem m n :=
      ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨a, ha_lt⟩), ⟨hi, hj, ha_le⟩⟩
    have hxy : Statement.dominoLe m n x y := by
      unfold Statement.dominoLe Statement.dominoHeight
      have hi_eq : y.1.1.1 = i := by omega
      have hj_eq : y.1.2.1.1 = j := by omega
      simp only [x, hi_eq, hj_eq, Statement.dTh, Statement.gridParity]
      omega
    have hxI : x ∈ I.1 := I.2 x y hyI hxy
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxI, rfl, rfl⟩, rfl⟩
  have hSrange : S = Finset.range fib.card := by
    rw [← hScard]
    exact finset_nat_downClosed_eq_range hSdown
  have hdep := plaquetteDepth_mul_four hm hn hev hi hj
  have hSsub : S ⊆ Finset.range (plaquetteDepth m n i j) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨y, hyfib, rfl⟩
    obtain ⟨_, hyi, hyj⟩ := Finset.mem_filter.mp hyfib
    have hyh := y.2.2.2
    have hi_eq : y.1.1.1 = i := by omega
    have hj_eq : y.1.2.1.1 = j := by omega
    rw [hi_eq, hj_eq] at hyh
    rw [Finset.mem_range]
    change hMin m n (i + 1) (j + 1) + 4 * ((y.1.2.2.1 : ℤ) + 1) ≤ hMax m n (i + 1) (j + 1) at hyh
    omega
  refine ⟨?_, ?_⟩
  · have hle := Finset.card_le_card hSsub
    rw [hScard, Finset.card_range] at hle
    exact hle
  · intro x hxi hxj
    constructor
    · intro hxI
      have hmem : x.1.2.2.1 ∈ S :=
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxI, by omega, by omega⟩, rfl⟩
      rw [hSrange, Finset.mem_range] at hmem
      exact hmem
    · intro hlt
      have hmem : x.1.2.2.1 ∈ S := by rw [hSrange, Finset.mem_range]; exact hlt
      rcases Finset.mem_image.mp hmem with ⟨y, hyfib, hyl⟩
      obtain ⟨hyI, hyi, hyj⟩ := Finset.mem_filter.mp hyfib
      have hxy : y = x := by
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext (by omega)
        · apply Prod.ext
          · exact Fin.ext (by omega)
          · exact Fin.ext hyl
      exact hxy ▸ hyI

/-- Right-inverse identity: `Ψ(Φ(I)) = I` for every order ideal `I` of `P_{m, n}`. -/
theorem thurstonToIdealSet_idealToThurston {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hev : Even (m * n)) (I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.thurstonToIdealSet m n (Statement.idealToThurston m n I) = I.1 := by
  ext x
  simp only [Statement.thurstonToIdealSet, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Statement.idealToThurston Statement.dominoHeight
  have hspec := (ideal_fiber_spec hm hn hev I x.2.1 x.2.2.1).2 x rfl rfl
  rw [hspec]
  constructor <;> intro h <;> omega

private theorem idealToThurston_eq_hMin_of_boundary {m n : ℕ}
    (I : Statement.LowerIdeal (Statement.dominoLe m n))
    {r c : ℕ} (hbd : r = 0 ∨ r = m ∨ c = 0 ∨ c = n) :
    Statement.idealToThurston m n I r c = Statement.hMin m n r c := by
  unfold Statement.idealToThurston
  have hemp : I.1.filter (fun x : Statement.DominoElem m n =>
      x.1.1.1 + 1 = r ∧ x.1.2.1.1 + 1 = c) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, hxr, hxc⟩
    have hx1 := x.2.1
    have hx2 := x.2.2.1
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]

private theorem hMin_eq_hMax_of_boundary {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    {r c : ℕ} (hr : r ≤ m) (hc : c ≤ n) (hbd : r = 0 ∨ r = m ∨ c = 0 ∨ c = n) :
    Statement.hMin m n r c = Statement.hMax m n r c := by
  have hmv := hMin_valid_stmt hm hn hev
  have hMv := hMax_valid_thurston_proof hm hn hev
  rcases hbd with rfl | rfl | rfl | rfl
  · rw [hmv.top_bd c hc, hMv.top_bd c hc]
  · rw [hmv.bot_bd c hc, hMv.bot_bd c hc]
  · rw [hmv.left_bd r hr, hMv.left_bd r hr]
  · rw [hmv.right_bd r hr, hMv.right_bd r hr]

private theorem idealToThurston_bounds {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : Statement.LowerIdeal (Statement.dominoLe m n))
    {r c : ℕ} (hr : r ≤ m) (hc : c ≤ n) :
    Statement.hMin m n r c ≤ Statement.idealToThurston m n I r c ∧
    Statement.idealToThurston m n I r c ≤ Statement.hMax m n r c := by
  refine ⟨by unfold Statement.idealToThurston; omega, ?_⟩
  by_cases hbd : r = 0 ∨ r = m ∨ c = 0 ∨ c = n
  · rw [idealToThurston_eq_hMin_of_boundary I hbd, hMin_eq_hMax_of_boundary hm hn hev hr hc hbd]
  · have hr1 : 1 ≤ r := by omega
    have hrm : r < m := by omega
    have hc1 : 1 ≤ c := by omega
    have hcn : c < n := by omega
    have hi : (r - 1) + 1 < m := by omega
    have hj : (c - 1) + 1 < n := by omega
    have hcard := (ideal_fiber_spec hm hn hev I hi hj).1
    have hdep := plaquetteDepth_mul_four hm hn hev hi hj
    have hr_eq : (r - 1) + 1 = r := by omega
    have hc_eq : (c - 1) + 1 = c := by omega
    rw [hr_eq, hc_eq] at hcard hdep
    unfold Statement.idealToThurston
    change hMin m n r c + 4 * ((I.1.filter (fun x : Statement.DominoElem m n =>
        x.1.1.1 + 1 = r ∧ x.1.2.1.1 + 1 = c)).card : ℤ) ≤ hMax m n r c
    omega

private theorem idealToThurston_step_le_dTh {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hev : Even (m * n)) (I : Statement.LowerIdeal (Statement.dominoLe m n))
    {r₁ c₁ r₂ c₂ : ℕ} (hr₁ : r₁ ≤ m) (hc₁ : c₁ ≤ n) (hr₂ : r₂ ≤ m) (hc₂ : c₂ ≤ n)
    (hmod : (Statement.hMin m n r₂ c₂ - Statement.hMin m n r₁ c₁ -
      Statement.dTh r₁ c₁ r₂ c₂) % 4 = 0) :
    Statement.idealToThurston m n I r₂ c₂ - Statement.idealToThurston m n I r₁ c₁ ≤
      Statement.dTh r₁ c₁ r₂ c₂ := by
  by_contra hgt
  push_neg at hgt
  have hb₁ := idealToThurston_bounds hm hn hev I hr₁ hc₁
  have hb₂ := idealToThurston_bounds hm hn hev I hr₂ hc₂
  by_cases h2min : Statement.idealToThurston m n I r₂ c₂ = Statement.hMin m n r₂ c₂
  · have hlip := valid_thurston_lip_dTh (hMin_valid_stmt hm hn hev) hr₁ hc₁ hr₂ hc₂
    omega
  · by_cases h1max : Statement.idealToThurston m n I r₁ c₁ = Statement.hMax m n r₁ c₁
    · have hlip := valid_thurston_lip_dTh (hMax_valid_thurston_proof hm hn hev) hr₁ hc₁ hr₂ hc₂
      omega
    · have h2int : ¬ (r₂ = 0 ∨ r₂ = m ∨ c₂ = 0 ∨ c₂ = n) := fun hbd =>
        h2min (idealToThurston_eq_hMin_of_boundary I hbd)
      have h1int : ¬ (r₁ = 0 ∨ r₁ = m ∨ c₁ = 0 ∨ c₁ = n) := fun hbd =>
        h1max ((idealToThurston_eq_hMin_of_boundary I hbd).trans
          (hMin_eq_hMax_of_boundary hm hn hev hr₁ hc₁ hbd))
      have hi₂ : (r₂ - 1) + 1 < m := by omega
      have hj₂ : (c₂ - 1) + 1 < n := by omega
      have hi₁ : (r₁ - 1) + 1 < m := by omega
      have hj₁ : (c₁ - 1) + 1 < n := by omega
      have hr₂_eq : (r₂ - 1) + 1 = r₂ := by omega
      have hc₂_eq : (c₂ - 1) + 1 = c₂ := by omega
      have hr₁_eq : (r₁ - 1) + 1 = r₁ := by omega
      have hc₁_eq : (c₁ - 1) + 1 = c₁ := by omega
      set fib₂ := I.1.filter (fun x : Statement.DominoElem m n =>
        x.1.1.1 + 1 = r₂ ∧ x.1.2.1.1 + 1 = c₂) with hfib₂_def
      set fib₁ := I.1.filter (fun x : Statement.DominoElem m n =>
        x.1.1.1 + 1 = r₁ ∧ x.1.2.1.1 + 1 = c₁) with hfib₁_def
      have hspec₂ := ideal_fiber_spec hm hn hev I hi₂ hj₂
      have hspec₁ := ideal_fiber_spec hm hn hev I hi₁ hj₁
      rw [hr₂_eq, hc₂_eq] at hspec₂
      rw [hr₁_eq, hc₁_eq] at hspec₁
      have hdep₂ := plaquetteDepth_mul_four hm hn hev hi₂ hj₂
      have hdep₁ := plaquetteDepth_mul_four hm hn hev hi₁ hj₁
      rw [hr₂_eq, hc₂_eq] at hdep₂
      rw [hr₁_eq, hc₁_eq] at hdep₁
      have hk₂_pos : 1 ≤ fib₂.card := by
        have hlt : Statement.hMin m n r₂ c₂ < Statement.idealToThurston m n I r₂ c₂ := by omega
        unfold Statement.idealToThurston at hlt
        rw [← hfib₂_def] at hlt
        omega
      have hk₁_lt : fib₁.card < plaquetteDepth m n (r₁ - 1) (c₁ - 1) := by
        have hlt : Statement.idealToThurston m n I r₁ c₁ < Statement.hMax m n r₁ c₁ := by omega
        unfold Statement.idealToThurston at hlt
        rw [← hfib₁_def] at hlt
        change hMin m n r₁ c₁ + 4 * (fib₁.card : ℤ) < hMax m n r₁ c₁ at hlt
        omega
      have hx_hlayer : Statement.hMin m n ((r₂ - 1) + 1) ((c₂ - 1) + 1) +
          4 * (((fib₂.card - 1 : ℕ) : ℤ) + 1) ≤
          Statement.hMax m n ((r₂ - 1) + 1) ((c₂ - 1) + 1) := by
        rw [hr₂_eq, hc₂_eq]
        have hle : fib₂.card ≤ plaquetteDepth m n (r₂ - 1) (c₂ - 1) := hspec₂.1
        change hMin m n r₂ c₂ + 4 * (((fib₂.card - 1 : ℕ) : ℤ) + 1) ≤ hMax m n r₂ c₂
        omega
      have hy_hlayer : Statement.hMin m n ((r₁ - 1) + 1) ((c₁ - 1) + 1) +
          4 * ((fib₁.card : ℤ) + 1) ≤
          Statement.hMax m n ((r₁ - 1) + 1) ((c₁ - 1) + 1) := by
        rw [hr₁_eq, hc₁_eq]
        change hMin m n r₁ c₁ + 4 * ((fib₁.card : ℤ) + 1) ≤ hMax m n r₁ c₁
        omega
      let x : Statement.DominoElem m n :=
        ⟨(⟨r₂ - 1, by omega⟩, ⟨c₂ - 1, by omega⟩,
          ⟨fib₂.card - 1, layer_lt_m_of_le_hMax hi₂ hx_hlayer⟩),
         ⟨hi₂, hj₂, hx_hlayer⟩⟩
      let y : Statement.DominoElem m n :=
        ⟨(⟨r₁ - 1, by omega⟩, ⟨c₁ - 1, by omega⟩,
          ⟨fib₁.card, layer_lt_m_of_le_hMax hi₁ hy_hlayer⟩),
         ⟨hi₁, hj₁, hy_hlayer⟩⟩
      have hxI : x ∈ I.1 := (hspec₂.2 x rfl rfl).mpr (by rw [← hfib₂_def]; dsimp only [x]; omega)
      have hyNotI : y ∉ I.1 := fun hyI => by
        have hlt := (hspec₁.2 y rfl rfl).mp hyI
        rw [← hfib₁_def] at hlt
        dsimp only [y] at hlt
        omega
      have hyx : Statement.dominoLe m n y x := by
        unfold Statement.dominoLe Statement.dominoHeight
        simp only [x, y, hr₁_eq, hc₁_eq, hr₂_eq, hc₂_eq]
        unfold Statement.idealToThurston at hgt
        rw [← hfib₂_def, ← hfib₁_def] at hgt
        omega
      exact hyNotI (I.2 y x hxI hyx)

/-- Backward map soundness: `Φ(I) = idealToThurston m n I` is a valid checkerboard Thurston height
function on `[0, m] × [0, n]` for every order ideal `I` of `P_{m, n}`. -/
theorem idealToThurston_valid {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.ValidThurstonHeight m n (Statement.idealToThurston m n I) := by
  have hmv := hMin_valid_stmt hm hn hev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [idealToThurston_eq_hMin_of_boundary I (Or.inl rfl)]
    exact hmv.top_bd c hc
  · intro r hr
    rw [idealToThurston_eq_hMin_of_boundary I (Or.inr (Or.inr (Or.inl rfl)))]
    exact hmv.left_bd r hr
  · intro c hc
    rw [idealToThurston_eq_hMin_of_boundary I (Or.inr (Or.inl rfl))]
    exact hmv.bot_bd c hc
  · intro r hr
    rw [idealToThurston_eq_hMin_of_boundary I (Or.inr (Or.inr (Or.inr rfl)))]
    exact hmv.right_bd r hr
  · intro r hr c hc
    have hms := hmv.horiz_step r hr c hc
    have hcong : (Statement.idealToThurston m n I r (c + 1) -
        Statement.idealToThurston m n I r c -
        (Statement.hMin m n r (c + 1) - Statement.hMin m n r c)) % 4 = 0 := by
      unfold Statement.idealToThurston; omega
    by_cases hpar : (r + c) % 2 = 0
    · have hp0 : Statement.gridParity r c = 0 := by unfold Statement.gridParity; omega
      have hp1 : Statement.gridParity r (c + 1) = 1 := by unfold Statement.gridParity; omega
      have hd1 : Statement.dTh r c r (c + 1) = 3 := by
        unfold Statement.dTh; rw [hp0, hp1]; omega
      have hd2 : Statement.dTh r (c + 1) r c = 1 := by
        unfold Statement.dTh; rw [hp0, hp1]; omega
      rw [hp0] at hms ⊢
      have hmod1 : (Statement.hMin m n r (c + 1) - Statement.hMin m n r c -
          Statement.dTh r c r (c + 1)) % 4 = 0 := by
        rw [hd1]; rcases hms with h | h <;> omega
      have hmod2 : (Statement.hMin m n r c - Statement.hMin m n r (c + 1) -
          Statement.dTh r (c + 1) r c) % 4 = 0 := by
        rw [hd2]; rcases hms with h | h <;> omega
      have hle1 := idealToThurston_step_le_dTh hm hn hev I hr (le_of_lt hc) hr (by omega : c + 1 ≤ n) hmod1
      have hle2 := idealToThurston_step_le_dTh hm hn hev I hr (by omega : c + 1 ≤ n) hr (le_of_lt hc) hmod2
      rw [hd1] at hle1
      rw [hd2] at hle2
      by_cases htop : Statement.idealToThurston m n I r (c + 1) -
          Statement.idealToThurston m n I r c = 3
      · right; omega
      · left; rcases hms with h | h <;> omega
    · have hp0 : Statement.gridParity r c = 1 := by unfold Statement.gridParity; omega
      have hp1 : Statement.gridParity r (c + 1) = 0 := by unfold Statement.gridParity; omega
      have hd1 : Statement.dTh r c r (c + 1) = 1 := by
        unfold Statement.dTh; rw [hp0, hp1]; omega
      have hd2 : Statement.dTh r (c + 1) r c = 3 := by
        unfold Statement.dTh; rw [hp0, hp1]; omega
      rw [hp0] at hms ⊢
      have hmod1 : (Statement.hMin m n r (c + 1) - Statement.hMin m n r c -
          Statement.dTh r c r (c + 1)) % 4 = 0 := by
        rw [hd1]; rcases hms with h | h <;> omega
      have hmod2 : (Statement.hMin m n r c - Statement.hMin m n r (c + 1) -
          Statement.dTh r (c + 1) r c) % 4 = 0 := by
        rw [hd2]; rcases hms with h | h <;> omega
      have hle1 := idealToThurston_step_le_dTh hm hn hev I hr (le_of_lt hc) hr (by omega : c + 1 ≤ n) hmod1
      have hle2 := idealToThurston_step_le_dTh hm hn hev I hr (by omega : c + 1 ≤ n) hr (le_of_lt hc) hmod2
      rw [hd1] at hle1
      rw [hd2] at hle2
      by_cases htop : Statement.idealToThurston m n I r (c + 1) -
          Statement.idealToThurston m n I r c = 1
      · left; omega
      · right; rcases hms with h | h <;> omega
  · intro r hr c hc
    have hms := hmv.vert_step r hr c hc
    have hcong : (Statement.idealToThurston m n I (r + 1) c -
        Statement.idealToThurston m n I r c -
        (Statement.hMin m n (r + 1) c - Statement.hMin m n r c)) % 4 = 0 := by
      unfold Statement.idealToThurston; omega
    by_cases hpar : (r + c) % 2 = 0
    · have hp0 : Statement.gridParity r c = 0 := by unfold Statement.gridParity; omega
      have hp1 : Statement.gridParity (r + 1) c = 1 := by unfold Statement.gridParity; omega
      have hd1 : Statement.dTh r c (r + 1) c = 1 := by
        unfold Statement.dTh; rw [hp0, hp1]; omega
      have hd2 : Statement.dTh (r + 1) c r c = 3 := by
        unfold Statement.dTh; rw [hp0, hp1]; omega
      rw [hp0] at hms ⊢
      have hmod1 : (Statement.hMin m n (r + 1) c - Statement.hMin m n r c -
          Statement.dTh r c (r + 1) c) % 4 = 0 := by
        rw [hd1]; rcases hms with h | h <;> omega
      have hmod2 : (Statement.hMin m n r c - Statement.hMin m n (r + 1) c -
          Statement.dTh (r + 1) c r c) % 4 = 0 := by
        rw [hd2]; rcases hms with h | h <;> omega
      have hle1 := idealToThurston_step_le_dTh hm hn hev I (le_of_lt hr) hc (by omega : r + 1 ≤ m) hc hmod1
      have hle2 := idealToThurston_step_le_dTh hm hn hev I (by omega : r + 1 ≤ m) hc (le_of_lt hr) hc hmod2
      rw [hd1] at hle1
      rw [hd2] at hle2
      by_cases htop : Statement.idealToThurston m n I (r + 1) c -
          Statement.idealToThurston m n I r c = 1
      · left; omega
      · right; rcases hms with h | h <;> omega
    · have hp0 : Statement.gridParity r c = 1 := by unfold Statement.gridParity; omega
      have hp1 : Statement.gridParity (r + 1) c = 0 := by unfold Statement.gridParity; omega
      have hd1 : Statement.dTh r c (r + 1) c = 3 := by
        unfold Statement.dTh; rw [hp0, hp1]; omega
      have hd2 : Statement.dTh (r + 1) c r c = 1 := by
        unfold Statement.dTh; rw [hp0, hp1]; omega
      rw [hp0] at hms ⊢
      have hmod1 : (Statement.hMin m n (r + 1) c - Statement.hMin m n r c -
          Statement.dTh r c (r + 1) c) % 4 = 0 := by
        rw [hd1]; rcases hms with h | h <;> omega
      have hmod2 : (Statement.hMin m n r c - Statement.hMin m n (r + 1) c -
          Statement.dTh (r + 1) c r c) % 4 = 0 := by
        rw [hd2]; rcases hms with h | h <;> omega
      have hle1 := idealToThurston_step_le_dTh hm hn hev I (le_of_lt hr) hc (by omega : r + 1 ≤ m) hc hmod1
      have hle2 := idealToThurston_step_le_dTh hm hn hev I (by omega : r + 1 ≤ m) hc (le_of_lt hr) hc hmod2
      rw [hd1] at hle1
      rw [hd2] at hle2
      by_cases htop : Statement.idealToThurston m n I (r + 1) c -
          Statement.idealToThurston m n I r c = 3
      · right; omega
      · left; rcases hms with h | h <;> omega

/-- Left-inverse identity on `[0, m] × [0, n]`: `Φ(Ψ(h))(r, c) = h(r, c)` for every valid
Thurston height function `h`. -/
theorem idealToThurston_thurstonToIdealSet {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hev : Even (m * n)) {h : ℕ → ℕ → ℤ} (hh : Statement.ValidThurstonHeight m n h)
    {r c : ℕ} (hr : r ≤ m) (hc : c ≤ n) :
    Statement.idealToThurston m n
      ⟨Statement.thurstonToIdealSet m n h, thurstonToIdealSet_isLowerIdeal hh⟩ r c = h r c := by
  by_cases hbd : r = 0 ∨ r = m ∨ c = 0 ∨ c = n
  · rw [idealToThurston_eq_hMin_of_boundary _ hbd]
    have hmv := hMin_valid_stmt hm hn hev
    rcases hbd with rfl | rfl | rfl | rfl
    · rw [hmv.top_bd c hc, hh.top_bd c hc]
    · rw [hmv.bot_bd c hc, hh.bot_bd c hc]
    · rw [hmv.left_bd r hr, hh.left_bd r hr]
    · rw [hmv.right_bd r hr, hh.right_bd r hr]
  · have hi : (r - 1) + 1 < m := by omega
    have hj : (c - 1) + 1 < n := by omega
    have hr_eq : (r - 1) + 1 = r := by omega
    have hc_eq : (c - 1) + 1 = c := by omega
    have hlo := hMin_le_stmt hm hn hev hh hr hc
    have hhi := valid_thurston_le_hMax_proof hm hn hev hh hr hc
    have hmod := valid_thurston_mod4_hMin hm hn hev hh hr hc
    have hdep := plaquetteDepth_mul_four hm hn hev hi hj
    rw [hr_eq, hc_eq] at hdep
    let t : ℕ := ((h r c - Statement.hMin m n r c) / 4).toNat
    have ht_eq : h r c = Statement.hMin m n r c + 4 * (t : ℤ) := by
      dsimp only [t]; omega
    have ht_le : t ≤ plaquetteDepth m n (r - 1) (c - 1) := by
      change Statement.hMin m n r c ≤ h r c at hlo
      change h r c ≤ Statement.hMax m n r c at hhi
      change 4 * (plaquetteDepth m n (r - 1) (c - 1) : ℤ) =
        Statement.hMax m n r c - Statement.hMin m n r c at hdep
      omega
    let fib := (Statement.thurstonToIdealSet m n h).filter
      (fun x : Statement.DominoElem m n => x.1.1.1 + 1 = r ∧ x.1.2.1.1 + 1 = c)
    have hinj : Set.InjOn (fun x : Statement.DominoElem m n => x.1.2.2.1) (fib : Set _) := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext (by omega)
      · apply Prod.ext
        · exact Fin.ext (by omega)
        · exact Fin.ext hxy
    have himg : fib.image (fun x : Statement.DominoElem m n => x.1.2.2.1) = Finset.range t := by
      ext a
      simp only [Finset.mem_image, Finset.mem_range, fib, Statement.thurstonToIdealSet,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨hxle, hxr, hxc⟩, rfl⟩
        unfold Statement.dominoHeight at hxle
        rw [hxr, hxc, ht_eq] at hxle
        omega
      · intro hat
        have ha_le : Statement.hMin m n ((r - 1) + 1) ((c - 1) + 1) + 4 * ((a : ℤ) + 1) ≤
            Statement.hMax m n ((r - 1) + 1) ((c - 1) + 1) := by
          rw [hr_eq, hc_eq]
          change Statement.hMin m n r c + 4 * ((a : ℤ) + 1) ≤ Statement.hMax m n r c
          change 4 * (plaquetteDepth m n (r - 1) (c - 1) : ℤ) =
            Statement.hMax m n r c - Statement.hMin m n r c at hdep
          omega
        let x : Statement.DominoElem m n :=
          ⟨(⟨r - 1, by omega⟩, ⟨c - 1, by omega⟩,
            ⟨a, layer_lt_m_of_le_hMax hi ha_le⟩),
           ⟨hi, hj, ha_le⟩⟩
        refine ⟨x, ⟨?_, hr_eq, hc_eq⟩, rfl⟩
        unfold Statement.dominoHeight
        simp only [x, hr_eq, hc_eq, ht_eq]
        omega
    have hcard : fib.card = t := by
      rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
    unfold Statement.idealToThurston
    change Statement.hMin m n r c + 4 * (fib.card : ℤ) = h r c
    rw [hcard, ht_eq]

private theorem valid_congr_on_grid {m n : ℕ} {h₁ h₂ : ℕ → ℕ → ℤ}
    (hh : Statement.ValidThurstonHeight m n h₁)
    (hcongr : ∀ r ≤ m, ∀ c ≤ n, h₁ r c = h₂ r c) :
    Statement.ValidThurstonHeight m n h₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc; rw [← hcongr 0 (Nat.zero_le m) c hc]; exact hh.top_bd c hc
  · intro r hr; rw [← hcongr r hr 0 (Nat.zero_le n)]; exact hh.left_bd r hr
  · intro c hc; rw [← hcongr m le_rfl c hc]; exact hh.bot_bd c hc
  · intro r hr; rw [← hcongr r hr n le_rfl]; exact hh.right_bd r hr
  · intro r hr c hc
    rw [← hcongr r hr (c + 1) hc, ← hcongr r hr c (le_of_lt hc)]
    exact hh.horiz_step r hr c hc
  · intro r hr c hc
    rw [← hcongr (r + 1) hr c hc, ← hcongr r (le_of_lt hr) c hc]
    exact hh.vert_step r hr c hc

private theorem card_eq_sum_fiber_cards {m n : ℕ}
    (I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    I.1.card =
      ∑ r : Fin (m + 1), ∑ c : Fin (n + 1),
        (I.1.filter (fun x : Statement.DominoElem m n =>
          x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1)).card := by
  have h1 : ∀ x ∈ I.1,
      (∑ r : Fin (m + 1), ∑ c : Fin (n + 1),
        if x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1 then (1 : ℕ) else 0) = 1 := by
    intro x _
    let r₀ : Fin (m + 1) := ⟨x.1.1.1 + 1, by have := x.2.1; omega⟩
    let c₀ : Fin (n + 1) := ⟨x.1.2.1.1 + 1, by have := x.2.2.1; omega⟩
    rw [Finset.sum_eq_single r₀]
    · rw [Finset.sum_eq_single c₀]
      · simp [r₀, c₀]
      · intro c _ hc
        have hne : ¬ (x.1.1.1 + 1 = r₀.1 ∧ x.1.2.1.1 + 1 = c.1) := fun h =>
          hc (Fin.ext h.2.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : ¬ (x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1) := fun h =>
        hr (Fin.ext h.1.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  calc
    I.1.card
      = ∑ _x ∈ I.1, (1 : ℕ) := by simp
    _ = ∑ x ∈ I.1, ∑ r : Fin (m + 1), ∑ c : Fin (n + 1),
          if x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1 then (1 : ℕ) else 0 :=
        (Finset.sum_congr rfl h1).symm
    _ = ∑ r : Fin (m + 1), ∑ x ∈ I.1, ∑ c : Fin (n + 1),
          if x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1 then (1 : ℕ) else 0 :=
        Finset.sum_comm
    _ = ∑ r : Fin (m + 1), ∑ c : Fin (n + 1), ∑ x ∈ I.1,
          if x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1 then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Fin (m + 1), ∑ c : Fin (n + 1),
          (I.1.filter (fun x : Statement.DominoElem m n =>
            x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1)).card := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- **Proposition 19 (`thurston_poset_bijection_proof`):** Universally quantified finite-grid
order isomorphism between valid checkerboard Thurston height functions on `[0, m] × [0, n]`
and order ideals `LowerIdeal (dominoLe m n)` for all `m, n ≥ 3` with `Even (m * n)`. -/
theorem thurston_poset_bijection_proof {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    (∀ h : ℕ → ℕ → ℤ, Statement.ValidThurstonHeight m n h →
      (∀ r₀ ≤ m, ∀ c₀ ≤ n, ∀ r ≤ m, ∀ c ≤ n,
        h r c - h r₀ c₀ ≤ Statement.dTh r₀ c₀ r c) ∧
      (∀ r ≤ m, ∀ c ≤ n,
        Statement.hMin m n r c ≤ h r c ∧ h r c ≤ Statement.hMax m n r c ∧
          (h r c - Statement.hMin m n r c) % 4 = 0) ∧
      Statement.IsLowerIdeal (Statement.dominoLe m n) (Statement.thurstonToIdealSet m n h)) ∧
    (∀ I : Statement.LowerIdeal (Statement.dominoLe m n),
      Statement.ValidThurstonHeight m n (Statement.idealToThurston m n I) ∧
      Statement.thurstonToIdealSet m n (Statement.idealToThurston m n I) = I.1) ∧
    (∃ e : Statement.ThurstonHeightGrid m n ≃ Statement.LowerIdeal (Statement.dominoLe m n),
      (∀ h : Statement.ThurstonHeightGrid m n,
        (e h).1 = Statement.thurstonToIdealSet m n (Statement.extendGridHeight h.1)) ∧
      (∀ I : Statement.LowerIdeal (Statement.dominoLe m n),
        ∀ (r : Fin (m + 1)) (c : Fin (n + 1)),
          (e.symm I).1 r c = Statement.idealToThurston m n I r.1 c.1) ∧
      (∀ h₁ h₂ : Statement.ThurstonHeightGrid m n,
        (∀ r c, h₁.1 r c ≤ h₂.1 r c) ↔ (e h₁).1 ⊆ (e h₂).1) ∧
      (∀ (I J : Statement.LowerIdeal (Statement.dominoLe m n)),
        Statement.IdealCovers I J ↔
          ∃ (i : Fin m) (j : Fin n), i.1 + 1 < m ∧ j.1 + 1 < n ∧
            ∀ (r : Fin (m + 1)) (c : Fin (n + 1)),
              (e.symm J).1 r c =
                (e.symm I).1 r c + if r.1 = i.1 + 1 ∧ c.1 = j.1 + 1 then 4 else 0)) := by
  have hext_eq : ∀ (h : Fin (m + 1) → Fin (n + 1) → ℤ) (r : Fin (m + 1)) (c : Fin (n + 1)),
      Statement.extendGridHeight h r.1 c.1 = h r c := by
    intro h r c
    have hr : r.1 ≤ m := Nat.le_of_lt_succ r.2
    have hc : c.1 ≤ n := Nat.le_of_lt_succ c.2
    unfold Statement.extendGridHeight
    rw [dif_pos hr, dif_pos hc]
  let e : Statement.ThurstonHeightGrid m n ≃ Statement.LowerIdeal (Statement.dominoLe m n) :=
    { toFun := fun h =>
        ⟨Statement.thurstonToIdealSet m n (Statement.extendGridHeight h.1),
         thurstonToIdealSet_isLowerIdeal h.2⟩
      invFun := fun I =>
        ⟨fun r c => Statement.idealToThurston m n I r.1 c.1,
         valid_congr_on_grid (idealToThurston_valid hm hn hev I) fun r hr c hc => by
           unfold Statement.extendGridHeight
           rw [dif_pos hr, dif_pos hc]⟩
      left_inv := fun h => by
        apply Subtype.ext
        funext r c
        have hr : r.1 ≤ m := Nat.le_of_lt_succ r.2
        have hc : c.1 ≤ n := Nat.le_of_lt_succ c.2
        exact (idealToThurston_thurstonToIdealSet hm hn hev h.2 hr hc).trans (hext_eq h.1 r c)
      right_inv := fun I => by
        apply Subtype.ext
        have hcongr :
            Statement.thurstonToIdealSet m n
              (Statement.extendGridHeight (fun (r : Fin (m + 1)) (c : Fin (n + 1)) =>
                Statement.idealToThurston m n I r.1 c.1)) =
            Statement.thurstonToIdealSet m n (Statement.idealToThurston m n I) := by
          ext x
          have hr : x.1.1.1 + 1 ≤ m := by have := x.2.1; omega
          have hc : x.1.2.1.1 + 1 ≤ n := by have := x.2.2.1; omega
          have hval :
              Statement.extendGridHeight
                (fun (r : Fin (m + 1)) (c : Fin (n + 1)) =>
                  Statement.idealToThurston m n I r.1 c.1)
                (x.1.1.1 + 1) (x.1.2.1.1 + 1) =
              Statement.idealToThurston m n I (x.1.1.1 + 1) (x.1.2.1.1 + 1) := by
            unfold Statement.extendGridHeight
            rw [dif_pos hr, dif_pos hc]
          simp only [Statement.thurstonToIdealSet, Finset.mem_filter, Finset.mem_univ, true_and,
            hval]
        exact hcongr.trans (thurstonToIdealSet_idealToThurston hm hn hev I) }
  have hord : ∀ h₁ h₂ : Statement.ThurstonHeightGrid m n,
      (∀ r c, h₁.1 r c ≤ h₂.1 r c) ↔ (e h₁).1 ⊆ (e h₂).1 := by
    intro h₁ h₂
    constructor
    · intro hle x hx
      simp only [e, Equiv.coe_fn_mk, Statement.thurstonToIdealSet, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      have hr : x.1.1.1 + 1 ≤ m := by have := x.2.1; omega
      have hc : x.1.2.1.1 + 1 ≤ n := by have := x.2.2.1; omega
      unfold Statement.extendGridHeight at hx ⊢
      rw [dif_pos hr, dif_pos hc] at hx ⊢
      exact hx.trans (hle _ _)
    · intro hsub r c
      have h1 : h₁.1 r c = Statement.idealToThurston m n (e h₁) r.1 c.1 := by
        have hinv := congrArg (fun g : Statement.ThurstonHeightGrid m n => g.1 r c) (e.left_inv h₁)
        exact hinv.symm
      have h2 : h₂.1 r c = Statement.idealToThurston m n (e h₂) r.1 c.1 := by
        have hinv := congrArg (fun g : Statement.ThurstonHeightGrid m n => g.1 r c) (e.left_inv h₂)
        exact hinv.symm
      rw [h1, h2]
      unfold Statement.idealToThurston
      have hcard_le :
          ((e h₁).1.filter (fun x : Statement.DominoElem m n =>
            x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1)).card ≤
          ((e h₂).1.filter (fun x : Statement.DominoElem m n =>
            x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      omega
  refine ⟨fun h hh => ⟨fun r₀ hr₀ c₀ hc₀ r hr c hc => valid_thurston_lip_dTh hh hr₀ hc₀ hr hc,
      fun r hr c hc => ⟨hMin_le_stmt hm hn hev hh hr hc,
        valid_thurston_le_hMax_proof hm hn hev hh hr hc,
        valid_thurston_mod4_hMin hm hn hev hh hr hc⟩,
      thurstonToIdealSet_isLowerIdeal hh⟩,
    fun I => ⟨idealToThurston_valid hm hn hev I, thurstonToIdealSet_idealToThurston hm hn hev I⟩,
    ⟨e, fun _ => rfl, fun _ _ _ => rfl, hord, ?_⟩⟩
  intro I J
  constructor
  · rintro ⟨hssub, hcard⟩
    have hdiff_card : (J.1 \ I.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hssub.subset]
      omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hx_mem : x ∈ J.1 \ I.1 := by rw [hx_eq]; exact Finset.mem_singleton_self x
    obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hx_mem
    have hJ_eq : J.1 = insert x I.1 := by
      ext z
      simp only [Finset.mem_insert]
      constructor
      · intro hzJ
        by_cases hzI : z ∈ I.1
        · exact Or.inr hzI
        · have hz_sdiff : z ∈ J.1 \ I.1 := Finset.mem_sdiff.mpr ⟨hzJ, hzI⟩
          rw [hx_eq, Finset.mem_singleton] at hz_sdiff
          exact Or.inl hz_sdiff
      · rintro (rfl | hzI)
        · exact hxJ
        · exact hssub.subset hzI
    refine ⟨x.1.1, x.1.2.1, x.2.1, x.2.2.1, fun r c => ?_⟩
    change Statement.idealToThurston m n J r.1 c.1 =
      Statement.idealToThurston m n I r.1 c.1 +
        if r.1 = x.1.1.1 + 1 ∧ c.1 = x.1.2.1.1 + 1 then 4 else 0
    unfold Statement.idealToThurston
    rw [hJ_eq, Finset.filter_insert]
    by_cases hrc : x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1
    · have hrc' : r.1 = x.1.1.1 + 1 ∧ c.1 = x.1.2.1.1 + 1 := ⟨hrc.1.symm, hrc.2.symm⟩
      have hx_not_fib : x ∉ I.1.filter (fun z : Statement.DominoElem m n =>
          z.1.1.1 + 1 = r.1 ∧ z.1.2.1.1 + 1 = c.1) := fun h => hxI (Finset.mem_filter.mp h).1
      rw [if_pos hrc, if_pos hrc', Finset.card_insert_of_notMem hx_not_fib, Nat.cast_add, Nat.cast_one]
      ring
    · have hrc' : ¬ (r.1 = x.1.1.1 + 1 ∧ c.1 = x.1.2.1.1 + 1) := fun h =>
        hrc ⟨h.1.symm, h.2.symm⟩
      rw [if_neg hrc, if_neg hrc', add_zero]
  · rintro ⟨i, j, hi, hj, hstep⟩
    have hle_grid : ∀ (r : Fin (m + 1)) (c : Fin (n + 1)), (e.symm I).1 r c ≤ (e.symm J).1 r c := by
      intro r c
      have h := hstep r c
      split_ifs at h <;> omega
    have hsub : I.1 ⊆ J.1 := by
      have hsub' := (hord (e.symm I) (e.symm J)).mp hle_grid
      rwa [e.apply_symm_apply, e.apply_symm_apply] at hsub'
    have hfib_step : ∀ (r : Fin (m + 1)) (c : Fin (n + 1)),
        (J.1.filter (fun x : Statement.DominoElem m n =>
          x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1)).card =
        (I.1.filter (fun x : Statement.DominoElem m n =>
          x.1.1.1 + 1 = r.1 ∧ x.1.2.1.1 + 1 = c.1)).card +
          if r.1 = i.1 + 1 ∧ c.1 = j.1 + 1 then 1 else 0 := by
      intro r c
      have h := hstep r c
      change Statement.idealToThurston m n J r.1 c.1 =
        Statement.idealToThurston m n I r.1 c.1 +
          if r.1 = i.1 + 1 ∧ c.1 = j.1 + 1 then 4 else 0 at h
      unfold Statement.idealToThurston at h
      split_ifs at h ⊢ <;> omega
    let r₀ : Fin (m + 1) := ⟨i.1 + 1, by omega⟩
    let c₀ : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
    have hsum_one :
        (∑ r : Fin (m + 1), ∑ c : Fin (n + 1),
          if r.1 = i.1 + 1 ∧ c.1 = j.1 + 1 then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single r₀]
      · rw [Finset.sum_eq_single c₀]
        · simp [r₀, c₀]
        · intro c _ hc
          have hne : ¬ (r₀.1 = i.1 + 1 ∧ c.1 = j.1 + 1) := fun h => hc (Fin.ext h.2)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ c₀) h
      · intro r _ hr
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : ¬ (r.1 = i.1 + 1 ∧ c.1 = j.1 + 1) := fun h => hr (Fin.ext h.1)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    have hcard : J.1.card = I.1.card + 1 := by
      rw [card_eq_sum_fiber_cards J, card_eq_sum_fiber_cards I]
      simp_rw [hfib_step, Finset.sum_add_distrib]
      rw [hsum_one]
    have hne : I.1 ≠ J.1 := fun h => by rw [h] at hcard; omega
    exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩, hcard⟩

end ThurstonBijection

end DominoLefschetz
