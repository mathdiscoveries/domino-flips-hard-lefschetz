/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.BeyondBaseline
public import DominoLefschetz.Statements

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

set_option autoImplicit false

/-!
# Original Algebraic Glue Formalizations for `DominoLefschetz`

Pure-kernel Lean 4 + Mathlib formalizations closing the remaining original finite-algebra
proof components across Tracks 2, 3, and 5:

1. **Proposition 7(2) (`signed_sl2_witness_3x4`, `evenRect_rank1_asymmetry`,
   `evenRect_no_sl2_triple`):**
   - Explicit signed nonzero-integer `11 × 11` cover-supported `sl_2` witness on `L(3, 4)`
     with cover edge products in `{-8, -2, 2, 6, 8, 18}` (all nonzero, four negative).
   - Unconditional minimal/maximal cardinality asymmetry `d_1 = b - a ≠ b - a + 1 = d_{N-1}`
     on `L(2a, 2b)` for all `2 ≤ a < b`, together with a characteristic-zero field `sl_2` no-go
     ruling out any square matrices `E, F` solving `[E, F] = H`, `[H, E] = 2E`, `[H, F] = -2F`
     for the lattice's fixed centered rank Cartan `H = cartanH` on `L(2a, 2b)` (`2 ≤ a < b`).
2. **Proposition 7(1) (`squareRule_cube3_squared`, `b3_squareRule_sharpness_ideal`,
   `idealPhi_sound_and_inj`, `squareRule_sq_factors`, `squareRule_pos_factors`,
   `coverSl2_edgeProd_factors`):**
   - General cover-nonvanishing (`π I J ≠ 0` on every cover edge) `(S)`-solution squared 3-cube
     cross-ratio over any integral domain (without assuming an `sl_2` matrix lift), and `B_3`
     sharpness and non-liftability over any domain with `-1 ≠ 1`.
   - Soundness of `Φ = squareRuleParam` under reciprocity (`r x y * r y x = 1` on incomparable
     pairs) over any integral domain, preservation of cover nonvanishing when in addition
     `f x ≠ 0` for every `x`, and recovery of `f` everywhere and `r` on all incomparable pairs from
     equal cover weights, if `f₁` is nonzero everywhere and `r₁` on all incomparable pairs; universal
     exponent-2 factorization `π^2 ∈ im(Φ)` for cover-nonvanishing solutions `π` of `(S)` on every
     finite poset over any field; positive isomorphism `Φ_{R_{>0}}`; and universal vanishing of
     2-torsion on full-support cover-supported `sl_2` lifts.
3. **Proposition 9(1) (`idealDipole_transpose_swap`, `idealDipole_lin_coboundary`,
   `idealUdip_not_transpose_covariant_3x4`):**
   - Dipole moment transformation exchanging `D ↔ D̄` under board transpose `τ`, for all
     `m, n ≥ 3` with `Even (m * n)`.
   - The value `1 + D + D̄ = 1 + x_i (X_tot - x_i) + x_j (Y_tot - x_j)` on a cover `I ⋖ I ∪ {x}` of
     every board. `opUlin_coboundary_identity` in `MainTheorems` uses it to show that `U_lin` is a
     unit join-irreducible weighting over `ℚ` and inherits the `L(4, 4)` Hard Lefschetz failure at
     `r = 4` and `r = 2`.
   - An explicit `3 × 4` refutation of `U_dip` transpose covariance. The transpose covariance of
     `U_{sd,×}` and `U_{sd,+}` is `opUsdx_opUsdp_transpose_covariant` in `MainTheorems`.
4. **Theorem 14(1)–(2) (`transfer_sl2_chevalley`, `transfer_gen11_hw_and_weight`,
   `transfer_M5_linearIndependent`, `transfer_character_summary`):**
   - Exact integer Chevalley `sl_2` matrices `(sl2E1, sl2F1, sl2H1)` on `Fin 12`, and proof of
     `applyE3 = 0` and pure total `v1Weight` `10` for all twelve explicit coordinate tensors
     `transferGen11` (`TransferIdeal.core` obtains such a family in an ideal from the assumed
     target characters of the quotient).
   - Chart-free linear independence of the twelve explicit coordinate tensors `transferGen11` in
     `Fin 12 × Fin 12 × Fin 12 → K` at every parameter tuple with nonzero coordinate blocks
     `(a0, a1, a2) ≠ 0`, `(b0, b1, b2) ≠ 0`, and `(c0, c1) ≠ 0` over every characteristic-zero
     commutative integral domain `K`.
   - Exact finite `sl2CharMul 36` recurrence and arithmetic for the degree 0–4 hypothetical target
     character tables `c0..c4` and `h0..h4`: dimensions `(1, 12, 107, 888, 7224)` and
     `(1, 12, 108, 900, 7332)`, positive excess `48` over `transferSym2V1`, degree-3 `d = 13, 11`
     entries, and degree-4 entries `(1, 3, 3, 5, 13, 18, 22)` (the
     consequence for invariant ideals is proved in `DominoLefschetz.TransferIdeal`).

Pure-kernel Lean 4 + Mathlib only (zero `sorry`, zero `native_decide`, standard axioms only).
Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz

open Finset OrderIdeal

/-! ## 1. Proposition 7(2): Signed `3 × 4` Witness and `2a × 2b` Asymmetry / `sl_2` No-Go -/

section Prop7Part2

/-! ### 1.1 Explicit Signed Nonzero-Integer `11 × 11` `sl_2` Witness on `L(3, 4)` -/

def elem00_34 : DominoPoset 3 4 := ⟨0, 0, 0, by decide, by decide, by decide⟩
def elem02_34 : DominoPoset 3 4 := ⟨0, 2, 0, by decide, by decide, by decide⟩

/-- Indicator for B-column cover steps adding `(0, 2, 0)` or `(1, 2, 0)` on `DominoPoset 3 4`. -/
def isBStep34 (I J : OrderIdeal (DominoPoset 3 4)) : Bool :=
  decide ((elem02_34 ∈ J ∧ elem02_34 ∉ I) ∨ (elem12_34 ∈ J ∧ elem12_34 ∉ I))

/-- Signed nonzero-integer cover edge products in `{-8, -2, 2, 6, 8, 18}` on `L(3, 4)`. -/
def signedPi34 (I J : OrderIdeal (DominoPoset 3 4)) : ℤ :=
  let s : ℕ := (if elem00_34 ∈ I then 1 else 0) + (if elem10_34 ∈ I then 1 else 0)
  let t : ℕ := (if elem02_34 ∈ I then 1 else 0) + (if elem12_34 ∈ I then 1 else 0)
  if I.card = 0 ∨ J.card = 6 then 6
  else if !isBStep34 I J then
    if s = 0 then (if t = 0 then 2 else if t = 1 then -8 else 18)
    else (if t = 0 then 6 else if t = 1 then -2 else 8)
  else
    if t = 0 then (if s = 0 then 8 else if s = 1 then -2 else 6)
    else (if s = 0 then 18 else if s = 1 then -8 else 2)

/-- Integer cover-supported raising matrix `E` for the signed `3 × 4` `sl_2` witness. -/
def intSignedE_3x4 : Matrix (OrderIdeal (DominoPoset 3 4)) (OrderIdeal (DominoPoset 3 4)) ℤ :=
  fun J I => if Covers I J then (if isBStep34 I J then signedPi34 I J else 1) else 0

/-- Integer cover-supported lowering matrix `F` for the signed `3 × 4` `sl_2` witness. -/
def intSignedF_3x4 : Matrix (OrderIdeal (DominoPoset 3 4)) (OrderIdeal (DominoPoset 3 4)) ℤ :=
  fun I J => if Covers I J then (if isBStep34 I J then 1 else signedPi34 I J) else 0

/-- Rational lift of `intSignedE_3x4` on `OrderIdeal (DominoPoset 3 4)`. -/
def signedE_3x4 : Matrix (OrderIdeal (DominoPoset 3 4)) (OrderIdeal (DominoPoset 3 4)) ℚ :=
  fun J I => (intSignedE_3x4 J I : ℚ)

/-- Rational lift of `intSignedF_3x4` on `OrderIdeal (DominoPoset 3 4)`. -/
def signedF_3x4 : Matrix (OrderIdeal (DominoPoset 3 4)) (OrderIdeal (DominoPoset 3 4)) ℚ :=
  fun I J => (intSignedF_3x4 I J : ℚ)

private theorem intSigned_3x4_comm_H :
    ∀ I J : OrderIdeal (DominoPoset 3 4),
      (∑ K : OrderIdeal (DominoPoset 3 4), intSignedE_3x4 I K * intSignedF_3x4 K J) -
        (∑ K : OrderIdeal (DominoPoset 3 4), intSignedF_3x4 I K * intSignedE_3x4 K J) =
        if I = J then 2 * (I.card : ℤ) - 6 else 0 := by decide

private theorem intSigned_3x4_edgeProd_mem :
    ∀ I J : OrderIdeal (DominoPoset 3 4), Covers I J →
      intSignedE_3x4 J I * intSignedF_3x4 I J ∈ ({-8, -2, 2, 6, 8, 18} : Finset ℤ) := by decide

private theorem intSigned_3x4_exists_neg :
    ∃ I J : OrderIdeal (DominoPoset 3 4),
      Covers I J ∧ intSignedE_3x4 J I * intSignedF_3x4 I J < 0 := by decide

theorem signedE_3x4_upCover : IsUpCoverSupported signedE_3x4 := by
  intro J I hne
  by_cases hcov : Covers I J
  · exact hcov
  · exfalso
    simp [signedE_3x4, intSignedE_3x4, hcov] at hne

theorem signedF_3x4_downCover : IsDownCoverSupported signedF_3x4 := by
  intro I J hne
  by_cases hcov : Covers I J
  · exact hcov
  · exfalso
    simp [signedF_3x4, intSignedF_3x4, hcov] at hne

theorem signed_3x4_isCommutatorH : IsCommutatorH signedE_3x4 signedF_3x4 := by
  intro I J
  have hint : (((∑ K : OrderIdeal (DominoPoset 3 4), intSignedE_3x4 I K * intSignedF_3x4 K J) -
      (∑ K : OrderIdeal (DominoPoset 3 4), intSignedF_3x4 I K * intSignedE_3x4 K J) : ℤ) : ℚ) =
      ((if I = J then 2 * (I.card : ℤ) - 6 else 0 : ℤ) : ℚ) :=
    congrArg Int.cast (intSigned_3x4_comm_H I J)
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul] at hint
  have hcardP : Fintype.card (DominoPoset 3 4) = 6 := card_dominoPoset_3x4
  rw [hcardP, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  change (∑ K : OrderIdeal (DominoPoset 3 4),
      (intSignedE_3x4 I K : ℚ) * (intSignedF_3x4 K J : ℚ)) -
    (∑ K : OrderIdeal (DominoPoset 3 4),
      (intSignedF_3x4 I K : ℚ) * (intSignedE_3x4 K J : ℚ)) = _
  rw [hint]
  split_ifs <;> push_cast <;> rfl

theorem signed_sl2_witness_3x4 :
    ∃ E F : Matrix (OrderIdeal (DominoPoset 3 4)) (OrderIdeal (DominoPoset 3 4)) ℚ,
      IsCoverSl2Triple E F ∧
        cartanH (DominoPoset 3 4) ℚ * E - E * cartanH (DominoPoset 3 4) ℚ = (2 : ℚ) • E ∧
        cartanH (DominoPoset 3 4) ℚ * F - F * cartanH (DominoPoset 3 4) ℚ = (-2 : ℚ) • F ∧
        (∀ I J : OrderIdeal (DominoPoset 3 4), Covers I J →
          ∃ k : ℤ, k ≠ 0 ∧ edgeProd E F I J = (k : ℚ)) ∧
        (∀ I J : OrderIdeal (DominoPoset 3 4), Covers I J →
          edgeProd E F I J ∈ ({-8, -2, 2, 6, 8, 18} : Finset ℚ)) ∧
        (∃ I J : OrderIdeal (DominoPoset 3 4), Covers I J ∧ edgeProd E F I J < 0) := by
  refine ⟨signedE_3x4, signedF_3x4,
    ⟨signedE_3x4_upCover, signedF_3x4_downCover, signed_3x4_isCommutatorH⟩,
    cartanH_comm_of_upCover signedE_3x4_upCover,
    cartanH_comm_of_downCover signedF_3x4_downCover, ?_, ?_, ?_⟩
  · intro I J hcov
    have hm := intSigned_3x4_edgeProd_mem I J hcov
    refine ⟨intSignedE_3x4 J I * intSignedF_3x4 I J, ?_, ?_⟩
    · simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h | h | h | h <;> omega
    · simp [edgeProd, signedE_3x4, signedF_3x4]
  · intro I J hcov
    have hm := intSigned_3x4_edgeProd_mem I J hcov
    have heq : edgeProd signedE_3x4 signedF_3x4 I J =
        ((intSignedE_3x4 J I * intSignedF_3x4 I J : ℤ) : ℚ) := by
      simp [edgeProd, signedE_3x4, signedF_3x4]
    rw [heq]
    simp only [mem_insert, mem_singleton] at hm ⊢
    rcases hm with h | h | h | h | h | h <;> rw [h] <;> norm_num
  · obtain ⟨I, J, hcov, hlt⟩ := intSigned_3x4_exists_neg
    refine ⟨I, J, hcov, ?_⟩
    have heq : edgeProd signedE_3x4 signedF_3x4 I J =
        ((intSignedE_3x4 J I * intSignedF_3x4 I J : ℤ) : ℚ) := by
      simp [edgeProd, signedE_3x4, signedF_3x4]
    rw [heq]
    exact_mod_cast hlt

/-! ### 1.2 All-`(2a × 2b)` (`2 ≤ a < b`) Minimal/Maximal Asymmetry -/

private theorem adj_layer0_lt_of_hMin_lt' {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ + 1 < m) (hj₁ : j₁ + 1 < n)
    (hi₂ : i₂ + 1 < m) (hj₂ : j₂ + 1 < n)
    (hadj : (i₁ = i₂ ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁)) ∨
            (j₁ = j₂ ∧ (i₁ + 1 = i₂ ∨ i₂ + 1 = i₁)))
    (hlt : hMin m n (i₁ + 1) (j₁ + 1) < hMin m n (i₂ + 1) (j₂ + 1)) :
    DominoPoset.mkLayer0 hm hn hev i₁ j₁ hi₁ hj₁ <
      DominoPoset.mkLayer0 hm hn hev i₂ j₂ hi₂ hj₂ := by
  have hv := lemma_A1_hMin_valid hm hn hev
  refine DominoPoset.lt_of_le_of_heightLevel_lt ?_ ?_
  · rw [DominoPoset.le_def]
    simp only [DominoPoset.mkLayer0, DominoPoset.heightLevel, Nat.cast_zero, mul_zero, add_zero]
    rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · have hstep := hv.horiz_step (i₁ + 1) (by omega) (j₁ + 1) (by omega)
      simp only [dTh, gridParity] at hstep ⊢; omega
    · have hstep := hv.horiz_step (i₁ + 1) (by omega) (j₂ + 1) (by omega)
      simp only [dTh, gridParity] at hstep ⊢; omega
    · have hstep := hv.vert_step (i₁ + 1) (by omega) (j₁ + 1) (by omega)
      simp only [dTh, gridParity] at hstep ⊢; omega
    · have hstep := hv.vert_step (i₂ + 1) (by omega) (j₁ + 1) (by omega)
      simp only [dTh, gridParity] at hstep ⊢; omega
  · simp only [DominoPoset.mkLayer0, DominoPoset.heightLevel, Nat.cast_zero, mul_zero, add_zero]
    exact hlt

private theorem domino_eq_of_le_of_heightLevel_ge {m n : ℕ} {z u : DominoPoset m n}
    (hle : z ≤ u) (hge : u.heightLevel ≤ z.heightLevel) : z = u := by
  rw [DominoPoset.le_def] at hle
  have hd : dTh (z.i + 1) (z.j + 1) (u.i + 1) (u.j + 1) ≤ 0 := by omega
  have hr : 2 * max (((u.i + 1 : ℕ) : ℤ) - ((z.i + 1 : ℕ) : ℤ))
        (((z.i + 1 : ℕ) : ℤ) - ((u.i + 1 : ℕ) : ℤ)) +
      gridParity (z.i + 1) (z.j + 1) - gridParity (u.i + 1) (u.j + 1) ≤ 0 :=
    (le_max_left _ _).trans hd
  have hc : 2 * max (((u.j + 1 : ℕ) : ℤ) - ((z.j + 1 : ℕ) : ℤ))
        (((z.j + 1 : ℕ) : ℤ) - ((u.j + 1 : ℕ) : ℤ)) +
      gridParity (u.i + 1) (u.j + 1) - gridParity (z.i + 1) (z.j + 1) ≤ 0 :=
    (le_max_right _ _).trans hd
  simp only [gridParity] at hr hc
  have hi : z.i = u.i := by omega
  have hj : z.j = u.j := by omega
  have hl : z.layer = u.layer := by
    simp only [DominoPoset.heightLevel, hi, hj] at hle hge
    have hd0 : dTh (u.i + 1) (u.j + 1) (u.i + 1) (u.j + 1) = 0 := by
      simp only [dTh, gridParity]; omega
    rw [hd0] at hle
    omega
  exact DominoPoset.ext hi hj hl

private theorem hMin_even_eq (a b r c : ℕ) :
    hMin (2 * a) (2 * b) r c =
      max (-2 * min (r : ℤ) (2 * (a : ℤ) - r) - ((r + c) % 2 : ℕ))
          (-2 * min (c : ℤ) (2 * (b : ℤ) - c) + ((r + c) % 2 : ℕ)) := by
  simp only [hMin, gridParity, evenDown, evenUp]
  have h1 : 2 * (2 * a / 2) = 2 * a := by omega
  have h2 : 2 * ((2 * b + 1) / 2) = 2 * b := by omega
  rw [h1, h2]
  push_cast
  rfl

private theorem evenRect_hMin_drop {a b r c : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hr1 : 1 ≤ r) (hr2 : r < 2 * a) (hc1 : 1 ≤ c) (hc2 : c < 2 * b)
    (hgt : -(2 * (a : ℤ)) - 1 < hMin (2 * a) (2 * b) r c) :
    (∃ r' : ℕ, 1 ≤ r' ∧ r' < 2 * a ∧ (r' + 1 = r ∨ r + 1 = r') ∧
      hMin (2 * a) (2 * b) r' c < hMin (2 * a) (2 * b) r c) ∨
    (∃ c' : ℕ, 1 ≤ c' ∧ c' < 2 * b ∧ (c' + 1 = c ∨ c + 1 = c') ∧
      hMin (2 * a) (2 * b) r c' < hMin (2 * a) (2 * b) r c) := by
  set dr : ℤ := min (r : ℤ) (2 * (a : ℤ) - r)
  set dc : ℤ := min (c : ℤ) (2 * (b : ℤ) - c)
  set p : ℤ := (((r + c) % 2 : ℕ) : ℤ)
  have hcur : hMin (2 * a) (2 * b) r c = max (-2 * dr - p) (-2 * dc + p) := hMin_even_eq a b r c
  have hdr_lo : 1 ≤ dr := by simp only [dr]; omega
  have hdr_hi : dr ≤ a := by simp only [dr]; omega
  have hdc_lo : 1 ≤ dc := by simp only [dc]; omega
  have hdc_hi : dc ≤ b := by simp only [dc]; omega
  have hp_rng : p = 0 ∨ p = 1 := by simp only [p]; omega
  rw [hcur] at hgt
  by_cases hA : r ≠ a ∧ (dr < dc ∨ (dr = dc ∧ p = 1))
  · left
    by_cases hlt : r < a
    · refine ⟨r + 1, by omega, by omega, Or.inr rfl, ?_⟩
      rw [hcur, hMin_even_eq]
      have hdr' : min ((r + 1 : ℕ) : ℤ) (2 * (a : ℤ) - ((r + 1 : ℕ) : ℤ)) = dr + 1 := by
        simp only [dr]; omega
      have hp' : (((r + 1 + c) % 2 : ℕ) : ℤ) = 1 - p := by simp only [p]; omega
      rw [hdr', hp']
      change max (-2 * (dr + 1) - (1 - p)) (-2 * dc + (1 - p)) < max (-2 * dr - p) (-2 * dc + p)
      omega
    · refine ⟨r - 1, by omega, by omega, Or.inl (by omega), ?_⟩
      rw [hcur, hMin_even_eq]
      have hdr' : min ((r - 1 : ℕ) : ℤ) (2 * (a : ℤ) - ((r - 1 : ℕ) : ℤ)) = dr + 1 := by
        simp only [dr]; omega
      have hp' : (((r - 1 + c) % 2 : ℕ) : ℤ) = 1 - p := by simp only [p]; omega
      rw [hdr', hp']
      change max (-2 * (dr + 1) - (1 - p)) (-2 * dc + (1 - p)) < max (-2 * dr - p) (-2 * dc + p)
      omega
  · right
    by_cases hcb : c = b
    · have hra : r = a := by
        by_contra hne
        have hdc_eq : dc = b := by simp only [dc, hcb]; omega
        exact hA ⟨hne, Or.inl (by omega)⟩
      have hdr_eq : dr = a := by simp only [dr, hra]; omega
      have hdc_eq : dc = b := by simp only [dc, hcb]; omega
      have hp0 : p = 0 := by omega
      have hab2 : a + 2 ≤ b := by
        have : (a + b) % 2 = 0 := by simp only [p, hra, hcb] at hp0; omega
        omega
      refine ⟨c - 1, by omega, by omega, Or.inl (by omega), ?_⟩
      rw [hcur, hMin_even_eq]
      have hdc' : min ((c - 1 : ℕ) : ℤ) (2 * (b : ℤ) - ((c - 1 : ℕ) : ℤ)) = (b : ℤ) - 1 := by omega
      have hp' : (((r + (c - 1)) % 2 : ℕ) : ℤ) = 1 - p := by simp only [p]; omega
      rw [hdc', hp']
      change max (-2 * dr - (1 - p)) (-2 * ((b : ℤ) - 1) + (1 - p)) < max (-2 * dr - p) (-2 * dc + p)
      omega
    · have hmax_branch : (dc < dr ∨ (dc = dr ∧ p = 0)) ∨ (r = a ∧ dr = a) := by
        by_cases hra : r = a
        · right; exact ⟨hra, by simp only [dr, hra]; omega⟩
        · left; rcases hp_rng with hp0 | hp1 <;> omega
      by_cases hlt : c < b
      · refine ⟨c + 1, by omega, by omega, Or.inr rfl, ?_⟩
        rw [hcur, hMin_even_eq]
        have hdc' : min ((c + 1 : ℕ) : ℤ) (2 * (b : ℤ) - ((c + 1 : ℕ) : ℤ)) = dc + 1 := by
          simp only [dc]; omega
        have hp' : (((r + (c + 1)) % 2 : ℕ) : ℤ) = 1 - p := by simp only [p]; omega
        rw [hdc', hp']
        change max (-2 * dr - (1 - p)) (-2 * (dc + 1) + (1 - p)) < max (-2 * dr - p) (-2 * dc + p)
        omega
      · refine ⟨c - 1, by omega, by omega, Or.inl (by omega), ?_⟩
        rw [hcur, hMin_even_eq]
        have hdc' : min ((c - 1 : ℕ) : ℤ) (2 * (b : ℤ) - ((c - 1 : ℕ) : ℤ)) = dc + 1 := by
          simp only [dc]; omega
        have hp' : (((r + (c - 1)) % 2 : ℕ) : ℤ) = 1 - p := by simp only [p]; omega
        rw [hdc', hp']
        change max (-2 * dr - (1 - p)) (-2 * (dc + 1) + (1 - p)) < max (-2 * dr - p) (-2 * dc + p)
        omega

private theorem evenRect_transpose_hMin_drop {a b r c : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hr1 : 1 ≤ r) (hr2 : r < 2 * b) (hc1 : 1 ≤ c) (hc2 : c < 2 * a)
    (hgt : -(2 * (a : ℤ)) < hMin (2 * b) (2 * a) r c) :
    (∃ c' : ℕ, 1 ≤ c' ∧ c' < 2 * a ∧ (c' + 1 = c ∨ c + 1 = c') ∧
      hMin (2 * b) (2 * a) r c' < hMin (2 * b) (2 * a) r c) ∨
    (∃ r' : ℕ, 1 ≤ r' ∧ r' < 2 * b ∧ (r' + 1 = r ∨ r + 1 = r') ∧
      hMin (2 * b) (2 * a) r' c < hMin (2 * b) (2 * a) r c) := by
  set dr : ℤ := min (r : ℤ) (2 * (b : ℤ) - r)
  set dc : ℤ := min (c : ℤ) (2 * (a : ℤ) - c)
  set p : ℤ := (((r + c) % 2 : ℕ) : ℤ)
  have hcur : hMin (2 * b) (2 * a) r c = max (-2 * dr - p) (-2 * dc + p) := hMin_even_eq b a r c
  have hdr_lo : 1 ≤ dr := by simp only [dr]; omega
  have hdr_hi : dr ≤ b := by simp only [dr]; omega
  have hdc_lo : 1 ≤ dc := by simp only [dc]; omega
  have hdc_hi : dc ≤ a := by simp only [dc]; omega
  have hp_rng : p = 0 ∨ p = 1 := by simp only [p]; omega
  rw [hcur] at hgt
  by_cases hA : c ≠ a ∧ (dc < dr ∨ (dc = dr ∧ p = 0))
  · left
    by_cases hlt : c < a
    · refine ⟨c + 1, by omega, by omega, Or.inr rfl, ?_⟩
      rw [hcur, hMin_even_eq]
      have hdc' : min ((c + 1 : ℕ) : ℤ) (2 * (a : ℤ) - ((c + 1 : ℕ) : ℤ)) = dc + 1 := by
        simp only [dc]; omega
      have hp' : (((r + (c + 1)) % 2 : ℕ) : ℤ) = 1 - p := by simp only [p]; omega
      rw [hdc', hp']
      change max (-2 * dr - (1 - p)) (-2 * (dc + 1) + (1 - p)) < max (-2 * dr - p) (-2 * dc + p)
      omega
    · refine ⟨c - 1, by omega, by omega, Or.inl (by omega), ?_⟩
      rw [hcur, hMin_even_eq]
      have hdc' : min ((c - 1 : ℕ) : ℤ) (2 * (a : ℤ) - ((c - 1 : ℕ) : ℤ)) = dc + 1 := by
        simp only [dc]; omega
      have hp' : (((r + (c - 1)) % 2 : ℕ) : ℤ) = 1 - p := by simp only [p]; omega
      rw [hdc', hp']
      change max (-2 * dr - (1 - p)) (-2 * (dc + 1) + (1 - p)) < max (-2 * dr - p) (-2 * dc + p)
      omega
  · right
    by_cases hrb : r = b
    · have hca : c = a := by
        by_contra hne
        have hdr_eq : dr = b := by simp only [dr, hrb]; omega
        exact hA ⟨hne, Or.inl (by omega)⟩
      have hdr_eq : dr = b := by simp only [dr, hrb]; omega
      have hdc_eq : dc = a := by simp only [dc, hca]; omega
      have hp1 : p = 1 := by omega
      refine ⟨r - 1, by omega, by omega, Or.inl (by omega), ?_⟩
      rw [hcur, hMin_even_eq]
      have hdr' : min ((r - 1 : ℕ) : ℤ) (2 * (b : ℤ) - ((r - 1 : ℕ) : ℤ)) = (b : ℤ) - 1 := by omega
      have hp' : (((r - 1 + c) % 2 : ℕ) : ℤ) = 1 - p := by simp only [p]; omega
      rw [hdr', hp']
      change max (-2 * ((b : ℤ) - 1) - (1 - p)) (-2 * dc + (1 - p)) < max (-2 * dr - p) (-2 * dc + p)
      omega
    · have hmax_branch : (dr < dc ∨ (dr = dc ∧ p = 1)) ∨ (c = a ∧ dc = a) := by
        by_cases hca : c = a
        · right; exact ⟨hca, by simp only [dc, hca]; omega⟩
        · left; rcases hp_rng with hp0 | hp1 <;> omega
      by_cases hlt : r < b
      · refine ⟨r + 1, by omega, by omega, Or.inr rfl, ?_⟩
        rw [hcur, hMin_even_eq]
        have hdr' : min ((r + 1 : ℕ) : ℤ) (2 * (b : ℤ) - ((r + 1 : ℕ) : ℤ)) = dr + 1 := by
          simp only [dr]; omega
        have hp' : (((r + 1 + c) % 2 : ℕ) : ℤ) = 1 - p := by simp only [p]; omega
        rw [hdr', hp']
        change max (-2 * (dr + 1) - (1 - p)) (-2 * dc + (1 - p)) < max (-2 * dr - p) (-2 * dc + p)
        omega
      · refine ⟨r - 1, by omega, by omega, Or.inl (by omega), ?_⟩
        rw [hcur, hMin_even_eq]
        have hdr' : min ((r - 1 : ℕ) : ℤ) (2 * (b : ℤ) - ((r - 1 : ℕ) : ℤ)) = dr + 1 := by
          simp only [dr]; omega
        have hp' : (((r - 1 + c) % 2 : ℕ) : ℤ) = 1 - p := by simp only [p]; omega
        rw [hdr', hp']
        change max (-2 * (dr + 1) - (1 - p)) (-2 * dc + (1 - p)) < max (-2 * dr - p) (-2 * dc + p)
        omega

/-- Exact coordinate classification of `min(P_{2a, 2b})` for `2 ≤ a < b`. -/
theorem evenRect_isPosetMin_iff {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (u : DominoPoset (2 * a) (2 * b)) :
    IsPosetMin u ↔
      u.layer = 0 ∧ u.i + 1 = a ∧ (u.i + 1 + (u.j + 1)) % 2 = 1 ∧
        a + 1 ≤ u.j + 1 ∧ u.j + 1 + a + 1 ≤ 2 * b := by
  have hm : 3 ≤ 2 * a := by omega
  have hn : 3 ≤ 2 * b := by omega
  have hev : Even ((2 * a) * (2 * b)) := ⟨2 * a * b, by ring⟩
  have hu_hi := u.hi
  have hu_hj := u.hj
  constructor
  · intro hmin
    have hl0 : u.layer = 0 := by
      by_contra hne
      have hzu : DominoPoset.mkLayer0 hm hn hev u.i u.j u.hi u.hj < u := by
        refine DominoPoset.lt_of_le_of_heightLevel_lt ?_ ?_
        · rw [DominoPoset.le_def]; simp only [DominoPoset.mkLayer0, dTh, DominoPoset.heightLevel]; omega
        · simp only [DominoPoset.mkLayer0, DominoPoset.heightLevel]; omega
      exact hmin _ hzu
    have hlow : -(2 * (a : ℤ)) - 1 ≤ hMin (2 * a) (2 * b) (u.i + 1) (u.j + 1) := by
      rw [hMin_even_eq]; omega
    have hval : hMin (2 * a) (2 * b) (u.i + 1) (u.j + 1) = -(2 * (a : ℤ)) - 1 := by
      by_contra hne
      have hgt : -(2 * (a : ℤ)) - 1 < hMin (2 * a) (2 * b) (u.i + 1) (u.j + 1) :=
        lt_of_le_of_ne hlow (Ne.symm hne)
      have hu_eq : u = DominoPoset.mkLayer0 hm hn hev u.i u.j u.hi u.hj := by
        ext <;> simp [DominoPoset.mkLayer0, hl0]
      rw [hu_eq] at hmin
      rcases evenRect_hMin_drop ha hab (by omega) hu_hi (by omega) hu_hj hgt with
          ⟨r', hr1, hr2, hradj, hdrop⟩ | ⟨c', hc1, hc2, hcadj, hdrop⟩
      · have hri' : (r' - 1) + 1 < 2 * a := by omega
        have hdrop' : hMin (2 * a) (2 * b) ((r' - 1) + 1) (u.j + 1) <
            hMin (2 * a) (2 * b) (u.i + 1) (u.j + 1) := by rwa [Nat.sub_add_cancel hr1]
        exact hmin _ (adj_layer0_lt_of_hMin_lt' hm hn hev hri' u.hj u.hi u.hj
          (Or.inr ⟨rfl, by omega⟩) hdrop')
      · have hcj' : (c' - 1) + 1 < 2 * b := by omega
        have hdrop' : hMin (2 * a) (2 * b) (u.i + 1) ((c' - 1) + 1) <
            hMin (2 * a) (2 * b) (u.i + 1) (u.j + 1) := by rwa [Nat.sub_add_cancel hc1]
        exact hmin _ (adj_layer0_lt_of_hMin_lt' hm hn hev u.hi hcj' u.hi u.hj
          (Or.inl ⟨rfl, by omega⟩) hdrop')
    rw [hMin_even_eq] at hval
    refine ⟨hl0, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hl0, hru, hp, hlo, hhi⟩ z hzu
    have hHu : u.heightLevel = -(2 * (a : ℤ)) - 1 := by
      simp only [DominoPoset.heightLevel, hl0, hMin_even_eq]; omega
    have hHz : -(2 * (a : ℤ)) - 1 ≤ z.heightLevel := by
      simp only [DominoPoset.heightLevel, hMin_even_eq]; omega
    exact hzu.ne (domino_eq_of_le_of_heightLevel_ge hzu.le (by omega))

/-- Exact coordinate classification of `min(P_{2b, 2a})` for `2 ≤ a < b`. -/
theorem evenRect_transpose_isPosetMin_iff {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (u : DominoPoset (2 * b) (2 * a)) :
    IsPosetMin u ↔
      u.layer = 0 ∧ u.j + 1 = a ∧ (u.i + 1 + (u.j + 1)) % 2 = 0 ∧
        a ≤ u.i + 1 ∧ u.i + 1 + a ≤ 2 * b := by
  have hm : 3 ≤ 2 * b := by omega
  have hn : 3 ≤ 2 * a := by omega
  have hev : Even ((2 * b) * (2 * a)) := ⟨2 * b * a, by ring⟩
  have hu_hi := u.hi
  have hu_hj := u.hj
  constructor
  · intro hmin
    have hl0 : u.layer = 0 := by
      by_contra hne
      have hzu : DominoPoset.mkLayer0 hm hn hev u.i u.j u.hi u.hj < u := by
        refine DominoPoset.lt_of_le_of_heightLevel_lt ?_ ?_
        · rw [DominoPoset.le_def]; simp only [DominoPoset.mkLayer0, dTh, DominoPoset.heightLevel]; omega
        · simp only [DominoPoset.mkLayer0, DominoPoset.heightLevel]; omega
      exact hmin _ hzu
    have hlow : -(2 * (a : ℤ)) ≤ hMin (2 * b) (2 * a) (u.i + 1) (u.j + 1) := by
      rw [hMin_even_eq]; omega
    have hval : hMin (2 * b) (2 * a) (u.i + 1) (u.j + 1) = -(2 * (a : ℤ)) := by
      by_contra hne
      have hgt : -(2 * (a : ℤ)) < hMin (2 * b) (2 * a) (u.i + 1) (u.j + 1) :=
        lt_of_le_of_ne hlow (Ne.symm hne)
      have hu_eq : u = DominoPoset.mkLayer0 hm hn hev u.i u.j u.hi u.hj := by
        ext <;> simp [DominoPoset.mkLayer0, hl0]
      rw [hu_eq] at hmin
      rcases evenRect_transpose_hMin_drop ha hab (by omega) hu_hi (by omega) hu_hj hgt with
          ⟨c', hc1, hc2, hcadj, hdrop⟩ | ⟨r', hr1, hr2, hradj, hdrop⟩
      · have hcj' : (c' - 1) + 1 < 2 * a := by omega
        have hdrop' : hMin (2 * b) (2 * a) (u.i + 1) ((c' - 1) + 1) <
            hMin (2 * b) (2 * a) (u.i + 1) (u.j + 1) := by rwa [Nat.sub_add_cancel hc1]
        exact hmin _ (adj_layer0_lt_of_hMin_lt' hm hn hev u.hi hcj' u.hi u.hj
          (Or.inl ⟨rfl, by omega⟩) hdrop')
      · have hri' : (r' - 1) + 1 < 2 * b := by omega
        have hdrop' : hMin (2 * b) (2 * a) ((r' - 1) + 1) (u.j + 1) <
            hMin (2 * b) (2 * a) (u.i + 1) (u.j + 1) := by rwa [Nat.sub_add_cancel hr1]
        exact hmin _ (adj_layer0_lt_of_hMin_lt' hm hn hev hri' u.hj u.hi u.hj
          (Or.inr ⟨rfl, by omega⟩) hdrop')
    rw [hMin_even_eq] at hval
    refine ⟨hl0, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hl0, hcu, hp, hlo, hhi⟩ z hzu
    have hHu : u.heightLevel = -(2 * (a : ℤ)) := by
      simp only [DominoPoset.heightLevel, hl0, hMin_even_eq]; omega
    have hHz : -(2 * (a : ℤ)) ≤ z.heightLevel := by
      simp only [DominoPoset.heightLevel, hMin_even_eq]; omega
    exact hzu.ne (domino_eq_of_le_of_heightLevel_ge hzu.le (by omega))

/-- In any finite poset `P`, rank-1 order ideals biject with minimal elements of `P`. -/
theorem rank1_card_eq_min_card {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] [DecidablePred (@IsPosetMin P _)] :
    (Finset.univ.filter (fun I : OrderIdeal P => I.card = 1)).card =
      (Finset.univ.filter (fun u : P => IsPosetMin u)).card := by
  symm
  refine Finset.card_bij
    (fun u hu =>
      ({ carrier := {u}
         isLower := fun x y hy hxy => by
           rw [mem_singleton] at hy ⊢
           subst hy
           rcases eq_or_lt_of_le hxy with rfl | hlt
           · rfl
           · exact absurd hlt ((mem_filter.mp hu).2 x) } : OrderIdeal P))
    ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _, Finset.card_singleton u⟩
  · intro u₁ _ u₂ _ heq
    have hc : ({u₁} : Finset P) = {u₂} := congrArg OrderIdeal.carrier heq
    exact Finset.singleton_injective hc
  · intro I hI
    have hcard : I.carrier.card = 1 := (mem_filter.mp hI).2
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard
    have hmin : IsPosetMin u := by
      intro z hzu
      have hzI : z ∈ I.carrier := I.isLower (hu_eq ▸ mem_singleton_self u) hzu.le
      rw [hu_eq, mem_singleton] at hzI
      exact hzu.ne hzI
    refine ⟨u, mem_filter.mpr ⟨mem_univ u, hmin⟩, OrderIdeal.ext hu_eq.symm⟩

theorem card_dominoPoset_ge_two {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    2 ≤ Fintype.card (DominoPoset m n) := by
  let x0 : DominoPoset m n := DominoPoset.mkLayer0 hm hn hev 0 0 (by omega) (by omega)
  let x1 : DominoPoset m n := DominoPoset.mkLayer0 hm hn hev 0 1 (by omega) (by omega)
  have hne : x0 ≠ x1 := fun h => by
    have hj := congrArg DominoPoset.j h
    simp [x0, x1, DominoPoset.mkLayer0] at hj
  have hsub : ({x0, x1} : Finset (DominoPoset m n)) ⊆ Finset.univ := subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, Finset.card_univ] at hcard
  exact hcard

/-- Exact rank-1 and rank-`(N - 1)` cardinalities of `L(2a, 2b)` for all `2 ≤ a < b`:
`d_1 = b - a` and `d_{N-1} = b - a + 1`. -/
theorem evenRect_rank1_asymmetry {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    (Finset.univ.filter (fun I : OrderIdeal (DominoPoset (2 * a) (2 * b)) => I.card = 1)).card =
      b - a ∧
    (Finset.univ.filter (fun I : OrderIdeal (DominoPoset (2 * a) (2 * b)) =>
      I.card = Fintype.card (DominoPoset (2 * a) (2 * b)) - 1)).card = b - a + 1 := by
  have hm : 3 ≤ 2 * a := by omega
  have hn : 3 ≤ 2 * b := by omega
  have hev : Even ((2 * a) * (2 * b)) := ⟨2 * a * b, by ring⟩
  have hev' : Even ((2 * b) * (2 * a)) := ⟨2 * b * a, by ring⟩
  have : DecidablePred (@IsPosetMin (DominoPoset (2 * a) (2 * b)) _) := fun u =>
    decidable_of_iff (∀ z : DominoPoset (2 * a) (2 * b), ¬ z < u) Iff.rfl
  have : DecidablePred (@IsPosetMin (DominoPoset (2 * b) (2 * a)) _) := fun u =>
    decidable_of_iff (∀ z : DominoPoset (2 * b) (2 * a), ¬ z < u) Iff.rfl
  have hd1 : (Finset.univ.filter
      (fun I : OrderIdeal (DominoPoset (2 * a) (2 * b)) => I.card = 1)).card = b - a := by
    rw [rank1_card_eq_min_card]
    symm
    rw [← Finset.card_range (b - a)]
    refine Finset.card_bij
      (fun t ht => DominoPoset.mkLayer0 hm hn hev (a - 1) (a + 2 * t)
        (by omega) (by have := Finset.mem_range.mp ht; omega))
      ?_ ?_ ?_
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      refine mem_filter.mpr ⟨mem_univ _, (evenRect_isPosetMin_iff ha hab _).mpr ?_⟩
      simp only [DominoPoset.mkLayer0]
      refine ⟨trivial, by omega, by omega, by omega, by omega⟩
    · intro t₁ _ t₂ _ heq
      have hj := congrArg DominoPoset.j heq
      simp only [DominoPoset.mkLayer0] at hj
      omega
    · intro u hu
      obtain ⟨hl0, hru, hp, hlo, hhi⟩ := (evenRect_isPosetMin_iff ha hab u).mp (mem_filter.mp hu).2
      refine ⟨(u.j - a) / 2, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      · simp only [DominoPoset.mkLayer0]; omega
      · simp only [DominoPoset.mkLayer0]; omega
      · simp only [DominoPoset.mkLayer0]; exact hl0.symm
  have hd1_tr : (Finset.univ.filter
      (fun I : OrderIdeal (DominoPoset (2 * b) (2 * a)) => I.card = 1)).card = b - a + 1 := by
    rw [rank1_card_eq_min_card]
    symm
    rw [← Finset.card_range (b - a + 1)]
    refine Finset.card_bij
      (fun t ht => DominoPoset.mkLayer0 hn hm hev' (a - 1 + 2 * t) (a - 1)
        (by have := Finset.mem_range.mp ht; omega) (by omega))
      ?_ ?_ ?_
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      refine mem_filter.mpr ⟨mem_univ _, (evenRect_transpose_isPosetMin_iff ha hab _).mpr ?_⟩
      simp only [DominoPoset.mkLayer0]
      refine ⟨trivial, by omega, by omega, by omega, by omega⟩
    · intro t₁ _ t₂ _ heq
      have hi := congrArg DominoPoset.i heq
      simp only [DominoPoset.mkLayer0] at hi
      omega
    · intro u hu
      obtain ⟨hl0, hcu, hp, hlo, hhi⟩ :=
        (evenRect_transpose_isPosetMin_iff ha hab u).mp (mem_filter.mp hu).2
      refine ⟨(u.i - (a - 1)) / 2, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      · simp only [DominoPoset.mkLayer0]; omega
      · simp only [DominoPoset.mkLayer0]; omega
      · simp only [DominoPoset.mkLayer0]; exact hl0.symm
  have hN2 : 2 ≤ Fintype.card (DominoPoset (2 * a) (2 * b)) :=
    card_dominoPoset_ge_two hm hn hev
  have hdN1 : (Finset.univ.filter (fun I : OrderIdeal (DominoPoset (2 * a) (2 * b)) =>
      I.card = Fintype.card (DominoPoset (2 * a) (2 * b)) - 1)).card =
      (Finset.univ.filter
        (fun I : OrderIdeal (DominoPoset (2 * b) (2 * a)) => I.card = 1)).card := by
    refine Finset.card_bij (fun I _ => transposeIdeal hm hn hev I) ?_ ?_ ?_
    · intro I hI
      have hcard := (mem_filter.mp hI).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [transposeIdeal_card, hcard]
      omega
    · intro I₁ _ I₂ _ heq
      have h := congrArg (transposeIdeal hn hm hev') heq
      simpa [transposeIdeal_involutive] using h
    · intro J hJ
      have hcard := (mem_filter.mp hJ).2
      refine ⟨transposeIdeal hn hm hev' J, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        transposeIdeal_involutive hn hm hev' J⟩
      rw [transposeIdeal_card, hcard]
      have hcard_eq : Fintype.card (DominoPoset (2 * b) (2 * a)) =
          Fintype.card (DominoPoset (2 * a) (2 * b)) :=
        Fintype.card_congr (transposePosetIso hn hm hev').toEquiv
      rw [hcard_eq]
  exact ⟨hd1, hdN1.trans hd1_tr⟩

/-! ### 1.3 Characteristic-Zero `sl_2` Representation Bound `d_{N-1} ≤ d_1` and No-Go -/

private theorem mulVec_add' {α R : Type*} [Fintype α] [CommRing R]
    (A : Matrix α α R) (v w : α → R) :
    A.mulVec (v + w) = A.mulVec v + A.mulVec w := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem mulVec_sub' {α R : Type*} [Fintype α] [CommRing R]
    (A : Matrix α α R) (v w : α → R) :
    A.mulVec (v - w) = A.mulVec v - A.mulVec w := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem mulVec_smul' {α R : Type*} [Fintype α] [CommRing R]
    (A : Matrix α α R) (c : R) (v : α → R) :
    A.mulVec (c • v) = c • A.mulVec v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem sub_mulVec' {α R : Type*} [Fintype α] [CommRing R]
    (A B : Matrix α α R) (v : α → R) :
    (A - B).mulVec v = A.mulVec v - B.mulVec v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- Over any characteristic-zero field `K`, any matrices `E, F` on `OrderIdeal P` (`|P| ≥ 2`)
solving `[E, F] = H`, `[H, E] = 2E`, `[H, F] = -2F` force `d_{N-1} ≤ d_1` via injectivity of
`F^{N-2} : V_{N-1} → V_1`. -/
theorem sl2_triple_levelNSub1_le_level1 {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    {K : Type*} [Field K] [CharZero K]
    (hN : 2 ≤ Fintype.card P)
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) K}
    (hEF : E * F - F * E = cartanH P K)
    (hHE : cartanH P K * E - E * cartanH P K = (2 : K) • E)
    (hHF : cartanH P K * F - F * cartanH P K = (-2 : K) • F) :
    (Finset.univ.filter (fun I : OrderIdeal P => I.card = Fintype.card P - 1)).card ≤
      (Finset.univ.filter (fun I : OrderIdeal P => I.card = 1)).card := by
  set N := Fintype.card P with hN_def
  have hE_deg : ∀ I J : OrderIdeal P, E I J ≠ 0 → I.card = J.card + 1 := by
    intro I J hne
    have hij := congrFun (congrFun hHE I) J
    simp only [Matrix.sub_apply, Matrix.mul_apply, cartanH, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply,
      smul_eq_mul] at hij
    have hfac : (2 : K) * ((I.card : K) - ((J.card + 1 : ℕ) : K)) * E I J = 0 := by
      push_cast
      linear_combination hij
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hsub0 : (I.card : K) - ((J.card + 1 : ℕ) : K) = 0 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left h2ne
      · exact absurd h2 hne
    exact Nat.cast_inj.mp (sub_eq_zero.mp hsub0)
  have hF_deg : ∀ I J : OrderIdeal P, F I J ≠ 0 → I.card + 1 = J.card := by
    intro I J hne
    have hij := congrFun (congrFun hHF I) J
    simp only [Matrix.sub_apply, Matrix.mul_apply, cartanH, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply,
      smul_eq_mul] at hij
    have hfac : (2 : K) * (((I.card + 1 : ℕ) : K) - (J.card : K)) * F I J = 0 := by
      push_cast
      linear_combination hij
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hsub0 : ((I.card + 1 : ℕ) : K) - (J.card : K) = 0 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left h2ne
      · exact absurd h2 hne
    exact Nat.cast_inj.mp (sub_eq_zero.mp hsub0)
  let IsRk (r : ℕ) (v : OrderIdeal P → K) : Prop := ∀ I, I.card ≠ r → v I = 0
  have hE_rk : ∀ {r : ℕ} {v : OrderIdeal P → K}, IsRk r v → IsRk (r + 1) (E.mulVec v) := by
    intro r v hv I hI
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hJ : J.card = r
    · have hE0 : E I J = 0 := by
        by_contra hne; exact hI ((hE_deg I J hne).trans (by omega))
      simp [hE0]
    · simp [hv J hJ]
  have hE_top : ∀ {v : OrderIdeal P → K}, IsRk N v → E.mulVec v = 0 := by
    intro v hv
    funext I
    have hle : I.card ≤ N := (Finset.card_le_card (subset_univ I.carrier)).trans_eq Finset.card_univ
    exact hE_rk hv I (by omega)
  have hF_rk : ∀ {r : ℕ} {v : OrderIdeal P → K}, 1 ≤ r → IsRk r v → IsRk (r - 1) (F.mulVec v) := by
    intro r v hr hv I hI
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hJ : J.card = r
    · have hF0 : F I J = 0 := by
        by_contra hne
        have := hF_deg I J hne
        omega
      simp [hF0]
    · simp [hv J hJ]
  have hF_pow_rk : ∀ (k : ℕ) {r : ℕ} {v : OrderIdeal P → K},
      k ≤ r → IsRk r v → IsRk (r - k) ((F ^ k).mulVec v) := by
    intro k
    induction k with
    | zero => intro r v _ hv; simpa [Matrix.one_mulVec] using hv
    | succ k ih =>
      intro r v hkr hv
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have h1 := hF_rk (by omega) (ih (by omega) hv)
      have hsub : r - k - 1 = r - (k + 1) := by omega
      rwa [hsub] at h1
  have hH_rk : ∀ {r : ℕ} {v : OrderIdeal P → K},
      IsRk r v → (cartanH P K).mulVec v = (2 * (r : K) - (N : K)) • v := by
    intro r v hv
    funext I
    simp only [Matrix.mulVec, dotProduct, cartanH, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    by_cases hI : I.card = r
    · rw [hI, ← hN_def]
    · simp [hv I hI]
  have hEF_vec : ∀ v : OrderIdeal P → K,
      E.mulVec (F.mulVec v) = F.mulVec (E.mulVec v) + (cartanH P K).mulVec v := by
    intro v
    have h := congrArg (fun M => M.mulVec v) hEF
    rw [sub_mulVec', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    exact eq_add_of_sub_eq' h
  have hE_Fpow : ∀ (k : ℕ) {r : ℕ} {z : OrderIdeal P → K},
      k ≤ r → IsRk r z → E.mulVec z = 0 →
      E.mulVec ((F ^ (k + 1)).mulVec z) =
        (((k + 1 : ℕ) : K) * (2 * (r : K) - (N : K) - (k : K))) • ((F ^ k).mulVec z) := by
    intro k
    induction k with
    | zero =>
      intro r z _ hrz hEz
      rw [pow_one, pow_zero, Matrix.one_mulVec, hEF_vec, hEz, Matrix.mulVec_zero, zero_add,
        hH_rk hrz]
      congr 1
      push_cast
      ring
    | succ k ih =>
      intro r z hkr hrz hEz
      rw [pow_succ' F (k + 1), ← Matrix.mulVec_mulVec, hEF_vec, ih (by omega) hrz hEz,
        mulVec_smul', Matrix.mulVec_mulVec, ← pow_succ' F k,
        hH_rk (hF_pow_rk (k + 1) hkr hrz), ← add_smul]
      congr 1
      rw [Nat.cast_sub hkr]
      push_cast
      ring
  have hEF_pow_nonzero : ∀ (d : ℕ) {r : ℕ} {z : OrderIdeal P → K},
      d ≤ r → N + d ≤ 2 * r → IsRk r z → E.mulVec z = 0 →
      ∃ c : K, c ≠ 0 ∧ (E ^ d).mulVec ((F ^ d).mulVec z) = c • z := by
    intro d
    induction d with
    | zero =>
      intro r z _ _ _ _
      exact ⟨1, one_ne_zero, by simp [Matrix.one_mulVec]⟩
    | succ d ih =>
      intro r z hdr hNr hrz hEz
      obtain ⟨c, hc, hcd⟩ := ih (by omega) (by omega) hrz hEz
      let α : K := ((d + 1 : ℕ) : K) * (2 * (r : K) - (N : K) - (d : K))
      have hα : α ≠ 0 := by
        apply mul_ne_zero
        · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        · have hsub_eq : 2 * (r : K) - (N : K) - (d : K) = ((2 * r - N - d : ℕ) : K) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
          rw [hsub_eq]
          exact Nat.cast_ne_zero.mpr (by omega)
      refine ⟨α * c, mul_ne_zero hα hc, ?_⟩
      rw [pow_succ E d, ← Matrix.mulVec_mulVec, hE_Fpow d (by omega) hrz hEz, mulVec_smul', hcd,
        smul_smul]
  have hF_inj_ker : ∀ v : OrderIdeal P → K,
      IsRk (N - 1) v → (F ^ (N - 2)).mulVec v = 0 → v = 0 := by
    intro v hv hFv
    let u := E.mulVec v
    have hu_rk : IsRk N u := by
      have h := hE_rk hv
      have h1 : N - 1 + 1 = N := by omega
      rwa [h1] at h
    have hEu : E.mulVec u = 0 := hE_top hu_rk
    have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let w : OrderIdeal P → K := v - ((N : K)⁻¹) • F.mulVec u
    have hw_rk : IsRk (N - 1) w := by
      intro I hI
      have hFu_rk := hF_rk (by omega) hu_rk
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv I hI, hFu_rk I hI, mul_zero,
        sub_zero]
    have hEw : E.mulVec w = 0 := by
      rw [mulVec_sub', mulVec_smul']
      have hEFu := hE_Fpow 0 (by omega) hu_rk hEu
      simp only [zero_add, pow_one, pow_zero, Matrix.one_mulVec, Nat.cast_zero, sub_zero,
        Nat.cast_one, one_mul] at hEFu
      have h2N : (2 * (N : K) - (N : K)) = (N : K) := by ring
      rw [h2N] at hEFu
      rw [hEFu, smul_smul, inv_mul_cancel₀ hN_ne, one_smul, sub_self]
    obtain ⟨c₂, hc₂, hEq₂⟩ := hEF_pow_nonzero (N - 1) (by omega) (by omega) hu_rk hEu
    obtain ⟨c₁, hc₁, hEq₁⟩ := hEF_pow_nonzero (N - 2) (by omega) (by omega) hw_rk hEw
    have hv_eq : v = w + ((N : K)⁻¹) • F.mulVec u := by
      funext I; simp [w]
    have hFv_split : (F ^ (N - 2)).mulVec w + ((N : K)⁻¹) • ((F ^ (N - 1)).mulVec u) = 0 := by
      have h1 : (F ^ (N - 2)).mulVec (w + ((N : K)⁻¹) • F.mulVec u) = 0 := by
        rw [← hv_eq]; exact hFv
      rw [mulVec_add', mulVec_smul', Matrix.mulVec_mulVec] at h1
      have hN1 : N - 1 = (N - 2) + 1 := by omega
      rw [hN1, pow_succ]
      exact h1
    have hE_apply := congrArg (E ^ (N - 1)).mulVec hFv_split
    rw [mulVec_add', mulVec_smul', Matrix.mulVec_zero, hEq₂] at hE_apply
    have hw_kill : (E ^ (N - 1)).mulVec ((F ^ (N - 2)).mulVec w) = 0 := by
      have hN1 : N - 1 = (N - 2) + 1 := by omega
      rw [hN1, pow_succ', ← Matrix.mulVec_mulVec, hEq₁, mulVec_smul', hEw, smul_zero]
    rw [hw_kill, zero_add, smul_smul] at hE_apply
    have hu0 : u = 0 := (smul_eq_zero.mp hE_apply).resolve_left
      (mul_ne_zero (inv_ne_zero hN_ne) hc₂)
    have hw_eq_v : w = v := by simp [w, hu0, Matrix.mulVec_zero]
    have hFw0 : (F ^ (N - 2)).mulVec w = 0 := by rw [hw_eq_v]; exact hFv
    have hEq₁' := hEq₁
    rw [hFw0, Matrix.mulVec_zero] at hEq₁'
    have hw0 : w = 0 := (smul_eq_zero.mp hEq₁'.symm).resolve_left hc₁
    rw [← hw_eq_v, hw0]
  -- Build the injective linear map `F^{N-2} : (A → K) →ₗ[K] (B → K)`
  let A : Finset (OrderIdeal P) := Finset.univ.filter (fun I => I.card = N - 1)
  let B : Finset (OrderIdeal P) := Finset.univ.filter (fun I => I.card = 1)
  let extA : (A → K) → (OrderIdeal P → K) := fun x I =>
    if h : I ∈ A then x ⟨I, h⟩ else 0
  have hextA_rk : ∀ x : A → K, IsRk (N - 1) (extA x) := by
    intro x I hI
    have hnot : I ∉ A := fun h => hI (mem_filter.mp h).2
    simp [extA, hnot]
  let T : (A → K) →ₗ[K] (B → K) :=
    { toFun := fun x J => (F ^ (N - 2)).mulVec (extA x) J.1
      map_add' := fun x y => by
        funext J
        have hadd : extA (x + y) = extA x + extA y := by
          funext I; simp only [extA, Pi.add_apply]; split_ifs <;> simp
        rw [hadd, mulVec_add']; rfl
      map_smul' := fun c x => by
        funext J
        have hsmul : extA (c • x) = c • extA x := by
          funext I; simp only [extA, Pi.smul_apply]; split_ifs <;> simp
        rw [hsmul, mulVec_smul']; rfl }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hFrk : IsRk 1 ((F ^ (N - 2)).mulVec (extA x)) := by
      have h := hF_pow_rk (N - 2) (by omega) (hextA_rk x)
      have h1 : N - 1 - (N - 2) = 1 := by omega
      rwa [h1] at h
    have hF0 : (F ^ (N - 2)).mulVec (extA x) = 0 := by
      funext J
      by_cases hJ : J.card = 1
      · have hJB : J ∈ B := mem_filter.mpr ⟨mem_univ J, hJ⟩
        exact congrFun hx ⟨J, hJB⟩
      · exact hFrk J hJ
    have hext0 : extA x = 0 := hF_inj_ker (extA x) (hextA_rk x) hF0
    funext ⟨I, hI⟩
    have h := congrFun hext0 I
    simpa [extA, hI] using h
  have hdim := LinearMap.finrank_le_finrank_of_injective hT_inj
  simp only [Module.finrank_pi, Fintype.card_coe] at hdim
  exact hdim

/-- Over every characteristic-zero field `K` and all `2 ≤ a < b`, `L(2a, 2b)` admits no square
matrices `E, F` solving `[E, F] = H`, `[H, E] = 2E`, `[H, F] = -2F` for the fixed centered rank
Cartan `H = cartanH (DominoPoset (2 * a) (2 * b)) K`. -/
theorem evenRect_no_sl2_triple {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    ¬ ∃ E F : Matrix (OrderIdeal (DominoPoset (2 * a) (2 * b)))
        (OrderIdeal (DominoPoset (2 * a) (2 * b))) K,
      E * F - F * E = cartanH (DominoPoset (2 * a) (2 * b)) K ∧
      cartanH (DominoPoset (2 * a) (2 * b)) K * E -
        E * cartanH (DominoPoset (2 * a) (2 * b)) K = (2 : K) • E ∧
      cartanH (DominoPoset (2 * a) (2 * b)) K * F -
        F * cartanH (DominoPoset (2 * a) (2 * b)) K = (-2 : K) • F := by
  rintro ⟨E, F, hEF, hHE, hHF⟩
  have hN : 2 ≤ Fintype.card (DominoPoset (2 * a) (2 * b)) :=
    card_dominoPoset_ge_two (by omega) (by omega) ⟨2 * a * b, by ring⟩
  have hle := sl2_triple_levelNSub1_le_level1 hN hEF hHE hHF
  obtain ⟨hd1, hdN1⟩ := evenRect_rank1_asymmetry ha hab
  omega

end Prop7Part2

/-! ## 2. Proposition 7(1): General `(S)`-Solutions, `B_3` Sharpness, and `Φ` Factorization -/

section Prop7Part1

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- Pure multiplicative square-rule predicate `(S)` on edge weights `π` of `OrderIdeal P`. -/
def IdealSquareRule {R : Type*} [Mul R]
    (π : OrderIdeal P → OrderIdeal P → R) : Prop :=
  ∀ (K : OrderIdeal P) {x y : P} (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
    π K (K.ins x hx) * π K (K.ins y hy) =
      π (K.ins y hy) ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)) *
        π (K.ins x hx) ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy))

/-- Monomial parameterization `Φ(f, r)` on `OrderIdeal P`. -/
def idealPhi {R : Type*} [CommRing R] (f : P → R) (r : P → P → R)
    (I J : OrderIdeal P) : R :=
  if Covers I J then
    ∏ x ∈ J.carrier \ I.carrier,
      (f x * ∏ y ∈ I.carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), r x y)
  else 0

omit [Fintype P] [DecidableRel (· ≤ · : P → P → Prop)] in
private theorem idealSquareRule_cube {R : Type*} [Mul R]
    {π : OrderIdeal P → OrderIdeal P → R} (hsq : IdealSquareRule π)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
    {S : Finset P} (hS : S ⊆ C) {x y : P} (hxC : x ∈ C) (hyC : y ∈ C)
    (hxS : x ∉ S) (hyS : y ∉ S) (hxy : x ≠ y) :
    π (cubeIdeal K₀ C hC S) (cubeIdeal K₀ C hC (insert x S)) *
      π (cubeIdeal K₀ C hC S) (cubeIdeal K₀ C hC (insert y S)) =
    π (cubeIdeal K₀ C hC (insert y S)) (cubeIdeal K₀ C hC (insert y (insert x S))) *
      π (cubeIdeal K₀ C hC (insert x S)) (cubeIdeal K₀ C hC (insert y (insert x S))) := by
  let K := cubeIdeal K₀ C hC S
  have hx := cubeIdeal_addable K₀ hC hS hxC hxS
  have hy := cubeIdeal_addable K₀ hC hS hyC hyS
  have h := hsq K hx hy hxy
  have h1 : K.ins x hx = cubeIdeal K₀ C hC (insert x S) := cubeIdeal_ins_eq K₀ hC hS hxC hxS
  have h2 : K.ins y hy = cubeIdeal K₀ C hC (insert y S) := cubeIdeal_ins_eq K₀ hC hS hyC hyS
  have h3 : (K.ins x hx).ins y (addable_ins_of_ne hx hy hxy) =
      cubeIdeal K₀ C hC (insert y (insert x S)) := by
    apply OrderIdeal.ext
    rw [ins_carrier, ins_carrier, cubeIdeal_carrier_of_subset K₀ hC hS,
      cubeIdeal_carrier_of_subset K₀ hC
        (insert_subset_iff.mpr ⟨hyC, insert_subset_iff.mpr ⟨hxC, hS⟩⟩)]
    ext u
    simp only [mem_insert, mem_union]
    tauto
  rw [h3, h1, h2] at h
  exact h

/-- **General `(S)`-Solution Squared 3-Cube Cross-Ratio (`squareRule_cube3_squared`):**
Over any commutative integral domain `R`, every nonvanishing solution `π` of `(S)` obeys
squared 3-cube cross-ratio constancy (without assuming any `sl_2` matrix lift). -/
theorem squareRule_cube3_squared {R : Type*} [CommRing R] [IsDomain R]
    {π : OrderIdeal P → OrderIdeal P → R} (hsq : IdealSquareRule π)
    (hnz : ∀ I J : OrderIdeal P, Covers I J → π I J ≠ 0)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
    {x y z : P} (hxC : x ∈ C) (hyC : y ∈ C) (hzC : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (π (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
      π (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x})) ^ 2 =
    (π (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
      π (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) ^ 2 := by
  have eq_yx : ({y, x} : Finset P) = {x, y} := by ext w; simp [or_comm]
  have eq_zx : ({z, x} : Finset P) = {x, z} := by ext w; simp [or_comm]
  have eq_zy : ({z, y} : Finset P) = {y, z} := by ext w; simp [or_comm]
  have eq_xzy : ({x, z, y} : Finset P) = {x, y, z} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have eq_yxz : ({y, x, z} : Finset P) = {x, y, z} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have eq_zxy : ({z, x, y} : Finset P) = {x, y, z} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  let I0 := cubeIdeal K₀ C hC ∅
  let Ix := cubeIdeal K₀ C hC {x}
  let Iy := cubeIdeal K₀ C hC {y}
  let Iz := cubeIdeal K₀ C hC {z}
  let Ixy := cubeIdeal K₀ C hC {x, y}
  let Ixz := cubeIdeal K₀ C hC {x, z}
  let Iyz := cubeIdeal K₀ C hC {y, z}
  let Ixyz := cubeIdeal K₀ C hC {x, y, z}
  have h1 : π I0 Ix * π I0 Iy = π Iy Ixy * π Ix Ixy := by
    simpa [I0, Ix, Iy, Ixy, eq_yx] using idealSquareRule_cube hsq K₀ hC (empty_subset C)
      hxC hyC (notMem_empty x) (notMem_empty y) hxy
  have h2 : π I0 Ix * π I0 Iz = π Iz Ixz * π Ix Ixz := by
    simpa [I0, Ix, Iz, Ixz, eq_zx] using idealSquareRule_cube hsq K₀ hC (empty_subset C)
      hxC hzC (notMem_empty x) (notMem_empty z) hxz
  have h3 : π I0 Iy * π I0 Iz = π Iz Iyz * π Iy Iyz := by
    simpa [I0, Iy, Iz, Iyz, eq_zy] using idealSquareRule_cube hsq K₀ hC (empty_subset C)
      hyC hzC (notMem_empty y) (notMem_empty z) hyz
  have h4 : π Ix Ixy * π Ix Ixz = π Ixz Ixyz * π Ixy Ixyz := by
    have h := idealSquareRule_cube hsq K₀ hC (singleton_subset_iff.mpr hxC)
      hyC hzC (by simp [hxy.symm]) (by simp [hxz.symm]) hyz
    simpa [Ix, Ixy, Ixz, Ixyz, eq_yx, eq_zx, eq_zxy, eq_yxz] using h
  have h5 : π Iy Ixy * π Iy Iyz = π Iyz Ixyz * π Ixy Ixyz := by
    have h := idealSquareRule_cube hsq K₀ hC (singleton_subset_iff.mpr hyC)
      hxC hzC (by simp [hxy]) (by simp [hyz.symm]) hxz
    simpa [Iy, Ixy, Iyz, Ixyz, eq_zy, eq_zxy, eq_xzy] using h
  have h6 : π Iz Ixz * π Iz Iyz = π Iyz Ixyz * π Ixz Ixyz := by
    have h := idealSquareRule_cube hsq K₀ hC (singleton_subset_iff.mpr hzC)
      hxC hyC (by simp [hxz]) (by simp [hyz]) hxy
    simpa [Iz, Ixz, Iyz, Ixyz, eq_yxz] using h
  have hfac_ne :
      π I0 Iy * π I0 Iz * π Ix Ixy * π Ix Ixz *
        π Iy Iyz * π Iz Iyz * π Ixy Ixyz * π Ixz Ixyz ≠ 0 := by
    have c0y : Covers I0 Iy := by
      simpa [I0, Iy] using cubeIdeal_covers K₀ hC (empty_subset C) hyC (notMem_empty y)
    have c0z : Covers I0 Iz := by
      simpa [I0, Iz] using cubeIdeal_covers K₀ hC (empty_subset C) hzC (notMem_empty z)
    have cxxy : Covers Ix Ixy := by
      simpa [Ix, Ixy, eq_yx] using
        cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hxC) hyC (by simp [hxy.symm])
    have cxxz : Covers Ix Ixz := by
      simpa [Ix, Ixz, eq_zx] using
        cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hxC) hzC (by simp [hxz.symm])
    have cyyz : Covers Iy Iyz := by
      simpa [Iy, Iyz, eq_zy] using
        cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hyC) hzC (by simp [hyz.symm])
    have czyz : Covers Iz Iyz := by
      simpa [Iz, Iyz] using
        cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hzC) hyC (by simp [hyz])
    have cxyxyz : Covers Ixy Ixyz := by
      have hsub : ({x, y} : Finset P) ⊆ C := by
        intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
      simpa [Ixy, Ixyz, eq_zxy] using
        cubeIdeal_covers K₀ hC hsub hzC (by simp [hxz.symm, hyz.symm])
    have cxzxyz : Covers Ixz Ixyz := by
      have hsub : ({x, z} : Finset P) ⊆ C := by
        intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
      simpa [Ixz, Ixyz, eq_yxz] using
        cubeIdeal_covers K₀ hC hsub hyC (by simp [hxy.symm, hyz])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (hnz _ _ c0y) (hnz _ _ c0z)) (hnz _ _ cxxy))
        (hnz _ _ cxxz)) (hnz _ _ cyyz)) (hnz _ _ czyz)) (hnz _ _ cxyxyz)) (hnz _ _ cxzxyz)
  have hprod :
      (π Iyz Ixyz * π I0 Ix) ^ 2 *
        (π I0 Iy * π I0 Iz * π Ix Ixy * π Ix Ixz *
          π Iy Iyz * π Iz Iyz * π Ixy Ixyz * π Ixz Ixyz) =
      (π Iy Ixy * π Iz Ixz) ^ 2 *
        (π I0 Iy * π I0 Iz * π Ix Ixy * π Ix Ixz *
          π Iy Iyz * π Iz Iyz * π Ixy Ixyz * π Ixz Ixyz) := by
    calc
      (π Iyz Ixyz * π I0 Ix) ^ 2 *
          (π I0 Iy * π I0 Iz * π Ix Ixy * π Ix Ixz *
            π Iy Iyz * π Iz Iyz * π Ixy Ixyz * π Ixz Ixyz)
        = (π I0 Ix * π I0 Iy) * (π I0 Ix * π I0 Iz) *
          (π Iyz Ixyz * π Ixy Ixyz) * (π Iyz Ixyz * π Ixz Ixyz) *
          (π Ix Ixy * π Ix Ixz) * (π Iz Iyz * π Iy Iyz) := by ring
      _ = (π Iy Ixy * π Ix Ixy) * (π Iz Ixz * π Ix Ixz) *
          (π Iy Ixy * π Iy Iyz) * (π Iz Ixz * π Iz Iyz) *
          (π Ixz Ixyz * π Ixy Ixyz) * (π I0 Iy * π I0 Iz) := by
            rw [h1, h2, ← h5, ← h6, h4, ← h3]
      _ = (π Iy Ixy * π Iz Ixz) ^ 2 *
          (π I0 Iy * π I0 Iz * π Ix Ixy * π Ix Ixz *
            π Iy Iyz * π Iz Iyz * π Ixy Ixyz * π Ixz Ixyz) := by ring
  exact mul_right_cancel₀ hfac_ne hprod

/-- **Universal Unsquared 3-Cube Identity for Full-Support `sl_2` Lifts
(`coverSl2_cube3_cross_ratio_domain`):**
Over ANY commutative integral domain `R` (no positivity or order needed), the 6 off-diagonal
diamond commutator equations on a 3-cube force unsquared 3-cube cross-ratio invariance
whenever cover edge products are nonzero. -/
theorem coverSl2_cube3_cross_ratio_domain {R : Type*} [CommRing R] [IsDomain R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (hnz : ∀ I J : OrderIdeal P, Covers I J → edgeProd E F I J ≠ 0)
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
    {x y z : P} (hxC : x ∈ C) (hyC : y ∈ C) (hzC : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    edgeProd E F (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
      edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) =
    edgeProd E F (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
      edgeProd E F (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z}) := by
  have eq_yx : ({y, x} : Finset P) = {x, y} := by ext w; simp [or_comm]
  have eq_zx : ({z, x} : Finset P) = {x, z} := by ext w; simp [or_comm]
  have eq_zy : ({z, y} : Finset P) = {y, z} := by ext w; simp [or_comm]
  have eq_xzy : ({x, z, y} : Finset P) = {x, y, z} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have eq_yxz : ({y, x, z} : Finset P) = {x, y, z} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have eq_zxy : ({z, x, y} : Finset P) = {x, y, z} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have hoff : ∀ {S : Finset P} (hS : S ⊆ C) {a b : P} (haC : a ∈ C) (hbC : b ∈ C)
      (haS : a ∉ S) (hbS : b ∉ S) (hab : a ≠ b),
      E (cubeIdeal K₀ C hC (insert a S)) (cubeIdeal K₀ C hC S) *
        F (cubeIdeal K₀ C hC S) (cubeIdeal K₀ C hC (insert b S)) =
      F (cubeIdeal K₀ C hC (insert a S)) (cubeIdeal K₀ C hC (insert b (insert a S))) *
        E (cubeIdeal K₀ C hC (insert b (insert a S))) (cubeIdeal K₀ C hC (insert b S)) := by
    intro S hS a b haC hbC haS hbS hab
    let K := cubeIdeal K₀ C hC S
    have ha := cubeIdeal_addable K₀ hC hS haC haS
    have hb := cubeIdeal_addable K₀ hC hS hbC hbS
    have h := coverSl2_offdiag_diamond htriple K ha hb hab
    have h1 := cubeIdeal_ins_eq K₀ hC hS haC haS
    have h2 := cubeIdeal_ins_eq K₀ hC hS hbC hbS
    have h3 : (K.ins a ha).ins b (addable_ins_of_ne ha hb hab) =
        cubeIdeal K₀ C hC (insert b (insert a S)) := by
      apply OrderIdeal.ext
      rw [ins_carrier, ins_carrier, cubeIdeal_carrier_of_subset K₀ hC hS,
        cubeIdeal_carrier_of_subset K₀ hC
          (insert_subset_iff.mpr ⟨hbC, insert_subset_iff.mpr ⟨haC, hS⟩⟩)]
      ext u
      simp only [mem_insert, mem_union]
      tauto
    dsimp only at h
    rw [h3, h1, h2] at h
    exact h
  let I0 := cubeIdeal K₀ C hC ∅
  let Ix := cubeIdeal K₀ C hC {x}
  let Iy := cubeIdeal K₀ C hC {y}
  let Iz := cubeIdeal K₀ C hC {z}
  let Ixy := cubeIdeal K₀ C hC {x, y}
  let Ixz := cubeIdeal K₀ C hC {x, z}
  let Iyz := cubeIdeal K₀ C hC {y, z}
  let Ixyz := cubeIdeal K₀ C hC {x, y, z}
  have h1 : E Iy I0 * F I0 Ix = F Iy Ixy * E Ixy Ix := by
    simpa [I0, Ix, Iy, Ixy] using hoff (empty_subset C) hyC hxC (notMem_empty y) (notMem_empty x)
      hxy.symm
  have h2 : E Ix I0 * F I0 Iz = F Ix Ixz * E Ixz Iz := by
    simpa [I0, Ix, Iz, Ixz, eq_zx] using hoff (empty_subset C) hxC hzC (notMem_empty x)
      (notMem_empty z) hxz
  have h3 : E Iy I0 * F I0 Iz = F Iy Iyz * E Iyz Iz := by
    simpa [I0, Iy, Iz, Iyz, eq_zy] using hoff (empty_subset C) hyC hzC (notMem_empty y)
      (notMem_empty z) hyz
  have h4 : E Ixy Ix * F Ix Ixz = F Ixy Ixyz * E Ixyz Ixz := by
    have h := hoff (singleton_subset_iff.mpr hxC) hyC hzC (by simp [hxy.symm]) (by simp [hxz.symm])
      hyz
    simpa [Ix, Ixy, Ixz, Ixyz, eq_yx, eq_zx, eq_zxy, eq_yxz] using h
  have h5 : E Ixy Iy * F Iy Iyz = F Ixy Ixyz * E Ixyz Iyz := by
    have h := hoff (singleton_subset_iff.mpr hyC) hxC hzC (by simp [hxy]) (by simp [hyz.symm]) hxz
    simpa [Iy, Ixy, Iyz, Ixyz, eq_zy, eq_zxy, eq_xzy] using h
  have h6 : E Iyz Iz * F Iz Ixz = F Iyz Ixyz * E Ixyz Ixz := by
    have h := hoff (singleton_subset_iff.mpr hzC) hyC hxC (by simp [hyz]) (by simp [hxz]) hxy.symm
    simpa [Iz, Ixz, Iyz, Ixyz] using h
  have c0y : Covers I0 Iy := by
    simpa [I0, Iy] using cubeIdeal_covers K₀ hC (empty_subset C) hyC (notMem_empty y)
  have c0z : Covers I0 Iz := by
    simpa [I0, Iz] using cubeIdeal_covers K₀ hC (empty_subset C) hzC (notMem_empty z)
  have cxxy : Covers Ix Ixy := by
    simpa [Ix, Ixy, eq_yx] using
      cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hxC) hyC (by simp [hxy.symm])
  have cxxz : Covers Ix Ixz := by
    simpa [Ix, Ixz, eq_zx] using
      cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hxC) hzC (by simp [hxz.symm])
  have cyyz : Covers Iy Iyz := by
    simpa [Iy, Iyz, eq_zy] using
      cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hyC) hzC (by simp [hyz.symm])
  have czyz : Covers Iz Iyz := by
    simpa [Iz, Iyz] using
      cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hzC) hyC (by simp [hyz])
  have cxyxyz : Covers Ixy Ixyz := by
    have hsub : ({x, y} : Finset P) ⊆ C := by
      intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
    simpa [Ixy, Ixyz, eq_zxy] using
      cubeIdeal_covers K₀ hC hsub hzC (by simp [hxz.symm, hyz.symm])
  have cxzxyz : Covers Ixz Ixyz := by
    have hsub : ({x, z} : Finset P) ⊆ C := by
      intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
    simpa [Ixz, Ixyz, eq_yxz] using
      cubeIdeal_covers K₀ hC hsub hyC (by simp [hxy.symm, hyz])
  have hM_ne :
      E Iy I0 * E Ixy Ix * E Ixyz Ixz * E Iyz Iz *
        F I0 Iz * F Ix Ixz * F Ixy Ixyz * F Iy Iyz ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (left_ne_zero_of_mul (hnz _ _ c0y))
      (left_ne_zero_of_mul (hnz _ _ cxxy)))
      (left_ne_zero_of_mul (hnz _ _ cxzxyz)))
      (left_ne_zero_of_mul (hnz _ _ czyz)))
      (right_ne_zero_of_mul (hnz _ _ c0z)))
      (right_ne_zero_of_mul (hnz _ _ cxxz)))
      (right_ne_zero_of_mul (hnz _ _ cxyxyz)))
      (right_ne_zero_of_mul (hnz _ _ cyyz))
  have hprod :
      edgeProd E F Iyz Ixyz * edgeProd E F I0 Ix *
        (E Iy I0 * E Ixy Ix * E Ixyz Ixz * E Iyz Iz *
          F I0 Iz * F Ix Ixz * F Ixy Ixyz * F Iy Iyz) =
      edgeProd E F Iy Ixy * edgeProd E F Iz Ixz *
        (E Iy I0 * E Ixy Ix * E Ixyz Ixz * E Iyz Iz *
          F I0 Iz * F Ix Ixz * F Ixy Ixyz * F Iy Iyz) := by
    simp only [edgeProd]
    calc
      (E Ixyz Iyz * F Iyz Ixyz) * (E Ix I0 * F I0 Ix) *
          (E Iy I0 * E Ixy Ix * E Ixyz Ixz * E Iyz Iz *
            F I0 Iz * F Ix Ixz * F Ixy Ixyz * F Iy Iyz)
        = (E Iy I0 * F I0 Ix) * (E Ix I0 * F I0 Iz) * (F Iy Iyz * E Iyz Iz) *
          (E Ixy Ix * F Ix Ixz) * (F Ixy Ixyz * E Ixyz Iyz) * (F Iyz Ixyz * E Ixyz Ixz) := by ring
      _ = (F Iy Ixy * E Ixy Ix) * (F Ix Ixz * E Ixz Iz) * (E Iy I0 * F I0 Iz) *
          (F Ixy Ixyz * E Ixyz Ixz) * (E Ixy Iy * F Iy Iyz) * (E Iyz Iz * F Iz Ixz) := by
            rw [h1, h2, ← h3, h4, ← h5, ← h6]
      _ = (E Ixy Iy * F Iy Ixy) * (E Ixz Iz * F Iz Ixz) *
          (E Iy I0 * E Ixy Ix * E Ixyz Ixz * E Iyz Iz *
            F I0 Iz * F Ix Ixz * F Ixy Ixyz * F Iy Iyz) := by ring
  exact mul_right_cancel₀ hM_ne hprod

private theorem finset_exists_maximal {Q : Type*} [PartialOrder Q] [DecidableEq Q]
    {S : Finset Q} (hne : S.Nonempty) :
    ∃ z ∈ S, ∀ w ∈ S, ¬ z < w := by
  induction S using Finset.induction_on with
  | empty =>
    rcases hne with ⟨x, hx⟩
    exact absurd hx (notMem_empty x)
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨z, hzS, hzmax⟩ := ih hS
      by_cases hza : z < a
      · refine ⟨a, mem_insert_self a S, fun w hw haw => ?_⟩
        rcases mem_insert.mp hw with rfl | hwS
        · exact lt_irrefl _ haw
        · exact hzmax w hwS (lt_trans hza haw)
      · refine ⟨z, mem_insert_of_mem hzS, fun w hw hzw => ?_⟩
        rcases mem_insert.mp hw with rfl | hwS
        · exact hza hzw
        · exact hzmax w hwS hzw
    · refine ⟨a, mem_insert_self a S, fun w hw haw => ?_⟩
      rcases mem_insert.mp hw with rfl | hwS
      · exact lt_irrefl _ haw
      · exact hS ⟨w, hwS⟩

omit [Fintype P] in
private theorem idealPhi_apply_ins {R : Type*} [CommRing R] (f : P → R) (r : P → P → R)
    (I : OrderIdeal P) (x : P) (hx : I.addable x) :
    idealPhi f r I (I.ins x hx) =
      f x * ∏ y ∈ I.carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), r x y := by
  have hcov : Covers I (I.ins x hx) := covers_ins I x hx
  have hsdiff : (I.ins x hx).carrier \ I.carrier = {x} := by
    ext z; simp only [ins_carrier, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hx.1⟩⟩
  unfold idealPhi
  simp only [hcov, ↓reduceIte, hsdiff, prod_singleton]

omit [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] in
private theorem addable_incomp_of_ne {K : OrderIdeal P} {x y : P}
    (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y) :
    ¬ x ≤ y ∧ ¬ y ≤ x := by
  refine ⟨fun hle => hx.1 (hy.2 x (lt_of_le_of_ne hle hxy)),
    fun hle => hy.1 (hx.2 y (lt_of_le_of_ne hle hxy.symm))⟩

private theorem kxy_addable_left {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    (strictPredIdeal x ⊔ strictPredIdeal y).addable x := by
  refine ⟨?_, fun z hzx => ?_⟩
  · simp only [← mem_carrier, sup_carrier, mem_union, mem_strictPredIdeal_carrier, not_or]
    exact ⟨lt_irrefl x, fun hlt => hxy hlt.le⟩
  · simp only [← mem_carrier, sup_carrier, mem_union, mem_strictPredIdeal_carrier]
    exact Or.inl hzx

private theorem kxy_addable_right {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    (strictPredIdeal x ⊔ strictPredIdeal y).addable y := by
  rw [sup_comm]
  exact kxy_addable_left hyx hxy

/-- Soundness and injectivity of `idealPhi` on any finite poset `P` over any integral domain `R`. -/
theorem idealPhi_sound_and_inj {R : Type*} [CommRing R] [IsDomain R] :
    (∀ (f : P → R) (r : P → P → R),
      (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y * r y x = 1) →
      IdealSquareRule (idealPhi f r) ∧
        ((∀ x : P, f x ≠ 0) → (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0) →
          ∀ I J : OrderIdeal P, Covers I J → idealPhi f r I J ≠ 0)) ∧
    (∀ (f₁ f₂ : P → R) (r₁ r₂ : P → P → R),
      (∀ x : P, f₁ x ≠ 0) → (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r₁ x y ≠ 0) →
      (∀ I J : OrderIdeal P, Covers I J → idealPhi f₁ r₁ I J = idealPhi f₂ r₂ I J) →
      (∀ x : P, f₁ x = f₂ x) ∧ (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r₁ x y = r₂ x y)) := by
  constructor
  · intro f r hsym
    refine ⟨?_, ?_⟩
    · intro K x y hx hy hxy
      obtain ⟨hnxy, hnyx⟩ := addable_incomp_of_ne hx hy hxy
      have hcomm : (K.ins x hx).ins y (addable_ins_of_ne hx hy hxy) =
          (K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm) := ins_comm_ideal hx hy hxy
      rw [idealPhi_apply_ins f r K x hx, idealPhi_apply_ins f r K y hy,
        idealPhi_apply_ins f r (K.ins x hx) y (addable_ins_of_ne hx hy hxy), hcomm,
        idealPhi_apply_ins f r (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm)]
      have hfx : (K.ins y hy).carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z) =
          insert y (K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z)) := by
        ext z; simp only [ins_carrier, mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hzK, h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzK, h1, h2⟩
        · rintro (rfl | ⟨hzK, h1, h2⟩)
          · exact ⟨Or.inl rfl, hnyx, hnxy⟩
          · exact ⟨Or.inr hzK, h1, h2⟩
      have hfy : (K.ins x hx).carrier.filter (fun z => ¬ z ≤ y ∧ ¬ y ≤ z) =
          insert x (K.carrier.filter (fun z => ¬ z ≤ y ∧ ¬ y ≤ z)) := by
        ext z; simp only [ins_carrier, mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hzK, h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzK, h1, h2⟩
        · rintro (rfl | ⟨hzK, h1, h2⟩)
          · exact ⟨Or.inl rfl, hnxy, hnyx⟩
          · exact ⟨Or.inr hzK, h1, h2⟩
      have hy_not : y ∉ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z) := fun h =>
        hy.1 (mem_filter.mp h).1
      have hx_not : x ∉ K.carrier.filter (fun z => ¬ z ≤ y ∧ ¬ y ≤ z) := fun h =>
        hx.1 (mem_filter.mp h).1
      rw [hfx, hfy, prod_insert hy_not, prod_insert hx_not]
      have h1 := hsym x y hnxy hnyx
      calc
        f x * (∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z), r x z) *
            (f y * ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ y ∧ ¬ y ≤ z), r y z)
          = (r x y * r y x) *
            (f x * (∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z), r x z) *
              (f y * ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ y ∧ ¬ y ≤ z), r y z)) := by
              rw [h1, one_mul]
        _ = f x * (r x y * ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z), r x z) *
            (f y * (r y x * ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ y ∧ ¬ y ≤ z), r y z)) := by
              ring
    · intro hf hr I J hcov
      obtain ⟨x, hx, hJ⟩ := covers_iff_exists_addable.mp hcov
      have hJeq : J = I.ins x hx := OrderIdeal.ext hJ
      rw [hJeq, idealPhi_apply_ins f r I x hx]
      refine mul_ne_zero (hf x) (Finset.prod_ne_zero_iff.mpr fun y hy => ?_)
      have hinc := (mem_filter.mp hy).2
      exact hr x y hinc.2 hinc.1
  · intro f₁ f₂ r₁ r₂ hf₁ hr₁ heq
    have hf_eq : ∀ x : P, f₁ x = f₂ x := by
      intro x
      have hx := strictPredIdeal_addable x
      have h := heq (strictPredIdeal x) ((strictPredIdeal x).ins x hx) (covers_ins _ x hx)
      rw [idealPhi_apply_ins, idealPhi_apply_ins] at h
      have hemp : (strictPredIdeal x).carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y) = ∅ := by
        ext y; simp only [mem_filter, mem_strictPredIdeal_carrier, notMem_empty, iff_false]
        rintro ⟨hlt, hnle, _⟩; exact hnle hlt.le
      simpa [hemp] using h
    refine ⟨hf_eq, fun x y hnxy hnyx => ?_⟩
    have hxy : x ≠ y := fun h => hnxy (h ▸ le_rfl)
    let K := strictPredIdeal x ⊔ strictPredIdeal y
    have hxK : K.addable x := kxy_addable_left hnxy hnyx
    have hyK : K.addable y := kxy_addable_right hnxy hnyx
    have hstep := heq (K.ins y hyK) ((K.ins y hyK).ins x (addable_ins_of_ne hyK hxK hxy.symm))
      (covers_ins _ x _)
    have hbase := heq K (K.ins x hxK) (covers_ins K x hxK)
    have hfilt : (K.ins y hyK).carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z) =
        insert y (K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z)) := by
      ext z; simp only [ins_carrier, mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hzK, h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzK, h1, h2⟩
      · rintro (rfl | ⟨hzK, h1, h2⟩)
        · exact ⟨Or.inl rfl, hnyx, hnxy⟩
        · exact ⟨Or.inr hzK, h1, h2⟩
    have hy_not : y ∉ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z) := fun h =>
      hyK.1 (mem_filter.mp h).1
    have h1_rel : idealPhi f₁ r₁ (K.ins y hyK)
        ((K.ins y hyK).ins x (addable_ins_of_ne hyK hxK hxy.symm)) =
        r₁ x y * idealPhi f₁ r₁ K (K.ins x hxK) := by
      rw [idealPhi_apply_ins, idealPhi_apply_ins, hfilt, prod_insert hy_not]; ring
    have h2_rel : idealPhi f₂ r₂ (K.ins y hyK)
        ((K.ins y hyK).ins x (addable_ins_of_ne hyK hxK hxy.symm)) =
        r₂ x y * idealPhi f₂ r₂ K (K.ins x hxK) := by
      rw [idealPhi_apply_ins, idealPhi_apply_ins, hfilt, prod_insert hy_not]; ring
    have hbase_ne : idealPhi f₁ r₁ K (K.ins x hxK) ≠ 0 := by
      rw [idealPhi_apply_ins]
      refine mul_ne_zero (hf₁ x) (Finset.prod_ne_zero_iff.mpr fun z hz => ?_)
      have hinc := (mem_filter.mp hz).2
      exact hr₁ x z hinc.2 hinc.1
    rw [h1_rel, h2_rel, ← hbase] at hstep
    exact mul_right_cancel₀ hbase_ne hstep

/-- **Master Factorization Lemma (`factor_through_idealPhi`):**
Over any field `R`, any nonvanishing edge-weight function `σ` satisfying `(S)` AND unsquared
3-cube cross-ratio invariance factors globally as `σ = idealPhi f r` with `f x ≠ 0` and
`r x y * r y x = 1` on incomparable pairs. -/
theorem factor_through_idealPhi {R : Type*} [Field R]
    {σ : OrderIdeal P → OrderIdeal P → R}
    (hsq : IdealSquareRule σ)
    (hcr3 : ∀ (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
      {x y z : P}, x ∈ C → y ∈ C → z ∈ C → x ≠ y → x ≠ z → y ≠ z →
      σ (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
        σ (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) =
      σ (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
        σ (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z}))
    (hnz : ∀ I J : OrderIdeal P, Covers I J → σ I J ≠ 0) :
    let f : P → R := fun x => σ (strictPredIdeal x) ((strictPredIdeal x).ins x (strictPredIdeal_addable x))
    let r : P → P → R := fun x y =>
      if h : ¬ x ≤ y ∧ ¬ y ≤ x then
        let K := strictPredIdeal x ⊔ strictPredIdeal y
        let hx : K.addable x :=
          ⟨by simp only [K, ← mem_carrier, sup_carrier, mem_union, mem_strictPredIdeal_carrier,
                not_or]; exact ⟨lt_irrefl x, fun hlt => h.1 hlt.le⟩,
           fun z hzx => by simp only [K, ← mem_carrier, sup_carrier, mem_union,
                mem_strictPredIdeal_carrier]; exact Or.inl hzx⟩
        let hy : K.addable y :=
          ⟨by simp only [K, ← mem_carrier, sup_carrier, mem_union, mem_strictPredIdeal_carrier,
                not_or]; exact ⟨fun hlt => h.2 hlt.le, lt_irrefl y⟩,
           fun z hzy => by simp only [K, ← mem_carrier, sup_carrier, mem_union,
                mem_strictPredIdeal_carrier]; exact Or.inr hzy⟩
        let hxy : x ≠ y := fun heq => h.1 (heq ▸ le_rfl)
        σ (K.ins y hy) ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) /
          σ K (K.ins x hx)
      else 1
    (∀ x : P, f x ≠ 0) ∧
    (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0 ∧ r x y * r y x = 1) ∧
    (∀ I J : OrderIdeal P, Covers I J → σ I J = idealPhi f r I J) := by
  intro f r
  have hf_ne : ∀ x : P, f x ≠ 0 := fun x => hnz _ _ (covers_ins _ x _)
  have hr_spec : ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0 ∧ r x y * r y x = 1 := by
    intro x y hnxy hnyx
    have hxy : x ≠ y := fun h => hnxy (h ▸ le_rfl)
    let K := strictPredIdeal x ⊔ strictPredIdeal y
    have hxK := kxy_addable_left hnxy hnyx
    have hyK := kxy_addable_right hnxy hnyx
    have hKsym : strictPredIdeal y ⊔ strictPredIdeal x = K := sup_comm _ _
    have hrxy_eq : r x y =
        σ (K.ins y hyK) ((K.ins y hyK).ins x (addable_ins_of_ne hyK hxK hxy.symm)) /
          σ K (K.ins x hxK) := by
      dsimp only [r]
      rw [dite_eq_left ⟨hnxy, hnyx⟩]
    have hryx_eq : r y x =
        σ (K.ins x hxK) ((K.ins x hxK).ins y (addable_ins_of_ne hxK hyK hxy)) /
          σ K (K.ins y hyK) := by
      dsimp only [r]
      rw [dite_eq_left ⟨hnyx, hnxy⟩]
      congr 1
      · exact congrArg₂ σ (OrderIdeal.ext (by simp [K, sup_comm]))
          (OrderIdeal.ext (by simp [K, sup_comm]))
      · exact congrArg₂ σ hKsym (OrderIdeal.ext (by simp [K, sup_comm]))
    have hnum_ne : σ (K.ins y hyK) ((K.ins y hyK).ins x (addable_ins_of_ne hyK hxK hxy.symm)) ≠ 0 :=
      hnz _ _ (covers_ins _ x _)
    have hdenx_ne : σ K (K.ins x hxK) ≠ 0 := hnz _ _ (covers_ins K x hxK)
    have hdeny_ne : σ K (K.ins y hyK) ≠ 0 := hnz _ _ (covers_ins K y hyK)
    refine ⟨by rw [hrxy_eq]; exact div_ne_zero hnum_ne hdenx_ne, ?_⟩
    rw [hrxy_eq, hryx_eq, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hdenx_ne hdeny_ne)]
    have hsqK := hsq K hxK hyK hxy
    rw [ins_comm_ideal hyK hxK hxy.symm]
    exact hsqK.symm
  -- Step 1: ratio `σ(K + y, K + y + x) / σ(K, K + x) = r x y` for ALL `K` with `x, y` addable
  have hratio_all : ∀ (n : ℕ) (x y : P) (K : OrderIdeal P)
      (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
      (K.carrier \ (strictPredIdeal x ⊔ strictPredIdeal y).carrier).card = n →
      σ (K.ins y hy) ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) =
        r x y * σ K (K.ins x hx) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y K hx hy hxy hcard
      obtain ⟨hnxy, hnyx⟩ := addable_incomp_of_ne hx hy hxy
      let K0 := strictPredIdeal x ⊔ strictPredIdeal y
      have hK0_sub : K0.carrier ⊆ K.carrier := by
        intro u hu
        simp only [K0, sup_carrier, mem_union, mem_strictPredIdeal_carrier] at hu
        rcases hu with hux | huy
        · exact hx.2 u hux
        · exact hy.2 u huy
      by_cases hdiff_emp : (K.carrier \ K0.carrier).Nonempty
      · obtain ⟨z, hz_sdiff, hz_max_sdiff⟩ := finset_exists_maximal hdiff_emp
        obtain ⟨hzK, hzK0⟩ := mem_sdiff.mp hz_sdiff
        have hz_max : K.isMaximal z := by
          refine ⟨hzK, fun w hwK hzw => ?_⟩
          by_cases hwK0 : w ∈ K0.carrier
          · exact hzK0 (K0.isLower hwK0 hzw.le)
          · exact hz_max_sdiff w (mem_sdiff.mpr ⟨hwK, hwK0⟩) hzw
        let K' := K.eraseMax z hz_max
        have hxz : x ≠ z := fun h => hx.1 (h ▸ hzK)
        have hyz : y ≠ z := fun h => hy.1 (h ▸ hzK)
        have hzK' : K'.addable z := by
          refine ⟨notMem_erase z K.carrier, fun u huz => mem_erase.mpr ⟨ne_of_lt huz, K.isLower hzK huz.le⟩⟩
        have hxK' : K'.addable x := by
          refine ⟨fun h => hx.1 (erase_subset z K.carrier h), fun u hux => ?_⟩
          have huK0 : u ∈ K0.carrier := by
            simp only [K0, sup_carrier, mem_union, mem_strictPredIdeal_carrier]
            exact Or.inl hux
          exact mem_erase.mpr ⟨fun huz => hzK0 (huz ▸ huK0), hx.2 u hux⟩
        have hyK' : K'.addable y := by
          refine ⟨fun h => hy.1 (erase_subset z K.carrier h), fun u huy => ?_⟩
          have huK0 : u ∈ K0.carrier := by
            simp only [K0, sup_carrier, mem_union, mem_strictPredIdeal_carrier]
            exact Or.inr huy
          exact mem_erase.mpr ⟨fun huz => hzK0 (huz ▸ huK0), hy.2 u huy⟩
        have hK'_sdiff : K'.carrier \ K0.carrier = (K.carrier \ K0.carrier).erase z := by
          ext u
          simp only [K', eraseMax_carrier, mem_sdiff, mem_erase]
          tauto
        have hlt_card : (K'.carrier \ K0.carrier).card < n := by
          rw [hK'_sdiff, ← hcard]
          exact Finset.card_erase_lt_of_mem hz_sdiff
        have hih := ih _ hlt_card x y K' hxK' hyK' hxy rfl
        let C : Finset P := {x, y, z}
        have hC : ∀ w ∈ C, K'.addable w := by
          intro w hw
          simp only [C, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hxK'
          · exact hyK'
          · exact hzK'
        have hcr := hcr3 K' hC (by simp [C]) (by simp [C]) (by simp [C]) hxy hxz hyz
        have hK'_0 : cubeIdeal K' C hC ∅ = K' := OrderIdeal.ext (by simp [cubeIdeal])
        have hK'_x : cubeIdeal K' C hC {x} = K'.ins x hxK' := by
          have h := cubeIdeal_ins_eq K' hC (empty_subset C) (by simp [C]) (notMem_empty x)
          simpa [hK'_0] using h.symm
        have hK'_y : cubeIdeal K' C hC {y} = K'.ins y hyK' := by
          have h := cubeIdeal_ins_eq K' hC (empty_subset C) (by simp [C]) (notMem_empty y)
          simpa [hK'_0] using h.symm
        have hK'_z : cubeIdeal K' C hC {z} = K := by
          apply OrderIdeal.ext
          rw [cubeIdeal_carrier_of_subset K' hC (singleton_subset_iff.mpr (by simp [C]))]
          ext u; simp only [K', eraseMax_carrier, mem_union, mem_erase, mem_singleton]
          constructor
          · rintro (⟨_, huK⟩ | rfl); exact huK; exact hzK
          · intro huK; by_cases huz : u = z; exact Or.inr huz; exact Or.inl ⟨huz, huK⟩
        have hK'_xy : cubeIdeal K' C hC {x, y} =
            (K'.ins y hyK').ins x (addable_ins_of_ne hyK' hxK' hxy.symm) := by
          apply OrderIdeal.ext
          rw [cubeIdeal_carrier_of_subset K' hC (by intro w hw; simp [C] at hw ⊢; tauto)]
          ext u; simp only [ins_carrier, mem_union, mem_insert, mem_singleton]; tauto
        have hK'_xz : cubeIdeal K' C hC {x, z} = K.ins x hx := by
          apply OrderIdeal.ext
          rw [cubeIdeal_carrier_of_subset K' hC (by intro w hw; simp [C] at hw ⊢; tauto)]
          have hcz : K.carrier = insert z K'.carrier := by
            simp only [K', eraseMax_carrier, insert_erase hzK]
          rw [ins_carrier, hcz]
          ext u; simp only [mem_union, mem_insert, mem_singleton]; tauto
        have hK'_yz : cubeIdeal K' C hC {y, z} = K.ins y hy := by
          apply OrderIdeal.ext
          rw [cubeIdeal_carrier_of_subset K' hC (by intro w hw; simp [C] at hw ⊢; tauto)]
          have hcz : K.carrier = insert z K'.carrier := by
            simp only [K', eraseMax_carrier, insert_erase hzK]
          rw [ins_carrier, hcz]
          ext u; simp only [mem_union, mem_insert, mem_singleton]; tauto
        have hK'_xyz : cubeIdeal K' C hC {x, y, z} =
            (K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm) := by
          apply OrderIdeal.ext
          rw [cubeIdeal_carrier_of_subset K' hC Subset.rfl]
          have hcz : K.carrier = insert z K'.carrier := by
            simp only [K', eraseMax_carrier, insert_erase hzK]
          rw [ins_carrier, ins_carrier, hcz]
          ext u; simp only [C, mem_union, mem_insert, mem_singleton]; tauto
        rw [hK'_0, hK'_x, hK'_y, hK'_z, hK'_xy, hK'_xz, hK'_yz, hK'_xyz, hih] at hcr
        have hnz' : σ K' (K'.ins x hxK') ≠ 0 := hnz _ _ (covers_ins K' x hxK')
        have hmul : σ (K.ins y hy) ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) *
              σ K' (K'.ins x hxK') =
            (r x y * σ K (K.ins x hx)) * σ K' (K'.ins x hxK') := by
          rw [hcr]; ring
        exact mul_right_cancel₀ hnz' hmul
      · have hK_eq : K = K0 := by
          apply OrderIdeal.ext
          refine Subset.antisymm (fun u hu => ?_) hK0_sub
          by_contra hu0
          exact hdiff_emp ⟨u, mem_sdiff.mpr ⟨hu, hu0⟩⟩
        subst hK_eq
        have hr_eq : r x y =
            σ (K0.ins y hy) ((K0.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) /
              σ K0 (K0.ins x hx) := by
          dsimp only [r]
          rw [dite_eq_left ⟨hnxy, hnyx⟩]
        rw [hr_eq, div_mul_cancel₀ _ (hnz _ _ (covers_ins K0 x hx))]
  -- Step 2: global product formula by strong induction on `|I \ strictPredIdeal x|`
  have hprod_all : ∀ (n : ℕ) (x : P) (I : OrderIdeal P) (hx : I.addable x),
      (I.carrier \ (strictPredIdeal x).carrier).card = n →
      σ I (I.ins x hx) = f x * ∏ y ∈ I.carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), r x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x I hx hcard
      have hpred_sub : (strictPredIdeal x).carrier ⊆ I.carrier := fun u hu =>
        hx.2 u (mem_strictPredIdeal_carrier.mp hu)
      have hfilt_eq : I.carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y) =
          I.carrier \ (strictPredIdeal x).carrier := by
        ext y
        simp only [mem_filter, mem_sdiff, mem_strictPredIdeal_carrier]
        constructor
        · rintro ⟨hyI, h1, _⟩; exact ⟨hyI, fun hlt => h1 hlt.le⟩
        · rintro ⟨hyI, hnlt⟩
          refine ⟨hyI, fun hle => ?_, fun hle => hx.1 (I.isLower hyI hle)⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hx.1 hyI
          · exact hnlt hlt
      rw [hfilt_eq]
      by_cases hdiff_emp : (I.carrier \ (strictPredIdeal x).carrier).Nonempty
      · obtain ⟨y, hy_sdiff, hy_max_sdiff⟩ := finset_exists_maximal hdiff_emp
        obtain ⟨hyI, hyP⟩ := mem_sdiff.mp hy_sdiff
        have hy_max : I.isMaximal y := by
          refine ⟨hyI, fun w hwI hyw => ?_⟩
          by_cases hwP : w ∈ (strictPredIdeal x).carrier
          · exact hyP ((strictPredIdeal x).isLower hwP hyw.le)
          · exact hy_max_sdiff w (mem_sdiff.mpr ⟨hwI, hwP⟩) hyw
        let I' := I.eraseMax y hy_max
        have hxy : x ≠ y := fun h => hx.1 (h ▸ hyI)
        have hyI' : I'.addable y :=
          ⟨notMem_erase y I.carrier, fun u huy => mem_erase.mpr ⟨ne_of_lt huy, I.isLower hyI huy.le⟩⟩
        have hxI' : I'.addable x :=
          ⟨fun h => hx.1 (erase_subset y I.carrier h), fun u hux =>
            mem_erase.mpr ⟨fun huy => hyP (huy ▸ mem_strictPredIdeal_carrier.mpr hux), hx.2 u hux⟩⟩
        have hI_eq : I'.ins y hyI' = I := OrderIdeal.ext (by simp [I', insert_erase hyI])
        have hI'_sdiff : I'.carrier \ (strictPredIdeal x).carrier =
            (I.carrier \ (strictPredIdeal x).carrier).erase y := by
          ext u; simp only [I', eraseMax_carrier, mem_sdiff, mem_erase]; tauto
        have hlt_card : (I'.carrier \ (strictPredIdeal x).carrier).card < n := by
          rw [hI'_sdiff, ← hcard]
          exact Finset.card_erase_lt_of_mem hy_sdiff
        have hih := ih _ hlt_card x I' hxI' rfl
        have hfilt_I' : I'.carrier.filter (fun u => ¬ u ≤ x ∧ ¬ x ≤ u) =
            I'.carrier \ (strictPredIdeal x).carrier := by
          ext u; simp only [mem_filter, mem_sdiff, mem_strictPredIdeal_carrier]
          constructor
          · rintro ⟨huI', h1, _⟩; exact ⟨huI', fun hlt => h1 hlt.le⟩
          · rintro ⟨huI', hnlt⟩
            refine ⟨huI', fun hle => ?_, fun hle => hxI'.1 (I'.isLower huI' hle)⟩
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact hxI'.1 huI'
            · exact hnlt hlt
        rw [hfilt_I'] at hih
        have hstep := hratio_all _ x y I' hxI' hyI' hxy rfl
        have hins_eq : (I'.ins y hyI').ins x (addable_ins_of_ne hyI' hxI' hxy.symm) = I.ins x hx :=
          OrderIdeal.ext (by simp [hI_eq])
        rw [hins_eq, hI_eq] at hstep
        rw [hstep, hih, ← Finset.mul_prod_erase _ _ hy_sdiff, ← hI'_sdiff]
        ring
      · have hI_eq : I = strictPredIdeal x := by
          apply OrderIdeal.ext
          refine Subset.antisymm (fun u hu => ?_) hpred_sub
          by_contra huP
          exact hdiff_emp ⟨u, mem_sdiff.mpr ⟨hu, huP⟩⟩
        have hemp : I.carrier \ (strictPredIdeal x).carrier = ∅ := by
          ext u; simp only [notMem_empty, iff_false]
          intro hu; exact hdiff_emp ⟨u, hu⟩
        rw [hemp, prod_empty, mul_one]
        subst hI_eq
        rfl
  refine ⟨hf_ne, hr_spec, fun I J hcov => ?_⟩
  obtain ⟨x, hx, hJ⟩ := covers_iff_exists_addable.mp hcov
  have hJeq : J = I.ins x hx := OrderIdeal.ext hJ
  rw [hJeq, idealPhi_apply_ins f r I x hx]
  exact hprod_all _ x I hx rfl

/-- Universal exponent-2 factorization: for every cover-nonvanishing solution `π` of `(S)`,
`π^2` factors through `idealPhi` on every finite poset over every field `R`. -/
theorem squareRule_sq_factors {R : Type*} [Field R]
    {π : OrderIdeal P → OrderIdeal P → R}
    (hsq : IdealSquareRule π)
    (hnz : ∀ I J : OrderIdeal P, Covers I J → π I J ≠ 0) :
    ∃ (f : P → R) (r : P → P → R),
      (∀ x : P, f x ≠ 0) ∧
      (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0 ∧ r x y * r y x = 1) ∧
      ∀ I J : OrderIdeal P, Covers I J → (π I J) ^ 2 = idealPhi f r I J := by
  have hsq2 : IdealSquareRule (fun I J => (π I J) ^ 2) := by
    intro K x y hx hy hxy
    dsimp only
    rw [← mul_pow, ← mul_pow, hsq K hx hy hxy]
  have hcr2 : ∀ (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
      {x y z : P}, x ∈ C → y ∈ C → z ∈ C → x ≠ y → x ≠ z → y ≠ z →
      (π (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z})) ^ 2 *
        (π (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x})) ^ 2 =
      (π (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y})) ^ 2 *
        (π (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) ^ 2 := by
    intro K₀ C hC x y z hxC hyC hzC hxy hxz hyz
    rw [← mul_pow, ← mul_pow]
    exact squareRule_cube3_squared hsq hnz K₀ hC hxC hyC hzC hxy hxz hyz
  have hnz2 : ∀ I J : OrderIdeal P, Covers I J → (π I J) ^ 2 ≠ 0 :=
    fun I J hcov => pow_ne_zero 2 (hnz I J hcov)
  obtain ⟨hf, hr, hfac⟩ := factor_through_idealPhi hsq2 hcr2 hnz2
  exact ⟨_, _, hf, hr, hfac⟩

/-- Positive isomorphism `Φ_{R_{>0}}`: every strictly positive `(S)`-solution over a linear ordered
field `R` factors through `idealPhi` with strictly positive parameters. -/
theorem squareRule_pos_factors {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {π : OrderIdeal P → OrderIdeal P → R}
    (hsq : IdealSquareRule π)
    (hpos : ∀ I J : OrderIdeal P, Covers I J → 0 < π I J) :
    ∃ (f : P → R) (r : P → P → R),
      (∀ x : P, 0 < f x) ∧
      (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → 0 < r x y ∧ r x y * r y x = 1) ∧
      ∀ I J : OrderIdeal P, Covers I J → π I J = idealPhi f r I J := by
  have hnz : ∀ I J : OrderIdeal P, Covers I J → π I J ≠ 0 := fun I J h => ne_of_gt (hpos I J h)
  have hcr : ∀ (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
      {x y z : P}, x ∈ C → y ∈ C → z ∈ C → x ≠ y → x ≠ z → y ≠ z →
      π (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
        π (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) =
      π (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
        π (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z}) := by
    intro K₀ C hC x y z hxC hyC hzC hxy hxz hyz
    have hsq3 := squareRule_cube3_squared hsq hnz K₀ hC hxC hyC hzC hxy hxz hyz
    have hLpos : 0 < π (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
        π (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) := by
      refine mul_pos (hpos _ _ ?_) (hpos _ _ ?_)
      · have hsub : ({y, z} : Finset P) ⊆ C := by
          intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
        exact cubeIdeal_covers K₀ hC hsub hxC (by simp [hxy, hxz])
      · simpa using cubeIdeal_covers K₀ hC (empty_subset C) hxC (notMem_empty x)
    have hRpos : 0 < π (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
        π (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z}) := by
      refine mul_pos (hpos _ _ ?_) (hpos _ _ ?_)
      · exact cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hyC) hxC (by simp [hxy])
      · exact cubeIdeal_covers K₀ hC (singleton_subset_iff.mpr hzC) hxC (by simp [hxz])
    have hdiff : (π (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
        π (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) -
      π (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
        π (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) *
      (π (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
        π (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) +
      π (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
        π (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) = 0 := by
      linear_combination hsq3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt (add_pos hLpos hRpos)))
  obtain ⟨_, hr, hfac⟩ := factor_through_idealPhi hsq hcr hnz
  refine ⟨_, _, fun x => hpos _ _ (covers_ins _ x _), fun x y hnxy hnyx => ?_, hfac⟩
  refine ⟨?_, (hr x y hnxy hnyx).2⟩
  dsimp only
  simp only [hnxy, hnyx, and_self]
  exact div_pos (hpos _ _ (covers_ins _ x _)) (hpos _ _ (covers_ins _ x _))

/-- Vanishing of all 2-torsion on full-support cover-supported `sl_2` lifts over any field `R`. -/
theorem coverSl2_edgeProd_factors {R : Type*} [Field R]
    {E F : Matrix (OrderIdeal P) (OrderIdeal P) R} (htriple : IsCoverSl2Triple E F)
    (hnz : ∀ I J : OrderIdeal P, Covers I J → edgeProd E F I J ≠ 0) :
    ∃ (f : P → R) (r : P → P → R),
      (∀ x : P, f x ≠ 0) ∧
      (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0 ∧ r x y * r y x = 1) ∧
      ∀ I J : OrderIdeal P, Covers I J → edgeProd E F I J = idealPhi f r I J := by
  have hsq : IdealSquareRule (edgeProd E F) := fun K _ _ hx hy hxy =>
    coverSl2_square_rule htriple K hx hy hxy
  obtain ⟨hf, hr, hfac⟩ := factor_through_idealPhi hsq
    (fun K₀ {_C} hC {_x _y _z} hxC hyC hzC hxy hxz hyz =>
      coverSl2_cube3_cross_ratio_domain htriple hnz K₀ hC hxC hyC hzC hxy hxz hyz) hnz
  exact ⟨_, _, hf, hr, hfac⟩

/-- The sign pattern on `B_3` needs `-1 ≠ 1` only for its cross-ratio and for the missing lift: it is
nonzero on covers and satisfies the square rule over every commutative integral domain. -/
theorem b3_signWeight_squareRule (R : Type*) [CommRing R] [IsDomain R] :
    let π : OrderIdeal Statement.B3Elem → OrderIdeal Statement.B3Elem → R :=
      fun _ J => if J.carrier = Finset.univ then -1 else 1
    (∀ I J : OrderIdeal Statement.B3Elem, Covers I J → π I J ≠ 0) ∧ IdealSquareRule π := by
  intro π
  refine ⟨fun I J _ => ?_, ?_⟩
  · dsimp only [π]
    split_ifs
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero
  · intro K x y hx hy hxy
    dsimp only [π]
    have hnx : (K.ins x hx).carrier ≠ Finset.univ := by
      intro heq
      have hyu : y ∈ (K.ins x hx).carrier := heq ▸ mem_univ y
      rcases mem_insert.mp hyu with rfl | hyK
      · exact hxy rfl
      · exact hy.1 hyK
    have hny : (K.ins y hy).carrier ≠ Finset.univ := by
      intro heq
      have hxu : x ∈ (K.ins y hy).carrier := heq ▸ mem_univ x
      rcases mem_insert.mp hxu with rfl | hxK
      · exact hxy rfl
      · exact hx.1 hxK
    simp only [hnx, hny, ↓reduceIte, mul_one]
    split_ifs <;> ring

/-- `B_3` sharpness and non-liftability over any integral domain `R` with `-1 ≠ 1`. -/
theorem b3_squareRule_sharpness_ideal {R : Type*} [CommRing R] [IsDomain R] (h2 : (-1 : R) ≠ 1) :
    let π : OrderIdeal Statement.B3Elem → OrderIdeal Statement.B3Elem → R :=
      fun _ J => if J.carrier = Finset.univ then -1 else 1
    (∀ I J : OrderIdeal Statement.B3Elem, Covers I J → π I J ≠ 0) ∧
    IdealSquareRule π ∧
    (∃ (K₀ : OrderIdeal Statement.B3Elem) (C : Finset Statement.B3Elem)
        (hC : ∀ w ∈ C, K₀.addable w) (x y z : Statement.B3Elem),
      x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      π (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) *
        π (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) ≠
      π (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
        π (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) ∧
    (∀ c : R, c ≠ 0 →
      ¬ ∃ E F : Matrix (OrderIdeal Statement.B3Elem) (OrderIdeal Statement.B3Elem) R,
        IsCoverSl2Triple E F ∧
          ∀ I J : OrderIdeal Statement.B3Elem, Covers I J → edgeProd E F I J = c * π I J) := by
  intro π
  have h1ne : (1 : R) ≠ 0 := by
    intro h0
    apply h2
    rw [h0, neg_zero]
  have hm1ne : (-1 : R) ≠ 0 := neg_ne_zero.mpr h1ne
  obtain ⟨hπ_nz, hπ_sq⟩ := b3_signWeight_squareRule R
  let C : Finset Statement.B3Elem := Finset.univ
  have hC : ∀ w ∈ C, (⊥ : OrderIdeal Statement.B3Elem).addable w := fun w _ =>
    ⟨notMem_bot w, fun z hz => absurd hz (by rintro ⟨rfl, hne⟩; exact hne rfl)⟩
  let a0 : Statement.B3Elem := ⟨0⟩
  let a1 : Statement.B3Elem := ⟨1⟩
  let a2 : Statement.B3Elem := ⟨2⟩
  have h012 : (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a1, a2}).carrier =
      Finset.univ := by
    ext w
    simp only [cubeIdeal, bot_carrier, empty_union, C, inter_univ, mem_univ, iff_true,
      mem_insert, mem_singleton]
    rcases w with ⟨i⟩
    fin_cases i <;> simp [a0, a1, a2]
  have h0_ne : (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0}).carrier ≠ Finset.univ := by
    intro heq
    have h1 : a1 ∈ (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0}).carrier :=
      heq ▸ mem_univ a1
    simp [cubeIdeal, C, a0, a1] at h1
  have h01_ne : (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a1}).carrier ≠
      Finset.univ := by
    intro heq
    have h2 : a2 ∈ (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a1}).carrier :=
      heq ▸ mem_univ a2
    simp [cubeIdeal, C, a0, a1, a2] at h2
  have h02_ne : (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a2}).carrier ≠
      Finset.univ := by
    intro heq
    have h1 : a1 ∈ (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a2}).carrier :=
      heq ▸ mem_univ a1
    simp [cubeIdeal, C, a0, a1, a2] at h1
  have hfail :
      π (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a1, a2})
          (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a1, a2}) *
        π (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC ∅)
          (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0}) ≠
      π (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a1})
          (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a1}) *
        π (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a2})
          (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a2}) := by
    simp only [π, h012, h0_ne, h01_ne, h02_ne, ↓reduceIte, mul_one]
    exact h2
  refine ⟨hπ_nz, hπ_sq, ⟨⊥, C, hC, a0, a1, a2, mem_univ _, mem_univ _, mem_univ _,
    by decide, by decide, by decide, hfail⟩, ?_⟩
  rintro c hc ⟨E, F, htriple, hlift⟩
  have hnz_lift : ∀ I J : OrderIdeal Statement.B3Elem, Covers I J → edgeProd E F I J ≠ 0 := by
    intro I J hcov
    rw [hlift I J hcov]
    exact mul_ne_zero hc (hπ_nz I J hcov)
  have hcr := coverSl2_cube3_cross_ratio_domain htriple hnz_lift ⊥ hC
    (mem_univ a0) (mem_univ a1) (mem_univ a2) (by decide) (by decide) (by decide)
  have c_yz_xyz : Covers (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a1, a2})
      (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a1, a2}) :=
    cubeIdeal_covers ⊥ hC (subset_univ _) (mem_univ a0) (by decide)
  have c_0_x : Covers (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC ∅)
      (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0}) := by
    simpa using cubeIdeal_covers ⊥ hC (empty_subset C) (mem_univ a0) (notMem_empty a0)
  have c_y_xy : Covers (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a1})
      (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a1}) :=
    cubeIdeal_covers ⊥ hC (subset_univ _) (mem_univ a0) (by decide)
  have c_z_xz : Covers (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a2})
      (cubeIdeal (⊥ : OrderIdeal Statement.B3Elem) C hC {a0, a2}) :=
    cubeIdeal_covers ⊥ hC (subset_univ _) (mem_univ a0) (by decide)
  rw [hlift _ _ c_yz_xyz, hlift _ _ c_0_x, hlift _ _ c_y_xy, hlift _ _ c_z_xz] at hcr
  simp only [π, h012, h0_ne, h01_ne, h02_ne, ↓reduceIte] at hcr
  have hmul : (c * c) * (-1 : R) = (c * c) * (1 : R) := by
    linear_combination hcr
  exact h2 (mul_left_cancel₀ (mul_ne_zero hc hc) hmul)

end Prop7Part1

/-! ## 3. Proposition 9(1): Dipole Moment Swap, `w_lin` Coboundary, and `U_{sd,×}`/`U_{sd,+}` -/

section Prop9Part1

/-- Dipole lower-ideal weight `D(I, J) = x_i X(I) + x_j Y(I)` on `OrderIdeal (DominoPoset m n)`. -/
def idealDipoleD {m n : ℕ} (I J : OrderIdeal (DominoPoset m n)) : ℤ :=
  (∑ x ∈ J.carrier \ I.carrier, (x.i : ℤ)) * dipoleX I +
    (∑ x ∈ J.carrier \ I.carrier, (x.j : ℤ)) * dipoleY I

/-- Complementary dipole weight `D̄(I, J) = x_i X̄(J) + x_j Ȳ(J)` on `OrderIdeal (DominoPoset m n)`. -/
def idealDipoleDBar {m n : ℕ} (I J : OrderIdeal (DominoPoset m n)) : ℤ :=
  (∑ x ∈ J.carrier \ I.carrier, (x.i : ℤ)) * dipoleXBar J +
    (∑ x ∈ J.carrier \ I.carrier, (x.j : ℤ)) * dipoleYBar J

private theorem transposeIdeal_sdiff' {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I J : OrderIdeal (DominoPoset m n)) :
    (transposeIdeal hm hn hev I).carrier \ (transposeIdeal hm hn hev J).carrier =
      (J.carrier \ I.carrier).image (transposePoset hm hn hev) := by
  ext y
  simp only [mem_sdiff, mem_carrier, mem_transposeIdeal, not_not, mem_image]
  constructor
  · rintro ⟨hyI, hyJ⟩
    exact ⟨transposePoset hn hm (by rwa [mul_comm]) y, ⟨hyJ, hyI⟩,
      transposePoset_involutive hn hm (by rwa [mul_comm]) y⟩
  · rintro ⟨x, ⟨hxJ, hxI⟩, rfl⟩
    rw [transposePoset_involutive]
    exact ⟨hxI, hxJ⟩

/-- All-`(m, n)` dipole weight swap under board transposition: `D(τ J, τ I) = D̄(I, J)` and
`D̄(τ J, τ I) = D(I, J)`. -/
theorem idealDipole_transpose_swap {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n))
    (I J : OrderIdeal (DominoPoset m n)) :
    idealDipoleD (transposeIdeal hm hn hev J) (transposeIdeal hm hn hev I) =
      idealDipoleDBar I J ∧
    idealDipoleDBar (transposeIdeal hm hn hev J) (transposeIdeal hm hn hev I) =
      idealDipoleD I J := by
  have hinj : Function.Injective (transposePoset hm hn hev) := fun x₁ x₂ h => by
    have := congrArg (transposePoset hn hm (by rwa [mul_comm])) h
    simpa [transposePoset_involutive] using this
  have hsdiff := transposeIdeal_sdiff' hm hn hev I J
  have hsi : (∑ y ∈ (transposeIdeal hm hn hev I).carrier \ (transposeIdeal hm hn hev J).carrier,
      (y.i : ℤ)) = ∑ x ∈ J.carrier \ I.carrier, (x.j : ℤ) := by
    rw [hsdiff, Finset.sum_image (fun x₁ _ x₂ _ h => hinj h)]
    rfl
  have hsj : (∑ y ∈ (transposeIdeal hm hn hev I).carrier \ (transposeIdeal hm hn hev J).carrier,
      (y.j : ℤ)) = ∑ x ∈ J.carrier \ I.carrier, (x.i : ℤ) := by
    rw [hsdiff, Finset.sum_image (fun x₁ _ x₂ _ h => hinj h)]
    rfl
  constructor
  · unfold idealDipoleD idealDipoleDBar
    rw [hsi, hsj, dipoleX_transpose hm hn hev J, dipoleY_transpose hm hn hev J]
    ring
  · unfold idealDipoleDBar idealDipoleD
    rw [hsi, hsj, dipoleXBar_transpose hm hn hev I, dipoleYBar_transpose hm hn hev I]
    ring

/-- Exact cover-edge coboundary collapse of `1 + D + D̄` on `OrderIdeal (DominoPoset m n)`. -/
theorem idealDipole_lin_coboundary {m n : ℕ} (I J : OrderIdeal (DominoPoset m n))
    (x : DominoPoset m n) (hx : x ∉ I.carrier) (hJ : J.carrier = insert x I.carrier) :
    1 + idealDipoleD I J + idealDipoleDBar I J =
      1 + (x.i : ℤ) * ((∑ z : DominoPoset m n, (z.i : ℤ)) - (x.i : ℤ)) +
        (x.j : ℤ) * ((∑ z : DominoPoset m n, (z.j : ℤ)) - (x.j : ℤ)) := by
  have hsdiff : J.carrier \ I.carrier = {x} := by
    ext z; rw [hJ]; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hx⟩⟩
  have hdisj : Disjoint I.carrier (Finset.univ \ J.carrier) :=
    disjoint_left.mpr fun z hzI hzS => (mem_sdiff.mp hzS).2 (hJ ▸ mem_insert_of_mem hzI)
  have hunion : I.carrier ∪ (Finset.univ \ J.carrier) = Finset.univ.erase x := by
    ext z
    simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_erase, hJ, mem_insert]
    by_cases hzx : z = x
    · subst hzx; simp [hx]
    · by_cases hzI : z ∈ I.carrier <;> simp [hzx, hzI]
  have hsum_split : ∀ g : DominoPoset m n → ℤ,
      (∑ z ∈ I.carrier, g z) + (∑ z ∈ Finset.univ \ J.carrier, g z) =
        (∑ z : DominoPoset m n, g z) - g x := by
    intro g
    rw [← Finset.sum_union hdisj, hunion]
    have h1 := Finset.sum_insert (f := g) (Finset.notMem_erase x Finset.univ)
    rw [Finset.insert_erase (Finset.mem_univ x)] at h1
    linarith
  have hX := hsum_split (fun z => (z.i : ℤ))
  have hY := hsum_split (fun z => (z.j : ℤ))
  unfold idealDipoleD idealDipoleDBar dipoleX dipoleY dipoleXBar dipoleYBar
  rw [hsdiff, sum_singleton, sum_singleton]
  linear_combination (x.i : ℤ) * hX + (x.j : ℤ) * hY

private def x34_01' : DominoPoset 3 4 :=
  DominoPoset.mkLayer0 (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)

private theorem x34_01'_addable : (⊥ : OrderIdeal (DominoPoset 3 4)).addable x34_01' := by decide

/-- Explicit `3 × 4` refutation of transpose covariance for `U_dip` (`1 + D`). -/
theorem idealUdip_not_transpose_covariant_3x4 :
    ∃ I J : OrderIdeal (DominoPoset 3 4),
      Covers I J ∧
      1 + idealDipoleD (transposeIdeal (by decide) (by decide) (by decide) J)
          (transposeIdeal (by decide) (by decide) (by decide) I) ≠
        1 + idealDipoleD I J := by
  let I : OrderIdeal (DominoPoset 3 4) := ⊥
  let J : OrderIdeal (DominoPoset 3 4) := I.ins x34_01' x34_01'_addable
  refine ⟨I, J, covers_ins I x34_01' x34_01'_addable, ?_⟩
  rw [(idealDipole_transpose_swap (by decide) (by decide) (by decide) I J).1]
  have hneq : (1 + idealDipoleDBar I J : ℤ) ≠ 1 + idealDipoleD I J := by decide
  exact hneq

end Prop9Part1

/-! ## 4. Theorem 14(1)–(2): Width-4 Transfer Algebra `M_5` Independence & Character Algebra -/

section Theorem14Algebra

/-! ### 4.1 Chevalley `sl_2` Representation on `V_1 = [9] ⊕ [3]` and Leibniz HW Proof -/

private theorem sum_fin12 {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    (∑ g : Fin 12, f g) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [← add_assoc]
  rfl

private theorem sum_fin8 {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    (∑ g : Fin 8, f g) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [← add_assoc]
  rfl

/-- Exact integer Chevalley `sl_2` commutation relations on `Fin 12` (`V_1 = [9] ⊕ [3]`). -/
theorem transfer_sl2_chevalley :
    Statement.sl2E1 * Statement.sl2F1 - Statement.sl2F1 * Statement.sl2E1 = Statement.sl2H1 ∧
    Statement.sl2H1 * Statement.sl2E1 - Statement.sl2E1 * Statement.sl2H1 =
      (2 : ℤ) • Statement.sl2E1 ∧
    Statement.sl2H1 * Statement.sl2F1 - Statement.sl2F1 * Statement.sl2H1 =
      (-2 : ℤ) • Statement.sl2F1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [sum_fin12, sum_fin12]
      fin_cases i <;> decide
    · have h1 : ∑ k : Fin 12, Statement.sl2E1 i k * Statement.sl2F1 k j = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        unfold Statement.sl2E1 Statement.sl2F1
        split_ifs with ha hb
        · exfalso; exact hij (Fin.ext (by omega))
        · ring
        · ring
        · ring
      have h2 : ∑ k : Fin 12, Statement.sl2F1 i k * Statement.sl2E1 k j = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        unfold Statement.sl2E1 Statement.sl2F1
        split_ifs with ha hb
        · exfalso; exact hij (Fin.ext (by omega))
        · ring
        · ring
        · ring
      have h3 : Statement.sl2H1 i j = 0 := by
        unfold Statement.sl2H1; exact ite_eq_right hij
      rw [h1, h2, h3, sub_zero]
  · ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hL : ∑ k : Fin 12, Statement.sl2H1 i k * Statement.sl2E1 k j =
        Statement.v1Weight i * Statement.sl2E1 i j := by
      rw [Finset.sum_eq_single i]
      · simp [Statement.sl2H1]
      · intro k _ hki; simp [Statement.sl2H1, Ne.symm hki]
      · intro h; exact absurd (mem_univ i) h
    have hR : ∑ k : Fin 12, Statement.sl2E1 i k * Statement.sl2H1 k j =
        Statement.sl2E1 i j * Statement.v1Weight j := by
      rw [Finset.sum_eq_single j]
      · simp [Statement.sl2H1]
      · intro k _ hkj; simp [Statement.sl2H1, hkj]
      · intro h; exact absurd (mem_univ j) h
    rw [hL, hR]
    unfold Statement.sl2E1
    split_ifs with h
    · have hw : Statement.v1Weight i - Statement.v1Weight j = 2 := by
        unfold Statement.v1Weight
        have hij : (i.1 : ℤ) + 1 = (j.1 : ℤ) := by exact_mod_cast h.1
        split_ifs <;> omega
      linear_combination Statement.sl2E1Step j.1 * hw
    · ring
  · ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hL : ∑ k : Fin 12, Statement.sl2H1 i k * Statement.sl2F1 k j =
        Statement.v1Weight i * Statement.sl2F1 i j := by
      rw [Finset.sum_eq_single i]
      · simp [Statement.sl2H1]
      · intro k _ hki; simp [Statement.sl2H1, Ne.symm hki]
      · intro h; exact absurd (mem_univ i) h
    have hR : ∑ k : Fin 12, Statement.sl2F1 i k * Statement.sl2H1 k j =
        Statement.sl2F1 i j * Statement.v1Weight j := by
      rw [Finset.sum_eq_single j]
      · simp [Statement.sl2H1]
      · intro k _ hkj; simp [Statement.sl2H1, hkj]
      · intro h; exact absurd (mem_univ j) h
    rw [hL, hR]
    unfold Statement.sl2F1
    split_ifs with h
    · have hw : Statement.v1Weight i - Statement.v1Weight j = -2 := by
        unfold Statement.v1Weight
        have hji : (j.1 : ℤ) + 1 = (i.1 : ℤ) := by exact_mod_cast h.1
        split_ifs <;> omega
      linear_combination hw
    · ring

private def applyE1 {K : Type} [CommRing K] (f : Fin 12 → K) (i : Fin 12) : K :=
  if h : i.1 ≠ 8 ∧ i.1 + 1 < 12 then
    (Statement.sl2E1Step (i.1 + 1) : K) * f ⟨i.1 + 1, h.2⟩
  else 0

private def applyF1 {K : Type} [CommRing K] (f : Fin 12 → K) (i : Fin 12) : K :=
  if i.1 ≠ 0 ∧ i.1 ≠ 9 then
    f ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩
  else 0

private def applyE2 {K : Type} [CommRing K] (u : Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12) : K :=
  applyE1 (fun a => u (a, p.2)) p.1 + applyE1 (fun b => u (p.1, b)) p.2

private theorem applyE1_applyF1_comm {K : Type} [CommRing K] (f : Fin 12 → K) (i : Fin 12) :
    applyE1 (applyF1 f) i - applyF1 (applyE1 f) i = (Statement.v1Weight i : K) * f i := by
  fin_cases i <;>
    simp [applyE1, applyF1, Statement.sl2E1Step, Statement.v1Weight] <;> ring

private theorem applyE1_applyF1_cross {K : Type} [CommRing K] (u : Fin 12 × Fin 12 → K)
    (i j : Fin 12) :
    applyE1 (fun a => applyF1 (fun b => u (a, b)) j) i =
      applyF1 (fun b => applyE1 (fun a => u (a, b)) i) j := by
  unfold applyE1 applyF1
  split_ifs <;> simp

private theorem applyE2_applyF2_comm {K : Type} [CommRing K] (u : Fin 12 × Fin 12 → K)
    (p : Fin 12 × Fin 12) :
    applyE2 (Statement.applyF2 u) p - Statement.applyF2 (applyE2 u) p =
      ((Statement.v1Weight p.1 + Statement.v1Weight p.2 : ℤ) : K) * u p := by
  rcases p with ⟨i, j⟩
  have h1 := applyE1_applyF1_comm (fun a => u (a, j)) i
  have h2 := applyE1_applyF1_comm (fun b => u (i, b)) j
  have hF : ∀ a b, Statement.applyF2 u (a, b) =
      applyF1 (fun x => u (x, b)) a + applyF1 (fun y => u (a, y)) b := fun _ _ => rfl
  have hE1_add : ∀ (g₁ g₂ : Fin 12 → K) (k : Fin 12),
      applyE1 (fun x => g₁ x + g₂ x) k = applyE1 g₁ k + applyE1 g₂ k := by
    intro g₁ g₂ k; unfold applyE1; split_ifs <;> ring
  have hF1_add : ∀ (g₁ g₂ : Fin 12 → K) (k : Fin 12),
      applyF1 (fun x => g₁ x + g₂ x) k = applyF1 g₁ k + applyF1 g₂ k := by
    intro g₁ g₂ k; unfold applyF1; split_ifs <;> ring
  have hc1 := applyE1_applyF1_cross u i j
  have hc2 := applyE1_applyF1_cross (fun q => u (q.2, q.1)) j i
  change (applyE1 (fun a => applyF1 (fun x => u (x, j)) a + applyF1 (fun y => u (a, y)) j) i +
          applyE1 (fun b => applyF1 (fun x => u (x, b)) i + applyF1 (fun y => u (i, y)) b) j) -
         (applyF1 (fun a => applyE1 (fun x => u (x, j)) a + applyE1 (fun y => u (a, y)) j) i +
          applyF1 (fun b => applyE1 (fun x => u (x, b)) i + applyE1 (fun y => u (i, y)) b) j) =
         ((Statement.v1Weight i + Statement.v1Weight j : ℤ) : K) * u (i, j)
  rw [hE1_add, hE1_add, hF1_add, hF1_add, Int.cast_add]
  linear_combination h1 + h2 + hc1 + hc2

private theorem v1Weight_pred (i : Fin 12) (h0 : i.1 ≠ 0) (h9 : i.1 ≠ 9) :
    Statement.v1Weight ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ =
      Statement.v1Weight i + 2 := by
  fin_cases i <;> simp_all [Statement.v1Weight]

private theorem iterF2_weight {K : Type} [CommRing K] {u : Fin 12 × Fin 12 → K} {w : ℤ}
    (hw : ∀ q, u q ≠ 0 → Statement.v1Weight q.1 + Statement.v1Weight q.2 = w) :
    ∀ r : ℕ, ∀ q : Fin 12 × Fin 12,
      Statement.iterF2 r u q ≠ 0 →
        Statement.v1Weight q.1 + Statement.v1Weight q.2 = w - 2 * (r : ℤ) := by
  intro r
  induction r with
  | zero =>
    intro q hq
    simpa [Statement.iterF2] using hw q hq
  | succ r ih =>
    intro ⟨i, j⟩ hq
    simp only [Statement.iterF2, Statement.applyF2] at hq
    by_cases h1 : (if i.1 ≠ 0 ∧ i.1 ≠ 9 then
        Statement.iterF2 r u (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩, j) else 0) ≠ 0
    · split_ifs at h1 with hi
      · have hprev := ih _ h1
        dsimp only at hprev
        rw [v1Weight_pred i hi.1 hi.2] at hprev
        push_cast; omega
      · exact absurd rfl h1
    · rw [not_ne_iff] at h1
      rw [h1, zero_add] at hq
      split_ifs at hq with hj
      · have hprev := ih _ hq
        dsimp only at hprev
        rw [v1Weight_pred j hj.1 hj.2] at hprev
        push_cast; omega
      · exact absurd rfl hq

private theorem applyE2_iterF2 {K : Type} [CommRing K] {u : Fin 12 × Fin 12 → K} {d : ℕ}
    (hE : ∀ q, applyE2 u q = 0)
    (hw : ∀ q, u q ≠ 0 → Statement.v1Weight q.1 + Statement.v1Weight q.2 = (d : ℤ) - 1) :
    ∀ r : ℕ, ∀ q : Fin 12 × Fin 12,
      applyE2 (Statement.iterF2 (r + 1) u) q =
        (((r + 1 : ℕ) : K) * ((d : K) - ((r + 1 : ℕ) : K))) * Statement.iterF2 r u q := by
  intro r
  induction r with
  | zero =>
    intro q
    have hc := applyE2_applyF2_comm u q
    have hF0 : Statement.applyF2 (applyE2 u) q = 0 := by
      simp [Statement.applyF2, hE]
    rw [hF0, sub_zero] at hc
    change applyE2 (Statement.applyF2 u) q = _
    rw [hc]
    by_cases hq : u q = 0
    · simp [Statement.iterF2, hq]
    · rw [hw q hq]
      change (((d : ℤ) - 1 : ℤ) : K) * u q =
        (((0 + 1 : ℕ) : K) * ((d : K) - ((0 + 1 : ℕ) : K))) * u q
      push_cast; ring
  | succ r ih =>
    intro q
    have hc := applyE2_applyF2_comm (Statement.iterF2 (r + 1) u) q
    have hF_ih : Statement.applyF2 (applyE2 (Statement.iterF2 (r + 1) u)) q =
        (((r + 1 : ℕ) : K) * ((d : K) - ((r + 1 : ℕ) : K))) *
          Statement.iterF2 (r + 1) u q := by
      change Statement.applyF2 (applyE2 (Statement.iterF2 (r + 1) u)) q =
        (((r + 1 : ℕ) : K) * ((d : K) - ((r + 1 : ℕ) : K))) *
          Statement.applyF2 (Statement.iterF2 r u) q
      unfold Statement.applyF2
      simp only [ih]
      split_ifs <;> ring
    change applyE2 (Statement.applyF2 (Statement.iterF2 (r + 1) u)) q = _
    have heq : applyE2 (Statement.applyF2 (Statement.iterF2 (r + 1) u)) q =
        Statement.applyF2 (applyE2 (Statement.iterF2 (r + 1) u)) q +
          ((Statement.v1Weight q.1 + Statement.v1Weight q.2 : ℤ) : K) *
            Statement.iterF2 (r + 1) u q := eq_add_of_sub_eq' hc
    rw [heq, hF_ih]
    by_cases hq : Statement.iterF2 (r + 1) u q = 0
    · simp [hq]
    · rw [iterF2_weight hw (r + 1) q hq]
      push_cast
      ring

private theorem applyE2_castZ {K : Type} [CommRing K] (u : Fin 12 × Fin 12 → ℤ)
    (q : Fin 12 × Fin 12) :
    applyE2 (fun x => (u x : K)) q = ((applyE2 u q : ℤ) : K) := by
  unfold applyE2 applyE1
  push_cast
  split_ifs <;> simp

private theorem applyE2_add {K : Type} [CommRing K] (u v : Fin 12 × Fin 12 → K)
    (q : Fin 12 × Fin 12) :
    applyE2 (fun x => u x + v x) q = applyE2 u q + applyE2 v q := by
  unfold applyE2 applyE1
  split_ifs <;> ring

private theorem applyE2_smul {K : Type} [CommRing K] (c : K) (u : Fin 12 × Fin 12 → K)
    (q : Fin 12 × Fin 12) :
    applyE2 (fun x => c * u x) q = c * applyE2 u q := by
  unfold applyE2 applyE1
  split_ifs <;> ring

private def u13Z : Fin 12 × Fin 12 → ℤ := Statement.relHW13
private def u11Z_44 : Fin 12 × Fin 12 → ℤ := Statement.relHW11 1 0 0
private def u11Z_41 : Fin 12 × Fin 12 → ℤ := Statement.relHW11 0 1 0
private def u11Z_14 : Fin 12 × Fin 12 → ℤ := Statement.relHW11 0 0 1
private def u7Z_44 : Fin 12 × Fin 12 → ℤ := Statement.relHW7 1 0 0
private def u7Z_41 : Fin 12 × Fin 12 → ℤ := Statement.relHW7 0 1 0
private def u7Z_14 : Fin 12 × Fin 12 → ℤ := Statement.relHW7 0 0 1
private def u5Z_44 : Fin 12 × Fin 12 → ℤ := Statement.relHW5 1 0
private def u5Z_11 : Fin 12 × Fin 12 → ℤ := Statement.relHW5 0 1

private theorem forall_fin12_pair (P : Fin 12 × Fin 12 → Prop)
    (h : ∀ i ∈ Finset.range 12, ∀ j ∈ Finset.range 12,
      if hi : i < 12 then if hj : j < 12 then P (⟨i, hi⟩, ⟨j, hj⟩) else True else True) :
    ∀ q : Fin 12 × Fin 12, P q := by
  intro ⟨i, j⟩
  have h' := h i.1 (Finset.mem_range.mpr i.2) j.1 (Finset.mem_range.mpr j.2)
  rw [dite_eq_left i.2, dite_eq_left j.2] at h'
  exact h'

private theorem u13Z_hw : ∀ q : Fin 12 × Fin 12, applyE2 u13Z q = 0 := by
  apply forall_fin12_pair; decide
private theorem u11Z_44_hw : ∀ q : Fin 12 × Fin 12, applyE2 u11Z_44 q = 0 := by
  apply forall_fin12_pair; decide
private theorem u11Z_41_hw : ∀ q : Fin 12 × Fin 12, applyE2 u11Z_41 q = 0 := by
  apply forall_fin12_pair; decide
private theorem u11Z_14_hw : ∀ q : Fin 12 × Fin 12, applyE2 u11Z_14 q = 0 := by
  apply forall_fin12_pair; decide
private theorem u7Z_44_hw : ∀ q : Fin 12 × Fin 12, applyE2 u7Z_44 q = 0 := by
  apply forall_fin12_pair; decide
private theorem u7Z_41_hw : ∀ q : Fin 12 × Fin 12, applyE2 u7Z_41 q = 0 := by
  apply forall_fin12_pair; decide
private theorem u7Z_14_hw : ∀ q : Fin 12 × Fin 12, applyE2 u7Z_14 q = 0 := by
  apply forall_fin12_pair; decide
private theorem u5Z_44_hw : ∀ q : Fin 12 × Fin 12, applyE2 u5Z_44 q = 0 := by
  apply forall_fin12_pair; decide
private theorem u5Z_11_hw : ∀ q : Fin 12 × Fin 12, applyE2 u5Z_11 q = 0 := by
  apply forall_fin12_pair; decide

private theorem u13Z_wt : ∀ q : Fin 12 × Fin 12, u13Z q ≠ 0 →
    Statement.v1Weight q.1 + Statement.v1Weight q.2 = 12 := by
  apply forall_fin12_pair; decide
private theorem u11Z_wt : ∀ q : Fin 12 × Fin 12,
    (u11Z_44 q ≠ 0 ∨ u11Z_41 q ≠ 0 ∨ u11Z_14 q ≠ 0) →
    Statement.v1Weight q.1 + Statement.v1Weight q.2 = 10 := by
  apply forall_fin12_pair; decide
private theorem u7Z_wt : ∀ q : Fin 12 × Fin 12,
    (u7Z_44 q ≠ 0 ∨ u7Z_41 q ≠ 0 ∨ u7Z_14 q ≠ 0) →
    Statement.v1Weight q.1 + Statement.v1Weight q.2 = 6 := by
  apply forall_fin12_pair; decide
private theorem u5Z_wt : ∀ q : Fin 12 × Fin 12,
    (u5Z_44 q ≠ 0 ∨ u5Z_11 q ≠ 0) →
    Statement.v1Weight q.1 + Statement.v1Weight q.2 = 4 := by
  apply forall_fin12_pair; decide

private theorem relHW13_eq_cast {K : Type} [CommRing K] :
    (Statement.relHW13 : Fin 12 × Fin 12 → K) = fun q => (u13Z q : K) := by
  funext ⟨i, j⟩
  have h0 : (0 : K) = ((0 : ℤ) : K) := by simp
  fin_cases i <;> fin_cases j <;>
    first
    | exact h0
    | (dsimp only [Statement.relHW13, u13Z]; push_cast; ring)

private theorem relHW11_eq_lin {K : Type} [CommRing K] (a0 a1 a2 : K) :
    Statement.relHW11 a0 a1 a2 =
      fun q => a0 * (u11Z_44 q : K) + (a1 * (u11Z_41 q : K) + a2 * (u11Z_14 q : K)) := by
  funext ⟨i, j⟩
  have h0 : (0 : K) = a0 * ((0 : ℤ) : K) + (a1 * ((0 : ℤ) : K) + a2 * ((0 : ℤ) : K)) := by simp
  fin_cases i <;> fin_cases j <;>
    first
    | exact h0
    | (dsimp only [Statement.relHW11, u11Z_44, u11Z_41, u11Z_14]; push_cast; ring)

private theorem relHW7_eq_lin {K : Type} [CommRing K] (b0 b1 b2 : K) :
    Statement.relHW7 b0 b1 b2 =
      fun q => b0 * (u7Z_44 q : K) + (b1 * (u7Z_41 q : K) + b2 * (u7Z_14 q : K)) := by
  funext ⟨i, j⟩
  have h0 : (0 : K) = b0 * ((0 : ℤ) : K) + (b1 * ((0 : ℤ) : K) + b2 * ((0 : ℤ) : K)) := by simp
  fin_cases i <;> fin_cases j <;>
    first
    | exact h0
    | (dsimp only [Statement.relHW7, u7Z_44, u7Z_41, u7Z_14]; push_cast; ring)

private theorem relHW5_eq_lin {K : Type} [CommRing K] (c0 c1 : K) :
    Statement.relHW5 c0 c1 = fun q => c0 * (u5Z_44 q : K) + c1 * (u5Z_11 q : K) := by
  funext ⟨i, j⟩
  have h0 : (0 : K) = c0 * ((0 : ℤ) : K) + c1 * ((0 : ℤ) : K) := by simp
  fin_cases i <;> fin_cases j <;>
    first
    | exact h0
    | (dsimp only [Statement.relHW5, u5Z_44, u5Z_11]; push_cast; ring)

private theorem relHW13_hw_wt {K : Type} [CommRing K] :
    (∀ q, applyE2 (Statement.relHW13 : Fin 12 × Fin 12 → K) q = 0) ∧
    (∀ q, (Statement.relHW13 : Fin 12 × Fin 12 → K) q ≠ 0 →
      Statement.v1Weight q.1 + Statement.v1Weight q.2 = ((13 : ℕ) : ℤ) - 1) := by
  rw [relHW13_eq_cast]
  refine ⟨fun q => by rw [applyE2_castZ, u13Z_hw q, Int.cast_zero], fun q hq => ?_⟩
  exact u13Z_wt q (fun h0 => hq (by dsimp only; rw [h0, Int.cast_zero]))

private theorem relHW11_hw_wt {K : Type} [CommRing K] (a0 a1 a2 : K) :
    (∀ q, applyE2 (Statement.relHW11 a0 a1 a2) q = 0) ∧
    (∀ q, Statement.relHW11 a0 a1 a2 q ≠ 0 →
      Statement.v1Weight q.1 + Statement.v1Weight q.2 = ((11 : ℕ) : ℤ) - 1) := by
  rw [relHW11_eq_lin]
  refine ⟨fun q => by
    rw [applyE2_add, applyE2_add, applyE2_smul, applyE2_smul, applyE2_smul,
      applyE2_castZ, applyE2_castZ, applyE2_castZ, u11Z_44_hw, u11Z_41_hw, u11Z_14_hw]
    simp, fun q hq => ?_⟩
  apply u11Z_wt q
  by_cases h1 : u11Z_44 q ≠ 0
  · exact Or.inl h1
  · by_cases h2 : u11Z_41 q ≠ 0
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : u11Z_14 q ≠ 0
      · exact Or.inr (Or.inr h3)
      · rw [not_ne_iff] at h1 h2 h3
        exfalso; apply hq; simp [h1, h2, h3]

private theorem relHW7_hw_wt {K : Type} [CommRing K] (b0 b1 b2 : K) :
    (∀ q, applyE2 (Statement.relHW7 b0 b1 b2) q = 0) ∧
    (∀ q, Statement.relHW7 b0 b1 b2 q ≠ 0 →
      Statement.v1Weight q.1 + Statement.v1Weight q.2 = ((7 : ℕ) : ℤ) - 1) := by
  rw [relHW7_eq_lin]
  refine ⟨fun q => by
    rw [applyE2_add, applyE2_add, applyE2_smul, applyE2_smul, applyE2_smul,
      applyE2_castZ, applyE2_castZ, applyE2_castZ, u7Z_44_hw, u7Z_41_hw, u7Z_14_hw]
    simp, fun q hq => ?_⟩
  apply u7Z_wt q
  by_cases h1 : u7Z_44 q ≠ 0
  · exact Or.inl h1
  · by_cases h2 : u7Z_41 q ≠ 0
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : u7Z_14 q ≠ 0
      · exact Or.inr (Or.inr h3)
      · rw [not_ne_iff] at h1 h2 h3
        exfalso; apply hq; simp [h1, h2, h3]

private theorem relHW5_hw_wt {K : Type} [CommRing K] (c0 c1 : K) :
    (∀ q, applyE2 (Statement.relHW5 c0 c1) q = 0) ∧
    (∀ q, Statement.relHW5 c0 c1 q ≠ 0 →
      Statement.v1Weight q.1 + Statement.v1Weight q.2 = ((5 : ℕ) : ℤ) - 1) := by
  rw [relHW5_eq_lin]
  refine ⟨fun q => by
    rw [applyE2_add, applyE2_smul, applyE2_smul, applyE2_castZ, applyE2_castZ,
      u5Z_44_hw, u5Z_11_hw]
    simp, fun q hq => ?_⟩
  apply u5Z_wt q
  by_cases h1 : u5Z_44 q ≠ 0
  · exact Or.inl h1
  · by_cases h2 : u5Z_11 q ≠ 0
    · exact Or.inr h2
    · rw [not_ne_iff] at h1 h2
      exfalso; apply hq; simp [h1, h2]

private theorem iterF2_zero {K : Type} [CommRing K] (u : Fin 12 × Fin 12 → K) :
    Statement.iterF2 0 u = u := rfl

private theorem applyE3_add {K : Type} [CommRing K]
    (s t : Fin 12 × Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.applyE3 (fun x => s x + t x) p = Statement.applyE3 s p + Statement.applyE3 t p := by
  unfold Statement.applyE3
  split_ifs <;> ring

private theorem applyE3_zero {K : Type} [CommRing K] (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.applyE3 (fun _ => (0 : K)) p = 0 := by
  simp [Statement.applyE3]

private theorem applyE3_term_RV {K : Type} [CommRing K]
    (u : Fin 12 × Fin 12 → K) (r v : ℕ) (c : ℤ) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.applyE3 (fun q => if q.2.2.1 = v then (c : K) * Statement.iterF2 r u (q.1, q.2.1) else 0) p =
      (if p.2.2.1 = v then (c : K) * applyE2 (Statement.iterF2 r u) (p.1, p.2.1) else 0) +
      (if p.2.2.1 ≠ 8 ∧ p.2.2.1 + 1 < 12 ∧ p.2.2.1 + 1 = v then
        ((c * Statement.sl2E1Step v : ℤ) : K) * Statement.iterF2 r u (p.1, p.2.1)
      else 0) := by
  unfold Statement.applyE3 applyE2 applyE1
  dsimp only
  have ht1 : (if h1 : p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 then
        (Statement.sl2E1Step (p.1.1 + 1) : K) *
          (if p.2.2.1 = v then (c : K) * Statement.iterF2 r u (⟨p.1.1 + 1, h1.2⟩, p.2.1) else 0)
      else 0) =
      if p.2.2.1 = v then (c : K) * (if h1 : p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 then
        (Statement.sl2E1Step (p.1.1 + 1) : K) * Statement.iterF2 r u (⟨p.1.1 + 1, h1.2⟩, p.2.1)
      else 0) else 0 := by
    by_cases hv : p.2.2.1 = v
    · simp only [hv, ↓reduceIte]
      split_ifs <;> ring
    · simp only [hv, ↓reduceIte, mul_zero]; split_ifs <;> rfl
  have ht2 : (if h2 : p.2.1.1 ≠ 8 ∧ p.2.1.1 + 1 < 12 then
        (Statement.sl2E1Step (p.2.1.1 + 1) : K) *
          (if p.2.2.1 = v then (c : K) * Statement.iterF2 r u (p.1, ⟨p.2.1.1 + 1, h2.2⟩) else 0)
      else 0) =
      if p.2.2.1 = v then (c : K) * (if h2 : p.2.1.1 ≠ 8 ∧ p.2.1.1 + 1 < 12 then
        (Statement.sl2E1Step (p.2.1.1 + 1) : K) * Statement.iterF2 r u (p.1, ⟨p.2.1.1 + 1, h2.2⟩)
      else 0) else 0 := by
    by_cases hv : p.2.2.1 = v
    · simp only [hv, ↓reduceIte]
      split_ifs <;> ring
    · simp only [hv, ↓reduceIte, mul_zero]; split_ifs <;> rfl
  have ht3 : (if h3 : p.2.2.1 ≠ 8 ∧ p.2.2.1 + 1 < 12 then
        (Statement.sl2E1Step (p.2.2.1 + 1) : K) *
          (if p.2.2.1 + 1 = v then (c : K) * Statement.iterF2 r u (p.1, p.2.1) else 0)
      else 0) =
      if p.2.2.1 ≠ 8 ∧ p.2.2.1 + 1 < 12 ∧ p.2.2.1 + 1 = v then
        ((c * Statement.sl2E1Step v : ℤ) : K) * Statement.iterF2 r u (p.1, p.2.1)
      else 0 := by
    by_cases h3 : p.2.2.1 ≠ 8 ∧ p.2.2.1 + 1 < 12
    · by_cases hv1 : p.2.2.1 + 1 = v
      · have hc : p.2.2.1 ≠ 8 ∧ p.2.2.1 + 1 < 12 ∧ p.2.2.1 + 1 = v := ⟨h3.1, h3.2, hv1⟩
        split_ifs
        rw [hv1, Int.cast_mul]; ring
      · have hc : ¬ (p.2.2.1 ≠ 8 ∧ p.2.2.1 + 1 < 12 ∧ p.2.2.1 + 1 = v) := fun h => hv1 h.2.2
        split_ifs; ring
    · have hc : ¬ (p.2.2.1 ≠ 8 ∧ p.2.2.1 + 1 < 12 ∧ p.2.2.1 + 1 = v) := fun h => h3 ⟨h.1, h.2.1⟩
      split_ifs; rfl
  rw [ht1, ht2, ht3]
  by_cases hv : p.2.2.1 = v <;> simp only [hv, ↓reduceIte] <;> ring

private theorem applyE3_term_VR {K : Type} [CommRing K]
    (u : Fin 12 × Fin 12 → K) (v r : ℕ) (c : ℤ) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.applyE3 (fun q => if q.1.1 = v then (c : K) * Statement.iterF2 r u (q.2.1, q.2.2) else 0) p =
      (if p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 ∧ p.1.1 + 1 = v then
        ((c * Statement.sl2E1Step v : ℤ) : K) * Statement.iterF2 r u (p.2.1, p.2.2)
      else 0) +
      (if p.1.1 = v then (c : K) * applyE2 (Statement.iterF2 r u) (p.2.1, p.2.2) else 0) := by
  unfold Statement.applyE3 applyE2 applyE1
  dsimp only
  have ht1 : (if h1 : p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 then
        (Statement.sl2E1Step (p.1.1 + 1) : K) *
          (if p.1.1 + 1 = v then (c : K) * Statement.iterF2 r u (p.2.1, p.2.2) else 0)
      else 0) =
      if p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 ∧ p.1.1 + 1 = v then
        ((c * Statement.sl2E1Step v : ℤ) : K) * Statement.iterF2 r u (p.2.1, p.2.2)
      else 0 := by
    by_cases h1 : p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12
    · by_cases hv1 : p.1.1 + 1 = v
      · have hc : p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 ∧ p.1.1 + 1 = v := ⟨h1.1, h1.2, hv1⟩
        split_ifs
        rw [hv1, Int.cast_mul]; ring
      · have hc : ¬ (p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 ∧ p.1.1 + 1 = v) := fun h => hv1 h.2.2
        split_ifs; ring
    · have hc : ¬ (p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 ∧ p.1.1 + 1 = v) := fun h => h1 ⟨h.1, h.2.1⟩
      split_ifs; rfl
  have ht2 : (if h2 : p.2.1.1 ≠ 8 ∧ p.2.1.1 + 1 < 12 then
        (Statement.sl2E1Step (p.2.1.1 + 1) : K) *
          (if p.1.1 = v then (c : K) * Statement.iterF2 r u (⟨p.2.1.1 + 1, h2.2⟩, p.2.2) else 0)
      else 0) =
      if p.1.1 = v then (c : K) * (if h2 : p.2.1.1 ≠ 8 ∧ p.2.1.1 + 1 < 12 then
        (Statement.sl2E1Step (p.2.1.1 + 1) : K) * Statement.iterF2 r u (⟨p.2.1.1 + 1, h2.2⟩, p.2.2)
      else 0) else 0 := by
    by_cases hv : p.1.1 = v
    · simp only [hv, ↓reduceIte]
      split_ifs <;> ring
    · simp only [hv, ↓reduceIte, mul_zero]; split_ifs <;> rfl
  have ht3 : (if h3 : p.2.2.1 ≠ 8 ∧ p.2.2.1 + 1 < 12 then
        (Statement.sl2E1Step (p.2.2.1 + 1) : K) *
          (if p.1.1 = v then (c : K) * Statement.iterF2 r u (p.2.1, ⟨p.2.2.1 + 1, h3.2⟩) else 0)
      else 0) =
      if p.1.1 = v then (c : K) * (if h3 : p.2.2.1 ≠ 8 ∧ p.2.2.1 + 1 < 12 then
        (Statement.sl2E1Step (p.2.2.1 + 1) : K) * Statement.iterF2 r u (p.2.1, ⟨p.2.2.1 + 1, h3.2⟩)
      else 0) else 0 := by
    by_cases hv : p.1.1 = v
    · simp only [hv, ↓reduceIte]
      split_ifs <;> ring
    · simp only [hv, ↓reduceIte, mul_zero]; split_ifs <;> rfl
  rw [ht1, ht2, ht3]
  by_cases hv : p.1.1 = v <;> simp only [hv, ↓reduceIte] <;> ring

private theorem applyE3_tensorCG_RV_cons {K : Type} [CommRing K]
    (t : ℕ × ℕ × ℤ) (ts : List (ℕ × ℕ × ℤ)) (u : Fin 12 × Fin 12 → K)
    (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.applyE3 (Statement.tensorCG_RV (t :: ts) u) p =
      Statement.applyE3 (fun q => if q.2.2.1 = t.2.1 then (t.2.2 : K) * Statement.iterF2 t.1 u (q.1, q.2.1) else 0) p +
      Statement.applyE3 (Statement.tensorCG_RV ts u) p := by
  have hfn : Statement.tensorCG_RV (t :: ts) u =
      fun q => (if q.2.2.1 = t.2.1 then (t.2.2 : K) * Statement.iterF2 t.1 u (q.1, q.2.1) else 0) +
        Statement.tensorCG_RV ts u q := by
    funext q; simp [Statement.tensorCG_RV]
  rw [hfn, applyE3_add]

private theorem applyE3_tensorCG_VR_cons {K : Type} [CommRing K]
    (t : ℕ × ℕ × ℤ) (ts : List (ℕ × ℕ × ℤ)) (u : Fin 12 × Fin 12 → K)
    (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.applyE3 (Statement.tensorCG_VR (t :: ts) u) p =
      Statement.applyE3 (fun q => if q.1.1 = t.1 then (t.2.2 : K) * Statement.iterF2 t.2.1 u (q.2.1, q.2.2) else 0) p +
      Statement.applyE3 (Statement.tensorCG_VR ts u) p := by
  have hfn : Statement.tensorCG_VR (t :: ts) u =
      fun q => (if q.1.1 = t.1 then (t.2.2 : K) * Statement.iterF2 t.2.1 u (q.2.1, q.2.2) else 0) +
        Statement.tensorCG_VR ts u q := by
    funext q; simp [Statement.tensorCG_VR]
  rw [hfn, applyE3_add]

private theorem rv_cond_eq (k : Fin 12) (v : ℕ) (hv : v < 12) (hv0 : v ≠ 0) (hv9 : v ≠ 9) :
    (k.1 ≠ 8 ∧ k.1 + 1 < 12 ∧ k.1 + 1 = v) ↔ k.1 = v - 1 := by
  omega

private theorem rv_cond_false (k : Fin 12) (v : ℕ) (hv : v = 0 ∨ v = 9) :
    ¬ (k.1 ≠ 8 ∧ k.1 + 1 < 12 ∧ k.1 + 1 = v) := by
  omega

private def IsValidRVChain (d : ℕ) : List (ℕ × ℕ × ℤ) → Prop
  | [] => False
  | [(_, v, _)] => v = 0 ∨ v = 9
  | (r, v, c) :: (r', v', c') :: rest =>
      v < 12 ∧ v ≠ 0 ∧ v ≠ 9 ∧ r' = r + 1 ∧ v' = v - 1 ∧
      c * Statement.sl2E1Step v + c' * (((r + 1 : ℕ) : ℤ) * ((d : ℤ) - ((r + 1 : ℕ) : ℤ))) = 0 ∧
      IsValidRVChain d ((r', v', c') :: rest)

private theorem applyE3_tensorCG_RV_chain {K : Type} [CommRing K]
    {u : Fin 12 × Fin 12 → K} {d : ℕ}
    (hE : ∀ q, applyE2 u q = 0)
    (hw : ∀ q, u q ≠ 0 → Statement.v1Weight q.1 + Statement.v1Weight q.2 = (d : ℤ) - 1) :
    ∀ (r v : ℕ) (c : ℤ) (rest : List (ℕ × ℕ × ℤ)),
      IsValidRVChain d ((r, v, c) :: rest) →
      ∀ p : Fin 12 × Fin 12 × Fin 12,
        Statement.applyE3 (Statement.tensorCG_RV ((r, v, c) :: rest) u) p =
          if p.2.2.1 = v then (c : K) * applyE2 (Statement.iterF2 r u) (p.1, p.2.1) else 0 := by
  intro r v c rest
  induction rest generalizing r v c with
  | nil =>
    intro hchain p
    have hnil : Statement.applyE3 (Statement.tensorCG_RV [] u) p = 0 := by
      change Statement.applyE3 (fun _ => (0 : K)) p = 0; exact applyE3_zero p
    rw [applyE3_tensorCG_RV_cons]; dsimp only
    rw [hnil, add_zero, applyE3_term_RV, ite_eq_right (rv_cond_false p.2.2 v hchain), add_zero]
  | cons t' rest' ih =>
    rcases t' with ⟨r', v', c'⟩
    intro hchain p
    rcases hchain with ⟨hv, hv0, hv9, hr', hv', hbal, hrest⟩
    rw [applyE3_tensorCG_RV_cons]; dsimp only
    rw [applyE3_term_RV, ih r' v' c' hrest p]
    subst hr'
    subst hv'
    simp only [rv_cond_eq p.2.2 v hv hv0 hv9]
    rw [applyE2_iterF2 hE hw r (p.1, p.2.1)]
    have hbalK : ((c * Statement.sl2E1Step v : ℤ) : K) +
        (c' : K) * (((r + 1 : ℕ) : K) * ((d : K) - ((r + 1 : ℕ) : K))) = 0 := by
      have hcast : ((c * Statement.sl2E1Step v +
          c' * (((r + 1 : ℕ) : ℤ) * ((d : ℤ) - ((r + 1 : ℕ) : ℤ))) : ℤ) : K) = 0 := by
        rw [hbal, Int.cast_zero]
      push_cast at hcast ⊢
      linear_combination hcast
    by_cases hcond : p.2.2.1 = v - 1
    · simp only [hcond, ↓reduceIte]
      linear_combination Statement.iterF2 r u (p.1, p.2.1) * hbalK
    · simp only [hcond, ↓reduceIte, add_zero]

private theorem applyE3_tensorCG_RV_eq_zero {K : Type} [CommRing K]
    {u : Fin 12 × Fin 12 → K} {d : ℕ}
    (hE : ∀ q, applyE2 u q = 0)
    (hw : ∀ q, u q ≠ 0 → Statement.v1Weight q.1 + Statement.v1Weight q.2 = (d : ℤ) - 1)
    {v : ℕ} {c : ℤ} {rest : List (ℕ × ℕ × ℤ)}
    (hchain : IsValidRVChain d ((0, v, c) :: rest)) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.applyE3 (Statement.tensorCG_RV ((0, v, c) :: rest) u) p = 0 := by
  rw [applyE3_tensorCG_RV_chain hE hw 0 v c rest hchain p, iterF2_zero, hE, mul_zero, ite_self]

private def IsValidVRChain (d : ℕ) : List (ℕ × ℕ × ℤ) → Prop
  | [] => False
  | [(_, r, _)] => r = 0
  | (v, r, c) :: (v', r', c') :: rest =>
      v' = v + 1 ∧ v' < 12 ∧ v' ≠ 0 ∧ v' ≠ 9 ∧ r = r' + 1 ∧
      c * (((r' + 1 : ℕ) : ℤ) * ((d : ℤ) - ((r' + 1 : ℕ) : ℤ))) + c' * Statement.sl2E1Step v' = 0 ∧
      IsValidVRChain d ((v', r', c') :: rest)

private theorem applyE3_tensorCG_VR_chain {K : Type} [CommRing K]
    {u : Fin 12 × Fin 12 → K} {d : ℕ}
    (hE : ∀ q, applyE2 u q = 0)
    (hw : ∀ q, u q ≠ 0 → Statement.v1Weight q.1 + Statement.v1Weight q.2 = (d : ℤ) - 1) :
    ∀ (v r : ℕ) (c : ℤ) (rest : List (ℕ × ℕ × ℤ)),
      IsValidVRChain d ((v, r, c) :: rest) →
      ∀ p : Fin 12 × Fin 12 × Fin 12,
        Statement.applyE3 (Statement.tensorCG_VR ((v, r, c) :: rest) u) p =
          if p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 ∧ p.1.1 + 1 = v then
            ((c * Statement.sl2E1Step v : ℤ) : K) * Statement.iterF2 r u (p.2.1, p.2.2)
          else 0 := by
  intro v r c rest
  induction rest generalizing v r c with
  | nil =>
    intro hchain p
    have hnil : Statement.applyE3 (Statement.tensorCG_VR [] u) p = 0 := by
      change Statement.applyE3 (fun _ => (0 : K)) p = 0; exact applyE3_zero p
    rw [applyE3_tensorCG_VR_cons]; dsimp only
    rw [hnil, add_zero, applyE3_term_VR, hchain, iterF2_zero, hE, mul_zero, ite_self, add_zero]
  | cons t' rest' ih =>
    rcases t' with ⟨v', r', c'⟩
    intro hchain p
    rcases hchain with ⟨hv', hv'lt, hv'0, hv'9, hr, hbal, hrest⟩
    rw [applyE3_tensorCG_VR_cons]; dsimp only
    rw [applyE3_term_VR, ih v' r' c' hrest p]
    simp only [rv_cond_eq p.1 v' hv'lt hv'0 hv'9]
    have hv'sub : v' - 1 = v := by omega
    rw [hv'sub, hr, applyE2_iterF2 hE hw r' (p.2.1, p.2.2)]
    have hbalK : (c : K) * (((r' + 1 : ℕ) : K) * ((d : K) - ((r' + 1 : ℕ) : K))) +
        ((c' * Statement.sl2E1Step v' : ℤ) : K) = 0 := by
      have hcast : ((c * (((r' + 1 : ℕ) : ℤ) * ((d : ℤ) - ((r' + 1 : ℕ) : ℤ))) +
          c' * Statement.sl2E1Step v' : ℤ) : K) = 0 := by
        rw [hbal, Int.cast_zero]
      push_cast at hcast ⊢
      linear_combination hcast
    by_cases hcond : p.1.1 = v
    · simp only [hcond, ↓reduceIte]
      linear_combination Statement.iterF2 r' u (p.2.1, p.2.2) * hbalK
    · simp only [hcond, ↓reduceIte, add_zero]

private theorem applyE3_tensorCG_VR_eq_zero {K : Type} [CommRing K]
    {u : Fin 12 × Fin 12 → K} {d : ℕ}
    (hE : ∀ q, applyE2 u q = 0)
    (hw : ∀ q, u q ≠ 0 → Statement.v1Weight q.1 + Statement.v1Weight q.2 = (d : ℤ) - 1)
    {v r : ℕ} {c : ℤ} {rest : List (ℕ × ℕ × ℤ)}
    (hv : v = 0 ∨ v = 9)
    (hchain : IsValidVRChain d ((v, r, c) :: rest)) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.applyE3 (Statement.tensorCG_VR ((v, r, c) :: rest) u) p = 0 := by
  rw [applyE3_tensorCG_VR_chain hE hw v r c rest hchain p, ite_eq_right (rv_cond_false p.1 v hv)]

private def IsValidRVWeight (d : ℕ) : List (ℕ × ℕ × ℤ) → Prop
  | [] => True
  | (r, v, _) :: rest =>
      (v < 12 ∧ (d : ℤ) - 1 - 2 * (r : ℤ) +
        (if v < 9 then 8 - 2 * (v : ℤ) else 2 - 2 * ((v : ℤ) - 9)) = 10) ∧
      IsValidRVWeight d rest

private def IsValidVRWeight (d : ℕ) : List (ℕ × ℕ × ℤ) → Prop
  | [] => True
  | (v, r, _) :: rest =>
      (v < 12 ∧ (if v < 9 then 8 - 2 * (v : ℤ) else 2 - 2 * ((v : ℤ) - 9)) +
        ((d : ℤ) - 1 - 2 * (r : ℤ)) = 10) ∧
      IsValidVRWeight d rest

private theorem tensorCG_RV_weight {K : Type} [CommRing K] {u : Fin 12 × Fin 12 → K} {d : ℕ}
    (hw : ∀ q, u q ≠ 0 → Statement.v1Weight q.1 + Statement.v1Weight q.2 = (d : ℤ) - 1)
    (terms : List (ℕ × ℕ × ℤ))
    (ht : IsValidRVWeight d terms)
    (p : Fin 12 × Fin 12 × Fin 12) (hp : Statement.tensorCG_RV terms u p ≠ 0) :
    Statement.v1Weight p.1 + Statement.v1Weight p.2.1 + Statement.v1Weight p.2.2 = 10 := by
  induction terms with
  | nil => simp [Statement.tensorCG_RV] at hp
  | cons t ts ih =>
    rcases t with ⟨r, v, c⟩
    rcases ht with ⟨⟨hv, hsum⟩, hrest⟩
    simp only [Statement.tensorCG_RV, List.map_cons, List.sum_cons] at hp
    by_cases h1 : (if p.2.2.1 = v then (c : K) * Statement.iterF2 r u (p.1, p.2.1) else 0) ≠ 0
    · split_ifs at h1 with hk
      · have hfu : Statement.iterF2 r u (p.1, p.2.1) ≠ 0 := right_ne_zero_of_mul h1
        have hwt2 := iterF2_weight hw r (p.1, p.2.1) hfu
        have hpeq : p.2.2 = ⟨v, hv⟩ := Fin.ext hk
        have hvw : Statement.v1Weight p.2.2 =
            if v < 9 then 8 - 2 * (v : ℤ) else 2 - 2 * ((v : ℤ) - 9) := by
          rw [hpeq]; rfl
        rw [hvw, hwt2]; exact hsum
      · exact absurd rfl h1
    · rw [not_ne_iff] at h1
      rw [h1, zero_add] at hp
      exact ih hrest hp

private theorem tensorCG_VR_weight {K : Type} [CommRing K] {u : Fin 12 × Fin 12 → K} {d : ℕ}
    (hw : ∀ q, u q ≠ 0 → Statement.v1Weight q.1 + Statement.v1Weight q.2 = (d : ℤ) - 1)
    (terms : List (ℕ × ℕ × ℤ))
    (ht : IsValidVRWeight d terms)
    (p : Fin 12 × Fin 12 × Fin 12) (hp : Statement.tensorCG_VR terms u p ≠ 0) :
    Statement.v1Weight p.1 + Statement.v1Weight p.2.1 + Statement.v1Weight p.2.2 = 10 := by
  induction terms with
  | nil => simp [Statement.tensorCG_VR] at hp
  | cons t ts ih =>
    rcases t with ⟨v, r, c⟩
    rcases ht with ⟨⟨hv, hsum⟩, hrest⟩
    simp only [Statement.tensorCG_VR, List.map_cons, List.sum_cons] at hp
    by_cases h1 : (if p.1.1 = v then (c : K) * Statement.iterF2 r u (p.2.1, p.2.2) else 0) ≠ 0
    · split_ifs at h1 with hk
      · have hfu : Statement.iterF2 r u (p.2.1, p.2.2) ≠ 0 := right_ne_zero_of_mul h1
        have hwt2 := iterF2_weight hw r (p.2.1, p.2.2) hfu
        have hpeq : p.1 = ⟨v, hv⟩ := Fin.ext hk
        have hvw : Statement.v1Weight p.1 =
            if v < 9 then 8 - 2 * (v : ℤ) else 2 - 2 * ((v : ℤ) - 9) := by
          rw [hpeq]; rfl
        rw [hvw]; linarith
      · exact absurd rfl h1
    · rw [not_ne_iff] at h1
      rw [h1, zero_add] at hp
      exact ih hrest hp

/-- Over every commutative ring `K` and every parameter tuple, all twelve explicit coordinate
tensors `transferGen11` satisfy `applyE3 = 0` and pure total `v1Weight` `10` (by
`TransferIdeal.gen11_mem` they lie, for `K = ℂ`, in every invariant ideal that contains the four
quadratic tensors from which they are formed). -/
theorem transfer_gen11_hw_and_weight {K : Type} [CommRing K]
    (a0 a1 a2 b0 b1 b2 c0 c1 : K) (g : Fin 12) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.applyE3 (Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g) p = 0 ∧
    (Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g p ≠ 0 →
      Statement.v1Weight p.1 + Statement.v1Weight p.2.1 + Statement.v1Weight p.2.2 = 10) := by
  obtain ⟨hE13, hW13⟩ := relHW13_hw_wt (K := K)
  obtain ⟨hE11, hW11⟩ := relHW11_hw_wt a0 a1 a2
  obtain ⟨hE7, hW7⟩ := relHW7_hw_wt b0 b1 b2
  obtain ⟨hE5, hW5⟩ := relHW5_hw_wt c0 c1
  fin_cases g
  · change Statement.applyE3 (Statement.tensorCG_RV [(0, 5, -99), (1, 4, 165), (2, 3, -150), (3, 2, 90), (4, 1, -35), (5, 0, 7)] Statement.relHW13) p = 0 ∧
      (Statement.tensorCG_RV [(0, 5, -99), (1, 4, 165), (2, 3, -150), (3, 2, 90), (4, 1, -35), (5, 0, 7)] Statement.relHW13 p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_RV_eq_zero hE13 hW13 ?_ p, tensorCG_RV_weight hW13 _ ?_ p⟩
    · simp only [IsValidRVChain]; decide
    · simp only [IsValidRVWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_RV [(0, 11, 66), (1, 10, -11), (2, 9, 1)] Statement.relHW13) p = 0 ∧
      (Statement.tensorCG_RV [(0, 11, 66), (1, 10, -11), (2, 9, 1)] Statement.relHW13 p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_RV_eq_zero hE13 hW13 ?_ p, tensorCG_RV_weight hW13 _ ?_ p⟩
    · simp only [IsValidRVChain]; decide
    · simp only [IsValidRVWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_RV [(0, 4, 6), (1, 3, -12), (2, 2, 12), (3, 1, -7), (4, 0, 2)] (Statement.relHW11 a0 a1 a2)) p = 0 ∧
      (Statement.tensorCG_RV [(0, 4, 6), (1, 3, -12), (2, 2, 12), (3, 1, -7), (4, 0, 2)] (Statement.relHW11 a0 a1 a2) p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_RV_eq_zero hE11 hW11 ?_ p, tensorCG_RV_weight hW11 _ ?_ p⟩
    · simp only [IsValidRVChain]; decide
    · simp only [IsValidRVWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_RV [(0, 10, -5), (1, 9, 1)] (Statement.relHW11 a0 a1 a2)) p = 0 ∧
      (Statement.tensorCG_RV [(0, 10, -5), (1, 9, 1)] (Statement.relHW11 a0 a1 a2) p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_RV_eq_zero hE11 hW11 ?_ p, tensorCG_RV_weight hW11 _ ?_ p⟩
    · simp only [IsValidRVChain]; decide
    · simp only [IsValidRVWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_RV [(0, 2, 15), (1, 1, -35), (2, 0, 28)] (Statement.relHW7 b0 b1 b2)) p = 0 ∧
      (Statement.tensorCG_RV [(0, 2, 15), (1, 1, -35), (2, 0, 28)] (Statement.relHW7 b0 b1 b2) p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_RV_eq_zero hE7 hW7 ?_ p, tensorCG_RV_weight hW7 _ ?_ p⟩
    · simp only [IsValidRVChain]; decide
    · simp only [IsValidRVWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_RV [(0, 1, -1), (1, 0, 2)] (Statement.relHW5 c0 c1)) p = 0 ∧
      (Statement.tensorCG_RV [(0, 1, -1), (1, 0, 2)] (Statement.relHW5 c0 c1) p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_RV_eq_zero hE5 hW5 ?_ p, tensorCG_RV_weight hW5 _ ?_ p⟩
    · simp only [IsValidRVChain]; decide
    · simp only [IsValidRVWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_VR [(0, 5, -7), (1, 4, 35), (2, 3, -90), (3, 2, 150), (4, 1, -165), (5, 0, 99)] Statement.relHW13) p = 0 ∧
      (Statement.tensorCG_VR [(0, 5, -7), (1, 4, 35), (2, 3, -90), (3, 2, 150), (4, 1, -165), (5, 0, 99)] Statement.relHW13 p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_VR_eq_zero hE13 hW13 (Or.inl rfl) ?_ p, tensorCG_VR_weight hW13 _ ?_ p⟩
    · simp only [IsValidVRChain]; decide
    · simp only [IsValidVRWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_VR [(9, 2, 1), (10, 1, -11), (11, 0, 66)] Statement.relHW13) p = 0 ∧
      (Statement.tensorCG_VR [(9, 2, 1), (10, 1, -11), (11, 0, 66)] Statement.relHW13 p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_VR_eq_zero hE13 hW13 (Or.inr rfl) ?_ p, tensorCG_VR_weight hW13 _ ?_ p⟩
    · simp only [IsValidVRChain]; decide
    · simp only [IsValidVRWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_VR [(0, 4, 2), (1, 3, -7), (2, 2, 12), (3, 1, -12), (4, 0, 6)] (Statement.relHW11 a0 a1 a2)) p = 0 ∧
      (Statement.tensorCG_VR [(0, 4, 2), (1, 3, -7), (2, 2, 12), (3, 1, -12), (4, 0, 6)] (Statement.relHW11 a0 a1 a2) p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_VR_eq_zero hE11 hW11 (Or.inl rfl) ?_ p, tensorCG_VR_weight hW11 _ ?_ p⟩
    · simp only [IsValidVRChain]; decide
    · simp only [IsValidVRWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_VR [(9, 1, -1), (10, 0, 5)] (Statement.relHW11 a0 a1 a2)) p = 0 ∧
      (Statement.tensorCG_VR [(9, 1, -1), (10, 0, 5)] (Statement.relHW11 a0 a1 a2) p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_VR_eq_zero hE11 hW11 (Or.inr rfl) ?_ p, tensorCG_VR_weight hW11 _ ?_ p⟩
    · simp only [IsValidVRChain]; decide
    · simp only [IsValidVRWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_VR [(0, 2, 28), (1, 1, -35), (2, 0, 15)] (Statement.relHW7 b0 b1 b2)) p = 0 ∧
      (Statement.tensorCG_VR [(0, 2, 28), (1, 1, -35), (2, 0, 15)] (Statement.relHW7 b0 b1 b2) p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_VR_eq_zero hE7 hW7 (Or.inl rfl) ?_ p, tensorCG_VR_weight hW7 _ ?_ p⟩
    · simp only [IsValidVRChain]; decide
    · simp only [IsValidVRWeight]; decide
  · change Statement.applyE3 (Statement.tensorCG_VR [(0, 1, -2), (1, 0, 1)] (Statement.relHW5 c0 c1)) p = 0 ∧
      (Statement.tensorCG_VR [(0, 1, -2), (1, 0, 1)] (Statement.relHW5 c0 c1) p ≠ 0 → _)
    refine ⟨applyE3_tensorCG_VR_eq_zero hE5 hW5 (Or.inl rfl) ?_ p, tensorCG_VR_weight hW5 _ ?_ p⟩
    · simp only [IsValidVRChain]; decide
    · simp only [IsValidVRWeight]; decide

/-! ### 4.2 All-Point Chart-Free Rank-12 Independence of `M_5` -/

private theorem iterF2_add {K : Type} [CommRing K] (r : ℕ) (u v : Fin 12 × Fin 12 → K)
    (q : Fin 12 × Fin 12) :
    Statement.iterF2 r (fun x => u x + v x) q = Statement.iterF2 r u q + Statement.iterF2 r v q := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih =>
    simp only [Statement.iterF2, Statement.applyF2, ih]
    split_ifs <;> ring

private theorem iterF2_smul {K : Type} [CommRing K] (r : ℕ) (c : K) (u : Fin 12 × Fin 12 → K)
    (q : Fin 12 × Fin 12) :
    Statement.iterF2 r (fun x => c * u x) q = c * Statement.iterF2 r u q := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih =>
    simp only [Statement.iterF2, Statement.applyF2, ih]
    split_ifs <;> ring

private theorem iterF2_castZ {K : Type} [CommRing K] (r : ℕ) (u : Fin 12 × Fin 12 → ℤ)
    (q : Fin 12 × Fin 12) :
    Statement.iterF2 r (fun x => (u x : K)) q = ((Statement.iterF2 r u q : ℤ) : K) := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih =>
    simp only [Statement.iterF2, Statement.applyF2, ih]
    push_cast
    split_ifs <;> simp

private theorem tensorCG_RV_add {K : Type} [CommRing K] (terms : List (ℕ × ℕ × ℤ))
    (u v : Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.tensorCG_RV terms (fun x => u x + v x) p =
      Statement.tensorCG_RV terms u p + Statement.tensorCG_RV terms v p := by
  induction terms with
  | nil => simp [Statement.tensorCG_RV]
  | cons t ts ih =>
    simp only [Statement.tensorCG_RV, List.map_cons, List.sum_cons, iterF2_add] at ih ⊢
    rw [ih]; split_ifs <;> ring

private theorem tensorCG_RV_smul {K : Type} [CommRing K] (terms : List (ℕ × ℕ × ℤ))
    (c : K) (u : Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.tensorCG_RV terms (fun x => c * u x) p = c * Statement.tensorCG_RV terms u p := by
  induction terms with
  | nil => simp [Statement.tensorCG_RV]
  | cons t ts ih =>
    simp only [Statement.tensorCG_RV, List.map_cons, List.sum_cons, iterF2_smul] at ih ⊢
    rw [ih]; split_ifs <;> ring

private theorem tensorCG_RV_castZ {K : Type} [CommRing K] (terms : List (ℕ × ℕ × ℤ))
    (u : Fin 12 × Fin 12 → ℤ) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.tensorCG_RV terms (fun x => (u x : K)) p =
      ((Statement.tensorCG_RV terms u p : ℤ) : K) := by
  induction terms with
  | nil => simp [Statement.tensorCG_RV]
  | cons t ts ih =>
    simp only [Statement.tensorCG_RV, List.map_cons, List.sum_cons, iterF2_castZ] at ih ⊢
    rw [ih]; push_cast; split_ifs <;> simp

private theorem tensorCG_VR_add {K : Type} [CommRing K] (terms : List (ℕ × ℕ × ℤ))
    (u v : Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.tensorCG_VR terms (fun x => u x + v x) p =
      Statement.tensorCG_VR terms u p + Statement.tensorCG_VR terms v p := by
  induction terms with
  | nil => simp [Statement.tensorCG_VR]
  | cons t ts ih =>
    simp only [Statement.tensorCG_VR, List.map_cons, List.sum_cons, iterF2_add] at ih ⊢
    rw [ih]; split_ifs <;> ring

private theorem tensorCG_VR_smul {K : Type} [CommRing K] (terms : List (ℕ × ℕ × ℤ))
    (c : K) (u : Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.tensorCG_VR terms (fun x => c * u x) p = c * Statement.tensorCG_VR terms u p := by
  induction terms with
  | nil => simp [Statement.tensorCG_VR]
  | cons t ts ih =>
    simp only [Statement.tensorCG_VR, List.map_cons, List.sum_cons, iterF2_smul] at ih ⊢
    rw [ih]; split_ifs <;> ring

private theorem tensorCG_VR_castZ {K : Type} [CommRing K] (terms : List (ℕ × ℕ × ℤ))
    (u : Fin 12 × Fin 12 → ℤ) (p : Fin 12 × Fin 12 × Fin 12) :
    Statement.tensorCG_VR terms (fun x => (u x : K)) p =
      ((Statement.tensorCG_VR terms u p : ℤ) : K) := by
  induction terms with
  | nil => simp [Statement.tensorCG_VR]
  | cons t ts ih =>
    simp only [Statement.tensorCG_VR, List.map_cons, List.sum_cons, iterF2_castZ] at ih ⊢
    rw [ih]; push_cast; split_ifs <;> simp

/-- Exact integer basis evaluation of generator `g` at coordinate `p` for basis slot `s : Fin 9`. -/
private def evalGenZ (g : Fin 12) (s : Fin 9) (p : Fin 12 × Fin 12 × Fin 12) : ℤ :=
  match s.1 with
  | 0 => Statement.transferGen11 (K := ℤ) 0 0 0 0 0 0 0 0 g p
  | 1 => Statement.transferGen11 (K := ℤ) 1 0 0 0 0 0 0 0 g p
  | 2 => Statement.transferGen11 (K := ℤ) 0 1 0 0 0 0 0 0 g p
  | 3 => Statement.transferGen11 (K := ℤ) 0 0 1 0 0 0 0 0 g p
  | 4 => Statement.transferGen11 (K := ℤ) 0 0 0 1 0 0 0 0 g p
  | 5 => Statement.transferGen11 (K := ℤ) 0 0 0 0 1 0 0 0 g p
  | 6 => Statement.transferGen11 (K := ℤ) 0 0 0 0 0 1 0 0 g p
  | 7 => Statement.transferGen11 (K := ℤ) 0 0 0 0 0 0 1 0 g p
  | _ => Statement.transferGen11 (K := ℤ) 0 0 0 0 0 0 0 1 g p

private theorem transferGen11_sum_expand {K : Type} [CommRing K]
    (a0 a1 a2 b0 b1 b2 c0 c1 : K) (w : Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) :
    (∑ g : Fin 12, w g * Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g p) =
      w 0 * (evalGenZ 0 0 p : K) +
      w 1 * (evalGenZ 1 0 p : K) +
      w 2 * (a0 * (evalGenZ 2 1 p : K) + a1 * (evalGenZ 2 2 p : K) + a2 * (evalGenZ 2 3 p : K)) +
      w 3 * (a0 * (evalGenZ 3 1 p : K) + a1 * (evalGenZ 3 2 p : K) + a2 * (evalGenZ 3 3 p : K)) +
      w 4 * (b0 * (evalGenZ 4 4 p : K) + b1 * (evalGenZ 4 5 p : K) + b2 * (evalGenZ 4 6 p : K)) +
      w 5 * (c0 * (evalGenZ 5 7 p : K) + c1 * (evalGenZ 5 8 p : K)) +
      w 6 * (evalGenZ 6 0 p : K) +
      w 7 * (evalGenZ 7 0 p : K) +
      w 8 * (a0 * (evalGenZ 8 1 p : K) + a1 * (evalGenZ 8 2 p : K) + a2 * (evalGenZ 8 3 p : K)) +
      w 9 * (a0 * (evalGenZ 9 1 p : K) + a1 * (evalGenZ 9 2 p : K) + a2 * (evalGenZ 9 3 p : K)) +
      w 10 * (b0 * (evalGenZ 10 4 p : K) + b1 * (evalGenZ 10 5 p : K) + b2 * (evalGenZ 10 6 p : K)) +
      w 11 * (c0 * (evalGenZ 11 7 p : K) + c1 * (evalGenZ 11 8 p : K)) := by
  rw [sum_fin12]
  have g0 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 0 p = (evalGenZ 0 0 p : K) := by
    change Statement.tensorCG_RV _ Statement.relHW13 p = _
    rw [relHW13_eq_cast, tensorCG_RV_castZ]; rfl
  have g1 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 1 p = (evalGenZ 1 0 p : K) := by
    change Statement.tensorCG_RV _ Statement.relHW13 p = _
    rw [relHW13_eq_cast, tensorCG_RV_castZ]; rfl
  have g2 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 2 p =
      a0 * (evalGenZ 2 1 p : K) + a1 * (evalGenZ 2 2 p : K) + a2 * (evalGenZ 2 3 p : K) := by
    change Statement.tensorCG_RV _ (Statement.relHW11 a0 a1 a2) p = _
    rw [relHW11_eq_lin, tensorCG_RV_add, tensorCG_RV_add, tensorCG_RV_smul, tensorCG_RV_smul,
      tensorCG_RV_smul, tensorCG_RV_castZ, tensorCG_RV_castZ, tensorCG_RV_castZ]
    exact (add_assoc _ _ _).symm
  have g3 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 3 p =
      a0 * (evalGenZ 3 1 p : K) + a1 * (evalGenZ 3 2 p : K) + a2 * (evalGenZ 3 3 p : K) := by
    change Statement.tensorCG_RV _ (Statement.relHW11 a0 a1 a2) p = _
    rw [relHW11_eq_lin, tensorCG_RV_add, tensorCG_RV_add, tensorCG_RV_smul, tensorCG_RV_smul,
      tensorCG_RV_smul, tensorCG_RV_castZ, tensorCG_RV_castZ, tensorCG_RV_castZ]
    exact (add_assoc _ _ _).symm
  have g4 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 4 p =
      b0 * (evalGenZ 4 4 p : K) + b1 * (evalGenZ 4 5 p : K) + b2 * (evalGenZ 4 6 p : K) := by
    change Statement.tensorCG_RV _ (Statement.relHW7 b0 b1 b2) p = _
    rw [relHW7_eq_lin, tensorCG_RV_add, tensorCG_RV_add, tensorCG_RV_smul, tensorCG_RV_smul,
      tensorCG_RV_smul, tensorCG_RV_castZ, tensorCG_RV_castZ, tensorCG_RV_castZ]
    exact (add_assoc _ _ _).symm
  have g5 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 5 p =
      c0 * (evalGenZ 5 7 p : K) + c1 * (evalGenZ 5 8 p : K) := by
    change Statement.tensorCG_RV _ (Statement.relHW5 c0 c1) p = _
    rw [relHW5_eq_lin, tensorCG_RV_add, tensorCG_RV_smul, tensorCG_RV_smul,
      tensorCG_RV_castZ, tensorCG_RV_castZ]; rfl
  have g6 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 6 p = (evalGenZ 6 0 p : K) := by
    change Statement.tensorCG_VR _ Statement.relHW13 p = _
    rw [relHW13_eq_cast, tensorCG_VR_castZ]; rfl
  have g7 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 7 p = (evalGenZ 7 0 p : K) := by
    change Statement.tensorCG_VR _ Statement.relHW13 p = _
    rw [relHW13_eq_cast, tensorCG_VR_castZ]; rfl
  have g8 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 8 p =
      a0 * (evalGenZ 8 1 p : K) + a1 * (evalGenZ 8 2 p : K) + a2 * (evalGenZ 8 3 p : K) := by
    change Statement.tensorCG_VR _ (Statement.relHW11 a0 a1 a2) p = _
    rw [relHW11_eq_lin, tensorCG_VR_add, tensorCG_VR_add, tensorCG_VR_smul, tensorCG_VR_smul,
      tensorCG_VR_smul, tensorCG_VR_castZ, tensorCG_VR_castZ, tensorCG_VR_castZ]
    exact (add_assoc _ _ _).symm
  have g9 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 9 p =
      a0 * (evalGenZ 9 1 p : K) + a1 * (evalGenZ 9 2 p : K) + a2 * (evalGenZ 9 3 p : K) := by
    change Statement.tensorCG_VR _ (Statement.relHW11 a0 a1 a2) p = _
    rw [relHW11_eq_lin, tensorCG_VR_add, tensorCG_VR_add, tensorCG_VR_smul, tensorCG_VR_smul,
      tensorCG_VR_smul, tensorCG_VR_castZ, tensorCG_VR_castZ, tensorCG_VR_castZ]
    exact (add_assoc _ _ _).symm
  have g10 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 10 p =
      b0 * (evalGenZ 10 4 p : K) + b1 * (evalGenZ 10 5 p : K) + b2 * (evalGenZ 10 6 p : K) := by
    change Statement.tensorCG_VR _ (Statement.relHW7 b0 b1 b2) p = _
    rw [relHW7_eq_lin, tensorCG_VR_add, tensorCG_VR_add, tensorCG_VR_smul, tensorCG_VR_smul,
      tensorCG_VR_smul, tensorCG_VR_castZ, tensorCG_VR_castZ, tensorCG_VR_castZ]
    exact (add_assoc _ _ _).symm
  have g11 : Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 11 p =
      c0 * (evalGenZ 11 7 p : K) + c1 * (evalGenZ 11 8 p : K) := by
    change Statement.tensorCG_VR _ (Statement.relHW5 c0 c1) p = _
    rw [relHW5_eq_lin, tensorCG_VR_add, tensorCG_VR_smul, tensorCG_VR_smul,
      tensorCG_VR_castZ, tensorCG_VR_castZ]; rfl
  rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]

/-- The 8 core coordinates `(0, k, 7 - k)` for `k = 0..7`. -/
private def m5Coord8 (i : Fin 8) : Fin 12 × Fin 12 × Fin 12 :=
  (⟨0, by decide⟩, ⟨i.1, by have := i.2; omega⟩, ⟨7 - i.1, by omega⟩)

/-- Exact `8 × 8` integer matrix `C5_raw` on rows `(0, k, 7 - k)` (`k = 0..7`). -/
private def m5C5Raw : Fin 8 → Fin 8 → ℤ
  | ⟨0, _⟩ => ![0, 0, 0, 0, -28, -8, -392, -56]
  | ⟨1, _⟩ => ![0, 0, 0, 0, -91, -14, 196, 70]
  | ⟨2, _⟩ => ![-396, 0, 0, 0, -63, 6, 168, -54]
  | ⟨3, _⟩ => ![660, -24, 0, 0, 70, 12, -420, 20]
  | ⟨4, _⟩ => ![-600, 48, 0, 0, 70, -12, 420, 20]
  | ⟨5, _⟩ => ![360, -48, -210, 0, -63, -6, -168, -54]
  | ⟨6, _⟩ => ![-140, 28, 490, -28, -91, 14, -196, 70]
  | ⟨7, _⟩ => ![28, -8, -392, 56, -28, 8, 392, -56]

/-- Exact integer scaled inverse `B_raw` satisfying `B_raw * C5_raw = 134064 * I_8`. -/
private def m5BRaw : Fin 8 → Fin 8 → ℤ
  | ⟨0, _⟩ => ![-304, -776, -1304, -792, 144, 840, 600, 300]
  | ⟨1, _⟩ => ![665, -3080, -3640, 4746, 13356, 12740, 9100, 4550]
  | ⟨2, _⟩ => ![-494, -1240, -2336, -3240, -2748, -1400, -544, -272]
  | ⟨3, _⟩ => ![1121, -68, -4820, -11118, -16260, -14784, -7368, -1290]
  | ⟨4, _⟩ => ![-304, -440, -520, -1184, -1816, -1904, -1360, -680]
  | ⟨5, _⟩ => ![665, 5740, 16940, 20524, 14042, 5880, 4200, 2100]
  | ⟨6, _⟩ => ![-494, -736, -1160, -1168, -368, 336, 240, 120]
  | ⟨7, _⟩ => ![1121, 4552, 5960, 5836, 1478, -2240, -1600, -800]

private def m5BC (i j : Fin 8) : ℤ :=
  m5BRaw i 0 * m5C5Raw 0 j + m5BRaw i 1 * m5C5Raw 1 j + m5BRaw i 2 * m5C5Raw 2 j +
  m5BRaw i 3 * m5C5Raw 3 j + m5BRaw i 4 * m5C5Raw 4 j + m5BRaw i 5 * m5C5Raw 5 j +
  m5BRaw i 6 * m5C5Raw 6 j + m5BRaw i 7 * m5C5Raw 7 j

private theorem m5BC_row0 (j : Fin 8) : m5BC 0 j = if (0 : Fin 8) = j then 134064 else 0 := by fin_cases j <;> decide
private theorem m5BC_row1 (j : Fin 8) : m5BC 1 j = if (1 : Fin 8) = j then 134064 else 0 := by fin_cases j <;> decide
private theorem m5BC_row2 (j : Fin 8) : m5BC 2 j = if (2 : Fin 8) = j then 134064 else 0 := by fin_cases j <;> decide
private theorem m5BC_row3 (j : Fin 8) : m5BC 3 j = if (3 : Fin 8) = j then 134064 else 0 := by fin_cases j <;> decide
private theorem m5BC_row4 (j : Fin 8) : m5BC 4 j = if (4 : Fin 8) = j then 134064 else 0 := by fin_cases j <;> decide
private theorem m5BC_row5 (j : Fin 8) : m5BC 5 j = if (5 : Fin 8) = j then 134064 else 0 := by fin_cases j <;> decide
private theorem m5BC_row6 (j : Fin 8) : m5BC 6 j = if (6 : Fin 8) = j then 134064 else 0 := by fin_cases j <;> decide
private theorem m5BC_row7 (j : Fin 8) : m5BC 7 j = if (7 : Fin 8) = j then 134064 else 0 := by fin_cases j <;> decide

private theorem m5BRaw_mul_C5Raw (i j : Fin 8) :
    (∑ k : Fin 8, m5BRaw i k * m5C5Raw k j) = if i = j then 134064 else 0 := by
  rw [sum_fin8]
  fin_cases i
  · exact m5BC_row0 j
  · exact m5BC_row1 j
  · exact m5BC_row2 j
  · exact m5BC_row3 j
  · exact m5BC_row4 j
  · exact m5BC_row5 j
  · exact m5BC_row6 j
  · exact m5BC_row7 j

/-- Compact helper checking all 26 basis-slot values at one coordinate `p` against 26 integers. -/
private abbrev rowMatches (p : Fin 12 × Fin 12 × Fin 12)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
     v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 : ℤ) : Prop :=
  evalGenZ 0 0 p = v0 ∧ evalGenZ 1 0 p = v1 ∧
  evalGenZ 2 1 p = v2 ∧ evalGenZ 2 2 p = v3 ∧ evalGenZ 2 3 p = v4 ∧
  evalGenZ 3 1 p = v5 ∧ evalGenZ 3 2 p = v6 ∧ evalGenZ 3 3 p = v7 ∧
  evalGenZ 4 4 p = v8 ∧ evalGenZ 4 5 p = v9 ∧ evalGenZ 4 6 p = v10 ∧
  evalGenZ 5 7 p = v11 ∧ evalGenZ 5 8 p = v12 ∧
  evalGenZ 6 0 p = v13 ∧ evalGenZ 7 0 p = v14 ∧
  evalGenZ 8 1 p = v15 ∧ evalGenZ 8 2 p = v16 ∧ evalGenZ 8 3 p = v17 ∧
  evalGenZ 9 1 p = v18 ∧ evalGenZ 9 2 p = v19 ∧ evalGenZ 9 3 p = v20 ∧
  evalGenZ 10 4 p = v21 ∧ evalGenZ 10 5 p = v22 ∧ evalGenZ 10 6 p = v23 ∧
  evalGenZ 11 7 p = v24 ∧ evalGenZ 11 8 p = v25

private theorem m5_row0_ok : rowMatches (m5Coord8 0)
    (m5C5Raw 0 0) 0 (m5C5Raw 0 1) 0 0 0 0 0 (m5C5Raw 0 2) 0 0 (m5C5Raw 0 3) 0
    (m5C5Raw 0 4) 0 (m5C5Raw 0 5) 0 0 0 0 0 (m5C5Raw 0 6) 0 0 (m5C5Raw 0 7) 0 := by decide
private theorem m5_row1_ok : rowMatches (m5Coord8 1)
    (m5C5Raw 1 0) 0 (m5C5Raw 1 1) 0 0 0 0 0 (m5C5Raw 1 2) 0 0 (m5C5Raw 1 3) 0
    (m5C5Raw 1 4) 0 (m5C5Raw 1 5) 0 0 0 0 0 (m5C5Raw 1 6) 0 0 (m5C5Raw 1 7) 0 := by decide
private theorem m5_row2_ok : rowMatches (m5Coord8 2)
    (m5C5Raw 2 0) 0 (m5C5Raw 2 1) 0 0 0 0 0 (m5C5Raw 2 2) 0 0 (m5C5Raw 2 3) 0
    (m5C5Raw 2 4) 0 (m5C5Raw 2 5) 0 0 0 0 0 (m5C5Raw 2 6) 0 0 (m5C5Raw 2 7) 0 := by decide
private theorem m5_row3_ok : rowMatches (m5Coord8 3)
    (m5C5Raw 3 0) 0 (m5C5Raw 3 1) 0 0 0 0 0 (m5C5Raw 3 2) 0 0 (m5C5Raw 3 3) 0
    (m5C5Raw 3 4) 0 (m5C5Raw 3 5) 0 0 0 0 0 (m5C5Raw 3 6) 0 0 (m5C5Raw 3 7) 0 := by decide
private theorem m5_row4_ok : rowMatches (m5Coord8 4)
    (m5C5Raw 4 0) 0 (m5C5Raw 4 1) 0 0 0 0 0 (m5C5Raw 4 2) 0 0 (m5C5Raw 4 3) 0
    (m5C5Raw 4 4) 0 (m5C5Raw 4 5) 0 0 0 0 0 (m5C5Raw 4 6) 0 0 (m5C5Raw 4 7) 0 := by decide
private theorem m5_row5_ok : rowMatches (m5Coord8 5)
    (m5C5Raw 5 0) 0 (m5C5Raw 5 1) 0 0 0 0 0 (m5C5Raw 5 2) 0 0 (m5C5Raw 5 3) 0
    (m5C5Raw 5 4) 0 (m5C5Raw 5 5) 0 0 0 0 0 (m5C5Raw 5 6) 0 0 (m5C5Raw 5 7) 0 := by decide
private theorem m5_row6_ok : rowMatches (m5Coord8 6)
    (m5C5Raw 6 0) 0 (m5C5Raw 6 1) 0 0 0 0 0 (m5C5Raw 6 2) 0 0 (m5C5Raw 6 3) 0
    (m5C5Raw 6 4) 0 (m5C5Raw 6 5) 0 0 0 0 0 (m5C5Raw 6 6) 0 0 (m5C5Raw 6 7) 0 := by decide
private theorem m5_row7_ok : rowMatches (m5Coord8 7)
    (m5C5Raw 7 0) 0 (m5C5Raw 7 1) 0 0 0 0 0 (m5C5Raw 7 2) 0 0 (m5C5Raw 7 3) 0
    (m5C5Raw 7 4) 0 (m5C5Raw 7 5) 0 0 0 0 0 (m5C5Raw 7 6) 0 0 (m5C5Raw 7 7) 0 := by decide

private theorem m5_rows0_7_coeffs (i : Fin 8) :
    rowMatches (m5Coord8 i)
      (m5C5Raw i 0) 0 (m5C5Raw i 1) 0 0 0 0 0 (m5C5Raw i 2) 0 0 (m5C5Raw i 3) 0
      (m5C5Raw i 4) 0 (m5C5Raw i 5) 0 0 0 0 0 (m5C5Raw i 6) 0 0 (m5C5Raw i 7) 0 := by
  fin_cases i
  · exact m5_row0_ok
  · exact m5_row1_ok
  · exact m5_row2_ok
  · exact m5_row3_ok
  · exact m5_row4_ok
  · exact m5_row5_ok
  · exact m5_row6_ok
  · exact m5_row7_ok

private def p8 : Fin 12 × Fin 12 × Fin 12 := (0, 2, 11)
private def p9 : Fin 12 × Fin 12 × Fin 12 := (0, 3, 10)
private def p10 : Fin 12 × Fin 12 × Fin 12 := (0, 4, 9)
private def p11 : Fin 12 × Fin 12 × Fin 12 := (0, 9, 4)
private def p12 : Fin 12 × Fin 12 × Fin 12 := (0, 10, 3)
private def p13 : Fin 12 × Fin 12 × Fin 12 := (0, 11, 2)
private def p14 : Fin 12 × Fin 12 × Fin 12 := (0, 9, 10)
private def p15 : Fin 12 × Fin 12 × Fin 12 := (0, 10, 9)
private def p16 : Fin 12 × Fin 12 × Fin 12 := (9, 0, 4)
private def p17 : Fin 12 × Fin 12 × Fin 12 := (9, 1, 3)
private def p18 : Fin 12 × Fin 12 × Fin 12 := (9, 2, 2)
private def p19 : Fin 12 × Fin 12 × Fin 12 := (9, 0, 10)
private def p20 : Fin 12 × Fin 12 × Fin 12 := (9, 1, 9)
private def p21 : Fin 12 × Fin 12 × Fin 12 := (9, 9, 1)
private def p22 : Fin 12 × Fin 12 × Fin 12 := (9, 10, 0)

private theorem m5_row8_ok : rowMatches p8
    0 264 0 0 0 0 0 0 0 0 0 0 0 0 0 0 12 0 0 0 0 0 420 0 0 0 := by decide
private theorem m5_row9_ok : rowMatches p9
    0 (-44) 0 0 0 20 0 0 0 0 0 0 0 0 0 0 8 0 0 0 0 0 (-140) 0 0 0 := by decide
private theorem m5_row10_ok : rowMatches p10
    0 4 0 0 0 (-4) 0 0 0 0 0 0 0 0 0 0 2 0 0 0 0 0 28 0 0 0 := by decide
private theorem m5_row11_ok : rowMatches p11
    0 0 0 6 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 0 0 0 0 28 0 0 := by decide
private theorem m5_row12_ok : rowMatches p12
    0 0 0 (-12) 0 0 0 0 0 0 0 0 0 0 0 0 0 8 0 0 0 0 0 (-140) 0 0 := by decide
private theorem m5_row13_ok : rowMatches p13
    0 0 0 12 0 0 0 0 0 420 0 0 0 0 0 0 0 12 0 0 0 0 0 420 0 0 := by decide
private theorem m5_row14_ok : rowMatches p14
    0 0 0 0 0 0 (-5) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (-2) := by decide
private theorem m5_row15_ok : rowMatches p15
    0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (-2) := by decide
private theorem m5_row16_ok : rowMatches p16
    0 0 0 0 6 0 0 0 0 0 0 0 0 0 4 0 0 0 4 0 0 0 0 0 0 0 := by decide
private theorem m5_row17_ok : rowMatches p17
    0 0 0 0 (-12) 0 0 0 0 0 0 0 0 0 1 0 0 0 (-5) 0 0 0 0 0 0 0 := by decide
private theorem m5_row18_ok : rowMatches p18
    0 0 0 0 12 0 0 0 0 0 15 0 0 0 (-6) 0 0 0 0 0 0 0 0 0 0 0 := by decide
private theorem m5_row19_ok : rowMatches p19
    0 0 0 0 0 0 0 (-5) 0 0 0 0 0 0 0 0 0 0 0 (-1) 0 0 0 0 0 0 := by decide
private theorem m5_row20_ok : rowMatches p20
    0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 (-1) 0 0 0 0 0 0 := by decide
private theorem m5_row21_ok : rowMatches p21
    0 0 0 0 0 0 0 0 0 0 0 0 (-1) 0 0 0 0 0 0 0 (-1) 0 0 0 0 0 := by decide
private theorem m5_row22_ok : rowMatches p22
    0 0 0 0 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 (-1) 0 0 0 0 0 := by decide

private theorem eval_rowMatches {K : Type} [CommRing K]
    (a0 a1 a2 b0 b1 b2 c0 c1 : K) (w : Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
     v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 : ℤ}
    (hm : rowMatches p v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25)
    (h0 : ∑ g : Fin 12, w g * Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g p = 0) :
    w 0 * (v0 : K) + w 1 * (v1 : K) +
      w 2 * (a0 * (v2 : K) + a1 * (v3 : K) + a2 * (v4 : K)) +
      w 3 * (a0 * (v5 : K) + a1 * (v6 : K) + a2 * (v7 : K)) +
      w 4 * (b0 * (v8 : K) + b1 * (v9 : K) + b2 * (v10 : K)) +
      w 5 * (c0 * (v11 : K) + c1 * (v12 : K)) +
      w 6 * (v13 : K) + w 7 * (v14 : K) +
      w 8 * (a0 * (v15 : K) + a1 * (v16 : K) + a2 * (v17 : K)) +
      w 9 * (a0 * (v18 : K) + a1 * (v19 : K) + a2 * (v20 : K)) +
      w 10 * (b0 * (v21 : K) + b1 * (v22 : K) + b2 * (v23 : K)) +
      w 11 * (c0 * (v24 : K) + c1 * (v25 : K)) = 0 := by
  rw [transferGen11_sum_expand] at h0
  rcases hm with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
    e18, e19, e20, e21, e22, e23, e24, e25⟩
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
    e18, e19, e20, e21, e22, e23, e24, e25] at h0
  exact h0

/-- **Chart-Free Rank-12 Independence of Explicit Coordinate Tensors (`transfer_M5_linearIndependent`):**
Over every characteristic-zero commutative integral domain `K` (in particular `ℂ` and `ℚ`), at
every parameter tuple with nonzero coordinate blocks `(a0, a1, a2) ≠ 0`, `(b0, b1, b2) ≠ 0`, and
`(c0, c1) ≠ 0`, the twelve explicit coordinate tensors `transferGen11` are linearly independent in
`Fin 12 × Fin 12 × Fin 12 → K` (by `TransferIdeal.gen11_mem` they lie, for `K = ℂ`, in every
invariant ideal that contains the four quadratic tensors from which they are formed). -/
theorem transfer_M5_linearIndependent {K : Type} [CommRing K] [IsDomain K] [CharZero K]
    (a0 a1 a2 b0 b1 b2 c0 c1 : K)
    (ha : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0)
    (hb : b0 ≠ 0 ∨ b1 ≠ 0 ∨ b2 ≠ 0)
    (hc : c0 ≠ 0 ∨ c1 ≠ 0)
    (w : Fin 12 → K)
    (hlin : ∀ p : Fin 12 × Fin 12 × Fin 12,
      ∑ g : Fin 12, w g * Statement.transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g p = 0) :
    ∀ g : Fin 12, w g = 0 := by
  have hmul_nat : ∀ (n : ℕ) (x : K), n ≠ 0 → (n : K) * x = 0 → x = 0 := fun n x hn h =>
    (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn)
  have hsq_zero : ∀ (a x : K), a * (a * x) = 0 → a * x = 0 := fun a x h => by
    rcases mul_eq_zero.mp h with rfl | hax
    · simp
    · exact hax
  have hzero3 : ∀ {x0 x1 x2 y : K},
      (x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0) → x0 * y = 0 → x1 * y = 0 → x2 * y = 0 → y = 0 := by
    intro x0 x1 x2 y hne h0 h1 h2
    rcases hne with h | h | h
    · exact (mul_eq_zero.mp h0).resolve_left h
    · exact (mul_eq_zero.mp h1).resolve_left h
    · exact (mul_eq_zero.mp h2).resolve_left h
  have hzero2 : ∀ {x0 x1 y : K}, (x0 ≠ 0 ∨ x1 ≠ 0) → x0 * y = 0 → x1 * y = 0 → y = 0 := by
    intro x0 x1 y hne h0 h1
    rcases hne with h | h
    · exact (mul_eq_zero.mp h0).resolve_left h
    · exact (mul_eq_zero.mp h1).resolve_left h
  -- Step 1: Rows 0..7 yield `C5_raw * vec8 = 0`, inverted by `B_raw * C5_raw = 134064 * I_8`
  let vec8 : Fin 8 → K := fun j =>
    match j.1 with
    | 0 => w 0
    | 1 => a0 * w 2
    | 2 => b0 * w 4
    | 3 => c0 * w 5
    | 4 => w 6
    | 5 => a0 * w 8
    | 6 => b0 * w 10
    | _ => c0 * w 11
  have hrow8 : ∀ i : Fin 8, ∑ j : Fin 8, (m5C5Raw i j : K) * vec8 j = 0 := by
    intro i
    have h0 := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w (m5Coord8 i) (m5_rows0_7_coeffs i)
      (hlin (m5Coord8 i))
    rw [sum_fin8]
    change (m5C5Raw i 0 : K) * w 0 + (m5C5Raw i 1 : K) * (a0 * w 2) +
      (m5C5Raw i 2 : K) * (b0 * w 4) + (m5C5Raw i 3 : K) * (c0 * w 5) +
      (m5C5Raw i 4 : K) * w 6 + (m5C5Raw i 5 : K) * (a0 * w 8) +
      (m5C5Raw i 6 : K) * (b0 * w 10) + (m5C5Raw i 7 : K) * (c0 * w 11) = 0
    simp only [Int.cast_zero] at h0
    linear_combination h0
  have hvec8_zero : ∀ j : Fin 8, vec8 j = 0 := by
    intro j
    have hcomb : ∑ i : Fin 8, (m5BRaw j i : K) * (∑ k : Fin 8, (m5C5Raw i k : K) * vec8 k) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hrow8 i, mul_zero]
    have hswap : ∑ i : Fin 8, (m5BRaw j i : K) * (∑ k : Fin 8, (m5C5Raw i k : K) * vec8 k) =
        ∑ k : Fin 8, (((∑ i : Fin 8, m5BRaw j i * m5C5Raw i k : ℤ) : K) * vec8 k) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_mul]; ring
    rw [hswap] at hcomb
    have hdiag : (∑ k : Fin 8, (((∑ i : Fin 8, m5BRaw j i * m5C5Raw i k : ℤ) : K) * vec8 k)) =
        ((134064 : ℕ) : K) * vec8 j := by
      rw [Finset.sum_eq_single j]
      · rw [m5BRaw_mul_C5Raw j j]; simp
      · intro k _ hkj
        rw [m5BRaw_mul_C5Raw j k, ite_eq_right (Ne.symm hkj)]; simp
      · intro h; exact absurd (mem_univ j) h
    rw [hdiag] at hcomb
    exact hmul_nat 134064 (vec8 j) (by decide) hcomb
  have hw0 : w 0 = 0 := hvec8_zero 0
  have ha0w2 : a0 * w 2 = 0 := hvec8_zero 1
  have hb0w4 : b0 * w 4 = 0 := hvec8_zero 2
  have hc0w5 : c0 * w 5 = 0 := hvec8_zero 3
  have hw6 : w 6 = 0 := hvec8_zero 4
  have ha0w8 : a0 * w 8 = 0 := hvec8_zero 5
  have hb0w10 : b0 * w 10 = 0 := hvec8_zero 6
  have hc0w11 : c0 * w 11 = 0 := hvec8_zero 7
  -- Step 2: Evaluate rows 8..22
  have hr8 : 264 * w 1 + 12 * (a1 * w 8) + 420 * (b1 * w 10) = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p8 m5_row8_ok (hlin p8)
    push_cast at h; linear_combination h
  have hr9 : -44 * w 1 + 20 * (a0 * w 3) + 8 * (a1 * w 8) - 140 * (b1 * w 10) = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p9 m5_row9_ok (hlin p9)
    push_cast at h; linear_combination h
  have hr10 : 4 * w 1 - 4 * (a0 * w 3) + 2 * (a1 * w 8) + 28 * (b1 * w 10) = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p10 m5_row10_ok (hlin p10)
    push_cast at h; linear_combination h
  have hr11 : 6 * (a1 * w 2) + 2 * (a2 * w 8) + 28 * (b2 * w 10) = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p11 m5_row11_ok (hlin p11)
    push_cast at h; linear_combination h
  have hr12 : -12 * (a1 * w 2) + 8 * (a2 * w 8) - 140 * (b2 * w 10) = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p12 m5_row12_ok (hlin p12)
    push_cast at h; linear_combination h
  have hr13 : 12 * (a1 * w 2) + 420 * (b1 * w 4) + 12 * (a2 * w 8) + 420 * (b2 * w 10) = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p13 m5_row13_ok (hlin p13)
    push_cast at h; linear_combination h
  have hr14 : -5 * (a1 * w 3) - 2 * (c1 * w 11) = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p14 m5_row14_ok (hlin p14)
    push_cast at h; linear_combination h
  have hr15 : a1 * w 3 - 2 * (c1 * w 11) = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p15 m5_row15_ok (hlin p15)
    push_cast at h; linear_combination h
  have hr16 : 6 * (a2 * w 2) + 4 * w 7 + 4 * (a0 * w 9) = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p16 m5_row16_ok (hlin p16)
    push_cast at h; linear_combination h
  have hr17 : -12 * (a2 * w 2) + w 7 - 5 * (a0 * w 9) = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p17 m5_row17_ok (hlin p17)
    push_cast at h; linear_combination h
  have hr18 : 12 * (a2 * w 2) + 15 * (b2 * w 4) - 6 * w 7 = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p18 m5_row18_ok (hlin p18)
    push_cast at h; linear_combination h
  have hr19 : -5 * (a2 * w 3) - a1 * w 9 = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p19 m5_row19_ok (hlin p19)
    push_cast at h; linear_combination h
  have hr20 : a2 * w 3 - a1 * w 9 = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p20 m5_row20_ok (hlin p20)
    push_cast at h; linear_combination h
  have hr21 : -(c1 * w 5) - a2 * w 9 = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p21 m5_row21_ok (hlin p21)
    push_cast at h; linear_combination h
  have hr22 : 2 * (c1 * w 5) - a2 * w 9 = 0 := by
    have h := eval_rowMatches a0 a1 a2 b0 b1 b2 c0 c1 w p22 m5_row22_ok (hlin p22)
    push_cast at h; linear_combination h
  -- Step 3: Paired 2×2 blocks (rows 14-15, 19-20, 21-22) → w5 = w11 = 0
  have ha1w3 : a1 * w 3 = 0 :=
    hmul_nat 6 _ (by decide) (by push_cast; linear_combination hr15 - hr14)
  have hc1w11 : c1 * w 11 = 0 :=
    hmul_nat 12 _ (by decide) (by push_cast; linear_combination -(hr14 + 5 * hr15))
  have ha2w3 : a2 * w 3 = 0 :=
    hmul_nat 6 _ (by decide) (by push_cast; linear_combination hr20 - hr19)
  have ha1w9 : a1 * w 9 = 0 :=
    hmul_nat 6 _ (by decide) (by push_cast; linear_combination -(hr19 + 5 * hr20))
  have hc1w5 : c1 * w 5 = 0 :=
    hmul_nat 3 _ (by decide) (by push_cast; linear_combination hr22 - hr21)
  have ha2w9 : a2 * w 9 = 0 :=
    hmul_nat 3 _ (by decide) (by push_cast; linear_combination -(2 * hr21 + hr22))
  have hw5 : w 5 = 0 := hzero2 hc hc0w5 hc1w5
  have hw11 : w 11 = 0 := hzero2 hc hc0w11 hc1w11
  -- Step 4: Rows 8-10 → w3 = w1 = 0, a1*w8 = 0, b1*w10 = 0
  have heq8_10 : 120 * (a0 * w 3) + 270 * (a1 * w 8) = 0 := by
    linear_combination 2 * (hr8 + 3 * hr9) + 11 * (hr9 + 5 * hr10)
  have ha0w3 : a0 * w 3 = 0 := by
    apply hsq_zero a0 (w 3)
    apply hmul_nat 120 _ (by decide)
    push_cast
    linear_combination a0 * heq8_10 - 270 * a1 * ha0w8
  have hw3 : w 3 = 0 := hzero3 ha ha0w3 ha1w3 ha2w3
  have ha1w8 : a1 * w 8 = 0 :=
    hmul_nat 270 _ (by decide) (by push_cast; linear_combination heq8_10 - 120 * ha0w3)
  have hw1 : w 1 = 0 :=
    hmul_nat 24 _ (by decide) (by push_cast; linear_combination -(hr9 + 5 * hr10) + 18 * ha1w8)
  have hb1w10 : b1 * w 10 = 0 :=
    hmul_nat 420 _ (by decide) (by push_cast; linear_combination hr8 - 264 * hw1 - 12 * ha1w8)
  -- Step 5: Rows 16-18 → w9 = w7 = 0, a2*w2 = 0, b2*w4 = 0
  have heq16_17a : -18 * (a2 * w 2) + 24 * w 7 = 0 := by
    linear_combination 5 * hr16 + 4 * hr17
  have heq16_17b : 3 * (a0 * w 9) + 9 * w 7 = 0 := by
    linear_combination 2 * hr16 + hr17
  have ha0w7 : a0 * w 7 = 0 :=
    hmul_nat 24 _ (by decide) (by push_cast; linear_combination a0 * heq16_17a + 18 * a2 * ha0w2)
  have ha0w9 : a0 * w 9 = 0 := by
    apply hsq_zero a0 (w 9)
    apply hmul_nat 3 _ (by decide)
    push_cast
    linear_combination a0 * heq16_17b - 9 * ha0w7
  have hw9 : w 9 = 0 := hzero3 ha ha0w9 ha1w9 ha2w9
  have hw7 : w 7 = 0 :=
    hmul_nat 9 _ (by decide) (by push_cast; linear_combination heq16_17b - 3 * ha0w9)
  have ha2w2 : a2 * w 2 = 0 :=
    hmul_nat 18 _ (by decide) (by push_cast; linear_combination -heq16_17a + 24 * hw7)
  have hb2w4 : b2 * w 4 = 0 :=
    hmul_nat 15 _ (by decide) (by push_cast; linear_combination hr18 - 12 * ha2w2 + 6 * hw7)
  -- Step 6: Rows 11-13 → w2 = w8 = w10 = w4 = 0
  have heq11_12 : 18 * (a1 * w 2) + 18 * (a2 * w 8) = 0 := by
    linear_combination 5 * hr11 + hr12
  have ha1w2 : a1 * w 2 = 0 := by
    apply hsq_zero a1 (w 2)
    apply hmul_nat 18 _ (by decide)
    push_cast
    linear_combination a1 * heq11_12 - 18 * a2 * ha1w8
  have hw2 : w 2 = 0 := hzero3 ha ha0w2 ha1w2 ha2w2
  have ha2w8 : a2 * w 8 = 0 :=
    hmul_nat 18 _ (by decide) (by push_cast; linear_combination heq11_12 - 18 * ha1w2)
  have hw8 : w 8 = 0 := hzero3 ha ha0w8 ha1w8 ha2w8
  have hb2w10 : b2 * w 10 = 0 :=
    hmul_nat 28 _ (by decide) (by push_cast; linear_combination hr11 - 6 * ha1w2 - 2 * ha2w8)
  have hw10 : w 10 = 0 := hzero3 hb hb0w10 hb1w10 hb2w10
  have hb1w4 : b1 * w 4 = 0 :=
    hmul_nat 420 _ (by decide) (by push_cast; linear_combination hr13 - 12 * ha1w2 - 12 * ha2w8 - 420 * hb2w10)
  have hw4 : w 4 = 0 := hzero3 hb hb0w4 hb1w4 hb2w4
  intro g
  fin_cases g <;> assumption

/-! ### 4.3 Exact Finite `sl_2` Character Algebra (`c_0..c_4`, `h_0..h_4`, Deficit `48`) -/

private def charC0 : ℕ → ℤ | 1 => 1 | _ => 0
private def charC1 : ℕ → ℤ | 3 | 9 => 1 | _ => 0
private def charC2 : ℕ → ℤ
  | 1 | 5 | 15 | 17 => 1 | 3 | 7 | 11 => 2 | 9 => 3 | _ => 0
private def charC3 : ℕ → ℤ
  | 1 => 5 | 3 => 8 | 5 => 8 | 7 => 12 | 9 => 14 | 11 => 12 | 13 => 8
  | 15 => 7 | 17 => 7 | 19 => 3 | 21 => 1 | 23 => 2 | 25 => 1 | _ => 0
private def charC4 : ℕ → ℤ
  | 1 => 17 | 3 => 42 | 5 => 54 | 7 => 69 | 9 => 83 | 11 => 76 | 13 => 64
  | 15 => 59 | 17 => 49 | 19 => 34 | 21 => 22 | 23 => 18 | 25 => 13 | 27 => 5
  | 29 => 3 | 31 => 3 | 33 => 1 | _ => 0

private def charH0 : ℕ → ℤ := charC0
private def charH1 : ℕ → ℤ := charC1
private def charH2 (d : ℕ) : ℤ := charC2 d + charH0 d
private def charH3 (d : ℕ) : ℤ := charC3 d + charH1 d
private def charH4 (d : ℕ) : ℤ := charC4 d + charH2 d

private def oddIdx18 : Finset ℕ := (Finset.range 18).image (fun j => 2 * j + 1)

private theorem sum_range36_odd (f : ℕ → ℤ) (heven : ∀ k < 36, k % 2 = 0 → f k = 0) :
    (∑ k ∈ Finset.range 36, f k) = ∑ j ∈ Finset.range 18, f (2 * j + 1) := by
  have hsub : oddIdx18 ⊆ Finset.range 36 := by decide
  rw [← Finset.sum_subset hsub]
  · unfold oddIdx18
    exact Finset.sum_image (fun a _ b _ h => by omega)
  · intro k hk hnot
    have hklt : k < 36 := Finset.mem_range.mp hk
    apply heven k hklt
    by_contra hodd
    apply hnot
    unfold oddIdx18
    exact Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩

private theorem sl2CharMul_even_zero (a b : ℕ → ℤ)
    (ha : ∀ k < 36, k % 2 = 0 → a k = 0) (hb : ∀ k < 36, k % 2 = 0 → b k = 0)
    (d : ℕ) (hd : d % 2 = 0) :
    Statement.sl2CharMul 36 a b d = 0 := by
  unfold Statement.sl2CharMul
  refine Finset.sum_eq_zero fun d₁ hd₁ => Finset.sum_eq_zero fun d₂ hd₂ => ?_
  by_cases h1 : d₁ % 2 = 0
  · simp [ha d₁ (Finset.mem_range.mp hd₁) h1]
  · by_cases h2 : d₂ % 2 = 0
    · simp [hb d₂ (Finset.mem_range.mp hd₂) h2]
    · have hcg : Statement.cgMult d₁ d₂ d = 0 := by
        unfold Statement.cgMult
        rw [ite_eq_right]
        intro h; omega
      simp [hcg]

private def fastQ1Mul (b : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 18,
    if b (2 * j + 1) = 0 then 0 else
      b (2 * j + 1) * (Statement.cgMult 9 (2 * j + 1) d +
        Statement.cgMult 3 (2 * j + 1) d - Statement.cgMult 1 (2 * j + 1) d)

private def fastQ2Mul (b : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 18,
    if b (2 * j + 1) = 0 then 0 else
      b (2 * j + 1) * (Statement.cgMult 1 (2 * j + 1) d -
        Statement.cgMult 3 (2 * j + 1) d + Statement.cgMult 5 (2 * j + 1) d +
        Statement.cgMult 7 (2 * j + 1) d - Statement.cgMult 9 (2 * j + 1) d +
        Statement.cgMult 11 (2 * j + 1) d + Statement.cgMult 13 (2 * j + 1) d)

private def fastV1Mul (b : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 18,
    if b (2 * j + 1) = 0 then 0 else
      b (2 * j + 1) * (Statement.cgMult 9 (2 * j + 1) d + Statement.cgMult 3 (2 * j + 1) d)

private theorem sl2CharMul_Q1_eq (b : ℕ → ℤ) (hb : ∀ k < 36, k % 2 = 0 → b k = 0) (d : ℕ) :
    Statement.sl2CharMul 36 Statement.transferQ1 b d = fastQ1Mul b d := by
  unfold Statement.sl2CharMul fastQ1Mul
  have hsub : ({1, 3, 9} : Finset ℕ) ⊆ Finset.range 36 := by decide
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({9} : Finset ℕ)), Finset.sum_singleton]
    have h1 : Statement.transferQ1 1 = -1 := by decide
    have h3 : Statement.transferQ1 3 = 1 := by decide
    have h9 : Statement.transferQ1 9 = 1 := by decide
    simp only [h1, h3, h9, neg_one_mul, one_mul]
    rw [sum_range36_odd _ (fun k hk he => by simp [hb k hk he]),
      sum_range36_odd _ (fun k hk he => by simp [hb k hk he]),
      sum_range36_odd _ (fun k hk he => by simp [hb k hk he])]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hb0
    · rw [hb0]; ring
    · ring
  · intro k hk hnot
    refine Finset.sum_eq_zero fun d₂ _ => ?_
    have hk0 : Statement.transferQ1 k = 0 := by
      simp only [mem_insert, mem_singleton, not_or] at hnot
      simp [Statement.transferQ1, hnot.1, hnot.2.1, hnot.2.2]
    simp [hk0]

private theorem sl2CharMul_Q2_eq (b : ℕ → ℤ) (hb : ∀ k < 36, k % 2 = 0 → b k = 0) (d : ℕ) :
    Statement.sl2CharMul 36 Statement.transferQ2 b d = fastQ2Mul b d := by
  unfold Statement.sl2CharMul fastQ2Mul
  have hsub : ({1, 3, 5, 7, 9, 11, 13} : Finset ℕ) ⊆ Finset.range 36 := by decide
  rw [← Finset.sum_subset hsub]
  · simp only [
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 5, 7, 9, 11, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 7, 9, 11, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 9, 11, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({9, 11, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (9 : ℕ) ∉ ({11, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (11 : ℕ) ∉ ({13} : Finset ℕ)),
      Finset.sum_singleton]
    have h1 : Statement.transferQ2 1 = 1 := by decide
    have h3 : Statement.transferQ2 3 = -1 := by decide
    have h5 : Statement.transferQ2 5 = 1 := by decide
    have h7 : Statement.transferQ2 7 = 1 := by decide
    have h9 : Statement.transferQ2 9 = -1 := by decide
    have h11 : Statement.transferQ2 11 = 1 := by decide
    have h13 : Statement.transferQ2 13 = 1 := by decide
    simp only [h1, h3, h5, h7, h9, h11, h13, one_mul, neg_one_mul]
    rw [sum_range36_odd _ (fun k hk he => by simp [hb k hk he]),
      sum_range36_odd _ (fun k hk he => by simp [hb k hk he]),
      sum_range36_odd _ (fun k hk he => by simp [hb k hk he]),
      sum_range36_odd _ (fun k hk he => by simp [hb k hk he]),
      sum_range36_odd _ (fun k hk he => by simp [hb k hk he]),
      sum_range36_odd _ (fun k hk he => by simp [hb k hk he]),
      sum_range36_odd _ (fun k hk he => by simp [hb k hk he])]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hb0
    · rw [hb0]; ring
    · ring
  · intro k hk hnot
    refine Finset.sum_eq_zero fun d₂ _ => ?_
    have hall : ∀ n ∈ Finset.range 36, n ∉ ({1, 3, 5, 7, 9, 11, 13} : Finset ℕ) →
        Statement.transferQ2 n = 0 := by decide
    simp [hall k hk hnot]

private theorem sl2CharMul_V1_left_eq (b : ℕ → ℤ) (hb : ∀ k < 36, k % 2 = 0 → b k = 0) (d : ℕ) :
    Statement.sl2CharMul 36 Statement.transferV1 b d = fastV1Mul b d := by
  unfold Statement.sl2CharMul fastV1Mul
  have hsub : ({3, 9} : Finset ℕ) ⊆ Finset.range 36 := by decide
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({9} : Finset ℕ)), Finset.sum_singleton]
    have h3 : Statement.transferV1 3 = 1 := by decide
    have h9 : Statement.transferV1 9 = 1 := by decide
    simp only [h3, h9, one_mul]
    rw [sum_range36_odd _ (fun k hk he => by simp [hb k hk he]),
      sum_range36_odd _ (fun k hk he => by simp [hb k hk he]), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hb0
    · rw [hb0]; ring
    · ring
  · intro k _ hnot
    refine Finset.sum_eq_zero fun d₂ _ => ?_
    simp only [mem_insert, mem_singleton, not_or] at hnot
    simp [Statement.transferV1, hnot.1, hnot.2]

private theorem sl2CharMul_comm (N : ℕ) (a b : ℕ → ℤ) (d : ℕ) :
    Statement.sl2CharMul N a b d = Statement.sl2CharMul N b a d := by
  unfold Statement.sl2CharMul
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
  have hcg : Statement.cgMult d₂ d₁ d = Statement.cgMult d₁ d₂ d := by
    unfold Statement.cgMult
    split_ifs with h1 h2
    · rfl
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · rfl
  rw [hcg]; ring

private theorem charC_even_zero_range :
    (∀ k ∈ Finset.range 36, k % 2 = 0 → charC0 k = 0) ∧
    (∀ k ∈ Finset.range 36, k % 2 = 0 → charC1 k = 0) ∧
    (∀ k ∈ Finset.range 36, k % 2 = 0 → charC2 k = 0) ∧
    (∀ k ∈ Finset.range 36, k % 2 = 0 → charC3 k = 0) ∧
    (∀ k ∈ Finset.range 36, k % 2 = 0 → charC4 k = 0) ∧
    (∀ k ∈ Finset.range 36, k % 2 = 0 → Statement.transferV1 k = 0) ∧
    (∀ k ∈ Finset.range 36, k % 2 = 0 → Statement.transferQ1 k = 0) ∧
    (∀ k ∈ Finset.range 36, k % 2 = 0 → Statement.transferQ2 k = 0) := by decide

private theorem char_rec1_ok :
    ∀ j ∈ Finset.range 18, charC1 (2 * j + 1) =
      (if 2 * j + 1 = 1 then 1 else 0) + fastQ1Mul charC0 (2 * j + 1) := by decide

private theorem char_rec2_ok :
    ∀ j ∈ Finset.range 18, charC2 (2 * j + 1) =
      fastQ1Mul charC1 (2 * j + 1) - fastQ2Mul charC0 (2 * j + 1) := by decide

private theorem char_rec3a_ok :
    ∀ j ∈ Finset.range 9, charC3 (2 * j + 1) =
      fastQ1Mul charC2 (2 * j + 1) - fastQ2Mul charC1 (2 * j + 1) +
        fastQ1Mul charC0 (2 * j + 1) := by decide

private theorem char_rec3b_ok :
    ∀ j ∈ Finset.Ico 9 18, charC3 (2 * j + 1) =
      fastQ1Mul charC2 (2 * j + 1) - fastQ2Mul charC1 (2 * j + 1) +
        fastQ1Mul charC0 (2 * j + 1) := by decide

private theorem char_rec3_ok (j : ℕ) (hj : j < 18) :
    charC3 (2 * j + 1) =
      fastQ1Mul charC2 (2 * j + 1) - fastQ2Mul charC1 (2 * j + 1) +
        fastQ1Mul charC0 (2 * j + 1) := by
  by_cases h9 : j < 9
  · exact char_rec3a_ok j (Finset.mem_range.mpr h9)
  · exact char_rec3b_ok j (Finset.mem_Ico.mpr ⟨by omega, hj⟩)

private theorem char_rec4a_ok :
    ∀ j ∈ Finset.range 6, charC4 (2 * j + 1) =
      fastQ1Mul charC3 (2 * j + 1) - fastQ2Mul charC2 (2 * j + 1) +
        fastQ1Mul charC1 (2 * j + 1) - charC0 (2 * j + 1) := by decide

private theorem char_rec4b_ok :
    ∀ j ∈ Finset.Ico 6 12, charC4 (2 * j + 1) =
      fastQ1Mul charC3 (2 * j + 1) - fastQ2Mul charC2 (2 * j + 1) +
        fastQ1Mul charC1 (2 * j + 1) - charC0 (2 * j + 1) := by decide

private theorem char_rec4c_ok :
    ∀ j ∈ Finset.Ico 12 18, charC4 (2 * j + 1) =
      fastQ1Mul charC3 (2 * j + 1) - fastQ2Mul charC2 (2 * j + 1) +
        fastQ1Mul charC1 (2 * j + 1) - charC0 (2 * j + 1) := by decide

private theorem char_rec4_ok (j : ℕ) (hj : j < 18) :
    charC4 (2 * j + 1) =
      fastQ1Mul charC3 (2 * j + 1) - fastQ2Mul charC2 (2 * j + 1) +
        fastQ1Mul charC1 (2 * j + 1) - charC0 (2 * j + 1) := by
  by_cases h6 : j < 6
  · exact char_rec4a_ok j (Finset.mem_range.mpr h6)
  · by_cases h12 : j < 12
    · exact char_rec4b_ok j (Finset.mem_Ico.mpr ⟨by omega, h12⟩)
    · exact char_rec4c_ok j (Finset.mem_Ico.mpr ⟨by omega, hj⟩)

private theorem char_Rh_odd_ok :
    ∀ j ∈ Finset.range 18, fastV1Mul Statement.transferV1 (2 * j + 1) - charH2 (2 * j + 1) =
      if 2 * j + 1 = 13 ∨ 2 * j + 1 = 11 ∨ 2 * j + 1 = 7 ∨ 2 * j + 1 = 5 then 1 else 0 := by decide

private theorem char_Rc_odd_ok :
    ∀ j ∈ Finset.range 18, fastV1Mul Statement.transferV1 (2 * j + 1) - charC2 (2 * j + 1) =
      if 2 * j + 1 = 13 ∨ 2 * j + 1 = 11 ∨ 2 * j + 1 = 7 ∨ 2 * j + 1 = 5 ∨ 2 * j + 1 = 1
      then 1 else 0 := by decide

private theorem char_dims_ok :
    (Statement.sl2CharDim 36 charC0 = 1 ∧ Statement.sl2CharDim 36 charC1 = 12 ∧
     Statement.sl2CharDim 36 charC2 = 107 ∧ Statement.sl2CharDim 36 charC3 = 888 ∧
     Statement.sl2CharDim 36 charC4 = 7224) ∧
    (Statement.sl2CharDim 36 charH0 = 1 ∧ Statement.sl2CharDim 36 charH1 = 12 ∧
     Statement.sl2CharDim 36 charH2 = 108 ∧ Statement.sl2CharDim 36 charH3 = 900 ∧
     Statement.sl2CharDim 36 charH4 = 7332) := by decide

private theorem char_sym2_ok :
    Statement.sl2CharDim 36 Statement.transferSym2V1 = 78 ∧
    (∀ d ∈ Finset.range 36, max 0 (charC2 d - Statement.transferSym2V1 d) =
      max 0 (charH2 d - Statement.transferSym2V1 d)) ∧
    (∀ d ∈ Finset.range 36, max 0 (charC2 d - Statement.transferSym2V1 d) =
      if d = 15 ∨ d = 11 ∨ d = 9 ∨ d = 7 then 1 else if d = 3 then 2 else 0) ∧
    Statement.sl2CharDim 36 (fun d => max 0 (charC2 d - Statement.transferSym2V1 d)) = 48 := by
  decide

private theorem char_deg3_ok :
    fastV1Mul (fastV1Mul Statement.transferV1) 13 = 19 ∧
    fastV1Mul (fastV1Mul Statement.transferV1) 11 = 23 ∧
    fastV1Mul (fun d => if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 then 1 else 0) 13 = 6 ∧
    fastV1Mul (fun d => if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 then 1 else 0) 11 = 6 ∧
    fastV1Mul (fun d => if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 ∨ d = 1 then 1 else 0) 13 = 6 ∧
    fastV1Mul (fun d => if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 ∨ d = 1 then 1 else 0) 11 = 6 ∧
    Statement.sl2CharDim 36 (fun d => if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 then 1 else 0) = 36 ∧
    Statement.sl2CharDim 36 (fun d => if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 ∨ d = 1 then 1 else 0) = 37 := by
  decide

/-- Degree 0–4 hypothetical target character-table arithmetic for Theorem 14(1)–(2) (the
consequence for invariant ideals is proved in `DominoLefschetz.TransferIdeal`). -/
theorem transfer_character_summary :
    ∃ c0 c1 c2 c3 c4 h0 h1 h2 h3 h4 : ℕ → ℤ,
      (∀ d < 36, c0 d = if d = 1 then 1 else 0) ∧
      (∀ d < 36, c1 d = (if d = 1 then 1 else 0) + Statement.sl2CharMul 36 Statement.transferQ1 c0 d ∧
        c1 d = Statement.transferV1 d) ∧
      (∀ d < 36, c2 d = Statement.sl2CharMul 36 Statement.transferQ1 c1 d -
        Statement.sl2CharMul 36 Statement.transferQ2 c0 d) ∧
      (∀ d < 36, c3 d = Statement.sl2CharMul 36 Statement.transferQ1 c2 d -
        Statement.sl2CharMul 36 Statement.transferQ2 c1 d +
        Statement.sl2CharMul 36 Statement.transferQ1 c0 d) ∧
      (∀ d < 36, c4 d = Statement.sl2CharMul 36 Statement.transferQ1 c3 d -
        Statement.sl2CharMul 36 Statement.transferQ2 c2 d +
        Statement.sl2CharMul 36 Statement.transferQ1 c1 d - c0 d) ∧
      (∀ d < 36, h0 d = c0 d) ∧
      (∀ d < 36, h1 d = c1 d) ∧
      (∀ d < 36, h2 d = c2 d + h0 d) ∧
      (∀ d < 36, h3 d = c3 d + h1 d) ∧
      (∀ d < 36, h4 d = c4 d + h2 d) ∧
      (Statement.sl2CharDim 36 c0 = 1 ∧ Statement.sl2CharDim 36 c1 = 12 ∧
       Statement.sl2CharDim 36 c2 = 107 ∧ Statement.sl2CharDim 36 c3 = 888 ∧
       Statement.sl2CharDim 36 c4 = 7224) ∧
      (Statement.sl2CharDim 36 h0 = 1 ∧ Statement.sl2CharDim 36 h1 = 12 ∧
       Statement.sl2CharDim 36 h2 = 108 ∧ Statement.sl2CharDim 36 h3 = 900 ∧
       Statement.sl2CharDim 36 h4 = 7332) ∧
      (∀ d < 36, Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - h2 d =
        if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 then 1 else 0) ∧
      (∀ d < 36, Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - c2 d =
        if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 ∨ d = 1 then 1 else 0) ∧
      (Statement.sl2CharDim 36
          (fun d => Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - h2 d) = 36 ∧
       Statement.sl2CharDim 36
          (fun d => Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - c2 d) = 37) ∧
      (Statement.sl2CharMul 36 (Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1)
          Statement.transferV1 13 = 19 ∧
       Statement.sl2CharMul 36 (Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1)
          Statement.transferV1 11 = 23 ∧
       Statement.sl2CharMul 36
          (fun d => Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - h2 d)
          Statement.transferV1 13 = 6 ∧
       Statement.sl2CharMul 36
          (fun d => Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - h2 d)
          Statement.transferV1 11 = 6 ∧
       Statement.sl2CharMul 36
          (fun d => Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - c2 d)
          Statement.transferV1 13 = 6 ∧
       Statement.sl2CharMul 36
          (fun d => Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - c2 d)
          Statement.transferV1 11 = 6 ∧
       c3 13 = 8 ∧ c3 11 = 12 ∧ h3 13 = 8 ∧ h3 11 = 12) ∧
      (Statement.sl2CharDim 36 Statement.transferSym2V1 = 78 ∧
       (∀ d < 36, max 0 (c2 d - Statement.transferSym2V1 d) =
         max 0 (h2 d - Statement.transferSym2V1 d)) ∧
       (∀ d < 36, max 0 (c2 d - Statement.transferSym2V1 d) =
         if d = 15 ∨ d = 11 ∨ d = 9 ∨ d = 7 then 1 else if d = 3 then 2 else 0) ∧
       Statement.sl2CharDim 36 (fun d => max 0 (c2 d - Statement.transferSym2V1 d)) = 48) ∧
      (c4 33 = 1 ∧ c4 31 = 3 ∧ c4 29 = 3 ∧ c4 27 = 5 ∧ c4 25 = 13 ∧ c4 23 = 18 ∧ c4 21 = 22 ∧
       h4 33 = 1 ∧ h4 31 = 3 ∧ h4 29 = 3 ∧ h4 27 = 5 ∧ h4 25 = 13 ∧ h4 23 = 18 ∧ h4 21 = 22) := by
  have he0 : ∀ k < 36, k % 2 = 0 → charC0 k = 0 :=
    fun k hk => charC_even_zero_range.1 k (Finset.mem_range.mpr hk)
  have he1 : ∀ k < 36, k % 2 = 0 → charC1 k = 0 :=
    fun k hk => charC_even_zero_range.2.1 k (Finset.mem_range.mpr hk)
  have he2 : ∀ k < 36, k % 2 = 0 → charC2 k = 0 :=
    fun k hk => charC_even_zero_range.2.2.1 k (Finset.mem_range.mpr hk)
  have he3 : ∀ k < 36, k % 2 = 0 → charC3 k = 0 :=
    fun k hk => charC_even_zero_range.2.2.2.1 k (Finset.mem_range.mpr hk)
  have he4 : ∀ k < 36, k % 2 = 0 → charC4 k = 0 :=
    fun k hk => charC_even_zero_range.2.2.2.2.1 k (Finset.mem_range.mpr hk)
  have heV1 : ∀ k < 36, k % 2 = 0 → Statement.transferV1 k = 0 :=
    fun k hk => charC_even_zero_range.2.2.2.2.2.1 k (Finset.mem_range.mpr hk)
  have heQ1 : ∀ k < 36, k % 2 = 0 → Statement.transferQ1 k = 0 :=
    fun k hk => charC_even_zero_range.2.2.2.2.2.2.1 k (Finset.mem_range.mpr hk)
  have heQ2 : ∀ k < 36, k % 2 = 0 → Statement.transferQ2 k = 0 :=
    fun k hk => charC_even_zero_range.2.2.2.2.2.2.2 k (Finset.mem_range.mpr hk)
  have hRh_all : ∀ d < 36, Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - charH2 d =
      if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 then 1 else 0 := by
    intro d hd
    by_cases hpar : d % 2 = 0
    · rw [sl2CharMul_even_zero _ _ heV1 heV1 d hpar]
      have hh2 : charH2 d = 0 := by simp [charH2, charH0, he2 d hd hpar, he0 d hd hpar]
      rw [hh2, sub_zero, ite_eq_right (by omega)]
    · have hdeq : d = 2 * (d / 2) + 1 := by omega
      rw [sl2CharMul_V1_left_eq _ heV1, hdeq]
      exact char_Rh_odd_ok (d / 2) (Finset.mem_range.mpr (by omega))
  have hRc_all : ∀ d < 36, Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - charC2 d =
      if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 ∨ d = 1 then 1 else 0 := by
    intro d hd
    by_cases hpar : d % 2 = 0
    · rw [sl2CharMul_even_zero _ _ heV1 heV1 d hpar, he2 d hd hpar, sub_zero, ite_eq_right (by omega)]
    · have hdeq : d = 2 * (d / 2) + 1 := by omega
      rw [sl2CharMul_V1_left_eq _ heV1, hdeq]
      exact char_Rc_odd_ok (d / 2) (Finset.mem_range.mpr (by omega))
  have hV1sq_eq : ∀ d < 36, Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d =
      fastV1Mul Statement.transferV1 d := fun d _ => sl2CharMul_V1_left_eq _ heV1 d
  have hV1sq_even : ∀ k < 36, k % 2 = 0 →
      Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 k = 0 :=
    fun k _ hk => sl2CharMul_even_zero _ _ heV1 heV1 k hk
  have hc0_eq : ∀ d ∈ Finset.range 36, charC0 d = if d = 1 then 1 else 0 := by decide
  have hc1_eq : ∀ d ∈ Finset.range 36, charC1 d = Statement.transferV1 d := by decide
  refine ⟨charC0, charC1, charC2, charC3, charC4, charH0, charH1, charH2, charH3, charH4,
    fun d hd => hc0_eq d (Finset.mem_range.mpr hd), ?_, ?_, ?_, ?_,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    char_dims_ok.1, char_dims_ok.2, hRh_all, hRc_all, ?_, ?_,
    ⟨char_sym2_ok.1, fun d hd => char_sym2_ok.2.1 d (Finset.mem_range.mpr hd),
     fun d hd => char_sym2_ok.2.2.1 d (Finset.mem_range.mpr hd), char_sym2_ok.2.2.2⟩,
    by decide⟩
  · intro d hd
    refine ⟨?_, hc1_eq d (Finset.mem_range.mpr hd)⟩
    by_cases hpar : d % 2 = 0
    · rw [he1 d hd hpar, sl2CharMul_even_zero _ _ heQ1 he0 d hpar, ite_eq_right (by omega), add_zero]
    · have hdeq : d = 2 * (d / 2) + 1 := by omega
      rw [sl2CharMul_Q1_eq _ he0, hdeq]
      exact char_rec1_ok (d / 2) (Finset.mem_range.mpr (by omega))
  · intro d hd
    by_cases hpar : d % 2 = 0
    · rw [he2 d hd hpar, sl2CharMul_even_zero _ _ heQ1 he1 d hpar,
        sl2CharMul_even_zero _ _ heQ2 he0 d hpar, sub_zero]
    · have hdeq : d = 2 * (d / 2) + 1 := by omega
      rw [sl2CharMul_Q1_eq _ he1, sl2CharMul_Q2_eq _ he0, hdeq]
      exact char_rec2_ok (d / 2) (Finset.mem_range.mpr (by omega))
  · intro d hd
    by_cases hpar : d % 2 = 0
    · rw [he3 d hd hpar, sl2CharMul_even_zero _ _ heQ1 he2 d hpar,
        sl2CharMul_even_zero _ _ heQ2 he1 d hpar, sl2CharMul_even_zero _ _ heQ1 he0 d hpar]
      ring
    · have hdeq : d = 2 * (d / 2) + 1 := by omega
      rw [sl2CharMul_Q1_eq _ he2, sl2CharMul_Q2_eq _ he1, sl2CharMul_Q1_eq _ he0, hdeq]
      exact char_rec3_ok (d / 2) (by omega)
  · intro d hd
    by_cases hpar : d % 2 = 0
    · rw [he4 d hd hpar, sl2CharMul_even_zero _ _ heQ1 he3 d hpar,
        sl2CharMul_even_zero _ _ heQ2 he2 d hpar, sl2CharMul_even_zero _ _ heQ1 he1 d hpar,
        he0 d hd hpar]
      ring
    · have hdeq : d = 2 * (d / 2) + 1 := by omega
      rw [sl2CharMul_Q1_eq _ he3, sl2CharMul_Q2_eq _ he2, sl2CharMul_Q1_eq _ he1, hdeq]
      exact char_rec4_ok (d / 2) (by omega)
  · constructor
    · rw [show Statement.sl2CharDim 36
          (fun d => Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - charH2 d) =
          Statement.sl2CharDim 36 (fun d => if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 then 1 else 0) from
        Finset.sum_congr rfl fun d hd => by dsimp only; rw [hRh_all d (Finset.mem_range.mp hd)]]
      exact char_deg3_ok.2.2.2.2.2.2.1
    · rw [show Statement.sl2CharDim 36
          (fun d => Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1 d - charC2 d) =
          Statement.sl2CharDim 36
            (fun d => if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 ∨ d = 1 then 1 else 0) from
        Finset.sum_congr rfl fun d hd => by dsimp only; rw [hRc_all d (Finset.mem_range.mp hd)]]
      exact char_deg3_ok.2.2.2.2.2.2.2
  · have hmul_congr : ∀ (a₁ a₂ : ℕ → ℤ) (d : ℕ),
        (∀ k < 36, a₁ k = a₂ k) →
        Statement.sl2CharMul 36 a₁ Statement.transferV1 d =
          Statement.sl2CharMul 36 a₂ Statement.transferV1 d := by
      intro a₁ a₂ d h
      unfold Statement.sl2CharMul
      exact Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ _ => by
        rw [h d₁ (Finset.mem_range.mp hd₁)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
    · rw [sl2CharMul_comm, sl2CharMul_V1_left_eq _ hV1sq_even]
      have h1 : fastV1Mul (Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1) 13 =
          fastV1Mul (fastV1Mul Statement.transferV1) 13 :=
        Finset.sum_congr rfl fun j hj => by
          rw [hV1sq_eq (2 * j + 1) (by have := Finset.mem_range.mp hj; omega)]
      rw [h1]; exact char_deg3_ok.1
    · rw [sl2CharMul_comm, sl2CharMul_V1_left_eq _ hV1sq_even]
      have h1 : fastV1Mul (Statement.sl2CharMul 36 Statement.transferV1 Statement.transferV1) 11 =
          fastV1Mul (fastV1Mul Statement.transferV1) 11 :=
        Finset.sum_congr rfl fun j hj => by
          rw [hV1sq_eq (2 * j + 1) (by have := Finset.mem_range.mp hj; omega)]
      rw [h1]; exact char_deg3_ok.2.1
    · rw [hmul_congr _ _ 13 hRh_all, sl2CharMul_comm,
        sl2CharMul_V1_left_eq _ (fun k _ hk => ite_eq_right (by omega))]
      exact char_deg3_ok.2.2.1
    · rw [hmul_congr _ _ 11 hRh_all, sl2CharMul_comm,
        sl2CharMul_V1_left_eq _ (fun k _ hk => ite_eq_right (by omega))]
      exact char_deg3_ok.2.2.2.1
    · rw [hmul_congr _ _ 13 hRc_all, sl2CharMul_comm,
        sl2CharMul_V1_left_eq _ (fun k _ hk => ite_eq_right (by omega))]
      exact char_deg3_ok.2.2.2.2.1
    · rw [hmul_congr _ _ 11 hRc_all, sl2CharMul_comm,
        sl2CharMul_V1_left_eq _ (fun k _ hk => ite_eq_right (by omega))]
      exact char_deg3_ok.2.2.2.2.2.1

end Theorem14Algebra

end DominoLefschetz
