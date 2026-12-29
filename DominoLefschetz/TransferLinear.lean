/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.FreeDerivation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# Explicit Linear Algebra for the Highest-Weight Tensors

`gen11_kernel` treats linear relations over `ℂ` among the twelve tensors `transferGen11`, with one
shared nonzero block `a` and separate blocks `b`, `c` for the six left and the six right tensors.
`hw12_eq`, `hw10_eq`, `hw6_eq` and `hw4_eq` show that a tensor in `V_1 ⊗ V_1` that has weight `12`,
`10`, `6` or `4` and is killed by the raising operator is a scalar multiple of the fixed tensor
`relHW13`, or a member of the family `relHW11`, `relHW7` or `relHW5`, respectively.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.TransferIdeal
open DominoLefschetz.Statement Module
theorem gen11_kernel (a0 a1 a2 bl0 bl1 bl2 br0 br1 br2 cl0 cl1 cr0 cr1 v0 v1 x2 x3 v6 v7 x8 x9 : ℂ)
    (ha : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0)
    (h : ∀ p : Fin 12 × Fin 12 × Fin 12,
      v0 * transferGen11 a0 a1 a2 bl0 bl1 bl2 cl0 cl1 0 p +
      v1 * transferGen11 a0 a1 a2 bl0 bl1 bl2 cl0 cl1 1 p +
      x2 * transferGen11 a0 a1 a2 bl0 bl1 bl2 cl0 cl1 2 p +
      x3 * transferGen11 a0 a1 a2 bl0 bl1 bl2 cl0 cl1 3 p +
      transferGen11 a0 a1 a2 bl0 bl1 bl2 cl0 cl1 4 p +
      transferGen11 a0 a1 a2 bl0 bl1 bl2 cl0 cl1 5 p +
      v6 * transferGen11 a0 a1 a2 br0 br1 br2 cr0 cr1 6 p +
      v7 * transferGen11 a0 a1 a2 br0 br1 br2 cr0 cr1 7 p +
      x8 * transferGen11 a0 a1 a2 br0 br1 br2 cr0 cr1 8 p +
      x9 * transferGen11 a0 a1 a2 br0 br1 br2 cr0 cr1 9 p +
      transferGen11 a0 a1 a2 br0 br1 br2 cr0 cr1 10 p +
      transferGen11 a0 a1 a2 br0 br1 br2 cr0 cr1 11 p = 0) :
    (v0 = 0 ∧ v1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ v6 = 0 ∧ v7 = 0 ∧ x8 = 0 ∧ x9 = 0) ∧
    (bl0 = 0 ∧ bl1 = 0 ∧ bl2 = 0) ∧ (br0 = 0 ∧ br1 = 0 ∧ br2 = 0) ∧
    (cl0 = 0 ∧ cl1 = 0) ∧ (cr0 = 0 ∧ cr1 = 0) := by
  have r0 : (-5) * (x3 * a1) + (-2) * cr1 = 0 := by
    have e := h (0, 9, 10)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r1 : (1) * (x3 * a1) + (-2) * cr1 = 0 := by
    have e := h (0, 10, 9)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r2 : (-5) * (x3 * a2) + (-1) * (x9 * a1) = 0 := by
    have e := h (9, 0, 10)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r3 : (1) * (x3 * a2) + (-1) * (x9 * a1) = 0 := by
    have e := h (9, 1, 9)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r4 : (-1) * cl1 + (-1) * (x9 * a2) = 0 := by
    have e := h (9, 9, 1)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r5 : (2) * cl1 + (-1) * (x9 * a2) = 0 := by
    have e := h (9, 10, 0)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r6 : (264) * v1 + (12) * (x8 * a1) + (420) * br1 = 0 := by
    have e := h (0, 2, 11)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r7 : (6) * (x2 * a1) + (2) * (x8 * a2) + (28) * br2 = 0 := by
    have e := h (0, 9, 4)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r8 : (-12) * (x2 * a1) + (8) * (x8 * a2) + (-140) * br2 = 0 := by
    have e := h (0, 10, 3)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r9 : (-6) * v1 + (12) * (x8 * a1) + (15) * br1 = 0 := by
    have e := h (2, 2, 9)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r10 : (-44) * v1 + (-20) * (x3 * a0) + (-12) * (x8 * a1) = 0 := by
    have e := h (3, 0, 10)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r11 : (-7) * (x2 * a1) + (-35) * bl1 + (-12) * (x8 * a2) = 0 := by
    have e := h (3, 9, 1)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r12 : (6) * (x2 * a2) + (4) * v7 + (4) * (x9 * a0) = 0 := by
    have e := h (9, 0, 4)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r13 : (-12) * (x2 * a2) + (1) * v7 + (-5) * (x9 * a0) = 0 := by
    have e := h (9, 1, 3)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r14 : (12) * (x2 * a2) + (15) * bl2 + (-6) * v7 = 0 := by
    have e := h (9, 2, 2)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r15 : (-28) * v6 + (-8) * (x8 * a0) + (-392) * br0 + (-56) * cr0 = 0 := by
    have e := h (0, 0, 7)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r16 : (-91) * v6 + (-14) * (x8 * a0) + (196) * br0 + (70) * cr0 = 0 := by
    have e := h (0, 1, 6)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r17 : (-150) * v0 + (-60) * (x2 * a0) + (-350) * v6 + (-100) * cr0 = 0 := by
    have e := h (1, 3, 3)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r18 : (-396) * v0 + (-360) * v6 + (-48) * (x8 * a0) + (-210) * br0 = 0 := by
    have e := h (2, 0, 5)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r19 : (900) * v0 + (450) * v6 + (60) * (x8 * a0) + (-750) * br0 = 0 := by
    have e := h (2, 2, 3)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r20 : (-450) * v0 + (-60) * (x2 * a0) + (750) * bl0 + (-900) * v6 = 0 := by
    have e := h (3, 2, 2)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r21 : (350) * v0 + (100) * cl0 + (150) * v6 + (60) * (x8 * a0) = 0 := by
    have e := h (3, 3, 1)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have r22 : (91) * v0 + (14) * (x2 * a0) + (-196) * bl0 + (-70) * cl0 = 0 := by
    have e := h (6, 1, 0)
    simp [transferGen11, tensorCG_RV, tensorCG_VR, iterF2, applyF2, relHW13, relHW11, relHW7, relHW5] at e
    linear_combination e
  have s0 : v0 = 0 := by linear_combination ((865) / 67032) * r15 + ((1205) / 117306) * r16 + ((-1) / 27930) * r17 + ((-113) / 16758) * r18 + ((-13) / 5985) * r19 + ((2) / 5985) * r20 + ((5) / 5586) * r21 + ((25) / 19551) * r22
  have s1 : v1 = ((-3) / 2) * br1 := by linear_combination ((1) / 270) * r6 + ((-1) / 270) * r9
  have s2 : (x2 * a0) = 0 := by linear_combination ((655) / 9576) * r15 + ((505) / 16758) * r16 + ((-103) / 5985) * r17 + ((-15) / 532) * r18 + ((-41) / 2052) * r19 + ((13) / 2565) * r20 + ((65) / 4788) * r21 + ((325) / 16758) * r22
  have s3 : (x2 * a1) = (-7) * br2 := by linear_combination ((1) / 9) * r7 + ((-1) / 36) * r8
  have s4 : (x2 * a2) = ((-4) / 9) * (x9 * a0) := by linear_combination ((1) / 54) * r12 + ((-2) / 27) * r13
  have s5 : (x3 * a0) = ((9) / 2) * br1 := by linear_combination ((-1) / 108) * r6 + ((-11) / 270) * r9 + ((-1) / 20) * r10
  have s6 : (x3 * a1) = 0 := by linear_combination ((-1) / 6) * r0 + ((1) / 6) * r1
  have s7 : (x3 * a2) = 0 := by linear_combination ((-1) / 6) * r2 + ((1) / 6) * r3
  have s8 : bl0 = 0 := by linear_combination ((395) / 67032) * r15 + ((335) / 117306) * r16 + ((-109) / 83790) * r17 + ((-107) / 25137) * r18 + ((-41) / 35910) * r19 + ((37) / 35910) * r20 + ((-34) / 41895) * r21 + ((-68) / 58653) * r22
  have s9 : bl1 = (-1) * br2 := by linear_combination ((-5) / 63) * r7 + ((-29) / 1260) * r8 + ((-1) / 35) * r11
  have s10 : bl2 = ((2) / 9) * (x9 * a0) := by linear_combination ((2) / 27) * r12 + ((14) / 135) * r13 + ((1) / 15) * r14
  have s11 : cl0 = 0 := by linear_combination ((1871) / 134064) * r15 + ((2671) / 234612) * r16 + ((43) / 279300) * r17 + ((-125) / 50274) * r18 + ((-1301) / 359100) * r19 + ((-43) / 29925) * r20 + ((859) / 139650) * r21 + ((-215) / 39102) * r22
  have s12 : cl1 = 0 := by linear_combination ((-1) / 3) * r4 + ((1) / 3) * r5
  have s13 : v6 = 0 := by linear_combination ((-409) / 67032) * r15 + ((-559) / 117306) * r16 + ((17) / 209475) * r17 + ((257) / 150822) * r18 + ((79) / 53865) * r19 + ((-68) / 89775) * r20 + ((-17) / 8379) * r21 + ((-170) / 58653) * r22
  have s14 : v7 = ((-1) / 3) * (x9 * a0) := by linear_combination ((2) / 9) * r12 + ((1) / 9) * r13
  have s15 : (x8 * a0) = 0 := by linear_combination ((-1595) / 19152) * r15 + ((-2245) / 33516) * r16 + ((-1) / 3990) * r17 + ((845) / 21546) * r18 + ((463) / 30780) * r19 + ((2) / 855) * r20 + ((5) / 798) * r21 + ((25) / 2793) * r22
  have s16 : (x8 * a1) = (-2) * br1 := by linear_combination ((1) / 540) * r6 + ((11) / 135) * r9
  have s17 : (x8 * a2) = (7) * br2 := by linear_combination ((1) / 6) * r7 + ((1) / 12) * r8
  have s19 : (x9 * a1) = 0 := by linear_combination ((-1) / 6) * r2 + ((-5) / 6) * r3
  have s20 : (x9 * a2) = 0 := by linear_combination ((-2) / 3) * r4 + ((-1) / 3) * r5
  have s21 : br0 = 0 := by linear_combination ((173) / 33516) * r15 + ((241) / 58653) * r16 + ((-1) / 69825) * r17 + ((-593) / 150822) * r18 + ((-20) / 10773) * r19 + ((4) / 29925) * r20 + ((1) / 2793) * r21 + ((10) / 19551) * r22
  have s24 : cr0 = 0 := by linear_combination ((-2617) / 67032) * r15 + ((-986) / 58653) * r16 + ((4) / 41895) * r17 + ((6355) / 301644) * r18 + ((2179) / 215460) * r19 + ((-16) / 17955) * r20 + ((-20) / 8379) * r21 + ((-200) / 58653) * r22
  have s25 : cr1 = 0 := by linear_combination ((-1) / 12) * r0 + ((-5) / 12) * r1
  have hs : x9 * a0 = 0 := by
    by_contra hne
    have hx : x9 ≠ 0 := left_ne_zero_of_mul hne
    have ha0 : a0 ≠ 0 := right_ne_zero_of_mul hne
    have h2 : a2 = 0 := (mul_eq_zero.1 s20).resolve_left hx
    rw [h2] at s4
    exact hne (by linear_combination ((9 : ℂ) / 4) * s4)
  have ht : br1 = 0 := by
    by_contra hne
    have ha0 : a0 ≠ 0 := by
      rintro rfl
      exact hne (by linear_combination (-(2 : ℂ) / 9) * s5)
    have h8 : x8 = 0 := (mul_eq_zero.1 s15).resolve_right ha0
    rw [h8] at s16
    exact hne (by linear_combination ((1 : ℂ) / 2) * s16)
  have hu : br2 = 0 := by
    by_contra hne
    have h21 : x2 * a1 ≠ 0 := by
      rw [s3]; exact mul_ne_zero (by norm_num) hne
    have h82 : x8 * a2 ≠ 0 := by
      rw [s17]; exact mul_ne_zero (by norm_num) hne
    have h81 : x8 * a1 = 0 := by rw [s16, ht, mul_zero]
    exact mul_ne_zero (left_ne_zero_of_mul h82) (right_ne_zero_of_mul h21) h81
  rw [hs] at s4 s10 s14
  rw [ht] at s1 s5 s16
  rw [hu] at s3 s9 s17
  have three : ∀ x : ℂ, x * a0 = 0 → x * a1 = 0 → x * a2 = 0 → x = 0 := by
    intro x h0 h1 h2
    rcases ha with h | h | h
    · exact (mul_eq_zero.1 h0).resolve_right h
    · exact (mul_eq_zero.1 h1).resolve_right h
    · exact (mul_eq_zero.1 h2).resolve_right h
  refine ⟨⟨s0, by simpa using s1, three _ s2 (by simpa using s3) (by simpa using s4),
    three _ (by simpa using s5) s6 s7, s13, by simpa using s14,
    three _ s15 (by simpa using s16) (by simpa using s17), three _ hs s19 s20⟩,
    ⟨s8, by simpa using s9, by simpa using s10⟩, ⟨s21, ht, hu⟩,
    ⟨s11, s12⟩, ⟨s24, s25⟩⟩

/-- raising operator on functions of two indices -/
noncomputable def applyE2 (u : Fin 12 × Fin 12 → ℂ) (p : Fin 12 × Fin 12) : ℂ :=
  (if h1 : p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 then
      (sl2E1Step (p.1.1 + 1) : ℂ) * u (⟨p.1.1 + 1, h1.2⟩, p.2) else 0) +
  (if h2 : p.2.1 ≠ 8 ∧ p.2.1 + 1 < 12 then
      (sl2E1Step (p.2.1 + 1) : ℂ) * u (p.1, ⟨p.2.1 + 1, h2.2⟩) else 0)

theorem hw12_eq {u : Fin 12 × Fin 12 → ℂ} (hs : ∀ p, v1Weight p.1 + v1Weight p.2 ≠ 12 → u p = 0)
    (he : ∀ p, applyE2 u p = 0) : u = fun p => (u (0, 2) / 4) * relHW13 p := by
  have e1 := he (0, 1)
  simp [applyE2, sl2E1Step] at e1
  have e2 := he (1, 0)
  simp [applyE2, sl2E1Step] at e2
  funext ⟨i, j⟩
  by_cases h : v1Weight i + v1Weight j = 12
  · have hc : (i, j) = ((0, 2) : Fin 12 × Fin 12) ∨ (i, j) = ((1, 1) : Fin 12 × Fin 12) ∨
        (i, j) = ((2, 0) : Fin 12 × Fin 12) := by
      revert h; revert i j; decide
    rcases hc with h | h | h <;> rw [h] <;> simp [relHW13] <;> grind
  · rw [hs _ h]
    have : relHW13 (K := ℂ) (i, j) = 0 := by
      revert h
      fin_cases i <;> fin_cases j <;> first | (intro _; rfl) | (intro h; exact absurd (by decide) h)
    rw [this, mul_zero]

theorem hw10_eq {u : Fin 12 × Fin 12 → ℂ} (hs : ∀ p, v1Weight p.1 + v1Weight p.2 ≠ 10 → u p = 0)
    (he : ∀ p, applyE2 u p = 0) : u = relHW11 (-u (0, 3) / 4) (u (0, 9)) (u (9, 0)) := by
  have e1 := he (0, 2)
  simp [applyE2, sl2E1Step] at e1
  have e2 := he (1, 1)
  simp [applyE2, sl2E1Step] at e2
  have e3 := he (2, 0)
  simp [applyE2, sl2E1Step] at e3
  funext ⟨i, j⟩
  by_cases h : v1Weight i + v1Weight j = 10
  · have hc : (i, j) ∈ ([(0, 3), (1, 2), (2, 1), (3, 0), (0, 9), (9, 0)] : List (Fin 12 × Fin 12)) := by
      revert h; revert i j; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h <;> rw [h] <;> simp [relHW11] <;> grind
  · rw [hs _ h]
    symm
    revert h
    fin_cases i <;> fin_cases j <;> first | (intro _; rfl) | (intro h; exact absurd (by decide) h)

theorem hw6_eq {u : Fin 12 × Fin 12 → ℂ} (hs : ∀ p, v1Weight p.1 + v1Weight p.2 ≠ 6 → u p = 0)
    (he : ∀ p, applyE2 u p = 0) : u = relHW7 (-u (0, 5) / 14) (u (2, 9)) (u (9, 2)) := by
  have e1 := he (0, 4)
  have e2 := he (1, 3)
  have e3 := he (2, 2)
  have e4 := he (3, 1)
  have e5 := he (4, 0)
  have f1 := he (0, 10)
  have f2 := he (1, 9)
  have f3 := he (10, 0)
  have f4 := he (9, 1)
  simp [applyE2, sl2E1Step] at e1 e2 e3 e4 e5 f1 f2 f3 f4
  funext ⟨i, j⟩
  by_cases h : v1Weight i + v1Weight j = 6
  · have hc : (i, j) ∈ ([(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0), (0, 11), (1, 10), (2, 9),
        (9, 2), (10, 1), (11, 0)] : List (Fin 12 × Fin 12)) := by
      revert h; revert i j; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp [relHW7] <;> grind
  · rw [hs _ h]
    symm
    revert h
    fin_cases i <;> fin_cases j <;> first | (intro _; rfl) | (intro h; exact absurd (by decide) h)

theorem hw4_eq {u : Fin 12 × Fin 12 → ℂ} (hs : ∀ p, v1Weight p.1 + v1Weight p.2 ≠ 4 → u p = 0)
    (he : ∀ p, applyE2 u p = 0) : u = relHW5 (u (0, 6) / 28) (u (9, 9)) := by
  have e1 := he (0, 5)
  have e2 := he (1, 4)
  have e3 := he (2, 3)
  have e4 := he (3, 2)
  have e5 := he (4, 1)
  have e6 := he (5, 0)
  have f1 := he (0, 11)
  have f2 := he (1, 10)
  have f3 := he (2, 9)
  have g1 := he (11, 0)
  have g2 := he (10, 1)
  have g3 := he (9, 2)
  simp [applyE2, sl2E1Step] at e1 e2 e3 e4 e5 e6 f1 f2 f3 g1 g2 g3
  funext ⟨i, j⟩
  by_cases h : v1Weight i + v1Weight j = 4
  · have hc : (i, j) ∈ ([(0, 6), (1, 5), (2, 4), (3, 3), (4, 2), (5, 1), (6, 0), (9, 9), (1, 11),
        (2, 10), (3, 9), (9, 3), (10, 2), (11, 1)] : List (Fin 12 × Fin 12)) := by
      revert h; revert i j; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      simp [relHW5] <;> grind
  · rw [hs _ h]
    symm
    revert h
    fin_cases i <;> fin_cases j <;> first | (intro _; rfl) | (intro h; exact absurd (by decide) h)
end DominoLefschetz.TransferIdeal
