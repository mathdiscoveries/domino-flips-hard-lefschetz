/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.GordanCertData

set_option autoImplicit false

/-!
# Zero-Mathlib Gordan Dual Kernel Verification Shard 0

Verifies subtrees `uSub0`, `uSub1` (strict BST order, `u > 0`, valid support witnesses,
exact sizes `305`, `305`) and ideals `0`..`12` of `L(3, 6)` (exact generator counts
and `rowDotOpt = some 0` across all allowed local multipliers) purely via kernel `rfl`.
-/

@[expose] public section

namespace DominoLefschetz.GordanCert

theorem uSub0_ok : checkTreeBounds 0 337023661119418026281 uSub0 = some 305 := rfl

theorem uSub1_ok : checkTreeBounds 337023661119418026281 337311328823179102498 uSub1 = some 305 := rfl

theorem ideal_0_ok : checkIdeal36 uTree36 0 = true := rfl

theorem ideal_0_cnt : (multsOfIdeal36 0).length = 3 := rfl

theorem ideal_1_ok : checkIdeal36 uTree36 2 = true := rfl

theorem ideal_1_cnt : (multsOfIdeal36 2).length = 5 := rfl

theorem ideal_2_ok : checkIdeal36 uTree36 3 = true := rfl

theorem ideal_2_cnt : (multsOfIdeal36 3).length = 8 := rfl

theorem ideal_3_ok : checkIdeal36 uTree36 8 = true := rfl

theorem ideal_3_cnt : (multsOfIdeal36 8).length = 5 := rfl

theorem ideal_4_ok : checkIdeal36 uTree36 10 = true := rfl

theorem ideal_4_cnt : (multsOfIdeal36 10).length = 13 := rfl

theorem ideal_5_ok : checkIdeal36 uTree36 11 = true := rfl

theorem ideal_5_cnt : (multsOfIdeal36 11).length = 21 := rfl

theorem ideal_6_ok : checkIdeal36 uTree36 14 = true := rfl

theorem ideal_6_cnt : (multsOfIdeal36 14).length = 19 := rfl

theorem ideal_7_ok : checkIdeal36 uTree36 15 = true := rfl

theorem ideal_7_cnt : (multsOfIdeal36 15).length = 28 := rfl

theorem ideal_8_ok : checkIdeal36 uTree36 24 = true := rfl

theorem ideal_8_cnt : (multsOfIdeal36 24).length = 8 := rfl

theorem ideal_9_ok : checkIdeal36 uTree36 26 = true := rfl

theorem ideal_9_cnt : (multsOfIdeal36 26).length = 21 := rfl

theorem ideal_10_ok : checkIdeal36 uTree36 27 = true := rfl

theorem ideal_10_cnt : (multsOfIdeal36 27).length = 32 := rfl

theorem ideal_11_ok : checkIdeal36 uTree36 30 = true := rfl

theorem ideal_11_cnt : (multsOfIdeal36 30).length = 28 := rfl

theorem ideal_12_ok : checkIdeal36 uTree36 31 = true := rfl

theorem ideal_12_cnt : (multsOfIdeal36 31).length = 41 := rfl

end DominoLefschetz.GordanCert
