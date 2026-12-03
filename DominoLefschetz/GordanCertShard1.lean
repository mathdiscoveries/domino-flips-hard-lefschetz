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
# Zero-Mathlib Gordan Dual Kernel Verification Shard 1

Verifies subtrees `uSub2`, `uSub3` (strict BST order, `u > 0`, valid support witnesses,
exact sizes `305`, `305`) and ideals `13`..`22` of `L(3, 6)` (exact generator counts
and `rowDotOpt = some 0` across all allowed local multipliers) purely via kernel `rfl`.
-/

@[expose] public section

namespace DominoLefschetz.GordanCert

theorem uSub2_ok : checkTreeBounds 337311328823179102498 337311891631365046564 uSub2 = some 305 := rfl

theorem uSub3_ok : checkTreeBounds 337311891631365046564 337311891633546094000 uSub3 = some 305 := rfl

theorem ideal_13_ok : checkIdeal36 uTree36 35 = true := rfl

theorem ideal_13_cnt : (multsOfIdeal36 35).length = 8 := rfl

theorem ideal_14_ok : checkIdeal36 uTree36 43 = true := rfl

theorem ideal_14_cnt : (multsOfIdeal36 43).length = 22 := rfl

theorem ideal_15_ok : checkIdeal36 uTree36 47 = true := rfl

theorem ideal_15_cnt : (multsOfIdeal36 47).length = 29 := rfl

theorem ideal_16_ok : checkIdeal36 uTree36 59 = true := rfl

theorem ideal_16_cnt : (multsOfIdeal36 59).length = 31 := rfl

theorem ideal_17_ok : checkIdeal36 uTree36 63 = true := rfl

theorem ideal_17_cnt : (multsOfIdeal36 63).length = 40 := rfl

theorem ideal_18_ok : checkIdeal36 uTree36 142 = true := rfl

theorem ideal_18_cnt : (multsOfIdeal36 142).length = 19 := rfl

theorem ideal_19_ok : checkIdeal36 uTree36 143 = true := rfl

theorem ideal_19_cnt : (multsOfIdeal36 143).length = 28 := rfl

theorem ideal_20_ok : checkIdeal36 uTree36 158 = true := rfl

theorem ideal_20_cnt : (multsOfIdeal36 158).length = 28 := rfl

theorem ideal_21_ok : checkIdeal36 uTree36 159 = true := rfl

theorem ideal_21_cnt : (multsOfIdeal36 159).length = 40 := rfl

theorem ideal_22_ok : checkIdeal36 uTree36 175 = true := rfl

theorem ideal_22_cnt : (multsOfIdeal36 175).length = 30 := rfl

end DominoLefschetz.GordanCert
