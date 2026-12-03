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
# Zero-Mathlib Gordan Dual Kernel Verification Shard 3

Verifies subtrees `uSub6`, `uSub7` (strict BST order, `u > 0`, valid support witnesses,
exact sizes `305`, `305`) and ideals `33`..`40` of `L(3, 6)` (exact generator counts
and `rowDotOpt = some 0` across all allowed local multipliers) purely via kernel `rfl`.
-/

@[expose] public section

namespace DominoLefschetz.GordanCert

theorem uSub6_ok : checkTreeBounds 337312463375264007460 337640644493559613605 uSub6 = some 305 := rfl

theorem uSub7_ok : checkTreeBounds 337640644493559613605 4722366482869645213696 uSub7 = some 305 := rfl

theorem ideal_33_ok : checkIdeal36 uTree36 670 = true := rfl

theorem ideal_33_cnt : (multsOfIdeal36 670).length = 30 := rfl

theorem ideal_34_ok : checkIdeal36 uTree36 671 = true := rfl

theorem ideal_34_cnt : (multsOfIdeal36 671).length = 43 := rfl

theorem ideal_35_ok : checkIdeal36 uTree36 703 = true := rfl

theorem ideal_35_cnt : (multsOfIdeal36 703).length = 50 := rfl

theorem ideal_36_ok : checkIdeal36 uTree36 767 = true := rfl

theorem ideal_36_cnt : (multsOfIdeal36 767).length = 48 := rfl

theorem ideal_37_ok : checkIdeal36 uTree36 926 = true := rfl

theorem ideal_37_cnt : (multsOfIdeal36 926).length = 28 := rfl

theorem ideal_38_ok : checkIdeal36 uTree36 927 = true := rfl

theorem ideal_38_cnt : (multsOfIdeal36 927).length = 41 := rfl

theorem ideal_39_ok : checkIdeal36 uTree36 959 = true := rfl

theorem ideal_39_cnt : (multsOfIdeal36 959).length = 48 := rfl

theorem ideal_40_ok : checkIdeal36 uTree36 1023 = true := rfl

theorem ideal_40_cnt : (multsOfIdeal36 1023).length = 47 := rfl

end DominoLefschetz.GordanCert
