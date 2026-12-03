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
# Zero-Mathlib Gordan Dual Kernel Verification Shard 2

Verifies subtrees `uSub4`, `uSub5` (strict BST order, `u > 0`, valid support witnesses,
exact sizes `305`, `305`) and ideals `23`..`32` of `L(3, 6)` (exact generator counts
and `rowDotOpt = some 0` across all allowed local multipliers) purely via kernel `rfl`.
-/

@[expose] public section

namespace DominoLefschetz.GordanCert

theorem uSub4_ok : checkTreeBounds 337311891633546094000 337311891770985040162 uSub4 = some 305 := rfl

theorem uSub5_ok : checkTreeBounds 337311891770985040162 337312463375264007460 uSub5 = some 305 := rfl

theorem ideal_23_ok : checkIdeal36 uTree36 191 = true := rfl

theorem ideal_23_cnt : (multsOfIdeal36 191).length = 43 := rfl

theorem ideal_24_ok : checkIdeal36 uTree36 239 = true := rfl

theorem ideal_24_cnt : (multsOfIdeal36 239).length = 28 := rfl

theorem ideal_25_ok : checkIdeal36 uTree36 255 = true := rfl

theorem ideal_25_cnt : (multsOfIdeal36 255).length = 41 := rfl

theorem ideal_26_ok : checkIdeal36 uTree36 536 = true := rfl

theorem ideal_26_cnt : (multsOfIdeal36 536).length = 8 := rfl

theorem ideal_27_ok : checkIdeal36 uTree36 538 = true := rfl

theorem ideal_27_cnt : (multsOfIdeal36 538).length = 22 := rfl

theorem ideal_28_ok : checkIdeal36 uTree36 539 = true := rfl

theorem ideal_28_cnt : (multsOfIdeal36 539).length = 31 := rfl

theorem ideal_29_ok : checkIdeal36 uTree36 542 = true := rfl

theorem ideal_29_cnt : (multsOfIdeal36 542).length = 29 := rfl

theorem ideal_30_ok : checkIdeal36 uTree36 543 = true := rfl

theorem ideal_30_cnt : (multsOfIdeal36 543).length = 40 := rfl

theorem ideal_31_ok : checkIdeal36 uTree36 571 = true := rfl

theorem ideal_31_cnt : (multsOfIdeal36 571).length = 30 := rfl

theorem ideal_32_ok : checkIdeal36 uTree36 575 = true := rfl

theorem ideal_32_cnt : (multsOfIdeal36 575).length = 39 := rfl

end DominoLefschetz.GordanCert
