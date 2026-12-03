/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.GordanCertCore
public import DominoLefschetz.GordanCertData
public import DominoLefschetz.GordanCertShard0
public import DominoLefschetz.GordanCertShard1
public import DominoLefschetz.GordanCertShard2
public import DominoLefschetz.GordanCertShard3

set_option autoImplicit false

/-!
# Zero-Mathlib Kernel Bridge Lemmas for `L(3, 6)` Gordan Dual and `L(4, 4)` Primal Certificates

Provides low-depth pure-Core proofs (zero Mathlib imports, zero `sorry`, zero `native_decide`,
zero `set_option maxHeartbeats/maxRecDepth`, zero deep `rfl` over `all10`/`checkNode`) for:
- top-level assembly of `uTree36` from the 8 verified subtrees `uSub0`–`uSub7` (`uTree36_check_core`);
- `singleCode36` algebraic lookup identities (`singleCode36_eq_pos`, `singleCode36_eq_neg`,
  `singleCode36_of_not_incomp`);
- non-recursive closed-form `edgeCode44` and low-depth verification of the `L(4, 4)` 14-term
  primal certificate (`posKey44Nat_eq`, `cert14_touched_weight_all`, `cert14_emitted_ok`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.GordanCert

/-! ## 1. Top-Level Assembly of `uTree36` from `uSub0`–`uSub7` -/

private theorem keyEmittedByRow_of_x {mask mc key : Nat} (x : Nat)
    (hx : x < 10)
    (hma : (isMax36 mask x || isAdd36 mask x) = true)
    (hkey : key = monomKey36 x (addCode36 mc (edgeCode36 mask x))) :
    keyEmittedByRow mask mc key = true := by
  unfold keyEmittedByRow
  have hterm : ((isMax36 mask x || isAdd36 mask x) &&
      (key == monomKey36 x (addCode36 mc (edgeCode36 mask x)))) = true := by
    rw [hma, hkey]; simp
  have hany : any10 (fun x => (isMax36 mask x || isAdd36 mask x) &&
      (key == monomKey36 x (addCode36 mc (edgeCode36 mask x)))) = true := by
    unfold any10
    match x with
    | 0 => simp [hterm]
    | 1 => simp [hterm]
    | 2 => simp [hterm]
    | 3 => simp [hterm]
    | 4 => simp [hterm]
    | 5 => simp [hterm]
    | 6 => simp [hterm]
    | 7 => simp [hterm]
    | 8 => simp [hterm]
    | 9 => simp [hterm]
    | n + 10 => omega
  simp [hany]

private theorem checkNode_of_single {k v wMask a b x : Nat}
    (hv : v ≠ 0)
    (hm : isIdealMask36 wMask = true)
    (hw : isValidWit wMask (.single a b) = true)
    (hx : x < 10)
    (hma : (isMax36 wMask x || isAdd36 wMask x) = true)
    (hkey : k = monomKey36 x (addCode36 (singleCode36 a b) (edgeCode36 wMask x))) :
    checkNode k v wMask (.single a b) = true := by
  unfold checkNode
  have hvb : (v != 0) = true := by simp [hv]
  have hemit : keyEmittedByRow wMask (witCode wMask (.single a b)) k = true :=
    keyEmittedByRow_of_x x hx hma hkey
  simp [hvb, hm, hw, hemit]

private theorem checkNode_top0 :
    checkNode 337023661119418026281 9391663 63 (.single 9 1) = true :=
  checkNode_of_single (x := 9) (by omega) (by decide) (by decide) (by omega) (by decide) (by
    have hmc : singleCode36 9 1 = 21081993227079853202 := rfl
    have hec : edgeCode36 63 9 = 21063978819980403858 := by simp [edgeCode36, zeroCode36, hasBit, pow2]
    rw [hmc, hec]; unfold monomKey36 addCode36 zeroCode36; omega)

private theorem checkNode_top1 :
    checkNode 337311891631365046564 9984995 15 (.single 4 0) = true :=
  checkNode_of_single (x := 4) (by omega) (by decide) (by decide) (by omega) (by decide) (by
    have hmc : singleCode36 4 0 = 21081993227096630354 := rfl
    have hec : edgeCode36 15 4 = 21081993226960315474 := by simp [edgeCode36, zeroCode36, hasBit, pow2]
    rw [hmc, hec]; unfold monomKey36 addCode36 zeroCode36; omega)

private theorem checkNode_top2 :
    checkNode 337311328823179102498 10000000 542 (.single 7 4) = true :=
  checkNode_of_single (x := 2) (by omega) (by decide) (by decide) (by omega) (by decide) (by
    have hmc : singleCode36 7 4 = 21081958042724541586 := rfl
    have hec : edgeCode36 542 2 = 21081993235820782738 := by simp [edgeCode36, zeroCode36, hasBit, pow2]
    rw [hmc, hec]; unfold monomKey36 addCode36 zeroCode36; omega)

private theorem checkNode_top3 :
    checkNode 337311891770985040162 9846370 538 (.single 4 2) = true :=
  checkNode_of_single (x := 2) (by omega) (by decide) (by decide) (by omega) (by decide) (by
    have hmc : singleCode36 4 2 = 21081993226962412690 := rfl
    have hec : edgeCode36 538 2 = 21081993235820782738 := by simp [edgeCode36, zeroCode36, hasBit, pow2]
    rw [hmc, hec]; unfold monomKey36 addCode36 zeroCode36; omega)

private theorem checkNode_top4 :
    checkNode 337640644493559613605 10176926 927 (.single 3 0) = true :=
  checkNode_of_single (x := 5) (by omega) (by decide) (by decide) (by omega) (by decide) (by
    have hmc : singleCode36 3 0 = 21081993227096630410 := rfl
    have hec : edgeCode36 927 5 = 21102540280847475858 := by simp [edgeCode36, zeroCode36, hasBit, pow2]
    rw [hmc, hec]; unfold monomKey36 addCode36 zeroCode36; omega)

private theorem checkNode_top5 :
    checkNode 337312463375264007460 2569892 175 (.single 4 2) = true :=
  checkNode_of_single (x := 4) (by omega) (by decide) (by decide) (by omega) (by decide) (by
    have hmc : singleCode36 4 2 = 21081993226962412690 := rfl
    have hec : edgeCode36 175 4 = 21082028961088218194 := by simp [edgeCode36, zeroCode36, hasBit, pow2]
    rw [hmc, hec]; unfold monomKey36 addCode36 zeroCode36; omega)

private theorem checkNode_top6 :
    checkNode 337311891633546094000 5714036 142 (.single 4 0) = true :=
  checkNode_of_single (x := 0) (by omega) (by decide) (by decide) (by omega) (by decide) (by
    have hmc : singleCode36 4 0 = 21081993227096630354 := rfl
    have hec : edgeCode36 142 0 = 21081993227096630939 := by simp [edgeCode36, zeroCode36, hasBit, pow2]
    rw [hmc, hec]; unfold monomKey36 addCode36 zeroCode36; omega)

private theorem checkTreeBounds_node_core {lo hi k v wMask wWit l r nl nr}
    (hl : checkTreeBounds lo k l = some nl)
    (hr : checkTreeBounds k hi r = some nr)
    (h1 : lo < k) (h2 : k < hi) (hnode : checkNode k v wMask wWit = true) :
    checkTreeBounds lo hi (.node k v wMask wWit l r) = some (nl + nr + 1) := by
  simp [checkTreeBounds, h1, h2, hnode, hl, hr]

theorem uTree36_check_core : checkTreeBounds 0 hiKeyBound36 uTree36 = some 2447 := by
  have h01 := checkTreeBounds_node_core uSub0_ok uSub1_ok (by omega) (by omega) checkNode_top0
  have h23 := checkTreeBounds_node_core uSub2_ok uSub3_ok (by omega) (by omega) checkNode_top1
  have hL  := checkTreeBounds_node_core h01 h23 (by omega) (by omega) checkNode_top2
  have h45 := checkTreeBounds_node_core uSub4_ok uSub5_ok (by omega) (by omega) checkNode_top3
  have h67 := checkTreeBounds_node_core uSub6_ok uSub7_ok (by omega) (by omega) checkNode_top4
  have hR  := checkTreeBounds_node_core h45 h67 (by omega) (by omega) checkNode_top5
  exact checkTreeBounds_node_core hL hR (by omega) (by omega) checkNode_top6

/-! ## 2. Algebraic `singleCode36` Lookup Identities -/

theorem singleCode36_eq_pos (j : Fin 22) :
    singleCode36 (incompPair36 j.1).1 (incompPair36 j.1).2 = zeroCode36 + pow8 j.1 := by
  match j with
  | ⟨0, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨1, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨2, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨3, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨4, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨5, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨6, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨7, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨8, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨9, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨10, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨11, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨12, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨13, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨14, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨15, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨16, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨17, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨18, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨19, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨20, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨21, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨n + 22, h⟩ => omega

theorem singleCode36_eq_neg (j : Fin 22) :
    singleCode36 (incompPair36 j.1).2 (incompPair36 j.1).1 = zeroCode36 - pow8 j.1 := by
  match j with
  | ⟨0, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨1, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨2, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨3, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨4, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨5, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨6, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨7, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨8, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨9, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨10, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨11, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨12, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨13, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨14, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨15, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨16, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨17, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨18, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨19, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨20, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨21, _⟩ => simp only [incompPair36, singleCode36, zeroCode36, pow8]
  | ⟨n + 22, h⟩ => omega

private theorem singleCode36_not_incomp_0 (b : Fin 10)
    (h : incomp36Bool 0 b.1 = false) : singleCode36 0 b.1 = zeroCode36 := by
  match b with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨3, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨4, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨8, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨9, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨n + 10, hb⟩ => omega

private theorem singleCode36_not_incomp_1 (b : Fin 10)
    (h : incomp36Bool 1 b.1 = false) : singleCode36 1 b.1 = zeroCode36 := by
  match b with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨4, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨n + 10, hb⟩ => omega

private theorem singleCode36_not_incomp_2 (b : Fin 10)
    (h : incomp36Bool 2 b.1 = false) : singleCode36 2 b.1 = zeroCode36 := by
  match b with
  | ⟨0, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨5, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨n + 10, hb⟩ => omega

private theorem singleCode36_not_incomp_3 (b : Fin 10)
    (h : incomp36Bool 3 b.1 = false) : singleCode36 3 b.1 = zeroCode36 := by
  match b with
  | ⟨0, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨1, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨n + 10, hb⟩ => omega

private theorem singleCode36_not_incomp_4 (b : Fin 10)
    (h : incomp36Bool 4 b.1 = false) : singleCode36 4 b.1 = zeroCode36 := by
  match b with
  | ⟨0, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨1, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨2, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨6, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨7, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨n + 10, hb⟩ => omega

private theorem singleCode36_not_incomp_5 (b : Fin 10)
    (h : incomp36Bool 5 b.1 = false) : singleCode36 5 b.1 = zeroCode36 := by
  match b with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨3, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨4, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨8, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨9, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨n + 10, hb⟩ => omega

private theorem singleCode36_not_incomp_6 (b : Fin 10)
    (h : incomp36Bool 6 b.1 = false) : singleCode36 6 b.1 = zeroCode36 := by
  match b with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨9, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨n + 10, hb⟩ => omega

private theorem singleCode36_not_incomp_7 (b : Fin 10)
    (h : incomp36Bool 7 b.1 = false) : singleCode36 7 b.1 = zeroCode36 := by
  match b with
  | ⟨0, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨5, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨n + 10, hb⟩ => omega

private theorem singleCode36_not_incomp_8 (b : Fin 10)
    (h : incomp36Bool 8 b.1 = false) : singleCode36 8 b.1 = zeroCode36 := by
  match b with
  | ⟨0, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨6, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨n + 10, hb⟩ => omega

private theorem singleCode36_not_incomp_9 (b : Fin 10)
    (h : incomp36Bool 9 b.1 = false) : singleCode36 9 b.1 = zeroCode36 := by
  match b with
  | ⟨0, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨1, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨2, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨6, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨7, _⟩ => dsimp only at h; exact absurd h (by decide)
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨n + 10, hb⟩ => omega

theorem singleCode36_of_not_incomp (a b : Fin 10)
    (h : incomp36Bool a.1 b.1 = false) : singleCode36 a.1 b.1 = zeroCode36 := by
  match a with
  | ⟨0, _⟩ => exact singleCode36_not_incomp_0 b h
  | ⟨1, _⟩ => exact singleCode36_not_incomp_1 b h
  | ⟨2, _⟩ => exact singleCode36_not_incomp_2 b h
  | ⟨3, _⟩ => exact singleCode36_not_incomp_3 b h
  | ⟨4, _⟩ => exact singleCode36_not_incomp_4 b h
  | ⟨5, _⟩ => exact singleCode36_not_incomp_5 b h
  | ⟨6, _⟩ => exact singleCode36_not_incomp_6 b h
  | ⟨7, _⟩ => exact singleCode36_not_incomp_7 b h
  | ⟨8, _⟩ => exact singleCode36_not_incomp_8 b h
  | ⟨9, _⟩ => exact singleCode36_not_incomp_9 b h
  | ⟨n + 10, ha⟩ => omega

/-! ## 3. Non-Recursive `L(4, 4)` Primal Certificate Definitions and Low-Depth Checks -/

def leMask44 : Nat → Nat
  | 0 => 41 | 1 => 111 | 2 => 100 | 3 => 40 | 4 => 1023
  | 5 => 32 | 6 => 96 | 7 => 168 | 8 => 1000 | 9 => 608
  | _ => 0

def le44Bool (a b : Nat) : Bool := hasBit (leMask44 a) b
def strictLe44Bool (a b : Nat) : Bool := le44Bool a b && !le44Bool b a
def incomp44Bool (a b : Nat) : Bool := !le44Bool a b && !le44Bool b a

def isIdealMask44 (mask : Nat) : Bool :=
  if mask < 1024 then
    all10 (fun y => !hasBit mask y || all10 (fun x => !le44Bool x y || hasBit mask x))
  else false

def isMax44 (mask x : Nat) : Bool :=
  hasBit mask x && !any10 (fun y => hasBit mask y && strictLe44Bool x y)

def isAdd44 (mask x : Nat) : Bool :=
  !hasBit mask x && all10 (fun y => !strictLe44Bool y x || hasBit mask y)

def zeroCode44 : Nat := 80421421917330

/-- Non-recursive closed-form packed code of `edgeRatioExp (dominoLe 4 4) I x`. -/
def edgeCode44 (mask : Nat) : Nat → Nat
  | 0 => zeroCode44 + ((if hasBit mask 2 then 1 else 0) + (if hasBit mask 6 then 8 else 0) + (if hasBit mask 7 then 64 else 0) + (if hasBit mask 8 then 512 else 0) + (if hasBit mask 9 then 4096 else 0)) - (0)
  | 1 => zeroCode44 + ((if hasBit mask 7 then 32768 else 0) + (if hasBit mask 8 then 262144 else 0) + (if hasBit mask 9 then 2097152 else 0)) - (0)
  | 2 => zeroCode44 + ((if hasBit mask 3 then 16777216 else 0) + (if hasBit mask 7 then 134217728 else 0) + (if hasBit mask 8 then 1073741824 else 0) + (if hasBit mask 9 then 8589934592 else 0)) - ((if hasBit mask 0 then 1 else 0))
  | 3 => zeroCode44 + ((if hasBit mask 6 then 68719476736 else 0) + (if hasBit mask 9 then 549755813888 else 0)) - ((if hasBit mask 2 then 16777216 else 0))
  | 4 => zeroCode44 + (0) - (0)
  | 5 => zeroCode44 + (0) - (0)
  | 6 => zeroCode44 + ((if hasBit mask 7 then 4398046511104 else 0)) - ((if hasBit mask 0 then 8 else 0) + (if hasBit mask 3 then 68719476736 else 0))
  | 7 => zeroCode44 + ((if hasBit mask 9 then 35184372088832 else 0)) - ((if hasBit mask 0 then 64 else 0) + (if hasBit mask 1 then 32768 else 0) + (if hasBit mask 2 then 134217728 else 0) + (if hasBit mask 6 then 4398046511104 else 0))
  | 8 => zeroCode44 + (0) - ((if hasBit mask 0 then 512 else 0) + (if hasBit mask 1 then 262144 else 0) + (if hasBit mask 2 then 1073741824 else 0))
  | 9 => zeroCode44 + (0) - ((if hasBit mask 0 then 4096 else 0) + (if hasBit mask 1 then 2097152 else 0) + (if hasBit mask 2 then 8589934592 else 0) + (if hasBit mask 3 then 549755813888 else 0) + (if hasBit mask 7 then 35184372088832 else 0))
  | _ => zeroCode44

def cert14SpecNat : Nat → Nat × Bool
  | 0 => (855, true)
  | 1 => (415, false)
  | 2 => (854, true)
  | 3 => (407, false)
  | 4 => (791, true)
  | 5 => (790, true)
  | 6 => (787, true)
  | 7 => (402, false)
  | 8 => (786, true)
  | 9 => (400, false)
  | 10 => (784, true)
  | 11 => (411, false)
  | 12 => (406, false)
  | 13 => (403, false)
  | _ => (0, false)

def cert14MultCodeNat (j : Nat) : Nat :=
  if (cert14SpecNat j).2 then 45237049828498 else zeroCode44

def cert14RowKeyNat (j x : Nat) : Nat :=
  monomKey36 x (cert14MultCodeNat j + edgeCode44 (cert14SpecNat j).1 x - zeroCode44)

def cert14CoeffKeyNat (j key : Nat) : Int :=
  let tag := key % 16
  if tag == 10 then
    if key == monomKey36 10 (cert14MultCodeNat j) then
      (10 : Int) - 2 * Int.ofNat (idealCard36 (cert14SpecNat j).1)
    else 0
  else if tag < 10 then
    if isMax44 (cert14SpecNat j).1 tag then
      if key == cert14RowKeyNat j tag then 1 else 0
    else if isAdd44 (cert14SpecNat j).1 tag then
      if key == cert14RowKeyNat j tag then -1 else 0
    else 0
  else 0

def cert14WeightKeyAux (key : Nat) : Nat → Int
  | 0 => 0
  | j + 1 => cert14WeightKeyAux key j + (-1 : Int) * cert14CoeffKeyNat j key

def cert14WeightKey (key : Nat) : Int :=
  cert14WeightKeyAux key 14

private theorem cert14WeightKey_unfold (key : Nat) :
    cert14WeightKey key =
      0 + (-1 : Int) * cert14CoeffKeyNat 0 key + (-1 : Int) * cert14CoeffKeyNat 1 key +
      (-1 : Int) * cert14CoeffKeyNat 2 key + (-1 : Int) * cert14CoeffKeyNat 3 key +
      (-1 : Int) * cert14CoeffKeyNat 4 key + (-1 : Int) * cert14CoeffKeyNat 5 key +
      (-1 : Int) * cert14CoeffKeyNat 6 key + (-1 : Int) * cert14CoeffKeyNat 7 key +
      (-1 : Int) * cert14CoeffKeyNat 8 key + (-1 : Int) * cert14CoeffKeyNat 9 key +
      (-1 : Int) * cert14CoeffKeyNat 10 key + (-1 : Int) * cert14CoeffKeyNat 11 key +
      (-1 : Int) * cert14CoeffKeyNat 12 key + (-1 : Int) * cert14CoeffKeyNat 13 key := rfl

def touchedKeys44 : List Nat :=
  [714859231660329, 714996670613801, 723655324682537, 723655324748073,
   723792763636009, 723792763701545, 723792797255846, 723792797255974,
   723792797255977, 723792797255978, 723792797329696, 723792797329712,
   723792797329840, 723792835004705, 723947416078610, 723947416078626,
   1216371858490663, 1216371858491687, 1286740602668327, 1286740602669351,
   1286742482241827, 1286742750151975, 1286742750152999, 1286742750677283,
   1286742750677287, 1286742750677290, 1286742750686496, 1286742750686512,
   1286742755395873, 1286762078030098, 1286762078030114, 1286762346465554]

def posWit44Nat : Nat → Nat × Option Nat
  | 0 => (1, some 9)
  | 1 => (11, some 9)
  | 2 => (0, none)
  | 3 => (0, some 7)
  | 4 => (2, some 7)
  | 5 => (1, none)
  | _ => (0, none)

def posKey44Nat (i : Nat) : Nat :=
  match posWit44Nat i with
  | (j, some x) => cert14RowKeyNat j x
  | (j, none) => monomKey36 10 (cert14MultCodeNat j)

def posKey44ValNat : Nat → Nat
  | 0 => 714859231660329
  | 1 => 714996670613801
  | 2 => 723792797255978
  | 3 => 1216371858490663
  | 4 => 1216371858491687
  | 5 => 1286742750677290
  | _ => 0

def expectedWeight44 (k : Nat) : Int :=
  if k == 714859231660329 || k == 714996670613801 ||
     k == 1216371858490663 || k == 1216371858491687 then 1
  else if k == 723792797255978 || k == 1286742750677290 then 2
  else 0

private theorem cert14RowKey_val_0_0 : cert14RowKeyNat 0 0 = 723792797329840 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_0_6 : cert14RowKeyNat 0 6 = 723792797255846 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_0_7 : cert14RowKeyNat 0 7 = 1216371858490663 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_1_2 : cert14RowKeyNat 1 2 = 1286762346465554 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_1_3 : cert14RowKeyNat 1 3 = 1286742482241827 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_1_9 : cert14RowKeyNat 1 9 = 714859231660329 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_2_0 : cert14RowKeyNat 2 0 = 723792797329840 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_2_6 : cert14RowKeyNat 2 6 = 723792797255974 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_2_7 : cert14RowKeyNat 2 7 = 1216371858491687 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_3_0 : cert14RowKeyNat 3 0 = 1286742750686512 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_3_2 : cert14RowKeyNat 3 2 = 1286762078030098 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_3_3 : cert14RowKeyNat 3 3 = 1286742482241827 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_3_7 : cert14RowKeyNat 3 7 = 1286740602668327 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_3_9 : cert14RowKeyNat 3 9 = 723655324682537 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_4_0 : cert14RowKeyNat 4 0 = 723792797329712 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_4_2 : cert14RowKeyNat 4 2 = 723947416078610 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_4_6 : cert14RowKeyNat 4 6 = 723792797255846 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_4_7 : cert14RowKeyNat 4 7 = 1286740602668327 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_4_9 : cert14RowKeyNat 4 9 = 723655324682537 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_5_0 : cert14RowKeyNat 5 0 = 723792797329712 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_5_2 : cert14RowKeyNat 5 2 = 723947416078626 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_5_6 : cert14RowKeyNat 5 6 = 723792797255974 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_5_7 : cert14RowKeyNat 5 7 = 1286740602669351 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_5_9 : cert14RowKeyNat 5 9 = 723655324748073 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_6_0 : cert14RowKeyNat 6 0 = 723792797329696 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_6_2 : cert14RowKeyNat 6 2 = 723947416078610 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_6_7 : cert14RowKeyNat 6 7 = 1286742750151975 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_6_9 : cert14RowKeyNat 6 9 = 723792763636009 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_7_0 : cert14RowKeyNat 7 0 = 1286742750686496 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_7_1 : cert14RowKeyNat 7 1 = 1286742755395873 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_7_2 : cert14RowKeyNat 7 2 = 1286762078030114 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_7_7 : cert14RowKeyNat 7 7 = 1286742750152999 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_7_9 : cert14RowKeyNat 7 9 = 723792763701545 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_8_0 : cert14RowKeyNat 8 0 = 723792797329696 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_8_1 : cert14RowKeyNat 8 1 = 723792835004705 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_8_2 : cert14RowKeyNat 8 2 = 723947416078626 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_8_7 : cert14RowKeyNat 8 7 = 1286742750152999 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_8_9 : cert14RowKeyNat 8 9 = 723792763701545 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_9_1 : cert14RowKeyNat 9 1 = 1286742755395873 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_9_7 : cert14RowKeyNat 9 7 = 1286742750677287 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_9_9 : cert14RowKeyNat 9 9 = 723792797255977 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_10_1 : cert14RowKeyNat 10 1 = 723792835004705 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_10_7 : cert14RowKeyNat 10 7 = 1286742750677287 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_10_9 : cert14RowKeyNat 10 9 = 723792797255977 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_11_2 : cert14RowKeyNat 11 2 = 1286762346465554 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_11_3 : cert14RowKeyNat 11 3 = 1286742750677283 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_11_9 : cert14RowKeyNat 11 9 = 714996670613801 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_12_0 : cert14RowKeyNat 12 0 = 1286742750686512 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_12_2 : cert14RowKeyNat 12 2 = 1286762078030114 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_12_7 : cert14RowKeyNat 12 7 = 1286740602669351 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_12_9 : cert14RowKeyNat 12 9 = 723655324748073 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_13_0 : cert14RowKeyNat 13 0 = 1286742750686496 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_13_2 : cert14RowKeyNat 13 2 = 1286762078030098 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_13_3 : cert14RowKeyNat 13 3 = 1286742750677283 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_13_7 : cert14RowKeyNat 13 7 = 1286742750151975 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

private theorem cert14RowKey_val_13_9 : cert14RowKeyNat 13 9 = 723792763636009 := by
  simp [cert14RowKeyNat, cert14MultCodeNat, cert14SpecNat, edgeCode44, zeroCode44, monomKey36, hasBit, pow2]

theorem posKey44Nat_eq (i : Fin 6) : posKey44Nat i.1 = posKey44ValNat i.1 := by
  match i with
  | ⟨0, _⟩ => simp [posKey44Nat, posWit44Nat, posKey44ValNat, cert14RowKey_val_1_9]
  | ⟨1, _⟩ => simp [posKey44Nat, posWit44Nat, posKey44ValNat, cert14RowKey_val_11_9]
  | ⟨2, _⟩ => simp [posKey44Nat, posWit44Nat, posKey44ValNat, monomKey36, cert14MultCodeNat, cert14SpecNat]
  | ⟨3, _⟩ => simp [posKey44Nat, posWit44Nat, posKey44ValNat, cert14RowKey_val_0_7]
  | ⟨4, _⟩ => simp [posKey44Nat, posWit44Nat, posKey44ValNat, cert14RowKey_val_2_7]
  | ⟨5, _⟩ => simp [posKey44Nat, posWit44Nat, posKey44ValNat, monomKey36, cert14MultCodeNat, cert14SpecNat, zeroCode44]
  | ⟨n + 6, h⟩ => omega

private theorem isMax44_c0 (x : Nat) (hx : x < 10) : isMax44 855 x = ((x == 0) || (x == 6)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c0 (x : Nat) (hx : x < 10) : isAdd44 855 x = ((x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c1 (x : Nat) (hx : x < 10) : isMax44 415 x = ((x == 2) || (x == 3)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c1 (x : Nat) (hx : x < 10) : isAdd44 415 x = ((x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c2 (x : Nat) (hx : x < 10) : isMax44 854 x = ((x == 6)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c2 (x : Nat) (hx : x < 10) : isAdd44 854 x = ((x == 0) || (x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c3 (x : Nat) (hx : x < 10) : isMax44 407 x = ((x == 0) || (x == 2) || (x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c3 (x : Nat) (hx : x < 10) : isAdd44 407 x = ((x == 3) || (x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c4 (x : Nat) (hx : x < 10) : isMax44 791 x = ((x == 0) || (x == 2) || (x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c4 (x : Nat) (hx : x < 10) : isAdd44 791 x = ((x == 6) || (x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c5 (x : Nat) (hx : x < 10) : isMax44 790 x = ((x == 2) || (x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c5 (x : Nat) (hx : x < 10) : isAdd44 790 x = ((x == 0) || (x == 6) || (x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c6 (x : Nat) (hx : x < 10) : isMax44 787 x = ((x == 0) || (x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c6 (x : Nat) (hx : x < 10) : isAdd44 787 x = ((x == 2) || (x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c7 (x : Nat) (hx : x < 10) : isMax44 402 x = ((x == 1) || (x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c7 (x : Nat) (hx : x < 10) : isAdd44 402 x = ((x == 0) || (x == 2) || (x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c8 (x : Nat) (hx : x < 10) : isMax44 786 x = ((x == 1) || (x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c8 (x : Nat) (hx : x < 10) : isAdd44 786 x = ((x == 0) || (x == 2) || (x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c9 (x : Nat) (hx : x < 10) : isMax44 400 x = ((x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c9 (x : Nat) (hx : x < 10) : isAdd44 400 x = ((x == 1) || (x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c10 (x : Nat) (hx : x < 10) : isMax44 784 x = ((x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c10 (x : Nat) (hx : x < 10) : isAdd44 784 x = ((x == 1) || (x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c11 (x : Nat) (hx : x < 10) : isMax44 411 x = ((x == 3)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c11 (x : Nat) (hx : x < 10) : isAdd44 411 x = ((x == 2) || (x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c12 (x : Nat) (hx : x < 10) : isMax44 406 x = ((x == 2) || (x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c12 (x : Nat) (hx : x < 10) : isAdd44 406 x = ((x == 0) || (x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isMax44_c13 (x : Nat) (hx : x < 10) : isMax44 403 x = ((x == 0) || (x == 7)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem isAdd44_c13 (x : Nat) (hx : x < 10) : isAdd44 403 x = ((x == 2) || (x == 3) || (x == 9)) := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | n + 10 => omega

private theorem cert14_tw_0 : (cert14WeightKey 714859231660329 == expectedWeight44 714859231660329) = true := by
  have hmod : 714859231660329 % 16 = 9 := by omega
  have hc0 : cert14CoeffKeyNat 0 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 9 (by omega), isAdd44_c0 9 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 714859231660329 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 9 (by omega), isAdd44_c1 9 (by omega), cert14RowKey_val_1_9]; decide
  have hc2 : cert14CoeffKeyNat 2 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 9 (by omega), isAdd44_c2 9 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 9 (by omega), isAdd44_c3 9 (by omega), cert14RowKey_val_3_9]; decide
  have hc4 : cert14CoeffKeyNat 4 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 9 (by omega), isAdd44_c4 9 (by omega), cert14RowKey_val_4_9]; decide
  have hc5 : cert14CoeffKeyNat 5 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 9 (by omega), isAdd44_c5 9 (by omega), cert14RowKey_val_5_9]; decide
  have hc6 : cert14CoeffKeyNat 6 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 9 (by omega), isAdd44_c6 9 (by omega), cert14RowKey_val_6_9]; decide
  have hc7 : cert14CoeffKeyNat 7 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 9 (by omega), isAdd44_c7 9 (by omega), cert14RowKey_val_7_9]; decide
  have hc8 : cert14CoeffKeyNat 8 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 9 (by omega), isAdd44_c8 9 (by omega), cert14RowKey_val_8_9]; decide
  have hc9 : cert14CoeffKeyNat 9 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 9 (by omega), isAdd44_c9 9 (by omega), cert14RowKey_val_9_9]; decide
  have hc10 : cert14CoeffKeyNat 10 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 9 (by omega), isAdd44_c10 9 (by omega), cert14RowKey_val_10_9]; decide
  have hc11 : cert14CoeffKeyNat 11 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 9 (by omega), isAdd44_c11 9 (by omega), cert14RowKey_val_11_9]; decide
  have hc12 : cert14CoeffKeyNat 12 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 9 (by omega), isAdd44_c12 9 (by omega), cert14RowKey_val_12_9]; decide
  have hc13 : cert14CoeffKeyNat 13 714859231660329 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 9 (by omega), isAdd44_c13 9 (by omega), cert14RowKey_val_13_9]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_1 : (cert14WeightKey 714996670613801 == expectedWeight44 714996670613801) = true := by
  have hmod : 714996670613801 % 16 = 9 := by omega
  have hc0 : cert14CoeffKeyNat 0 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 9 (by omega), isAdd44_c0 9 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 9 (by omega), isAdd44_c1 9 (by omega), cert14RowKey_val_1_9]; decide
  have hc2 : cert14CoeffKeyNat 2 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 9 (by omega), isAdd44_c2 9 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 9 (by omega), isAdd44_c3 9 (by omega), cert14RowKey_val_3_9]; decide
  have hc4 : cert14CoeffKeyNat 4 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 9 (by omega), isAdd44_c4 9 (by omega), cert14RowKey_val_4_9]; decide
  have hc5 : cert14CoeffKeyNat 5 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 9 (by omega), isAdd44_c5 9 (by omega), cert14RowKey_val_5_9]; decide
  have hc6 : cert14CoeffKeyNat 6 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 9 (by omega), isAdd44_c6 9 (by omega), cert14RowKey_val_6_9]; decide
  have hc7 : cert14CoeffKeyNat 7 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 9 (by omega), isAdd44_c7 9 (by omega), cert14RowKey_val_7_9]; decide
  have hc8 : cert14CoeffKeyNat 8 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 9 (by omega), isAdd44_c8 9 (by omega), cert14RowKey_val_8_9]; decide
  have hc9 : cert14CoeffKeyNat 9 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 9 (by omega), isAdd44_c9 9 (by omega), cert14RowKey_val_9_9]; decide
  have hc10 : cert14CoeffKeyNat 10 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 9 (by omega), isAdd44_c10 9 (by omega), cert14RowKey_val_10_9]; decide
  have hc11 : cert14CoeffKeyNat 11 714996670613801 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 9 (by omega), isAdd44_c11 9 (by omega), cert14RowKey_val_11_9]; decide
  have hc12 : cert14CoeffKeyNat 12 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 9 (by omega), isAdd44_c12 9 (by omega), cert14RowKey_val_12_9]; decide
  have hc13 : cert14CoeffKeyNat 13 714996670613801 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 9 (by omega), isAdd44_c13 9 (by omega), cert14RowKey_val_13_9]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_2 : (cert14WeightKey 723655324682537 == expectedWeight44 723655324682537) = true := by
  have hmod : 723655324682537 % 16 = 9 := by omega
  have hc0 : cert14CoeffKeyNat 0 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 9 (by omega), isAdd44_c0 9 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 9 (by omega), isAdd44_c1 9 (by omega), cert14RowKey_val_1_9]; decide
  have hc2 : cert14CoeffKeyNat 2 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 9 (by omega), isAdd44_c2 9 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 723655324682537 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 9 (by omega), isAdd44_c3 9 (by omega), cert14RowKey_val_3_9]; decide
  have hc4 : cert14CoeffKeyNat 4 723655324682537 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 9 (by omega), isAdd44_c4 9 (by omega), cert14RowKey_val_4_9]; decide
  have hc5 : cert14CoeffKeyNat 5 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 9 (by omega), isAdd44_c5 9 (by omega), cert14RowKey_val_5_9]; decide
  have hc6 : cert14CoeffKeyNat 6 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 9 (by omega), isAdd44_c6 9 (by omega), cert14RowKey_val_6_9]; decide
  have hc7 : cert14CoeffKeyNat 7 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 9 (by omega), isAdd44_c7 9 (by omega), cert14RowKey_val_7_9]; decide
  have hc8 : cert14CoeffKeyNat 8 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 9 (by omega), isAdd44_c8 9 (by omega), cert14RowKey_val_8_9]; decide
  have hc9 : cert14CoeffKeyNat 9 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 9 (by omega), isAdd44_c9 9 (by omega), cert14RowKey_val_9_9]; decide
  have hc10 : cert14CoeffKeyNat 10 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 9 (by omega), isAdd44_c10 9 (by omega), cert14RowKey_val_10_9]; decide
  have hc11 : cert14CoeffKeyNat 11 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 9 (by omega), isAdd44_c11 9 (by omega), cert14RowKey_val_11_9]; decide
  have hc12 : cert14CoeffKeyNat 12 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 9 (by omega), isAdd44_c12 9 (by omega), cert14RowKey_val_12_9]; decide
  have hc13 : cert14CoeffKeyNat 13 723655324682537 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 9 (by omega), isAdd44_c13 9 (by omega), cert14RowKey_val_13_9]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_3 : (cert14WeightKey 723655324748073 == expectedWeight44 723655324748073) = true := by
  have hmod : 723655324748073 % 16 = 9 := by omega
  have hc0 : cert14CoeffKeyNat 0 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 9 (by omega), isAdd44_c0 9 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 9 (by omega), isAdd44_c1 9 (by omega), cert14RowKey_val_1_9]; decide
  have hc2 : cert14CoeffKeyNat 2 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 9 (by omega), isAdd44_c2 9 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 9 (by omega), isAdd44_c3 9 (by omega), cert14RowKey_val_3_9]; decide
  have hc4 : cert14CoeffKeyNat 4 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 9 (by omega), isAdd44_c4 9 (by omega), cert14RowKey_val_4_9]; decide
  have hc5 : cert14CoeffKeyNat 5 723655324748073 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 9 (by omega), isAdd44_c5 9 (by omega), cert14RowKey_val_5_9]; decide
  have hc6 : cert14CoeffKeyNat 6 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 9 (by omega), isAdd44_c6 9 (by omega), cert14RowKey_val_6_9]; decide
  have hc7 : cert14CoeffKeyNat 7 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 9 (by omega), isAdd44_c7 9 (by omega), cert14RowKey_val_7_9]; decide
  have hc8 : cert14CoeffKeyNat 8 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 9 (by omega), isAdd44_c8 9 (by omega), cert14RowKey_val_8_9]; decide
  have hc9 : cert14CoeffKeyNat 9 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 9 (by omega), isAdd44_c9 9 (by omega), cert14RowKey_val_9_9]; decide
  have hc10 : cert14CoeffKeyNat 10 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 9 (by omega), isAdd44_c10 9 (by omega), cert14RowKey_val_10_9]; decide
  have hc11 : cert14CoeffKeyNat 11 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 9 (by omega), isAdd44_c11 9 (by omega), cert14RowKey_val_11_9]; decide
  have hc12 : cert14CoeffKeyNat 12 723655324748073 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 9 (by omega), isAdd44_c12 9 (by omega), cert14RowKey_val_12_9]; decide
  have hc13 : cert14CoeffKeyNat 13 723655324748073 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 9 (by omega), isAdd44_c13 9 (by omega), cert14RowKey_val_13_9]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_4 : (cert14WeightKey 723792763636009 == expectedWeight44 723792763636009) = true := by
  have hmod : 723792763636009 % 16 = 9 := by omega
  have hc0 : cert14CoeffKeyNat 0 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 9 (by omega), isAdd44_c0 9 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 9 (by omega), isAdd44_c1 9 (by omega), cert14RowKey_val_1_9]; decide
  have hc2 : cert14CoeffKeyNat 2 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 9 (by omega), isAdd44_c2 9 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 9 (by omega), isAdd44_c3 9 (by omega), cert14RowKey_val_3_9]; decide
  have hc4 : cert14CoeffKeyNat 4 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 9 (by omega), isAdd44_c4 9 (by omega), cert14RowKey_val_4_9]; decide
  have hc5 : cert14CoeffKeyNat 5 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 9 (by omega), isAdd44_c5 9 (by omega), cert14RowKey_val_5_9]; decide
  have hc6 : cert14CoeffKeyNat 6 723792763636009 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 9 (by omega), isAdd44_c6 9 (by omega), cert14RowKey_val_6_9]; decide
  have hc7 : cert14CoeffKeyNat 7 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 9 (by omega), isAdd44_c7 9 (by omega), cert14RowKey_val_7_9]; decide
  have hc8 : cert14CoeffKeyNat 8 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 9 (by omega), isAdd44_c8 9 (by omega), cert14RowKey_val_8_9]; decide
  have hc9 : cert14CoeffKeyNat 9 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 9 (by omega), isAdd44_c9 9 (by omega), cert14RowKey_val_9_9]; decide
  have hc10 : cert14CoeffKeyNat 10 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 9 (by omega), isAdd44_c10 9 (by omega), cert14RowKey_val_10_9]; decide
  have hc11 : cert14CoeffKeyNat 11 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 9 (by omega), isAdd44_c11 9 (by omega), cert14RowKey_val_11_9]; decide
  have hc12 : cert14CoeffKeyNat 12 723792763636009 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 9 (by omega), isAdd44_c12 9 (by omega), cert14RowKey_val_12_9]; decide
  have hc13 : cert14CoeffKeyNat 13 723792763636009 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 9 (by omega), isAdd44_c13 9 (by omega), cert14RowKey_val_13_9]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_5 : (cert14WeightKey 723792763701545 == expectedWeight44 723792763701545) = true := by
  have hmod : 723792763701545 % 16 = 9 := by omega
  have hc0 : cert14CoeffKeyNat 0 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 9 (by omega), isAdd44_c0 9 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 9 (by omega), isAdd44_c1 9 (by omega), cert14RowKey_val_1_9]; decide
  have hc2 : cert14CoeffKeyNat 2 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 9 (by omega), isAdd44_c2 9 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 9 (by omega), isAdd44_c3 9 (by omega), cert14RowKey_val_3_9]; decide
  have hc4 : cert14CoeffKeyNat 4 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 9 (by omega), isAdd44_c4 9 (by omega), cert14RowKey_val_4_9]; decide
  have hc5 : cert14CoeffKeyNat 5 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 9 (by omega), isAdd44_c5 9 (by omega), cert14RowKey_val_5_9]; decide
  have hc6 : cert14CoeffKeyNat 6 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 9 (by omega), isAdd44_c6 9 (by omega), cert14RowKey_val_6_9]; decide
  have hc7 : cert14CoeffKeyNat 7 723792763701545 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 9 (by omega), isAdd44_c7 9 (by omega), cert14RowKey_val_7_9]; decide
  have hc8 : cert14CoeffKeyNat 8 723792763701545 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 9 (by omega), isAdd44_c8 9 (by omega), cert14RowKey_val_8_9]; decide
  have hc9 : cert14CoeffKeyNat 9 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 9 (by omega), isAdd44_c9 9 (by omega), cert14RowKey_val_9_9]; decide
  have hc10 : cert14CoeffKeyNat 10 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 9 (by omega), isAdd44_c10 9 (by omega), cert14RowKey_val_10_9]; decide
  have hc11 : cert14CoeffKeyNat 11 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 9 (by omega), isAdd44_c11 9 (by omega), cert14RowKey_val_11_9]; decide
  have hc12 : cert14CoeffKeyNat 12 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 9 (by omega), isAdd44_c12 9 (by omega), cert14RowKey_val_12_9]; decide
  have hc13 : cert14CoeffKeyNat 13 723792763701545 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 9 (by omega), isAdd44_c13 9 (by omega), cert14RowKey_val_13_9]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_6 : (cert14WeightKey 723792797255846 == expectedWeight44 723792797255846) = true := by
  have hmod : 723792797255846 % 16 = 6 := by omega
  have hc0 : cert14CoeffKeyNat 0 723792797255846 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 6 (by omega), isAdd44_c0 6 (by omega), cert14RowKey_val_0_6]; decide
  have hc1 : cert14CoeffKeyNat 1 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 6 (by omega), isAdd44_c1 6 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 6 (by omega), isAdd44_c2 6 (by omega), cert14RowKey_val_2_6]; decide
  have hc3 : cert14CoeffKeyNat 3 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 6 (by omega), isAdd44_c3 6 (by omega)]; decide
  have hc4 : cert14CoeffKeyNat 4 723792797255846 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 6 (by omega), isAdd44_c4 6 (by omega), cert14RowKey_val_4_6]; decide
  have hc5 : cert14CoeffKeyNat 5 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 6 (by omega), isAdd44_c5 6 (by omega), cert14RowKey_val_5_6]; decide
  have hc6 : cert14CoeffKeyNat 6 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 6 (by omega), isAdd44_c6 6 (by omega)]; decide
  have hc7 : cert14CoeffKeyNat 7 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 6 (by omega), isAdd44_c7 6 (by omega)]; decide
  have hc8 : cert14CoeffKeyNat 8 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 6 (by omega), isAdd44_c8 6 (by omega)]; decide
  have hc9 : cert14CoeffKeyNat 9 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 6 (by omega), isAdd44_c9 6 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 6 (by omega), isAdd44_c10 6 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 6 (by omega), isAdd44_c11 6 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 6 (by omega), isAdd44_c12 6 (by omega)]; decide
  have hc13 : cert14CoeffKeyNat 13 723792797255846 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 6 (by omega), isAdd44_c13 6 (by omega)]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_7 : (cert14WeightKey 723792797255974 == expectedWeight44 723792797255974) = true := by
  have hmod : 723792797255974 % 16 = 6 := by omega
  have hc0 : cert14CoeffKeyNat 0 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 6 (by omega), isAdd44_c0 6 (by omega), cert14RowKey_val_0_6]; decide
  have hc1 : cert14CoeffKeyNat 1 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 6 (by omega), isAdd44_c1 6 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 723792797255974 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 6 (by omega), isAdd44_c2 6 (by omega), cert14RowKey_val_2_6]; decide
  have hc3 : cert14CoeffKeyNat 3 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 6 (by omega), isAdd44_c3 6 (by omega)]; decide
  have hc4 : cert14CoeffKeyNat 4 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 6 (by omega), isAdd44_c4 6 (by omega), cert14RowKey_val_4_6]; decide
  have hc5 : cert14CoeffKeyNat 5 723792797255974 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 6 (by omega), isAdd44_c5 6 (by omega), cert14RowKey_val_5_6]; decide
  have hc6 : cert14CoeffKeyNat 6 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 6 (by omega), isAdd44_c6 6 (by omega)]; decide
  have hc7 : cert14CoeffKeyNat 7 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 6 (by omega), isAdd44_c7 6 (by omega)]; decide
  have hc8 : cert14CoeffKeyNat 8 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 6 (by omega), isAdd44_c8 6 (by omega)]; decide
  have hc9 : cert14CoeffKeyNat 9 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 6 (by omega), isAdd44_c9 6 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 6 (by omega), isAdd44_c10 6 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 6 (by omega), isAdd44_c11 6 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 6 (by omega), isAdd44_c12 6 (by omega)]; decide
  have hc13 : cert14CoeffKeyNat 13 723792797255974 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 6 (by omega), isAdd44_c13 6 (by omega)]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_8 : (cert14WeightKey 723792797255977 == expectedWeight44 723792797255977) = true := by
  have hmod : 723792797255977 % 16 = 9 := by omega
  have hc0 : cert14CoeffKeyNat 0 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 9 (by omega), isAdd44_c0 9 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 9 (by omega), isAdd44_c1 9 (by omega), cert14RowKey_val_1_9]; decide
  have hc2 : cert14CoeffKeyNat 2 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 9 (by omega), isAdd44_c2 9 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 9 (by omega), isAdd44_c3 9 (by omega), cert14RowKey_val_3_9]; decide
  have hc4 : cert14CoeffKeyNat 4 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 9 (by omega), isAdd44_c4 9 (by omega), cert14RowKey_val_4_9]; decide
  have hc5 : cert14CoeffKeyNat 5 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 9 (by omega), isAdd44_c5 9 (by omega), cert14RowKey_val_5_9]; decide
  have hc6 : cert14CoeffKeyNat 6 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 9 (by omega), isAdd44_c6 9 (by omega), cert14RowKey_val_6_9]; decide
  have hc7 : cert14CoeffKeyNat 7 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 9 (by omega), isAdd44_c7 9 (by omega), cert14RowKey_val_7_9]; decide
  have hc8 : cert14CoeffKeyNat 8 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 9 (by omega), isAdd44_c8 9 (by omega), cert14RowKey_val_8_9]; decide
  have hc9 : cert14CoeffKeyNat 9 723792797255977 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 9 (by omega), isAdd44_c9 9 (by omega), cert14RowKey_val_9_9]; decide
  have hc10 : cert14CoeffKeyNat 10 723792797255977 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 9 (by omega), isAdd44_c10 9 (by omega), cert14RowKey_val_10_9]; decide
  have hc11 : cert14CoeffKeyNat 11 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 9 (by omega), isAdd44_c11 9 (by omega), cert14RowKey_val_11_9]; decide
  have hc12 : cert14CoeffKeyNat 12 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 9 (by omega), isAdd44_c12 9 (by omega), cert14RowKey_val_12_9]; decide
  have hc13 : cert14CoeffKeyNat 13 723792797255977 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 9 (by omega), isAdd44_c13 9 (by omega), cert14RowKey_val_13_9]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_9 : (cert14WeightKey 723792797255978 == expectedWeight44 723792797255978) = true := by
  have hmod : 723792797255978 % 16 = 10 := by omega
  have hc0 : cert14CoeffKeyNat 0 723792797255978 = (-4 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc1 : cert14CoeffKeyNat 1 723792797255978 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc2 : cert14CoeffKeyNat 2 723792797255978 = (-2 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc3 : cert14CoeffKeyNat 3 723792797255978 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc4 : cert14CoeffKeyNat 4 723792797255978 = (-2 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc5 : cert14CoeffKeyNat 5 723792797255978 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc6 : cert14CoeffKeyNat 6 723792797255978 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc7 : cert14CoeffKeyNat 7 723792797255978 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc8 : cert14CoeffKeyNat 8 723792797255978 = (2 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc9 : cert14CoeffKeyNat 9 723792797255978 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc10 : cert14CoeffKeyNat 10 723792797255978 = (4 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc11 : cert14CoeffKeyNat 11 723792797255978 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc12 : cert14CoeffKeyNat 12 723792797255978 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc13 : cert14CoeffKeyNat 13 723792797255978 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_10 : (cert14WeightKey 723792797329696 == expectedWeight44 723792797329696) = true := by
  have hmod : 723792797329696 % 16 = 0 := by omega
  have hc0 : cert14CoeffKeyNat 0 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 0 (by omega), isAdd44_c0 0 (by omega), cert14RowKey_val_0_0]; decide
  have hc1 : cert14CoeffKeyNat 1 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 0 (by omega), isAdd44_c1 0 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 0 (by omega), isAdd44_c2 0 (by omega), cert14RowKey_val_2_0]; decide
  have hc3 : cert14CoeffKeyNat 3 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 0 (by omega), isAdd44_c3 0 (by omega), cert14RowKey_val_3_0]; decide
  have hc4 : cert14CoeffKeyNat 4 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 0 (by omega), isAdd44_c4 0 (by omega), cert14RowKey_val_4_0]; decide
  have hc5 : cert14CoeffKeyNat 5 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 0 (by omega), isAdd44_c5 0 (by omega), cert14RowKey_val_5_0]; decide
  have hc6 : cert14CoeffKeyNat 6 723792797329696 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 0 (by omega), isAdd44_c6 0 (by omega), cert14RowKey_val_6_0]; decide
  have hc7 : cert14CoeffKeyNat 7 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 0 (by omega), isAdd44_c7 0 (by omega), cert14RowKey_val_7_0]; decide
  have hc8 : cert14CoeffKeyNat 8 723792797329696 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 0 (by omega), isAdd44_c8 0 (by omega), cert14RowKey_val_8_0]; decide
  have hc9 : cert14CoeffKeyNat 9 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 0 (by omega), isAdd44_c9 0 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 0 (by omega), isAdd44_c10 0 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 0 (by omega), isAdd44_c11 0 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 0 (by omega), isAdd44_c12 0 (by omega), cert14RowKey_val_12_0]; decide
  have hc13 : cert14CoeffKeyNat 13 723792797329696 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 0 (by omega), isAdd44_c13 0 (by omega), cert14RowKey_val_13_0]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_11 : (cert14WeightKey 723792797329712 == expectedWeight44 723792797329712) = true := by
  have hmod : 723792797329712 % 16 = 0 := by omega
  have hc0 : cert14CoeffKeyNat 0 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 0 (by omega), isAdd44_c0 0 (by omega), cert14RowKey_val_0_0]; decide
  have hc1 : cert14CoeffKeyNat 1 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 0 (by omega), isAdd44_c1 0 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 0 (by omega), isAdd44_c2 0 (by omega), cert14RowKey_val_2_0]; decide
  have hc3 : cert14CoeffKeyNat 3 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 0 (by omega), isAdd44_c3 0 (by omega), cert14RowKey_val_3_0]; decide
  have hc4 : cert14CoeffKeyNat 4 723792797329712 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 0 (by omega), isAdd44_c4 0 (by omega), cert14RowKey_val_4_0]; decide
  have hc5 : cert14CoeffKeyNat 5 723792797329712 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 0 (by omega), isAdd44_c5 0 (by omega), cert14RowKey_val_5_0]; decide
  have hc6 : cert14CoeffKeyNat 6 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 0 (by omega), isAdd44_c6 0 (by omega), cert14RowKey_val_6_0]; decide
  have hc7 : cert14CoeffKeyNat 7 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 0 (by omega), isAdd44_c7 0 (by omega), cert14RowKey_val_7_0]; decide
  have hc8 : cert14CoeffKeyNat 8 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 0 (by omega), isAdd44_c8 0 (by omega), cert14RowKey_val_8_0]; decide
  have hc9 : cert14CoeffKeyNat 9 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 0 (by omega), isAdd44_c9 0 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 0 (by omega), isAdd44_c10 0 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 0 (by omega), isAdd44_c11 0 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 0 (by omega), isAdd44_c12 0 (by omega), cert14RowKey_val_12_0]; decide
  have hc13 : cert14CoeffKeyNat 13 723792797329712 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 0 (by omega), isAdd44_c13 0 (by omega), cert14RowKey_val_13_0]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_12 : (cert14WeightKey 723792797329840 == expectedWeight44 723792797329840) = true := by
  have hmod : 723792797329840 % 16 = 0 := by omega
  have hc0 : cert14CoeffKeyNat 0 723792797329840 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 0 (by omega), isAdd44_c0 0 (by omega), cert14RowKey_val_0_0]; decide
  have hc1 : cert14CoeffKeyNat 1 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 0 (by omega), isAdd44_c1 0 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 723792797329840 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 0 (by omega), isAdd44_c2 0 (by omega), cert14RowKey_val_2_0]; decide
  have hc3 : cert14CoeffKeyNat 3 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 0 (by omega), isAdd44_c3 0 (by omega), cert14RowKey_val_3_0]; decide
  have hc4 : cert14CoeffKeyNat 4 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 0 (by omega), isAdd44_c4 0 (by omega), cert14RowKey_val_4_0]; decide
  have hc5 : cert14CoeffKeyNat 5 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 0 (by omega), isAdd44_c5 0 (by omega), cert14RowKey_val_5_0]; decide
  have hc6 : cert14CoeffKeyNat 6 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 0 (by omega), isAdd44_c6 0 (by omega), cert14RowKey_val_6_0]; decide
  have hc7 : cert14CoeffKeyNat 7 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 0 (by omega), isAdd44_c7 0 (by omega), cert14RowKey_val_7_0]; decide
  have hc8 : cert14CoeffKeyNat 8 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 0 (by omega), isAdd44_c8 0 (by omega), cert14RowKey_val_8_0]; decide
  have hc9 : cert14CoeffKeyNat 9 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 0 (by omega), isAdd44_c9 0 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 0 (by omega), isAdd44_c10 0 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 0 (by omega), isAdd44_c11 0 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 0 (by omega), isAdd44_c12 0 (by omega), cert14RowKey_val_12_0]; decide
  have hc13 : cert14CoeffKeyNat 13 723792797329840 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 0 (by omega), isAdd44_c13 0 (by omega), cert14RowKey_val_13_0]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_13 : (cert14WeightKey 723792835004705 == expectedWeight44 723792835004705) = true := by
  have hmod : 723792835004705 % 16 = 1 := by omega
  have hc0 : cert14CoeffKeyNat 0 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 1 (by omega), isAdd44_c0 1 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 1 (by omega), isAdd44_c1 1 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 1 (by omega), isAdd44_c2 1 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 1 (by omega), isAdd44_c3 1 (by omega)]; decide
  have hc4 : cert14CoeffKeyNat 4 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 1 (by omega), isAdd44_c4 1 (by omega)]; decide
  have hc5 : cert14CoeffKeyNat 5 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 1 (by omega), isAdd44_c5 1 (by omega)]; decide
  have hc6 : cert14CoeffKeyNat 6 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 1 (by omega), isAdd44_c6 1 (by omega)]; decide
  have hc7 : cert14CoeffKeyNat 7 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 1 (by omega), isAdd44_c7 1 (by omega), cert14RowKey_val_7_1]; decide
  have hc8 : cert14CoeffKeyNat 8 723792835004705 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 1 (by omega), isAdd44_c8 1 (by omega), cert14RowKey_val_8_1]; decide
  have hc9 : cert14CoeffKeyNat 9 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 1 (by omega), isAdd44_c9 1 (by omega), cert14RowKey_val_9_1]; decide
  have hc10 : cert14CoeffKeyNat 10 723792835004705 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 1 (by omega), isAdd44_c10 1 (by omega), cert14RowKey_val_10_1]; decide
  have hc11 : cert14CoeffKeyNat 11 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 1 (by omega), isAdd44_c11 1 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 1 (by omega), isAdd44_c12 1 (by omega)]; decide
  have hc13 : cert14CoeffKeyNat 13 723792835004705 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 1 (by omega), isAdd44_c13 1 (by omega)]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_14 : (cert14WeightKey 723947416078610 == expectedWeight44 723947416078610) = true := by
  have hmod : 723947416078610 % 16 = 2 := by omega
  have hc0 : cert14CoeffKeyNat 0 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 2 (by omega), isAdd44_c0 2 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 2 (by omega), isAdd44_c1 2 (by omega), cert14RowKey_val_1_2]; decide
  have hc2 : cert14CoeffKeyNat 2 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 2 (by omega), isAdd44_c2 2 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 2 (by omega), isAdd44_c3 2 (by omega), cert14RowKey_val_3_2]; decide
  have hc4 : cert14CoeffKeyNat 4 723947416078610 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 2 (by omega), isAdd44_c4 2 (by omega), cert14RowKey_val_4_2]; decide
  have hc5 : cert14CoeffKeyNat 5 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 2 (by omega), isAdd44_c5 2 (by omega), cert14RowKey_val_5_2]; decide
  have hc6 : cert14CoeffKeyNat 6 723947416078610 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 2 (by omega), isAdd44_c6 2 (by omega), cert14RowKey_val_6_2]; decide
  have hc7 : cert14CoeffKeyNat 7 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 2 (by omega), isAdd44_c7 2 (by omega), cert14RowKey_val_7_2]; decide
  have hc8 : cert14CoeffKeyNat 8 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 2 (by omega), isAdd44_c8 2 (by omega), cert14RowKey_val_8_2]; decide
  have hc9 : cert14CoeffKeyNat 9 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 2 (by omega), isAdd44_c9 2 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 2 (by omega), isAdd44_c10 2 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 2 (by omega), isAdd44_c11 2 (by omega), cert14RowKey_val_11_2]; decide
  have hc12 : cert14CoeffKeyNat 12 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 2 (by omega), isAdd44_c12 2 (by omega), cert14RowKey_val_12_2]; decide
  have hc13 : cert14CoeffKeyNat 13 723947416078610 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 2 (by omega), isAdd44_c13 2 (by omega), cert14RowKey_val_13_2]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_15 : (cert14WeightKey 723947416078626 == expectedWeight44 723947416078626) = true := by
  have hmod : 723947416078626 % 16 = 2 := by omega
  have hc0 : cert14CoeffKeyNat 0 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 2 (by omega), isAdd44_c0 2 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 2 (by omega), isAdd44_c1 2 (by omega), cert14RowKey_val_1_2]; decide
  have hc2 : cert14CoeffKeyNat 2 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 2 (by omega), isAdd44_c2 2 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 2 (by omega), isAdd44_c3 2 (by omega), cert14RowKey_val_3_2]; decide
  have hc4 : cert14CoeffKeyNat 4 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 2 (by omega), isAdd44_c4 2 (by omega), cert14RowKey_val_4_2]; decide
  have hc5 : cert14CoeffKeyNat 5 723947416078626 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 2 (by omega), isAdd44_c5 2 (by omega), cert14RowKey_val_5_2]; decide
  have hc6 : cert14CoeffKeyNat 6 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 2 (by omega), isAdd44_c6 2 (by omega), cert14RowKey_val_6_2]; decide
  have hc7 : cert14CoeffKeyNat 7 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 2 (by omega), isAdd44_c7 2 (by omega), cert14RowKey_val_7_2]; decide
  have hc8 : cert14CoeffKeyNat 8 723947416078626 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 2 (by omega), isAdd44_c8 2 (by omega), cert14RowKey_val_8_2]; decide
  have hc9 : cert14CoeffKeyNat 9 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 2 (by omega), isAdd44_c9 2 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 2 (by omega), isAdd44_c10 2 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 2 (by omega), isAdd44_c11 2 (by omega), cert14RowKey_val_11_2]; decide
  have hc12 : cert14CoeffKeyNat 12 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 2 (by omega), isAdd44_c12 2 (by omega), cert14RowKey_val_12_2]; decide
  have hc13 : cert14CoeffKeyNat 13 723947416078626 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 2 (by omega), isAdd44_c13 2 (by omega), cert14RowKey_val_13_2]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_16 : (cert14WeightKey 1216371858490663 == expectedWeight44 1216371858490663) = true := by
  have hmod : 1216371858490663 % 16 = 7 := by omega
  have hc0 : cert14CoeffKeyNat 0 1216371858490663 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 7 (by omega), isAdd44_c0 7 (by omega), cert14RowKey_val_0_7]; decide
  have hc1 : cert14CoeffKeyNat 1 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 7 (by omega), isAdd44_c1 7 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 7 (by omega), isAdd44_c2 7 (by omega), cert14RowKey_val_2_7]; decide
  have hc3 : cert14CoeffKeyNat 3 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 7 (by omega), isAdd44_c3 7 (by omega), cert14RowKey_val_3_7]; decide
  have hc4 : cert14CoeffKeyNat 4 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 7 (by omega), isAdd44_c4 7 (by omega), cert14RowKey_val_4_7]; decide
  have hc5 : cert14CoeffKeyNat 5 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 7 (by omega), isAdd44_c5 7 (by omega), cert14RowKey_val_5_7]; decide
  have hc6 : cert14CoeffKeyNat 6 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 7 (by omega), isAdd44_c6 7 (by omega), cert14RowKey_val_6_7]; decide
  have hc7 : cert14CoeffKeyNat 7 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 7 (by omega), isAdd44_c7 7 (by omega), cert14RowKey_val_7_7]; decide
  have hc8 : cert14CoeffKeyNat 8 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 7 (by omega), isAdd44_c8 7 (by omega), cert14RowKey_val_8_7]; decide
  have hc9 : cert14CoeffKeyNat 9 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 7 (by omega), isAdd44_c9 7 (by omega), cert14RowKey_val_9_7]; decide
  have hc10 : cert14CoeffKeyNat 10 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 7 (by omega), isAdd44_c10 7 (by omega), cert14RowKey_val_10_7]; decide
  have hc11 : cert14CoeffKeyNat 11 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 7 (by omega), isAdd44_c11 7 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 7 (by omega), isAdd44_c12 7 (by omega), cert14RowKey_val_12_7]; decide
  have hc13 : cert14CoeffKeyNat 13 1216371858490663 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 7 (by omega), isAdd44_c13 7 (by omega), cert14RowKey_val_13_7]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_17 : (cert14WeightKey 1216371858491687 == expectedWeight44 1216371858491687) = true := by
  have hmod : 1216371858491687 % 16 = 7 := by omega
  have hc0 : cert14CoeffKeyNat 0 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 7 (by omega), isAdd44_c0 7 (by omega), cert14RowKey_val_0_7]; decide
  have hc1 : cert14CoeffKeyNat 1 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 7 (by omega), isAdd44_c1 7 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 1216371858491687 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 7 (by omega), isAdd44_c2 7 (by omega), cert14RowKey_val_2_7]; decide
  have hc3 : cert14CoeffKeyNat 3 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 7 (by omega), isAdd44_c3 7 (by omega), cert14RowKey_val_3_7]; decide
  have hc4 : cert14CoeffKeyNat 4 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 7 (by omega), isAdd44_c4 7 (by omega), cert14RowKey_val_4_7]; decide
  have hc5 : cert14CoeffKeyNat 5 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 7 (by omega), isAdd44_c5 7 (by omega), cert14RowKey_val_5_7]; decide
  have hc6 : cert14CoeffKeyNat 6 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 7 (by omega), isAdd44_c6 7 (by omega), cert14RowKey_val_6_7]; decide
  have hc7 : cert14CoeffKeyNat 7 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 7 (by omega), isAdd44_c7 7 (by omega), cert14RowKey_val_7_7]; decide
  have hc8 : cert14CoeffKeyNat 8 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 7 (by omega), isAdd44_c8 7 (by omega), cert14RowKey_val_8_7]; decide
  have hc9 : cert14CoeffKeyNat 9 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 7 (by omega), isAdd44_c9 7 (by omega), cert14RowKey_val_9_7]; decide
  have hc10 : cert14CoeffKeyNat 10 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 7 (by omega), isAdd44_c10 7 (by omega), cert14RowKey_val_10_7]; decide
  have hc11 : cert14CoeffKeyNat 11 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 7 (by omega), isAdd44_c11 7 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 7 (by omega), isAdd44_c12 7 (by omega), cert14RowKey_val_12_7]; decide
  have hc13 : cert14CoeffKeyNat 13 1216371858491687 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 7 (by omega), isAdd44_c13 7 (by omega), cert14RowKey_val_13_7]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_18 : (cert14WeightKey 1286740602668327 == expectedWeight44 1286740602668327) = true := by
  have hmod : 1286740602668327 % 16 = 7 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 7 (by omega), isAdd44_c0 7 (by omega), cert14RowKey_val_0_7]; decide
  have hc1 : cert14CoeffKeyNat 1 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 7 (by omega), isAdd44_c1 7 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 7 (by omega), isAdd44_c2 7 (by omega), cert14RowKey_val_2_7]; decide
  have hc3 : cert14CoeffKeyNat 3 1286740602668327 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 7 (by omega), isAdd44_c3 7 (by omega), cert14RowKey_val_3_7]; decide
  have hc4 : cert14CoeffKeyNat 4 1286740602668327 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 7 (by omega), isAdd44_c4 7 (by omega), cert14RowKey_val_4_7]; decide
  have hc5 : cert14CoeffKeyNat 5 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 7 (by omega), isAdd44_c5 7 (by omega), cert14RowKey_val_5_7]; decide
  have hc6 : cert14CoeffKeyNat 6 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 7 (by omega), isAdd44_c6 7 (by omega), cert14RowKey_val_6_7]; decide
  have hc7 : cert14CoeffKeyNat 7 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 7 (by omega), isAdd44_c7 7 (by omega), cert14RowKey_val_7_7]; decide
  have hc8 : cert14CoeffKeyNat 8 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 7 (by omega), isAdd44_c8 7 (by omega), cert14RowKey_val_8_7]; decide
  have hc9 : cert14CoeffKeyNat 9 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 7 (by omega), isAdd44_c9 7 (by omega), cert14RowKey_val_9_7]; decide
  have hc10 : cert14CoeffKeyNat 10 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 7 (by omega), isAdd44_c10 7 (by omega), cert14RowKey_val_10_7]; decide
  have hc11 : cert14CoeffKeyNat 11 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 7 (by omega), isAdd44_c11 7 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 7 (by omega), isAdd44_c12 7 (by omega), cert14RowKey_val_12_7]; decide
  have hc13 : cert14CoeffKeyNat 13 1286740602668327 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 7 (by omega), isAdd44_c13 7 (by omega), cert14RowKey_val_13_7]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_19 : (cert14WeightKey 1286740602669351 == expectedWeight44 1286740602669351) = true := by
  have hmod : 1286740602669351 % 16 = 7 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 7 (by omega), isAdd44_c0 7 (by omega), cert14RowKey_val_0_7]; decide
  have hc1 : cert14CoeffKeyNat 1 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 7 (by omega), isAdd44_c1 7 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 7 (by omega), isAdd44_c2 7 (by omega), cert14RowKey_val_2_7]; decide
  have hc3 : cert14CoeffKeyNat 3 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 7 (by omega), isAdd44_c3 7 (by omega), cert14RowKey_val_3_7]; decide
  have hc4 : cert14CoeffKeyNat 4 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 7 (by omega), isAdd44_c4 7 (by omega), cert14RowKey_val_4_7]; decide
  have hc5 : cert14CoeffKeyNat 5 1286740602669351 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 7 (by omega), isAdd44_c5 7 (by omega), cert14RowKey_val_5_7]; decide
  have hc6 : cert14CoeffKeyNat 6 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 7 (by omega), isAdd44_c6 7 (by omega), cert14RowKey_val_6_7]; decide
  have hc7 : cert14CoeffKeyNat 7 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 7 (by omega), isAdd44_c7 7 (by omega), cert14RowKey_val_7_7]; decide
  have hc8 : cert14CoeffKeyNat 8 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 7 (by omega), isAdd44_c8 7 (by omega), cert14RowKey_val_8_7]; decide
  have hc9 : cert14CoeffKeyNat 9 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 7 (by omega), isAdd44_c9 7 (by omega), cert14RowKey_val_9_7]; decide
  have hc10 : cert14CoeffKeyNat 10 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 7 (by omega), isAdd44_c10 7 (by omega), cert14RowKey_val_10_7]; decide
  have hc11 : cert14CoeffKeyNat 11 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 7 (by omega), isAdd44_c11 7 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 1286740602669351 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 7 (by omega), isAdd44_c12 7 (by omega), cert14RowKey_val_12_7]; decide
  have hc13 : cert14CoeffKeyNat 13 1286740602669351 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 7 (by omega), isAdd44_c13 7 (by omega), cert14RowKey_val_13_7]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_20 : (cert14WeightKey 1286742482241827 == expectedWeight44 1286742482241827) = true := by
  have hmod : 1286742482241827 % 16 = 3 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 3 (by omega), isAdd44_c0 3 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 1286742482241827 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 3 (by omega), isAdd44_c1 3 (by omega), cert14RowKey_val_1_3]; decide
  have hc2 : cert14CoeffKeyNat 2 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 3 (by omega), isAdd44_c2 3 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 1286742482241827 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 3 (by omega), isAdd44_c3 3 (by omega), cert14RowKey_val_3_3]; decide
  have hc4 : cert14CoeffKeyNat 4 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 3 (by omega), isAdd44_c4 3 (by omega)]; decide
  have hc5 : cert14CoeffKeyNat 5 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 3 (by omega), isAdd44_c5 3 (by omega)]; decide
  have hc6 : cert14CoeffKeyNat 6 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 3 (by omega), isAdd44_c6 3 (by omega)]; decide
  have hc7 : cert14CoeffKeyNat 7 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 3 (by omega), isAdd44_c7 3 (by omega)]; decide
  have hc8 : cert14CoeffKeyNat 8 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 3 (by omega), isAdd44_c8 3 (by omega)]; decide
  have hc9 : cert14CoeffKeyNat 9 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 3 (by omega), isAdd44_c9 3 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 3 (by omega), isAdd44_c10 3 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 3 (by omega), isAdd44_c11 3 (by omega), cert14RowKey_val_11_3]; decide
  have hc12 : cert14CoeffKeyNat 12 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 3 (by omega), isAdd44_c12 3 (by omega)]; decide
  have hc13 : cert14CoeffKeyNat 13 1286742482241827 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 3 (by omega), isAdd44_c13 3 (by omega), cert14RowKey_val_13_3]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_21 : (cert14WeightKey 1286742750151975 == expectedWeight44 1286742750151975) = true := by
  have hmod : 1286742750151975 % 16 = 7 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 7 (by omega), isAdd44_c0 7 (by omega), cert14RowKey_val_0_7]; decide
  have hc1 : cert14CoeffKeyNat 1 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 7 (by omega), isAdd44_c1 7 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 7 (by omega), isAdd44_c2 7 (by omega), cert14RowKey_val_2_7]; decide
  have hc3 : cert14CoeffKeyNat 3 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 7 (by omega), isAdd44_c3 7 (by omega), cert14RowKey_val_3_7]; decide
  have hc4 : cert14CoeffKeyNat 4 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 7 (by omega), isAdd44_c4 7 (by omega), cert14RowKey_val_4_7]; decide
  have hc5 : cert14CoeffKeyNat 5 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 7 (by omega), isAdd44_c5 7 (by omega), cert14RowKey_val_5_7]; decide
  have hc6 : cert14CoeffKeyNat 6 1286742750151975 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 7 (by omega), isAdd44_c6 7 (by omega), cert14RowKey_val_6_7]; decide
  have hc7 : cert14CoeffKeyNat 7 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 7 (by omega), isAdd44_c7 7 (by omega), cert14RowKey_val_7_7]; decide
  have hc8 : cert14CoeffKeyNat 8 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 7 (by omega), isAdd44_c8 7 (by omega), cert14RowKey_val_8_7]; decide
  have hc9 : cert14CoeffKeyNat 9 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 7 (by omega), isAdd44_c9 7 (by omega), cert14RowKey_val_9_7]; decide
  have hc10 : cert14CoeffKeyNat 10 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 7 (by omega), isAdd44_c10 7 (by omega), cert14RowKey_val_10_7]; decide
  have hc11 : cert14CoeffKeyNat 11 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 7 (by omega), isAdd44_c11 7 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 1286742750151975 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 7 (by omega), isAdd44_c12 7 (by omega), cert14RowKey_val_12_7]; decide
  have hc13 : cert14CoeffKeyNat 13 1286742750151975 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 7 (by omega), isAdd44_c13 7 (by omega), cert14RowKey_val_13_7]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_22 : (cert14WeightKey 1286742750152999 == expectedWeight44 1286742750152999) = true := by
  have hmod : 1286742750152999 % 16 = 7 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 7 (by omega), isAdd44_c0 7 (by omega), cert14RowKey_val_0_7]; decide
  have hc1 : cert14CoeffKeyNat 1 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 7 (by omega), isAdd44_c1 7 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 7 (by omega), isAdd44_c2 7 (by omega), cert14RowKey_val_2_7]; decide
  have hc3 : cert14CoeffKeyNat 3 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 7 (by omega), isAdd44_c3 7 (by omega), cert14RowKey_val_3_7]; decide
  have hc4 : cert14CoeffKeyNat 4 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 7 (by omega), isAdd44_c4 7 (by omega), cert14RowKey_val_4_7]; decide
  have hc5 : cert14CoeffKeyNat 5 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 7 (by omega), isAdd44_c5 7 (by omega), cert14RowKey_val_5_7]; decide
  have hc6 : cert14CoeffKeyNat 6 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 7 (by omega), isAdd44_c6 7 (by omega), cert14RowKey_val_6_7]; decide
  have hc7 : cert14CoeffKeyNat 7 1286742750152999 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 7 (by omega), isAdd44_c7 7 (by omega), cert14RowKey_val_7_7]; decide
  have hc8 : cert14CoeffKeyNat 8 1286742750152999 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 7 (by omega), isAdd44_c8 7 (by omega), cert14RowKey_val_8_7]; decide
  have hc9 : cert14CoeffKeyNat 9 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 7 (by omega), isAdd44_c9 7 (by omega), cert14RowKey_val_9_7]; decide
  have hc10 : cert14CoeffKeyNat 10 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 7 (by omega), isAdd44_c10 7 (by omega), cert14RowKey_val_10_7]; decide
  have hc11 : cert14CoeffKeyNat 11 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 7 (by omega), isAdd44_c11 7 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 7 (by omega), isAdd44_c12 7 (by omega), cert14RowKey_val_12_7]; decide
  have hc13 : cert14CoeffKeyNat 13 1286742750152999 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 7 (by omega), isAdd44_c13 7 (by omega), cert14RowKey_val_13_7]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_23 : (cert14WeightKey 1286742750677283 == expectedWeight44 1286742750677283) = true := by
  have hmod : 1286742750677283 % 16 = 3 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 3 (by omega), isAdd44_c0 3 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 3 (by omega), isAdd44_c1 3 (by omega), cert14RowKey_val_1_3]; decide
  have hc2 : cert14CoeffKeyNat 2 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 3 (by omega), isAdd44_c2 3 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 3 (by omega), isAdd44_c3 3 (by omega), cert14RowKey_val_3_3]; decide
  have hc4 : cert14CoeffKeyNat 4 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 3 (by omega), isAdd44_c4 3 (by omega)]; decide
  have hc5 : cert14CoeffKeyNat 5 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 3 (by omega), isAdd44_c5 3 (by omega)]; decide
  have hc6 : cert14CoeffKeyNat 6 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 3 (by omega), isAdd44_c6 3 (by omega)]; decide
  have hc7 : cert14CoeffKeyNat 7 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 3 (by omega), isAdd44_c7 3 (by omega)]; decide
  have hc8 : cert14CoeffKeyNat 8 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 3 (by omega), isAdd44_c8 3 (by omega)]; decide
  have hc9 : cert14CoeffKeyNat 9 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 3 (by omega), isAdd44_c9 3 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 3 (by omega), isAdd44_c10 3 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 1286742750677283 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 3 (by omega), isAdd44_c11 3 (by omega), cert14RowKey_val_11_3]; decide
  have hc12 : cert14CoeffKeyNat 12 1286742750677283 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 3 (by omega), isAdd44_c12 3 (by omega)]; decide
  have hc13 : cert14CoeffKeyNat 13 1286742750677283 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 3 (by omega), isAdd44_c13 3 (by omega), cert14RowKey_val_13_3]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_24 : (cert14WeightKey 1286742750677287 == expectedWeight44 1286742750677287) = true := by
  have hmod : 1286742750677287 % 16 = 7 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 7 (by omega), isAdd44_c0 7 (by omega), cert14RowKey_val_0_7]; decide
  have hc1 : cert14CoeffKeyNat 1 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 7 (by omega), isAdd44_c1 7 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 7 (by omega), isAdd44_c2 7 (by omega), cert14RowKey_val_2_7]; decide
  have hc3 : cert14CoeffKeyNat 3 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 7 (by omega), isAdd44_c3 7 (by omega), cert14RowKey_val_3_7]; decide
  have hc4 : cert14CoeffKeyNat 4 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 7 (by omega), isAdd44_c4 7 (by omega), cert14RowKey_val_4_7]; decide
  have hc5 : cert14CoeffKeyNat 5 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 7 (by omega), isAdd44_c5 7 (by omega), cert14RowKey_val_5_7]; decide
  have hc6 : cert14CoeffKeyNat 6 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 7 (by omega), isAdd44_c6 7 (by omega), cert14RowKey_val_6_7]; decide
  have hc7 : cert14CoeffKeyNat 7 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 7 (by omega), isAdd44_c7 7 (by omega), cert14RowKey_val_7_7]; decide
  have hc8 : cert14CoeffKeyNat 8 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 7 (by omega), isAdd44_c8 7 (by omega), cert14RowKey_val_8_7]; decide
  have hc9 : cert14CoeffKeyNat 9 1286742750677287 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 7 (by omega), isAdd44_c9 7 (by omega), cert14RowKey_val_9_7]; decide
  have hc10 : cert14CoeffKeyNat 10 1286742750677287 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 7 (by omega), isAdd44_c10 7 (by omega), cert14RowKey_val_10_7]; decide
  have hc11 : cert14CoeffKeyNat 11 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 7 (by omega), isAdd44_c11 7 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 7 (by omega), isAdd44_c12 7 (by omega), cert14RowKey_val_12_7]; decide
  have hc13 : cert14CoeffKeyNat 13 1286742750677287 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 7 (by omega), isAdd44_c13 7 (by omega), cert14RowKey_val_13_7]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_25 : (cert14WeightKey 1286742750677290 == expectedWeight44 1286742750677290) = true := by
  have hmod : 1286742750677290 % 16 = 10 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286742750677290 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc1 : cert14CoeffKeyNat 1 1286742750677290 = (-4 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc2 : cert14CoeffKeyNat 2 1286742750677290 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc3 : cert14CoeffKeyNat 3 1286742750677290 = (-2 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc4 : cert14CoeffKeyNat 4 1286742750677290 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc5 : cert14CoeffKeyNat 5 1286742750677290 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc6 : cert14CoeffKeyNat 6 1286742750677290 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc7 : cert14CoeffKeyNat 7 1286742750677290 = (2 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc8 : cert14CoeffKeyNat 8 1286742750677290 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc9 : cert14CoeffKeyNat 9 1286742750677290 = (4 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc10 : cert14CoeffKeyNat 10 1286742750677290 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc11 : cert14CoeffKeyNat 11 1286742750677290 = (-2 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc12 : cert14CoeffKeyNat 12 1286742750677290 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  have hc13 : cert14CoeffKeyNat 13 1286742750677290 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14MultCodeNat, cert14SpecNat, zeroCode44, monomKey36, idealCard36, hasBit, pow2]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_26 : (cert14WeightKey 1286742750686496 == expectedWeight44 1286742750686496) = true := by
  have hmod : 1286742750686496 % 16 = 0 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 0 (by omega), isAdd44_c0 0 (by omega), cert14RowKey_val_0_0]; decide
  have hc1 : cert14CoeffKeyNat 1 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 0 (by omega), isAdd44_c1 0 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 0 (by omega), isAdd44_c2 0 (by omega), cert14RowKey_val_2_0]; decide
  have hc3 : cert14CoeffKeyNat 3 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 0 (by omega), isAdd44_c3 0 (by omega), cert14RowKey_val_3_0]; decide
  have hc4 : cert14CoeffKeyNat 4 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 0 (by omega), isAdd44_c4 0 (by omega), cert14RowKey_val_4_0]; decide
  have hc5 : cert14CoeffKeyNat 5 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 0 (by omega), isAdd44_c5 0 (by omega), cert14RowKey_val_5_0]; decide
  have hc6 : cert14CoeffKeyNat 6 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 0 (by omega), isAdd44_c6 0 (by omega), cert14RowKey_val_6_0]; decide
  have hc7 : cert14CoeffKeyNat 7 1286742750686496 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 0 (by omega), isAdd44_c7 0 (by omega), cert14RowKey_val_7_0]; decide
  have hc8 : cert14CoeffKeyNat 8 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 0 (by omega), isAdd44_c8 0 (by omega), cert14RowKey_val_8_0]; decide
  have hc9 : cert14CoeffKeyNat 9 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 0 (by omega), isAdd44_c9 0 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 0 (by omega), isAdd44_c10 0 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 0 (by omega), isAdd44_c11 0 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 1286742750686496 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 0 (by omega), isAdd44_c12 0 (by omega), cert14RowKey_val_12_0]; decide
  have hc13 : cert14CoeffKeyNat 13 1286742750686496 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 0 (by omega), isAdd44_c13 0 (by omega), cert14RowKey_val_13_0]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_27 : (cert14WeightKey 1286742750686512 == expectedWeight44 1286742750686512) = true := by
  have hmod : 1286742750686512 % 16 = 0 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 0 (by omega), isAdd44_c0 0 (by omega), cert14RowKey_val_0_0]; decide
  have hc1 : cert14CoeffKeyNat 1 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 0 (by omega), isAdd44_c1 0 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 0 (by omega), isAdd44_c2 0 (by omega), cert14RowKey_val_2_0]; decide
  have hc3 : cert14CoeffKeyNat 3 1286742750686512 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 0 (by omega), isAdd44_c3 0 (by omega), cert14RowKey_val_3_0]; decide
  have hc4 : cert14CoeffKeyNat 4 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 0 (by omega), isAdd44_c4 0 (by omega), cert14RowKey_val_4_0]; decide
  have hc5 : cert14CoeffKeyNat 5 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 0 (by omega), isAdd44_c5 0 (by omega), cert14RowKey_val_5_0]; decide
  have hc6 : cert14CoeffKeyNat 6 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 0 (by omega), isAdd44_c6 0 (by omega), cert14RowKey_val_6_0]; decide
  have hc7 : cert14CoeffKeyNat 7 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 0 (by omega), isAdd44_c7 0 (by omega), cert14RowKey_val_7_0]; decide
  have hc8 : cert14CoeffKeyNat 8 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 0 (by omega), isAdd44_c8 0 (by omega), cert14RowKey_val_8_0]; decide
  have hc9 : cert14CoeffKeyNat 9 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 0 (by omega), isAdd44_c9 0 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 0 (by omega), isAdd44_c10 0 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 0 (by omega), isAdd44_c11 0 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 1286742750686512 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 0 (by omega), isAdd44_c12 0 (by omega), cert14RowKey_val_12_0]; decide
  have hc13 : cert14CoeffKeyNat 13 1286742750686512 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 0 (by omega), isAdd44_c13 0 (by omega), cert14RowKey_val_13_0]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_28 : (cert14WeightKey 1286742755395873 == expectedWeight44 1286742755395873) = true := by
  have hmod : 1286742755395873 % 16 = 1 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 1 (by omega), isAdd44_c0 1 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 1 (by omega), isAdd44_c1 1 (by omega)]; decide
  have hc2 : cert14CoeffKeyNat 2 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 1 (by omega), isAdd44_c2 1 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 1 (by omega), isAdd44_c3 1 (by omega)]; decide
  have hc4 : cert14CoeffKeyNat 4 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 1 (by omega), isAdd44_c4 1 (by omega)]; decide
  have hc5 : cert14CoeffKeyNat 5 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 1 (by omega), isAdd44_c5 1 (by omega)]; decide
  have hc6 : cert14CoeffKeyNat 6 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 1 (by omega), isAdd44_c6 1 (by omega)]; decide
  have hc7 : cert14CoeffKeyNat 7 1286742755395873 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 1 (by omega), isAdd44_c7 1 (by omega), cert14RowKey_val_7_1]; decide
  have hc8 : cert14CoeffKeyNat 8 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 1 (by omega), isAdd44_c8 1 (by omega), cert14RowKey_val_8_1]; decide
  have hc9 : cert14CoeffKeyNat 9 1286742755395873 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 1 (by omega), isAdd44_c9 1 (by omega), cert14RowKey_val_9_1]; decide
  have hc10 : cert14CoeffKeyNat 10 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 1 (by omega), isAdd44_c10 1 (by omega), cert14RowKey_val_10_1]; decide
  have hc11 : cert14CoeffKeyNat 11 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 1 (by omega), isAdd44_c11 1 (by omega)]; decide
  have hc12 : cert14CoeffKeyNat 12 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 1 (by omega), isAdd44_c12 1 (by omega)]; decide
  have hc13 : cert14CoeffKeyNat 13 1286742755395873 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 1 (by omega), isAdd44_c13 1 (by omega)]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_29 : (cert14WeightKey 1286762078030098 == expectedWeight44 1286762078030098) = true := by
  have hmod : 1286762078030098 % 16 = 2 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 2 (by omega), isAdd44_c0 2 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 2 (by omega), isAdd44_c1 2 (by omega), cert14RowKey_val_1_2]; decide
  have hc2 : cert14CoeffKeyNat 2 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 2 (by omega), isAdd44_c2 2 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 1286762078030098 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 2 (by omega), isAdd44_c3 2 (by omega), cert14RowKey_val_3_2]; decide
  have hc4 : cert14CoeffKeyNat 4 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 2 (by omega), isAdd44_c4 2 (by omega), cert14RowKey_val_4_2]; decide
  have hc5 : cert14CoeffKeyNat 5 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 2 (by omega), isAdd44_c5 2 (by omega), cert14RowKey_val_5_2]; decide
  have hc6 : cert14CoeffKeyNat 6 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 2 (by omega), isAdd44_c6 2 (by omega), cert14RowKey_val_6_2]; decide
  have hc7 : cert14CoeffKeyNat 7 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 2 (by omega), isAdd44_c7 2 (by omega), cert14RowKey_val_7_2]; decide
  have hc8 : cert14CoeffKeyNat 8 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 2 (by omega), isAdd44_c8 2 (by omega), cert14RowKey_val_8_2]; decide
  have hc9 : cert14CoeffKeyNat 9 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 2 (by omega), isAdd44_c9 2 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 2 (by omega), isAdd44_c10 2 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 2 (by omega), isAdd44_c11 2 (by omega), cert14RowKey_val_11_2]; decide
  have hc12 : cert14CoeffKeyNat 12 1286762078030098 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 2 (by omega), isAdd44_c12 2 (by omega), cert14RowKey_val_12_2]; decide
  have hc13 : cert14CoeffKeyNat 13 1286762078030098 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 2 (by omega), isAdd44_c13 2 (by omega), cert14RowKey_val_13_2]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_30 : (cert14WeightKey 1286762078030114 == expectedWeight44 1286762078030114) = true := by
  have hmod : 1286762078030114 % 16 = 2 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 2 (by omega), isAdd44_c0 2 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 2 (by omega), isAdd44_c1 2 (by omega), cert14RowKey_val_1_2]; decide
  have hc2 : cert14CoeffKeyNat 2 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 2 (by omega), isAdd44_c2 2 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 2 (by omega), isAdd44_c3 2 (by omega), cert14RowKey_val_3_2]; decide
  have hc4 : cert14CoeffKeyNat 4 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 2 (by omega), isAdd44_c4 2 (by omega), cert14RowKey_val_4_2]; decide
  have hc5 : cert14CoeffKeyNat 5 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 2 (by omega), isAdd44_c5 2 (by omega), cert14RowKey_val_5_2]; decide
  have hc6 : cert14CoeffKeyNat 6 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 2 (by omega), isAdd44_c6 2 (by omega), cert14RowKey_val_6_2]; decide
  have hc7 : cert14CoeffKeyNat 7 1286762078030114 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 2 (by omega), isAdd44_c7 2 (by omega), cert14RowKey_val_7_2]; decide
  have hc8 : cert14CoeffKeyNat 8 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 2 (by omega), isAdd44_c8 2 (by omega), cert14RowKey_val_8_2]; decide
  have hc9 : cert14CoeffKeyNat 9 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 2 (by omega), isAdd44_c9 2 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 2 (by omega), isAdd44_c10 2 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 2 (by omega), isAdd44_c11 2 (by omega), cert14RowKey_val_11_2]; decide
  have hc12 : cert14CoeffKeyNat 12 1286762078030114 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 2 (by omega), isAdd44_c12 2 (by omega), cert14RowKey_val_12_2]; decide
  have hc13 : cert14CoeffKeyNat 13 1286762078030114 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 2 (by omega), isAdd44_c13 2 (by omega), cert14RowKey_val_13_2]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

private theorem cert14_tw_31 : (cert14WeightKey 1286762346465554 == expectedWeight44 1286762346465554) = true := by
  have hmod : 1286762346465554 % 16 = 2 := by omega
  have hc0 : cert14CoeffKeyNat 0 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c0 2 (by omega), isAdd44_c0 2 (by omega)]; decide
  have hc1 : cert14CoeffKeyNat 1 1286762346465554 = (1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c1 2 (by omega), isAdd44_c1 2 (by omega), cert14RowKey_val_1_2]; decide
  have hc2 : cert14CoeffKeyNat 2 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c2 2 (by omega), isAdd44_c2 2 (by omega)]; decide
  have hc3 : cert14CoeffKeyNat 3 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c3 2 (by omega), isAdd44_c3 2 (by omega), cert14RowKey_val_3_2]; decide
  have hc4 : cert14CoeffKeyNat 4 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c4 2 (by omega), isAdd44_c4 2 (by omega), cert14RowKey_val_4_2]; decide
  have hc5 : cert14CoeffKeyNat 5 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c5 2 (by omega), isAdd44_c5 2 (by omega), cert14RowKey_val_5_2]; decide
  have hc6 : cert14CoeffKeyNat 6 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c6 2 (by omega), isAdd44_c6 2 (by omega), cert14RowKey_val_6_2]; decide
  have hc7 : cert14CoeffKeyNat 7 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c7 2 (by omega), isAdd44_c7 2 (by omega), cert14RowKey_val_7_2]; decide
  have hc8 : cert14CoeffKeyNat 8 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c8 2 (by omega), isAdd44_c8 2 (by omega), cert14RowKey_val_8_2]; decide
  have hc9 : cert14CoeffKeyNat 9 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c9 2 (by omega), isAdd44_c9 2 (by omega)]; decide
  have hc10 : cert14CoeffKeyNat 10 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c10 2 (by omega), isAdd44_c10 2 (by omega)]; decide
  have hc11 : cert14CoeffKeyNat 11 1286762346465554 = (-1 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c11 2 (by omega), isAdd44_c11 2 (by omega), cert14RowKey_val_11_2]; decide
  have hc12 : cert14CoeffKeyNat 12 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c12 2 (by omega), isAdd44_c12 2 (by omega), cert14RowKey_val_12_2]; decide
  have hc13 : cert14CoeffKeyNat 13 1286762346465554 = (0 : Int) := by unfold cert14CoeffKeyNat; dsimp only; rw [hmod]; simp only [cert14SpecNat, isMax44_c13 2 (by omega), isAdd44_c13 2 (by omega), cert14RowKey_val_13_2]; decide
  simp only [cert14WeightKey_unfold, expectedWeight44, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]; decide

theorem cert14_touched_weight_all :
    touchedKeys44.all (fun k => cert14WeightKey k == expectedWeight44 k) = true := by
  simp only [touchedKeys44, List.all_cons, List.all_nil, cert14_tw_0, cert14_tw_1, cert14_tw_2, cert14_tw_3, cert14_tw_4, cert14_tw_5, cert14_tw_6, cert14_tw_7, cert14_tw_8, cert14_tw_9, cert14_tw_10, cert14_tw_11, cert14_tw_12, cert14_tw_13, cert14_tw_14, cert14_tw_15, cert14_tw_16, cert14_tw_17, cert14_tw_18, cert14_tw_19, cert14_tw_20, cert14_tw_21, cert14_tw_22, cert14_tw_23, cert14_tw_24, cert14_tw_25, cert14_tw_26, cert14_tw_27, cert14_tw_28, cert14_tw_29, cert14_tw_30, cert14_tw_31]
  rfl

def cert14EmittedOk (j : Nat) : Bool :=
  (idealCard36 (cert14SpecNat j).1 == 5 || memNat (monomKey36 10 (cert14MultCodeNat j)) touchedKeys44) &&
  all10 (fun x =>
    !(isMax44 (cert14SpecNat j).1 x || isAdd44 (cert14SpecNat j).1 x) ||
      memNat (cert14RowKeyNat j x) touchedKeys44)

private theorem cert14_emit_0 : cert14EmittedOk 0 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_0_0, cert14RowKey_val_0_6, cert14RowKey_val_0_7, isMax44_c0 0 (by omega), isMax44_c0 1 (by omega), isMax44_c0 2 (by omega), isMax44_c0 3 (by omega), isMax44_c0 4 (by omega), isMax44_c0 5 (by omega), isMax44_c0 6 (by omega), isMax44_c0 7 (by omega), isMax44_c0 8 (by omega), isMax44_c0 9 (by omega), isAdd44_c0 0 (by omega), isAdd44_c0 1 (by omega), isAdd44_c0 2 (by omega), isAdd44_c0 3 (by omega), isAdd44_c0 4 (by omega), isAdd44_c0 5 (by omega), isAdd44_c0 6 (by omega), isAdd44_c0 7 (by omega), isAdd44_c0 8 (by omega), isAdd44_c0 9 (by omega)]
  decide

private theorem cert14_emit_1 : cert14EmittedOk 1 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_1_2, cert14RowKey_val_1_3, cert14RowKey_val_1_9, isMax44_c1 0 (by omega), isMax44_c1 1 (by omega), isMax44_c1 2 (by omega), isMax44_c1 3 (by omega), isMax44_c1 4 (by omega), isMax44_c1 5 (by omega), isMax44_c1 6 (by omega), isMax44_c1 7 (by omega), isMax44_c1 8 (by omega), isMax44_c1 9 (by omega), isAdd44_c1 0 (by omega), isAdd44_c1 1 (by omega), isAdd44_c1 2 (by omega), isAdd44_c1 3 (by omega), isAdd44_c1 4 (by omega), isAdd44_c1 5 (by omega), isAdd44_c1 6 (by omega), isAdd44_c1 7 (by omega), isAdd44_c1 8 (by omega), isAdd44_c1 9 (by omega)]
  decide

private theorem cert14_emit_2 : cert14EmittedOk 2 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_2_0, cert14RowKey_val_2_6, cert14RowKey_val_2_7, isMax44_c2 0 (by omega), isMax44_c2 1 (by omega), isMax44_c2 2 (by omega), isMax44_c2 3 (by omega), isMax44_c2 4 (by omega), isMax44_c2 5 (by omega), isMax44_c2 6 (by omega), isMax44_c2 7 (by omega), isMax44_c2 8 (by omega), isMax44_c2 9 (by omega), isAdd44_c2 0 (by omega), isAdd44_c2 1 (by omega), isAdd44_c2 2 (by omega), isAdd44_c2 3 (by omega), isAdd44_c2 4 (by omega), isAdd44_c2 5 (by omega), isAdd44_c2 6 (by omega), isAdd44_c2 7 (by omega), isAdd44_c2 8 (by omega), isAdd44_c2 9 (by omega)]
  decide

private theorem cert14_emit_3 : cert14EmittedOk 3 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_3_0, cert14RowKey_val_3_2, cert14RowKey_val_3_3, cert14RowKey_val_3_7, cert14RowKey_val_3_9, isMax44_c3 0 (by omega), isMax44_c3 1 (by omega), isMax44_c3 2 (by omega), isMax44_c3 3 (by omega), isMax44_c3 4 (by omega), isMax44_c3 5 (by omega), isMax44_c3 6 (by omega), isMax44_c3 7 (by omega), isMax44_c3 8 (by omega), isMax44_c3 9 (by omega), isAdd44_c3 0 (by omega), isAdd44_c3 1 (by omega), isAdd44_c3 2 (by omega), isAdd44_c3 3 (by omega), isAdd44_c3 4 (by omega), isAdd44_c3 5 (by omega), isAdd44_c3 6 (by omega), isAdd44_c3 7 (by omega), isAdd44_c3 8 (by omega), isAdd44_c3 9 (by omega)]
  decide

private theorem cert14_emit_4 : cert14EmittedOk 4 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_4_0, cert14RowKey_val_4_2, cert14RowKey_val_4_6, cert14RowKey_val_4_7, cert14RowKey_val_4_9, isMax44_c4 0 (by omega), isMax44_c4 1 (by omega), isMax44_c4 2 (by omega), isMax44_c4 3 (by omega), isMax44_c4 4 (by omega), isMax44_c4 5 (by omega), isMax44_c4 6 (by omega), isMax44_c4 7 (by omega), isMax44_c4 8 (by omega), isMax44_c4 9 (by omega), isAdd44_c4 0 (by omega), isAdd44_c4 1 (by omega), isAdd44_c4 2 (by omega), isAdd44_c4 3 (by omega), isAdd44_c4 4 (by omega), isAdd44_c4 5 (by omega), isAdd44_c4 6 (by omega), isAdd44_c4 7 (by omega), isAdd44_c4 8 (by omega), isAdd44_c4 9 (by omega)]
  decide

private theorem cert14_emit_5 : cert14EmittedOk 5 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_5_0, cert14RowKey_val_5_2, cert14RowKey_val_5_6, cert14RowKey_val_5_7, cert14RowKey_val_5_9, isMax44_c5 0 (by omega), isMax44_c5 1 (by omega), isMax44_c5 2 (by omega), isMax44_c5 3 (by omega), isMax44_c5 4 (by omega), isMax44_c5 5 (by omega), isMax44_c5 6 (by omega), isMax44_c5 7 (by omega), isMax44_c5 8 (by omega), isMax44_c5 9 (by omega), isAdd44_c5 0 (by omega), isAdd44_c5 1 (by omega), isAdd44_c5 2 (by omega), isAdd44_c5 3 (by omega), isAdd44_c5 4 (by omega), isAdd44_c5 5 (by omega), isAdd44_c5 6 (by omega), isAdd44_c5 7 (by omega), isAdd44_c5 8 (by omega), isAdd44_c5 9 (by omega)]
  decide

private theorem cert14_emit_6 : cert14EmittedOk 6 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_6_0, cert14RowKey_val_6_2, cert14RowKey_val_6_7, cert14RowKey_val_6_9, isMax44_c6 0 (by omega), isMax44_c6 1 (by omega), isMax44_c6 2 (by omega), isMax44_c6 3 (by omega), isMax44_c6 4 (by omega), isMax44_c6 5 (by omega), isMax44_c6 6 (by omega), isMax44_c6 7 (by omega), isMax44_c6 8 (by omega), isMax44_c6 9 (by omega), isAdd44_c6 0 (by omega), isAdd44_c6 1 (by omega), isAdd44_c6 2 (by omega), isAdd44_c6 3 (by omega), isAdd44_c6 4 (by omega), isAdd44_c6 5 (by omega), isAdd44_c6 6 (by omega), isAdd44_c6 7 (by omega), isAdd44_c6 8 (by omega), isAdd44_c6 9 (by omega)]
  decide

private theorem cert14_emit_7 : cert14EmittedOk 7 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_7_0, cert14RowKey_val_7_1, cert14RowKey_val_7_2, cert14RowKey_val_7_7, cert14RowKey_val_7_9, isMax44_c7 0 (by omega), isMax44_c7 1 (by omega), isMax44_c7 2 (by omega), isMax44_c7 3 (by omega), isMax44_c7 4 (by omega), isMax44_c7 5 (by omega), isMax44_c7 6 (by omega), isMax44_c7 7 (by omega), isMax44_c7 8 (by omega), isMax44_c7 9 (by omega), isAdd44_c7 0 (by omega), isAdd44_c7 1 (by omega), isAdd44_c7 2 (by omega), isAdd44_c7 3 (by omega), isAdd44_c7 4 (by omega), isAdd44_c7 5 (by omega), isAdd44_c7 6 (by omega), isAdd44_c7 7 (by omega), isAdd44_c7 8 (by omega), isAdd44_c7 9 (by omega)]
  decide

private theorem cert14_emit_8 : cert14EmittedOk 8 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_8_0, cert14RowKey_val_8_1, cert14RowKey_val_8_2, cert14RowKey_val_8_7, cert14RowKey_val_8_9, isMax44_c8 0 (by omega), isMax44_c8 1 (by omega), isMax44_c8 2 (by omega), isMax44_c8 3 (by omega), isMax44_c8 4 (by omega), isMax44_c8 5 (by omega), isMax44_c8 6 (by omega), isMax44_c8 7 (by omega), isMax44_c8 8 (by omega), isMax44_c8 9 (by omega), isAdd44_c8 0 (by omega), isAdd44_c8 1 (by omega), isAdd44_c8 2 (by omega), isAdd44_c8 3 (by omega), isAdd44_c8 4 (by omega), isAdd44_c8 5 (by omega), isAdd44_c8 6 (by omega), isAdd44_c8 7 (by omega), isAdd44_c8 8 (by omega), isAdd44_c8 9 (by omega)]
  decide

private theorem cert14_emit_9 : cert14EmittedOk 9 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_9_1, cert14RowKey_val_9_7, cert14RowKey_val_9_9, isMax44_c9 0 (by omega), isMax44_c9 1 (by omega), isMax44_c9 2 (by omega), isMax44_c9 3 (by omega), isMax44_c9 4 (by omega), isMax44_c9 5 (by omega), isMax44_c9 6 (by omega), isMax44_c9 7 (by omega), isMax44_c9 8 (by omega), isMax44_c9 9 (by omega), isAdd44_c9 0 (by omega), isAdd44_c9 1 (by omega), isAdd44_c9 2 (by omega), isAdd44_c9 3 (by omega), isAdd44_c9 4 (by omega), isAdd44_c9 5 (by omega), isAdd44_c9 6 (by omega), isAdd44_c9 7 (by omega), isAdd44_c9 8 (by omega), isAdd44_c9 9 (by omega)]
  decide

private theorem cert14_emit_10 : cert14EmittedOk 10 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_10_1, cert14RowKey_val_10_7, cert14RowKey_val_10_9, isMax44_c10 0 (by omega), isMax44_c10 1 (by omega), isMax44_c10 2 (by omega), isMax44_c10 3 (by omega), isMax44_c10 4 (by omega), isMax44_c10 5 (by omega), isMax44_c10 6 (by omega), isMax44_c10 7 (by omega), isMax44_c10 8 (by omega), isMax44_c10 9 (by omega), isAdd44_c10 0 (by omega), isAdd44_c10 1 (by omega), isAdd44_c10 2 (by omega), isAdd44_c10 3 (by omega), isAdd44_c10 4 (by omega), isAdd44_c10 5 (by omega), isAdd44_c10 6 (by omega), isAdd44_c10 7 (by omega), isAdd44_c10 8 (by omega), isAdd44_c10 9 (by omega)]
  decide

private theorem cert14_emit_11 : cert14EmittedOk 11 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_11_2, cert14RowKey_val_11_3, cert14RowKey_val_11_9, isMax44_c11 0 (by omega), isMax44_c11 1 (by omega), isMax44_c11 2 (by omega), isMax44_c11 3 (by omega), isMax44_c11 4 (by omega), isMax44_c11 5 (by omega), isMax44_c11 6 (by omega), isMax44_c11 7 (by omega), isMax44_c11 8 (by omega), isMax44_c11 9 (by omega), isAdd44_c11 0 (by omega), isAdd44_c11 1 (by omega), isAdd44_c11 2 (by omega), isAdd44_c11 3 (by omega), isAdd44_c11 4 (by omega), isAdd44_c11 5 (by omega), isAdd44_c11 6 (by omega), isAdd44_c11 7 (by omega), isAdd44_c11 8 (by omega), isAdd44_c11 9 (by omega)]
  decide

private theorem cert14_emit_12 : cert14EmittedOk 12 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_12_0, cert14RowKey_val_12_2, cert14RowKey_val_12_7, cert14RowKey_val_12_9, isMax44_c12 0 (by omega), isMax44_c12 1 (by omega), isMax44_c12 2 (by omega), isMax44_c12 3 (by omega), isMax44_c12 4 (by omega), isMax44_c12 5 (by omega), isMax44_c12 6 (by omega), isMax44_c12 7 (by omega), isMax44_c12 8 (by omega), isMax44_c12 9 (by omega), isAdd44_c12 0 (by omega), isAdd44_c12 1 (by omega), isAdd44_c12 2 (by omega), isAdd44_c12 3 (by omega), isAdd44_c12 4 (by omega), isAdd44_c12 5 (by omega), isAdd44_c12 6 (by omega), isAdd44_c12 7 (by omega), isAdd44_c12 8 (by omega), isAdd44_c12 9 (by omega)]
  decide

private theorem cert14_emit_13 : cert14EmittedOk 13 = true := by
  unfold cert14EmittedOk all10
  dsimp only
  simp only [cert14SpecNat, cert14MultCodeNat, zeroCode44, monomKey36, cert14RowKey_val_13_0, cert14RowKey_val_13_2, cert14RowKey_val_13_3, cert14RowKey_val_13_7, cert14RowKey_val_13_9, isMax44_c13 0 (by omega), isMax44_c13 1 (by omega), isMax44_c13 2 (by omega), isMax44_c13 3 (by omega), isMax44_c13 4 (by omega), isMax44_c13 5 (by omega), isMax44_c13 6 (by omega), isMax44_c13 7 (by omega), isMax44_c13 8 (by omega), isMax44_c13 9 (by omega), isAdd44_c13 0 (by omega), isAdd44_c13 1 (by omega), isAdd44_c13 2 (by omega), isAdd44_c13 3 (by omega), isAdd44_c13 4 (by omega), isAdd44_c13 5 (by omega), isAdd44_c13 6 (by omega), isAdd44_c13 7 (by omega), isAdd44_c13 8 (by omega), isAdd44_c13 9 (by omega)]
  decide

theorem cert14_emitted_ok (j : Fin 14) : cert14EmittedOk j.1 = true := by
  match j with
  | ⟨0, _⟩ => exact cert14_emit_0
  | ⟨1, _⟩ => exact cert14_emit_1
  | ⟨2, _⟩ => exact cert14_emit_2
  | ⟨3, _⟩ => exact cert14_emit_3
  | ⟨4, _⟩ => exact cert14_emit_4
  | ⟨5, _⟩ => exact cert14_emit_5
  | ⟨6, _⟩ => exact cert14_emit_6
  | ⟨7, _⟩ => exact cert14_emit_7
  | ⟨8, _⟩ => exact cert14_emit_8
  | ⟨9, _⟩ => exact cert14_emit_9
  | ⟨10, _⟩ => exact cert14_emit_10
  | ⟨11, _⟩ => exact cert14_emit_11
  | ⟨12, _⟩ => exact cert14_emit_12
  | ⟨13, _⟩ => exact cert14_emit_13
  | ⟨n + 14, h⟩ => omega

end DominoLefschetz.GordanCert
