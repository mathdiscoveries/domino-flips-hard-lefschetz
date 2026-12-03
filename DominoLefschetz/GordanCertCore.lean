/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

set_option autoImplicit false

/-!
# Zero-Mathlib Kernel Core for the `L(3, 6)` Degree-1 Local Laurent Gordan Dual

Pure Lean 4 core definitions (zero Mathlib imports) encoding:
- the 10-element poset `P_{3, 6}`, its order relation, and its 41 order-ideal bitmasks;
- base-8 3-bit-per-pair packing of ratio-monomial exponent tables across the 22 incomparable pairs
  of `P_{3, 6}` (exponent range `[-2, 2]` shifted by `+2` into `[0, 4]`, zero carry/borrow);
- balanced BST lookup `uLookupOpt` / `uLookup`, strict BST + positivity + witness verifier
  `checkTreeBounds`, and exact row-orthogonality checker `rowDotOpt` / `checkIdeal36`.

Pure-kernel Lean 4 only (zero `sorry`, zero `native_decide`).
Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.GordanCert

/-- Powers of 2 for 10-bit ideal masks (`0 ≤ k < 10`). -/
def pow2 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | _ => 0

/-- Bit test `k ∈ mask` on a 10-bit ideal mask. -/
def hasBit (mask k : Nat) : Bool :=
  (mask / pow2 k) % 2 == 1

/-- Unrolled universal check on `0..9`. -/
def all10 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9

/-- Unrolled existential check on `0..9`. -/
def any10 (f : Nat → Bool) : Bool :=
  f 0 || f 1 || f 2 || f 3 || f 4 || f 5 || f 6 || f 7 || f 8 || f 9

/-- Upper-set bitmask `{b : a ≤ b}` in `P_{3, 6}` indexed row-major `(0,0)..(0,4),(1,0)..(1,4)`. -/
def leMask36 : Nat → Nat
  | 0 => 97
  | 1 => 487
  | 2 => 452
  | 3 => 988
  | 4 => 784
  | 5 => 96
  | 6 => 64
  | 7 => 448
  | 8 => 256
  | 9 => 768
  | _ => 0

/-- Boolean poset order `a ≤ b` on `P_{3, 6}`. -/
def le36Bool (a b : Nat) : Bool :=
  hasBit (leMask36 a) b

/-- Boolean strict order `a < b` on `P_{3, 6}`. -/
def strictLe36Bool (a b : Nat) : Bool :=
  le36Bool a b && !le36Bool b a

/-- Boolean incomparability `a ∥ b` on `P_{3, 6}`. -/
def incomp36Bool (a b : Nat) : Bool :=
  !le36Bool a b && !le36Bool b a

/-- Boolean lower-ideal predicate on 10-bit masks for `P_{3, 6}`. -/
def isIdealMask36 (mask : Nat) : Bool :=
  if mask < 1024 then
    all10 (fun y => !hasBit mask y || all10 (fun x => !le36Bool x y || hasBit mask x))
  else false

/-- Boolean maximal-element predicate `x ∈ max(mask)` on `P_{3, 6}`. -/
def isMax36 (mask x : Nat) : Bool :=
  hasBit mask x && !any10 (fun y => hasBit mask y && strictLe36Bool x y)

/-- Boolean addable-element predicate `x ∈ min(P_{3, 6} \ mask)`. -/
def isAdd36 (mask x : Nat) : Bool :=
  !hasBit mask x && all10 (fun y => !strictLe36Bool y x || hasBit mask y)

/-- Cardinality `|mask|` of a 10-bit ideal mask. -/
def idealCard36 (mask : Nat) : Nat :=
  (if hasBit mask 0 then 1 else 0) + (if hasBit mask 1 then 1 else 0) +
  (if hasBit mask 2 then 1 else 0) + (if hasBit mask 3 then 1 else 0) +
  (if hasBit mask 4 then 1 else 0) + (if hasBit mask 5 then 1 else 0) +
  (if hasBit mask 6 then 1 else 0) + (if hasBit mask 7 then 1 else 0) +
  (if hasBit mask 8 then 1 else 0) + (if hasBit mask 9 then 1 else 0)

/-- The 41 order-ideal bitmasks of `L(3, 6)` in ascending order. -/
def idealMasks36 : List Nat :=
  [0, 2, 3, 8, 10, 11, 14, 15, 24, 26, 27, 30, 31, 35, 43, 47, 59, 63, 142, 143, 158, 159, 175, 191, 239, 255, 536, 538, 539, 542, 543, 571, 575, 670, 671, 703, 767, 926, 927, 959, 1023]

/-- Powers `8^k` for the 22 incomparable pairs of `P_{3, 6}`. -/
def pow8 : Nat → Nat
  | 0 => 1
  | 1 => 8
  | 2 => 64
  | 3 => 512
  | 4 => 4096
  | 5 => 32768
  | 6 => 262144
  | 7 => 2097152
  | 8 => 16777216
  | 9 => 134217728
  | 10 => 1073741824
  | 11 => 8589934592
  | 12 => 68719476736
  | 13 => 549755813888
  | 14 => 4398046511104
  | 15 => 35184372088832
  | 16 => 281474976710656
  | 17 => 2251799813685248
  | 18 => 18014398509481984
  | 19 => 144115188075855872
  | 20 => 1152921504606846976
  | 21 => 9223372036854775808
  | _ => 0

/-- The 22 ordered incomparable pairs `(a, b)` (`a < b`) of `P_{3, 6}`. -/
def incompPair36 : Nat → Nat × Nat
  | 0 => (0, 2)
  | 1 => (0, 3)
  | 2 => (0, 4)
  | 3 => (0, 7)
  | 4 => (0, 8)
  | 5 => (0, 9)
  | 6 => (1, 3)
  | 7 => (1, 4)
  | 8 => (1, 9)
  | 9 => (2, 4)
  | 10 => (2, 5)
  | 11 => (2, 9)
  | 12 => (3, 5)
  | 13 => (4, 5)
  | 14 => (4, 6)
  | 15 => (4, 7)
  | 16 => (5, 7)
  | 17 => (5, 8)
  | 18 => (5, 9)
  | 19 => (6, 8)
  | 20 => (6, 9)
  | 21 => (7, 9)
  | _ => (0, 0)

/-- Packed code of the zero ratio-exponent table: `∑_{k=0}^{21} 2 · 8^k`. -/
def zeroCode36 : Nat := 21081993227096630418

/-- Upper bound `2^{72}` strictly exceeding every packed 70-bit monomial key. -/
def hiKeyBound36 : Nat := 4722366482869645213696

/-- Packed code of `edgeRatioExp (dominoLe 3 6) I x` for ideal bitmask `mask` and element `x`. -/
def edgeCode36 (mask : Nat) : Nat → Nat
  | 0 => zeroCode36 + ((if hasBit mask 2 then 1 else 0) + (if hasBit mask 3 then 8 else 0) + (if hasBit mask 4 then 64 else 0) + (if hasBit mask 7 then 512 else 0) + (if hasBit mask 8 then 4096 else 0) + (if hasBit mask 9 then 32768 else 0)) - (0)
  | 1 => zeroCode36 + ((if hasBit mask 3 then 262144 else 0) + (if hasBit mask 4 then 2097152 else 0) + (if hasBit mask 9 then 16777216 else 0)) - (0)
  | 2 => zeroCode36 + ((if hasBit mask 4 then 134217728 else 0) + (if hasBit mask 5 then 1073741824 else 0) + (if hasBit mask 9 then 8589934592 else 0)) - ((if hasBit mask 0 then 1 else 0))
  | 3 => zeroCode36 + ((if hasBit mask 5 then 68719476736 else 0)) - ((if hasBit mask 0 then 8 else 0) + (if hasBit mask 1 then 262144 else 0))
  | 4 => zeroCode36 + ((if hasBit mask 5 then 549755813888 else 0) + (if hasBit mask 6 then 4398046511104 else 0) + (if hasBit mask 7 then 35184372088832 else 0)) - ((if hasBit mask 0 then 64 else 0) + (if hasBit mask 1 then 2097152 else 0) + (if hasBit mask 2 then 134217728 else 0))
  | 5 => zeroCode36 + ((if hasBit mask 7 then 281474976710656 else 0) + (if hasBit mask 8 then 2251799813685248 else 0) + (if hasBit mask 9 then 18014398509481984 else 0)) - ((if hasBit mask 2 then 1073741824 else 0) + (if hasBit mask 3 then 68719476736 else 0) + (if hasBit mask 4 then 549755813888 else 0))
  | 6 => zeroCode36 + ((if hasBit mask 8 then 144115188075855872 else 0) + (if hasBit mask 9 then 1152921504606846976 else 0)) - ((if hasBit mask 4 then 4398046511104 else 0))
  | 7 => zeroCode36 + ((if hasBit mask 9 then 9223372036854775808 else 0)) - ((if hasBit mask 0 then 512 else 0) + (if hasBit mask 4 then 35184372088832 else 0) + (if hasBit mask 5 then 281474976710656 else 0))
  | 8 => zeroCode36 + (0) - ((if hasBit mask 0 then 4096 else 0) + (if hasBit mask 5 then 2251799813685248 else 0) + (if hasBit mask 6 then 144115188075855872 else 0))
  | 9 => zeroCode36 + (0) - ((if hasBit mask 0 then 32768 else 0) + (if hasBit mask 1 then 16777216 else 0) + (if hasBit mask 2 then 8589934592 else 0) + (if hasBit mask 5 then 18014398509481984 else 0) + (if hasBit mask 6 then 1152921504606846976 else 0) + (if hasBit mask 7 then 9223372036854775808 else 0))
  | _ => zeroCode36

/-- Packed code of `singleRatioExp (dominoLe 3 6) u v`. -/
def singleCode36 : Nat → Nat → Nat
  | 0, 2 => 21081993227096630419
  | 2, 0 => 21081993227096630417
  | 0, 3 => 21081993227096630426
  | 3, 0 => 21081993227096630410
  | 0, 4 => 21081993227096630482
  | 4, 0 => 21081993227096630354
  | 0, 7 => 21081993227096630930
  | 7, 0 => 21081993227096629906
  | 0, 8 => 21081993227096634514
  | 8, 0 => 21081993227096626322
  | 0, 9 => 21081993227096663186
  | 9, 0 => 21081993227096597650
  | 1, 3 => 21081993227096892562
  | 3, 1 => 21081993227096368274
  | 1, 4 => 21081993227098727570
  | 4, 1 => 21081993227094533266
  | 1, 9 => 21081993227113407634
  | 9, 1 => 21081993227079853202
  | 2, 4 => 21081993227230848146
  | 4, 2 => 21081993226962412690
  | 2, 5 => 21081993228170372242
  | 5, 2 => 21081993226022888594
  | 2, 9 => 21081993235686565010
  | 9, 2 => 21081993218506695826
  | 3, 5 => 21081993295816107154
  | 5, 3 => 21081993158377153682
  | 4, 5 => 21081993776852444306
  | 5, 4 => 21081992677340816530
  | 4, 6 => 21081997625143141522
  | 6, 4 => 21081988829050119314
  | 4, 7 => 21082028411468719250
  | 7, 4 => 21081958042724541586
  | 5, 7 => 21082274702073341074
  | 7, 5 => 21081711752119919762
  | 5, 8 => 21084245026910315666
  | 8, 5 => 21079741427282945170
  | 5, 9 => 21100007625606112402
  | 9, 5 => 21063978828587148434
  | 6, 8 => 21226108415172486290
  | 8, 6 => 20937878039020774546
  | 6, 9 => 22234914731703477394
  | 9, 6 => 19929071722489783442
  | 7, 9 => 30305365263951406226
  | 9, 7 => 11858621190241854610
  | _, _ => zeroCode36

/-- Packed code of `-e` for any `e` with exponents in `{-1, 0, 1}`. -/
def negCode36 (c : Nat) : Nat :=
  42163986454193260836 - c

/-- Packed code of `e₁ + e₂` for any `e₁, e₂` with exponents in `{-1, 0, 1}`. -/
def addCode36 (c₁ c₂ : Nat) : Nat :=
  c₁ + c₂ - zeroCode36

/-- Packed 70-bit key of `(vtag, rmCode)` (`vtag ∈ 0..9` for `some x`, `10` for `none`). -/
def monomKey36 (vtag rmCode : Nat) : Nat :=
  rmCode * 16 + vtag

/-- Witness for membership of a multiplier in `IsLocalLaurentMult (dominoLe 3 6) I`. -/
inductive MultWit where
  | zero : MultWit
  | negEdge (x : Nat) : MultWit
  | single (a b : Nat) : MultWit

/-- O(1) validity check for a local Laurent multiplier witness at ideal `mask`. -/
def isValidWit (mask : Nat) : MultWit → Bool
  | .zero => true
  | .negEdge x => if x < 10 then isMax36 mask x || isAdd36 mask x else false
  | .single a b =>
    if a < 10 then
      if b < 10 then
        (hasBit mask a || isAdd36 mask a) && (hasBit mask b || isAdd36 mask b) && incomp36Bool a b
      else false
    else false

/-- Multiplier code produced by a witness at ideal `mask`. -/
def witCode (mask : Nat) : MultWit → Nat
  | .zero => zeroCode36
  | .negEdge x => negCode36 (edgeCode36 mask x)
  | .single a b => singleCode36 a b

/-- True iff `key` is emitted with nonzero coefficient by generator `(mask, mc)`. -/
def keyEmittedByRow (mask mc key : Nat) : Bool :=
  (idealCard36 mask != 5 && key == monomKey36 10 mc) ||
  any10 (fun x =>
    (isMax36 mask x || isAdd36 mask x) && key == monomKey36 x (addCode36 mc (edgeCode36 mask x)))

/-- Balanced binary search tree storing `(key, u_val, wMask, wWit)` for the 2,447 support monomials. -/
inductive UTree where
  | leaf : UTree
  | node (key : Nat) (val : Nat) (wMask : Nat) (wWit : MultWit) (left right : UTree) : UTree

/-- BST lookup returning `some val` iff `key` is present in `t`. -/
def uLookupOpt (t : UTree) (k : Nat) : Option Nat :=
  match t with
  | .leaf => none
  | .node tk tv _ _ l r =>
    if k < tk then uLookupOpt l k
    else if tk < k then uLookupOpt r k
    else some tv

/-- Total positive integer dual functional extending `uLookupOpt` by `1` outside the 2,447 keys. -/
def uLookup (t : UTree) (k : Nat) : Int :=
  match uLookupOpt t k with
  | some v => Int.ofNat v
  | none => 1

/-- Single-node invariant check: `v ≠ 0` (`v > 0`), `wMask` is an ideal mask, `wWit` is valid,
and `k` is emitted with nonzero coefficient by `(wMask, witCode wMask wWit)`. -/
def checkNode (k : Nat) (v : Nat) (wMask : Nat) (wWit : MultWit) : Bool :=
  (v != 0) && isIdealMask36 wMask && isValidWit wMask wWit &&
    keyEmittedByRow wMask (witCode wMask wWit) k

/-- Single-pass recursive verifier returning `some size` iff `t` is strictly BST-ordered within
`(lo, hi)` and every node passes `checkNode`. -/
def checkTreeBounds (lo hi : Nat) : UTree → Option Nat
  | .leaf => some 0
  | .node k v wMask wWit l r =>
    if lo < k then
      if k < hi then
        if checkNode k v wMask wWit then
          match checkTreeBounds lo k l, checkTreeBounds k hi r with
          | some nl, some nr => some (nl + nr + 1)
          | _, _ => none
        else none
      else none
    else none

/-- Sorted in-order key list extracted from `UTree`. -/
def treeKeys : UTree → List Nat
  | .leaf => []
  | .node k _ _ _ l r => treeKeys l ++ k :: treeKeys r

/-- Exact row dot product returning `some dot` iff every nonzero monomial of `(mask, mc)` is in `t`. -/
def rowDotOptLoop (t : UTree) (mask mc : Nat) : Nat → Int → Option Int
  | 0, acc => some acc
  | x + 1, acc =>
    if isMax36 mask x then
      match uLookupOpt t (monomKey36 x (addCode36 mc (edgeCode36 mask x))) with
      | some v => rowDotOptLoop t mask mc x (acc + Int.ofNat v)
      | none => none
    else if isAdd36 mask x then
      match uLookupOpt t (monomKey36 x (addCode36 mc (edgeCode36 mask x))) with
      | some v => rowDotOptLoop t mask mc x (acc - Int.ofNat v)
      | none => none
    else
      rowDotOptLoop t mask mc x acc

/-- Exact row dot product for generator `(mask, mc)` with mandatory support membership in `t`. -/
def rowDotOpt (t : UTree) (mask mc : Nat) : Option Int :=
  let c : Int := 10 - 2 * Int.ofNat (idealCard36 mask)
  if c == 0 then
    rowDotOptLoop t mask mc 10 0
  else
    match uLookupOpt t (monomKey36 10 mc) with
    | some v => rowDotOptLoop t mask mc 10 (c * Int.ofNat v)
    | none => none

/-- Boolean list membership on `Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

/-- Deduplication on `List Nat` preserving set membership. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if memNat x xs then dedupNat xs else x :: dedupNat xs

/-- Fixed list `[0..9]` of element indices of `P_{3, 6}`. -/
def list10 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- Raw list of allowed local multiplier codes at ideal `mask`. -/
def rawMultsOfIdeal36 (mask : Nat) : List Nat :=
  let negs := list10.filterMap (fun x =>
    if isMax36 mask x || isAdd36 mask x then some (negCode36 (edgeCode36 mask x)) else none)
  let singles := list10.flatMap (fun a =>
    if hasBit mask a || isAdd36 mask a then
      list10.filterMap (fun b =>
        if (hasBit mask b || isAdd36 mask b) && incomp36Bool a b then
          some (singleCode36 a b)
        else none)
    else [])
  zeroCode36 :: (negs ++ singles)

/-- Deduplicated list of distinct allowed local multiplier codes at ideal `mask`. -/
def multsOfIdeal36 (mask : Nat) : List Nat :=
  dedupNat (rawMultsOfIdeal36 mask)

/-- Check that every allowed local multiplier at ideal `mask` yields `rowDotOpt = some 0`. -/
def checkIdeal36 (t : UTree) (mask : Nat) : Bool :=
  (multsOfIdeal36 mask).all (fun mc => rowDotOpt t mask mc == some (0 : Int))

end DominoLefschetz.GordanCert
