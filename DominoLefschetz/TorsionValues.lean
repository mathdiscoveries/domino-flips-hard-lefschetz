/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.TorsionCount
public import DominoLefschetz.MainTheorems

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

set_option autoImplicit false

/-!
# Square-Rule Ranks and Torsion Exponents of `B_3` and of Six Domino Posets

Each poset gets a table of its comparability masks. The kernel runs the counting recursion on the
table, and the formula of `TorsionFormula` turns the counts of ideals, cover edges, elements and
incomparable pairs into the two ranks and the torsion exponent.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.Torsion

open Finset

section General

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- The mask of the elements of `l` that satisfy `q`. -/
def mask {Q : Type} (idx : Q → ℕ) (q : Q → Bool) : List Q → ℕ
  | [] => 0
  | y :: l => (bif q y then 2 ^ idx y else 0) ||| mask idx q l

theorem mask_testBit {Q : Type} [DecidableEq Q] (idx : Q → ℕ) (hb : ∀ x y, idx x = idx y → x = y)
    (q : Q → Bool) (l : List Q) (y : Q) :
    (mask idx q l).testBit (idx y) = (decide (y ∈ l) && q y) := by
  induction l with
  | nil => simp [mask]
  | cons x l ih =>
    rw [mask, Nat.testBit_or, ih]
    by_cases hxy : y = x
    · subst hxy
      cases q y <;> simp
    · have hne : idx x ≠ idx y := fun h => hxy (hb _ _ h).symm
      cases q x <;> simp [hxy, Nat.testBit_two_pow_of_ne hne]

/-- The table of a listed poset. -/
def tableOf (els : List P) (idx : P → ℕ) (h1 : els.Nodup) (h2 : ∀ x, x ∈ els)
    (h3 : ∀ x y, (mask idx (fun y => decide (x ≤ y)) els).testBit (idx y) = decide (x ≤ y))
    (h4 : ∀ x y, (mask idx (fun y => decide (y ≤ x)) els).testBit (idx y) = decide (y ≤ x))
    (h5 : ∀ x, (mask idx (fun _ => true) els).testBit (idx x) = true) : Table P :=
  ⟨els, idx, fun x => mask idx (fun y => decide (x ≤ y)) els,
    fun x => mask idx (fun y => decide (y ≤ x)) els, mask idx (fun _ => true) els,
    h1, h2, h3, h4, h5⟩

/-- From the kernel's counts to the ranks. -/
theorem ranks_of_counts (T : Table P) (l : List (ℕ × ℕ × ℕ)) (f p i j e t rQ r2 : ℕ)
    (hl : T.els.map T.entry = l) (hf : T.full = f) (hp : Fintype.card P = p)
    (hi : (Finset.univ.filter fun p : P × P => ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1).card = 2 * i)
    (hj : cnt l f = j)
    (he : (l.map fun a => cnt l ((f ^^^ (f &&& a.2.1)) ^^^ ((f ^^^ (f &&& a.2.1)) &&& a.2.2))).sum = e)
    (ht : p + i + t + 1 = j) (hQ : rQ + (p + i) = e) (h2 : r2 + j = e + 1) :
    Statement.HasSquareRuleRanks P rQ r2 (p + i) t := by
  have hJ := T.card_ideals
  rw [hl, hf, hj] at hJ
  have hE := T.card_edges
  have e1 : (T.els.map fun x => cnt (T.els.map T.entry)
      ((T.full ^^^ (T.full &&& T.up x)) ^^^ ((T.full ^^^ (T.full &&& T.up x)) &&& T.dn x))) =
      (T.els.map T.entry).map fun a =>
        cnt l ((f ^^^ (f &&& a.2.1)) ^^^ ((f ^^^ (f &&& a.2.1)) &&& a.2.2)) := by
    rw [List.map_map, hl, hf]; rfl
  rw [e1, hl, he] at hE
  have hI := two_mul_card_inc (P := P)
  rw [hi] at hI
  have hI' : Fintype.card (Statement.IncompPair P) = i := by omega
  obtain ⟨s, h3, h4⟩ := formula (P := P)
  rw [hp, hI', hJ] at h3
  rw [hp, hI', hJ, hE] at h4
  have hs : s = t := by omega
  subst hs
  exact h4 rQ r2 hQ h2

/-- The exponent formula with both ranks. -/
theorem formula_all : ∃ t rQ r2 : ℕ,
    Fintype.card P + Fintype.card (Statement.IncompPair P) + t + 1 =
      Fintype.card (Statement.LowerIdeal (· ≤ · : P → P → Prop)) ∧
    rQ + (Fintype.card P + Fintype.card (Statement.IncompPair P)) =
      Fintype.card (Statement.CoverEdge P) ∧
    r2 + Fintype.card (Statement.LowerIdeal (· ≤ · : P → P → Prop)) =
      Fintype.card (Statement.CoverEdge P) + 1 ∧
    Statement.HasSquareRuleRanks P rQ r2
      (Fintype.card P + Fintype.card (Statement.IncompPair P)) t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, h1, h2⟩ := formula (P := P)
  have h3 := finrank_ker_two (P := P)
  have h4 := LinearMap.finrank_range_add_finrank_ker
    (((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin)
  rw [Module.finrank_fintype_fun_eq_card] at h4
  have h5 : Fintype.card (Statement.LowerIdeal (· ≤ · : P → P → Prop)) ≤
      Fintype.card (Statement.CoverEdge P) + 1 := by omega
  exact ⟨t, _, _, h1, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel h5,
    h2 _ _ (Nat.sub_add_cancel (by omega)) (Nat.sub_add_cancel h5)⟩

end General

theorem ranks_B3 : Statement.HasSquareRuleRanks Statement.B3Elem 6 5 6 1 :=
  ranks_of_counts (tableOf [⟨0⟩, ⟨1⟩, ⟨2⟩] (fun x => x.val.1) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
    [(0, 1, 1), (1, 2, 2), (2, 4, 4)] 7 3 3 8 12 1 6 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl

section Domino

/-- The proved order on the elements of the `m × n` board. -/
@[reducible] def ord (m n : ℕ) : PartialOrder (Statement.DominoElem m n) :=
  Statement.dominoOrder m n (Statement.dominoLe_isPartialOrder m n)

/-- The elements of the `m × n` board, in lexicographic order. -/
def elems (m n : ℕ) : List (Statement.DominoElem m n) :=
  (List.finRange m).flatMap fun i => (List.finRange n).flatMap fun j =>
    (List.finRange m).filterMap fun l =>
      if h : Statement.IsDominoElem m n (i, j, l) then some ⟨(i, j, l), h⟩ else none

/-- The bit of an element. -/
def bit (m n : ℕ) (x : Statement.DominoElem m n) : ℕ :=
  (x.1.1.1 * n + x.1.2.1.1) * m + x.1.2.2.1

/-- From the kernel's counts to the ranks of a board. -/
theorem domino_ranks (m n : ℕ) (l : List (ℕ × ℕ × ℕ)) (f p i j e t rQ r2 : ℕ)
    (h1 : (elems m n).Nodup) (h2 : ∀ x, x ∈ elems m n)
    (hb : ∀ x y, bit m n x = bit m n y → x = y)
    (hl : (elems m n).map (fun x => (bit m n x,
      mask (bit m n) (fun y => decide (Statement.dominoLe m n x y)) (elems m n),
      mask (bit m n) (fun y => decide (Statement.dominoLe m n y x)) (elems m n))) = l)
    (hf : mask (bit m n) (fun _ => true) (elems m n) = f)
    (hp : Fintype.card (Statement.DominoElem m n) = p)
    (hi : (Finset.univ.filter fun p : Statement.DominoElem m n × Statement.DominoElem m n =>
      ¬ Statement.dominoLe m n p.1 p.2 ∧ ¬ Statement.dominoLe m n p.2 p.1).card = 2 * i)
    (hj : cnt l f = j)
    (he : (l.map fun a => cnt l ((f ^^^ (f &&& a.2.1)) ^^^ ((f ^^^ (f &&& a.2.1)) &&& a.2.2))).sum = e)
    (ht : p + i + t + 1 = j) (hQ : rQ + (p + i) = e) (h2' : r2 + j = e + 1) :
    Statement.HasDominoRanks m n rQ r2 (p + i) t := by
  refine ⟨Statement.dominoLe_isPartialOrder m n, ?_⟩
  have hm := fun (q : Statement.DominoElem m n → Bool) y =>
    mask_testBit (bit m n) hb q (elems m n) y
  exact @ranks_of_counts _ (ord m n) _ _ (Statement.instDecidableDominoLe m n)
    (@tableOf _ (ord m n) _ _ (Statement.instDecidableDominoLe m n) (elems m n) (bit m n) h1 h2
      (fun x y => (hm _ y).trans (by simp only [h2, decide_true, Bool.true_and]))
      (fun x y => (hm _ y).trans (by simp only [h2, decide_true, Bool.true_and]))
      (fun x => (hm _ x).trans (by simp only [h2, decide_true, Bool.true_and])))
    l f p i j e t rQ r2 hl hf hp hi hj he ht hQ h2'

theorem ranks_3_4 : Statement.HasDominoRanks 3 4 4 4 10 0 :=
  domino_ranks 3 4
    [(0, 36865, 9),
    (3, 299081, 8),
    (6, 294976, 72),
    (12, 36864, 4105),
    (15, 32768, 299081),
    (18, 294912, 262216)]
    299081 6 4 11 14 0 4 4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl

theorem ranks_4_4 : Statement.HasDominoRanks 4 4 44 35 26 9 :=
  domino_ranks 4 4
    [(0, 2162689, 1048593),
    (4, 18940177, 1048592),
    (8, 18874624, 1048848),
    (16, 2162688, 73015558161),
    (20, 1172546060561, 1048576),
    (21, 2097152, 1172546060561),
    (24, 18874368, 1168248930576),
    (32, 4297129984, 73015492608),
    (36, 1172545011712, 68720525312),
    (40, 1099530502144, 1168232153088)]
    1172546060561 10 16 36 70 9 44 35 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl

theorem ranks_3_6 : Statement.HasDominoRanks 3 6 46 38 32 8 :=
  domino_ranks 3 6
    [(0, 2359297, 9),
    (3, 153354313, 8),
    (6, 153092160, 584),
    (9, 1226838592, 512),
    (12, 1207963648, 4608),
    (18, 2359296, 262153),
    (21, 2097152, 19137097),
    (24, 153092096, 16777800),
    (27, 134217728, 1224741448),
    (30, 1207959552, 1073746432)]
    1227100745 10 22 41 78 8 46 38 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl

theorem ranks_4_5 : Statement.HasDominoRanks 4 5 175 132 51 43 :=
  domino_ranks 4 5
    [(0, 34603009, 285212689),
    (4, 571474193, 285212688),
    (8, 570425600, 4580184336),
    (12, 570429696, 4563406848),
    (20, 34603008, 18691983933457),
    (24, 300167262634257, 285212672),
    (25, 33554432, 4803771453411601),
    (28, 4803771453411601, 268435456),
    (29, 570425344, 4802671907180816),
    (32, 4785079469478144, 4563402752),
    (40, 1099546230784, 18691982884864),
    (44, 300167245856768, 17592471257088),
    (48, 281475547136000, 4802671370305536),
    (52, 4785075174506496, 4503604190773248)]
    4803771453411601 14 37 95 226 43 175 132 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl

theorem ranks_3_8 : Statement.HasDominoRanks 3 8 318 236 70 82 :=
  domino_ranks 3 8
    [(0, 150994945, 9),
    (3, 9814671433, 8),
    (6, 9797894208, 584),
    (9, 628273189440, 512),
    (12, 627065229312, 37376),
    (15, 5025112035328, 32768),
    (18, 4947802587136, 294912),
    (24, 150994944, 16777225),
    (27, 134217728, 1224737353),
    (30, 9797894144, 1073742408),
    (33, 8589934592, 78383190600),
    (36, 627065225216, 68719514112),
    (39, 549755813888, 5016522101248),
    (42, 4947802324992, 4398046806016)]
    5026336772681 14 56 153 388 82 318 236 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl

theorem ranks_4_6 : Statement.HasDominoRanks 4 6 736 548 92 188 :=
  domino_ranks 4 6
    [(0, 553648129, 4563402769),
    (4, 146582536465, 4563402768),
    (8, 146565759232, 73282883856),
    (12, 1246077456640, 73014448128),
    (16, 1236950646784, 73014513664),
    (24, 553648128, 4785079184261137),
    (28, 76842815492981009, 4563402752),
    (29, 536870912, 1229764255675322641),
    (32, 19676509566335521041, 4294967296),
    (33, 146565758976, 1229482780144963856),
    (36, 19671724487151259904, 73014444032),
    (37, 137438953472, 19676228090805162256),
    (40, 1236950581248, 19599666750842540032),
    (48, 281475530358784, 4785079167483904),
    (52, 76842815224545280, 4503604190773248),
    (56, 72057740603686912, 1229482771555024896),
    (60, 19671724418431713280, 1152921577621291008),
    (64, 18446745310660132864, 19599665651330842624)]
    19676509566335521041 18 74 281 828 188 736 548 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl

end Domino

end DominoLefschetz.Torsion
