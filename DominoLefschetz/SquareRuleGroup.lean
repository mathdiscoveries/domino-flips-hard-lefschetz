/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.AlgebraicGlue
public import DominoLefschetz.Statements

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# Elementary Complex Square-Rule Group Decomposition (`G ≃* T × (ℤ/2ℤ)^t`)

Proves the elementary abstract group decomposition of Proposition 7(1) directly from
`squareRule_sq_factors` (universal exponent-2 factorization `G^2 ≤ T`) and `idealPhi` injectivity,
without invoking Eisenbud–Sturmfels primary decomposition or Smith normal form:

1. Exact incidence-matrix evaluation `(M(S) *ᵥ v) (K, x, y) = v(K, K+x) + v(K, K+y) - v(K+x, K+x+y)
   - v(K+y, K+x+y)` over every commutative ring `R` (in particular `ℚ` and `ZMod 2`).
2. Unified additive monomial parameterization `Φ_add : (P → R) × (IncompPair P → R) →ₗ[R]
   (CoverEdge P → R)` proved injective into `ker M_R` over every commutative ring `R`, and proved
   surjective onto `ker M_ℚ` over `ℚ` (via the additive 3-cube identity `2 δ_x = 0` and strong
   induction), yielding `d + rk_ℚ(M) = |E|` where `d = |P| + |Inc(P)|`.
3. Complex torus `T = im(Φ_{ℂˣ}) ≃* (ℂˣ)^d ≤ G`, surjectivity of squaring on `T` (via algebraic
   closure of `ℂ`), universal exponent-2 inclusion `G^2 ≤ T` (via `squareRule_sq_factors`), and
   therefore `G = T · G[2]`.
4. Sign-bit identification `ZMod 2 ≃ {±1} ⊂ ℂˣ` giving `G[2] ↔ ker M_{𝔽₂}` and `T[2] ↔ im(Φ_add 𝔽₂)`
   (dimension `d`), yielding a linear complement `C` of `T[2]` in `G[2]` of dimension
   `t = dim_{𝔽₂} ker M_{𝔽₂} - d = rk_ℚ(M) - rk_{𝔽₂}(M)` and direct-product group isomorphisms
   `G ≃* T × (Fin t → Multiplicative (ZMod 2))` and
   `G ≃* (Fin d → ℂˣ) × (Fin t → Multiplicative (ZMod 2))`.

Pure-kernel Lean 4 + Mathlib only (zero `sorry`, zero `native_decide`, standard axioms only).
Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz

open Finset OrderIdeal

section SquareRuleGroupDecomp

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-! ### 1. Cover-Edge, Diamond, and Incidence-Matrix Helpers -/

private def toOrderIdeal (I : Statement.LowerIdeal (· ≤ · : P → P → Prop)) : OrderIdeal P :=
  ⟨I.1, fun _ _ hy hxy => I.2 _ _ hy hxy⟩

private def ofOrderIdeal (I : OrderIdeal P) : Statement.LowerIdeal (· ≤ · : P → P → Prop) :=
  ⟨I.carrier, fun _ _ hy hxy => I.isLower hy hxy⟩

private theorem isAddable_iff_addable (I : Statement.LowerIdeal (· ≤ · : P → P → Prop)) (x : P) :
    Statement.IsAddable I x ↔ (toOrderIdeal I).addable x := by
  unfold Statement.IsAddable Statement.StrictRel OrderIdeal.addable
  constructor
  · rintro ⟨hx, hlt⟩
    exact ⟨hx, fun y hy => hlt y (lt_iff_le_not_ge.mp hy)⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨hx, fun y hy => hlt y (lt_iff_le_not_ge.mpr hy)⟩

private def mkCoverEdge (I : OrderIdeal P) (x : P) (hx : I.addable x) : Statement.CoverEdge P :=
  ⟨(ofOrderIdeal I, ofOrderIdeal (I.ins x hx)), OrderIdeal.covers_ins I x hx⟩

private def mkDiamond (K : OrderIdeal P) {x y : P} (hx : K.addable x) (hy : K.addable y)
    (hxy : x ≠ y) : Statement.SquareDiamond P :=
  ⟨(ofOrderIdeal K, x, y),
    ⟨(isAddable_iff_addable (ofOrderIdeal K) x).mpr hx,
     (isAddable_iff_addable (ofOrderIdeal K) y).mpr hy, hxy⟩⟩

private theorem coverEdge_ext {e₁ e₂ : Statement.CoverEdge P}
    (h1 : e₁.1.1.1 = e₂.1.1.1) (h2 : e₁.1.2.1 = e₂.1.2.1) : e₁ = e₂ :=
  Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

private theorem squareRuleMatrix_mulVec_apply {R : Type} [CommRing R]
    (v : Statement.CoverEdge P → R) (d : Statement.SquareDiamond P) :
    (((Statement.squareRuleMatrix P).map (Int.cast : ℤ → R)).mulVec v) d =
      v (mkCoverEdge (toOrderIdeal d.1.1) d.1.2.1 ((isAddable_iff_addable d.1.1 d.1.2.1).mp d.2.1)) +
        v (mkCoverEdge (toOrderIdeal d.1.1) d.1.2.2
            ((isAddable_iff_addable d.1.1 d.1.2.2).mp d.2.2.1)) -
        v (mkCoverEdge
            ((toOrderIdeal d.1.1).ins d.1.2.1 ((isAddable_iff_addable d.1.1 d.1.2.1).mp d.2.1))
            d.1.2.2
            (addable_ins_of_ne ((isAddable_iff_addable d.1.1 d.1.2.1).mp d.2.1)
              ((isAddable_iff_addable d.1.1 d.1.2.2).mp d.2.2.1) d.2.2.2)) -
        v (mkCoverEdge
            ((toOrderIdeal d.1.1).ins d.1.2.2 ((isAddable_iff_addable d.1.1 d.1.2.2).mp d.2.2.1))
            d.1.2.1
            (addable_ins_of_ne ((isAddable_iff_addable d.1.1 d.1.2.2).mp d.2.2.1)
              ((isAddable_iff_addable d.1.1 d.1.2.1).mp d.2.1) d.2.2.2.symm)) := by
  let K := toOrderIdeal d.1.1
  let x := d.1.2.1
  let y := d.1.2.2
  let hx : K.addable x := (isAddable_iff_addable d.1.1 x).mp d.2.1
  let hy : K.addable y := (isAddable_iff_addable d.1.1 y).mp d.2.2.1
  let hxy : x ≠ y := d.2.2.2
  let e₁ := mkCoverEdge K x hx
  let e₂ := mkCoverEdge K y hy
  let e₃ := mkCoverEdge (K.ins x hx) y (addable_ins_of_ne hx hy hxy)
  let e₄ := mkCoverEdge (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm)
  have hnx : insert x K.carrier ≠ K.carrier := fun heq =>
    hx.1 (mem_carrier.mp (heq ▸ Finset.mem_insert_self x K.carrier))
  have hny : insert y K.carrier ≠ K.carrier := fun heq =>
    hy.1 (mem_carrier.mp (heq ▸ Finset.mem_insert_self y K.carrier))
  have hnxy_ins : insert x K.carrier ≠ insert y K.carrier := fun heq => by
    have hmem : x ∈ insert y K.carrier := heq ▸ Finset.mem_insert_self x K.carrier
    rcases Finset.mem_insert.mp hmem with hxeq | hxK
    · exact hxy hxeq
    · exact hx.1 (mem_carrier.mp hxK)
  have hcomm_ins : insert y (insert x K.carrier) = insert x (insert y K.carrier) :=
    Finset.insert_comm y x K.carrier
  have h12 : e₁ ≠ e₂ := fun h => hnxy_ins (congrArg (fun e : Statement.CoverEdge P => e.1.2.1) h)
  have h13 : e₁ ≠ e₃ := fun h => hnx (congrArg (fun e : Statement.CoverEdge P => e.1.1.1) h).symm
  have h14 : e₁ ≠ e₄ := fun h => hny (congrArg (fun e : Statement.CoverEdge P => e.1.1.1) h).symm
  have h23 : e₂ ≠ e₃ := fun h => hnx (congrArg (fun e : Statement.CoverEdge P => e.1.1.1) h).symm
  have h24 : e₂ ≠ e₄ := fun h => hny (congrArg (fun e : Statement.CoverEdge P => e.1.1.1) h).symm
  have h34 : e₃ ≠ e₄ := fun h => hnxy_ins (congrArg (fun e : Statement.CoverEdge P => e.1.1.1) h)
  have hM1 : Statement.squareRuleMatrix P d e₁ = 1 := by
    unfold Statement.squareRuleMatrix
    change (if K.carrier = K.carrier ∧
        (insert x K.carrier = insert x K.carrier ∨ insert x K.carrier = insert y K.carrier)
      then (1 : ℤ) else _) = 1
    simp
  have hM2 : Statement.squareRuleMatrix P d e₂ = 1 := by
    unfold Statement.squareRuleMatrix
    change (if K.carrier = K.carrier ∧
        (insert y K.carrier = insert x K.carrier ∨ insert y K.carrier = insert y K.carrier)
      then (1 : ℤ) else _) = 1
    simp
  have hM3 : Statement.squareRuleMatrix P d e₃ = -1 := by
    unfold Statement.squareRuleMatrix
    change (if insert x K.carrier = K.carrier ∧
        (insert y (insert x K.carrier) = insert x K.carrier ∨
          insert y (insert x K.carrier) = insert y K.carrier) then (1 : ℤ)
      else if (insert x K.carrier = insert x K.carrier ∨
          insert x K.carrier = insert y K.carrier) ∧
          insert y (insert x K.carrier) = insert x (insert y K.carrier) then -1 else 0) = -1
    simp [hnx, hcomm_ins]
  have hM4 : Statement.squareRuleMatrix P d e₄ = -1 := by
    unfold Statement.squareRuleMatrix
    change (if insert y K.carrier = K.carrier ∧
        (insert x (insert y K.carrier) = insert x K.carrier ∨
          insert x (insert y K.carrier) = insert y K.carrier) then (1 : ℤ)
      else if (insert y K.carrier = insert x K.carrier ∨
          insert y K.carrier = insert y K.carrier) ∧
          insert x (insert y K.carrier) = insert x (insert y K.carrier) then -1 else 0) = -1
    simp [hny]
  have hM0 : ∀ e : Statement.CoverEdge P,
      e ∉ ({e₁, e₂, e₃, e₄} : Finset (Statement.CoverEdge P)) →
      Statement.squareRuleMatrix P d e = 0 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    obtain ⟨hne1, hne2, hne3, hne4⟩ := he
    unfold Statement.squareRuleMatrix
    split_ifs with hcond1 hcond2
    · exfalso
      rcases hcond1.2 with h2 | h2
      · exact hne1 (coverEdge_ext hcond1.1 h2)
      · exact hne2 (coverEdge_ext hcond1.1 h2)
    · exfalso
      rcases hcond2.1 with h1 | h1
      · exact hne3 (coverEdge_ext h1 (hcond2.2.trans hcomm_ins.symm))
      · exact hne4 (coverEdge_ext h1 hcond2.2)
    · rfl
  change ∑ e : Statement.CoverEdge P, ((Statement.squareRuleMatrix P d e : ℤ) : R) * v e = _
  rw [← Finset.sum_subset (Finset.subset_univ ({e₁, e₂, e₃, e₄} : Finset (Statement.CoverEdge P)))]
  · rw [Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
    rw [hM1, hM2, hM3, hM4]
    push_cast
    ring
  · intro e _ he
    rw [hM0 e he, Int.cast_zero, zero_mul]

private theorem ker_mulVecLin_iff_diamond {R : Type} [CommRing R]
    (v : Statement.CoverEdge P → R) :
    v ∈ LinearMap.ker (((Statement.squareRuleMatrix P).map (Int.cast : ℤ → R)).mulVecLin) ↔
      ∀ (K : OrderIdeal P) {x y : P} (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
        v (mkCoverEdge K x hx) + v (mkCoverEdge K y hy) =
          v (mkCoverEdge (K.ins x hx) y (addable_ins_of_ne hx hy hxy)) +
          v (mkCoverEdge (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm)) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hzero K x y hx hy hxy
    have hd := congrFun hzero (mkDiamond K hx hy hxy)
    rw [Pi.zero_apply, squareRuleMatrix_mulVec_apply] at hd
    change v (mkCoverEdge K x hx) + v (mkCoverEdge K y hy) -
        v (mkCoverEdge (K.ins x hx) y (addable_ins_of_ne hx hy hxy)) -
        v (mkCoverEdge (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm)) = 0 at hd
    have h1 : v (mkCoverEdge K x hx) + v (mkCoverEdge K y hy) -
        (v (mkCoverEdge (K.ins x hx) y (addable_ins_of_ne hx hy hxy)) +
         v (mkCoverEdge (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm))) = 0 := by
      linear_combination hd
    exact sub_eq_zero.mp h1
  · intro hdiam
    funext d
    rw [Pi.zero_apply, squareRuleMatrix_mulVec_apply]
    have h := hdiam (toOrderIdeal d.1.1)
      ((isAddable_iff_addable d.1.1 d.1.2.1).mp d.2.1)
      ((isAddable_iff_addable d.1.1 d.1.2.2).mp d.2.2.1) d.2.2.2
    linear_combination h

/-! ### 2. Orienting `IncompPair P` and the Unified Additive Parameterization `Φ_add` -/

private def mkIncompPair {x y : P} (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x) : Statement.IncompPair P :=
  ⟨{x, y}, ⟨Finset.card_pair (fun h => hnxy (h ▸ le_rfl)), by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨hnxy, hnyx⟩
    · exact ⟨hnyx, hnxy⟩
    · exact absurd rfl hab⟩⟩

private theorem mkIncompPair_comm {x y : P} (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x) :
    mkIncompPair hnyx hnxy = mkIncompPair hnxy hnyx :=
  Subtype.ext (Finset.pair_comm y x)

private theorem incompPair_exists_ordered (idx : P ≃ Fin (Fintype.card P))
    (s : Statement.IncompPair P) :
    ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x ∧ idx x < idx y ∧ s.1 = {x, y} := by
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp s.2.1
  have ha : a ∈ s.1 := by rw [hs]; exact Finset.mem_insert_self a {b}
  have hb : b ∈ s.1 := by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hinc := s.2.2 a ha b hb hab
  have hne : idx a ≠ idx b := fun h => hab (idx.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, b, hinc.1, hinc.2, hlt, hs⟩
  · exact ⟨b, a, hinc.2, hinc.1, hgt, hs.trans (Finset.pair_comm a b)⟩

private theorem ordered_pair_unique (idx : P ≃ Fin (Fintype.card P))
    {a b x y : P} (hab : idx a < idx b) (hxy : idx x < idx y)
    (heq : ({a, b} : Finset P) = {x, y}) : a = x ∧ b = y := by
  have ha : a ∈ ({x, y} : Finset P) := by rw [← heq]; exact Finset.mem_insert_self a {b}
  have hb : b ∈ ({x, y} : Finset P) := by
    rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd hab (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (lt_trans hab hxy) (lt_irrefl _)
  · exact absurd hab (lt_irrefl _)

private def orientedRAdd {R : Type} [CommRing R] (idx : P ≃ Fin (Fintype.card P))
    (v : Statement.IncompPair P → R) (x y : P) : R :=
  if h : ¬ x ≤ y ∧ ¬ y ≤ x then
    if idx x < idx y then v (mkIncompPair h.1 h.2) else -v (mkIncompPair h.1 h.2)
  else 0

private theorem orientedRAdd_skew {R : Type} [CommRing R] (idx : P ≃ Fin (Fintype.card P))
    (v : Statement.IncompPair P → R) {x y : P} (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x) :
    orientedRAdd idx v x y + orientedRAdd idx v y x = 0 := by
  have hxy : x ≠ y := fun h => hnxy (h ▸ le_rfl)
  have hne : idx x ≠ idx y := fun h => hxy (idx.injective h)
  unfold orientedRAdd
  rw [dif_pos ⟨hnxy, hnyx⟩, dif_pos ⟨hnyx, hnxy⟩, mkIncompPair_comm hnxy hnyx]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [if_pos hlt, if_neg (not_lt.mpr (le_of_lt hlt))]; ring
  · rw [if_neg (not_lt.mpr (le_of_lt hgt)), if_pos hgt]; ring

private theorem orientedRAdd_add {R : Type} [CommRing R] (idx : P ≃ Fin (Fintype.card P))
    (v₁ v₂ : Statement.IncompPair P → R) (x y : P) :
    orientedRAdd idx (v₁ + v₂) x y = orientedRAdd idx v₁ x y + orientedRAdd idx v₂ x y := by
  unfold orientedRAdd
  split_ifs
  · rfl
  · change -(v₁ _ + v₂ _) = -v₁ _ + -v₂ _
    ring
  · exact (add_zero 0).symm

private theorem orientedRAdd_smul {R : Type} [CommRing R] (idx : P ≃ Fin (Fintype.card P))
    (c : R) (v : Statement.IncompPair P → R) (x y : P) :
    orientedRAdd idx (c • v) x y = c * orientedRAdd idx v x y := by
  unfold orientedRAdd
  split_ifs <;> simp [mul_neg]

private def phiAddLin (idx : P ≃ Fin (Fintype.card P)) (R : Type) [CommRing R] :
    ((P → R) × (Statement.IncompPair P → R)) →ₗ[R] (Statement.CoverEdge P → R) where
  toFun p e :=
    ∑ x ∈ e.1.2.1 \ e.1.1.1,
      (p.1 x + ∑ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRAdd idx p.2 x y)
  map_add' p₁ p₂ := by
    rcases p₁ with ⟨u₁, v₁⟩
    rcases p₂ with ⟨u₂, v₂⟩
    funext e
    change ∑ x ∈ e.1.2.1 \ e.1.1.1,
        ((u₁ x + u₂ x) +
          ∑ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRAdd idx (v₁ + v₂) x y) =
      (∑ x ∈ e.1.2.1 \ e.1.1.1,
        (u₁ x + ∑ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRAdd idx v₁ x y)) +
      (∑ x ∈ e.1.2.1 \ e.1.1.1,
        (u₂ x + ∑ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRAdd idx v₂ x y))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [orientedRAdd_add, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    rcases p with ⟨u, v⟩
    funext e
    change ∑ x ∈ e.1.2.1 \ e.1.1.1,
        (c * u x +
          ∑ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRAdd idx (c • v) x y) =
      c * ∑ x ∈ e.1.2.1 \ e.1.1.1,
        (u x + ∑ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRAdd idx v x y)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [orientedRAdd_smul, mul_add, Finset.mul_sum]

private theorem phiAddLin_apply_ins {R : Type} [CommRing R] (idx : P ≃ Fin (Fintype.card P))
    (p : (P → R) × (Statement.IncompPair P → R)) (I : OrderIdeal P) (x : P) (hx : I.addable x) :
    phiAddLin idx R p (mkCoverEdge I x hx) =
      p.1 x + ∑ y ∈ I.carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRAdd idx p.2 x y := by
  have hsdiff : (insert x I.carrier) \ I.carrier = {x} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hx.1⟩⟩
  change ∑ z ∈ (insert x I.carrier) \ I.carrier,
      (p.1 z + ∑ y ∈ I.carrier.filter (fun y => ¬ y ≤ z ∧ ¬ z ≤ y), orientedRAdd idx p.2 z y) = _
  rw [hsdiff, Finset.sum_singleton]

private theorem filter_incomp_insert {K : OrderIdeal P} {x y : P}
    (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y) :
    (K.ins y hy).carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z) =
      insert y (K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z)) := by
  have hnxy : ¬ x ≤ y := fun h => hx.1 (hy.2 x (lt_of_le_of_ne h hxy))
  have hnyx : ¬ y ≤ x := fun h => hy.1 (hx.2 y (lt_of_le_of_ne h hxy.symm))
  ext z
  simp only [ins_carrier, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hzK, h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hzK, h1, h2⟩
  · rintro (rfl | ⟨hzK, h1, h2⟩)
    · exact ⟨Or.inl rfl, hnyx, hnxy⟩
    · exact ⟨Or.inr hzK, h1, h2⟩

private theorem kxy_addable_x {x y : P} (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x) :
    (strictPredIdeal x ⊔ strictPredIdeal y).addable x := by
  refine ⟨?_, fun z hzx => ?_⟩
  · simp only [← mem_carrier, sup_carrier, Finset.mem_union, mem_strictPredIdeal_carrier, not_or]
    exact ⟨lt_irrefl x, fun hlt => hnxy hlt.le⟩
  · simp only [← mem_carrier, sup_carrier, Finset.mem_union, mem_strictPredIdeal_carrier]
    exact Or.inl hzx

private theorem kxy_addable_y {x y : P} (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x) :
    (strictPredIdeal x ⊔ strictPredIdeal y).addable y := by
  rw [sup_comm]
  exact kxy_addable_x hnyx hnxy

/-- Injectivity of the additive parameterization `Φ_add` over every commutative ring `R`
(in particular over both `ℚ` and `ZMod 2`). -/
private theorem phiAddLin_injective (idx : P ≃ Fin (Fintype.card P)) (R : Type) [CommRing R] :
    Function.Injective (phiAddLin idx R) := by
  intro p₁ p₂ h
  apply Prod.ext
  · funext x
    have hx := strictPredIdeal_addable x
    have hev := congrFun h (mkCoverEdge (strictPredIdeal x) x hx)
    rw [phiAddLin_apply_ins, phiAddLin_apply_ins] at hev
    have hemp : (strictPredIdeal x).carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y) = ∅ := by
      ext y
      simp only [Finset.mem_filter, mem_strictPredIdeal_carrier, Finset.notMem_empty, iff_false]
      rintro ⟨hlt, hnle, _⟩
      exact hnle hlt.le
    simpa [hemp] using hev
  · funext s
    obtain ⟨x, y, hnxy, hnyx, hlt, hs⟩ := incompPair_exists_ordered idx s
    have hseq : s = mkIncompPair hnxy hnyx := Subtype.ext hs
    have hxy : x ≠ y := fun heq => hnxy (heq ▸ le_rfl)
    let K := strictPredIdeal x ⊔ strictPredIdeal y
    have hxK : K.addable x := kxy_addable_x hnxy hnyx
    have hyK : K.addable y := kxy_addable_y hnxy hnyx
    have hstep := congrFun h (mkCoverEdge (K.ins y hyK) x (addable_ins_of_ne hyK hxK hxy.symm))
    have hbase := congrFun h (mkCoverEdge K x hxK)
    rw [phiAddLin_apply_ins, phiAddLin_apply_ins] at hstep hbase
    have hfilt := filter_incomp_insert hxK hyK hxy
    have hy_not : y ∉ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z) := fun hm =>
      hyK.1 (Finset.mem_filter.mp hm).1
    rw [hfilt, Finset.sum_insert hy_not, Finset.sum_insert hy_not] at hstep
    have hor : orientedRAdd idx p₁.2 x y = orientedRAdd idx p₂.2 x y := by
      linear_combination hstep - hbase
    unfold orientedRAdd at hor
    rw [dif_pos ⟨hnxy, hnyx⟩, dif_pos ⟨hnxy, hnyx⟩, if_pos hlt, if_pos hlt, ← hseq] at hor
    exact hor

/-- Soundness of `Φ_add`: `range (Φ_add R) ≤ ker M_R` over every commutative ring `R`. -/
private theorem phiAddLin_range_le_ker (idx : P ≃ Fin (Fintype.card P)) (R : Type) [CommRing R] :
    LinearMap.range (phiAddLin idx R) ≤
      LinearMap.ker (((Statement.squareRuleMatrix P).map (Int.cast : ℤ → R)).mulVecLin) := by
  rintro _ ⟨p, rfl⟩
  rw [ker_mulVecLin_iff_diamond]
  intro K x y hx hy hxy
  have hnxy : ¬ x ≤ y := fun h => hx.1 (hy.2 x (lt_of_le_of_ne h hxy))
  have hnyx : ¬ y ≤ x := fun h => hy.1 (hx.2 y (lt_of_le_of_ne h hxy.symm))
  rw [phiAddLin_apply_ins, phiAddLin_apply_ins, phiAddLin_apply_ins, phiAddLin_apply_ins]
  have hfx := filter_incomp_insert hx hy hxy
  have hfy := filter_incomp_insert hy hx hxy.symm
  have hy_not : y ∉ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z) := fun hm =>
    hy.1 (Finset.mem_filter.mp hm).1
  have hx_not : x ∉ K.carrier.filter (fun z => ¬ z ≤ y ∧ ¬ y ≤ z) := fun hm =>
    hx.1 (Finset.mem_filter.mp hm).1
  rw [hfx, hfy, Finset.sum_insert hy_not, Finset.sum_insert hx_not]
  have hskew := orientedRAdd_skew idx p.2 hnxy hnyx
  linear_combination -hskew

/-! ### 3. Rational Surjectivity `range (Φ_add ℚ) = ker M_ℚ` and Dimension Identity -/

private theorem finset_exists_maximal' {Q : Type*} [PartialOrder Q] [DecidableEq Q]
    {S : Finset Q} (hne : S.Nonempty) :
    ∃ z ∈ S, ∀ w ∈ S, ¬ z < w := by
  induction S using Finset.induction_on with
  | empty =>
    rcases hne with ⟨x, hx⟩
    exact absurd hx (Finset.notMem_empty x)
  | @insert a S _ ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨z, hzS, hzmax⟩ := ih hS
      by_cases hza : z < a
      · refine ⟨a, Finset.mem_insert_self a S, fun w hw haw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · exact lt_irrefl _ haw
        · exact hzmax w hwS (lt_trans hza haw)
      · refine ⟨z, Finset.mem_insert_of_mem hzS, fun w hw hzw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · exact hza hzw
        · exact hzmax w hwS hzw
    · refine ⟨a, Finset.mem_insert_self a S, fun w hw haw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact lt_irrefl _ haw
      · exact hS ⟨w, hwS⟩

private theorem addSquareRule_cube3 {σ : OrderIdeal P → OrderIdeal P → ℚ}
    (hsq : ∀ (K : OrderIdeal P) {x y : P} (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
      σ K (K.ins x hx) + σ K (K.ins y hy) =
        σ (K.ins y hy) ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) +
        σ (K.ins x hx) ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)))
    (K₀ : OrderIdeal P) {C : Finset P} (hC : ∀ w ∈ C, K₀.addable w)
    {x y z : P} (hxC : x ∈ C) (hyC : y ∈ C) (hzC : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    σ (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) +
      σ (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) =
    σ (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) +
      σ (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z}) := by
  have hface : ∀ (S : Finset P) (a b : P), S ⊆ C → a ∈ C → b ∈ C → a ∉ S → b ∉ S → a ≠ b →
      σ (cubeIdeal K₀ C hC S) (cubeIdeal K₀ C hC (insert a S)) +
        σ (cubeIdeal K₀ C hC S) (cubeIdeal K₀ C hC (insert b S)) =
      σ (cubeIdeal K₀ C hC (insert b S)) (cubeIdeal K₀ C hC (insert a (insert b S))) +
        σ (cubeIdeal K₀ C hC (insert a S)) (cubeIdeal K₀ C hC (insert a (insert b S))) := by
    intro S a b hSC haC hbC haS hbS hab
    have ha := cubeIdeal_addable K₀ hC hSC haC haS
    have hb := cubeIdeal_addable K₀ hC hSC hbC hbS
    have heq := hsq (cubeIdeal K₀ C hC S) ha hb hab
    have h1 := cubeIdeal_ins_eq K₀ hC hSC haC haS
    have h2 := cubeIdeal_ins_eq K₀ hC hSC hbC hbS
    have hSC_b : insert b S ⊆ C := Finset.insert_subset hbC hSC
    have ha_b : a ∉ insert b S := by simp [hab, haS]
    have h3 : (cubeIdeal K₀ C hC (insert b S)).ins a
        (cubeIdeal_addable K₀ hC hSC_b haC ha_b) =
        cubeIdeal K₀ C hC (insert a (insert b S)) :=
      cubeIdeal_ins_eq K₀ hC hSC_b haC ha_b
    have h3' : ((cubeIdeal K₀ C hC S).ins b hb).ins a (addable_ins_of_ne hb ha hab.symm) =
        cubeIdeal K₀ C hC (insert a (insert b S)) := by
      have hsub : ((cubeIdeal K₀ C hC S).ins b hb).ins a (addable_ins_of_ne hb ha hab.symm) =
          (cubeIdeal K₀ C hC (insert b S)).ins a (cubeIdeal_addable K₀ hC hSC_b haC ha_b) := by
        apply OrderIdeal.ext
        simp only [ins_carrier, ← h2]
      exact hsub.trans h3
    have h4' : ((cubeIdeal K₀ C hC S).ins a ha).ins b (addable_ins_of_ne ha hb hab) =
        cubeIdeal K₀ C hC (insert a (insert b S)) := by
      rw [ins_comm_ideal ha hb hab]
      exact h3'
    rw [h3', h4', h1, h2] at heq
    exact heq
  have e1 := hface ∅ x y (Finset.empty_subset C) hxC hyC (Finset.notMem_empty x)
    (Finset.notMem_empty y) hxy
  have e2 := hface ∅ x z (Finset.empty_subset C) hxC hzC (Finset.notMem_empty x)
    (Finset.notMem_empty z) hxz
  have e3 := hface ∅ y z (Finset.empty_subset C) hyC hzC (Finset.notMem_empty y)
    (Finset.notMem_empty z) hyz
  have e4 := hface {z} x y (Finset.singleton_subset_iff.mpr hzC) hxC hyC
    (by simp [hxz]) (by simp [hyz]) hxy
  have e5 := hface {y} x z (Finset.singleton_subset_iff.mpr hyC) hxC hzC
    (by simp [hxy]) (by simp [hyz.symm]) hxz
  have e6 := hface {x} y z (Finset.singleton_subset_iff.mpr hxC) hyC hzC
    (by simp [hxy.symm]) (by simp [hxz.symm]) hyz
  have s_xz : ({x, z} : Finset P) = insert z {x} := Finset.pair_comm x z
  have s_xy : ({x, y} : Finset P) = insert y {x} := Finset.pair_comm x y
  have s_yz : ({y, z} : Finset P) = insert z {y} := Finset.pair_comm y z
  have s_xyz2 : ({x, y, z} : Finset P) = {y, x, z} := Finset.insert_comm x y {z}
  have ins_emp : ∀ a : P, insert a (∅ : Finset P) = {a} := fun a => by ext b; simp
  simp only [ins_emp] at e1 e2 e3
  rw [← s_yz] at e5
  rw [← s_xy, ← s_xz, ← s_xyz2] at e6
  linarith only [e1, e2, e3, e4, e5, e6]

private theorem addSquareRule_diff_const {σ : OrderIdeal P → OrderIdeal P → ℚ}
    (hsq : ∀ (K : OrderIdeal P) {x y : P} (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
      σ K (K.ins x hx) + σ K (K.ins y hy) =
        σ (K.ins y hy) ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) +
        σ (K.ins x hx) ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)))
    {r : P → P → ℚ}
    (hr_base : ∀ {x y : P} (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x) (hxy : x ≠ y),
      r x y =
        σ ((strictPredIdeal x ⊔ strictPredIdeal y).ins y (kxy_addable_y hnxy hnyx))
          (((strictPredIdeal x ⊔ strictPredIdeal y).ins y (kxy_addable_y hnxy hnyx)).ins x
            (addable_ins_of_ne (kxy_addable_y hnxy hnyx) (kxy_addable_x hnxy hnyx) hxy.symm)) -
        σ (strictPredIdeal x ⊔ strictPredIdeal y)
          ((strictPredIdeal x ⊔ strictPredIdeal y).ins x (kxy_addable_x hnxy hnyx)))
    (n : ℕ) :
    ∀ (x y : P) (K : OrderIdeal P) (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
      (K.carrier \ (strictPredIdeal x ⊔ strictPredIdeal y).carrier).card = n →
      σ (K.ins y hy) ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) =
        r x y + σ K (K.ins x hx) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y K hx hy hxy hcard
    have hnxy : ¬ x ≤ y := fun h => hx.1 (hy.2 x (lt_of_le_of_ne h hxy))
    have hnyx : ¬ y ≤ x := fun h => hy.1 (hx.2 y (lt_of_le_of_ne h hxy.symm))
    let K0 := strictPredIdeal x ⊔ strictPredIdeal y
    have hK0_sub : K0.carrier ⊆ K.carrier := by
      intro a ha
      simp only [K0, sup_carrier, Finset.mem_union, mem_strictPredIdeal_carrier] at ha
      rcases ha with hax | hay
      · exact hx.2 a hax
      · exact hy.2 a hay
    by_cases hdiff_emp : (K.carrier \ K0.carrier).Nonempty
    · obtain ⟨z, hz_sdiff, hz_max_sdiff⟩ := finset_exists_maximal' hdiff_emp
      obtain ⟨hzK, hzK0⟩ := Finset.mem_sdiff.mp hz_sdiff
      have hz_max : K.isMaximal z := by
        refine ⟨hzK, fun a haK hza => ?_⟩
        by_cases haK0 : a ∈ K0.carrier
        · exact hzK0 (K0.isLower haK0 hza.le)
        · exact hz_max_sdiff a (Finset.mem_sdiff.mpr ⟨haK, haK0⟩) hza
      let K' := K.eraseMax z hz_max
      have hxz : x ≠ z := fun h => hx.1 (h ▸ hzK)
      have hyz : y ≠ z := fun h => hy.1 (h ▸ hzK)
      have hzK' : K'.addable z :=
        ⟨Finset.notMem_erase z K.carrier,
         fun a haz => Finset.mem_erase.mpr ⟨ne_of_lt haz, K.isLower hzK haz.le⟩⟩
      have hxK' : K'.addable x := by
        refine ⟨fun h => hx.1 (Finset.erase_subset z K.carrier h), fun a hax => ?_⟩
        have haK0 : a ∈ K0.carrier := by
          simp only [K0, sup_carrier, Finset.mem_union, mem_strictPredIdeal_carrier]
          exact Or.inl hax
        exact Finset.mem_erase.mpr ⟨fun haz => hzK0 (haz ▸ haK0), hx.2 a hax⟩
      have hyK' : K'.addable y := by
        refine ⟨fun h => hy.1 (Finset.erase_subset z K.carrier h), fun a hay => ?_⟩
        have haK0 : a ∈ K0.carrier := by
          simp only [K0, sup_carrier, Finset.mem_union, mem_strictPredIdeal_carrier]
          exact Or.inr hay
        exact Finset.mem_erase.mpr ⟨fun haz => hzK0 (haz ▸ haK0), hy.2 a hay⟩
      have hK'_sdiff : K'.carrier \ K0.carrier = (K.carrier \ K0.carrier).erase z := by
        ext a
        simp only [K', eraseMax_carrier, Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, haK⟩, ha0⟩ => ⟨hne, haK, ha0⟩, fun ⟨hne, haK, ha0⟩ => ⟨⟨hne, haK⟩, ha0⟩⟩
      have hlt_card : (K'.carrier \ K0.carrier).card < n := by
        rw [hK'_sdiff, ← hcard]
        exact Finset.card_erase_lt_of_mem hz_sdiff
      have hih := ih _ hlt_card x y K' hxK' hyK' hxy rfl
      let C : Finset P := {x, y, z}
      have hxC : x ∈ C := Finset.mem_insert_self x _
      have hyC : y ∈ C := Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
      have hzC : z ∈ C :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
      have hC : ∀ a ∈ C, K'.addable a := by
        intro a ha
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hxK'
        · exact hyK'
        · exact hzK'
      have hcr := addSquareRule_cube3 hsq K' hC hxC hyC hzC hxy hxz hyz
      have hcz : K.carrier = insert z K'.carrier := by
        dsimp only [K']
        rw [eraseMax_carrier, Finset.insert_erase hzK]
      have hK'_0 : cubeIdeal K' C hC ∅ = K' := OrderIdeal.ext (by
        rw [cubeIdeal_carrier_of_subset K' hC (Finset.empty_subset C), Finset.union_empty])
      have hK'_x : cubeIdeal K' C hC {x} = K'.ins x hxK' := OrderIdeal.ext (by
        rw [cubeIdeal_carrier_of_subset K' hC (Finset.singleton_subset_iff.mpr hxC),
          Finset.union_singleton, ins_carrier])
      have hK'_y : cubeIdeal K' C hC {y} = K'.ins y hyK' := OrderIdeal.ext (by
        rw [cubeIdeal_carrier_of_subset K' hC (Finset.singleton_subset_iff.mpr hyC),
          Finset.union_singleton, ins_carrier])
      have hK'_z : cubeIdeal K' C hC {z} = K := OrderIdeal.ext (by
        rw [cubeIdeal_carrier_of_subset K' hC (Finset.singleton_subset_iff.mpr hzC),
          Finset.union_singleton, hcz])
      have hK'_xy : cubeIdeal K' C hC {x, y} =
          (K'.ins y hyK').ins x (addable_ins_of_ne hyK' hxK' hxy.symm) := OrderIdeal.ext (by
        rw [cubeIdeal_carrier_of_subset K' hC
            (Finset.insert_subset hxC (Finset.singleton_subset_iff.mpr hyC)),
          Finset.union_insert, Finset.union_singleton, ins_carrier, ins_carrier])
      have hK'_xz : cubeIdeal K' C hC {x, z} = K.ins x hx := OrderIdeal.ext (by
        rw [cubeIdeal_carrier_of_subset K' hC
            (Finset.insert_subset hxC (Finset.singleton_subset_iff.mpr hzC)),
          Finset.union_insert, Finset.union_singleton, ins_carrier, hcz])
      have hK'_yz : cubeIdeal K' C hC {y, z} = K.ins y hy := OrderIdeal.ext (by
        rw [cubeIdeal_carrier_of_subset K' hC
            (Finset.insert_subset hyC (Finset.singleton_subset_iff.mpr hzC)),
          Finset.union_insert, Finset.union_singleton, ins_carrier, hcz])
      have hK'_xyz : cubeIdeal K' C hC {x, y, z} =
          (K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm) := OrderIdeal.ext (by
        rw [cubeIdeal_carrier_of_subset K' hC (Finset.Subset.rfl : ({x, y, z} : Finset P) ⊆ C),
          Finset.union_insert, Finset.union_insert, Finset.union_singleton,
          ins_carrier, ins_carrier, hcz])
      rw [hK'_0, hK'_x, hK'_y, hK'_z, hK'_xy, hK'_xz, hK'_yz, hK'_xyz] at hcr
      linarith only [hcr, hih]
    · have hK_eq : K = K0 := by
        apply OrderIdeal.ext
        refine Finset.Subset.antisymm (fun a ha => ?_) hK0_sub
        by_contra ha0
        exact hdiff_emp ⟨a, Finset.mem_sdiff.mpr ⟨ha, ha0⟩⟩
      subst hK_eq
      have hr_eq := hr_base hnxy hnyx hxy
      change r x y =
          σ (K0.ins y hy) ((K0.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) -
            σ K0 (K0.ins x hx) at hr_eq
      linarith only [hr_eq]

private theorem addSquareRule_sum_formula {σ : OrderIdeal P → OrderIdeal P → ℚ}
    {u : P → ℚ} {r : P → P → ℚ}
    (hu_base : ∀ x : P,
      u x = σ (strictPredIdeal x) ((strictPredIdeal x).ins x (strictPredIdeal_addable x)))
    (hdiff : ∀ (x y : P) (K : OrderIdeal P) (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
      σ (K.ins y hy) ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) =
        r x y + σ K (K.ins x hx))
    (n : ℕ) :
    ∀ (x : P) (I : OrderIdeal P) (hx : I.addable x),
      (I.carrier \ (strictPredIdeal x).carrier).card = n →
      σ I (I.ins x hx) =
        u x + ∑ y ∈ I.carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), r x y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x I hx hcard
    have hpred_sub : (strictPredIdeal x).carrier ⊆ I.carrier := fun a ha =>
      hx.2 a (mem_strictPredIdeal_carrier.mp ha)
    have hfilt_eq : I.carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y) =
        I.carrier \ (strictPredIdeal x).carrier := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_strictPredIdeal_carrier]
      constructor
      · rintro ⟨hyI, h1, _⟩; exact ⟨hyI, fun hlt => h1 hlt.le⟩
      · rintro ⟨hyI, hnlt⟩
        refine ⟨hyI, fun hle => ?_, fun hle => hx.1 (I.isLower hyI hle)⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hx.1 hyI
        · exact hnlt hlt
    rw [hfilt_eq]
    by_cases hdiff_emp : (I.carrier \ (strictPredIdeal x).carrier).Nonempty
    · obtain ⟨y, hy_sdiff, hy_max_sdiff⟩ := finset_exists_maximal' hdiff_emp
      obtain ⟨hyI, hyP⟩ := Finset.mem_sdiff.mp hy_sdiff
      have hy_max : I.isMaximal y := by
        refine ⟨hyI, fun a haI hya => ?_⟩
        by_cases haP : a ∈ (strictPredIdeal x).carrier
        · exact hyP ((strictPredIdeal x).isLower haP hya.le)
        · exact hy_max_sdiff a (Finset.mem_sdiff.mpr ⟨haI, haP⟩) hya
      let I' := I.eraseMax y hy_max
      have hxy : x ≠ y := fun h => hx.1 (h ▸ hyI)
      have hyI' : I'.addable y :=
        ⟨Finset.notMem_erase y I.carrier,
         fun a hay => Finset.mem_erase.mpr ⟨ne_of_lt hay, I.isLower hyI hay.le⟩⟩
      have hxI' : I'.addable x :=
        ⟨fun h => hx.1 (Finset.erase_subset y I.carrier h), fun a hax =>
          Finset.mem_erase.mpr ⟨fun hay => hyP (hay ▸ mem_strictPredIdeal_carrier.mpr hax),
            hx.2 a hax⟩⟩
      have hI_eq : I'.ins y hyI' = I := OrderIdeal.ext (by simp [I', Finset.insert_erase hyI])
      have hI'_sdiff : I'.carrier \ (strictPredIdeal x).carrier =
          (I.carrier \ (strictPredIdeal x).carrier).erase y := by
        ext a
        simp only [I', eraseMax_carrier, Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, haI⟩, haP⟩ => ⟨hne, haI, haP⟩, fun ⟨hne, haI, haP⟩ => ⟨⟨hne, haI⟩, haP⟩⟩
      have hlt_card : (I'.carrier \ (strictPredIdeal x).carrier).card < n := by
        rw [hI'_sdiff, ← hcard]
        exact Finset.card_erase_lt_of_mem hy_sdiff
      have hih := ih _ hlt_card x I' hxI' rfl
      have hfilt_I' : I'.carrier.filter (fun a => ¬ a ≤ x ∧ ¬ x ≤ a) =
          I'.carrier \ (strictPredIdeal x).carrier := by
        ext a; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_strictPredIdeal_carrier]
        constructor
        · rintro ⟨haI', h1, _⟩; exact ⟨haI', fun hlt => h1 hlt.le⟩
        · rintro ⟨haI', hnlt⟩
          refine ⟨haI', fun hle => ?_, fun hle => hxI'.1 (I'.isLower haI' hle)⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hxI'.1 haI'
          · exact hnlt hlt
      rw [hfilt_I'] at hih
      have hstep := hdiff x y I' hxI' hyI' hxy
      have hins_eq : (I'.ins y hyI').ins x (addable_ins_of_ne hyI' hxI' hxy.symm) = I.ins x hx :=
        OrderIdeal.ext (by simp [hI_eq])
      rw [hins_eq, hI_eq] at hstep
      rw [hstep, hih, ← Finset.add_sum_erase _ _ hy_sdiff, ← hI'_sdiff]
      ring
    · have hI_eq : I = strictPredIdeal x := by
        apply OrderIdeal.ext
        refine Finset.Subset.antisymm (fun a ha => ?_) hpred_sub
        by_contra haP
        exact hdiff_emp ⟨a, Finset.mem_sdiff.mpr ⟨ha, haP⟩⟩
      have hemp : I.carrier \ (strictPredIdeal x).carrier = ∅ := by
        ext a; simp only [Finset.notMem_empty, iff_false]
        intro ha; exact hdiff_emp ⟨a, ha⟩
      rw [hemp, Finset.sum_empty, add_zero]
      subst hI_eq
      exact (hu_base x).symm

/-- Exact rational kernel identification: `range (Φ_add ℚ) = ker M_ℚ`. -/
private theorem phiAddLin_range_eq_ker_rat (idx : P ≃ Fin (Fintype.card P)) :
    LinearMap.range (phiAddLin idx ℚ) =
      LinearMap.ker (((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
  refine le_antisymm (phiAddLin_range_le_ker idx ℚ) ?_
  intro w hw
  have hdiam := (ker_mulVecLin_iff_diamond w).mp hw
  let σ : OrderIdeal P → OrderIdeal P → ℚ := fun I J =>
    if h : OrderIdeal.Covers I J then w ⟨(ofOrderIdeal I, ofOrderIdeal J), h⟩ else 0
  have hσ_ins : ∀ (I : OrderIdeal P) (x : P) (hx : I.addable x),
      σ I (I.ins x hx) = w (mkCoverEdge I x hx) := fun I x hx => by
    dsimp only [σ]
    rw [dif_pos (OrderIdeal.covers_ins I x hx)]
    rfl
  have hsq : ∀ (K : OrderIdeal P) {x y : P} (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
      σ K (K.ins x hx) + σ K (K.ins y hy) =
        σ (K.ins y hy) ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) +
        σ (K.ins x hx) ((K.ins x hx).ins y (addable_ins_of_ne hx hy hxy)) := by
    intro K x y hx hy hxy
    rw [hσ_ins, hσ_ins, hσ_ins, hσ_ins]
    have hd := hdiam K hx hy hxy
    linarith only [hd]
  let u : P → ℚ := fun x =>
    σ (strictPredIdeal x) ((strictPredIdeal x).ins x (strictPredIdeal_addable x))
  let r : P → P → ℚ := fun x y =>
    if h : ¬ x ≤ y ∧ ¬ y ≤ x then
      let K := strictPredIdeal x ⊔ strictPredIdeal y
      let hx : K.addable x := kxy_addable_x h.1 h.2
      let hy : K.addable y := kxy_addable_y h.1 h.2
      let hxy : x ≠ y := fun heq => h.1 (heq ▸ le_rfl)
      σ (K.ins y hy) ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) - σ K (K.ins x hx)
    else 0
  have hr_base : ∀ {x y : P} (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x) (hxy : x ≠ y),
      r x y =
        σ ((strictPredIdeal x ⊔ strictPredIdeal y).ins y (kxy_addable_y hnxy hnyx))
          (((strictPredIdeal x ⊔ strictPredIdeal y).ins y (kxy_addable_y hnxy hnyx)).ins x
            (addable_ins_of_ne (kxy_addable_y hnxy hnyx) (kxy_addable_x hnxy hnyx) hxy.symm)) -
        σ (strictPredIdeal x ⊔ strictPredIdeal y)
          ((strictPredIdeal x ⊔ strictPredIdeal y).ins x (kxy_addable_x hnxy hnyx)) := by
    intro x y hnxy hnyx hxy
    dsimp only [r]
    rw [dif_pos (And.intro hnxy hnyx)]
  have hr_skew : ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y + r y x = 0 := by
    intro x y hnxy hnyx
    have hxy : x ≠ y := fun h => hnxy (h ▸ le_rfl)
    let K := strictPredIdeal x ⊔ strictPredIdeal y
    have hxK := kxy_addable_x hnxy hnyx
    have hyK := kxy_addable_y hnxy hnyx
    have hKsym : strictPredIdeal y ⊔ strictPredIdeal x = K := sup_comm _ _
    have hrxy : r x y =
        σ (K.ins y hyK) ((K.ins y hyK).ins x (addable_ins_of_ne hyK hxK hxy.symm)) -
          σ K (K.ins x hxK) := hr_base hnxy hnyx hxy
    have hryx : r y x =
        σ (K.ins x hxK) ((K.ins x hxK).ins y (addable_ins_of_ne hxK hyK hxy)) -
          σ K (K.ins y hyK) := by
      rw [hr_base hnyx hnxy hxy.symm]
      congr 1
      · exact congrArg₂ σ (OrderIdeal.ext (by simp [K, sup_comm]))
          (OrderIdeal.ext (by simp [K, sup_comm]))
      · exact congrArg₂ σ hKsym (OrderIdeal.ext (by simp [K, sup_comm]))
    have hsqK := hsq K hxK hyK hxy
    rw [hrxy, hryx]
    linarith only [hsqK]
  let v : Statement.IncompPair P → ℚ := fun s =>
    let hex := incompPair_exists_ordered idx s
    r hex.choose hex.choose_spec.choose
  have hor_eq : ∀ a b : P, ¬ a ≤ b → ¬ b ≤ a → orientedRAdd idx v a b = r a b := by
    intro a b hnab hnba
    let s := mkIncompPair hnab hnba
    have hex := incompPair_exists_ordered idx s
    have hlt_xy : idx hex.choose < idx hex.choose_spec.choose := hex.choose_spec.choose_spec.2.2.1
    have hs_eq : ({a, b} : Finset P) = {hex.choose, hex.choose_spec.choose} :=
      hex.choose_spec.choose_spec.2.2.2
    have hne : idx a ≠ idx b := fun h => hnab ((idx.injective h) ▸ le_rfl)
    unfold orientedRAdd
    rw [dif_pos (And.intro hnab hnba)]
    rcases lt_or_gt_of_ne hne with hlt_ab | hgt_ab
    · rw [if_pos hlt_ab]
      obtain ⟨ha_eq, hb_eq⟩ := ordered_pair_unique idx hlt_ab hlt_xy hs_eq
      change r hex.choose hex.choose_spec.choose = r a b
      exact congrArg₂ r ha_eq.symm hb_eq.symm
    · rw [if_neg (not_lt.mpr (le_of_lt hgt_ab))]
      obtain ⟨hb_eq, ha_eq⟩ :=
        ordered_pair_unique idx hgt_ab hlt_xy ((Finset.pair_comm b a).trans hs_eq)
      change -r hex.choose hex.choose_spec.choose = r a b
      have hr_eq : r hex.choose hex.choose_spec.choose = r b a :=
        congrArg₂ r hb_eq.symm ha_eq.symm
      rw [hr_eq]
      linarith only [hr_skew a b hnab hnba]
  have hdiff : ∀ (x y : P) (K : OrderIdeal P) (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
      σ (K.ins y hy) ((K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm)) =
        r x y + σ K (K.ins x hx) := fun x y K hx hy hxy =>
    addSquareRule_diff_const hsq hr_base _ x y K hx hy hxy rfl
  refine ⟨(u, v), ?_⟩
  funext e
  have hcov : OrderIdeal.Covers (toOrderIdeal e.1.1) (toOrderIdeal e.1.2) := e.2
  obtain ⟨x, hx, hJ⟩ := OrderIdeal.covers_iff_exists_addable.mp hcov
  have he_eq : e = mkCoverEdge (toOrderIdeal e.1.1) x hx :=
    coverEdge_ext rfl hJ
  rw [he_eq, phiAddLin_apply_ins, ← hσ_ins,
    addSquareRule_sum_formula (fun _ => rfl) hdiff _ x (toOrderIdeal e.1.1) hx rfl]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  have hinc := (Finset.mem_filter.mp hy).2
  exact hor_eq x y hinc.2 hinc.1

/-! ### 4. Complex Torus `T = im(Φ_{ℂˣ})`, `G^2 ≤ T`, and Squaring Surjectivity -/

private def orientedRUnits (idx : P ≃ Fin (Fintype.card P))
    (v : Statement.IncompPair P → ℂˣ) (x y : P) : ℂˣ :=
  if h : ¬ x ≤ y ∧ ¬ y ≤ x then
    if idx x < idx y then v (mkIncompPair h.1 h.2) else (v (mkIncompPair h.1 h.2))⁻¹
  else 1

private theorem orientedRUnits_recip (idx : P ≃ Fin (Fintype.card P))
    (v : Statement.IncompPair P → ℂˣ) {x y : P} (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x) :
    orientedRUnits idx v x y * orientedRUnits idx v y x = 1 := by
  have hxy : x ≠ y := fun h => hnxy (h ▸ le_rfl)
  have hne : idx x ≠ idx y := fun h => hxy (idx.injective h)
  unfold orientedRUnits
  rw [dif_pos ⟨hnxy, hnyx⟩, dif_pos ⟨hnyx, hnxy⟩, mkIncompPair_comm hnxy hnyx]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [if_pos hlt, if_neg (not_lt.mpr (le_of_lt hlt)), mul_inv_cancel]
  · rw [if_neg (not_lt.mpr (le_of_lt hgt)), if_pos hgt, inv_mul_cancel]

private theorem orientedRUnits_one (idx : P ≃ Fin (Fintype.card P)) (x y : P) :
    orientedRUnits idx 1 x y = 1 := by
  unfold orientedRUnits
  split_ifs <;> simp

private theorem orientedRUnits_mul (idx : P ≃ Fin (Fintype.card P))
    (v₁ v₂ : Statement.IncompPair P → ℂˣ) (x y : P) :
    orientedRUnits idx (v₁ * v₂) x y =
      orientedRUnits idx v₁ x y * orientedRUnits idx v₂ x y := by
  unfold orientedRUnits
  split_ifs
  · rfl
  · exact _root_.mul_inv _ _
  · exact (mul_one 1).symm

private def phiUnitsHom (idx : P ≃ Fin (Fintype.card P)) :
    ((P → ℂˣ) × (Statement.IncompPair P → ℂˣ)) →* (Statement.CoverEdge P → ℂˣ) where
  toFun p e := Statement.squareRuleParamUnits p.1 (orientedRUnits idx p.2) e
  map_one' := by
    funext e
    simp [Statement.squareRuleParamUnits, orientedRUnits_one]
  map_mul' p₁ p₂ := by
    rcases p₁ with ⟨u₁, v₁⟩
    rcases p₂ with ⟨u₂, v₂⟩
    funext e
    change ∏ x ∈ e.1.2.1 \ e.1.1.1,
        ((u₁ x * u₂ x) *
          ∏ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRUnits idx (v₁ * v₂) x y) =
      (∏ x ∈ e.1.2.1 \ e.1.1.1,
        (u₁ x * ∏ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRUnits idx v₁ x y)) *
      (∏ x ∈ e.1.2.1 \ e.1.1.1,
        (u₂ x * ∏ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRUnits idx v₂ x y))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [orientedRUnits_mul, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

private theorem phiUnitsHom_apply_ins (idx : P ≃ Fin (Fintype.card P))
    (p : (P → ℂˣ) × (Statement.IncompPair P → ℂˣ)) (I : OrderIdeal P) (x : P) (hx : I.addable x) :
    phiUnitsHom idx p (mkCoverEdge I x hx) =
      p.1 x * ∏ y ∈ I.carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRUnits idx p.2 x y := by
  have hsdiff : (insert x I.carrier) \ I.carrier = {x} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hx.1⟩⟩
  change ∏ z ∈ (insert x I.carrier) \ I.carrier,
      (p.1 z * ∏ y ∈ I.carrier.filter (fun y => ¬ y ≤ z ∧ ¬ z ≤ y), orientedRUnits idx p.2 z y) = _
  rw [hsdiff, Finset.prod_singleton]

private theorem phiUnitsHom_injective (idx : P ≃ Fin (Fintype.card P)) :
    Function.Injective (phiUnitsHom idx) := by
  intro p₁ p₂ h
  apply Prod.ext
  · funext x
    have hx := strictPredIdeal_addable x
    have hev := congrFun h (mkCoverEdge (strictPredIdeal x) x hx)
    rw [phiUnitsHom_apply_ins, phiUnitsHom_apply_ins] at hev
    have hemp : (strictPredIdeal x).carrier.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y) = ∅ := by
      ext y
      simp only [Finset.mem_filter, mem_strictPredIdeal_carrier, Finset.notMem_empty, iff_false]
      rintro ⟨hlt, hnle, _⟩
      exact hnle hlt.le
    simpa [hemp] using hev
  · funext s
    obtain ⟨x, y, hnxy, hnyx, hlt, hs⟩ := incompPair_exists_ordered idx s
    have hseq : s = mkIncompPair hnxy hnyx := Subtype.ext hs
    have hxy : x ≠ y := fun heq => hnxy (heq ▸ le_rfl)
    let K := strictPredIdeal x ⊔ strictPredIdeal y
    have hxK : K.addable x := kxy_addable_x hnxy hnyx
    have hyK : K.addable y := kxy_addable_y hnxy hnyx
    have hstep := congrFun h (mkCoverEdge (K.ins y hyK) x (addable_ins_of_ne hyK hxK hxy.symm))
    have hbase := congrFun h (mkCoverEdge K x hxK)
    rw [phiUnitsHom_apply_ins, phiUnitsHom_apply_ins] at hstep hbase
    have hfilt := filter_incomp_insert hxK hyK hxy
    have hy_not : y ∉ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z) := fun hm =>
      hyK.1 (Finset.mem_filter.mp hm).1
    rw [hfilt, Finset.prod_insert hy_not, Finset.prod_insert hy_not] at hstep
    have hstep' :
        orientedRUnits idx p₁.2 x y *
          (p₁.1 x * ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z),
            orientedRUnits idx p₁.2 x z) =
        orientedRUnits idx p₂.2 x y *
          (p₂.1 x * ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z),
            orientedRUnits idx p₂.2 x z) := by
      calc
        orientedRUnits idx p₁.2 x y *
            (p₁.1 x * ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z),
              orientedRUnits idx p₁.2 x z)
          = p₁.1 x * (orientedRUnits idx p₁.2 x y *
              ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z),
                orientedRUnits idx p₁.2 x z) := mul_left_comm _ _ _
        _ = p₂.1 x * (orientedRUnits idx p₂.2 x y *
              ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z),
                orientedRUnits idx p₂.2 x z) := hstep
        _ = orientedRUnits idx p₂.2 x y *
            (p₂.1 x * ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z),
              orientedRUnits idx p₂.2 x z) := (mul_left_comm _ _ _).symm
    rw [← hbase] at hstep'
    have hor := mul_right_cancel hstep'
    unfold orientedRUnits at hor
    rw [dif_pos ⟨hnxy, hnyx⟩, dif_pos ⟨hnxy, hnyx⟩, if_pos hlt, if_pos hlt, ← hseq] at hor
    exact hor

private theorem mem_torus_iff (idx : P ≃ Fin (Fintype.card P))
    (π : Statement.CoverEdge P → ℂˣ) :
    π ∈ (phiUnitsHom idx).range ↔ Statement.InSquareRuleTorus P π := by
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩
    exact ⟨u, orientedRUnits idx v, fun x y hnxy hnyx => orientedRUnits_recip idx v hnxy hnyx,
      fun _ => rfl⟩
  · rintro ⟨f, r, hr, hπ⟩
    let v : Statement.IncompPair P → ℂˣ := fun s =>
      let hex := incompPair_exists_ordered idx s
      r hex.choose hex.choose_spec.choose
    have hor_eq : ∀ a b : P, ¬ a ≤ b → ¬ b ≤ a → orientedRUnits idx v a b = r a b := by
      intro a b hnab hnba
      let s := mkIncompPair hnab hnba
      have hex := incompPair_exists_ordered idx s
      have hlt_xy : idx hex.choose < idx hex.choose_spec.choose :=
        hex.choose_spec.choose_spec.2.2.1
      have hs_eq : ({a, b} : Finset P) = {hex.choose, hex.choose_spec.choose} :=
        hex.choose_spec.choose_spec.2.2.2
      have hne : idx a ≠ idx b := fun h => hnab ((idx.injective h) ▸ le_rfl)
      unfold orientedRUnits
      rw [dif_pos ⟨hnab, hnba⟩]
      rcases lt_or_gt_of_ne hne with hlt_ab | hgt_ab
      · rw [if_pos hlt_ab]
        obtain ⟨ha_eq, hb_eq⟩ := ordered_pair_unique idx hlt_ab hlt_xy hs_eq
        change r hex.choose hex.choose_spec.choose = r a b
        exact congrArg₂ r ha_eq.symm hb_eq.symm
      · rw [if_neg (not_lt.mpr (le_of_lt hgt_ab))]
        obtain ⟨hb_eq, ha_eq⟩ :=
          ordered_pair_unique idx hgt_ab hlt_xy ((Finset.pair_comm b a).trans hs_eq)
        change (r hex.choose hex.choose_spec.choose)⁻¹ = r a b
        have hr_eq : r hex.choose hex.choose_spec.choose = r b a :=
          congrArg₂ r hb_eq.symm ha_eq.symm
        rw [hr_eq]
        exact (_root_.mul_eq_one_iff_eq_inv'.mp (hr b a hnba hnab)).symm
    refine ⟨(f, v), ?_⟩
    funext e
    rw [hπ e]
    change Statement.squareRuleParamUnits f (orientedRUnits idx v) e =
      Statement.squareRuleParamUnits f r e
    unfold Statement.squareRuleParamUnits
    refine Finset.prod_congr rfl fun x _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    have hinc := (Finset.mem_filter.mp hy).2
    exact hor_eq x y hinc.2 hinc.1

private theorem torus_le_group (idx : P ≃ Fin (Fintype.card P)) :
    (phiUnitsHom idx).range ≤ Statement.squareRuleGroup P := by
  rintro _ ⟨p, rfl⟩ d e₁ e₂ e₃ e₄ h1a h1b h2a h2b h3a h3b h4a h4b
  let K := toOrderIdeal d.1.1
  let x := d.1.2.1
  let y := d.1.2.2
  have hx : K.addable x := (isAddable_iff_addable d.1.1 x).mp d.2.1
  have hy : K.addable y := (isAddable_iff_addable d.1.1 y).mp d.2.2.1
  have hxy : x ≠ y := d.2.2.2
  have hnxy : ¬ x ≤ y := fun h => hx.1 (hy.2 x (lt_of_le_of_ne h hxy))
  have hnyx : ¬ y ≤ x := fun h => hy.1 (hx.2 y (lt_of_le_of_ne h hxy.symm))
  have he1 : e₁ = mkCoverEdge K x hx := coverEdge_ext h1a h1b
  have he2 : e₂ = mkCoverEdge K y hy := coverEdge_ext h2a h2b
  have he3 : e₃ = mkCoverEdge (K.ins x hx) y (addable_ins_of_ne hx hy hxy) :=
    coverEdge_ext h3a (h3b.trans (Finset.insert_comm x y K.carrier))
  have he4 : e₄ = mkCoverEdge (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm) :=
    coverEdge_ext h4a h4b
  rw [he1, he2, he3, he4, phiUnitsHom_apply_ins, phiUnitsHom_apply_ins,
    phiUnitsHom_apply_ins, phiUnitsHom_apply_ins]
  have hfx := filter_incomp_insert hx hy hxy
  have hfy := filter_incomp_insert hy hx hxy.symm
  have hy_not : y ∉ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z) := fun hm =>
    hy.1 (Finset.mem_filter.mp hm).1
  have hx_not : x ∉ K.carrier.filter (fun z => ¬ z ≤ y ∧ ¬ y ≤ z) := fun hm =>
    hx.1 (Finset.mem_filter.mp hm).1
  rw [hfx, hfy, Finset.prod_insert hy_not, Finset.prod_insert hx_not]
  have hrecip := orientedRUnits_recip idx p.2 hnxy hnyx
  set A := p.1 x * ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z), orientedRUnits idx p.2 x z
  set B := p.1 y * ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ y ∧ ¬ y ≤ z), orientedRUnits idx p.2 y z
  have hR1 : p.1 y * (orientedRUnits idx p.2 y x *
      ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ y ∧ ¬ y ≤ z), orientedRUnits idx p.2 y z) =
      orientedRUnits idx p.2 y x * B := (mul_left_comm _ _ _).symm
  have hR2 : p.1 x * (orientedRUnits idx p.2 x y *
      ∏ z ∈ K.carrier.filter (fun z => ¬ z ≤ x ∧ ¬ x ≤ z), orientedRUnits idx p.2 x z) =
      orientedRUnits idx p.2 x y * A := (mul_left_comm _ _ _).symm
  rw [hR1, hR2]
  calc
    A * B = 1 * (A * B) := (one_mul _).symm
    _ = (orientedRUnits idx p.2 y x * orientedRUnits idx p.2 x y) * (A * B) := by
          rw [mul_comm (orientedRUnits idx p.2 y x), hrecip]
    _ = (orientedRUnits idx p.2 y x * B) * (orientedRUnits idx p.2 x y * A) := by
          rw [mul_comm A B]
          exact (mul_mul_mul_comm _ _ _ _).symm

private theorem complex_units_exists_sq (z : ℂˣ) : ∃ w : ℂˣ, w ^ 2 = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (by norm_num : 0 < 2)
  have hwnz : w ≠ 0 := fun h0 => z.ne_zero (by rw [← hw, h0]; norm_num)
  refine ⟨Units.mk0 w hwnz, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, hw]

private theorem torus_sq_surjective (idx : P ≃ Fin (Fintype.card P))
    (τ : (phiUnitsHom idx).range) :
    ∃ τ' : (phiUnitsHom idx).range, τ' ^ 2 = τ := by
  obtain ⟨⟨u, v⟩, huv⟩ := τ.2
  let u' : P → ℂˣ := fun x => (complex_units_exists_sq (u x)).choose
  let v' : Statement.IncompPair P → ℂˣ := fun s => (complex_units_exists_sq (v s)).choose
  have hu' : u' ^ 2 = u := funext fun x => (complex_units_exists_sq (u x)).choose_spec
  have hv' : v' ^ 2 = v := funext fun s => (complex_units_exists_sq (v s)).choose_spec
  refine ⟨⟨phiUnitsHom idx (u', v'), ⟨(u', v'), rfl⟩⟩, Subtype.ext ?_⟩
  change (phiUnitsHom idx (u', v')) ^ 2 = τ.1
  rw [← map_pow]
  have hp : ((u', v') : (P → ℂˣ) × (Statement.IncompPair P → ℂˣ)) ^ 2 = (u, v) :=
    Prod.ext hu' hv'
  rw [hp, huv]

/-- Universal exponent-2 inclusion `G^2 ≤ T` over `ℂˣ` deduced from `squareRule_sq_factors`. -/
private theorem squareRuleGroup_sq_mem_torus (idx : P ≃ Fin (Fintype.card P))
    {g : Statement.CoverEdge P → ℂˣ} (hg : g ∈ Statement.squareRuleGroup P) :
    g ^ 2 ∈ (phiUnitsHom idx).range := by
  let π : OrderIdeal P → OrderIdeal P → ℂ := fun I J =>
    if h : OrderIdeal.Covers I J then (g ⟨(ofOrderIdeal I, ofOrderIdeal J), h⟩ : ℂ) else 0
  have hπ_ins : ∀ (I : OrderIdeal P) (x : P) (hx : I.addable x),
      π I (I.ins x hx) = (g (mkCoverEdge I x hx) : ℂ) := fun I x hx => by
    dsimp only [π]
    rw [dif_pos (OrderIdeal.covers_ins I x hx)]
    rfl
  have hsq : IdealSquareRule π := by
    intro K x y hx hy hxy
    have hcomm : (K.ins x hx).ins y (addable_ins_of_ne hx hy hxy) =
        (K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm) := ins_comm_ideal hx hy hxy
    rw [hπ_ins, hπ_ins, hπ_ins, hcomm, hπ_ins]
    have hmul := hg (mkDiamond K hx hy hxy)
      (mkCoverEdge K x hx)
      (mkCoverEdge K y hy)
      (mkCoverEdge (K.ins x hx) y (addable_ins_of_ne hx hy hxy))
      (mkCoverEdge (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm))
      rfl rfl rfl rfl rfl (Finset.insert_comm y x K.carrier) rfl rfl
    have hval := congrArg Units.val hmul
    simp only [Units.val_mul] at hval
    rw [hval, mul_comm]
  have hnz : ∀ I J : OrderIdeal P, OrderIdeal.Covers I J → π I J ≠ 0 := by
    intro I J hcov
    dsimp only [π]
    rw [dif_pos hcov]
    exact Units.ne_zero _
  obtain ⟨f, r, hf, hr, hfac⟩ := DominoLefschetz.squareRule_sq_factors (P := P) (R := ℂ) hsq hnz
  let fU : P → ℂˣ := fun x => Units.mk0 (f x) (hf x)
  let rU : P → P → ℂˣ := fun x y =>
    if h : ¬ x ≤ y ∧ ¬ y ≤ x then Units.mk0 (r x y) (hr x y h.1 h.2).1 else 1
  rw [mem_torus_iff]
  refine ⟨fU, rU, ?_, ?_⟩
  · intro x y hnxy hnyx
    apply Units.ext
    rw [Units.val_mul, Units.val_one]
    dsimp only [rU]
    rw [dif_pos (And.intro hnxy hnyx), dif_pos (And.intro hnyx hnxy),
      Units.val_mk0, Units.val_mk0]
    exact (hr x y hnxy hnyx).2
  · intro e
    apply Units.ext
    have hcov : OrderIdeal.Covers (toOrderIdeal e.1.1) (toOrderIdeal e.1.2) := e.2
    have h1 := hfac (toOrderIdeal e.1.1) (toOrderIdeal e.1.2) hcov
    have hπe : π (toOrderIdeal e.1.1) (toOrderIdeal e.1.2) = (g e : ℂ) := by
      dsimp only [π]
      rw [dif_pos hcov]
      rfl
    rw [hπe] at h1
    change ((g e) ^ 2 : ℂˣ).val = (Statement.squareRuleParamUnits fU rU e : ℂ)
    rw [Units.val_pow_eq_pow_val, h1]
    unfold idealPhi Statement.squareRuleParamUnits
    rw [if_pos hcov, Units.coe_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Units.val_mul, Units.coe_prod]
    dsimp only [fU]
    rw [Units.val_mk0]
    congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    have hinc := (Finset.mem_filter.mp hy).2
    dsimp only [rU]
    rw [dif_pos (And.intro hinc.2 hinc.1), Units.val_mk0]

/-- Public torus-membership form of `G^2 ≤ T` over `ℂˣ`. -/
theorem squareRuleGroup_sq_in_torus {g : Statement.CoverEdge P → ℂˣ}
    (hg : g ∈ Statement.squareRuleGroup P) :
    Statement.InSquareRuleTorus P (g ^ 2) :=
  (mem_torus_iff (Fintype.equivFin P) (g ^ 2)).mp
    (squareRuleGroup_sq_mem_torus (Fintype.equivFin P) hg)

/-! ### 5. Sign-Bit Identification (`ZMod 2 ↔ {±1}`) and Direct-Product Splitting -/

private def signOfBit (b : ZMod 2) : ℂˣ :=
  if b = 0 then 1 else -1

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private theorem signOfBit_zero : signOfBit 0 = 1 := rfl

private theorem signOfBit_add (a b : ZMod 2) :
    signOfBit (a + b) = signOfBit a * signOfBit b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    apply Units.ext <;> simp [signOfBit, h11, h10]

private theorem signOfBit_sq (a : ZMod 2) : (signOfBit a) ^ 2 = 1 := by
  rw [pow_two, ← signOfBit_add]
  have h2 : a + a = 0 := by revert a; decide
  rw [h2, signOfBit_zero]

private theorem signOfBit_neg (a : ZMod 2) : (signOfBit a)⁻¹ = signOfBit (-a) := by
  have hneg : -a = a := by revert a; decide
  rw [hneg]
  have hmul : signOfBit a * signOfBit a = 1 := by
    rw [← pow_two]
    exact signOfBit_sq a
  exact (_root_.eq_inv_of_mul_eq_one_right hmul).symm

private theorem signOfBit_injective : Function.Injective signOfBit := by
  intro a b h
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · exfalso
    have hv : (1 : ℂ) = -1 := by simpa [signOfBit, h10] using congrArg Units.val h
    exact absurd hv (by norm_num)
  · exfalso
    have hv : (-1 : ℂ) = 1 := by simpa [signOfBit, h10] using congrArg Units.val h
    exact absurd hv (by norm_num)
  · rfl

private theorem exists_signOfBit_of_sq_eq_one {u : ℂˣ} (hu : u ^ 2 = 1) :
    ∃ b : ZMod 2, signOfBit b = u := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hval : (u : ℂ) ^ 2 = 1 := by
    have hv := congrArg Units.val hu
    simpa [Units.val_pow_eq_pow_val] using hv
  have hfac : ((u : ℂ) - 1) * ((u : ℂ) + 1) = 0 := by linear_combination hval
  rcases mul_eq_zero.mp hfac with h1 | h2
  · refine ⟨0, Units.ext ?_⟩
    simp [signOfBit, sub_eq_zero.mp h1]
  · refine ⟨1, Units.ext ?_⟩
    simp only [signOfBit, h10, ↓reduceIte, Units.val_neg, Units.val_one]
    exact (eq_neg_of_add_eq_zero_left h2).symm

private theorem signOfBit_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod 2) :
    signOfBit (∑ i ∈ s, f i) = ∏ i ∈ s, signOfBit (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [signOfBit_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, signOfBit_add, ih]

private def signVec (b : Statement.CoverEdge P → ZMod 2) : Statement.CoverEdge P → ℂˣ :=
  fun e => signOfBit (b e)

private theorem signVec_zero : signVec (P := P) 0 = 1 :=
  funext fun _ => signOfBit_zero

private theorem signVec_add (a b : Statement.CoverEdge P → ZMod 2) :
    signVec (a + b) = signVec a * signVec b :=
  funext fun e => signOfBit_add (a e) (b e)

private theorem signVec_injective : Function.Injective (signVec (P := P)) := fun _ _ h =>
  funext fun e => signOfBit_injective (congrFun h e)

private theorem signVec_sq (b : Statement.CoverEdge P → ZMod 2) : (signVec b) ^ 2 = 1 :=
  funext fun e => signOfBit_sq (b e)

private theorem signVec_mem_group_iff (b : Statement.CoverEdge P → ZMod 2) :
    signVec b ∈ Statement.squareRuleGroup P ↔
      b ∈ LinearMap.ker (((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) := by
  rw [ker_mulVecLin_iff_diamond]
  constructor
  · intro hg K x y hx hy hxy
    have hmul := hg (mkDiamond K hx hy hxy)
      (mkCoverEdge K x hx)
      (mkCoverEdge K y hy)
      (mkCoverEdge (K.ins x hx) y (addable_ins_of_ne hx hy hxy))
      (mkCoverEdge (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm))
      rfl rfl rfl rfl rfl (Finset.insert_comm y x K.carrier) rfl rfl
    change signOfBit _ * signOfBit _ = signOfBit _ * signOfBit _ at hmul
    rw [← signOfBit_add, ← signOfBit_add] at hmul
    exact signOfBit_injective hmul
  · intro hdiam d e₁ e₂ e₃ e₄ h1a h1b h2a h2b h3a h3b h4a h4b
    let K := toOrderIdeal d.1.1
    let x := d.1.2.1
    let y := d.1.2.2
    have hx : K.addable x := (isAddable_iff_addable d.1.1 x).mp d.2.1
    have hy : K.addable y := (isAddable_iff_addable d.1.1 y).mp d.2.2.1
    have hxy : x ≠ y := d.2.2.2
    have he1 : e₁ = mkCoverEdge K x hx := coverEdge_ext h1a h1b
    have he2 : e₂ = mkCoverEdge K y hy := coverEdge_ext h2a h2b
    have he3 : e₃ = mkCoverEdge (K.ins x hx) y (addable_ins_of_ne hx hy hxy) :=
      coverEdge_ext h3a (h3b.trans (Finset.insert_comm x y K.carrier))
    have he4 : e₄ = mkCoverEdge (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm) :=
      coverEdge_ext h4a h4b
    rw [he1, he2, he3, he4]
    change signOfBit _ * signOfBit _ = signOfBit _ * signOfBit _
    rw [← signOfBit_add, ← signOfBit_add, hdiam K hx hy hxy]

private theorem signVec_phiAdd (idx : P ≃ Fin (Fintype.card P))
    (u : P → ZMod 2) (v : Statement.IncompPair P → ZMod 2) :
    signVec (phiAddLin idx (ZMod 2) (u, v)) =
      phiUnitsHom idx (fun x => signOfBit (u x), fun s => signOfBit (v s)) := by
  funext e
  change signOfBit (∑ x ∈ e.1.2.1 \ e.1.1.1,
      (u x + ∑ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), orientedRAdd idx v x y)) =
    ∏ x ∈ e.1.2.1 \ e.1.1.1,
      (signOfBit (u x) * ∏ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y),
        orientedRUnits idx (fun s => signOfBit (v s)) x y)
  rw [signOfBit_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [signOfBit_add, signOfBit_sum]
  congr 1
  refine Finset.prod_congr rfl fun y _ => ?_
  unfold orientedRAdd orientedRUnits
  split_ifs
  · rfl
  · exact (signOfBit_neg _).symm
  · exact signOfBit_zero

private theorem signVec_mem_torus_iff (idx : P ≃ Fin (Fintype.card P))
    (b : Statement.CoverEdge P → ZMod 2) :
    signVec b ∈ (phiUnitsHom idx).range ↔ b ∈ LinearMap.range (phiAddLin idx (ZMod 2)) := by
  constructor
  · rintro ⟨⟨u, v⟩, huv⟩
    have hsq : phiUnitsHom idx (u ^ 2, v ^ 2) = phiUnitsHom idx 1 := by
      have hp : ((u, v) : (P → ℂˣ) × (Statement.IncompPair P → ℂˣ)) ^ 2 = (u ^ 2, v ^ 2) := rfl
      rw [← hp, map_pow, huv, signVec_sq, map_one]
    have h1 := phiUnitsHom_injective idx hsq
    have hu2 : ∀ x : P, (u x) ^ 2 = 1 := fun x => congrFun (congrArg Prod.fst h1) x
    have hv2 : ∀ s : Statement.IncompPair P, (v s) ^ 2 = 1 := fun s =>
      congrFun (congrArg Prod.snd h1) s
    let ub : P → ZMod 2 := fun x => (exists_signOfBit_of_sq_eq_one (hu2 x)).choose
    let vb : Statement.IncompPair P → ZMod 2 := fun s =>
      (exists_signOfBit_of_sq_eq_one (hv2 s)).choose
    have hub : (fun x => signOfBit (ub x)) = u :=
      funext fun x => (exists_signOfBit_of_sq_eq_one (hu2 x)).choose_spec
    have hvb : (fun s => signOfBit (vb s)) = v :=
      funext fun s => (exists_signOfBit_of_sq_eq_one (hv2 s)).choose_spec
    refine ⟨(ub, vb), signVec_injective ?_⟩
    rw [signVec_phiAdd, hub, hvb, huv]
  · rintro ⟨⟨u, v⟩, rfl⟩
    exact ⟨(fun x => signOfBit (u x), fun s => signOfBit (v s)), (signVec_phiAdd idx u v).symm⟩

/-- **Proposition 7(1) Elementary Complex Group Decomposition (`squareRule_complex_group_decomp_proof`):**
For every finite poset `P`, with `d = |P| + |Inc(P)|` and incidence matrix `M = squareRuleMatrix P`:
1. `d + rk_ℚ(M) = |E|` (`d = |E| - rk_ℚ(M)`),
2. `t + rk_{𝔽₂}(M) = rk_ℚ(M)` and `d + t = dim_{𝔽₂} ker(M mod 2)`,
3. `T = im(Φ_{ℂˣ}) ≤ G` is a subgroup with `(ℂˣ)^d ≃* T`, and
4. `G ≃* T × (ℤ/2ℤ)^t ≃* (ℂˣ)^d × (ℤ/2ℤ)^t`. -/
theorem squareRule_complex_group_decomp_proof :
    ∃ (t : ℕ) (T : Subgroup (Statement.CoverEdge P → ℂˣ)),
      (Fintype.card P + Fintype.card (Statement.IncompPair P)) +
          Module.finrank ℚ
            (LinearMap.range ((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ℚ)).mulVecLin) =
        Fintype.card (Statement.CoverEdge P) ∧
      t + Module.finrank (ZMod 2)
            (LinearMap.range ((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) =
          Module.finrank ℚ
            (LinearMap.range ((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ℚ)).mulVecLin) ∧
      (Fintype.card P + Fintype.card (Statement.IncompPair P)) + t =
        Module.finrank (ZMod 2)
          (LinearMap.ker ((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) ∧
      (∀ π : Statement.CoverEdge P → ℂˣ, π ∈ T ↔ Statement.InSquareRuleTorus P π) ∧
      T ≤ Statement.squareRuleGroup P ∧
      Nonempty ((Fin (Fintype.card P + Fintype.card (Statement.IncompPair P)) → ℂˣ) ≃* T) ∧
      Nonempty (Statement.squareRuleGroup P ≃* T × (Fin t → Multiplicative (ZMod 2))) ∧
      Nonempty
        (Statement.squareRuleGroup P ≃*
          (Fin (Fintype.card P + Fintype.card (Statement.IncompPair P)) → ℂˣ) ×
            (Fin t → Multiplicative (ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let idx : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let d : ℕ := Fintype.card P + Fintype.card (Statement.IncompPair P)
  let M_Q := (Statement.squareRuleMatrix P).map (Int.cast : ℤ → ℚ)
  let M_F2 := (Statement.squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)
  -- Step 1: Rational rank-nullity gives `d + rk_ℚ(M) = |E|`
  have hkerQ_dim : Module.finrank ℚ (LinearMap.ker M_Q.mulVecLin) = d := by
    rw [← phiAddLin_range_eq_ker_rat idx,
      LinearMap.finrank_range_of_inj (phiAddLin_injective idx ℚ),
      Module.finrank_prod, Module.finrank_pi ℚ, Module.finrank_pi ℚ]
  have hrkQ_eq : d + Module.finrank ℚ (LinearMap.range M_Q.mulVecLin) =
      Fintype.card (Statement.CoverEdge P) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M_Q.mulVecLin
    rw [hkerQ_dim, Module.finrank_pi ℚ] at hrn
    omega
  -- Step 2: `𝔽₂` linear complement `W₀ ⊕ C = V = ker(M mod 2)` with `dim W₀ = d`
  let V : Submodule (ZMod 2) (Statement.CoverEdge P → ZMod 2) := LinearMap.ker M_F2.mulVecLin
  let W : Submodule (ZMod 2) (Statement.CoverEdge P → ZMod 2) :=
    LinearMap.range (phiAddLin idx (ZMod 2))
  have hWV : W ≤ V := phiAddLin_range_le_ker idx (ZMod 2)
  let W₀ : Submodule (ZMod 2) V := W.comap V.subtype
  have hW_dim : Module.finrank (ZMod 2) W = d := by
    rw [LinearMap.finrank_range_of_inj (phiAddLin_injective idx (ZMod 2)),
      Module.finrank_prod, Module.finrank_pi (ZMod 2), Module.finrank_pi (ZMod 2)]
  have hW₀_dim : Module.finrank (ZMod 2) W₀ = d := by
    rw [← Submodule.finrank_map_subtype_eq V W₀, Submodule.map_comap_subtype,
      inf_eq_right.mpr hWV, hW_dim]
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl W₀
  let t : ℕ := Module.finrank (ZMod 2) C
  have hdt_eq : d + t = Module.finrank (ZMod 2) V := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hW₀_dim] at hadd
    exact hadd
  have htr_eq : t + Module.finrank (ZMod 2) (LinearMap.range M_F2.mulVecLin) =
      Module.finrank ℚ (LinearMap.range M_Q.mulVecLin) := by
    have hrn2 := LinearMap.finrank_range_add_finrank_ker M_F2.mulVecLin
    rw [Module.finrank_pi (ZMod 2)] at hrn2
    change Module.finrank (ZMod 2) (LinearMap.range M_F2.mulVecLin) +
      Module.finrank (ZMod 2) V = Fintype.card (Statement.CoverEdge P) at hrn2
    omega
  -- Step 3: Torus `T = (phiUnitsHom idx).range` and isomorphism `(Fin d → ℂˣ) ≃* T`
  let T : Subgroup (Statement.CoverEdge P → ℂˣ) := (phiUnitsHom idx).range
  have hTG : T ≤ Statement.squareRuleGroup P := torus_le_group idx
  let eIdx : P ⊕ Statement.IncompPair P ≃ Fin d :=
    Fintype.equivFinOfCardEq (Fintype.card_sum (α := P) (β := Statement.IncompPair P))
  let eDom : (Fin d → ℂˣ) ≃* ((P → ℂˣ) × (Statement.IncompPair P → ℂˣ)) :=
    { toFun := fun f => (fun x => f (eIdx (Sum.inl x)), fun s => f (eIdx (Sum.inr s)))
      invFun := fun p i => match eIdx.symm i with
        | Sum.inl x => p.1 x
        | Sum.inr s => p.2 s
      left_inv := fun f => by
        funext i
        dsimp only
        cases h : eIdx.symm i with
        | inl x => exact congrArg f (by rw [← h, eIdx.apply_symm_apply])
        | inr s => exact congrArg f (by rw [← h, eIdx.apply_symm_apply])
      right_inv := fun p => by
        apply Prod.ext <;> funext _ <;> dsimp only <;> rw [eIdx.symm_apply_apply]
      map_mul' := fun _ _ => rfl }
  have hPhi_bij : Function.Bijective (phiUnitsHom idx).rangeRestrict := by
    refine ⟨fun p₁ p₂ h => phiUnitsHom_injective idx (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
    rcases hy with ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  let eT : (Fin d → ℂˣ) ≃* T := eDom.trans (MulEquiv.ofBijective _ hPhi_bij)
  -- Step 4: Splitting isomorphism `Θ : T × (Fin t → Multiplicative (ZMod 2)) ≃* G`
  let B := Module.Basis.ofVectorSpace (ZMod 2) ↥C
  have : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) ↥C) := Fintype.ofFinite _
  have hBcard : Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod 2) ↥C) = t :=
    (Module.finrank_eq_card_basis B).symm
  let eC : (Fin t → ZMod 2) ≃ₗ[ZMod 2] C :=
    (B.reindex (Fintype.equivFinOfCardEq hBcard)).equivFun.symm
  let cVec : (Fin t → Multiplicative (ZMod 2)) → V := fun c =>
    C.subtype (eC (fun i => Multiplicative.toAdd (c i)))
  have hcVec_one : cVec 1 = 0 := by
    dsimp only [cVec]
    have hz : (fun i : Fin t => Multiplicative.toAdd ((1 : Fin t → Multiplicative (ZMod 2)) i)) = 0 :=
      funext fun _ => rfl
    rw [hz, map_zero, map_zero]
  have hcVec_mul : ∀ c₁ c₂ : Fin t → Multiplicative (ZMod 2),
      cVec (c₁ * c₂) = cVec c₁ + cVec c₂ := by
    intro c₁ c₂
    dsimp only [cVec]
    have hadd : (fun i : Fin t => Multiplicative.toAdd ((c₁ * c₂) i)) =
        (fun i : Fin t => Multiplicative.toAdd (c₁ i)) +
          (fun i : Fin t => Multiplicative.toAdd (c₂ i)) := funext fun _ => rfl
    rw [hadd, map_add, map_add]
  let Θ : (T × (Fin t → Multiplicative (ZMod 2))) →* Statement.squareRuleGroup P :=
    { toFun := fun p =>
        ⟨p.1.1 * signVec (cVec p.2).1,
         (Statement.squareRuleGroup P).mul_mem (hTG p.1.2)
           ((signVec_mem_group_iff _).mpr (cVec p.2).2)⟩
      map_one' := by
        apply Subtype.ext
        change (1 : Statement.CoverEdge P → ℂˣ) * signVec (cVec 1).1 = 1
        rw [hcVec_one]
        change (1 : Statement.CoverEdge P → ℂˣ) * signVec 0 = 1
        rw [signVec_zero, mul_one]
      map_mul' := fun p₁ p₂ => by
        apply Subtype.ext
        change (p₁.1.1 * p₂.1.1) * signVec (cVec (p₁.2 * p₂.2)).1 =
          (p₁.1.1 * signVec (cVec p₁.2).1) * (p₂.1.1 * signVec (cVec p₂.2).1)
        rw [hcVec_mul, Submodule.coe_add, signVec_add]
        exact mul_mul_mul_comm _ _ _ _ }
  have hΘ_inj : Function.Injective Θ := by
    have hker : ∀ p : T × (Fin t → Multiplicative (ZMod 2)), Θ p = 1 → p = 1 := by
      intro p hp
      have hval : p.1.1 * signVec (cVec p.2).1 = 1 := congrArg Subtype.val hp
      have hmemT : signVec (cVec p.2).1 ∈ T := by
        rw [_root_.eq_inv_of_mul_eq_one_right hval]
        exact T.inv_mem p.1.2
      have hmemW0 : cVec p.2 ∈ W₀ := (signVec_mem_torus_iff idx _).mp hmemT
      have hmemC : cVec p.2 ∈ C := (eC _).2
      have hc0 : cVec p.2 = 0 := Submodule.disjoint_def.mp hcompl.disjoint _ hmemW0 hmemC
      have heC0 : eC (fun i => Multiplicative.toAdd (p.2 i)) = 0 := Subtype.ext hc0
      have hp2 : p.2 = 1 := by
        funext i
        have hzero : (fun j : Fin t => Multiplicative.toAdd (p.2 j)) = 0 :=
          eC.injective (heC0.trans (map_zero eC).symm)
        exact Multiplicative.toAdd.injective (congrFun hzero i)
      have hp1 : p.1 = 1 := by
        apply Subtype.ext
        rw [hp2, hcVec_one] at hval
        change p.1.1 * signVec 0 = 1 at hval
        rw [signVec_zero, mul_one] at hval
        exact hval
      exact Prod.ext hp1 hp2
    intro p₁ p₂ h
    have h1 : Θ (p₁ * p₂⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    exact _root_.mul_inv_eq_one.mp (hker (p₁ * p₂⁻¹) h1)
  have hΘ_surj : Function.Surjective Θ := by
    intro g
    have hg2 : g.1 ^ 2 ∈ T := squareRuleGroup_sq_mem_torus idx g.2
    obtain ⟨τ₁, hτ₁⟩ := torus_sq_surjective idx ⟨g.1 ^ 2, hg2⟩
    have hτ₁_sq : τ₁.1 ^ 2 = g.1 ^ 2 := congrArg Subtype.val hτ₁
    let ε : Statement.CoverEdge P → ℂˣ := τ₁.1⁻¹ * g.1
    have hεG : ε ∈ Statement.squareRuleGroup P :=
      (Statement.squareRuleGroup P).mul_mem
        ((Statement.squareRuleGroup P).inv_mem (hTG τ₁.2)) g.2
    have hε2 : ε ^ 2 = 1 := by
      dsimp only [ε]
      rw [mul_pow, inv_pow, hτ₁_sq, inv_mul_cancel]
    let b : Statement.CoverEdge P → ZMod 2 := fun e =>
      (exists_signOfBit_of_sq_eq_one (congrFun hε2 e)).choose
    have hb_eq : signVec b = ε :=
      funext fun e => (exists_signOfBit_of_sq_eq_one (congrFun hε2 e)).choose_spec
    have hbV : b ∈ V := (signVec_mem_group_iff b).mp (hb_eq.symm ▸ hεG)
    have htop : (⟨b, hbV⟩ : V) ∈ W₀ ⊔ C := by
      rw [hcompl.codisjoint.eq_top]
      trivial
    obtain ⟨w, hw, c', hc', hwc⟩ := Submodule.mem_sup.mp htop
    have hwT : signVec w.1 ∈ T := (signVec_mem_torus_iff idx w.1).mpr hw
    let τ₂ : T := ⟨signVec w.1, hwT⟩
    let c : Fin t → Multiplicative (ZMod 2) := fun i =>
      Multiplicative.ofAdd (eC.symm ⟨c', hc'⟩ i)
    have hc_eq : cVec c = c' := by
      dsimp only [cVec, c]
      have hfn : (fun i : Fin t =>
          Multiplicative.toAdd (Multiplicative.ofAdd (eC.symm ⟨c', hc'⟩ i))) =
          eC.symm ⟨c', hc'⟩ := funext fun _ => rfl
      rw [hfn, eC.apply_symm_apply]
      rfl
    refine ⟨(τ₁ * τ₂, c), Subtype.ext ?_⟩
    change (τ₁.1 * signVec w.1) * signVec (cVec c).1 = g.1
    rw [hc_eq, mul_assoc, ← signVec_add]
    have hsum : w.1 + c'.1 = b := congrArg Subtype.val hwc
    rw [hsum, hb_eq]
    dsimp only [ε]
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  let eGT : Statement.squareRuleGroup P ≃* T × (Fin t → Multiplicative (ZMod 2)) :=
    (MulEquiv.ofBijective Θ ⟨hΘ_inj, hΘ_surj⟩).symm
  let eTd : (T × (Fin t → Multiplicative (ZMod 2))) ≃*
      ((Fin d → ℂˣ) × (Fin t → Multiplicative (ZMod 2))) :=
    { toFun := fun p => (eT.symm p.1, p.2)
      invFun := fun p => (eT p.1, p.2)
      left_inv := fun p => Prod.ext (eT.apply_symm_apply p.1) rfl
      right_inv := fun p => Prod.ext (eT.symm_apply_apply p.1) rfl
      map_mul' := fun p₁ p₂ => Prod.ext (eT.symm.map_mul p₁.1 p₂.1) rfl }
  exact ⟨t, T, hrkQ_eq, htr_eq, hdt_eq, mem_torus_iff idx, hTG, ⟨eT⟩, ⟨eGT⟩, ⟨eGT.trans eTd⟩⟩

end SquareRuleGroupDecomp

end DominoLefschetz
