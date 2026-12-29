/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.ExtendedStatements
public import DominoLefschetz.SquareRuleGroup

import all DominoLefschetz.SquareRuleGroup
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The Torsion Exponent of the Square Rule for Every Finite Poset

Modulo `2` the square rule says that a labelling of the cover edges of `J(P)` sums to zero around
every diamond. Every such labelling is a coboundary `Φ(J) + Φ(I)`, so the kernel of the diamond
matrix modulo `2` has dimension `|J(P)| - 1`. With the group decomposition this gives the torsion
exponent `t = |J(P)| - 1 - |P| - |Inc(P)|`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.Torsion

open Finset OrderIdeal

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- `Statement.LowerIdeal` and `OrderIdeal` are the same finite sets. -/
def idealEquiv : Statement.LowerIdeal (· ≤ · : P → P → Prop) ≃ OrderIdeal P where
  toFun I := ⟨I.1, fun _ _ hy hxy => I.2 _ _ hy hxy⟩
  invFun I := ⟨I.carrier, fun _ _ hy hxy => I.isLower hy hxy⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The edge `K ⋖ K ∪ {x}`. -/
def edge (K : OrderIdeal P) (x : P) (hx : K.addable x) : Statement.CoverEdge P :=
  ⟨(idealEquiv.symm K, idealEquiv.symm (K.ins x hx)), OrderIdeal.covers_ins K x hx⟩

theorem exists_edge (e : Statement.CoverEdge P) :
    ∃ (K : OrderIdeal P) (x : P) (hx : K.addable x), e = edge K x hx := by
  obtain ⟨⟨I, J⟩, h⟩ := e
  have h' : (idealEquiv I).Covers (idealEquiv J) := h
  obtain ⟨x, hx, hJ⟩ := OrderIdeal.covers_iff_exists_addable.1 h'
  refine ⟨idealEquiv I, x, hx, Subtype.ext (Prod.ext rfl ?_)⟩
  exact idealEquiv.injective (OrderIdeal.ext hJ)

/-- The square rule modulo `2`, diamond by diamond. -/
theorem mem_ker_iff (v : Statement.CoverEdge P → ZMod 2) :
    v ∈ LinearMap.ker (((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) ↔
      ∀ (K : OrderIdeal P) {x y : P} (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y),
        v (edge K x hx) + v (edge K y hy) =
          v (edge (K.ins x hx) y (addable_ins_of_ne hx hy hxy)) +
          v (edge (K.ins y hy) x (addable_ins_of_ne hy hx hxy.symm)) :=
  ker_mulVecLin_iff_diamond v

theorem ins_comm {K : OrderIdeal P} {x y : P} (hx : K.addable x) (hy : K.addable y) (hxy : x ≠ y) :
    (K.ins x hx).ins y (addable_ins_of_ne hx hy hxy) =
      (K.ins y hy).ins x (addable_ins_of_ne hy hx hxy.symm) := by
  apply OrderIdeal.ext
  simp only [ins_carrier]
  exact Finset.insert_comm _ _ _

/-- The coboundary of a function on order ideals. -/
def coboundary : (OrderIdeal P → ZMod 2) →ₗ[ZMod 2] (Statement.CoverEdge P → ZMod 2) where
  toFun Φ e := Φ (idealEquiv e.1.2) + Φ (idealEquiv e.1.1)
  map_add' a b := by funext e; simp only [Pi.add_apply]; ring
  map_smul' c a := by funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem coboundary_edge (Φ : OrderIdeal P → ZMod 2) (K : OrderIdeal P) (x : P) (hx : K.addable x) :
    coboundary Φ (edge K x hx) = Φ (K.ins x hx) + Φ K := rfl

theorem range_le_ker : LinearMap.range (coboundary (P := P)) ≤
    LinearMap.ker (((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) := by
  rintro _ ⟨Φ, rfl⟩
  rw [mem_ker_iff]
  intro K x y hx hy hxy
  rw [coboundary_edge, coboundary_edge, coboundary_edge, coboundary_edge, ins_comm hx hy hxy]
  generalize Φ _ = a
  generalize Φ _ = b
  generalize Φ _ = c
  generalize Φ _ = d
  revert a b c d; decide

theorem edge_congr {K K' : OrderIdeal P} {x x' : P} (hx : K.addable x) (hx' : K'.addable x')
    (hK : K = K') (hxx : x = x') : edge K x hx = edge K' x' hx' := by
  subst hK; subst hxx; rfl

/-- Two different ways to reach the same ideal come from a common diamond. -/
theorem common_diamond {I I₀ : OrderIdeal P} {x x₀ : P} (hx : I.addable x) (hx₀ : I₀.addable x₀)
    (h : I.ins x hx = I₀.ins x₀ hx₀) (hne : x ≠ x₀) :
    ∃ (K : OrderIdeal P) (h1 : K.addable x) (h2 : K.addable x₀),
      K.ins x h1 = I₀ ∧ K.ins x₀ h2 = I ∧ K.card + 1 = I.card := by
  have hc : insert x I.carrier = insert x₀ I₀.carrier := congrArg OrderIdeal.carrier h
  have hx₀I : x₀ ∈ I.carrier := by
    have : x₀ ∈ insert x I.carrier := hc ▸ mem_insert_self _ _
    exact (mem_insert.1 this).resolve_left (Ne.symm hne)
  have hxI₀ : x ∈ I₀.carrier := by
    have : x ∈ insert x₀ I₀.carrier := hc ▸ mem_insert_self _ _
    exact (mem_insert.1 this).resolve_left hne
  have hmem : ∀ z, z ≠ x → z ≠ x₀ → (z ∈ I.carrier ↔ z ∈ I₀.carrier) := by
    intro z h1 h2
    have := Finset.ext_iff.1 hc z
    simpa [h1, h2] using this
  let K : OrderIdeal P := I ⊓ I₀
  have hK : ∀ z, z ∈ K.carrier ↔ z ∈ I.carrier ∧ z ∈ I₀.carrier := fun z => mem_inter
  have h1 : K.addable x := by
    refine ⟨fun hz => hx.1 ((hK x).1 hz).1, fun y hy => (hK y).2 ⟨hx.2 y hy, ?_⟩⟩
    exact I₀.isLower hxI₀ hy.le
  have h2 : K.addable x₀ := by
    refine ⟨fun hz => hx₀.1 ((hK x₀).1 hz).2, fun y hy => (hK y).2 ⟨?_, hx₀.2 y hy⟩⟩
    exact I.isLower hx₀I hy.le
  have e1 : K.ins x h1 = I₀ := by
    apply OrderIdeal.ext
    ext z
    rw [ins_carrier, mem_insert, hK]
    constructor
    · rintro (rfl | hz)
      · exact hxI₀
      · exact hz.2
    · intro hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      · have hz0 : z ≠ x₀ := by rintro rfl; exact hx₀.1 hz
        exact Or.inr ⟨(hmem z hzx hz0).2 hz, hz⟩
  have e2 : K.ins x₀ h2 = I := by
    apply OrderIdeal.ext
    ext z
    rw [ins_carrier, mem_insert, hK]
    constructor
    · rintro (rfl | hz)
      · exact hx₀I
      · exact hz.1
    · intro hz
      by_cases hzx : z = x₀
      · exact Or.inl hzx
      · have hz0 : z ≠ x := by rintro rfl; exact hx.1 hz
        exact Or.inr ⟨hz, (hmem z hz0 hzx).1 hz⟩
  exact ⟨K, h1, h2, e1, e2, by rw [← e2, card_ins]⟩

theorem ker_le_range : LinearMap.ker
      (((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) ≤
    LinearMap.range (coboundary (P := P)) := by
  classical
  intro v hv
  rw [mem_ker_iff] at hv
  have key : ∀ n : ℕ, ∃ Φ : OrderIdeal P → ZMod 2, ∀ (I : OrderIdeal P) (x : P) (hx : I.addable x),
      I.card < n → v (edge I x hx) = Φ (I.ins x hx) + Φ I := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 0, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨Φ, hΦ⟩ := ih
      let Q : OrderIdeal P → Prop := fun J =>
        ∃ p : (I : OrderIdeal P) × { x : P // I.addable x }, p.1.card = n ∧ J = p.1.ins p.2.1 p.2.2
      let Φ' : OrderIdeal P → ZMod 2 := fun J =>
        if h : Q J then v (edge h.choose.1 h.choose.2.1 h.choose.2.2) + Φ h.choose.1 else Φ J
      have hsmall : ∀ J : OrderIdeal P, J.card < n + 1 → Φ' J = Φ J := by
        intro J hJ
        refine dite_eq_right ?_
        rintro ⟨p, hp, rfl⟩
        rw [card_ins] at hJ; omega
      refine ⟨Φ', fun I x hx hI => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hI with hlt | heq
      · rw [hsmall _ (by rw [card_ins]; omega), hsmall _ hI]
        exact hΦ I x hx hlt
      · have hQ : Q (I.ins x hx) := ⟨⟨I, x, hx⟩, heq, rfl⟩
        have hval : Φ' (I.ins x hx) =
            v (edge hQ.choose.1 hQ.choose.2.1 hQ.choose.2.2) + Φ hQ.choose.1 := dite_eq_left hQ
        rw [hval, hsmall I hI]
        obtain ⟨hc, hins⟩ := hQ.choose_spec
        generalize hQ.choose = p at hc hins ⊢
        obtain ⟨I₀, x₀, hx₀⟩ := p
        dsimp only at hc hins ⊢
        by_cases hxx : x = x₀
        · subst hxx
          have hII : I = I₀ := by
            apply OrderIdeal.ext
            have := congrArg (fun J : OrderIdeal P => J.carrier.erase x) hins
            simpa [ins_carrier, erase_insert hx.1, erase_insert hx₀.1] using this
          subst hII
          generalize v _ = a
          generalize Φ _ = b
          revert a b; decide
        · obtain ⟨K, h1, h2, e1, e2, hK⟩ := common_diamond hx hx₀ hins hxx
          have hKn : K.card < n := by omega
          have d := hv K h1 h2 hxx
          have a1 := hΦ K x h1 hKn
          have a2 := hΦ K x₀ h2 hKn
          rw [edge_congr _ hx₀ e1 rfl, edge_congr _ hx e2 rfl, a1, a2, e1, e2] at d
          revert d
          generalize v _ = a
          generalize v _ = b
          generalize Φ _ = c
          generalize Φ _ = d
          generalize Φ _ = e
          revert a b c d e; decide
  obtain ⟨Φ, hΦ⟩ := key (Fintype.card P + 1)
  refine ⟨Φ, ?_⟩
  funext e
  obtain ⟨K, x, hx, rfl⟩ := exists_edge e
  rw [coboundary_edge]
  exact (hΦ K x hx (Nat.lt_succ_of_le (Finset.card_le_univ _))).symm

theorem ker_coboundary : LinearMap.ker (coboundary (P := P)) =
    Submodule.span (ZMod 2) {fun _ => 1} := by
  apply le_antisymm
  · intro Φ hΦ
    have h : ∀ n : ℕ, ∀ I : OrderIdeal P, I.card = n → Φ I = Φ ⊥ := by
      intro n
      induction n with
      | zero =>
        intro I hI
        have : I = ⊥ := OrderIdeal.ext (Finset.card_eq_zero.1 hI)
        rw [this]
      | succ n ih =>
        intro I hI
        have hne : I.carrier.Nonempty := Finset.card_pos.1 (by
          have h0 : I.carrier.card = n + 1 := hI
          omega)
        obtain ⟨u, hu⟩ := I.carrier.exists_maximal hne
        have hmax : I.isMaximal u := ⟨hu.1, fun y hy hlt => absurd (hu.2 hy hlt.le) hlt.not_ge⟩
        obtain ⟨x, hx, hJ'⟩ := OrderIdeal.covers_iff_exists_addable.1
          (OrderIdeal.covers_eraseMax I u hmax)
        have hJ : I = (I.eraseMax u hmax).ins x hx := OrderIdeal.ext hJ'
        have he : coboundary Φ (edge _ x hx) = 0 := congrFun hΦ _
        rw [coboundary_edge, ← hJ, ih (I.eraseMax u hmax) (by
          have : I.card = (I.eraseMax u hmax).card + 1 := by
            conv_lhs => rw [hJ]
            exact card_ins _ _ _
          omega)] at he
        generalize Φ I = a at he ⊢
        generalize Φ ⊥ = b at he ⊢
        revert a b; decide
    refine Submodule.mem_span_singleton.2 ⟨Φ ⊥, ?_⟩
    funext I
    rw [h _ I rfl]; simp
  · rw [Submodule.span_singleton_le_iff_mem]
    funext e
    change (1 : ZMod 2) + 1 = 0
    decide

/-- The square-rule kernel modulo `2` has dimension `|J(P)| - 1`. -/
theorem finrank_ker_two :
    Module.finrank (ZMod 2) (LinearMap.ker
      (((Statement.squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin)) + 1 =
      Fintype.card (Statement.LowerIdeal (· ≤ · : P → P → Prop)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← le_antisymm (range_le_ker (P := P)) ker_le_range]
  have h := LinearMap.finrank_range_add_finrank_ker (coboundary (P := P))
  rw [ker_coboundary, finrank_span_singleton (by
    intro h0; exact one_ne_zero (congrFun h0 ⊥)), Module.finrank_fintype_fun_eq_card] at h
  rw [h, Fintype.card_congr idealEquiv]

theorem formula :
    ∃ t : ℕ, Fintype.card P + Fintype.card (Statement.IncompPair P) + t + 1 =
        Fintype.card (Statement.LowerIdeal (· ≤ · : P → P → Prop)) ∧
      ∀ rQ r2 : ℕ,
        rQ + (Fintype.card P + Fintype.card (Statement.IncompPair P)) =
          Fintype.card (Statement.CoverEdge P) →
        r2 + Fintype.card (Statement.LowerIdeal (· ≤ · : P → P → Prop)) =
          Fintype.card (Statement.CoverEdge P) + 1 →
        Statement.HasSquareRuleRanks P rQ r2
          (Fintype.card P + Fintype.card (Statement.IncompPair P)) t := by
  obtain ⟨t, T, h1, h2, h3, -, -, -, -, h8⟩ := squareRule_complex_group_decomp_proof (P := P)
  have h := finrank_ker_two (P := P)
  refine ⟨t, by omega, fun rQ r2 hQ h2' => ⟨by omega, by omega, by omega, h8⟩⟩

end DominoLefschetz.Torsion
