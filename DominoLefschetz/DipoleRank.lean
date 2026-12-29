/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import DominoLefschetz.MainTheorems
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# `U_lin` and `U_naive` on the Middle Levels of `L(4, 4)`

The levels `V_4` and `V_6` of `L(4, 4)` have dimension `6`. The squares of `U_lin` and of
`U_naive` map `V_4` to `V_6` with rank exactly `5` over `ℚ` (`rank_linU`,
`rank_naiveU_zero`, `rank_naiveU_one`), and
explicit integer vectors span the kernels. For `U_naive` this holds whether the rows and columns
of the board are counted from `0` or from `1`.

On the eight covers between the ideals `K_0 + x` and `K_0 + x + y`, where `x` and `y` are
neighbours in the cycle `a, b, d, c` of the corners of the board, the two alternating products of
the weights of `U_naive` are equal (`corner_cycle`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.DipoleRank

open Finset OrderIdeal

/-- `U_naive` on `L(m, n)` with rows and columns counted from `s`: the weight of the cover
`I ⋖ J = I ∪ {x}` is `1 + x_i (X(I) + Ȳ(J)) + x_j (Y(I) + X̄(J))`, where every row and column index
is increased by `s`. -/
def naiveU (s : ℤ) (m n : ℕ) :
    Matrix (OrderIdeal (DominoPoset m n)) (OrderIdeal (DominoPoset m n)) ℤ :=
  fun J I =>
    if Covers I J then
      1 + (∑ x ∈ J.carrier \ I.carrier, ((x.i : ℤ) + s)) *
          (∑ z ∈ I.carrier, ((z.i : ℤ) + s) + ∑ z ∈ univ \ J.carrier, ((z.j : ℤ) + s)) +
        (∑ x ∈ J.carrier \ I.carrier, ((x.j : ℤ) + s)) *
          (∑ z ∈ I.carrier, ((z.j : ℤ) + s) + ∑ z ∈ univ \ J.carrier, ((z.i : ℤ) + s))
    else 0

/-- Counted from `0`, this is the operator of Proposition 9. -/
theorem naiveU_zero (m n : ℕ) : naiveU 0 m n = opUsd m n := by
  ext J I
  simp only [naiveU, opUsd, dipoleX, dipoleY, dipoleXBar, dipoleYBar, add_zero]

/-- `U_lin` on `L(m, n)`: the weight of the cover `I ⋖ J` is `1 + D(I, J) + D̄(I, J)`. -/
def linU (m n : ℕ) :
    Matrix (OrderIdeal (DominoPoset m n)) (OrderIdeal (DominoPoset m n)) ℤ :=
  fun J I => if Covers I J then 1 + idealDipoleD I J + idealDipoleDBar I J else 0

/-- This is the operator `U_lin` of the statements. -/
theorem linU_eq {m n : ℕ} (J I : Statement.LowerIdeal (Statement.dominoLe m n)) :
    Statement.opUlin m n J I =
      linU m n (Bridge.dominoIdealEquiv m n J) (Bridge.dominoIdealEquiv m n I) := by
  unfold Statement.opUlin linU
  simp only [Bridge.dipoleD_eq, Bridge.dipoleDBar_eq, Bridge.dominoIdealEquiv_covers]

/-- The ideals with `r` elements, a basis of `V_r`. -/
abbrev Level (r : ℕ) : Type := {I : OrderIdeal (DominoPoset 4 4) // I.card = r}

/-- The square of an operator on `L(4, 4)` as a rational matrix from `V_4` to `V_6`. -/
def squareBlock (U : Matrix (OrderIdeal (DominoPoset 4 4)) (OrderIdeal (DominoPoset 4 4)) ℤ) :
    Matrix (Level 6) (Level 4) ℚ :=
  fun I J => ((U ^ 2) I.1 J.1 : ℤ)

theorem card_level_4 : Fintype.card (Level 4) = 6 := by decide +kernel
theorem card_level_6 : Fintype.card (Level 6) = 6 := by decide +kernel

/-- The six ideals with four elements, in the order of Corollary 3. -/
def col : Fin 6 → OrderIdeal (DominoPoset 4 4) :=
  ![ideal4x4_r4_0, ideal4x4_r4_1, ideal4x4_r4_2, ideal4x4_r4_3, ideal4x4_r4_4, ideal4x4_r4_5]

/-- The six ideals with six elements. -/
def row0 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 0 (by decide) (by decide),
    mkP44 0 1 (by decide) (by decide),
    mkP44 0 2 (by decide) (by decide),
    mkP44 1 1 (by decide) (by decide),
    mkP44 2 0 (by decide) (by decide),
    mkP44 2 1 (by decide) (by decide)}
  isLower := by decide

def row1 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 0 (by decide) (by decide),
    mkP44 0 1 (by decide) (by decide),
    mkP44 1 0 (by decide) (by decide),
    mkP44 1 1 (by decide) (by decide),
    mkP44 2 0 (by decide) (by decide),
    mkP44 2 1 (by decide) (by decide)}
  isLower := by decide

def row2 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 0 (by decide) (by decide),
    mkP44 0 1 (by decide) (by decide),
    mkP44 0 2 (by decide) (by decide),
    mkP44 1 1 (by decide) (by decide),
    mkP44 2 1 (by decide) (by decide),
    mkP44 2 2 (by decide) (by decide)}
  isLower := by decide

def row3 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 1 (by decide) (by decide),
    mkP44 0 2 (by decide) (by decide),
    mkP44 1 1 (by decide) (by decide),
    mkP44 1 2 (by decide) (by decide),
    mkP44 2 1 (by decide) (by decide),
    mkP44 2 2 (by decide) (by decide)}
  isLower := by decide

def row4 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 0 (by decide) (by decide),
    mkP44 0 1 (by decide) (by decide),
    mkP44 1 1 (by decide) (by decide),
    mkP44 2 0 (by decide) (by decide),
    mkP44 2 1 (by decide) (by decide),
    mkP44 2 2 (by decide) (by decide)}
  isLower := by decide

def row5 : OrderIdeal (DominoPoset 4 4) where
  carrier := {mkP44 0 1 (by decide) (by decide),
    mkP44 0 2 (by decide) (by decide),
    mkP44 1 1 (by decide) (by decide),
    mkP44 2 0 (by decide) (by decide),
    mkP44 2 1 (by decide) (by decide),
    mkP44 2 2 (by decide) (by decide)}
  isLower := by decide

/-- The six ideals with six elements, as a family. -/
def row : Fin 6 → OrderIdeal (DominoPoset 4 4) := ![row0, row1, row2, row3, row4, row5]

theorem card_col : ∀ j, (col j).card = 4 := by decide +kernel
theorem card_row : ∀ i, (row i).card = 6 := by decide +kernel
theorem col_injective : Function.Injective col := by decide +kernel
theorem row_injective : Function.Injective row := by decide +kernel

/-- The family `col` numbers a basis of `V_4`. -/
noncomputable def colEquiv : Fin 6 ≃ Level 4 :=
  Equiv.ofBijective (fun j => ⟨col j, card_col j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => col_injective (congrArg Subtype.val h), by rw [card_level_4]; rfl⟩)

/-- The family `row` numbers a basis of `V_6`. -/
noncomputable def rowEquiv : Fin 6 ≃ Level 6 :=
  Equiv.ofBijective (fun i => ⟨row i, card_row i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => row_injective (congrArg Subtype.val h), by rw [card_level_6]; rfl⟩)

/-- The certificate for the ranks below: the products with `C` and `v` are finite integer sums, which
the kernel evaluates, so no elimination is needed. -/
theorem rank_and_kernel {M : Matrix (Fin 6) (Fin 6) ℤ} {v : Fin 6 → ℤ} (hv : v 5 ≠ 0)
    (hMv : ∀ i, ∑ j, M i j * v j = 0) {C : Matrix (Fin 5) (Fin 5) ℤ} {d : ℤ} (hd : d ≠ 0)
    (r : Fin 5 → Fin 6)
    (hC : ∀ i j, ∑ k, C i k * M (r k) j.castSucc = if i = j then d else 0) :
    (M.map (Int.cast : ℤ → ℚ)).rank = 5 ∧
      ∀ u : Fin 6 → ℚ, (M.map (Int.cast : ℤ → ℚ)).mulVec u = 0 ↔
        ∃ c : ℚ, u = fun j => c * (v j : ℚ) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hvq : (v 5 : ℚ) ≠ 0 := by exact_mod_cast hv
  set A : Matrix (Fin 6) (Fin 6) ℚ := M.map (Int.cast : ℤ → ℚ) with hA
  have hAv : ∀ i, ∑ j, A i j * (v j : ℚ) = 0 := fun i => by
    have := congrArg (Int.cast : ℤ → ℚ) (hMv i)
    simpa [hA] using this
  have hCq : ∀ i j, ∑ k, (C i k : ℚ) * A (r k) j.castSucc = if i = j then (d : ℚ) else 0 :=
    fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hC i j)
      simpa [hA] using this
  have hker : ∀ u : Fin 6 → ℚ, A.mulVec u = 0 → u 5 = 0 → u = 0 := by
    intro u hu h5
    have h1 : ∀ i, ∑ j : Fin 5, A i j.castSucc * u j.castSucc = 0 := fun i => by
      have := congrFun hu i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at this
      simpa [show Fin.last 5 = (5 : Fin 6) from rfl, h5] using this
    have h2 : ∀ i : Fin 5, (d : ℚ) * u i.castSucc = 0 := fun i => by
      calc (d : ℚ) * u i.castSucc
          = ∑ j : Fin 5, (if i = j then (d : ℚ) else 0) * u j.castSucc := by simp
        _ = ∑ j : Fin 5, ∑ k, (C i k : ℚ) * A (r k) j.castSucc * u j.castSucc :=
            Finset.sum_congr rfl fun j _ => by rw [← hCq i j, Finset.sum_mul]
        _ = ∑ k, (C i k : ℚ) * ∑ j : Fin 5, A (r k) j.castSucc * u j.castSucc := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
        _ = 0 := by simp [h1]
    funext j
    refine Fin.lastCases h5 (fun i => ?_) j
    exact (mul_eq_zero.mp (h2 i)).resolve_left hdq
  have hspan : ∀ u : Fin 6 → ℚ, A.mulVec u = 0 ↔ ∃ c : ℚ, u = fun j => c * (v j : ℚ) := by
    intro u
    constructor
    · intro hu
      refine ⟨u 5 / v 5, ?_⟩
      have h0 := hker (u - fun j => u 5 / v 5 * (v j : ℚ)) ?_ ?_
      · exact sub_eq_zero.mp h0
      · rw [Matrix.mulVec_sub, hu, zero_sub, neg_eq_zero]
        funext i
        change ∑ j, A i j * (u 5 / v 5 * (v j : ℚ)) = 0
        rw [← mul_zero (u 5 / (v 5 : ℚ)), ← hAv i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      · simp [div_mul_cancel₀ _ hvq]
    · rintro ⟨c, rfl⟩
      funext i
      change ∑ j, A i j * (c * (v j : ℚ)) = 0
      rw [← mul_zero c, ← hAv i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  refine ⟨?_, hspan⟩
  have hk : LinearMap.ker A.mulVecLin = Submodule.span ℚ {fun j => (v j : ℚ)} := by
    ext u
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hspan, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩
  have hne : (fun j => (v j : ℚ)) ≠ 0 := fun h => hvq (congrFun h 5)
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hk, finrank_span_singleton hne] at h1
  have h2 : Module.finrank ℚ (Fin 6 → ℚ) = 6 := by simp
  rw [h2] at h1
  change Module.finrank ℚ (LinearMap.range A.mulVecLin) = 5
  omega

/-- `M` is the matrix of the square of `U` from `V_4` to `V_6` in the bases `col` and `row`. -/
def HasEntries (U : Matrix (OrderIdeal (DominoPoset 4 4)) (OrderIdeal (DominoPoset 4 4)) ℤ)
    (M : Matrix (Fin 6) (Fin 6) ℤ) : Prop :=
  ∀ i j, ∑ K, U (row i) K * U K (col j) = M i j

instance (U : Matrix (OrderIdeal (DominoPoset 4 4)) (OrderIdeal (DominoPoset 4 4)) ℤ)
    (M : Matrix (Fin 6) (Fin 6) ℤ) : Decidable (HasEntries U M) :=
  haveI h : ∀ i, Decidable (∀ j, ∑ K, U (row i) K * U K (col j) = M i j) :=
    fun _ => Fintype.decidableForallFintype
  @Fintype.decidableForallFintype _ _ h _

/-- Carries `rank_and_kernel` from the integer matrix in the bases `col` and `row` over to `V_4`
and `V_6`. -/
theorem squareBlock_rank_and_kernel
    {U : Matrix (OrderIdeal (DominoPoset 4 4)) (OrderIdeal (DominoPoset 4 4)) ℤ}
    {M : Matrix (Fin 6) (Fin 6) ℤ} (hU : HasEntries U M)
    {v : Fin 6 → ℤ} (hv : v 5 ≠ 0) (hMv : ∀ i, ∑ j, M i j * v j = 0)
    {C : Matrix (Fin 5) (Fin 5) ℤ} {d : ℤ} (hd : d ≠ 0) (r : Fin 5 → Fin 6)
    (hC : ∀ i j, ∑ k, C i k * M (r k) j.castSucc = if i = j then d else 0) :
    (squareBlock U).rank = 5 ∧
      ∀ u : Level 4 → ℚ, (squareBlock U).mulVec u = 0 ↔
        ∃ c : ℚ, ∀ j, u ⟨col j, card_col j⟩ = c * (v j : ℚ) := by
  have hsub : (squareBlock U).submatrix rowEquiv colEquiv = M.map (Int.cast : ℤ → ℚ) := by
    ext i j
    change (((U ^ 2) (row i) (col j) : ℤ) : ℚ) = ((M i j : ℤ) : ℚ)
    rw [pow_two, Matrix.mul_apply, hU i j]
  obtain ⟨h1, h2⟩ := rank_and_kernel hv hMv hd r hC
  refine ⟨by rw [← Matrix.rank_submatrix (squareBlock U) rowEquiv colEquiv, hsub, h1],
    fun u => ?_⟩
  have h3 : (squareBlock U).mulVec u = 0 ↔
      ((squareBlock U).submatrix rowEquiv colEquiv).mulVec (u ∘ colEquiv) = 0 := by
    rw [Matrix.submatrix_mulVec_equiv]
    constructor
    · intro h
      funext i
      simpa [Function.comp_assoc] using congrFun h (rowEquiv i)
    · intro h
      funext i
      simpa [Function.comp_assoc] using congrFun h (rowEquiv.symm i)
  rw [h3, hsub, h2]
  exact exists_congr fun c => ⟨fun h j => congrFun h j, fun h => funext h⟩

/-- The matrix of `U_naive²`, with rows and columns counted from `0`, from `V_4` to `V_6`. -/
def matNaive0 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![408, 714, 34, 34, 0, 0;
    0, 273, 0, 13, 0, 0;
    792, 1386, 66, 0, 42, 0;
    0, 0, 957, 0, 609, 0;
    0, 1386, 0, 66, 42, 8;
    0, 0, 1122, 1122, 714, 136]

/-- The vector that spans the kernel of `matNaive0`. -/
def nullNaive0 : Fin 6 → ℤ := ![-7, 4, 84, -84, -132, 693]

/-- `1225224` times the inverse of a `5 × 5` part of `matNaive0`. -/
def invNaive0 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![6006, -23562, -1547, 3094, -91;
    -1716, 8976, 884, -884, 0;
    -36036, 188496, 18564, -37128, 1092;
    36036, -94248, -18564, 18564, 0;
    0, -148104, 0, 29172, 0]

theorem entriesNaive0 : HasEntries (naiveU 0 4 4) matNaive0 := by decide +kernel

/-- The square of `naiveU 0 4 4` has rank `5` on `V_4`, and `nullNaive0` spans its kernel there. -/
theorem rank_naiveU_zero :
    (squareBlock (naiveU 0 4 4)).rank = 5 ∧
      ∀ u : Level 4 → ℚ, (squareBlock (naiveU 0 4 4)).mulVec u = 0 ↔
        ∃ c : ℚ, ∀ j, u ⟨col j, card_col j⟩ = c * (nullNaive0 j : ℚ) :=
  squareBlock_rank_and_kernel entriesNaive0 (by decide +kernel) (by decide +kernel)
    (C := invNaive0) (d := 1225224) (by decide +kernel) ![0, 1, 2, 4, 5] (by decide +kernel)

/-- The matrix of `U_naive²`, with rows and columns counted from `1`, from `V_4` to `V_6`. -/
def matNaive1 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![6106, 10650, 5538, 5538, 0, 0;
    0, 4425, 0, 2301, 0, 0;
    8858, 15450, 8034, 0, 5850, 0;
    0, 0, 9373, 0, 6825, 0;
    0, 15450, 0, 8034, 5850, 2106;
    0, 0, 14626, 14626, 10650, 3834]

/-- The vector that spans the kernel of `matNaive1`. -/
def nullNaive1 : Fin 6 → ℤ := ![-26325, 15093, 29025, -29025, -39861, 110725]

/-- `12877096050` times the inverse of a `5 × 5` part of `matNaive1`. -/
def invNaive1 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-2108925, 2907450, -3738150, -1453725, 1597050;
    1209117, -833469, 1428804, 833469, -915642;
    2325225, -1602825, 2747700, 0, -880425;
    0, 0, -1373850, 0, 880425;
    -3193309, 2201213, -1886754, 0, 1209117]

theorem entriesNaive1 : HasEntries (naiveU 1 4 4) matNaive1 := by decide +kernel

/-- The square of `naiveU 1 4 4` has rank `5` on `V_4`, and `nullNaive1` spans its kernel there. -/
theorem rank_naiveU_one :
    (squareBlock (naiveU 1 4 4)).rank = 5 ∧
      ∀ u : Level 4 → ℚ, (squareBlock (naiveU 1 4 4)).mulVec u = 0 ↔
        ∃ c : ℚ, ∀ j, u ⟨col j, card_col j⟩ = c * (nullNaive1 j : ℚ) :=
  squareBlock_rank_and_kernel entriesNaive1 (by decide +kernel) (by decide +kernel)
    (C := invNaive1) (d := 12877096050) (by decide +kernel) ![0, 2, 3, 4, 5] (by decide +kernel)

/-- The matrix of `U_lin²`, from `V_4` to `V_6`. -/
def matLin : Matrix (Fin 6) (Fin 6) ℤ :=
  !![442, 578, 34, 34, 0, 0;
    0, 170, 0, 10, 0, 0;
    858, 1122, 66, 0, 34, 0;
    0, 0, 858, 0, 442, 0;
    0, 1122, 0, 66, 34, 10;
    0, 0, 1122, 1122, 578, 170]

/-- The vector that spans the kernel of `matLin`. -/
def nullLin : Fin 6 → ℤ := ![-85, 65, 1105, -1105, -2145, 7293]

/-- `1239810` times the inverse of a `5 × 5` part of `matLin`. -/
def invLin : Matrix (Fin 5) (Fin 5) ℤ :=
  !![5610, -28611, -1445, 2890, -85;
    -2145, 14586, 1105, -1105, 0;
    -36465, 247962, 18785, -37570, 1105;
    36465, -123981, -18785, 18785, 0;
    0, -240669, 0, 36465, 0]

theorem entriesLin : HasEntries (linU 4 4) matLin := by decide +kernel

/-- The square of `linU 4 4` has rank `5` on `V_4`, and `nullLin` spans its kernel there. -/
theorem rank_linU :
    (squareBlock (linU 4 4)).rank = 5 ∧
      ∀ u : Level 4 → ℚ, (squareBlock (linU 4 4)).mulVec u = 0 ↔
        ∃ c : ℚ, ∀ j, u ⟨col j, card_col j⟩ = c * (nullLin j : ℚ) :=
  squareBlock_rank_and_kernel entriesLin (by decide +kernel) (by decide +kernel)
    (C := invLin) (d := 1239810) (by decide +kernel) ![0, 1, 2, 4, 5] (by decide +kernel)

/-- The ideal `K_0 ∪ S` for a set `S` of corners. -/
def cornerIdeal (S : Finset (DominoPoset 4 4)) : OrderIdeal (DominoPoset 4 4) :=
  cubeIdeal baseIdeal4x4 corners4x4 corners4x4_addable S

/-- The weights of `U_naive` on the corner cycle `K_0 + a, K_0 + a + b, K_0 + b, …`: adding the
corners `a`, `b` or `c`, `d` has the weights `w₁`, `w₂`, `w₃`, whichever neighbour is present, so
the two alternating products around the cycle agree. The weights are `1`, `21`, `33` if rows and
columns are counted from `0`, and `39`, `75`, `103` if they are counted from `1`. -/
def CycleWeights (s w₁ w₂ w₃ : ℤ) : Prop :=
  let w := fun S x => naiveU s 4 4 (cornerIdeal (insert x S)) (cornerIdeal S)
  (w {b_44} a_44 = w₁ ∧ w {c_44} a_44 = w₁) ∧ (w {a_44} b_44 = w₂ ∧ w {d_44} b_44 = w₂) ∧
    (w {a_44} c_44 = w₂ ∧ w {d_44} c_44 = w₂) ∧ (w {b_44} d_44 = w₃ ∧ w {c_44} d_44 = w₃) ∧
    w {a_44} b_44 * w {b_44} d_44 * w {d_44} c_44 * w {c_44} a_44 =
      w {b_44} a_44 * w {d_44} b_44 * w {c_44} d_44 * w {a_44} c_44

theorem corner_cycle : CycleWeights 0 1 21 33 ∧ CycleWeights 1 39 75 103 := by
  unfold CycleWeights
  decide +kernel

end DominoLefschetz.DipoleRank
