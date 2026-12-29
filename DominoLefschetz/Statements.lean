/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

/-!
# Statement-Layer Definitions for `DominoLefschetz`

Verbatim pure term-mode definitions matching `Challenge.lean`, except those of its section 6d,
which are in `DominoLefschetz.ExtendedStatements`. `DominoLefschetz.MainTheorems` proves 59 of the
68 compared theorems and `DominoLefschetz.ExtendedTheorems` the other nine, under the exact same
names, types, and transitive kernel definitions.

Generated and checked by AI systems.
-/

@[expose] public section

namespace DominoLefschetz.Statement

/-! ## 1. Finite Posets, Order Ideals, Hasse Covers, and `sl_2` Operators -/

/-- Strict order relation induced by a partial order relation `le`. -/
def StrictRel {P : Type} (le : P → P → Prop) (x y : P) : Prop :=
  le x y ∧ ¬ le y x

/-- Cover relation `x ⋖ y` with respect to `le`: `x < y` with no strict intermediate element. -/
def PosetCovers {P : Type} (le : P → P → Prop) (x y : P) : Prop :=
  StrictRel le x y ∧ ∀ z : P, ¬ (StrictRel le x z ∧ StrictRel le z y)

/-- Poset minimality predicate `u ∈ min(P, le)`: no `z : P` satisfies `z < u`. -/
def IsPosetMin {P : Type} (le : P → P → Prop) (u : P) : Prop :=
  ∀ z : P, ¬ StrictRel le z u

/-- Order ideal (lower set) predicate: `I : Finset P` is downward-closed under `le`. -/
def IsLowerIdeal {P : Type} (le : P → P → Prop) (I : Finset P) : Prop :=
  ∀ x : P, ∀ y ∈ I, le x y → x ∈ I

instance instDecidableIsLowerIdeal {P : Type} [Fintype P] [DecidableEq P]
    {le : P → P → Prop} [DecidableRel le] (I : Finset P) :
    Decidable (IsLowerIdeal le I) :=
  inferInstanceAs (Decidable (∀ x : P, ∀ y ∈ I, le x y → x ∈ I))

/-- Birkhoff distributive lattice `J(P, le)` of order ideals, graded by `I.1.card`. -/
abbrev LowerIdeal {P : Type} (le : P → P → Prop) : Type :=
  { I : Finset P // IsLowerIdeal le I }

/-- Hasse cover relation on `LowerIdeal le`: `I ⊂ J` and `|J| = |I| + 1`. -/
def IdealCovers {P : Type} [DecidableEq P] {le : P → P → Prop}
    (I J : LowerIdeal le) : Prop :=
  I.1 ⊂ J.1 ∧ J.1.card = I.1.card + 1

instance instDecidableIdealCovers {P : Type} [DecidableEq P] {le : P → P → Prop} :
    DecidableRel (@IdealCovers P _ le) :=
  fun I J => inferInstanceAs (Decidable (I.1 ⊂ J.1 ∧ J.1.card = I.1.card + 1))

/-- Minimal-exterior element `x ∈ min(P \ I)`: `x ∉ I` and every `y < x` lies in `I`. -/
def IsAddable {P : Type} {le : P → P → Prop} (I : LowerIdeal le) (x : P) : Prop :=
  x ∉ I.1 ∧ ∀ y : P, StrictRel le y x → y ∈ I.1

/-- Cardinality `d_r = |{I ∈ J(P, le) : |I| = r}|` of rank level `r`. -/
def levelCard {P : Type} [Fintype P] [DecidableEq P]
    (le : P → P → Prop) [DecidableRel le] (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun I : LowerIdeal le => I.1.card = r)).card

/-- Rank-generating polynomial `∑_{I ∈ J(P, le)} X^{|I|}` in `Polynomial ℤ`. -/
noncomputable def rankPoly {P : Type} [Fintype P] [DecidableEq P]
    (le : P → P → Prop) [DecidableRel le] : Polynomial ℤ :=
  ∑ I : LowerIdeal le, Polynomial.X ^ I.1.card

/-- Plain unweighted raising operator `U` on `LowerIdeal le`:
`(U e_J)_I = U I J = 1` iff `IdealCovers J I`, and `0` otherwise. -/
def plainU {P : Type} [DecidableEq P] (le : P → P → Prop)
    (R : Type) [Zero R] [One R] :
    Matrix (LowerIdeal le) (LowerIdeal le) R :=
  fun I J => if IdealCovers J I then 1 else 0

/-- Centered Cartan grading operator `H` on `LowerIdeal le`:
`(H e_I)_I = 2 |I| - |P|`, and `0` off the diagonal. -/
def cartanH {P : Type} [Fintype P] [DecidableEq P] (le : P → P → Prop)
    (R : Type) [Ring R] :
    Matrix (LowerIdeal le) (LowerIdeal le) R :=
  fun I J => if I = J then 2 * (I.1.card : R) - (Fintype.card P : R) else 0

/-- Join-irreducible-weighted raising operator `U_a`:
for `IdealCovers J I` (`I = J ∪ {x}` with `x ∉ J`), `(U_a) I J = a(x)`, and `0` otherwise. -/
def weightedU {P : Type} [DecidableEq P] (le : P → P → Prop)
    {R : Type} [CommRing R] (a : P → Rˣ) :
    Matrix (LowerIdeal le) (LowerIdeal le) R :=
  fun I J => if IdealCovers J I then ∏ x ∈ I.1 \ J.1, (a x : R) else 0

/-- Diagonal coboundary scaling matrix `S_a` with diagonal entry `∏_{y ∈ I} a(y)`. -/
def diagGauge {P : Type} [DecidableEq P] (le : P → P → Prop)
    {R : Type} [CommRing R] (a : P → Rˣ) :
    Matrix (LowerIdeal le) (LowerIdeal le) R :=
  Matrix.diagonal (fun I : LowerIdeal le => ∏ y ∈ I.1, (a y : R))

/-- Inverse diagonal coboundary scaling matrix `S_a⁻¹` with diagonal entry `∏_{y ∈ I} a(y)⁻¹`. -/
def diagGaugeInv {P : Type} [DecidableEq P] (le : P → P → Prop)
    {R : Type} [CommRing R] (a : P → Rˣ) :
    Matrix (LowerIdeal le) (LowerIdeal le) R :=
  Matrix.diagonal (fun I : LowerIdeal le => ∏ y ∈ I.1, (((a y)⁻¹ : Rˣ) : R))

/-- Raising cover-support predicate: `E I J ≠ 0 → IdealCovers J I`. -/
def IsUpCoverSupported {P : Type} [DecidableEq P] {le : P → P → Prop}
    {R : Type} [Zero R] (E : Matrix (LowerIdeal le) (LowerIdeal le) R) : Prop :=
  ∀ I J : LowerIdeal le, E I J ≠ 0 → IdealCovers J I

/-- Lowering cover-support predicate: `F I J ≠ 0 → IdealCovers I J`. -/
def IsDownCoverSupported {P : Type} [DecidableEq P] {le : P → P → Prop}
    {R : Type} [Zero R] (F : Matrix (LowerIdeal le) (LowerIdeal le) R) : Prop :=
  ∀ I J : LowerIdeal le, F I J ≠ 0 → IdealCovers I J

/-- Undirected Hasse-diagram support predicate: `M I J ≠ 0 → IdealCovers I J ∨ IdealCovers J I`. -/
def IsHasseSupported {P : Type} [DecidableEq P] {le : P → P → Prop}
    {R : Type} [Zero R] (M : Matrix (LowerIdeal le) (LowerIdeal le) R) : Prop :=
  ∀ I J : LowerIdeal le, M I J ≠ 0 → IdealCovers I J ∨ IdealCovers J I

/-- Exact `sl_2` commutator equation `[E, F] = H` on `LowerIdeal le`. -/
def IsCommutatorH {P : Type} [Fintype P] [DecidableEq P]
    {le : P → P → Prop} [DecidableRel le] {R : Type} [Ring R]
    (E F : Matrix (LowerIdeal le) (LowerIdeal le) R) : Prop :=
  E * F - F * E = cartanH le R

/-- Cover-supported `sl_2` triple `(E, F, H)` on `LowerIdeal le`. -/
def IsCoverSl2Triple {P : Type} [Fintype P] [DecidableEq P]
    {le : P → P → Prop} [DecidableRel le] {R : Type} [Ring R]
    (E F : Matrix (LowerIdeal le) (LowerIdeal le) R) : Prop :=
  IsUpCoverSupported E ∧ IsDownCoverSupported F ∧ IsCommutatorH E F

/-- Cover edge product `π(I, J) = E J I * F I J` along `IdealCovers I J`. -/
def edgeProd {P : Type} {le : P → P → Prop} {R : Type} [Mul R]
    (E F : Matrix (LowerIdeal le) (LowerIdeal le) R)
    (I J : LowerIdeal le) : R :=
  E J I * F I J

/-! ## 2. Boolean Cubes and `2s`-Cube Transversal Weights -/

/-- Total Boolean-cube embedding `S ↦ K₀ ∪ (S ∩ C)` into `LowerIdeal (· ≤ ·)` for
`C ⊆ addables(K₀)`. -/
def cubeIdeal {P : Type} [PartialOrder P] [DecidableEq P]
    (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P)
    (hC : ∀ x ∈ C, IsAddable K₀ x) (S : Finset P) :
    LowerIdeal (· ≤ · : P → P → Prop) :=
  ⟨K₀.1 ∪ (S ∩ C), fun z w hw hzw =>
    (Finset.mem_union.mp hw).elim
      (fun hwK => Finset.mem_union_left (S ∩ C) (K₀.2 z w hwK hzw))
      (fun hwSC => (eq_or_lt_of_le hzw).elim
        (fun heq => Finset.mem_union_right K₀.1 (heq.symm ▸ hwSC))
        (fun hlt => Finset.mem_union_left (S ∩ C)
          ((hC w (Finset.mem_inter.mp hwSC).2).2 z (lt_iff_le_not_ge.mp hlt))))⟩

/-- Exterior diagonal contribution `ext(S)` at vertex `K₀ ∪ S` of a Boolean cube `K₀ + 2^C`. -/
def cubeExt {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R]
    (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R)
    (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P)
    (hC : ∀ x ∈ C, IsAddable K₀ x) (S : Finset P) : R :=
  let IS := cubeIdeal K₀ C hC S
  (∑ M ∈ Finset.univ.filter (fun M : LowerIdeal (· ≤ · : P → P → Prop) =>
      IdealCovers M IS ∧ ∀ x ∈ S, M ≠ cubeIdeal K₀ C hC (S.erase x)),
    edgeProd E F M IS) -
  (∑ N ∈ Finset.univ.filter (fun N : LowerIdeal (· ≤ · : P → P → Prop) =>
      IdealCovers IS N ∧ ∀ x ∈ C \ S, N ≠ cubeIdeal K₀ C hC (insert x S)),
    edgeProd E F IS N)

/-- Base edge product `π(K₀, K₀ ∪ {x})` inside a Boolean cube `K₀ + 2^C`. -/
def cubeBase {P : Type} [PartialOrder P] [DecidableEq P] {R : Type} [CommRing R]
    (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R)
    (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P)
    (hC : ∀ x ∈ C, IsAddable K₀ x) (x : P) : R :=
  edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x})

/-- Cross-ratio `r_{x, y} = π(K₀ ∪ {y}, K₀ ∪ {x, y}) / π(K₀, K₀ ∪ {x})` inside `K₀ + 2^C`. -/
def cubeRatio {P : Type} [PartialOrder P] [DecidableEq P] {R : Type} [Field R]
    (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R)
    (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P)
    (hC : ∀ x ∈ C, IsAddable K₀ x) (x y : P) : R :=
  edgeProd E F (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) /
    cubeBase E F K₀ C hC x

/-- Transversal `s`-subset `S(T) = {if T t then a t else b t | t : Fin s}` of `2s` paired elements. -/
def transSet {P : Type} [DecidableEq P] {s : ℕ} (a b : Fin s → P) (T : Fin s → Bool) : Finset P :=
  Finset.univ.image (fun t : Fin s => if T t then a t else b t)

/-- Positive transversal weight `w(T) = ∏_{t : T t = true} r(a t, b t)`. -/
def transWeight {P : Type} [PartialOrder P] [DecidableEq P] {R : Type} [Field R]
    (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R)
    (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P)
    (hC : ∀ x ∈ C, IsAddable K₀ x) {s : ℕ} (a b : Fin s → P) (T : Fin s → Bool) : R :=
  ∏ t : Fin s, if T t then cubeRatio E F K₀ C hC (a t) (b t) else 1

/-- Sign assignment `ε ∈ {±1}` on cover edges of the Boolean 3-cube `2^{Fin 3}`:
`-1` on the 3 top-layer edges into `Finset.univ`, `+1` on the remaining 9 edges. -/
def b3Sign (_I J : Finset (Fin 3)) : ℤ :=
  if J = Finset.univ then -1 else 1

/-! ## 3. Thurston Height Functions and Interior Flip-Height Poset `P_{m, n}` -/

/-- Checkerboard grid vertex parity `p(r, c) = (r + c) mod 2 ∈ {0, 1}`. -/
def gridParity (r c : ℕ) : ℤ :=
  ((r + c) % 2 : ℕ)

/-- Closed-form minimum Thurston height `h_min(r, c)` on `[0, m] × [0, n]`. -/
def hMin (m n r c : ℕ) : ℤ :=
  max (-2 * min (r : ℤ) (((2 * (m / 2) : ℕ) : ℤ) - r) - gridParity r c)
      (-2 * min (c : ℤ) (((2 * ((n + 1) / 2) : ℕ) : ℤ) - c) + gridParity r c)

/-- Closed-form maximum Thurston height `h_max(r, c)` on `[0, m] × [0, n]`. -/
def hMax (m n r c : ℕ) : ℤ :=
  min (min (2 * (r : ℤ) - gridParity r c)
           (2 * (((2 * ((m + 1) / 2) : ℕ) : ℤ) - r) - gridParity r c))
      (min (2 * (c : ℤ) + gridParity r c)
           (2 * (((2 * (n / 2) : ℕ) : ℤ) - c) + gridParity r c))

/-- Directed Thurston Lipschitz metric `d_Th((r₀, c₀), (r, c))` on `ℤ²`. -/
def dTh (r₀ c₀ r c : ℕ) : ℤ :=
  max (2 * max ((r : ℤ) - r₀) ((r₀ : ℤ) - r) + gridParity r₀ c₀ - gridParity r c)
      (2 * max ((c : ℤ) - c₀) ((c₀ : ℤ) - c) + gridParity r c - gridParity r₀ c₀)

/-- Validity predicate for a checkerboard Thurston height function `h : [0, m] × [0, n] → ℤ`. -/
structure ValidThurstonHeight (m n : ℕ) (h : ℕ → ℕ → ℤ) : Prop where
  top_bd : ∀ c ≤ n, h 0 c = -gridParity 0 c
  left_bd : ∀ r ≤ m, h r 0 = gridParity r 0
  bot_bd : ∀ c ≤ n, h m c = 2 * ((m % 2 : ℕ) : ℤ) - gridParity m c
  right_bd : ∀ r ≤ m, h r n = -2 * ((n % 2 : ℕ) : ℤ) + gridParity r n
  horiz_step : ∀ r ≤ m, ∀ c < n,
    h r (c + 1) - h r c = 2 * gridParity r c - 1 ∨
      h r (c + 1) - h r c = 3 - 6 * gridParity r c
  vert_step : ∀ r < m, ∀ c ≤ n,
    h (r + 1) c - h r c = 1 - 2 * gridParity r c ∨
      h (r + 1) c - h r c = 6 * gridParity r c - 3

/-- Membership predicate for interior flip-height triples `(i, j, ℓ) ∈ P_{m, n}`. -/
def IsDominoElem (m n : ℕ) (x : Fin m × Fin n × Fin m) : Prop :=
  x.1.1 + 1 < m ∧ x.2.1.1 + 1 < n ∧
    hMin m n (x.1.1 + 1) (x.2.1.1 + 1) + 4 * ((x.2.2.1 : ℤ) + 1) ≤
      hMax m n (x.1.1 + 1) (x.2.1.1 + 1)

instance instDecidableIsDominoElem (m n : ℕ) (x : Fin m × Fin n × Fin m) :
    Decidable (IsDominoElem m n x) :=
  inferInstanceAs (Decidable (
    x.1.1 + 1 < m ∧ x.2.1.1 + 1 < n ∧
      hMin m n (x.1.1 + 1) (x.2.1.1 + 1) + 4 * ((x.2.2.1 : ℤ) + 1) ≤
        hMax m n (x.1.1 + 1) (x.2.1.1 + 1)))

/-- Elements of the interior flip-height poset `P_{m, n}` of an `m × n` rectangle. -/
abbrev DominoElem (m n : ℕ) : Type :=
  { x : Fin m × Fin n × Fin m // IsDominoElem m n x }

/-- Thurston height level `H(i, j, ℓ) = h_min(i + 1, j + 1) + 4ℓ` of a flip element. -/
def dominoHeight {m n : ℕ} (x : DominoElem m n) : ℤ :=
  hMin m n (x.1.1.1 + 1) (x.1.2.1.1 + 1) + 4 * (x.1.2.2.1 : ℤ)

/-- Thurston Lipschitz partial order on `DominoElem m n`. -/
def dominoLe (m n : ℕ) (x y : DominoElem m n) : Prop :=
  dTh (x.1.1.1 + 1) (x.1.2.1.1 + 1) (y.1.1.1 + 1) (y.1.2.1.1 + 1) ≤
    dominoHeight y - dominoHeight x

instance instDecidableDominoLe (m n : ℕ) : DecidableRel (dominoLe m n) :=
  fun x y => inferInstanceAs (Decidable (
    dTh (x.1.1.1 + 1) (x.1.2.1.1 + 1) (y.1.1.1 + 1) (y.1.2.1.1 + 1) ≤
      dominoHeight y - dominoHeight x))

/-! ## 4. Board Transposition and Dipole Raising Operators -/

/-- Relational characterization of the board-transpose anti-isomorphism `J = τ(I)` from
`L(m, n)` to `L(n, m)`: `y ∈ J ↔ x ∉ I` for transpose-paired elements `(x, y)` with
`(y_i, y_j) = (x_j, x_i)` and `H(y) = -H(x) - 4`. -/
def IsTransposeIdeal {m n : ℕ}
    (I : LowerIdeal (dominoLe m n)) (J : LowerIdeal (dominoLe n m)) : Prop :=
  ∀ (x : DominoElem m n) (y : DominoElem n m),
    y.1.1.1 = x.1.2.1.1 → y.1.2.1.1 = x.1.1.1 →
      dominoHeight y = -dominoHeight x - 4 → (y ∈ J.1 ↔ x ∉ I.1)

/-- Dipole row moment `X(I) = ∑_{z ∈ I} i_z`. -/
def dipoleX {m n : ℕ} (I : LowerIdeal (dominoLe m n)) : ℤ :=
  ∑ z ∈ I.1, (z.1.1.1 : ℤ)

/-- Dipole column moment `Y(I) = ∑_{z ∈ I} j_z`. -/
def dipoleY {m n : ℕ} (I : LowerIdeal (dominoLe m n)) : ℤ :=
  ∑ z ∈ I.1, (z.1.2.1.1 : ℤ)

/-- Complementary row moment `X̄(I) = ∑_{z ∈ P \ I} i_z`. -/
def dipoleXBar {m n : ℕ} (I : LowerIdeal (dominoLe m n)) : ℤ :=
  ∑ z ∈ Finset.univ \ I.1, (z.1.1.1 : ℤ)

/-- Complementary column moment `Ȳ(I) = ∑_{z ∈ P \ I} j_z`. -/
def dipoleYBar {m n : ℕ} (I : LowerIdeal (dominoLe m n)) : ℤ :=
  ∑ z ∈ Finset.univ \ I.1, (z.1.2.1.1 : ℤ)

/-- Transpose-covariant parameterless integer dipole raising operator `U_tc(m, n)`:
on cover edge `I ⋖ I ∪ {x}`, `(U_tc) J I = 1 + x_i X(I) + x_j Ȳ(J)`. -/
def opUtc (m n : ℕ) :
    Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℤ :=
  fun J I =>
    if IdealCovers I J then
      1 + (∑ x ∈ J.1 \ I.1, (x.1.1.1 : ℤ)) * dipoleX I +
        (∑ x ∈ J.1 \ I.1, (x.1.2.1.1 : ℤ)) * dipoleYBar J
    else 0

/-- Cross-added candidate dipole raising operator `U_naive(m, n)` (`opUsd`):
on cover edge `I ⋖ I ∪ {x}`, `(U_naive) J I = 1 + x_i (X(I) + Ȳ(J)) + x_j (Y(I) + X̄(J))`. -/
def opUsd (m n : ℕ) :
    Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℤ :=
  fun J I =>
    if IdealCovers I J then
      1 + (∑ x ∈ J.1 \ I.1, (x.1.1.1 : ℤ)) * (dipoleX I + dipoleYBar J) +
        (∑ x ∈ J.1 \ I.1, (x.1.2.1.1 : ℤ)) * (dipoleY I + dipoleXBar J)
    else 0

/-! ## 5. Width-3 Markov Words, Ternary Words, Half-Column Poset, and SCDs -/

/-- Signed letter `(t : ℤ) - 2 ∈ {-2, -1, 0, 1, 2}` encoded by `t : Fin 5`. -/
def markovLetter (t : Fin 5) : ℤ :=
  (t.1 : ℤ) - 2

/-- Validity predicate for a width-3 Markov word in `C_3 × C_5^{k-1}`. -/
def IsValidMarkovWord {k : ℕ} (w : Fin k → Fin 5) : Prop :=
  (∀ j : Fin k, if j.1 = 0 then -1 ≤ markovLetter (w j) ∧ markovLetter (w j) ≤ 1
    else -2 ≤ markovLetter (w j) ∧ markovLetter (w j) ≤ 2) ∧
  (∀ j : Fin k, ∀ hj : j.1 + 1 < k,
    (markovLetter (w ⟨j.1 + 1, hj⟩) = -2 → markovLetter (w j) ≤ -1) ∧
    (markovLetter (w ⟨j.1 + 1, hj⟩) = 2 → 1 ≤ markovLetter (w j)))

/-- Width-3 Markov-word subposet `W_k ⊂ C_3 × C_5^{k-1}`. -/
abbrev MarkovWord (k : ℕ) : Type :=
  { w : Fin k → Fin 5 // IsValidMarkovWord w }

/-- Componentwise partial order on `MarkovWord k`. -/
def markovLe {k : ℕ} (u v : MarkovWord k) : Prop :=
  ∀ j : Fin k, markovLetter (u.1 j) ≤ markovLetter (v.1 j)

/-- Grading rank of a Markov word `w ∈ W_k`, equal to `∑_j (w_j + offset_j)`. -/
def markovRank {k : ℕ} (w : MarkovWord k) : ℤ :=
  ∑ j : Fin k, (markovLetter (w.1 j) + if j.1 = 0 then 1 else 2)

/-- Signed ternary letter `(t : ℤ) - 1 ∈ {-1, 0, 1}` encoded by `t : Fin 3`. -/
def ternaryLetter (t : Fin 3) : ℤ :=
  (t.1 : ℤ) - 1

/-- Validity predicate for a width-3 ternary Boolean-fiber word `(m, β)`. -/
def IsValidTernaryWord {k : ℕ} (m : Fin k → Fin 3)
    (β : { j : Fin k // j.1 + 1 < k } → Fin 3) : Prop :=
  ∀ j : { j : Fin k // j.1 + 1 < k },
    (ternaryLetter (β j) = -1 →
      ternaryLetter (m j.1) = -1 ∧ ternaryLetter (m ⟨j.1.1 + 1, j.2⟩) = -1) ∧
    (ternaryLetter (β j) = 1 →
      ternaryLetter (m j.1) = 1 ∧ ternaryLetter (m ⟨j.1.1 + 1, j.2⟩) = 1)

/-- Width-3 ternary Boolean-fiber poset `U_k ⊂ {-1, 0, 1}^{2k - 1}`. -/
abbrev TernaryWord (k : ℕ) : Type :=
  { p : (Fin k → Fin 3) × ({ j : Fin k // j.1 + 1 < k } → Fin 3) //
    IsValidTernaryWord p.1 p.2 }

/-- Componentwise partial order on `TernaryWord k`. -/
def ternaryLe {k : ℕ} (u v : TernaryWord k) : Prop :=
  (∀ j : Fin k, ternaryLetter (u.1.1 j) ≤ ternaryLetter (v.1.1 j)) ∧
  (∀ j : { j : Fin k // j.1 + 1 < k }, ternaryLetter (u.1.2 j) ≤ ternaryLetter (v.1.2 j))

/-- Centered rank `∑ m_j + ∑ β_j` of a ternary word `u ∈ U_k`. -/
def ternaryCenteredRank {k : ℕ} (u : TernaryWord k) : ℤ :=
  (∑ j : Fin k, ternaryLetter (u.1.1 j)) +
    ∑ j : { j : Fin k // j.1 + 1 < k }, ternaryLetter (u.1.2 j)

/-- Membership predicate for the half-column extension poset
`P^{(2)}_k = P_{3, 2k+2} \ {c_k, d_k}` of height `4k`. -/
def IsHalfColumnElem (k : ℕ) (x : Fin 3 × Fin (2 * (k + 1)) × Fin 3) : Prop :=
  IsDominoElem 3 (2 * (k + 1)) x ∧ (x.1.1 = 0 ∨ x.2.1.1 + 1 < 2 * k)

instance instDecidableIsHalfColumnElem (k : ℕ) (x : Fin 3 × Fin (2 * (k + 1)) × Fin 3) :
    Decidable (IsHalfColumnElem k x) :=
  inferInstanceAs (Decidable (IsDominoElem 3 (2 * (k + 1)) x ∧ (x.1.1 = 0 ∨ x.2.1.1 + 1 < 2 * k)))

/-- Half-column extension poset `P^{(2)}_k = P_{3, 2k+2} \ {c_k, d_k}` of height `4k`. -/
abbrev HalfColumnElem (k : ℕ) : Type :=
  { x : Fin 3 × Fin (2 * (k + 1)) × Fin 3 // IsHalfColumnElem k x }

/-- Induced partial order on `HalfColumnElem k`. -/
def halfColumnLe (k : ℕ) (x y : HalfColumnElem k) : Prop :=
  dominoLe 3 (2 * (k + 1)) ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩

instance instDecidableHalfColumnLe (k : ℕ) : DecidableRel (halfColumnLe k) :=
  fun x y => instDecidableDominoLe 3 (2 * (k + 1)) ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩

/-- Reverse rank polynomial `X^{4k} F_k(X⁻¹) = ∑_{I ∈ J(P^{(2)}_k)} X^{4k - |I|}` in `Polynomial ℤ`. -/
noncomputable def halfColumnRevPoly (k : ℕ) : Polynomial ℤ :=
  ∑ I : LowerIdeal (halfColumnLe k), Polynomial.X ^ (4 * k - I.1.card)

/-- Vertical reflection anti-automorphism relation `J = τ(I)` on `L(3, 2k)`:
`y ∈ J` iff the row-flipped plaquette `(1 - y_i, y_j, 0)` does not belong to `I`. -/
def IsDomino3Tau {k : ℕ} (I J : LowerIdeal (dominoLe 3 (2 * k))) : Prop :=
  ∀ (x y : DominoElem 3 (2 * k)),
    x.1.1.1 + y.1.1.1 = 1 → x.1.2.1.1 = y.1.2.1.1 → (y ∈ J.1 ↔ x ∉ I.1)

/-- A symmetric chain in `LowerIdeal le`: a nonempty totally ordered subset spanning every rank
in a symmetric interval `[a, b]` with `a ≤ b` and `a + b = |P|`. -/
def IsSymmetricChain {P : Type} [Fintype P]
    (le : P → P → Prop) (C : Finset (LowerIdeal le)) : Prop :=
  C.Nonempty ∧
  (∀ I ∈ C, ∀ J ∈ C, I.1 ⊆ J.1 ∨ J.1 ⊆ I.1) ∧
  ∃ a b : ℕ, a ≤ b ∧ a + b = Fintype.card P ∧
    (∀ r : ℕ, a ≤ r → r ≤ b → ∃ I ∈ C, I.1.card = r) ∧
    (∀ I ∈ C, a ≤ I.1.card ∧ I.1.card ≤ b)

/-- A symmetric chain decomposition (SCD) partitioning `LowerIdeal le` into disjoint symmetric chains. -/
def IsSCD {P : Type} [Fintype P]
    (le : P → P → Prop) (S : Finset (Finset (LowerIdeal le))) : Prop :=
  (∀ C ∈ S, IsSymmetricChain le C) ∧
  (∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
  (∀ I : LowerIdeal le, ∃ C ∈ S, I ∈ C)

/-- A `τ`-paired symmetric chain decomposition of `L(3, 2k)`: an SCD whose chains are closed under
vertical reflection `τ`. -/
def IsTauPairedSCD {k : ℕ} (S : Finset (Finset (LowerIdeal (dominoLe 3 (2 * k))))) : Prop :=
  IsSCD (dominoLe 3 (2 * k)) S ∧
    ∀ C ∈ S, ∃ C' ∈ S, ∀ I J : LowerIdeal (dominoLe 3 (2 * k)),
      IsDomino3Tau I J → (I ∈ C ↔ J ∈ C')

/-! ## 6. General Square-Rule Solutions, Dipole Variants, and Width-4 Transfer Algebra -/

/-- Multiplicative diamond square-rule predicate `(S)` on edge weights `π` of `LowerIdeal (· ≤ ·)`:
on every 2-cube `K, K+x, K+y, K+x+y` (`x ≠ y` addable to `K`),
`π K (K+x) * π K (K+y) = π (K+y) (K+x+y) * π (K+x) (K+x+y)`. -/
def SatisfiesSquareRule {P : Type} [PartialOrder P] [DecidableEq P] {R : Type} [Mul R]
    (π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R) : Prop :=
  ∀ (K : LowerIdeal (· ≤ · : P → P → Prop)) (x y : P)
    (hxy : ∀ w ∈ ({x, y} : Finset P), IsAddable K w), x ≠ y →
    π K (cubeIdeal K {x, y} hxy {x}) * π K (cubeIdeal K {x, y} hxy {y}) =
      π (cubeIdeal K {x, y} hxy {y}) (cubeIdeal K {x, y} hxy {x, y}) *
        π (cubeIdeal K {x, y} hxy {x}) (cubeIdeal K {x, y} hxy {x, y})

/-- Monomial square-rule parameterization `Φ(f, r)` on cover edges `I ⋖ J` of `LowerIdeal (· ≤ ·)`:
for `J = I ∪ {x}`, `Φ(f, r) I J = f x * ∏_{y ∈ I, y ∥ x} r x y`, and `0` on non-cover pairs. -/
def squareRuleParam {P : Type} [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R]
    (f : P → R) (r : P → P → R)
    (I J : LowerIdeal (· ≤ · : P → P → Prop)) : R :=
  if IdealCovers I J then
    ∏ x ∈ J.1 \ I.1,
      (f x * ∏ y ∈ I.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), r x y)
  else 0

/-- Three-element discrete antichain poset whose Birkhoff lattice `LowerIdeal (· ≤ ·)` is `B_3`. -/
structure B3Elem where
  val : Fin 3
  deriving DecidableEq

instance instFintypeB3Elem : Fintype B3Elem :=
  Fintype.ofEquiv (Fin 3) ⟨B3Elem.mk, B3Elem.val, fun _ => rfl, fun _ => rfl⟩

instance instPartialOrderB3Elem : PartialOrder B3Elem where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

instance instDecidableRelB3Elem : DecidableRel (· ≤ · : B3Elem → B3Elem → Prop) :=
  fun a b => inferInstanceAs (Decidable (a = b))

/-- Sign-flip edge weight on `B_3 = LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)` over any ring `R`:
`-1` on the three top-layer cover edges into `Finset.univ`, and `1` on all other pairs. -/
def b3SignVal (R : Type) [Ring R]
    (_I J : LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)) : R :=
  if J.1 = Finset.univ then -1 else 1

/-- Dipole lower-ideal weight `D(I, J) = x_i X(I) + x_j Y(I)` along `I ⋖ J = I ∪ {x}`. -/
def dipoleD {m n : ℕ} (I J : LowerIdeal (dominoLe m n)) : ℤ :=
  (∑ x ∈ J.1 \ I.1, (x.1.1.1 : ℤ)) * dipoleX I +
    (∑ x ∈ J.1 \ I.1, (x.1.2.1.1 : ℤ)) * dipoleY I

/-- Complementary dipole weight `D̄(I, J) = x_i X̄(J) + x_j Ȳ(J)` along `I ⋖ J = I ∪ {x}`. -/
def dipoleDBar {m n : ℕ} (I J : LowerIdeal (dominoLe m n)) : ℤ :=
  (∑ x ∈ J.1 \ I.1, (x.1.1.1 : ℤ)) * dipoleXBar J +
    (∑ x ∈ J.1 \ I.1, (x.1.2.1.1 : ℤ)) * dipoleYBar J

/-- Basic dipole raising operator `U_dip(m, n)` with cover weight `1 + D(I, J)`. -/
def opUdip (m n : ℕ) :
    Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℤ :=
  fun J I => if IdealCovers I J then 1 + dipoleD I J else 0

/-- Linearly symmetrized dipole raising operator `U_lin(m, n)` with cover weight `1 + D + D̄`. -/
def opUlin (m n : ℕ) :
    Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℤ :=
  fun J I => if IdealCovers I J then 1 + dipoleD I J + dipoleDBar I J else 0

/-- Multiplicatively symmetrized dipole raising operator `U_{sd,×}(m, n)` with cover weight
`(1 + D)(1 + D̄)`. -/
def opUsdx (m n : ℕ) :
    Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℤ :=
  fun J I => if IdealCovers I J then (1 + dipoleD I J) * (1 + dipoleDBar I J) else 0

/-- Quadratically symmetrized dipole raising operator `U_{sd,+}(m, n)` with cover weight
`1 + D^2 + D̄^2`. -/
def opUsdp (m n : ℕ) :
    Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℤ :=
  fun J I => if IdealCovers I J then 1 + dipoleD I J ^ 2 + dipoleDBar I J ^ 2 else 0

/-- Cartan weight on the 12-dimensional Chevalley module `V_1 = [9] ⊕ [3]` (`0..8` for `[9]`,
`9..11` for `[3]`). -/
def v1Weight (i : Fin 12) : ℤ :=
  if i.1 < 9 then 8 - 2 * (i.1 : ℤ) else 2 - 2 * ((i.1 : ℤ) - 9)

/-- Chevalley raising step factor `E_1 e_i = sl2E1Step(i) e_{i - 1}` on `V_1 = [9] ⊕ [3]`. -/
def sl2E1Step (i : ℕ) : ℤ :=
  if i < 9 then (i : ℤ) * (9 - (i : ℤ)) else ((i : ℤ) - 9) * (12 - (i : ℤ))

/-- Chevalley raising matrix `E_1` on `V_1 = [9] ⊕ [3]`. -/
def sl2E1 : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j => if i.1 + 1 = j.1 ∧ i.1 ≠ 8 ∧ i.1 ≠ 11 then sl2E1Step j.1 else 0

/-- Chevalley lowering matrix `F_1` on `V_1 = [9] ⊕ [3]`. -/
def sl2F1 : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j => if j.1 + 1 = i.1 ∧ j.1 ≠ 8 ∧ j.1 ≠ 11 then 1 else 0

/-- Chevalley Cartan matrix `H_1` on `V_1 = [9] ⊕ [3]`. -/
def sl2H1 : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j => if i = j then v1Weight i else 0

/-- Tensor-product lowering action `F_2 = F_1 ⊗ I + I ⊗ F_1` on `V_1^{⊗2}`. -/
def applyF2 {K : Type} [CommRing K] (u : Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12) : K :=
  (if p.1.1 ≠ 0 ∧ p.1.1 ≠ 9 then
      u (⟨p.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.1 1) p.1.2⟩, p.2)
    else 0) +
  (if p.2.1 ≠ 0 ∧ p.2.1 ≠ 9 then
      u (p.1, ⟨p.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 1) p.2.2⟩)
    else 0)

/-- Iterated lowering action `F_2^r` on `V_1^{⊗2}`. -/
def iterF2 {K : Type} [CommRing K] : ℕ → (Fin 12 × Fin 12 → K) → (Fin 12 × Fin 12 → K)
  | 0, u => u
  | r + 1, u => applyF2 (iterF2 r u)

/-- Tensor-product raising action `E_3 = E_1 ⊗ I ⊗ I + I ⊗ E_1 ⊗ I + I ⊗ I ⊗ E_1` on `V_1^{⊗3}`. -/
def applyE3 {K : Type} [CommRing K] (t : Fin 12 × Fin 12 × Fin 12 → K)
    (p : Fin 12 × Fin 12 × Fin 12) : K :=
  (if h1 : p.1.1 ≠ 8 ∧ p.1.1 + 1 < 12 then
      (sl2E1Step (p.1.1 + 1) : K) * t (⟨p.1.1 + 1, h1.2⟩, p.2.1, p.2.2)
    else 0) +
  (if h2 : p.2.1.1 ≠ 8 ∧ p.2.1.1 + 1 < 12 then
      (sl2E1Step (p.2.1.1 + 1) : K) * t (p.1, ⟨p.2.1.1 + 1, h2.2⟩, p.2.2)
    else 0) +
  (if h3 : p.2.2.1 ≠ 8 ∧ p.2.2.1 + 1 < 12 then
      (sl2E1Step (p.2.2.1 + 1) : K) * t (p.1, p.2.1, ⟨p.2.2.1 + 1, h3.2⟩)
    else 0)

/-- Explicit weight-12 coordinate tensor `relHW13` in `Fin 12 × Fin 12 → K` (used in `transferGen11`). -/
def relHW13 {K : Type} [CommRing K] (p : Fin 12 × Fin 12) : K :=
  match p.1.1, p.2.1 with
  | 0, 2 => 4
  | 1, 1 => -7
  | 2, 0 => 4
  | _, _ => 0

/-- Parameterized weight-10 explicit coordinate tensor `relHW11` in `Fin 12 × Fin 12 → K` (used in `transferGen11`). -/
def relHW11 {K : Type} [CommRing K] (a0 a1 a2 : K) (p : Fin 12 × Fin 12) : K :=
  match p.1.1, p.2.1 with
  | 0, 3 => -4 * a0
  | 1, 2 => 9 * a0
  | 2, 1 => -9 * a0
  | 3, 0 => 4 * a0
  | 0, 9 => a1
  | 9, 0 => a2
  | _, _ => 0

/-- Parameterized weight-6 explicit coordinate tensor `relHW7` in `Fin 12 × Fin 12 → K` (used in `transferGen11`). -/
def relHW7 {K : Type} [CommRing K] (b0 b1 b2 : K) (p : Fin 12 × Fin 12) : K :=
  match p.1.1, p.2.1 with
  | 0, 5 => -14 * b0
  | 1, 4 => 35 * b0
  | 2, 3 => -50 * b0
  | 3, 2 => 50 * b0
  | 4, 1 => -35 * b0
  | 5, 0 => 14 * b0
  | 0, 11 => 28 * b1
  | 1, 10 => -7 * b1
  | 2, 9 => b1
  | 9, 2 => b2
  | 10, 1 => -7 * b2
  | 11, 0 => 28 * b2
  | _, _ => 0

/-- Parameterized weight-4 explicit coordinate tensor `relHW5` in `Fin 12 × Fin 12 → K` (used in `transferGen11`). -/
def relHW5 {K : Type} [CommRing K] (c0 c1 : K) (p : Fin 12 × Fin 12) : K :=
  match p.1.1, p.2.1 with
  | 0, 6 => 28 * c0
  | 1, 5 => -63 * c0
  | 2, 4 => 90 * c0
  | 3, 3 => -100 * c0
  | 4, 2 => 90 * c0
  | 5, 1 => -63 * c0
  | 6, 0 => 28 * c0
  | 9, 9 => c1
  | _, _ => 0

/-- Coordinate contraction `tensorCG_RV` into `Fin 12 × Fin 12 × Fin 12 → K` from `(r, v_idx, coeff)` triples acting on the first two coordinates via `iterF2`. -/
def tensorCG_RV {K : Type} [CommRing K] (terms : List (ℕ × ℕ × ℤ))
    (u : Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) : K :=
  (terms.map (fun t =>
    if p.2.2.1 = t.2.1 then (t.2.2 : K) * iterF2 t.1 u (p.1, p.2.1) else 0)).sum

/-- Coordinate contraction `tensorCG_VR` into `Fin 12 × Fin 12 × Fin 12 → K` from `(v_idx, r, coeff)` triples acting on the last two coordinates via `iterF2`. -/
def tensorCG_VR {K : Type} [CommRing K] (terms : List (ℕ × ℕ × ℤ))
    (u : Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) : K :=
  (terms.map (fun t =>
    if p.1.1 = t.1 then (t.2.2 : K) * iterF2 t.2.1 u (p.2.1, p.2.2) else 0)).sum

/-- Twelve explicit coordinate tensors `transferGen11` in `Fin 12 × Fin 12 × Fin 12 → K`
(`0..5` via `tensorCG_RV` and `6..11` via `tensorCG_VR` from `relHW13`, `relHW11`, `relHW7`,
`relHW5`; the proof of `transfer_no_invariant_ideal` finds such a family in the degree-3 part of
every invariant ideal of `T(V_1)` whose quotient has the target characters in degrees 1 and 2). -/
def transferGen11 {K : Type} [CommRing K]
    (a0 a1 a2 b0 b1 b2 c0 c1 : K) (g : Fin 12) :
    Fin 12 × Fin 12 × Fin 12 → K :=
  match g.1 with
  | 0 => tensorCG_RV [(0, 5, -99), (1, 4, 165), (2, 3, -150), (3, 2, 90), (4, 1, -35), (5, 0, 7)]
      relHW13
  | 1 => tensorCG_RV [(0, 11, 66), (1, 10, -11), (2, 9, 1)] relHW13
  | 2 => tensorCG_RV [(0, 4, 6), (1, 3, -12), (2, 2, 12), (3, 1, -7), (4, 0, 2)]
      (relHW11 a0 a1 a2)
  | 3 => tensorCG_RV [(0, 10, -5), (1, 9, 1)] (relHW11 a0 a1 a2)
  | 4 => tensorCG_RV [(0, 2, 15), (1, 1, -35), (2, 0, 28)] (relHW7 b0 b1 b2)
  | 5 => tensorCG_RV [(0, 1, -1), (1, 0, 2)] (relHW5 c0 c1)
  | 6 => tensorCG_VR [(0, 5, -7), (1, 4, 35), (2, 3, -90), (3, 2, 150), (4, 1, -165), (5, 0, 99)]
      relHW13
  | 7 => tensorCG_VR [(9, 2, 1), (10, 1, -11), (11, 0, 66)] relHW13
  | 8 => tensorCG_VR [(0, 4, 2), (1, 3, -7), (2, 2, 12), (3, 1, -12), (4, 0, 6)]
      (relHW11 a0 a1 a2)
  | 9 => tensorCG_VR [(9, 1, -1), (10, 0, 5)] (relHW11 a0 a1 a2)
  | 10 => tensorCG_VR [(0, 2, 28), (1, 1, -35), (2, 0, 15)] (relHW7 b0 b1 b2)
  | _ => tensorCG_VR [(0, 1, -2), (1, 0, 1)] (relHW5 c0 c1)

/-- Clebsch–Gordan multiplicity of `[d]` in `[d₁] ⊗ [d₂]` (subtraction-free `ℕ` inequalities). -/
def cgMult (d₁ d₂ d : ℕ) : ℤ :=
  if 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d ∧
      d + 1 ≤ d₁ + d₂ ∧ d₂ + 1 ≤ d + d₁ ∧ d₁ + 1 ≤ d + d₂ ∧
      (d₁ + d₂ + d) % 2 = 1 then 1 else 0

/-- Finite `sl_2` character product `(a * b)(d)` truncated to dimensions `< N`. -/
def sl2CharMul (N : ℕ) (a b : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ d₁ ∈ Finset.range N, ∑ d₂ ∈ Finset.range N, a d₁ * b d₂ * cgMult d₁ d₂ d

/-- Dimension `∑_{d < N} d * a(d)` of a finite `sl_2` virtual character. -/
def sl2CharDim (N : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ d ∈ Finset.range N, (d : ℤ) * a d

/-- Target degree-1 character table `transferV1 = [9] + [3]`. -/
def transferV1 (d : ℕ) : ℤ :=
  if d = 9 ∨ d = 3 then 1 else 0

/-- Recurrence coefficient table `transferQ1 = [9] + [3] - [1]` used to define hypothetical target character tables `c_0..c_4` and `h_0..h_4`. -/
def transferQ1 (d : ℕ) : ℤ :=
  if d = 9 ∨ d = 3 then 1 else if d = 1 then -1 else 0

/-- Recurrence coefficient table `transferQ2 = [7]^2 - 2[9] - 2[3]` used to define hypothetical target character tables `c_0..c_4` and `h_0..h_4`. -/
def transferQ2 (d : ℕ) : ℤ :=
  cgMult 7 7 d - (if d = 9 ∨ d = 3 then 2 else 0)

/-- Explicit character table `transferSym2V1 = [17] + [13] + [11] + 2[9] + [7] + 2[5] + 2[1]`. -/
def transferSym2V1 (d : ℕ) : ℤ :=
  match d with
  | 17 | 13 | 11 | 7 => 1
  | 9 | 5 | 1 => 2
  | _ => 0

/-! ## 6b. Thurston Height-to-Ideal Bijection and Complex Square-Rule Solution Group -/

/-- Layer-threshold map `Ψ(h) = {(i, j, ℓ) ∈ P_{m, n} : H(i, j, ℓ) + 4 ≤ h(i + 1, j + 1)}`. -/
def thurstonToIdealSet (m n : ℕ) (h : ℕ → ℕ → ℤ) : Finset (DominoElem m n) :=
  Finset.univ.filter (fun x : DominoElem m n =>
    dominoHeight x + 4 ≤ h (x.1.1.1 + 1) (x.1.2.1.1 + 1))

/-- Height reconstruction map `Φ(I)(r, c) = h_min(r, c) + 4 |{ℓ : (r - 1, c - 1, ℓ) ∈ I}|`
(automatically equal to `h_min(r, c)` on boundary vertices since interior flips have
`1 ≤ i + 1 < m` and `1 ≤ j + 1 < n`). -/
def idealToThurston (m n : ℕ) (I : LowerIdeal (dominoLe m n)) (r c : ℕ) : ℤ :=
  hMin m n r c +
    4 * ((I.1.filter (fun x : DominoElem m n =>
      x.1.1.1 + 1 = r ∧ x.1.2.1.1 + 1 = c)).card : ℤ)

/-- Extension of a finite-grid height function `h : Fin (m + 1) → Fin (n + 1) → ℤ` to `ℕ → ℕ → ℤ`
(equal to `h` on `[0, m] × [0, n]` and `0` outside). -/
def extendGridHeight {m n : ℕ} (h : Fin (m + 1) → Fin (n + 1) → ℤ) (r c : ℕ) : ℤ :=
  if hr : r ≤ m then
    if hc : c ≤ n then
      h ⟨r, Nat.lt_succ_of_le hr⟩ ⟨c, Nat.lt_succ_of_le hc⟩
    else 0
  else 0

/-- Valid checkerboard Thurston height functions on the finite grid `[0, m] × [0, n]`. -/
abbrev ThurstonHeightGrid (m n : ℕ) : Type :=
  { h : Fin (m + 1) → Fin (n + 1) → ℤ // ValidThurstonHeight m n (extendGridHeight h) }

instance instDecidableStrictRel {P : Type} {le : P → P → Prop} [DecidableRel le] (x y : P) :
    Decidable (StrictRel le x y) :=
  inferInstanceAs (Decidable (le x y ∧ ¬ le y x))

instance instDecidableIsAddable {P : Type} [Fintype P] [DecidableEq P]
    {le : P → P → Prop} [DecidableRel le] (I : LowerIdeal le) (x : P) :
    Decidable (IsAddable I x) :=
  inferInstanceAs (Decidable (x ∉ I.1 ∧ ∀ y : P, StrictRel le y x → y ∈ I.1))

/-- Directed Hasse cover edges `E(J(P))` of `LowerIdeal (· ≤ · : P → P → Prop)`. -/
abbrev CoverEdge (P : Type) [PartialOrder P] [DecidableEq P] : Type :=
  { e : LowerIdeal (· ≤ · : P → P → Prop) × LowerIdeal (· ≤ · : P → P → Prop) //
    IdealCovers e.1 e.2 }

/-- Predicate for a Boolean 2-cube (diamond) `(K, x, y)` in `J(P)` with distinct addable `x, y`. -/
def IsSquareDiamond {P : Type} [PartialOrder P]
    (d : LowerIdeal (· ≤ · : P → P → Prop) × P × P) : Prop :=
  IsAddable d.1 d.2.1 ∧ IsAddable d.1 d.2.2 ∧ d.2.1 ≠ d.2.2

instance instDecidableIsSquareDiamond {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (d : LowerIdeal (· ≤ · : P → P → Prop) × P × P) :
    Decidable (IsSquareDiamond d) :=
  inferInstanceAs (Decidable (IsAddable d.1 d.2.1 ∧ IsAddable d.1 d.2.2 ∧ d.2.1 ≠ d.2.2))

/-- Type of Boolean 2-cubes (diamonds) `(K, x, y)` in `J(P)`. -/
abbrev SquareDiamond (P : Type) [PartialOrder P] : Type :=
  { d : LowerIdeal (· ≤ · : P → P → Prop) × P × P // IsSquareDiamond d }

/-- Predicate for an unordered incomparable pair `{x, y} ⊆ P` (`x ∥ y`). -/
def IsIncompPair {P : Type} [PartialOrder P] (s : Finset P) : Prop :=
  s.card = 2 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ x ≤ y ∧ ¬ y ≤ x

instance instDecidableIsIncompPair {P : Type} [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (s : Finset P) :
    Decidable (IsIncompPair s) :=
  inferInstanceAs (Decidable (s.card = 2 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ x ≤ y ∧ ¬ y ≤ x))

/-- Unordered incomparable pairs `Inc(P) = {{x, y} ⊆ P : x ∥ y}`. -/
abbrev IncompPair (P : Type) [PartialOrder P] : Type :=
  { s : Finset P // IsIncompPair s }

/-- Integer incidence matrix `M(S)` of the multiplicative square-rule equations `(S)`:
row `(K, x, y)` has `+1` on `(K, K + x)` and `(K, K + y)`, `-1` on `(K + x, K + x + y)` and
`(K + y, K + x + y)`, and `0` elsewhere. -/
def squareRuleMatrix (P : Type) [PartialOrder P] [DecidableEq P] :
    Matrix (SquareDiamond P) (CoverEdge P) ℤ :=
  fun d e =>
    if e.1.1.1 = d.1.1.1 ∧
        (e.1.2.1 = insert d.1.2.1 d.1.1.1 ∨ e.1.2.1 = insert d.1.2.2 d.1.1.1) then 1
    else if (e.1.1.1 = insert d.1.2.1 d.1.1.1 ∨ e.1.1.1 = insert d.1.2.2 d.1.1.1) ∧
        e.1.2.1 = insert d.1.2.1 (insert d.1.2.2 d.1.1.1) then -1
    else 0

/-- Complex cover-edge solution predicate for the multiplicative square rule `(S)` on `J(P)`. -/
def IsSquareRuleSol (P : Type) [PartialOrder P] [DecidableEq P]
    (π : CoverEdge P → ℂˣ) : Prop :=
  ∀ (d : SquareDiamond P) (e₁ e₂ e₃ e₄ : CoverEdge P),
    e₁.1.1.1 = d.1.1.1 → e₁.1.2.1 = insert d.1.2.1 d.1.1.1 →
    e₂.1.1.1 = d.1.1.1 → e₂.1.2.1 = insert d.1.2.2 d.1.1.1 →
    e₃.1.1.1 = insert d.1.2.1 d.1.1.1 →
      e₃.1.2.1 = insert d.1.2.1 (insert d.1.2.2 d.1.1.1) →
    e₄.1.1.1 = insert d.1.2.2 d.1.1.1 →
      e₄.1.2.1 = insert d.1.2.1 (insert d.1.2.2 d.1.1.1) →
    π e₁ * π e₂ = π e₃ * π e₄

/-- Complex multiplicative solution group `G = {π ∈ (ℂˣ)^E : (S)}` of the diamond square rule. -/
def squareRuleGroup (P : Type) [PartialOrder P] [DecidableEq P] :
    Subgroup (CoverEdge P → ℂˣ) where
  carrier := { π | IsSquareRuleSol P π }
  one_mem' := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  mul_mem' := fun {a b} ha hb d e₁ e₂ e₃ e₄ h1a h1b h2a h2b h3a h3b h4a h4b =>
    ((mul_mul_mul_comm (a e₁) (b e₁) (a e₂) (b e₂)).trans
      (congrArg₂ (· * ·)
        (ha d e₁ e₂ e₃ e₄ h1a h1b h2a h2b h3a h3b h4a h4b)
        (hb d e₁ e₂ e₃ e₄ h1a h1b h2a h2b h3a h3b h4a h4b))).trans
      (mul_mul_mul_comm (a e₃) (b e₃) (a e₄) (b e₄)).symm
  inv_mem' := fun {a} ha d e₁ e₂ e₃ e₄ h1a h1b h2a h2b h3a h3b h4a h4b =>
    ((_root_.mul_inv (a e₁) (a e₂)).symm.trans
      (congrArg Inv.inv (ha d e₁ e₂ e₃ e₄ h1a h1b h2a h2b h3a h3b h4a h4b))).trans
      (_root_.mul_inv (a e₃) (a e₄))

/-- Monomial square-rule parameterization `Φ(f, r)` evaluated directly in `ℂˣ` on cover edges. -/
def squareRuleParamUnits {P : Type} [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (f : P → ℂˣ) (r : P → P → ℂˣ) (e : CoverEdge P) : ℂˣ :=
  ∏ x ∈ e.1.2.1 \ e.1.1.1,
    (f x * ∏ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), r x y)

/-- Membership predicate for the parameterized complex torus `T = im(Φ_{ℂˣ}) ⊆ (ℂˣ)^E`. -/
def InSquareRuleTorus (P : Type) [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (π : CoverEdge P → ℂˣ) : Prop :=
  ∃ (f : P → ℂˣ) (r : P → P → ℂˣ),
    (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y * r y x = 1) ∧
    ∀ e : CoverEdge P, π e = squareRuleParamUnits f r e

/-! ### 6c. Local Degree-1 Laurent Cone and Abstract Five-Slice Fiber Model `markovFiberSet m p` -/

/-- Maximal-element predicate `x ∈ max(I)` for an order ideal `I ∈ J(P, le)`. -/
def IsIdealMax {P : Type} {le : P → P → Prop} (I : LowerIdeal le) (x : P) : Prop :=
  x ∈ I.1 ∧ ∀ y ∈ I.1, ¬ StrictRel le x y

instance instDecidableIsIdealMax {P : Type} [DecidableEq P]
    {le : P → P → Prop} [DecidableRel le] (I : LowerIdeal le) (x : P) :
    Decidable (IsIdealMax I x) :=
  inferInstanceAs (Decidable (x ∈ I.1 ∧ ∀ y ∈ I.1, ¬ StrictRel le x y))

/-- Skew-symmetric exponent table of a single ratio variable `r_{a, b}` (`+1` at `(a, b)`,
`-1` at `(b, a)` when `a ∥ b`, and `0` otherwise). -/
def singleRatioExp {P : Type} [DecidableEq P] (le : P → P → Prop) [DecidableRel le]
    (a b : P) : P → P → ℤ :=
  fun u v =>
    if ¬ le a b ∧ ¬ le b a then
      if u = a ∧ v = b then 1 else if u = b ∧ v = a then -1 else 0
    else 0

/-- Skew-symmetric ratio-monomial exponent table of `∏_{y ∈ I, y ∥ x} r_{x, y}` along an ideal
boundary step at `(I, x)` (`+1` at `(x, y)` and `-1` at `(y, x)` for each `y ∈ I` with `y ∥ x`). -/
def edgeRatioExp {P : Type} [DecidableEq P] (le : P → P → Prop) [DecidableRel le]
    (I : LowerIdeal le) (x : P) : P → P → ℤ :=
  fun u v =>
    if ¬ le u v ∧ ¬ le v u then
      if u = x ∧ v ∈ I.1 then 1 else if v = x ∧ u ∈ I.1 then -1 else 0
    else 0

/-- Allowed ratio-only local Laurent multipliers `m` at order ideal `I`:
(1) the identity `m = 0`;
(2) the inverse `-edgeRatioExp le I x` of the ratio factor (`r`-part only, excluding `f(x)^{-1}`)
    of any row monomial (`x ∈ max(I) ∪ addable(I)`); or
(3) a single ratio variable `r_{a, b}` (or its inverse `r_{b, a}`) for an incomparable pair
    `a ∥ b` in the local element set `I ∪ addable(I)`. -/
def IsLocalLaurentMult {P : Type} [DecidableEq P] (le : P → P → Prop) [DecidableRel le]
    (I : LowerIdeal le) (m : P → P → ℤ) : Prop :=
  (m = fun _ _ => 0) ∨
  (∃ x : P, (IsIdealMax I x ∨ IsAddable I x) ∧ m = fun u v => -edgeRatioExp le I x u v) ∨
  (∃ a b : P, (a ∈ I.1 ∨ IsAddable I a) ∧ (b ∈ I.1 ∨ IsAddable I b) ∧
    ¬ le a b ∧ ¬ le b a ∧ m = singleRatioExp le a b)

/-- Coefficient of degree-`≤ 1` Laurent monomial `μ = (t, e)` in the shifted conservation row
`m · (Δ_Φ(I) + |P| - 2|I|)` at ideal `I` with ratio-monomial multiplier `m`. -/
def localLaurentCoeff {P : Type} [Fintype P] [DecidableEq P]
    (le : P → P → Prop) [DecidableRel le]
    (I : LowerIdeal le) (m : P → P → ℤ) (μ : Option P × (P → P → ℤ)) : ℤ :=
  match μ.1 with
  | some x =>
      if ∀ a b : P, μ.2 a b = m a b + edgeRatioExp le I x a b then
        if IsIdealMax I x then 1 else if IsAddable I x then -1 else 0
      else 0
  | none =>
      if ∀ a b : P, μ.2 a b = m a b then (Fintype.card P : ℤ) - 2 * (I.1.card : ℤ) else 0

/-- Pairing of the shifted conservation row `m · (Δ_Φ(I) + |P| - 2|I|)` against an arbitrary
monomial functional `v : Option P × (P → P → ℤ) → R`. -/
def localLaurentRowEval {P : Type} [Fintype P] [DecidableEq P]
    (le : P → P → Prop) [DecidableRel le] {R : Type} [CommRing R]
    (I : LowerIdeal le) (m : P → P → ℤ)
    (v : Option P × (P → P → ℤ) → R) : R :=
  (∑ x ∈ Finset.univ.filter (fun x : P => IsIdealMax I x),
    v (some x, fun a b => m a b + edgeRatioExp le I x a b)) -
  (∑ w ∈ Finset.univ.filter (fun w : P => IsAddable I w),
    v (some w, fun a b => m a b + edgeRatioExp le I w a b)) +
  (((Fintype.card P : ℤ) - 2 * (I.1.card : ℤ) : ℤ) : R) * v (none, m)

/-- Membership predicate for the abstract five-slice graded poset model `markovFiberSet m p`
(`0 ≤ p ≤ m`): integer pairs `(r, y) ∈ [-m, m] × [-2, 2]` with `y ≥ -1 - 1_{r < -m + p}` and
`y ≤ 1 + 1_{r > m - p}`. The one-step extension fiber `Φ(B(m, p))` of a balanced
symmetric chain of Markov words is order-isomorphic to this model, with equal centered ranks
(`balancedChain_extension_orderIso`). -/
def IsMarkovFiberElem (m p : ℕ) (x : ℤ × ℤ) : Prop :=
  -(m : ℤ) ≤ x.1 ∧ x.1 ≤ (m : ℤ) ∧
  (if x.1 < -(m : ℤ) + (p : ℤ) then (-2 : ℤ) else -1) ≤ x.2 ∧
  x.2 ≤ (if (m : ℤ) - (p : ℤ) < x.1 then (2 : ℤ) else 1)

instance instDecidableIsMarkovFiberElem (m p : ℕ) (x : ℤ × ℤ) :
    Decidable (IsMarkovFiberElem m p x) :=
  inferInstanceAs (Decidable (
    -(m : ℤ) ≤ x.1 ∧ x.1 ≤ (m : ℤ) ∧
    (if x.1 < -(m : ℤ) + (p : ℤ) then (-2 : ℤ) else -1) ≤ x.2 ∧
    x.2 ≤ (if (m : ℤ) - (p : ℤ) < x.1 then (2 : ℤ) else 1)))

/-- Finite set of elements of the abstract five-slice graded poset model `markovFiberSet m p`
inside `ℤ × ℤ`. -/
def markovFiberSet (m p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.product (Finset.Icc (-(m : ℤ)) (m : ℤ)) (Finset.Icc (-2 : ℤ) 2)).filter
    (fun x => IsMarkovFiberElem m p x)

/-- Componentwise partial order `(r₁, y₁) ≤ (r₂, y₂)` on `markovFiberSet m p`. -/
def markovFiberLe (x y : ℤ × ℤ) : Prop :=
  x.1 ≤ y.1 ∧ x.2 ≤ y.2

/-- Centered rank `r + y` of an element `(r, y) ∈ markovFiberSet m p`. -/
def markovFiberRank (x : ℤ × ℤ) : ℤ :=
  x.1 + x.2

/-- Cardinality `d_s = |{(r, y) ∈ markovFiberSet m p : r + y = s}|` of centered rank level `s`. -/
def markovFiberLevelCard (m p : ℕ) (s : ℤ) : ℕ :=
  ((markovFiberSet m p).filter (fun x => markovFiberRank x = s)).card

/-- Rank unimodality of the five-slice model `markovFiberSet m p`: there exists a peak `s₀ : ℤ`
such that `d_s` is weakly increasing for `s ≤ s₀` and weakly decreasing for `s ≥ s₀`. -/
def IsMarkovFiberUnimodal (m p : ℕ) : Prop :=
  ∃ s₀ : ℤ,
    (∀ a b : ℤ, a ≤ b → b ≤ s₀ → markovFiberLevelCard m p a ≤ markovFiberLevelCard m p b) ∧
    (∀ a b : ℤ, s₀ ≤ a → a ≤ b → markovFiberLevelCard m p b ≤ markovFiberLevelCard m p a)

/-- An intra-fiber symmetric chain in `markovFiberSet m p`: a nonempty subset
`C ⊆ markovFiberSet m p` that is totally ordered componentwise and spans every integer rank in a
centered symmetric interval `[-L, L]` (so consecutive elements automatically differ by a cover
step `(1, 0)` or `(0, 1)`). -/
def IsMarkovFiberSymChain (m p : ℕ) (C : Finset (ℤ × ℤ)) : Prop :=
  C.Nonempty ∧
  C ⊆ markovFiberSet m p ∧
  (∀ x ∈ C, ∀ y ∈ C, markovFiberLe x y ∨ markovFiberLe y x) ∧
  ∃ L : ℕ,
    (∀ s : ℤ, -(L : ℤ) ≤ s → s ≤ (L : ℤ) → ∃ x ∈ C, markovFiberRank x = s) ∧
    (∀ x ∈ C, -(L : ℤ) ≤ markovFiberRank x ∧ markovFiberRank x ≤ (L : ℤ))

/-- An intra-fiber symmetric chain decomposition (SCD) partitioning `markovFiberSet m p` into
pairwise disjoint intra-fiber symmetric chains. -/
def IsMarkovFiberSCD (m p : ℕ) (S : Finset (Finset (ℤ × ℤ))) : Prop :=
  (∀ C ∈ S, IsMarkovFiberSymChain m p C) ∧
  (∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
  (∀ x ∈ markovFiberSet m p, ∃ C ∈ S, x ∈ C)

end DominoLefschetz.Statement
