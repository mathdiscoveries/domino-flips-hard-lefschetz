/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
set_option autoImplicit false
/-!
# Palomar Challenge: Rectangular Domino Flip Lattices (Width `≥ 3`) Standalone statement-first specification of all 68 compared theorems for rectangular domino flip lattices `L(m, n) = J(P_{m, n})` (`m, n ≥ 3`, `mn` even, and `k ≥ 2` for `3 × 2k`):
- Track 1: Thurston minimum height `h_min` (Lemma 18), universally quantified finite-grid Thurston height-to-ideal order isomorphism `ThurstonHeightGrid m n ≃ LowerIdeal (dominoLe m n)` (Proposition 19), minimal-element opposite covers, abstract diamond-kill criterion (Lemma 21), universal plain Hasse-supported and weighted down-cover-supported `sl_2` no-go over `ℚ`, coboundary gauge conjugacy, and nontrivial-commutative-ring unit-weighted plaquette Hard Lefschetz failure on `L(4, 4)`.
- Track 2: Universal `2s`-cube positive cancellation identity and sign obstruction (for cover-supported `sl_2` triples with centered rank Cartan `H` and strictly positive cover edge products), `4 × 4` strictly positive cover-supported `sl_2` no-go, explicit rational `{2, 5, 6}` positive witness and signed nonzero-integer `{-8, -2, 2, 6, 8, 18}` witness on `3 × 4`, general `(S)`-solution squared 3-cube cross-ratio invariance, `B_3` 2-torsion sharpness and non-liftability, universal exponent-2 `Φ` factorization bridge (plus positive isomorphism, vanishing of 2-torsion on full-support lifts, elementary complex group decomposition `G ≃* T × (ℤ/2ℤ)^t ≃* (ℂˣ)^d × (ℤ/2ℤ)^t`, the exponent formula `t = |J(P)| - 1 - |P| - |Inc(P)|` for every finite poset, and its values on `B_3` and six boards), all-`L(2a, 2b)` (`2 ≤ a < b`) rank-1 asymmetry and fixed-Cartan characteristic-zero `sl_2` no-go, exact width `width(P_{3, 2k}) = k` (ruling out 4-cubes on `3 × 6`), and degree-1 local Laurent cone certificates (`L(3, 6)` `2,447 × 1,153` Gordan dual obstruction vs. `L(4, 4)` 14-term primal certificate of weight `8`).
- Track 3: All-`(m, n)` transpose duality, even-square rank symmetry, dipole moment swap `D ↔ D̄`, exact transpose covariance of `U_tc`, `U_{sd,×}`, and `U_{sd,+}`, coboundary collapse and `L(4, 4)` Hard Lefschetz failure of `U_lin`, and exact discrepancy / `3 × 4` refutations of `U_naive` and `U_dip`.
- Track 4: Width-3 Markov-word and ternary-word graded order isomorphisms, exact lower-ideal cardinality recurrence and counts through `3 × 16` (`|L(3, 16)| = 29,681`; interpreted as planar domino tiling counts via Thurston's external matching-to-height correspondence), second-order `q`-recurrence (Lemma 22), unconditional all-`k ≥ 2` rank-unimodality of `L(3, 2k)`, half-column rank-symmetry defect `q^{2k+1} - q^{2k-1}`, half-column Cartan trace `Tr(H) = 2` over any commutative ring `R`, arbitrary-matrix half-column `sl_2` commutator no-go over commutative rings `R` with `(2 : R) ≠ 0` (in characteristic `2`, `H = 0` allows `E = F = 0`), ring-free half-column SCD no-go, all-`k ≥ 2` negation-paired (`τ`-paired) SCD impossibility on `L(3, 2k)`, and universal `0 ≤ p ≤ m` unimodality / intra-fiber SCD classification (`p ≤ 3`, Proposition 13) for the five-slice graded poset model `markovFiberSet m p`, together with the rank-preserving order isomorphism from the one-step extension fiber of every balanced symmetric chain of Markov words onto this model and the same classification for the extension fiber itself.
- Track 5: Explicit Chevalley `sl_2` matrix identities on `Fin 12` (`sl2E1`, `sl2F1`, `sl2H1`), weight-10 support and `applyE3 = 0` annihilation plus chart-free rank-12 linear independence over every characteristic-zero integral domain at every parameter tuple with all three coordinate blocks `(a0, a1, a2)`, `(b0, b1, b2)`, `(c0, c1)` nonzero for the twelve explicit coordinate tensors `transferGen11`, and exact finite `sl2CharMul 36` recurrence, dimensions, positive excess (`48`) over `transferSym2V1`, and degree-4 entries for the degree 0–4 hypothetical target character tables `c_0..c_4` and `h_0..h_4`; for both series, the nonexistence of an `sl_2(ℂ)`-invariant two-sided ideal of `T(V_1)` whose quotient has the target characters in degrees 1, 2, 3, and its extension to the algebras `T(V_1 ⊕ W_2)` for the modules `W_2` listed in the statements. Every definition below is pure term-mode (zero tactic blocks, zero `sorry`). All 68 compared theorems are proved with identical names, types, and kernel definitions in `Solution.lean` (`DominoLefschetz`). Generated and checked by AI systems.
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
def IdealCovers {P : Type} [DecidableEq P] {le : P → P → Prop} (I J : LowerIdeal le) : Prop :=
  I.1 ⊂ J.1 ∧ J.1.card = I.1.card + 1
instance instDecidableIdealCovers {P : Type} [DecidableEq P] {le : P → P → Prop} :
    DecidableRel (@IdealCovers P _ le) :=
  fun I J => inferInstanceAs (Decidable (I.1 ⊂ J.1 ∧ J.1.card = I.1.card + 1))
/-- Minimal-exterior element `x ∈ min(P \ I)`: `x ∉ I` and every `y < x` lies in `I`. -/
def IsAddable {P : Type} {le : P → P → Prop} (I : LowerIdeal le) (x : P) : Prop :=
  x ∉ I.1 ∧ ∀ y : P, StrictRel le y x → y ∈ I.1
/-- Cardinality `d_r = |{I ∈ J(P, le) : |I| = r}|` of rank level `r`. -/
def levelCard {P : Type} [Fintype P] [DecidableEq P] (le : P → P → Prop) [DecidableRel le] (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun I : LowerIdeal le => I.1.card = r)).card
/-- Rank-generating polynomial `∑_{I ∈ J(P, le)} X^{|I|}` in `Polynomial ℤ`. -/
noncomputable def rankPoly {P : Type} [Fintype P] [DecidableEq P] (le : P → P → Prop) [DecidableRel le] : Polynomial ℤ :=
  ∑ I : LowerIdeal le, Polynomial.X ^ I.1.card
/-- Plain unweighted raising operator `U` on `LowerIdeal le`: `(U e_J)_I = U I J = 1` iff `IdealCovers J I`, and `0` otherwise. -/
def plainU {P : Type} [DecidableEq P] (le : P → P → Prop) (R : Type) [Zero R] [One R] :
    Matrix (LowerIdeal le) (LowerIdeal le) R :=
  fun I J => if IdealCovers J I then 1 else 0
/-- Centered Cartan grading operator `H` on `LowerIdeal le`: `(H e_I)_I = 2 |I| - |P|`, and `0` off the diagonal. -/
def cartanH {P : Type} [Fintype P] [DecidableEq P] (le : P → P → Prop) (R : Type) [Ring R] :
    Matrix (LowerIdeal le) (LowerIdeal le) R :=
  fun I J => if I = J then 2 * (I.1.card : R) - (Fintype.card P : R) else 0
/-- Join-irreducible-weighted raising operator `U_a`: for `IdealCovers J I` (`I = J ∪ {x}` with `x ∉ J`), `(U_a) I J = a(x)`, and `0` otherwise. -/
def weightedU {P : Type} [DecidableEq P] (le : P → P → Prop) {R : Type} [CommRing R] (a : P → Rˣ) :
    Matrix (LowerIdeal le) (LowerIdeal le) R :=
  fun I J => if IdealCovers J I then ∏ x ∈ I.1 \ J.1, (a x : R) else 0
/-- Diagonal coboundary scaling matrix `S_a` with diagonal entry `∏_{y ∈ I} a(y)`. -/
def diagGauge {P : Type} [DecidableEq P] (le : P → P → Prop) {R : Type} [CommRing R] (a : P → Rˣ) :
    Matrix (LowerIdeal le) (LowerIdeal le) R :=
  Matrix.diagonal (fun I : LowerIdeal le => ∏ y ∈ I.1, (a y : R))
/-- Inverse diagonal coboundary scaling matrix `S_a⁻¹` with diagonal entry `∏_{y ∈ I} a(y)⁻¹`. -/
def diagGaugeInv {P : Type} [DecidableEq P] (le : P → P → Prop) {R : Type} [CommRing R] (a : P → Rˣ) :
    Matrix (LowerIdeal le) (LowerIdeal le) R :=
  Matrix.diagonal (fun I : LowerIdeal le => ∏ y ∈ I.1, (((a y)⁻¹ : Rˣ) : R))
/-- Raising cover-support predicate: `E I J ≠ 0 → IdealCovers J I`. -/
def IsUpCoverSupported {P : Type} [DecidableEq P] {le : P → P → Prop} {R : Type} [Zero R] (E : Matrix (LowerIdeal le) (LowerIdeal le) R) : Prop :=
  ∀ I J : LowerIdeal le, E I J ≠ 0 → IdealCovers J I
/-- Lowering cover-support predicate: `F I J ≠ 0 → IdealCovers I J`. -/
def IsDownCoverSupported {P : Type} [DecidableEq P] {le : P → P → Prop} {R : Type} [Zero R] (F : Matrix (LowerIdeal le) (LowerIdeal le) R) : Prop :=
  ∀ I J : LowerIdeal le, F I J ≠ 0 → IdealCovers I J
/-- Undirected Hasse-diagram support predicate: `M I J ≠ 0 → IdealCovers I J ∨ IdealCovers J I`. -/
def IsHasseSupported {P : Type} [DecidableEq P] {le : P → P → Prop} {R : Type} [Zero R] (M : Matrix (LowerIdeal le) (LowerIdeal le) R) : Prop :=
  ∀ I J : LowerIdeal le, M I J ≠ 0 → IdealCovers I J ∨ IdealCovers J I
/-- Exact `sl_2` commutator equation `[E, F] = H` on `LowerIdeal le`. -/
def IsCommutatorH {P : Type} [Fintype P] [DecidableEq P] {le : P → P → Prop} [DecidableRel le] {R : Type} [Ring R] (E F : Matrix (LowerIdeal le) (LowerIdeal le) R) : Prop :=
  E * F - F * E = cartanH le R
/-- Cover-supported `sl_2` triple `(E, F, H)` on `LowerIdeal le`. -/
def IsCoverSl2Triple {P : Type} [Fintype P] [DecidableEq P] {le : P → P → Prop} [DecidableRel le] {R : Type} [Ring R] (E F : Matrix (LowerIdeal le) (LowerIdeal le) R) : Prop :=
  IsUpCoverSupported E ∧ IsDownCoverSupported F ∧ IsCommutatorH E F
/-- Cover edge product `π(I, J) = E J I * F I J` along `IdealCovers I J`. -/
def edgeProd {P : Type} {le : P → P → Prop} {R : Type} [Mul R] (E F : Matrix (LowerIdeal le) (LowerIdeal le) R) (I J : LowerIdeal le) : R :=
  E J I * F I J
/-! ## 2. Boolean Cubes and `2s`-Cube Transversal Weights -/
/-- Total Boolean-cube embedding `S ↦ K₀ ∪ (S ∩ C)` into `LowerIdeal (· ≤ ·)` for `C ⊆ addables(K₀)`. -/
def cubeIdeal {P : Type} [PartialOrder P] [DecidableEq P] (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P) (hC : ∀ x ∈ C, IsAddable K₀ x) (S : Finset P) :
    LowerIdeal (· ≤ · : P → P → Prop) :=
  ⟨K₀.1 ∪ (S ∩ C), fun z w hw hzw =>
    (Finset.mem_union.mp hw).elim
      (fun hwK => Finset.mem_union_left (S ∩ C) (K₀.2 z w hwK hzw))
      (fun hwSC => (eq_or_lt_of_le hzw).elim
        (fun heq => Finset.mem_union_right K₀.1 (heq.symm ▸ hwSC))
        (fun hlt => Finset.mem_union_left (S ∩ C)
          ((hC w (Finset.mem_inter.mp hwSC).2).2 z (lt_iff_le_not_ge.mp hlt))))⟩
/-- Exterior diagonal contribution `ext(S)` at vertex `K₀ ∪ S` of a Boolean cube `K₀ + 2^C`. -/
def cubeExt {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R] (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R) (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P) (hC : ∀ x ∈ C, IsAddable K₀ x) (S : Finset P) : R :=
  let IS := cubeIdeal K₀ C hC S
  (∑ M ∈ Finset.univ.filter (fun M : LowerIdeal (· ≤ · : P → P → Prop) =>
      IdealCovers M IS ∧ ∀ x ∈ S, M ≠ cubeIdeal K₀ C hC (S.erase x)),
    edgeProd E F M IS) -
  (∑ N ∈ Finset.univ.filter (fun N : LowerIdeal (· ≤ · : P → P → Prop) =>
      IdealCovers IS N ∧ ∀ x ∈ C \ S, N ≠ cubeIdeal K₀ C hC (insert x S)),
    edgeProd E F IS N)
/-- Base edge product `π(K₀, K₀ ∪ {x})` inside a Boolean cube `K₀ + 2^C`. -/
def cubeBase {P : Type} [PartialOrder P] [DecidableEq P] {R : Type} [CommRing R] (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R) (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P) (hC : ∀ x ∈ C, IsAddable K₀ x) (x : P) : R :=
  edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x})
/-- Cross-ratio `r_{x, y} = π(K₀ ∪ {y}, K₀ ∪ {x, y}) / π(K₀, K₀ ∪ {x})` inside `K₀ + 2^C`. -/
def cubeRatio {P : Type} [PartialOrder P] [DecidableEq P] {R : Type} [Field R] (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R) (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P) (hC : ∀ x ∈ C, IsAddable K₀ x) (x y : P) : R :=
  edgeProd E F (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) /
    cubeBase E F K₀ C hC x
/-- Transversal `s`-subset `S(T) = {if T t then a t else b t | t : Fin s}` of `2s` paired elements. -/
def transSet {P : Type} [DecidableEq P] {s : ℕ} (a b : Fin s → P) (T : Fin s → Bool) : Finset P :=
  Finset.univ.image (fun t : Fin s => if T t then a t else b t)
/-- Positive transversal weight `w(T) = ∏_{t : T t = true} r(a t, b t)`. -/
def transWeight {P : Type} [PartialOrder P] [DecidableEq P] {R : Type} [Field R] (E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R) (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) (C : Finset P) (hC : ∀ x ∈ C, IsAddable K₀ x) {s : ℕ} (a b : Fin s → P) (T : Fin s → Bool) : R :=
  ∏ t : Fin s, if T t then cubeRatio E F K₀ C hC (a t) (b t) else 1
/-- Sign assignment `ε ∈ {±1}` on cover edges of the Boolean 3-cube `2^{Fin 3}`: `-1` on the 3 top-layer edges into `Finset.univ`, `+1` on the remaining 9 edges. -/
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
/-- Relational characterization of the board-transpose anti-isomorphism `J = τ(I)` from `L(m, n)` to `L(n, m)`: `y ∈ J ↔ x ∉ I` for transpose-paired elements `(x, y)` with `(y_i, y_j) = (x_j, x_i)` and `H(y) = -H(x) - 4`. -/
def IsTransposeIdeal {m n : ℕ} (I : LowerIdeal (dominoLe m n)) (J : LowerIdeal (dominoLe n m)) : Prop :=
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
/-- Transpose-covariant parameterless integer dipole raising operator `U_tc(m, n)`: on cover edge `I ⋖ I ∪ {x}`, `(U_tc) J I = 1 + x_i X(I) + x_j Ȳ(J)`. -/
def opUtc (m n : ℕ) :
    Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℤ :=
  fun J I =>
    if IdealCovers I J then
      1 + (∑ x ∈ J.1 \ I.1, (x.1.1.1 : ℤ)) * dipoleX I +
        (∑ x ∈ J.1 \ I.1, (x.1.2.1.1 : ℤ)) * dipoleYBar J
    else 0
/-- Cross-added candidate dipole raising operator `U_naive(m, n)` (`opUsd`): on cover edge `I ⋖ I ∪ {x}`, `(U_naive) J I = 1 + x_i (X(I) + Ȳ(J)) + x_j (Y(I) + X̄(J))`. -/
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
def IsValidTernaryWord {k : ℕ} (m : Fin k → Fin 3) (β : { j : Fin k // j.1 + 1 < k } → Fin 3) : Prop :=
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
/-- Membership predicate for the half-column extension poset `P^{(2)}_k = P_{3, 2k+2} \ {c_k, d_k}` of ground-poset cardinality (ideal-lattice top rank) `4k`. -/
def IsHalfColumnElem (k : ℕ) (x : Fin 3 × Fin (2 * (k + 1)) × Fin 3) : Prop :=
  IsDominoElem 3 (2 * (k + 1)) x ∧ (x.1.1 = 0 ∨ x.2.1.1 + 1 < 2 * k)
instance instDecidableIsHalfColumnElem (k : ℕ) (x : Fin 3 × Fin (2 * (k + 1)) × Fin 3) :
    Decidable (IsHalfColumnElem k x) :=
  inferInstanceAs (Decidable (IsDominoElem 3 (2 * (k + 1)) x ∧ (x.1.1 = 0 ∨ x.2.1.1 + 1 < 2 * k)))
/-- Half-column extension poset `P^{(2)}_k = P_{3, 2k+2} \ {c_k, d_k}` of ground-poset cardinality (ideal-lattice top rank) `4k`. -/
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
/-- Vertical reflection anti-automorphism relation `J = τ(I)` on `L(3, 2k)`: `y ∈ J` iff the row-flipped plaquette `(1 - y_i, y_j, 0)` does not belong to `I`. -/
def IsDomino3Tau {k : ℕ} (I J : LowerIdeal (dominoLe 3 (2 * k))) : Prop :=
  ∀ (x y : DominoElem 3 (2 * k)),
    x.1.1.1 + y.1.1.1 = 1 → x.1.2.1.1 = y.1.2.1.1 → (y ∈ J.1 ↔ x ∉ I.1)
/-- A symmetric chain in `LowerIdeal le`: a nonempty totally ordered subset spanning every rank in a symmetric interval `[a, b]` with `a ≤ b` and `a + b = |P|`. -/
def IsSymmetricChain {P : Type} [Fintype P] (le : P → P → Prop) (C : Finset (LowerIdeal le)) : Prop :=
  C.Nonempty ∧
  (∀ I ∈ C, ∀ J ∈ C, I.1 ⊆ J.1 ∨ J.1 ⊆ I.1) ∧
  ∃ a b : ℕ, a ≤ b ∧ a + b = Fintype.card P ∧
    (∀ r : ℕ, a ≤ r → r ≤ b → ∃ I ∈ C, I.1.card = r) ∧
    (∀ I ∈ C, a ≤ I.1.card ∧ I.1.card ≤ b)
/-- A symmetric chain decomposition (SCD) partitioning `LowerIdeal le` into disjoint symmetric chains. -/
def IsSCD {P : Type} [Fintype P] (le : P → P → Prop) (S : Finset (Finset (LowerIdeal le))) : Prop :=
  (∀ C ∈ S, IsSymmetricChain le C) ∧
  (∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
  (∀ I : LowerIdeal le, ∃ C ∈ S, I ∈ C)
/-- A `τ`-paired symmetric chain decomposition of `L(3, 2k)`: an SCD whose chains are closed under vertical reflection `τ`. -/
def IsTauPairedSCD {k : ℕ} (S : Finset (Finset (LowerIdeal (dominoLe 3 (2 * k))))) : Prop :=
  IsSCD (dominoLe 3 (2 * k)) S ∧
    ∀ C ∈ S, ∃ C' ∈ S, ∀ I J : LowerIdeal (dominoLe 3 (2 * k)),
      IsDomino3Tau I J → (I ∈ C ↔ J ∈ C')
/-! ## 6. General Square-Rule Solutions, Dipole Variants, and Width-4 Transfer Algebra -/
/-- Multiplicative diamond square-rule predicate `(S)` on edge weights `π` of `LowerIdeal (· ≤ ·)`: on every 2-cube `K, K+x, K+y, K+x+y` (`x ≠ y` addable to `K`), `π K (K+x) * π K (K+y) = π (K+y) (K+x+y) * π (K+x) (K+x+y)`. -/
def SatisfiesSquareRule {P : Type} [PartialOrder P] [DecidableEq P] {R : Type} [Mul R] (π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R) : Prop :=
  ∀ (K : LowerIdeal (· ≤ · : P → P → Prop)) (x y : P)
    (hxy : ∀ w ∈ ({x, y} : Finset P), IsAddable K w), x ≠ y →
    π K (cubeIdeal K {x, y} hxy {x}) * π K (cubeIdeal K {x, y} hxy {y}) =
      π (cubeIdeal K {x, y} hxy {y}) (cubeIdeal K {x, y} hxy {x, y}) *
        π (cubeIdeal K {x, y} hxy {x}) (cubeIdeal K {x, y} hxy {x, y})
/-- Monomial square-rule parameterization `Φ(f, r)` on cover edges `I ⋖ J` of `LowerIdeal (· ≤ ·)`: for `J = I ∪ {x}`, `Φ(f, r) I J = f x * ∏_{y ∈ I, y ∥ x} r x y`, and `0` on non-cover pairs. -/
def squareRuleParam {P : Type} [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R] (f : P → R) (r : P → P → R) (I J : LowerIdeal (· ≤ · : P → P → Prop)) : R :=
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
/-- Sign-flip edge weight on `B_3 = LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)` over any ring `R`: `-1` on the three top-layer cover edges into `Finset.univ`, and `1` on all other pairs. -/
def b3SignVal (R : Type) [Ring R] (_I J : LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)) : R :=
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
/-- Multiplicatively symmetrized dipole raising operator `U_{sd,×}(m, n)` with cover weight `(1 + D)(1 + D̄)`. -/
def opUsdx (m n : ℕ) :
    Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℤ :=
  fun J I => if IdealCovers I J then (1 + dipoleD I J) * (1 + dipoleDBar I J) else 0
/-- Quadratically symmetrized dipole raising operator `U_{sd,+}(m, n)` with cover weight `1 + D^2 + D̄^2`. -/
def opUsdp (m n : ℕ) :
    Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℤ :=
  fun J I => if IdealCovers I J then 1 + dipoleD I J ^ 2 + dipoleDBar I J ^ 2 else 0
/-- Cartan weight on the 12-dimensional Chevalley module `V_1 = [9] ⊕ [3]` (`0..8` for `[9]`, `9..11` for `[3]`). -/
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
def applyE3 {K : Type} [CommRing K] (t : Fin 12 × Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) : K :=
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
def tensorCG_RV {K : Type} [CommRing K] (terms : List (ℕ × ℕ × ℤ)) (u : Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) : K :=
  (terms.map (fun t =>
    if p.2.2.1 = t.2.1 then (t.2.2 : K) * iterF2 t.1 u (p.1, p.2.1) else 0)).sum
/-- Coordinate contraction `tensorCG_VR` into `Fin 12 × Fin 12 × Fin 12 → K` from `(v_idx, r, coeff)` triples acting on the last two coordinates via `iterF2`. -/
def tensorCG_VR {K : Type} [CommRing K] (terms : List (ℕ × ℕ × ℤ)) (u : Fin 12 × Fin 12 → K) (p : Fin 12 × Fin 12 × Fin 12) : K :=
  (terms.map (fun t =>
    if p.1.1 = t.1 then (t.2.2 : K) * iterF2 t.2.1 u (p.2.1, p.2.2) else 0)).sum
/-- The twelve explicit coordinate tensors `transferGen11` in `Fin 12 × Fin 12 × Fin 12 → K` (`0..5` formed via `tensorCG_RV` and `6..11` via `tensorCG_VR` from `relHW13`, `relHW11`, `relHW7`, `relHW5`; the proof of `transfer_no_invariant_ideal` finds such a family in the degree-3 part of every invariant ideal of `T(V_1)` whose quotient has the target characters in degrees 1 and 2). -/
def transferGen11 {K : Type} [CommRing K] (a0 a1 a2 b0 b1 b2 c0 c1 : K) (g : Fin 12) :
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
/-- Recurrence coefficient table `transferQ1 = [9] + [3] - [1]` used to define the hypothetical target character tables `c_0..c_4` and `h_0..h_4`. -/
def transferQ1 (d : ℕ) : ℤ :=
  if d = 9 ∨ d = 3 then 1 else if d = 1 then -1 else 0
/-- Recurrence coefficient table `transferQ2 = [7]^2 - 2[9] - 2[3]` used to define the hypothetical target character tables `c_0..c_4` and `h_0..h_4`. -/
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
/-- Height reconstruction map `Φ(I)(r, c) = h_min(r, c) + 4 |{ℓ : (r - 1, c - 1, ℓ) ∈ I}|` (automatically equal to `h_min(r, c)` on boundary vertices since interior flips have `1 ≤ i + 1 < m` and `1 ≤ j + 1 < n`). -/
def idealToThurston (m n : ℕ) (I : LowerIdeal (dominoLe m n)) (r c : ℕ) : ℤ :=
  hMin m n r c +
    4 * ((I.1.filter (fun x : DominoElem m n =>
      x.1.1.1 + 1 = r ∧ x.1.2.1.1 + 1 = c)).card : ℤ)
/-- Extension of a finite-grid height function `h : Fin (m + 1) → Fin (n + 1) → ℤ` to `ℕ → ℕ → ℤ` (equal to `h` on `[0, m] × [0, n]` and `0` outside). -/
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
def IsSquareDiamond {P : Type} [PartialOrder P] (d : LowerIdeal (· ≤ · : P → P → Prop) × P × P) : Prop :=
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
/-- Integer incidence matrix `M(S)` of the multiplicative square-rule equations `(S)`: row `(K, x, y)` has `+1` on `(K, K + x)` and `(K, K + y)`, `-1` on `(K + x, K + x + y)` and `(K + y, K + x + y)`, and `0` elsewhere. -/
def squareRuleMatrix (P : Type) [PartialOrder P] [DecidableEq P] :
    Matrix (SquareDiamond P) (CoverEdge P) ℤ :=
  fun d e =>
    if e.1.1.1 = d.1.1.1 ∧
        (e.1.2.1 = insert d.1.2.1 d.1.1.1 ∨ e.1.2.1 = insert d.1.2.2 d.1.1.1) then 1
    else if (e.1.1.1 = insert d.1.2.1 d.1.1.1 ∨ e.1.1.1 = insert d.1.2.2 d.1.1.1) ∧
        e.1.2.1 = insert d.1.2.1 (insert d.1.2.2 d.1.1.1) then -1
    else 0
/-- Complex cover-edge solution predicate for the multiplicative square rule `(S)` on `J(P)`. -/
def IsSquareRuleSol (P : Type) [PartialOrder P] [DecidableEq P] (π : CoverEdge P → ℂˣ) : Prop :=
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
def squareRuleParamUnits {P : Type} [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (f : P → ℂˣ) (r : P → P → ℂˣ) (e : CoverEdge P) : ℂˣ :=
  ∏ x ∈ e.1.2.1 \ e.1.1.1,
    (f x * ∏ y ∈ e.1.1.1.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y), r x y)
/-- Membership predicate for the parameterized complex torus `T = im(Φ_{ℂˣ}) ⊆ (ℂˣ)^E`. -/
def InSquareRuleTorus (P : Type) [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (π : CoverEdge P → ℂˣ) : Prop :=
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
/-- Skew-symmetric exponent table of a single ratio variable `r_{a, b}` (`+1` at `(a, b)`, `-1` at `(b, a)` when `a ∥ b`, and `0` otherwise). -/
def singleRatioExp {P : Type} [DecidableEq P] (le : P → P → Prop) [DecidableRel le] (a b : P) : P → P → ℤ :=
  fun u v =>
    if ¬ le a b ∧ ¬ le b a then
      if u = a ∧ v = b then 1 else if u = b ∧ v = a then -1 else 0
    else 0
/-- Skew-symmetric ratio-monomial exponent table of `∏_{y ∈ I, y ∥ x} r_{x, y}` along an ideal boundary step at `(I, x)` (`+1` at `(x, y)` and `-1` at `(y, x)` for each `y ∈ I` with `y ∥ x`). -/
def edgeRatioExp {P : Type} [DecidableEq P] (le : P → P → Prop) [DecidableRel le] (I : LowerIdeal le) (x : P) : P → P → ℤ :=
  fun u v =>
    if ¬ le u v ∧ ¬ le v u then
      if u = x ∧ v ∈ I.1 then 1 else if v = x ∧ u ∈ I.1 then -1 else 0
    else 0
/-- Allowed ratio-only local Laurent multipliers `m` at order ideal `I`: (1) the identity `m = 0`; (2) the inverse `-edgeRatioExp le I x` of the ratio factor (`r`-part only, excluding `f(x)^{-1}`) of any row monomial (`x ∈ max(I) ∪ addable(I)`); or (3) a single ratio variable `r_{a, b}` (or its inverse `r_{b, a}`) for an incomparable pair `a ∥ b` in the local element set `I ∪ addable(I)`. -/
def IsLocalLaurentMult {P : Type} [DecidableEq P] (le : P → P → Prop) [DecidableRel le] (I : LowerIdeal le) (m : P → P → ℤ) : Prop :=
  (m = fun _ _ => 0) ∨
  (∃ x : P, (IsIdealMax I x ∨ IsAddable I x) ∧ m = fun u v => -edgeRatioExp le I x u v) ∨
  (∃ a b : P, (a ∈ I.1 ∨ IsAddable I a) ∧ (b ∈ I.1 ∨ IsAddable I b) ∧
    ¬ le a b ∧ ¬ le b a ∧ m = singleRatioExp le a b)
/-- Coefficient of degree-`≤ 1` Laurent monomial `μ = (t, e)` in the shifted conservation row `m · (Δ_Φ(I) + |P| - 2|I|)` at ideal `I` with ratio-monomial multiplier `m`. -/
def localLaurentCoeff {P : Type} [Fintype P] [DecidableEq P] (le : P → P → Prop) [DecidableRel le] (I : LowerIdeal le) (m : P → P → ℤ) (μ : Option P × (P → P → ℤ)) : ℤ :=
  match μ.1 with
  | some x =>
      if ∀ a b : P, μ.2 a b = m a b + edgeRatioExp le I x a b then
        if IsIdealMax I x then 1 else if IsAddable I x then -1 else 0
      else 0
  | none =>
      if ∀ a b : P, μ.2 a b = m a b then (Fintype.card P : ℤ) - 2 * (I.1.card : ℤ) else 0
/-- Pairing of the shifted conservation row `m · (Δ_Φ(I) + |P| - 2|I|)` against an arbitrary monomial functional `v : Option P × (P → P → ℤ) → R`. -/
def localLaurentRowEval {P : Type} [Fintype P] [DecidableEq P] (le : P → P → Prop) [DecidableRel le] {R : Type} [CommRing R] (I : LowerIdeal le) (m : P → P → ℤ) (v : Option P × (P → P → ℤ) → R) : R :=
  (∑ x ∈ Finset.univ.filter (fun x : P => IsIdealMax I x),
    v (some x, fun a b => m a b + edgeRatioExp le I x a b)) -
  (∑ w ∈ Finset.univ.filter (fun w : P => IsAddable I w),
    v (some w, fun a b => m a b + edgeRatioExp le I w a b)) +
  (((Fintype.card P : ℤ) - 2 * (I.1.card : ℤ) : ℤ) : R) * v (none, m)
/-- Membership predicate for the abstract five-slice graded poset model `markovFiberSet m p` (`0 ≤ p ≤ m`): integer pairs `(r, y) ∈ [-m, m] × [-2, 2]` with `y ≥ -1 - 1_{r < -m + p}` and `y ≤ 1 + 1_{r > m - p}`. The one-step extension fiber `Φ(B(m, p))` of a balanced symmetric chain of Markov words is order-isomorphic to this model, with equal centered ranks (`balancedChain_extension_orderIso`). -/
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
/-- Finite set of elements of the abstract five-slice graded poset model `markovFiberSet m p` inside `ℤ × ℤ`. -/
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
/-- Rank unimodality of the five-slice model `markovFiberSet m p`: there exists a peak `s₀ : ℤ` such that `d_s` is weakly increasing for `s ≤ s₀` and weakly decreasing for `s ≥ s₀`. -/
def IsMarkovFiberUnimodal (m p : ℕ) : Prop :=
  ∃ s₀ : ℤ,
    (∀ a b : ℤ, a ≤ b → b ≤ s₀ → markovFiberLevelCard m p a ≤ markovFiberLevelCard m p b) ∧
    (∀ a b : ℤ, s₀ ≤ a → a ≤ b → markovFiberLevelCard m p b ≤ markovFiberLevelCard m p a)
/-- An intra-fiber symmetric chain in `markovFiberSet m p`: a nonempty subset `C ⊆ markovFiberSet m p` that is totally ordered componentwise and spans every integer rank in a centered symmetric interval `[-L, L]` (so consecutive elements automatically differ by a cover step `(1, 0)` or `(0, 1)`). -/
def IsMarkovFiberSymChain (m p : ℕ) (C : Finset (ℤ × ℤ)) : Prop :=
  C.Nonempty ∧
  C ⊆ markovFiberSet m p ∧
  (∀ x ∈ C, ∀ y ∈ C, markovFiberLe x y ∨ markovFiberLe y x) ∧
  ∃ L : ℕ,
    (∀ s : ℤ, -(L : ℤ) ≤ s → s ≤ (L : ℤ) → ∃ x ∈ C, markovFiberRank x = s) ∧
    (∀ x ∈ C, -(L : ℤ) ≤ markovFiberRank x ∧ markovFiberRank x ≤ (L : ℤ))
/-- An intra-fiber symmetric chain decomposition (SCD) partitioning the abstract five-slice model `markovFiberSet m p` into pairwise disjoint intra-fiber symmetric chains. -/
def IsMarkovFiberSCD (m p : ℕ) (S : Finset (Finset (ℤ × ℤ))) : Prop :=
  (∀ C ∈ S, IsMarkovFiberSymChain m p C) ∧
  (∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
  (∀ x ∈ markovFiberSet m p, ∃ C ∈ S, x ∈ C)
/-! ## 6d. Balanced Chains of Markov Words, Torsion Exponents, and Invariant Ideals of `T(V_1 ⊕ W_2)` -/
/-- Centered rank `∑_j w_j` of a Markov word (the grading rank `markovRank w` minus its midpoint `2k - 1`, for `k ≥ 1`). -/
def markovCentered {k : ℕ} (w : MarkovWord k) : ℤ :=
  ∑ j : Fin k, markovLetter (w.1 j)
/-- The word of length `n + 1` obtained from a word of length `n + 2` by deleting its last letter. -/
def markovInit {n : ℕ} (v : MarkovWord (n + 2)) : MarkovWord (n + 1) :=
  ⟨fun j => v.1 j.castSucc, fun j => v.2.1 j.castSucc,
    fun j hj => v.2.2 j.castSucc (Nat.lt_succ_of_lt hj)⟩
/-- Last letter of a nonempty Markov word. -/
def markovLast {n : ℕ} (w : MarkovWord (n + 1)) : ℤ :=
  markovLetter (w.1 (Fin.last n))
/-- Balanced symmetric chain `B(m, p)` of Markov words: `p ≤ m`; `B` is totally ordered; its centered ranks are exactly the integers in `[-m, m]`; the elements of the `p` lowest ranks have last letter `≤ -1`, those of the `p` highest ranks have last letter `≥ 1`, and the `2m + 1 - 2p` elements between them have last letter `0`. -/
def IsBalancedChain {n : ℕ} (m p : ℕ) (B : Finset (MarkovWord (n + 1))) : Prop :=
  p ≤ m ∧ (∀ u ∈ B, ∀ v ∈ B, markovLe u v ∨ markovLe v u) ∧ (∀ u ∈ B, -(m : ℤ) ≤ markovCentered u ∧ markovCentered u ≤ (m : ℤ)) ∧
  (∀ r : ℤ, -(m : ℤ) ≤ r → r ≤ (m : ℤ) → ∃ u ∈ B, markovCentered u = r) ∧ (∀ u ∈ B, (markovCentered u < -(m : ℤ) + (p : ℤ) → markovLast u ≤ -1) ∧
    (-(m : ℤ) + (p : ℤ) ≤ markovCentered u → markovCentered u ≤ (m : ℤ) - (p : ℤ) →
      markovLast u = 0) ∧ ((m : ℤ) - (p : ℤ) < markovCentered u → 1 ≤ markovLast u))
/-- Membership in the one-step extension fiber `Φ(B)`: words of length `n + 2` whose first `n + 1` letters form a word in `B`. -/
def InExtensionFiber {n : ℕ} (B : Finset (MarkovWord (n + 1))) (v : MarkovWord (n + 2)) : Prop :=
  markovInit v ∈ B
/-- Number of words of centered rank `s` in the extension fiber `Φ(B)`. -/
noncomputable def extensionLevelCard {n : ℕ} (B : Finset (MarkovWord (n + 1))) (s : ℤ) : ℕ :=
  Nat.card { v : MarkovWord (n + 2) // InExtensionFiber B v ∧ markovCentered v = s }
/-- Rank unimodality of the extension fiber `Φ(B)`: its level sizes increase weakly up to some peak and decrease weakly after it. -/
def IsExtensionUnimodal {n : ℕ} (B : Finset (MarkovWord (n + 1))) : Prop :=
  ∃ s₀ : ℤ,
    (∀ a b : ℤ, a ≤ b → b ≤ s₀ → extensionLevelCard B a ≤ extensionLevelCard B b) ∧ (∀ a b : ℤ, s₀ ≤ a → a ≤ b → extensionLevelCard B b ≤ extensionLevelCard B a)
/-- Symmetric chain inside the extension fiber `Φ(B)`: a nonempty, totally ordered set of words of `Φ(B)` whose centered ranks are exactly the integers of some interval `[-L, L]`. -/
def IsExtensionSymChain {n : ℕ} (B : Finset (MarkovWord (n + 1))) (C : Finset (MarkovWord (n + 2))) : Prop :=
  C.Nonempty ∧ (∀ v ∈ C, InExtensionFiber B v) ∧ (∀ v ∈ C, ∀ w ∈ C, markovLe v w ∨ markovLe w v) ∧ ∃ L : ℕ,
    (∀ s : ℤ, -(L : ℤ) ≤ s → s ≤ (L : ℤ) → ∃ v ∈ C, markovCentered v = s) ∧ (∀ v ∈ C, -(L : ℤ) ≤ markovCentered v ∧ markovCentered v ≤ (L : ℤ))
/-- Symmetric chain decomposition of the extension fiber `Φ(B)` into pairwise disjoint symmetric chains inside it. -/
def IsExtensionSCD {n : ℕ} (B : Finset (MarkovWord (n + 1))) (S : Finset (Finset (MarkovWord (n + 2)))) : Prop :=
  (∀ C ∈ S, IsExtensionSymChain B C) ∧ (∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧ (∀ v, InExtensionFiber B v → ∃ C ∈ S, v ∈ C)
/-- Ranks and group structure of the square rule on `J(P)`: the diamond matrix `squareRuleMatrix P` has rank `rQ` over `ℚ` and rank `r2` over `𝔽₂`, the torsion exponent is `t = rQ - r2`, and the complex solution group is isomorphic to `(ℂˣ)^d × (ℤ/2ℤ)^t`. -/
def HasSquareRuleRanks (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (rQ r2 d t : ℕ) : Prop :=
  Module.finrank ℚ
      (LinearMap.range ((squareRuleMatrix P).map (Int.cast : ℤ → ℚ)).mulVecLin) = rQ ∧ Module.finrank (ZMod 2)
      (LinearMap.range ((squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) = r2 ∧ r2 + t = rQ ∧
  Nonempty (squareRuleGroup P ≃* (Fin d → ℂˣ) × (Fin t → Multiplicative (ZMod 2)))
/-- The partial order `dominoLe m n` on `DominoElem m n`, bundled from its three laws (proved in `dominoLe_isPartialOrder`). -/
@[reducible] def dominoOrder (m n : ℕ) (h : (∀ x : DominoElem m n, dominoLe m n x x) ∧ (∀ x y z : DominoElem m n, dominoLe m n x y → dominoLe m n y z → dominoLe m n x z) ∧ (∀ x y : DominoElem m n, dominoLe m n x y → dominoLe m n y x → x = y)) : PartialOrder (DominoElem m n) where
  le := dominoLe m n
  lt x y := dominoLe m n x y ∧ ¬ dominoLe m n y x
  le_refl := h.1
  le_trans := h.2.1
  le_antisymm := h.2.2
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
/-- `HasSquareRuleRanks` for the interior flip-height poset `P_{m, n}` of the `m × n` rectangle, ordered by `dominoLe m n`. -/
def HasDominoRanks (m n rQ r2 d t : ℕ) : Prop :=
  ∃ h, @HasSquareRuleRanks (DominoElem m n) (dominoOrder m n h) _ _ (instDecidableDominoLe m n) rQ r2 d t
/-- Degree of a letter of the alphabet `Fin 12 ⊕ ι`: the basis letters of `V_1` have degree `1`, those of `W_2` degree `2`. -/
def letterDegree {ι : Type} : Fin 12 ⊕ ι → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 2)
/-- Weight of a letter of the alphabet `Fin 12 ⊕ ι`, for the weights `wt` on `W_2`. -/
def letterWeight {ι : Type} (wt : ι → ℤ) : Fin 12 ⊕ ι → ℤ :=
  Sum.elim v1Weight wt
/-- `(E, F)` is a finite-dimensional `sl_2(ℂ)`-module `W_2` written in a basis of weight vectors: `[E, F]` is diagonal with the integer weights `wt`, `E` raises weights by `2` and `F` lowers them by `2`. -/
def IsSl2WeightModule {ι : Type} [Fintype ι] [DecidableEq ι] (E F : Matrix ι ι ℂ) (wt : ι → ℤ) : Prop :=
  E * F - F * E = Matrix.diagonal (fun i => (wt i : ℂ)) ∧ (∀ i j, E i j ≠ 0 → wt i = wt j + 2) ∧ (∀ i j, F i j ≠ 0 → wt i = wt j - 2)
/-- Block-diagonal matrix on `V_1 ⊕ W_2` from an integer matrix on `V_1` and a complex matrix on `W_2`. -/
def letterMatrix {ι : Type} (A : Matrix (Fin 12) (Fin 12) ℤ) (B : Matrix ι ι ℂ) : Matrix (Fin 12 ⊕ ι) (Fin 12 ⊕ ι) ℂ :=
  Matrix.fromBlocks (A.map (Int.cast : ℤ → ℂ)) 0 0 B
/-- The derivation `D` of the free algebra with `D a = ∑_b M_{b a} b` on letters, read off as the corner entry of the algebra homomorphism `x ↦ !![x, D x; 0, x]`. -/
noncomputable def freeDerivation {α : Type} [Fintype α] (M : Matrix α α ℂ) (x : FreeAlgebra ℂ α) : FreeAlgebra ℂ α :=
  (FreeAlgebra.lift ℂ (fun a : α =>
    (Matrix.of ![![FreeAlgebra.ι ℂ a, ∑ b : α, M b a • FreeAlgebra.ι ℂ b],
      ![0, FreeAlgebra.ι ℂ a]] : Matrix (Fin 2) (Fin 2) (FreeAlgebra ℂ α))) x) 0 1
/-- `sl_2(ℂ)`-invariant two-sided ideal `I` of `T(V_1 ⊕ W_2)`, the free algebra on `Fin 12 ⊕ ι`: a subspace closed under multiplication on both sides and under the derivations extending `E` and `F` (hence under `H = [E, F]`). No homogeneity is assumed, so the homogeneous invariant ideals are a special case. -/
def IsSl2InvariantIdeal {ι : Type} [Fintype ι] (E F : Matrix ι ι ℂ) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) : Prop :=
  (∀ a : FreeAlgebra ℂ (Fin 12 ⊕ ι), ∀ x ∈ I, a * x ∈ I ∧ x * a ∈ I) ∧ ∀ x ∈ I, freeDerivation (letterMatrix sl2E1 E) x ∈ I ∧
    freeDerivation (letterMatrix sl2F1 F) x ∈ I
/-- The weight-`μ` part of degree `n` of `T(V_1 ⊕ W_2)`: the span of the words of total degree `n` and total weight `μ`. -/
def tensorWeightPiece {ι : Type} (wt : ι → ℤ) (n : ℕ) (μ : ℤ) : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι)) :=
  Submodule.span ℂ { x | ∃ w : List (Fin 12 ⊕ ι), (w.map letterDegree).sum = n ∧ (w.map (letterWeight wt)).sum = μ ∧ (w.map (FreeAlgebra.ι ℂ)).prod = x }
/-- `W_2` is a minimal set of extra generators in degree `2` for the quotient by `I`: no nonzero combination of the letters of `W_2` is congruent modulo `I` to a combination of products of two letters of `V_1` (that is, `W_2` embeds in `A_2 / A_1^2`). -/
def IsMinimalExtension {ι : Type} [Fintype ι] (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) : Prop :=
  ∀ w : ι → ℂ, ∀ q ∈ Submodule.span ℂ (Set.range fun p : Fin 12 × Fin 12 =>
      (FreeAlgebra.ι ℂ (.inl p.1) * FreeAlgebra.ι ℂ (.inl p.2) : FreeAlgebra ℂ (Fin 12 ⊕ ι))),
    q + ∑ x, w x • FreeAlgebra.ι ℂ (.inr x) ∈ I → w = 0
/-- Dimension of the weight-`μ` part of degree `n` of the quotient `T(V_1 ⊕ W_2) / I`: the dimension of the image of `tensorWeightPiece wt n μ`. -/
noncomputable def quotientWeightDim {ι : Type} (wt : ι → ℤ) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (n : ℕ) (μ : ℤ) : ℕ :=
  Module.finrank ℂ (Submodule.map I.mkQ (tensorWeightPiece wt n μ))
/-- Dimension of the weight-`μ` space of the `sl_2` character `∑_{d < 36} a(d) [d]`, where `[d]` has the weights `-(d - 1), -(d - 3), …, d - 1`. -/
def characterWeightDim (a : ℕ → ℤ) (μ : ℤ) : ℤ :=
  ∑ d ∈ Finset.range 36, if |μ| < (d : ℤ) ∧ ((d : ℤ) + μ) % 2 = 1 then a d else 0
/-- Tables `c_0, c_1, c_2, …`: `c_0 = [1]`, `c_1 = [9] + [3]`, and then the recurrence of `(1 + X) / Q(X)` with coefficient tables `transferQ1` and `transferQ2`, in which every product is `sl2CharMul 36`. This product leaves out the summands `[d]`, `d ≥ 36`, of its two factors. There are none in the degrees `1, 2, 3` compared below, where the tables are the target characters `c_1, c_2, c_3`. -/
def targetSeriesC : ℕ → ℕ → ℤ
  | 0 => fun d => if d = 1 then 1 else 0
  | 1 => transferV1
  | 2 => fun d => sl2CharMul 36 transferQ1 (targetSeriesC 1) d -
      sl2CharMul 36 transferQ2 (targetSeriesC 0) d
  | 3 => fun d => sl2CharMul 36 transferQ1 (targetSeriesC 2) d -
      sl2CharMul 36 transferQ2 (targetSeriesC 1) d + sl2CharMul 36 transferQ1 (targetSeriesC 0) d
  | n + 4 => fun d => sl2CharMul 36 transferQ1 (targetSeriesC (n + 3)) d -
      sl2CharMul 36 transferQ2 (targetSeriesC (n + 2)) d +
      sl2CharMul 36 transferQ1 (targetSeriesC (n + 1)) d - targetSeriesC n d
/-- Tables `h_0, h_1, h_2, …`, given by `h_0 = c_0`, `h_1 = c_1` and `h_n = c_n + h_{n-2}` from the tables `c_n` of `targetSeriesC`. In the degrees `1, 2, 3` compared below they are the target characters `h_1, h_2, h_3`. -/
def targetSeriesH : ℕ → ℕ → ℤ
  | 0 => targetSeriesC 0
  | 1 => targetSeriesC 1
  | n + 2 => fun d => targetSeriesC (n + 2) d + targetSeriesH n d
/-- The quotient `T(V_1 ⊕ W_2) / I` has the characters `s_1, s_2, s_3` in degrees `1, 2, 3`, compared weight by weight. -/
def MatchesThroughThree {ι : Type} (wt : ι → ℤ) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (s : ℕ → ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ μ : ℤ,
    (quotientWeightDim wt I n μ : ℤ) = characterWeightDim (s n) μ
/-! ## 7. Compared Theorems (Tracks 1–5) -/
/-- `dominoLe m n` is a partial order (reflexive, transitive, antisymmetric) on `DominoElem m n`. -/
theorem dominoLe_isPartialOrder (m n : ℕ) : (∀ x : DominoElem m n, dominoLe m n x x) ∧ (∀ x y z : DominoElem m n, dominoLe m n x y → dominoLe m n y z → dominoLe m n x z) ∧
    (∀ x y : DominoElem m n, dominoLe m n x y → dominoLe m n y x → x = y) := by sorry
/-- Lemma 18 (Validity): for all `m, n ≥ 3` with `Even (m * n)`, `hMin m n` is a valid Thurston height function on `[0, m] × [0, n]`. -/
theorem hMin_valid_thurston {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) :
    ValidThurstonHeight m n (hMin m n) := by sorry
/-- Lemma 18 (Pointwise Minimality): for all `m, n ≥ 3` with `Even (m * n)`, every valid Thurston height function `h` satisfies `hMin m n r c ≤ h r c` on `[0, m] × [0, n]`. -/
theorem hMin_le_valid_thurston {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) {h : ℕ → ℕ → ℤ} (hh : ValidThurstonHeight m n h) {r c : ℕ} (hr : r ≤ m) (hc : c ≤ n) :
    hMin m n r c ≤ h r c := by sorry
/-- Minimal-element opposite-cover obstruction in `P_{m, n}` (`m, n ≥ 3`, `Even (m * n)`): every minimal element `u` admits distinct upper covers `x, y` with no common upper cover `w` and satisfying the diamond-kill hypotheses. -/
theorem domino_min_opposite_covers {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) (u : DominoElem m n) (hmin : IsPosetMin (dominoLe m n) u) : ∃ x y : DominoElem m n, x ≠ y ∧ PosetCovers (dominoLe m n) u x ∧ PosetCovers (dominoLe m n) u y ∧ (¬ ∃ w : DominoElem m n, PosetCovers (dominoLe m n) x w ∧ PosetCovers (dominoLe m n) y w) ∧ (∀ z : DominoElem m n, StrictRel (dominoLe m n) z x → IsPosetMin (dominoLe m n) z) ∧ (∀ z : DominoElem m n, StrictRel (dominoLe m n) z y → IsPosetMin (dominoLe m n) z) ∧ (∀ z : DominoElem m n, StrictRel (dominoLe m n) z x → StrictRel (dominoLe m n) z y → z = u) ∧ (∀ w : DominoElem m n, StrictRel (dominoLe m n) x w → StrictRel (dominoLe m n) y w → ∃ t : DominoElem m n, StrictRel (dominoLe m n) t w ∧
          ¬ (StrictRel (dominoLe m n) t x ∨ StrictRel (dominoLe m n) t y) ∧ t ≠ x ∧ t ≠ y) := by sorry
/-- Lemma 21 (Abstract Diamond-Kill Criterion): on any nonempty finite poset `P` satisfying hypotheses (a)–(b), no down-cover-supported operator `L` over any characteristic-zero commutative ring `R` solves `[U, L] = H` on `J(P)`. -/
theorem abstract_diamond_no_cover_L {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] [Nonempty P] {R : Type} [CommRing R] [CharZero R] (hkill : ∀ u : P, IsPosetMin (· ≤ · : P → P → Prop) u → ∃ x y : P, x ≠ y ∧ u < x ∧ u < y ∧ (∀ z : P, z < x → IsPosetMin (· ≤ · : P → P → Prop) z) ∧ (∀ z : P, z < y → IsPosetMin (· ≤ · : P → P → Prop) z) ∧ (∀ z : P, z < x → z < y → z = u) ∧ (∀ w : P, x < w → y < w → ∃ t : P, t < w ∧ ¬ (t < x ∨ t < y) ∧ t ≠ x ∧ t ≠ y)) : ¬ ∃ L : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R,
      IsDownCoverSupported L ∧ IsCommutatorH (plainU (· ≤ · : P → P → Prop) R) L := by sorry
/-- Theorem 1 (Down-Cover Form): for all `m, n ≥ 3` with `Even (m * n)`, no down-cover-supported operator `L` over `ℚ` solves `[U, L] = H` on `L(m, n)`. -/
theorem no_cover_L_plainU {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) : ¬ ∃ L : Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℚ,
      IsDownCoverSupported L ∧ IsCommutatorH (plainU (dominoLe m n) ℚ) L := by sorry
/-- Theorem 1 (Universal Plain Hasse-Supported No-Go): for all `m, n ≥ 3` with `Even (m * n)`, no undirected Hasse-supported operator `L` over `ℚ` solves `[U, L] = H` on `L(m, n)`. -/
theorem no_hasse_L_plainU {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) : ¬ ∃ L : Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℚ,
      IsHasseSupported L ∧ IsCommutatorH (plainU (dominoLe m n) ℚ) L := by sorry
/-- Coboundary gauge conjugacy: for any finite poset `P`, any commutative ring `R`, and any unit join-irreducible weight `a : P → Rˣ`, `U_a = S_a * U * S_a⁻¹`. -/
theorem weightedU_eq_conj_plainU {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R] (a : P → Rˣ) : weightedU (· ≤ · : P → P → Prop) a = diagGauge (· ≤ · : P → P → Prop) a * plainU (· ≤ · : P → P → Prop) R *
        diagGaugeInv (· ≤ · : P → P → Prop) a := by sorry
/-- Corollary 2 (Weighted Cover-Supported No-Go): for all `m, n ≥ 3` with `Even (m * n)` and every nonvanishing join-irreducible weighting `a : P_{m, n} → ℚˣ`, no down-cover-supported `L` over `ℚ` solves `[U_a, L] = H` on `L(m, n)`. -/
theorem no_cover_L_weightedU {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) (a : DominoElem m n → ℚˣ) : ¬ ∃ L : Matrix (LowerIdeal (dominoLe m n)) (LowerIdeal (dominoLe m n)) ℚ,
      IsDownCoverSupported L ∧ IsCommutatorH (weightedU (dominoLe m n) a) L := by sorry
/-- General rank-`r` power-kernel invariance: `(U_a)^d` has a nonzero rank-`r` kernel vector iff `U^d` does, over every commutative ring `R` and unit weighting `a : P → Rˣ`. -/
theorem weightedU_pow_ker_iff {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R] (a : P → Rˣ) (d r : ℕ) : (∃ v : LowerIdeal (· ≤ · : P → P → Prop) → R, v ≠ 0 ∧ (∀ I, I.1.card ≠ r → v I = 0) ∧ ((weightedU (· ≤ · : P → P → Prop) a) ^ d).mulVec v = 0) ↔ (∃ v : LowerIdeal (· ≤ · : P → P → Prop) → R, v ≠ 0 ∧ (∀ I, I.1.card ≠ r → v I = 0) ∧
      ((plainU (· ≤ · : P → P → Prop) R) ^ d).mulVec v = 0) := by sorry
/-- Corollary 3 (Nontrivial-Commutative-Ring Unit-Weighted Plaquette Hard Lefschetz Failure on `L(4, 4)`): for every nontrivial commutative ring `R` and every unit weighting `a : P_{4, 4} → Rˣ`, `(U_a)^2` has a nonzero kernel vector on `V_4` and `(U_a)^6` has a nonzero kernel vector on `V_2`. -/
theorem no_plaquette_HL_4x4 {R : Type} [CommRing R] [Nontrivial R] (a : DominoElem 4 4 → Rˣ) : (∃ v : LowerIdeal (dominoLe 4 4) → R, v ≠ 0 ∧ (∀ I, I.1.card ≠ 4 → v I = 0) ∧ ((weightedU (dominoLe 4 4) a) ^ 2).mulVec v = 0) ∧ (∃ v : LowerIdeal (dominoLe 4 4) → R, v ≠ 0 ∧ (∀ I, I.1.card ≠ 2 → v I = 0) ∧
      ((weightedU (dominoLe 4 4) a) ^ 6).mulVec v = 0) := by sorry
/-- Theorem 4 (Universal `2s`-Cube Positive Cancellation Identity): for every `s : ℕ`, over any linear ordered field `R`, any cover-supported `sl_2` triple with strictly positive cover edge products obeys `∑_T w(T) ext(S(T)) = (2(|K₀| + s) - |P|) ∏_t (1 + r(a_t, b_t))`. -/
theorem twoS_cube_identity {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R} (htriple : IsCoverSl2Triple E F) (hpos : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → 0 < edgeProd E F I J) (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) {s : ℕ} (a b : Fin s → P) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b) (hab : ∀ t u : Fin s, a t ≠ b u) (hC : ∀ w ∈ Finset.univ.image a ∪ Finset.univ.image b, IsAddable K₀ w) : (∑ T : Fin s → Bool, transWeight E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC a b T * cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T)) = (2 * ((K₀.1.card + s : ℕ) : R) - (Fintype.card P : R)) * ∏ t : Fin s,
          (1 + cubeRatio E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (a t) (b t)) := by sorry
/-- Theorem 4 Sign Obstruction: for any cover-supported `sl_2` triple (with centered rank Cartan `H`) having strictly positive cover edge products over any linear ordered field, under `2(|K₀| + s) ≤ |P|` and `ext(S(T)) ≥ 0` for all `T`, no transversal can have `ext(S(T)) > 0`. -/
theorem twoS_cube_pos_nogo {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R} (htriple : IsCoverSl2Triple E F) (hpos : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → 0 < edgeProd E F I J) (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) {s : ℕ} (a b : Fin s → P) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b) (hab : ∀ t u : Fin s, a t ≠ b u) (hC : ∀ w ∈ Finset.univ.image a ∪ Finset.univ.image b, IsAddable K₀ w) (hrk : 2 * (K₀.1.card + s) ≤ Fintype.card P) (hge : ∀ T : Fin s → Bool, 0 ≤ cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T)) : ¬ ∃ T : Fin s → Bool,
      0 < cubeExt E F K₀ (Finset.univ.image a ∪ Finset.univ.image b) hC (transSet a b T) := by sorry
/-- Theorem 5 (`4 × 4` Strictly Positive Cover-Supported No-Go): over any linear ordered field `R`, `L(4, 4)` admits no cover-supported `sl_2` triple `(E, F, H)` with `E J I * F I J > 0` on every Hasse cover edge `I ⋖ J`. -/
theorem no_pos_cover_sl2_4x4 {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] : ¬ ∃ E F : Matrix (LowerIdeal (dominoLe 4 4)) (LowerIdeal (dominoLe 4 4)) R, IsCoverSl2Triple E F ∧
        ∀ I J : LowerIdeal (dominoLe 4 4), IdealCovers I J → 0 < edgeProd E F I J := by sorry
/-- Proposition 6 (`3 × 4` Positive `{2, 5, 6}` Witness): over `ℚ`, `L(3, 4)` admits a cover-supported `sl_2` triple `(E, F, H)` with cover edge products `π_e > 0` and `π_e ∈ {2, 5, 6}`. -/
theorem pos_cover_sl2_witness_3x4 : ∃ E F : Matrix (LowerIdeal (dominoLe 3 4)) (LowerIdeal (dominoLe 3 4)) ℚ, IsCoverSl2Triple E F ∧ (∀ I J : LowerIdeal (dominoLe 3 4), IdealCovers I J → 0 < edgeProd E F I J) ∧ (∀ I J : LowerIdeal (dominoLe 3 4), IdealCovers I J →
          edgeProd E F I J ∈ ({2, 5, 6} : Finset ℚ)) := by sorry
/-- Proposition 7(1) (Squared 3-Cube Cross-Ratio Invariance): over any commutative integral domain `R`, every cover-supported `sl_2` triple with nonzero cover edge products satisfies squared 3-cube cross-ratio constancy. -/
theorem cube3_squared_cross_ratio {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R] [IsDomain R] {E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R} (htriple : IsCoverSl2Triple E F) (hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → edgeProd E F I J ≠ 0) (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) {C : Finset P} (hC : ∀ w ∈ C, IsAddable K₀ w) {x y z : P} (hxC : x ∈ C) (hyC : y ∈ C) (hzC : z ∈ C) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : (edgeProd E F (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) * edgeProd E F (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x})) ^ 2 = (edgeProd E F (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
      edgeProd E F (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) ^ 2 := by sorry
/-- Proposition 7(1) (`B_3` 2-Torsion Separation): on the Boolean 3-cube `2^{Fin 3}`, `b3Sign` takes values in `{±1}`, satisfies all 6 diamond square rules, and violates unsquared cross-ratio equality (`-1 ≠ +1`). -/
theorem b3_two_torsion_separation : (∀ I J : Finset (Fin 3), b3Sign I J = 1 ∨ b3Sign I J = -1) ∧ (∀ (K : Finset (Fin 3)) (x y : Fin 3), x ∉ K → y ∉ K → x ≠ y → b3Sign K (insert x K) * b3Sign K (insert y K) = b3Sign (insert y K) (insert y (insert x K)) * b3Sign (insert x K) (insert y (insert x K))) ∧ b3Sign ({1, 2} : Finset (Fin 3)) ({0, 1, 2} : Finset (Fin 3)) * b3Sign (∅ : Finset (Fin 3)) ({0} : Finset (Fin 3)) ≠ b3Sign ({1} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) *
        b3Sign ({2} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) := by sorry
/-- Proposition 7(3) (Width Upper Bound): for every `k ≥ 2`, every antichain in `P_{3, 2k}` has cardinality at most `k`. -/
theorem domino3_antichain_card_le {k : ℕ} (hk : 2 ≤ k) (A : Finset (DominoElem 3 (2 * k))) (hanti : ∀ x ∈ A, ∀ y ∈ A, dominoLe 3 (2 * k) x y → x = y) :
    A.card ≤ k := by sorry
/-- Proposition 7(3) (Exact Width Attainment): for every `k ≥ 2`, `P_{3, 2k}` contains an antichain of exact cardinality `k`. -/
theorem domino3_exists_antichain_card_k {k : ℕ} (hk : 2 ≤ k) : ∃ A : Finset (DominoElem 3 (2 * k)),
      A.card = k ∧ (∀ x ∈ A, ∀ y ∈ A, dominoLe 3 (2 * k) x y → x = y) := by sorry
/-- Proposition 7(3) (`3 × 6` 4-Cube Obstruction): `P_{3, 6}` admits no 4-element addable antichain above any order ideal `K₀`. -/
theorem domino3x6_no_four_cube (K₀ : LowerIdeal (dominoLe 3 6)) (C : Finset (DominoElem 3 6)) (hC : ∀ x ∈ C, IsAddable K₀ x) :
    C.card ≠ 4 := by sorry
/-- All-`(m, n)` Transpose Duality: for all `m, n ≥ 3` with `Even (m * n)`, every `I ∈ L(m, n)` has a unique transpose ideal `tI ∈ L(n, m)` satisfying `IsTransposeIdeal I tI`, and `|tI| + |I| = |P_{m, n}|`. -/
theorem domino_transpose_exists_unique {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) (I : LowerIdeal (dominoLe m n)) : ∃! tI : LowerIdeal (dominoLe n m),
      IsTransposeIdeal I tI ∧ tI.1.card + I.1.card = Fintype.card (DominoElem m n) := by sorry
/-- Even-Square Rank Symmetry: for every even integer `m ≥ 3` and `r + s = |P_{m, m}|`, `L(m, m)` has equal rank-level sizes `d_r = d_s`. -/
theorem even_square_rank_symmetric {m : ℕ} (hm : 3 ≤ m) (hev : Even m) {r s : ℕ} (hrs : r + s = Fintype.card (DominoElem m m)) :
    levelCard (dominoLe m m) r = levelCard (dominoLe m m) s := by sorry
/-- Theorem 8 (All-`(m, n)` Transpose Covariance of `U_tc`): for all `m, n ≥ 3` with `Even (m * n)` and transpose-paired ideals `(I, tI)` and `(J, tJ)`, `opUtc n m tI tJ = opUtc m n J I`. -/
theorem opUtc_transpose_covariant {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m)) (htI : IsTransposeIdeal I tI) (htJ : IsTransposeIdeal J tJ) :
    opUtc n m tI tJ = opUtc m n J I := by sorry
/-- Proposition 9(1) (`U_naive` Exact Transpose Discrepancy): for all `m, n ≥ 3` with `Even (m * n)` and any cover edge `I ⋖ J = I ∪ {x}`, the transpose discrepancy of `opUsd` equals `(x_j - x_i) * ((X(I) + Ȳ(J)) - (Y(I) + X̄(J)))`. -/
theorem opUsd_transpose_discrepancy {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m)) (htI : IsTransposeIdeal I tI) (htJ : IsTransposeIdeal J tJ) (x : DominoElem m n) (hx : x ∉ I.1) (hJ : J.1 = insert x I.1) : opUsd n m tI tJ - opUsd m n J I = ((x.1.2.1.1 : ℤ) - (x.1.1.1 : ℤ)) *
        ((dipoleX I + dipoleYBar J) - (dipoleY I + dipoleXBar J)) := by sorry
/-- Proposition 9(1) (`3 × 4` Counterexample): `opUsd` (`U_naive`) fails transpose covariance on a cover edge of `L(3, 4)`. -/
theorem opUsd_not_transpose_covariant_3x4 : ∃ (I J : LowerIdeal (dominoLe 3 4)) (tI tJ : LowerIdeal (dominoLe 4 3)), IdealCovers I J ∧ IsTransposeIdeal I tI ∧ IsTransposeIdeal J tJ ∧
        opUsd 4 3 tI tJ ≠ opUsd 3 4 J I := by sorry
/-- Exact ground-poset cardinality (ideal-lattice top rank) of `P_{3, 2k}`: for every `k ≥ 2`, `|P_{3, 2k}| + 2 = 4k`. -/
theorem domino3_poset_card {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (DominoElem 3 (2 * k)) + 2 = 4 * k := by sorry
/-- Width-3 Markov-Word Isomorphism: for every `k ≥ 2`, `L(3, 2k)` admits an order- and rank-preserving bijection onto `MarkovWord k`. -/
theorem domino3_orderIso_markovWords {k : ℕ} (hk : 2 ≤ k) : ∃ f : LowerIdeal (dominoLe 3 (2 * k)) ≃ MarkovWord k, (∀ I J, I.1 ⊆ J.1 ↔ markovLe (f I) (f J)) ∧
      (∀ I, markovRank (f I) = (I.1.card : ℤ)) := by sorry
/-- Width-3 Ternary-Word Isomorphism: for every `k ≥ 2`, `L(3, 2k)` admits an order- and centered-rank-preserving bijection onto `TernaryWord k`. -/
theorem domino3_orderIso_ternaryWords {k : ℕ} (hk : 2 ≤ k) : ∃ f : LowerIdeal (dominoLe 3 (2 * k)) ≃ TernaryWord k, (∀ I J, I.1 ⊆ J.1 ↔ ternaryLe (f I) (f J)) ∧
      (∀ I, ternaryCenteredRank (f I) = (I.1.card : ℤ) - (2 * (k : ℤ) - 1)) := by sorry
/-- Width-3 Rank Symmetry: for every `k ≥ 2` and `r + s + 2 = 4k`, `L(3, 2k)` satisfies `d_r = d_s`. -/
theorem domino3_rank_symmetric {k : ℕ} (hk : 2 ≤ k) {r s : ℕ} (hrs : r + s + 2 = 4 * k) :
    levelCard (dominoLe 3 (2 * k)) r = levelCard (dominoLe 3 (2 * k)) s := by sorry
/-- Width-3 Enumeration Recurrence: for every `k ≥ 2`, `|L(3, 2(k + 2))| + |L(3, 2k)| = 4 |L(3, 2(k + 1))|`. -/
theorem domino3_card_recurrence {k : ℕ} (hk : 2 ≤ k) : Fintype.card (LowerIdeal (dominoLe 3 (2 * (k + 2)))) + Fintype.card (LowerIdeal (dominoLe 3 (2 * k))) =
      4 * Fintype.card (LowerIdeal (dominoLe 3 (2 * (k + 1)))) := by sorry
/-- Exact Width-3 Lower-Ideal Counts `|L(3, 2k)|` through `3 × 16`: `11, 41, 153, 571, 2131, 7953, 29681` (interpreted as planar domino tiling counts matching OEIS A001835 via Thurston's external classical planar matching-to-height correspondence combined with `thurston_poset_bijection`). -/
theorem domino3_card_values_to_3x16 : Fintype.card (LowerIdeal (dominoLe 3 4)) = 11 ∧ Fintype.card (LowerIdeal (dominoLe 3 6)) = 41 ∧ Fintype.card (LowerIdeal (dominoLe 3 8)) = 153 ∧ Fintype.card (LowerIdeal (dominoLe 3 10)) = 571 ∧ Fintype.card (LowerIdeal (dominoLe 3 12)) = 2131 ∧ Fintype.card (LowerIdeal (dominoLe 3 14)) = 7953 ∧
    Fintype.card (LowerIdeal (dominoLe 3 16)) = 29681 := by sorry
/-- Lemma 22 (Second-Order `q`-Recurrence): for every `k ≥ 2`, the rank-generating polynomial `R_k(X)` of `L(3, 2k)` satisfies `R_{k+2} - (1 + X + X^3 + X^4) R_{k+1} + X^4 R_k = -X^{2k+1} (1 - X^2)^2`. -/
theorem domino3_rankPoly_recurrence {k : ℕ} (hk : 2 ≤ k) : rankPoly (dominoLe 3 (2 * (k + 2))) - (1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) * rankPoly (dominoLe 3 (2 * (k + 1))) + Polynomial.X ^ 4 * rankPoly (dominoLe 3 (2 * k)) =
      -(Polynomial.X ^ (2 * k + 1) * (1 - Polynomial.X ^ 2) ^ 2) := by sorry
/-- Theorem 10 (Unconditional All-`k ≥ 2` Rank-Unimodality of `L(3, 2k)`): level sizes are weakly increasing up to rank `2k - 1` (`r + 1 < 2k`) and weakly decreasing thereafter (`2k ≤ r + 1` and `r + 2 < 4k`). -/
theorem domino3_rank_unimodal {k : ℕ} (hk : 2 ≤ k) : (∀ r : ℕ, r + 1 < 2 * k → levelCard (dominoLe 3 (2 * k)) r ≤ levelCard (dominoLe 3 (2 * k)) (r + 1)) ∧ (∀ r : ℕ, 2 * k ≤ r + 1 → r + 2 < 4 * k →
      levelCard (dominoLe 3 (2 * k)) (r + 1) ≤ levelCard (dominoLe 3 (2 * k)) r) := by sorry
/-- Half-Column Rank-Symmetry Defect (`Polynomial ℤ` Form): for every `k ≥ 2`, `F_k(X) - X^{4k} F_k(X⁻¹) = X^{2k+1} - X^{2k-1}` on `J(P^{(2)}_k)`. -/
theorem halfColumn_rankPoly_defect {k : ℕ} (hk : 2 ≤ k) : rankPoly (halfColumnLe k) - halfColumnRevPoly k =
      Polynomial.X ^ (2 * k + 1) - Polynomial.X ^ (2 * k - 1) := by sorry
/-- Half-Column Level Defect: for every `k ≥ 2` and `r + s = 4k`, `|V_r(J(P^{(2)}_k))| - |V_s(J(P^{(2)}_k))| = [r = 2k + 1] - [r + 1 = 2k]`. -/
theorem halfColumn_level_defect {k : ℕ} (hk : 2 ≤ k) {r s : ℕ} (hrs : r + s = 4 * k) : (levelCard (halfColumnLe k) r : ℤ) - (levelCard (halfColumnLe k) s : ℤ) =
      (if r = 2 * k + 1 then 1 else 0) - (if r + 1 = 2 * k then 1 else 0) := by sorry
/-- Half-Column Cartan Trace: for every `k ≥ 2` and every commutative ring `R`, `Tr(H) = +2` on `J(P^{(2)}_k)`. -/
theorem halfColumn_cartanH_trace_eq_two {R : Type} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    Matrix.trace (cartanH (halfColumnLe k) R) = 2 := by sorry
/-- Theorem 11 (Arbitrary-Matrix Half-Column `sl_2` No-Go): for every `k ≥ 2` and every commutative ring `R` with `(2 : R) ≠ 0`, no matrices `E, F` over `R` satisfy `E * F - F * E = H` on `J(P^{(2)}_k)`. -/
theorem halfColumn_no_any_matrix_sl2 {R : Type} [CommRing R] (h2 : (2 : R) ≠ 0) {k : ℕ} (hk : 2 ≤ k) (E F : Matrix (LowerIdeal (halfColumnLe k)) (LowerIdeal (halfColumnLe k)) R) :
    E * F - F * E ≠ cartanH (halfColumnLe k) R := by sorry
/-- Half-Column SCD No-Go: for every `k ≥ 2`, `J(P^{(2)}_k)` admits no symmetric chain decomposition. -/
theorem halfColumn_no_symmetric_chain_decomp {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ S : Finset (Finset (LowerIdeal (halfColumnLe k))), IsSCD (halfColumnLe k) S := by sorry
/-- Theorem 12 (All-`k ≥ 2` Negation-Paired SCD Impossibility): for every `k ≥ 2`, `L(3, 2k)` admits no symmetric chain decomposition preserved by vertical reflection `τ`. -/
theorem domino3_no_tau_paired_SCD {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ S : Finset (Finset (LowerIdeal (dominoLe 3 (2 * k)))), IsTauPairedSCD S := by sorry
/-- Proposition 7(2) (Signed `3 × 4` Nonzero-Integer Witness): over `ℚ`, `L(3, 4)` admits a cover-supported `sl_2` triple `(E, F, H)` satisfying `[E, F] = H`, `[H, E] = 2E`, `[H, F] = -2F`, whose cover edge products are all nonzero integers in `{-8, -2, 2, 6, 8, 18}` with at least one strictly negative cover edge product. -/
theorem signed_cover_sl2_witness_3x4 : ∃ E F : Matrix (LowerIdeal (dominoLe 3 4)) (LowerIdeal (dominoLe 3 4)) ℚ, IsCoverSl2Triple E F ∧ cartanH (dominoLe 3 4) ℚ * E - E * cartanH (dominoLe 3 4) ℚ = (2 : ℚ) • E ∧ cartanH (dominoLe 3 4) ℚ * F - F * cartanH (dominoLe 3 4) ℚ = (-2 : ℚ) • F ∧ (∀ I J : LowerIdeal (dominoLe 3 4), IdealCovers I J → ∃ k : ℤ, k ≠ 0 ∧ edgeProd E F I J = (k : ℚ)) ∧ (∀ I J : LowerIdeal (dominoLe 3 4), IdealCovers I J → edgeProd E F I J ∈ ({-8, -2, 2, 6, 8, 18} : Finset ℚ)) ∧
        (∃ I J : LowerIdeal (dominoLe 3 4), IdealCovers I J ∧ edgeProd E F I J < 0) := by sorry
/-- Proposition 7(2) (Non-Square Even-Rectangle Rank-1 Asymmetry): for all integers `2 ≤ a < b`, the rank-1 and rank-`(N - 1)` level cardinalities of `L(2a, 2b)` are `d_1 = b - a` and `d_{N-1} = b - a + 1`, so `d_1 ≠ d_{N-1}`. -/
theorem even_rect_rank1_asymmetry {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) : levelCard (dominoLe (2 * a) (2 * b)) 1 = b - a ∧ levelCard (dominoLe (2 * a) (2 * b)) (Fintype.card (DominoElem (2 * a) (2 * b)) - 1) = b - a + 1 ∧ levelCard (dominoLe (2 * a) (2 * b)) 1 ≠
      levelCard (dominoLe (2 * a) (2 * b)) (Fintype.card (DominoElem (2 * a) (2 * b)) - 1) := by sorry
/-- Proposition 7(2) (Fixed-Cartan Characteristic-Zero `sl_2` No-Go on Non-Square Even Rectangles): for every characteristic-zero field `K` (in particular `ℚ`, `ℝ`, `ℂ`) and all integers `2 ≤ a < b`, `L(2a, 2b)` admits no square matrices `E, F` over `K` solving `[E, F] = H`, `[H, E] = 2E`, `[H, F] = -2F` for the lattice's fixed centered rank Cartan `H = cartanH (dominoLe (2 * a) (2 * b)) K`. -/
theorem even_rect_no_sl2_triple {K : Type} [Field K] [CharZero K] {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) : ¬ ∃ E F : Matrix (LowerIdeal (dominoLe (2 * a) (2 * b))) (LowerIdeal (dominoLe (2 * a) (2 * b))) K, E * F - F * E = cartanH (dominoLe (2 * a) (2 * b)) K ∧ cartanH (dominoLe (2 * a) (2 * b)) K * E - E * cartanH (dominoLe (2 * a) (2 * b)) K = (2 : K) • E ∧ cartanH (dominoLe (2 * a) (2 * b)) K * F - F * cartanH (dominoLe (2 * a) (2 * b)) K =
        (-2 : K) • F := by sorry
/-- Proposition 7(1) (General `(S)`-Solution Squared 3-Cube Cross-Ratio): over any commutative integral domain `R`, every edge weight `π` that is nonzero on cover edges and satisfies the multiplicative square rule `(S)` (even if non-liftable) obeys squared 3-cube cross-ratio constancy on every Boolean 3-cube `K₀ + 2^{x, y, z}`. -/
theorem squareRule_cube3_squared_cross_ratio {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R] [IsDomain R] {π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R} (hsq : SatisfiesSquareRule π) (hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → π I J ≠ 0) (K₀ : LowerIdeal (· ≤ · : P → P → Prop)) {C : Finset P} (hC : ∀ w ∈ C, IsAddable K₀ w) {x y z : P} (hxC : x ∈ C) (hyC : y ∈ C) (hzC : z ∈ C) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : (π (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) * π (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x})) ^ 2 = (π (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) *
      π (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) ^ 2 := by sorry
/-- Proposition 7(1) (`B_3` Sharpness and Non-Liftability over Any Domain with `-1 ≠ 1`): on `B_3 = LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)` over any integral domain `R` with `(-1 : R) ≠ 1`, `b3SignVal R` is nonzero on all cover edges, satisfies `(S)`, violates unsquared 3-cube cross-ratio equality, and admits no cover-supported `sl_2` lift `c * b3SignVal R` for any nonzero scalar `c : R`. -/
theorem b3_squareRule_sharpness {R : Type} [CommRing R] [IsDomain R] (h2 : (-1 : R) ≠ 1) : (∀ I J : LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop), IdealCovers I J → b3SignVal R I J ≠ 0) ∧ SatisfiesSquareRule (b3SignVal R) ∧ (∃ (K₀ : LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)) (C : Finset B3Elem) (hC : ∀ w ∈ C, IsAddable K₀ w) (x y z : B3Elem), x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ b3SignVal R (cubeIdeal K₀ C hC {y, z}) (cubeIdeal K₀ C hC {x, y, z}) * b3SignVal R (cubeIdeal K₀ C hC ∅) (cubeIdeal K₀ C hC {x}) ≠ b3SignVal R (cubeIdeal K₀ C hC {y}) (cubeIdeal K₀ C hC {x, y}) * b3SignVal R (cubeIdeal K₀ C hC {z}) (cubeIdeal K₀ C hC {x, z})) ∧ (∀ c : R, c ≠ 0 → ¬ ∃ E F : Matrix (LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)) (LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop)) R, IsCoverSl2Triple E F ∧ ∀ I J : LowerIdeal (· ≤ · : B3Elem → B3Elem → Prop),
            IdealCovers I J → edgeProd E F I J = c * b3SignVal R I J) := by sorry
/-- Proposition 7(1) (Soundness and Parameter Recovery of `Φ = squareRuleParam`): on any finite poset `P` over any commutative integral domain `R`, `Φ(f, r)` satisfies `(S)` whenever `r x y * r y x = 1` on incomparable pairs, and preserves cover nonvanishing when in addition `f x ≠ 0` for every `x : P` (with `r x y ≠ 0` on incomparable pairs, which already follows from reciprocity); moreover, equal cover weights for nonvanishing `(f₁, r₁)` (`f₁ x ≠ 0` for all `x` and `r₁ x y ≠ 0` on incomparable pairs) uniquely determine `f` everywhere and `r` on all incomparable pairs (comparable-pair entries of `r` do not enter `squareRuleParam` and remain arbitrary). -/
theorem squareRuleParam_spec {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [CommRing R] [IsDomain R] : (∀ (f : P → R) (r : P → P → R), (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y * r y x = 1) → SatisfiesSquareRule (squareRuleParam f r) ∧ ((∀ x : P, f x ≠ 0) → (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0) → ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → squareRuleParam f r I J ≠ 0)) ∧ (∀ (f₁ f₂ : P → R) (r₁ r₂ : P → P → R), (∀ x : P, f₁ x ≠ 0) → (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r₁ x y ≠ 0) → (∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → squareRuleParam f₁ r₁ I J = squareRuleParam f₂ r₂ I J) → (∀ x : P, f₁ x = f₂ x) ∧
        (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r₁ x y = r₂ x y)) := by sorry
/-- Proposition 7(1) (Universal Exponent-2 Factorization Bridge): on any finite poset `P` over any field `R`, for every nonvanishing solution `π` of `(S)`, the squared edge-weight vector `π^2` factors through `Φ = squareRuleParam` with `f x ≠ 0` and `r x y * r y x = 1` on incomparable pairs (so the obstruction quotient `Sol(S) / im(Φ)` has exponent dividing `2`). -/
theorem squareRule_sq_factors_through_phi {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [Field R] {π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R} (hsq : SatisfiesSquareRule π) (hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → π I J ≠ 0) : ∃ (f : P → R) (r : P → P → R), (∀ x : P, f x ≠ 0) ∧ (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0 ∧ r x y * r y x = 1) ∧ ∀ I J : LowerIdeal (· ≤ · : P → P → Prop),
        IdealCovers I J → (π I J) ^ 2 = squareRuleParam f r I J := by sorry
/-- Proposition 7(1) (Positive Isomorphism `Φ_{R_{>0}}`): on any finite poset `P` over any linear ordered field `R` (in particular `ℝ` or `ℚ`), every strictly positive solution `π > 0` of `(S)` factors through `Φ = squareRuleParam` with strictly positive parameters `f > 0`, `r > 0`, and `r x y * r y x = 1` on incomparable pairs. -/
theorem squareRule_pos_factors_through_phi {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {π : LowerIdeal (· ≤ · : P → P → Prop) → LowerIdeal (· ≤ · : P → P → Prop) → R} (hsq : SatisfiesSquareRule π) (hpos : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → 0 < π I J) : ∃ (f : P → R) (r : P → P → R), (∀ x : P, 0 < f x) ∧ (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → 0 < r x y ∧ r x y * r y x = 1) ∧ ∀ I J : LowerIdeal (· ≤ · : P → P → Prop),
        IdealCovers I J → π I J = squareRuleParam f r I J := by sorry
/-- Proposition 7(1) (Vanishing of 2-Torsion on Full-Support `sl_2` Lifts): on any finite poset `P` over any field `R` (no positivity needed), every cover-supported `sl_2` triple `(E, F, H)` with nonzero cover edge products has `edgeProd E F` factoring globally through `Φ = squareRuleParam`. -/
theorem coverSl2_edgeProd_factors_through_phi {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] {R : Type} [Field R] {E F : Matrix (LowerIdeal (· ≤ · : P → P → Prop)) (LowerIdeal (· ≤ · : P → P → Prop)) R} (htriple : IsCoverSl2Triple E F) (hnz : ∀ I J : LowerIdeal (· ≤ · : P → P → Prop), IdealCovers I J → edgeProd E F I J ≠ 0) : ∃ (f : P → R) (r : P → P → R), (∀ x : P, f x ≠ 0) ∧ (∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → r x y ≠ 0 ∧ r x y * r y x = 1) ∧ ∀ I J : LowerIdeal (· ≤ · : P → P → Prop),
        IdealCovers I J → edgeProd E F I J = squareRuleParam f r I J := by sorry
/-- Proposition 9(1) (Dipole Moment Transformation under Board Transpose): for all `m, n ≥ 3` with `Even (m * n)` and transpose-paired ideals `(I, tI)` and `(J, tJ)`, board transposition exchanges `(X, Y, X̄, Ȳ) ↦ (Ȳ, X̄, Y, X)` and swaps `D` with `D̄`. -/
theorem dipole_transpose_swap {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m)) (htI : IsTransposeIdeal I tI) (htJ : IsTransposeIdeal J tJ) : dipoleX tI = dipoleYBar I ∧ dipoleY tI = dipoleXBar I ∧ dipoleXBar tI = dipoleY I ∧ dipoleYBar tI = dipoleX I ∧
    dipoleD tJ tI = dipoleDBar I J ∧ dipoleDBar tJ tI = dipoleD I J := by sorry
/-- Proposition 9(1) (`w_lin = 1 + D + D̄` Coboundary Collapse & `L(4, 4)` Hard Lefschetz Failure): on every board `m × n`, on every cover edge `I ⋖ J = I ∪ {x}`, `1 + D + D̄ = 1 + x_i (X_tot - x_i) + x_j (Y_tot - x_j) ≥ 1` depends only on `x`, so `opUlin m n` coincides over `ℚ` with a unit join-irreducible weighting `weightedU a`, and consequently `(opUlin 4 4)^2` fails injectivity on `V_4` and `(opUlin 4 4)^6` fails injectivity on `V_2` over `ℚ`. -/
theorem opUlin_coboundary_identity (m n : ℕ) : (∀ (I J : LowerIdeal (dominoLe m n)) (x : DominoElem m n), x ∉ I.1 → J.1 = insert x I.1 → opUlin m n J I = 1 + (x.1.1.1 : ℤ) * ((∑ z : DominoElem m n, (z.1.1.1 : ℤ)) - (x.1.1.1 : ℤ)) + (x.1.2.1.1 : ℤ) * ((∑ z : DominoElem m n, (z.1.2.1.1 : ℤ)) - (x.1.2.1.1 : ℤ))) ∧ (∃ a : DominoElem m n → ℚˣ, ∀ J I : LowerIdeal (dominoLe m n), (opUlin m n J I : ℚ) = weightedU (dominoLe m n) a J I) ∧ (∃ v : LowerIdeal (dominoLe 4 4) → ℚ, v ≠ 0 ∧ (∀ I, I.1.card ≠ 4 → v I = 0) ∧ Matrix.mulVec (((opUlin 4 4).map (Int.cast : ℤ → ℚ)) ^ 2) v = 0) ∧ (∃ v : LowerIdeal (dominoLe 4 4) → ℚ, v ≠ 0 ∧ (∀ I, I.1.card ≠ 2 → v I = 0) ∧
      Matrix.mulVec (((opUlin 4 4).map (Int.cast : ℤ → ℚ)) ^ 6) v = 0) := by sorry
/-- Proposition 9(1) (Transpose Covariance of `U_{sd,×}` and `U_{sd,+}` vs. Non-Covariance of `U_dip`): for all `m, n ≥ 3` with `Even (m * n)`, both `opUsdx` and `opUsdp` satisfy exact transpose covariance `U(n, m)_{tI, tJ} = U(m, n)_{J, I}`, whereas `opUdip` fails transpose covariance on an explicit cover edge of `L(3, 4)`. -/
theorem opUsdx_opUsdp_transpose_covariant {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) : (∀ (I J : LowerIdeal (dominoLe m n)) (tI tJ : LowerIdeal (dominoLe n m)), IsTransposeIdeal I tI → IsTransposeIdeal J tJ → opUsdx n m tI tJ = opUsdx m n J I ∧ opUsdp n m tI tJ = opUsdp m n J I) ∧ (∃ (I J : LowerIdeal (dominoLe 3 4)) (tI tJ : LowerIdeal (dominoLe 4 3)), IdealCovers I J ∧ IsTransposeIdeal I tI ∧ IsTransposeIdeal J tJ ∧
        opUdip 4 3 tI tJ ≠ opUdip 3 4 J I) := by sorry
/-- Theorem 14(1) (Explicit Chevalley `sl_2` Matrices on `Fin 12` and Twelve Weight-10 Raising-Annihilated Coordinate Tensors): `(sl2E1, sl2F1, sl2H1)` satisfies the exact integer `sl_2` matrix commutation identities on `Fin 12` (`[E, F] = H`, `[H, E] = 2E`, `[H, F] = -2F`), and over every commutative ring `K` and every parameter tuple `(a0, a1, a2, b0, b1, b2, c0, c1)`, all twelve explicit coordinate tensors `transferGen11` are annihilated by `applyE3` (`applyE3 = 0`) and supported strictly in total `v1Weight` `10` (the consequence for invariant ideals is `transfer_no_invariant_ideal`; nonvanishing and linear independence require the nonzero-block hypotheses of `transfer_M5_generators_linearIndependent`). -/
theorem transfer_sl2_chevalley_and_hw11_generators : (sl2E1 * sl2F1 - sl2F1 * sl2E1 = sl2H1 ∧ sl2H1 * sl2E1 - sl2E1 * sl2H1 = (2 : ℤ) • sl2E1 ∧ sl2H1 * sl2F1 - sl2F1 * sl2H1 = (-2 : ℤ) • sl2F1) ∧ (∀ {K : Type} [CommRing K] (a0 a1 a2 b0 b1 b2 c0 c1 : K) (g : Fin 12) (p : Fin 12 × Fin 12 × Fin 12), applyE3 (transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g) p = 0 ∧ (transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g p ≠ 0 →
        v1Weight p.1 + v1Weight p.2.1 + v1Weight p.2.2 = 10)) := by sorry
/-- Theorem 14(1) (Nonzero-Block Chart-Free Rank-12 Independence of Twelve Explicit Coordinate Tensors): over every characteristic-zero commutative integral domain `K` (in particular `ℂ` and `ℚ`), at every tuple `(a0, a1, a2, b0, b1, b2, c0, c1)` with all three coordinate blocks nonzero (`(a0, a1, a2) ≠ 0`, `(b0, b1, b2) ≠ 0`, `(c0, c1) ≠ 0`), the twelve explicit coordinate tensors `transferGen11 a0 a1 a2 b0 b1 b2 c0 c1` are linearly independent in `Fin 12 × Fin 12 × Fin 12 → K` (the consequence for invariant ideals is `transfer_no_invariant_ideal`). -/
theorem transfer_M5_generators_linearIndependent {K : Type} [CommRing K] [IsDomain K] [CharZero K] (a0 a1 a2 b0 b1 b2 c0 c1 : K) (ha : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0) (hb : b0 ≠ 0 ∨ b1 ≠ 0 ∨ b2 ≠ 0) (hc : c0 ≠ 0 ∨ c1 ≠ 0) (w : Fin 12 → K) (hlin : ∀ p : Fin 12 × Fin 12 × Fin 12, ∑ g : Fin 12, w g * transferGen11 a0 a1 a2 b0 b1 b2 c0 c1 g p = 0) :
    ∀ g : Fin 12, w g = 0 := by sorry
/-- Theorem 14(1)–(2) (Arithmetic for Degree-0 Through Degree-4 Hypothetical Target Character Tables): there exist integer tables `c0..c4` and `h0..h4` satisfying the `sl2CharMul 36` recurrences defined by `transferQ1` and `transferQ2` on `d < 36` such that: (1) `sl2CharDim 36` evaluates to `(1, 12, 107, 888, 7224)` on `c0..c4` and `(1, 12, 108, 900, 7332)` on `h0..h4`; (2) the quadratic difference tables are `transferV1^2 - h2 = [13] + [11] + [7] + [5]` (dim `36`) and `transferV1^2 - c2 = [13] + [11] + [7] + [5] + [1]` (dim `37`); (3) the degree-3 `d = 13, 11` entries satisfy `(transferV1^3)(13, 11) = (19, 23)`, `((transferV1^2 - h2) * transferV1)(13, 11) = ((transferV1^2 - c2) * transferV1)(13, 11) = (6, 6)`, and `c3(13, 11) = h3(13, 11) = (8, 12)`; (4) `sl2CharDim 36 transferSym2V1 = 78` and the positive excess `max(0, c2 - transferSym2V1) = max(0, h2 - transferSym2V1) = [15] + [11] + [9] + [7] + 2[3]` has `sl2CharDim 36` equal to `48`; (5) the degree-4 entries at `d = 33, 31, 29, 27, 25, 23, 21` equal `(1, 3, 3, 5, 13, 18, 22)` for both `c4` and `h4` (these are hypothetical target character tables; `transfer_no_invariant_ideal` shows that no invariant ideal of `T(V_1)` realizes them in degrees 1, 2, 3). -/
theorem transfer_character_dimensions_and_deficits : ∃ c0 c1 c2 c3 c4 h0 h1 h2 h3 h4 : ℕ → ℤ, (∀ d < 36, c0 d = if d = 1 then 1 else 0) ∧ (∀ d < 36, c1 d = (if d = 1 then 1 else 0) + sl2CharMul 36 transferQ1 c0 d ∧ c1 d = transferV1 d) ∧ (∀ d < 36, c2 d = sl2CharMul 36 transferQ1 c1 d - sl2CharMul 36 transferQ2 c0 d) ∧ (∀ d < 36, c3 d = sl2CharMul 36 transferQ1 c2 d - sl2CharMul 36 transferQ2 c1 d + sl2CharMul 36 transferQ1 c0 d) ∧ (∀ d < 36, c4 d = sl2CharMul 36 transferQ1 c3 d - sl2CharMul 36 transferQ2 c2 d + sl2CharMul 36 transferQ1 c1 d - c0 d) ∧ (∀ d < 36, h0 d = c0 d) ∧ (∀ d < 36, h1 d = c1 d) ∧ (∀ d < 36, h2 d = c2 d + h0 d) ∧ (∀ d < 36, h3 d = c3 d + h1 d) ∧ (∀ d < 36, h4 d = c4 d + h2 d) ∧ (sl2CharDim 36 c0 = 1 ∧ sl2CharDim 36 c1 = 12 ∧ sl2CharDim 36 c2 = 107 ∧ sl2CharDim 36 c3 = 888 ∧ sl2CharDim 36 c4 = 7224) ∧ (sl2CharDim 36 h0 = 1 ∧ sl2CharDim 36 h1 = 12 ∧ sl2CharDim 36 h2 = 108 ∧ sl2CharDim 36 h3 = 900 ∧ sl2CharDim 36 h4 = 7332) ∧ (∀ d < 36, sl2CharMul 36 transferV1 transferV1 d - h2 d = if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 then 1 else 0) ∧ (∀ d < 36, sl2CharMul 36 transferV1 transferV1 d - c2 d = if d = 13 ∨ d = 11 ∨ d = 7 ∨ d = 5 ∨ d = 1 then 1 else 0) ∧ (sl2CharDim 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - h2 d) = 36 ∧ sl2CharDim 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - c2 d) = 37) ∧ (sl2CharMul 36 (sl2CharMul 36 transferV1 transferV1) transferV1 13 = 19 ∧ sl2CharMul 36 (sl2CharMul 36 transferV1 transferV1) transferV1 11 = 23 ∧ sl2CharMul 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - h2 d) transferV1 13 = 6 ∧ sl2CharMul 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - h2 d) transferV1 11 = 6 ∧ sl2CharMul 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - c2 d) transferV1 13 = 6 ∧ sl2CharMul 36 (fun d => sl2CharMul 36 transferV1 transferV1 d - c2 d) transferV1 11 = 6 ∧ c3 13 = 8 ∧ c3 11 = 12 ∧ h3 13 = 8 ∧ h3 11 = 12) ∧ (sl2CharDim 36 transferSym2V1 = 78 ∧ (∀ d < 36, max 0 (c2 d - transferSym2V1 d) = max 0 (h2 d - transferSym2V1 d)) ∧ (∀ d < 36, max 0 (c2 d - transferSym2V1 d) = if d = 15 ∨ d = 11 ∨ d = 9 ∨ d = 7 then 1 else if d = 3 then 2 else 0) ∧ sl2CharDim 36 (fun d => max 0 (c2 d - transferSym2V1 d)) = 48) ∧ (c4 33 = 1 ∧ c4 31 = 3 ∧ c4 29 = 3 ∧ c4 27 = 5 ∧ c4 25 = 13 ∧ c4 23 = 18 ∧ c4 21 = 22 ∧
       h4 33 = 1 ∧ h4 31 = 3 ∧ h4 29 = 3 ∧ h4 27 = 5 ∧ h4 25 = 13 ∧ h4 23 = 18 ∧ h4 21 = 22) := by sorry
/-- Proposition 19 (Universally Quantified Finite-Grid Thurston Height-to-Ideal Bijection): for all `m, n ≥ 3` with `Even (m * n)`, valid checkerboard Thurston height functions on `[0, m] × [0, n]` satisfy the `dTh`-Lipschitz bound, the global envelope `h_min ≤ h ≤ h_max`, and `h ≡ h_min (mod 4)`, and the explicit maps `Ψ = thurstonToIdealSet` and `Φ = idealToThurston` form a mutually inverse pointwise order isomorphism `ThurstonHeightGrid m n ≃ LowerIdeal (dominoLe m n)` sending Hasse covers `I ⋖ J` to single `+4` interior plaquette height flips. -/
theorem thurston_poset_bijection {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hev : Even (m * n)) : (∀ h : ℕ → ℕ → ℤ, ValidThurstonHeight m n h → (∀ r₀ ≤ m, ∀ c₀ ≤ n, ∀ r ≤ m, ∀ c ≤ n, h r c - h r₀ c₀ ≤ dTh r₀ c₀ r c) ∧ (∀ r ≤ m, ∀ c ≤ n, hMin m n r c ≤ h r c ∧ h r c ≤ hMax m n r c ∧ (h r c - hMin m n r c) % 4 = 0) ∧ IsLowerIdeal (dominoLe m n) (thurstonToIdealSet m n h)) ∧ (∀ I : LowerIdeal (dominoLe m n), ValidThurstonHeight m n (idealToThurston m n I) ∧ thurstonToIdealSet m n (idealToThurston m n I) = I.1) ∧ (∃ e : ThurstonHeightGrid m n ≃ LowerIdeal (dominoLe m n), (∀ h : ThurstonHeightGrid m n, (e h).1 = thurstonToIdealSet m n (extendGridHeight h.1)) ∧ (∀ I : LowerIdeal (dominoLe m n), ∀ (r : Fin (m + 1)) (c : Fin (n + 1)), (e.symm I).1 r c = idealToThurston m n I r.1 c.1) ∧ (∀ h₁ h₂ : ThurstonHeightGrid m n, (∀ r c, h₁.1 r c ≤ h₂.1 r c) ↔ (e h₁).1 ⊆ (e h₂).1) ∧ (∀ (I J : LowerIdeal (dominoLe m n)), IdealCovers I J ↔ ∃ (i : Fin m) (j : Fin n), i.1 + 1 < m ∧ j.1 + 1 < n ∧ ∀ (r : Fin (m + 1)) (c : Fin (n + 1)), (e.symm J).1 r c =
                (e.symm I).1 r c + if r.1 = i.1 + 1 ∧ c.1 = j.1 + 1 then 4 else 0)) := by sorry
/-- Proposition 7(1) (Elementary Complex Square-Rule Group Decomposition `G ≃* T × (ℤ/2ℤ)^t`): for every finite poset `P`, with `d = |P| + |Inc(P)|` and diamond incidence matrix `M = squareRuleMatrix P`, the complex multiplicative solution group `G = squareRuleGroup P` splits as `G ≃* T × (Fin t → Multiplicative (ZMod 2)) ≃* (Fin d → ℂˣ) × (Fin t → Multiplicative (ZMod 2))`, where `T = im(Φ_{ℂˣ}) ≤ G` is the parameterized complex torus of dimension `d = |E| - rk_ℚ(M)` and `t = rk_ℚ(M) - rk_{𝔽₂}(M) = dim_{𝔽₂} ker(M mod 2) - d` (stated subtraction-free as `d + rk_ℚ(M) = |E|`, `t + rk_{𝔽₂}(M) = rk_ℚ(M)`, and `d + t = dim_{𝔽₂} ker(M mod 2)`). -/
theorem squareRule_complex_group_decomp {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] : ∃ (t : ℕ) (T : Subgroup (CoverEdge P → ℂˣ)), (Fintype.card P + Fintype.card (IncompPair P)) + Module.finrank ℚ (LinearMap.range ((squareRuleMatrix P).map (Int.cast : ℤ → ℚ)).mulVecLin) = Fintype.card (CoverEdge P) ∧ t + Module.finrank (ZMod 2) (LinearMap.range ((squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) = Module.finrank ℚ (LinearMap.range ((squareRuleMatrix P).map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ (Fintype.card P + Fintype.card (IncompPair P)) + t = Module.finrank (ZMod 2) (LinearMap.ker ((squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) ∧ (∀ π : CoverEdge P → ℂˣ, π ∈ T ↔ InSquareRuleTorus P π) ∧ T ≤ squareRuleGroup P ∧ Nonempty ((Fin (Fintype.card P + Fintype.card (IncompPair P)) → ℂˣ) ≃* T) ∧ Nonempty (squareRuleGroup P ≃* T × (Fin t → Multiplicative (ZMod 2))) ∧ Nonempty (squareRuleGroup P ≃* (Fin (Fintype.card P + Fintype.card (IncompPair P)) → ℂˣ) ×
            (Fin t → Multiplicative (ZMod 2))) := by sorry
/-- Proposition 7(3) (`3 × 6` Ratio-Only Local Degree-1 Laurent Cone Gordan Dual Obstruction): on `L(3, 6)`, the local degree-1 Laurent cone generated by multiplying each conservation row `(D)` under `Φ(f, r)` by the allowed ratio-only local multipliers `IsLocalLaurentMult` (identity, inverses of the ratio factors—`r`-parts only, excluding `f(x)^{-1}`—of row monomials, and single ratio variables `r_{a, b}^{±1}` on `I ∪ addable(I)`) is indexed by `1,153` distinct allowed `(ideal, multiplier)` pairs and has `2,447` distinct support monomials, and admits an everywhere strictly positive integer Gordan dual functional `u > 0` annihilating every indexed generator (`Φᵀ u = 0`). Consequently, over every linearly ordered commutative ring `R` (in particular `ℤ`, `ℚ`, `ℝ`), every finite linear combination of these ratio-only local Laurent generators whose monomial coefficients are all nonnegative vanishes identically on all monomials (no nonzero nonnegative refutation exists in this ratio-only multiplier family). -/
theorem domino3x6_localLaurent_gordan_nogo : (∃ G : Finset (LowerIdeal (dominoLe 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ)), G.card = 1153 ∧ ∀ g, g ∈ G ↔ IsLocalLaurentMult (dominoLe 3 6) g.1 g.2) ∧ (∃ M : Finset (Option (DominoElem 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ)), M.card = 2447 ∧ ∀ μ, μ ∈ M ↔ ∃ (I : LowerIdeal (dominoLe 3 6)) (m : DominoElem 3 6 → DominoElem 3 6 → ℤ), IsLocalLaurentMult (dominoLe 3 6) I m ∧ localLaurentCoeff (dominoLe 3 6) I m μ ≠ 0) ∧ (∃ u : Option (DominoElem 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ) → ℤ, (∀ μ, 0 < u μ) ∧ (∀ (I : LowerIdeal (dominoLe 3 6)) (m : DominoElem 3 6 → DominoElem 3 6 → ℤ), IsLocalLaurentMult (dominoLe 3 6) I m → localLaurentRowEval (dominoLe 3 6) I m u = 0)) ∧ (∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (S : Finset (LowerIdeal (dominoLe 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ))) (c : LowerIdeal (dominoLe 3 6) × (DominoElem 3 6 → DominoElem 3 6 → ℤ) → R), (∀ g ∈ S, IsLocalLaurentMult (dominoLe 3 6) g.1 g.2) → (∀ μ, 0 ≤ ∑ g ∈ S, c g * (localLaurentCoeff (dominoLe 3 6) g.1 g.2 μ : R)) →
      ∀ μ, ∑ g ∈ S, c g * (localLaurentCoeff (dominoLe 3 6) g.1 g.2 μ : R) = 0) := by sorry
/-- Proposition 7(3) (`4 × 4` 14-Term Ratio-Only Local Degree-1 Laurent Primal Certificate): contrasting with `domino3x6_localLaurent_gordan_nogo`, on `L(4, 4)` there exists a 14-element set `S` of allowed ratio-only local Laurent generators (`IsLocalLaurentMult (dominoLe 4 4)`) whose all-`(-1)` linear combination `w μ = ∑ g ∈ S, (-1) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ` is everywhere nonnegative (`0 ≤ w μ`), strictly positive on exactly 6 monomials, and has exact total positive weight `8`. -/
theorem domino4x4_localLaurent_primal_cert : ∃ (S : Finset (LowerIdeal (dominoLe 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ))) (M : Finset (Option (DominoElem 4 4) × (DominoElem 4 4 → DominoElem 4 4 → ℤ))), S.card = 14 ∧ (∀ g ∈ S, IsLocalLaurentMult (dominoLe 4 4) g.1 g.2) ∧ (∀ μ, 0 ≤ ∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) ∧ (∀ μ, (∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) ≠ 0 ↔ μ ∈ M) ∧ M.card = 6 ∧
      (∑ μ ∈ M, ∑ g ∈ S, (-1 : ℤ) * localLaurentCoeff (dominoLe 4 4) g.1 g.2 μ) = 8 := by sorry
/-- Proposition 13 (Universal `0 ≤ p ≤ m` Five-Slice Fiber Model `markovFiberSet m p` Classification): for all natural numbers `0 ≤ p ≤ m` (including the endpoint cases `p = 0` and `m = p = 0`), on the abstract five-slice graded poset model `markovFiberSet m p ⊂ [-m, m] × [-2, 2]`: (1) the rank profile is unconditionally symmetric (`d_{-s} = d_s` for all `s : ℤ`); (2) `markovFiberSet m p` admits an intra-fiber symmetric chain decomposition iff `p ≤ 3`; (3) `markovFiberSet m p` is rank-unimodal iff `p ≤ 3`; (4) `markovFiberSet m p` is rank-unimodal iff it admits an intra-fiber symmetric chain decomposition; and (5) whenever `4 ≤ p ≤ m`, `d_{-(m-1)} = 4`, `d_0 = 3`, and `d_{m-1} = 4` (explicit bimodal dip). The same classification for the one-step extension fiber of a balanced symmetric chain of Markov words is `balancedChain_extension_classification`. -/
theorem markovFiber_scd_unimodal_iff {m p : ℕ} (hpm : p ≤ m) : (∀ s : ℤ, markovFiberLevelCard m p (-s) = markovFiberLevelCard m p s) ∧ ((∃ S : Finset (Finset (ℤ × ℤ)), IsMarkovFiberSCD m p S) ↔ p ≤ 3) ∧ (IsMarkovFiberUnimodal m p ↔ p ≤ 3) ∧ (IsMarkovFiberUnimodal m p ↔ ∃ S : Finset (Finset (ℤ × ℤ)), IsMarkovFiberSCD m p S) ∧ (4 ≤ p → markovFiberLevelCard m p (-((m : ℤ) - 1)) = 4 ∧ markovFiberLevelCard m p 0 = 3 ∧
      markovFiberLevelCard m p ((m : ℤ) - 1) = 4) := by sorry
/-- Proposition 13 (One-Step Extensions of a Balanced Chain): for every balanced symmetric chain `B = B(m, p)` of Markov words of length `n + 1`, (1) a word `u ∈ B` can be extended by the letter `-2` exactly when it is one of the `p` lowest elements of `B` (centered rank `< -m + p`), and by the letter `2` exactly when it is one of the `p` highest (centered rank `> m - p`); and (2) the map `v ↦ (centered rank of v without its last letter, last letter of v)` is a bijection from the extension fiber `Φ(B)` onto `markovFiberSet m p` that preserves and reflects the componentwise order and carries the centered rank of `v` to `markovFiberRank`. -/
theorem balancedChain_extension_orderIso {n m p : ℕ} {B : Finset (MarkovWord (n + 1))} (hB : IsBalancedChain m p B) : (∀ u ∈ B, ((∃ v : MarkovWord (n + 2), markovInit v = u ∧ markovLast v = -2) ↔ markovCentered u < -(m : ℤ) + (p : ℤ)) ∧ ((∃ v : MarkovWord (n + 2), markovInit v = u ∧ markovLast v = 2) ↔ (m : ℤ) - (p : ℤ) < markovCentered u)) ∧ (∃ f : { v : MarkovWord (n + 2) // InExtensionFiber B v } ≃ { x // x ∈ markovFiberSet m p }, (∀ v, (f v).1 = (markovCentered (markovInit v.1), markovLast v.1)) ∧ (∀ v w, markovLe v.1 w.1 ↔ markovFiberLe (f v).1 (f w).1) ∧
      (∀ v, markovCentered v.1 = markovFiberRank (f v).1)) := by sorry
/-- Proposition 13 (Extension Fibers of Balanced Chains): for every balanced symmetric chain `B = B(m, p)` of Markov words (so `0 ≤ p ≤ m`), the extension fiber `Φ(B)` has symmetric level sizes; it admits a symmetric chain decomposition by chains inside `Φ(B)` iff `p ≤ 3`; it is rank-unimodal iff `p ≤ 3`; and for `p ≥ 4` its level sizes at the centered ranks `-(m - 1)`, `0`, `m - 1` are `4`, `3`, `4`. -/
theorem balancedChain_extension_classification {n m p : ℕ} {B : Finset (MarkovWord (n + 1))} (hB : IsBalancedChain m p B) : (∀ s : ℤ, extensionLevelCard B (-s) = extensionLevelCard B s) ∧ ((∃ S : Finset (Finset (MarkovWord (n + 2))), IsExtensionSCD B S) ↔ p ≤ 3) ∧ (IsExtensionUnimodal B ↔ p ≤ 3) ∧ (4 ≤ p → extensionLevelCard B (-((m : ℤ) - 1)) = 4 ∧ extensionLevelCard B 0 = 3 ∧
      extensionLevelCard B ((m : ℤ) - 1) = 4) := by sorry
/-- Theorem 14(1) (No Quotient with the Target Characters): no `sl_2(ℂ)`-invariant two-sided ideal `I` of the tensor algebra `T(V_1)`, `V_1 = [9] ⊕ [3]`, has a quotient whose characters in degrees `1, 2, 3` are `c_1, c_2, c_3`, and none has a quotient with the characters `h_1, h_2, h_3`. The ideal is arbitrary: it need not be homogeneous, and nothing is assumed about its relations in degree `3` or higher. -/
theorem transfer_no_invariant_ideal (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ Empty))) (hI : IsSl2InvariantIdeal (0 : Matrix Empty Empty ℂ) 0 I) : ¬ MatchesThroughThree (fun x : Empty => x.elim) I targetSeriesC ∧
    ¬ MatchesThroughThree (fun x : Empty => x.elim) I targetSeriesH := by sorry
/-- Theorem 14(2) (Scalar and Other Low-Weight Extensions): let `W_2` be a finite-dimensional `sl_2(ℂ)`-module, given in a basis of weight vectors, all of whose weights are at most `1` (in particular every trivial module `[1]^{⊕ m}`). No invariant two-sided ideal of `T(V_1 ⊕ W_2)`, with `W_2` in degree `2`, has a quotient with the characters `c_1, c_2, c_3` or `h_1, h_2, h_3`. No minimality of the generators is assumed. -/
theorem transfer_low_weight_extension_no_go {ι : Type} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ} (hW : IsSl2WeightModule E F wt) (hlow : ∀ x, wt x ≤ 1) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (hI : IsSl2InvariantIdeal E F I) :
    ¬ MatchesThroughThree wt I targetSeriesC ∧ ¬ MatchesThroughThree wt I targetSeriesH := by sorry
/-- Theorem 14(2) (Only `[3]` Can Help in Dimension at Most Three): let `W_2` be an `sl_2(ℂ)`-module of dimension at most `3` without a vector of weight `2` in its weight basis (so `W_2` is not `[3]`). No invariant two-sided ideal of `T(V_1 ⊕ W_2)`, with `W_2` in degree `2`, has a quotient with the characters `c_1, c_2, c_3` or `h_1, h_2, h_3`. -/
theorem transfer_small_extension_no_go {ι : Type} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ} (hW : IsSl2WeightModule E F wt) (hcard : Fintype.card ι ≤ 3) (h2 : ∀ x, wt x ≠ 2) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (hI : IsSl2InvariantIdeal E F I) :
    ¬ MatchesThroughThree wt I targetSeriesC ∧ ¬ MatchesThroughThree wt I targetSeriesH := by sorry
/-- Theorem 14(2) (Extensions by `[5]` and `[7]`): let `W_2` be a finite-dimensional `sl_2(ℂ)`-module, given in a basis of weight vectors, with all weights at most `6` and as many basis vectors of weight `2` as of weight `4` (in particular `[5]`, `[7]`, and every finite direct sum of copies of `[1]`, `[5]`, `[7]`). No invariant two-sided ideal of `T(V_1 ⊕ W_2)` for which `W_2` is a minimal set of extra generators in degree `2` has a quotient with the characters `c_1, c_2, c_3` or `h_1, h_2, h_3`. -/
theorem transfer_five_seven_extension_no_go {ι : Type} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ} (hW : IsSl2WeightModule E F wt) (h6 : ∀ x, wt x ≤ 6) (h24 : (Finset.univ.filter fun x => wt x = 2).card = (Finset.univ.filter fun x => wt x = 4).card) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (hI : IsSl2InvariantIdeal E F I) (hmin : IsMinimalExtension I) :
    ¬ MatchesThroughThree wt I targetSeriesC ∧ ¬ MatchesThroughThree wt I targetSeriesH := by sorry
/-- Theorem 14(2) (Commutative Generation): let `I` be an invariant two-sided ideal of `T(V_1 ⊕ W_2)`, with a finite-dimensional `sl_2(ℂ)`-module `W_2` in degree `2`, that contains all commutators. If `dim W_2 < 48`, then the degree-`2` character of the quotient is neither `c_2` nor `h_2`. So a commutative quotient with one of these characters needs at least `48` added generators. -/
theorem transfer_commutative_extension_bound {ι : Type} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ} {wt : ι → ℤ} (hW : IsSl2WeightModule E F wt) (hcard : Fintype.card ι < 48) (I : Submodule ℂ (FreeAlgebra ℂ (Fin 12 ⊕ ι))) (hI : IsSl2InvariantIdeal E F I) (hcomm : ∀ a b : FreeAlgebra ℂ (Fin 12 ⊕ ι), a * b - b * a ∈ I) :
    ¬ (∀ μ : ℤ, (quotientWeightDim wt I 2 μ : ℤ) = characterWeightDim (targetSeriesC 2) μ) ∧ ¬ (∀ μ : ℤ, (quotientWeightDim wt I 2 μ : ℤ) = characterWeightDim (targetSeriesH 2) μ) := by sorry
/-- Proposition 7(1) (Torsion Exponent by Counting): for every finite poset `P`, the kernel of the diamond matrix over `𝔽₂` has dimension `|J(P)| - 1`. With `d = |P| + |Inc(P)|`, the exponent is `t = |J(P)| - 1 - d`, the rational rank is `|E| - d`, the rank over `𝔽₂` is `|E| + 1 - |J(P)|`, and the complex solution group is `(ℂˣ)^d × (ℤ/2ℤ)^t` (`HasSquareRuleRanks`). -/
theorem squareRule_torsion_formula {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] : Module.finrank (ZMod 2) (LinearMap.ker ((squareRuleMatrix P).map (Int.cast : ℤ → ZMod 2)).mulVecLin) + 1 = Fintype.card (LowerIdeal (· ≤ · : P → P → Prop)) ∧ ∃ t rQ r2 : ℕ, Fintype.card P + Fintype.card (IncompPair P) + t + 1 = Fintype.card (LowerIdeal (· ≤ · : P → P → Prop)) ∧ rQ + (Fintype.card P + Fintype.card (IncompPair P)) = Fintype.card (CoverEdge P) ∧ r2 + Fintype.card (LowerIdeal (· ≤ · : P → P → Prop)) = Fintype.card (CoverEdge P) + 1 ∧
      HasSquareRuleRanks P rQ r2 (Fintype.card P + Fintype.card (IncompPair P)) t := by sorry
/-- Proposition 7(1) (Torsion Exponents of Small Posets): the ranks over `ℚ` and `𝔽₂`, the torus dimension `d` and the exponent `t` are `(6, 5, 6, 1)` for the three-element antichain (`J(P) = B_3`), `(4, 4, 10, 0)` for `3 × 4`, `(44, 35, 26, 9)` for `4 × 4`, `(46, 38, 32, 8)` for `3 × 6`, `(175, 132, 51, 43)` for `4 × 5`, `(318, 236, 70, 82)` for `3 × 8` and `(736, 548, 92, 188)` for `4 × 6`. -/
theorem squareRule_torsion_values : HasSquareRuleRanks B3Elem 6 5 6 1 ∧ HasDominoRanks 3 4 4 4 10 0 ∧ HasDominoRanks 4 4 44 35 26 9 ∧ HasDominoRanks 3 6 46 38 32 8 ∧ HasDominoRanks 4 5 175 132 51 43 ∧ HasDominoRanks 3 8 318 236 70 82 ∧
    HasDominoRanks 4 6 736 548 92 188 := by sorry
end DominoLefschetz.Statement
