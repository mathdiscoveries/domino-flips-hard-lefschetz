# Formalization Barriers for `domino-flips-hard-lefschetz` (`DominoLefschetz`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Coverage Summary

The companion paper (*Domino Flip Lattices (Width >= 3): sl_2 Obstructions & SCDs*)
proves **14 main results**
(`Thm. 1`, `Cor. 2`, `Cor. 3`, `Thm. 4`, `Thm. 5`, `Prop. 6`, `Prop. 7`, `Thm. 8`, `Prop. 9`,
`Thm. 10`, `Thm. 11`, `Thm. 12`, `Prop. 13`, `Thm. 14`) plus **3 supporting lemmas**
(`Lem. 18`, `Lem. 21`, `Lem. 22`) and `Prop. 19` (explicit interior-height ideal bijection;
with `Def. 20` defining graded operators), and lists **1 open conjecture block** (`Conj. 15`,
Conjectures A–D, excluded from proved denominators).

- **Formalized in pure-kernel Lean 4 + Mathlib (`10` of `14` main results = `12` compared
  declarations, `3` of `3` supporting lemmas = `4` compared declarations, `35` Lean-proved
  sub-theorems of Propositions 7, 9, and 13 and Theorem 14, and `17` additional structural theorems
  across Tracks 1, 3, and 4 = `68` compared theorems verified by the pinned local kernel-bound
  receipt `DominoLefschetz/receipt.json`, with `Challenge.lean`, `Solution.lean`, and
  `comparator.json` configured for the pending official Palomar Comparator run;
  `769` declarations explicitly listed for `#print axioms` in `DominoLefschetz/Verify.lean`; `366` Sanity theorems in `DominoLefschetz/Sanity.lean`):**
  `Thm. 1`, `Cor. 2`, `Cor. 3`, `Thm. 4`, `Thm. 5`, `Prop. 6`, `Thm. 8`, `Thm. 10`, `Thm. 11`,
  `Thm. 12`, `Lem. 18`, `Lem. 21`, `Lem. 22`, the universally quantified finite-grid Thurston
  height-to-ideal order isomorphism (`Prop. 19`, `thurston_poset_bijection`), and the algebraic
  and certificate cores of `Prop. 7(1)–(3)` (including the elementary complex group splitting
  `G ≃* T × (ℤ/2ℤ)^t ≃* (ℂˣ)^d × (ℤ/2ℤ)^t`, the `2,447 × 1,153` `L(3, 6)` degree-1 local Laurent
  Gordan dual obstruction, the contrasting `L(4, 4)` 14-term primal certificate, and the exponent
  `t = |J(P)| - 1 - |P| - |Inc(P)|` with its values on `B_3` and six boards), `Prop. 9(1)`,
  `Prop. 13` (universal `0 ≤ p ≤ m` unimodality and intra-fiber SCD classification for the
  abstract five-slice graded poset model `markovFiberSet m p`, and for the one-step extensions of
  every balanced symmetric chain of Markov words, which are order-isomorphic to it), and
  `Thm. 14(1)–(2)` (no quotient of `T(V_1)` by an invariant ideal has the target characters, and the
  restrictions on added generators `W_2`). `Solution.lean` and the `DominoLefschetz` library use zero `sorry`, zero `native_decide`,
  and standard axioms `{propext, Quot.sound, Classical.choice}` only (`Challenge.lean` intentionally holds 68 `sorry` specification placeholders).
- **Remaining partially or non-Lean main results (`4` of `14`, plus `1` open block):** documented
  below with their narrowed residual `outside_lean_class` (`external_literature_not_in_mathlib`
  or `external_compute_scale`) and the specific Mathlib library gaps and external computations
  currently outside Lean.

## Residual Parts and Their Barriers

### 1. Proposition 7 (`prop_2torsion_laurent`, `outside_lean_class: external_literature_not_in_mathlib`)
- **Already in pure-kernel Lean 4 (19 compared theorems `C16`–`C20`, `C40`–`C48`, `C56`–`C58`, `C67`–`C68`):**
  - `Prop. 7(1)` algebraic core and elementary complex group splitting: general cover-nonvanishing
    (`π I J ≠ 0` on all cover edges) `(S)`-solution squared 3-cube cross-ratio over any integral
    domain (`squareRule_cube3_squared_cross_ratio`, strengthening `cube3_squared_cross_ratio`),
    `B_3` sign-flip sharpness and non-liftability over any integral domain with `-1 ≠ 1`
    (`b3_squareRule_sharpness`, `b3_two_torsion_separation`), soundness of `Φ = squareRuleParam`
    (satisfying `(S)` whenever `r x y * r y x = 1` on incomparable pairs), preservation of cover
    nonvanishing when in addition `f x ≠ 0` and `r x y ≠ 0` on incomparable pairs, and recovery of
    `f` everywhere and `r` on all incomparable pairs from equal cover weights for nonvanishing
    `(f_1, r_1)` with comparable entries of `r` arbitrary (`squareRuleParam_spec`), universal exponent-2 factorization `π^2 ∈ im(Φ)` for
    cover-nonvanishing solutions over any field (`squareRule_sq_factors_through_phi`), positive
    factorization `Φ_{R_{>0}}` over any linear ordered field (`squareRule_pos_factors_through_phi`),
    vanishing of 2-torsion on full-support cover-supported `sl_2` lifts over any field
    (`coverSl2_edgeProd_factors_through_phi`), and the unconditional elementary complex group
    decomposition (`squareRule_complex_group_decomp`) combining `G^2 ≤ T` and squaring surjectivity
    on `T = im(Φ_{ℂˣ})` with rational kernel identification (`ker(M_ℚ) = im(Φ_ℚ)` + rank-nullity)
    and an `𝔽₂`-linear complement in `ker(M(S) mod 2)` to establish
    `G ≃* T × (ℤ/2ℤ)^t ≃* (ℂˣ)^d × (ℤ/2ℤ)^t` with `d = |P| + |Inc(P)| = |E| - rk_ℚ(M(S))` and
    `t = rk_ℚ(M(S)) - rk_{𝔽₂}(M(S)) = dim_{𝔽₂} ker(M(S) mod 2) - d`.
  - `Prop. 7(1)` torsion exponents: for every finite poset the kernel of `M(S) mod 2` has dimension
    `|J(P)| - 1`, so `t = |J(P)| - 1 - |P| - |Inc(P)|` (`squareRule_torsion_formula`), and `t` is
    `1` for `J(P) = B_3` and `0, 9, 8, 43, 82, 188` on `3×4, 4×4, 3×6, 4×5, 3×8, 4×6`
    (`squareRule_torsion_values`).
  - `Prop. 7(2)`: existential compared statement on `L(3, 4)` over `ℚ` asserting a
    signed cover-supported `sl_2` triple with nonzero integer cover edge products in
    `{-8, -2, 2, 6, 8, 18}` and at least one negative edge product (`signed_cover_sl2_witness_3x4`,
    discharged in `AlgebraicGlue.lean` by concrete `11 × 11` witness matrices), exact rank-1/rank-`(N - 1)` count asymmetry
    `d_1 = b - a ≠ b - a + 1 = d_{N-1}` for all `2 ≤ a < b` (`even_rect_rank1_asymmetry`), and
    unconditional characteristic-zero field impossibility of square matrices `E, F` solving
    `[E, F] = H`, `[H, E] = 2E`, `[H, F] = -2F` for the lattice's fixed centered rank Cartan
    `H = cartanH` on `L(2a, 2b)` for all `2 ≤ a < b` (`even_rect_no_sl2_triple`).
  - `Prop. 7(3)` width obstruction and degree-1 local Laurent cone certificates:
    `width(P_{3, 2k}) = k` for all `k ≥ 2` and no 4-cube in `P_{3, 6}`
    (`domino3_antichain_card_le`, `domino3_exists_antichain_card_k`, `domino3x6_no_four_cube`);
    the ratio-only `L(3, 6)` degree-1 local Laurent cone Gordan dual obstruction
    (`domino3x6_localLaurent_gordan_nogo`, for the ratio-only multiplier family `IsLocalLaurentMult`
    comprising identity, inverses of row-monomial ratio factors—`r`-parts only, excluding `f(x)^{-1}`—and
    single ratio variables `r_{a, b}^{±1}` on `I ∪ addable(I)`: proving that the coefficient matrix
    `Φ` has size `2,447 × 1,153` (one row per support monomial across `2,447` support monomials and
    one column per allowed `(ideal, multiplier)` pair across `1,153` indexed pairs),
    exhibiting an everywhere strictly positive integer dual `u > 0` with `Φᵀ u = 0` via
    zero-Mathlib sharded pure-kernel verification, and establishing over any linearly ordered
    commutative ring that no signed finite linear combination of these `1,153` shifted conservation
    polynomials yields a Laurent polynomial with nonnegative coefficients at every support monomial
    and at least one strictly positive coefficient); and the contrasting `L(4, 4)` 14-term signed
    linear combination with scalar weights `-1` (`domino4x4_localLaurent_primal_cert`, whose
    resulting Laurent polynomial has nonnegative coefficients at every support monomial, with
    exactly 6 strictly positive monomial coefficients summing to `8`).
- **Narrowed residual barriers (Mathlib + external finite census):**
  1. **External literature / Mathlib barrier (`external_literature_not_in_mathlib`):** The abstract
     complex solution group splitting `G ≃* T × (ℤ/2ℤ)^t ≃* (ℂˣ)^d × (ℤ/2ℤ)^t` with exact `d` and
     `t` is proved unconditionally in pure-kernel Lean 4 (`squareRule_complex_group_decomp`).
     The residual external-literature barrier is narrowed strictly to the scheme-theoretic /
     toric binomial ideal primary decomposition and rectangular `ℤ`-Smith Normal Form invariant
     factor interpretation of the lattice ideal `I_{L_S} ⊂ ℂ[x_e^{±1}]` defined by the (in
     general non-saturated) square-rule row lattice `L_S = im_ℤ(M(S)^T) ⊂ ℤ^E` — i.e., localized
     at the coordinate variables `x_e` (equivalently, polynomial-ring ideal saturation
     `(I_{S,\mathrm{poly}} : (\prod x_e)^\infty)`), which is distinct from saturating the
     exponent lattice `L_S` inside `ℤ^E` (whose Laurent ideal over `ℂ` is prime and does not
     separate the `2^t` components arising from the 2-torsion of `ℤ^E / L_S`) (D. Eisenbud and
     B. Sturmfels, *Binomial ideals*, Duke Math. J. 84 (1996), no. 1, 1–45, Corollary 2.2).
     Mathlib v4.35.0 provides `Submodule.smithNormalForm` for submodule inclusions over `ℤ`, but
     the explicit matrix-level invariant-factor diagonalization bridge for the square-rule exponent
     lattice `L_S`, the Eisenbud–Sturmfels cellular/binomial ideal primary decomposition for
     `I_{L_S}`, and the coordinate-variable localization/saturation bridge remain outside Lean.
  2. **Separate finite board census (`external_compute_scale`):** The 8-board single-`2s`-cube
     (`s ≤ 3`) exhaustive search across `{3×4, 4×4, 3×6, 3×8, 4×5, 5×4, 4×6, 6×4}` (`2` vs. `0`
     sign contradictions) and the lower-germ `Q_{\le d}` parameter-count comparison are finite
     computations outside Lean, made by the paper's script (linked in the last section). It tests every
     single `2s`-cube with `s ≤ 3` on these eight boards, and it compares the equation and parameter
     counts for `(m × n, d)` in `{(3×4, 3), (3×6, 2), (4×4, 3), (4×5, 3), (3×8, 2), (4×6, 3), (5×6, 4)}`
     and for the controls `(4×4, 2)` and `(4×3, 3)`. No compared Lean theorem states either result.
     The script also checks a second signed triple on `L(3, 4)`, with edge products in
     `{-8, -6, 4, 6, 12, 16}`. The compared theorem `signed_cover_sl2_witness_3x4` asserts only that
     one with edge products in `{-8, -2, 2, 6, 8, 18}` exists. (The `2,447 × 1,153` `L(3, 6)` Gordan
     dual certificate and `L(4, 4)` 14-term primal certificate are retired from this barrier and
     now proved unconditionally in pure-kernel Lean 4 as `C57`–`C58`.)

### 2. Proposition 9 (`prop_dipole_frontier`, `outside_lean_class: external_compute_scale`)
- **Already in pure-kernel Lean 4 (5 compared theorems `C24`–`C25`, `C49`–`C51`, alongside `C23`
  Theorem 8):**
  - On all admissible rectangles `m, n ≥ 3` with `Even (m * n)`: dipole moment swap
    `(X, Y, X̄, Ȳ) ↦ (Ȳ, X̄, Y, X)` and `D ↔ D̄` (`dipole_transpose_swap`), and exact transpose
    covariance of `opUsdx` (`(1 + D)(1 + D̄)`) and `opUsdp` (`1 + D^2 + D̄^2`), contrasted with the
    explicit `3 × 4` refutation of `opUdip` (`1 + D`) (`opUsdx_opUsdp_transpose_covariant`) and
    the exact discrepancy and `3 × 4` refutation of `opUsd` (`opUsd_transpose_discrepancy`,
    `opUsd_not_transpose_covariant_3x4`).
  - For all natural dimensions `m, n : ℕ`: exact coboundary identity
    `w_lin = 1 + D + D̄ = 1 + x_i(X_tot - x_i) + x_j(Y_tot - x_j)` identifying `opUlin m n` with a
    unit join-irreducible weighting `weightedU a` over `ℚ`, together with Hard Lefschetz failure
    of `(opUlin 4 4)^2` on `V_4` and `(opUlin 4 4)^6` on `V_2` on the `4 × 4` board
    (`opUlin_coboundary_identity`).
  - In the library, outside the compared theorems: the rank `5` over `ℚ` of `U_lin^2` and
    `U_naive^2` on the `6`-dimensional `V_4` of `L(4, 4)`, with vectors that span the kernels
    (`rank_linU`, `rank_naiveU_zero` in `DominoLefschetz/DipoleRank.lean`).
- **Narrowed residual barriers (external computations currently outside Lean):**
  1. The full-rank frontier modulo primes consists of two lists of 28 oriented boards, which share
     27 boards. `U_dip` and `U_tc` were tested modulo `10^9+7` and `10^9+9`, and their list also
     contains `3 × 16`. `U_{sd,×}` was tested modulo `10^9+33` and `10^9+87`, and its list contains
     `8 × 5` instead. On the boards with symmetric ranks the tests are of the Hard Lefschetz maps
     `V_r → V_{N-r}`. On `3 × 16` (`29,681` tilings, `150,536` cover edges) the peak level `V_15`
     has `2,577` elements. Its own Hard Lefschetz map is the identity, and the largest nontrivial
     one, `V_14 → V_16`, is `2,518 × 2,518`. On `4 × 6`, `4 × 8`, `4 × 10` and their transposes the
     records are for all pairs of levels. The largest of these boards is `4 × 10 / 10 × 4`
     (`18,061` tilings, `90,364` cover edges). There, for `U_dip` and for `U_tc`, modulo each of
     `10^9+7` and `10^9+9`, `66` direct rank queries in each of these two orientations certify all `595` rank pairs by the unimodal-envelope argument: the
     level sizes rise to a peak and then fall, and full rank on the queried pairs gives full rank on
     the other pairs by composing and factoring injective and surjective maps.
     These results are archived summaries of runs of two C programs, kept in
     `inputs/c99_rank_records.json` beside the paper's script. The script does not run the C programs.
     For one orientation of each of the 17 shapes in the list of `U_dip` and `U_tc` it recomputes the
     numbers of tilings and cover edges, `N`, the peak level size and the largest weights, and
     compares them with the records. For `U_{sd,×}` it checks only the number of boards, that `8 × 5`
     is among them and `3 × 16` is not, and the recorded primes. So, apart from the ranks over `ℚ` in
     item 3, the ranks of these three operators rest on the archived summaries. They remain
     currently outside Lean (no pure-kernel Lean checker or benchmark for these matrix sizes is
     pinned in this package).
  2. The numbers of covers on which `U_naive` fails covariance on
     each tested board are finite computations of the companion paper outside Lean.
  3. The companion `q`-raising failure verifies `6 × 6` symbolic determinants of `U_4`, `U_5`,
     and `U_5 U_4` in `ℤ[q]` on `L(4, 4)` (`36` tilings total) across all `24` corner orderings
     and `50` random full-`P_{4, 4}` orderings. Separately, for `U_dip` and `U_tc`, the paper's
     script computes exact ranks over `ℚ`: on all `55` pairs of levels of `L(4, 4)`, and on `L(4, 6)`
     only on the four pairs `(4, 14)`, `(8, 9)`, `(8, 10)`, `(9, 10)` at which the plain `U` fails.
     Full rank on all `171` pairs of levels of `L(4, 6)` is a result modulo primes from the records
     of item 1. These checks also remain currently outside Lean in the companion materials.

### 3. Proposition 13 (`prop_width3_scd_frontier`, `outside_lean_class: external_compute_scale`)
- **Already in pure-kernel Lean 4 (3 compared theorems `C59`–`C61`):**
  - Universal `0 ≤ p ≤ m` classification of the abstract five-slice graded poset model
    `markovFiberSet m p ⊂ [-m, m] × [-2, 2]` (`markovFiber_scd_unimodal_iff`):
    for ALL natural numbers `0 ≤ p ≤ m` (including the endpoint cases `p = 0` and `m = p = 0`),
    the abstract five-slice model `markovFiberSet m p` (ordered componentwise and graded by
    `r + y`) has unconditionally symmetric ranks (`d_{-s} = d_s`), admits an intra-fiber symmetric
    chain decomposition iff `p ≤ 3` (via explicit 1-chain construction at `m = p = 0` and 3-chain
    closed-form partition for `m ≥ 1`, `p ≤ 3`), is rank-unimodal iff `p ≤ 3`, and exhibits the
    exact bimodal rank dip `d_{-(m-1)} = 4`, `d_0 = 3`, `d_{m-1} = 4` whenever `4 ≤ p ≤ m` (in
    particular refuting unimodality and intra-fiber SCDs on `markovFiberSet 4 4`).
  - One-step extensions of a balanced symmetric chain `B(m, p)` of Markov words of any positive
    length: the letter `-2` can be appended exactly on the `p` lowest ranks and `2` exactly on the
    `p` highest, and the extension fiber is order-isomorphic to `markovFiberSet m p` with matching
    centered ranks (`balancedChain_extension_orderIso`). So the fiber itself has symmetric level
    sizes, an SCD iff `p ≤ 3`, unimodal level sizes iff `p ≤ 3`, and the `4, 3, 4` dip for `p ≥ 4`
    (`balancedChain_extension_classification`).
- **Residual parts (external computations currently outside Lean):**
  1. The 15/15 exact symmetric chain decompositions (`14` canonical shapes up to transpose) up to
     `3 × 16` (`29,681` tilings, `2,577` chains) and `6 × 6` (`6,728` tilings, `571` chains) are
     produced by middle-outward simultaneous Dinic max-flow; encoding and checking these
     chain-partition certificates (up to `29,681` elements and `2,577` chains) remain currently
     outside Lean in the companion materials (no pure-kernel Lean checker or benchmark for these
     partitions is pinned in this package).
  2. The finite local inductive barrier censuses (`0/4` greedy peelings on `W_3`, `0/6,144`
     2-bit state-parenthesization rules on `U_3`, `0/698` Greene–Kleitman linear extensions on
     `P_{3, 6}`, and `2/720` per orientation / `4/720` across either orientation of unrestricted
     permutations on the 6-element poset `P_{3, 4}`) are finite
     computations outside Lean, made by the paper's script (linked in the last section). Each covers
     only the poset named with it, whereas `C59`–`C61` are proved in Lean for all `0 ≤ p ≤ m`.

### 4. Theorem 14 (`thm_transfer_alg`, `outside_lean_class: external_compute_scale`)
- **Already in pure-kernel Lean 4 (8 compared theorems `C52`–`C54`, `C62`–`C66`):**
  - Exact integer Chevalley `sl_2` matrix identities `(sl2E1, sl2F1, sl2H1)` on `Fin 12`, and proof
    over every commutative ring `K` and parameter tuple that all twelve explicit coordinate tensors
    `transferGen11` satisfy `applyE3 = 0` with support contained in total `v1Weight` `10`
    (`transfer_sl2_chevalley_and_hw11_generators`).
  - **Chart-free rank-12 linear independence of the twelve explicit coordinate tensors**
    (`transfer_M5_generators_linearIndependent`): over every characteristic-zero commutative
    integral domain `K`, at every tuple with nonzero coordinate blocks `(a0, a1, a2) ≠ 0`,
    `(b0, b1, b2) ≠ 0`, and `(c0, c1) ≠ 0`, the twelve explicit coordinate tensors `transferGen11`
    are linearly independent in `Fin 12 × Fin 12 × Fin 12 → K`.
  - Exact finite `sl2CharMul 36` arithmetic for the degree 0–4 hypothetical target character tables
    `c_0..c_4` and `h_0..h_4` generated by `transferQ1` and `transferQ2`: `sl2CharDim 36` dimensions
    `(1, 12, 107, 888, 7224)` for `c_0..c_4` and `(1, 12, 108, 900, 7332)` for `h_0..h_4`,
    difference tables `transferV1^2 - h_2 = [13] + [11] + [7] + [5]` (`dim 36`) and
    `transferV1^2 - c_2 = [13] + [11] + [7] + [5] + [1]` (`dim 37`), degree-3 `d = 13, 11` entries
    `transferV1^3 = (19, 23)`, `((transferV1^2 - h_2) * transferV1) = ((transferV1^2 - c_2) * transferV1) = (6, 6)`,
    `c_3 = h_3 = (8, 12)`, `sl2CharDim 36 transferSym2V1 = 78` and exact positive excess
    `[15] + [11] + [9] + [7] + 2[3]` of total dimension `48`, and degree-4 entries
    `(1, 3, 3, 5, 13, 18, 22)` at `d = 33, 31, 29, 27, 25, 23, 21`
    (`transfer_character_dimensions_and_deficits`).
  - **No quotient by an invariant ideal has the target characters** (`transfer_no_invariant_ideal`): for every
    two-sided ideal `I` of the free algebra `T(V_1)` over `ℂ` that is closed under the derivations
    extending `E` and `F`, the quotient does not have the characters `c_1, c_2, c_3` in degrees
    `1, 2, 3`, nor `h_1, h_2, h_3`. `I` need not be homogeneous, and its relations in degree `≥ 3`
    are arbitrary. The proof assumes such characters. The one of degree `2` gives highest-weight
    vectors of weights `12, 10, 6, 4` in `I`. Both placements of them in degree `3` give at least `12`
    independent highest-weight vectors of weight `10` in `I`, where the character of degree `3` allows
    only `11`. It uses a
    direct argument (raising maps onto every weight space of positive weight) in place of complete reducibility.
  - **Restrictions on added generators `W_2` in degree `2`**, for a finite-dimensional
    `sl_2(ℂ)`-module `W_2` given in a basis of weight vectors: the same conclusion for `T(V_1 ⊕ W_2)`
    when all weights of `W_2` are `≤ 1` (`transfer_low_weight_extension_no_go`), when `dim W_2 ≤ 3`
    and no basis vector has weight `2` (`transfer_small_extension_no_go`), and, with `W_2` minimal,
    when all weights are `≤ 6` and weights `2` and `4` are equally frequent, as for `[5]` and `[7]`
    (`transfer_five_seven_extension_no_go`); and `dim W_2 ≥ 48` if the quotient is commutative with
    degree-`2` character `c_2` or `h_2` (`transfer_commutative_extension_bound`).
- **Residual parts (external computations currently outside Lean):**
  1. The degree-`3` ranks of the explicit relation spaces for which no deficit remains, for
     `W_2 = [3], [9], [11], [15], [17]`. For `W_2 = [3]` the paper computes that the ideal generated
     by its quadratic relations has dimension `853` (for `h_3`), and `877` or `859` (for `c_3`, by the
     choice of the relation `[1]`), in a free space of dimension `1,800`, and that `47`, and `35` or
     `53`, further cubic relations complete it. So Lean proves that the extensions listed above fail,
     and not that `W_2 = [3]` succeeds through degree `3`. No pure-kernel Lean checker or benchmark
     for these ranks is pinned in this package.
  2. The degree-`4` multiplicities for `W_2 = [3]` (`I_4 ≥ [21]^2`), from exact `ℚ` ranks on
     `V_1^{⊗4} / ⟨I_2⟩` at weights `20, 22, …, 32` (corresponding to irreps `[21]` through `[33]`,
     since the largest weight of `V_1^{⊗4}` is `32`) inside the `12^4 = 20,736`-dimensional ambient
     tensor space. No pure-kernel Lean checker or benchmark for this rank computation is pinned in
     this package either.

### 5. Conjecture 15 (`conj_open`, `open`)
- Explicitly unsettled Conjectures A–D: (A) odd-by-even unitary Peck and SCD existence
  (necessarily non-`τ`-paired on `L(3, 2k)`), (B) all-`(m, n)` full rank for `U_dip`, `U_tc`, and
  `U_{sd, ×}`, (C) non-existence of strictly positive cover-supported `sl_2` triples outside
  `{3 × 4, 4 × 3}` and open signed/complex full-support cover-supported `sl_2` existence on
  `L(4, 4)`, and (D) `sl_2`-positivity of plethysms `s_λ[k_m]`. Excluded from proved-result
  denominators by design.

## Modeling Note (`DominoElem m n` vs. Planar Graph Matchings)

`DominoElem m n` with `dominoLe m n` models the interior flip-height join-irreducible poset
`P_{m, n}` directly via the closed-form height bounds `hMin m n`, `hMax m n`, and directed
Thurston metric `dTh`. Pure-kernel Lean 4 now proves unconditionally for all `m, n ≥ 3` with
`Even (m * n)` not only `hMin_valid_thurston` and `hMin_le_valid_thurston` but the complete
universally quantified finite-grid order isomorphism `thurston_poset_bijection` (`ThurstonHeightGrid
m n ≃ LowerIdeal (dominoLe m n)` via the explicit `dTh`-attaining diagonal-pair + straight-segment
path bound, `h_min ≤ h ≤ h_max`, `h ≡ h_min (mod 4)`, mutually inverse maps `Ψ` and `Φ`, and
correspondence of Hasse covers `I ⋖ J` with single `+4` interior plaquette height flips), plus
exact lower-ideal counts `|J(P_{3, 2k})| = 11, 41, …, 29,681` for `k = 2..8`
(`domino3_card_values_to_3x16`), matching OEIS A001835. Interpreting these lower-ideal counts
(and height-function grids) as planar domino tiling counts relies externally on W. P. Thurston (1990)
general planar domino-matching graph-to-height correspondence (outside Lean). Separately, the
paper's script enumerates all domino tilings of the nine boards
`3×4, 4×3, 4×4, 3×6, 6×3, 4×5, 5×4, 3×8, 4×6` and checks that their height functions correspond
one-to-one to the order ideals of `P_{m, n}`. That is a finite computation outside Lean, whereas
`thurston_poset_bijection` is proved for all `m, n ≥ 3` with `Even (m * n)`.

## The Paper's Script

The script is in the `paper` folder of the public package:
`https://github.com/mathdiscoveries/domino-flips-hard-lefschetz/blob/main/paper/compute.py`.
