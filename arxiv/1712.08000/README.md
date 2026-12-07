# The construction and deformation of BiHom-Novikov algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, propositions, theorems, corollaries, and examples from
Shuangjian Guo, Xiaohui Zhang, and Shengxiang Wang, *The construction and deformation of
BiHom-Novikov algebras* (`arXiv:1712.08000v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The following clarifications and discrepancies in `main.tex` (`arXiv:1712.08000v1`) were
identified during formalization. Each refuted statement is accompanied by a compiling
counterexample on a verified algebraic carrier in `Papers/arxiv_1712_08000/Errata.lean` and a
sharp amended theorem in `Constructions.lean`, `Quadratic.lean`, or `Deformations.lean`.

### 1. Proposition 2.2, Equation `(2.5)` (`main.tex:254-288`)

- **Compiled statement**: Proposition 2.2 states equations `(2.4)` and `(2.5)` for an arbitrary
  BiHom-Novikov algebra `(A, μ, α, β)` (and prints the typographical slip
  `[β(x), α(y)] = β(x)α(y) - β(x)α(y)` for `β(x)α(y) - β(y)α(x)` at `main.tex:260`).
- **Note**: Equation `(2.4)` holds for every BiHom-Novikov algebra (`bihomNovikov_jacobi_left`),
  whereas the proof of equation `(2.5)` at `main.tex:282-285` applies `α⁻¹` and requires
  bijectivity of `α` (no inverse of `β` is needed). Without bijectivity of `α`, equation `(2.5)`
  fails in general (for instance, on `Fin 4 → R` with `μ(x, y) = (0, 0, x₀ y₁ + x₃ y₂, 0)`,
  `α(x) = (0, x₁, 0, 0)`, and `β = id`, where the left-hand side of `(2.5)` evaluates to
  `e₂ ≠ 0` at `(e₀, e₁, e₃)` over any nontrivial commutative ring `R`, compiled as
  `nonBijAlpha4_isBiHomNovikov` and `prop2_2_jacobi_right_counterexample` in
  `Papers/arxiv_1712_08000/Errata.lean`).
- **Formalization**: `bihomNovikov_jacobi_right` in `Papers/arxiv_1712_08000/Constructions.lean`
  includes bijectivity of `α` (`α : A ≃ₗ[R] A`, with arbitrary `β : A →ₗ[R] A`) explicitly.

### 2. Proposition 3.3 and Corollary 3.4 (`main.tex:477-523`)

- **Compiled statement**: Proposition 3.3 states that for any quadratic BiHom-Novikov algebra
  `(A, μ, α, β, B)` with bijective `α, β` satisfying `(3.3)` (`B(α(x), y) = B(x, α(y))` and
  `B(β(x), y) = B(x, β(y))`), the sub-adjacent BiHom-Lie algebra `(A, [·, ·], α, β)` equipped
  with `B_{α,β}(x, y) = B(α(x), y)` is a quadratic BiHom-Lie algebra; Corollary 3.4 makes the
  analogous claim for the twisted bracket `[x, y]' = [α(x), β(y)]` with `(α, β)` and `B_α`.
- **Note**: In the proof of Proposition 3.3 (`main.tex:490-491`), invariance `(3.2)`
  (`B(β(x)α(y), α(z)) = B(α(x), β(y)α(z))`) is applied with `α²(z)` in place of `α(z)`, yielding
  `B(α²(x), β(y)α(z))` instead of `B(α(x), β(y)α²(z))`. Even when `α = β` is a self-adjoint
  involution, `B_α` need not be `αβ`-invariant for `[·, ·]` (whereas the untwisted form `B` is
  always `αβ`-invariant, making `(A, [·, ·], α, β, B)` a quadratic BiHom-Lie algebra for arbitrary
  regular `(α, β)` satisfying `(3.3)`). Similarly, for Corollary 3.4, even
  when `α` and `β` are self-adjoint involutions, `(A, [·, ·]', α, β, B_α)` can fail both
  BiHom-skew-symmetry and invariance of `B_α` (both `αβ`-invariance and ordinary Lie invariance).
- **Counterexamples and formalization**: In `Papers/arxiv_1712_08000/Errata.lean`,
  - `signInvV6_isQuadraticBiHomNovikov` and `prop3_3_counterexample` construct a `6`-dimensional
    `2`-step nilpotent involutive quadratic BiHom-Novikov algebra `(V6 R, mulV6 R, σ, σ, B)` with
    self-adjoint involution `σ(a, b, c, a', b', c') = (-a, -b, c, -a', -b', c')` over any
    commutative ring `R` with `(2 : R) ≠ 0`, showing that `B_σ` fails `σ²`-invariance for `[·, ·]`;
  - `cor3_4_witness_isQuadraticBiHomNovikov` and `cor3_4_counterexample` construct a `6`-dimensional
    `2`-step nilpotent involutive quadratic BiHom-Novikov algebra
    `(V6 R, mulV6Cor34 R, id, σ, B)` (with `mulV6Cor34 R x y = (0, 0, 0, x₁ y₂, -x₂ y₀, x₀ y₁)`
    and self-adjoint involutions `α = id`, `β = σ`) over any commutative ring `R` with
    `(2 : R) ≠ 0`, showing that `[u, v]' = [u, σ(v)]` fails BiHom-skew-symmetry at `(e₀, e₂)`
    (hence `IsQuadraticBiHomLie`), `αβ`-invariance at `(e₀, e₁, e₂)`, and ordinary Lie invariance
    for `B_id = B` at `(e₀, e₁, e₂)`.
  Sharp positive versions are proved in `Papers/arxiv_1712_08000/Quadratic.lean`:
  `IsQuadraticBiHomNovikov.subAdjacent_isQuadraticBiHomLie` (using the untwisted form `B` for
  arbitrary regular `(α, β)` satisfying `(3.3)`, alongside `subAdjacent_isQuadraticBiHomLie_of_id_left`
  for `α = id` with `B_id` and `IsQuadraticNovikov.subAdjacent_isQuadraticBiHomLie` for
  `α = β = id`) and `IsQuadraticBiHomNovikov.involutiveTwistedBracket_isQuadraticHomLie` (when
  `α = β` is a self-adjoint involution, `(A, [·, ·]'', id, B_α)` with `[x, y]'' = [α(x), α(y)]`
  is a quadratic Hom-Lie algebra).

### 3. Proposition 3.5 (`main.tex:525-535`)

- **Compiled statement**: For an involutive quadratic BiHom-Novikov algebra `(A, μ, α, β, B)`
  satisfying `(3.3)` (`B(α(x), y) = B(x, α(y))` and `B(β(x), y) = B(x, β(y))`), Proposition 3.5
  states (with the misprint `x ⋆ y = α(x) ⋆ β(y)` for `x ⋆ y = α(x)β(y)`) that `(A, ⋆, B)` is
  a quadratic Novikov algebra.
- **Note**: Applying `(3.2)` and `(3.3)` yields
  `B(β(x), y ⋆ z) = B(x ⋆ y, β(z))` (and `B(α(x), β(y) ⋆ α(z)) = B(β(x) ⋆ α(y), α(z))` as
  in `main.tex:531-532`), so `B_β(x, y) = B(β(x), y)` is invariant under `⋆` (and `B` itself is
  invariant when `β = id`), whereas untwisted `B` fails `B(x, y ⋆ z) = B(x ⋆ y, z)` in general
  even when `α = β` and `(3.3)` holds.
- **Counterexample and formalization**: `prop3_5_counterexample` in
  `Papers/arxiv_1712_08000/Errata.lean` constructs the `2`-dimensional involutive quadratic
  BiHom-Novikov algebra `(V2 R, μ, α, α, B)` over any commutative ring `R` with
  `μ(x, y) = (-x₀ y₀ + x₁ y₁, x₀ y₁ + x₁ y₀)`, `α(a, b) = (a, -b)`, and `B(x, y) = x₀ y₀ + x₁ y₁`
  (satisfying `(3.3)`), showing `B(e₀, e₁ ⋆ e₁) = 1 ≠ -1 = B(e₀ ⋆ e₁, e₁)` whenever `(2 : R) ≠ 0`.
  In `Quadratic.lean`, `IsQuadraticBiHomNovikov.twistedMul_novikov_and_inv` proves the general
  `β`-twisted identity, `IsQuadraticBiHomNovikov.twistedMul_isQuadraticNovikov_twistedBilinForm`
  proves `IsQuadraticNovikov (twistedMul μ α β) (twistedBilinForm B β)` when `β` is self-adjoint,
  and `IsQuadraticBiHomNovikov.twistedMul_isQuadraticNovikov_of_id` proves untwisted
  `IsQuadraticNovikov` when `β = id`.

### 4. Theorem 3.6 (`main.tex:549-565`)

- **Compiled statement**: Under the standing assumption that `α, β` are commuting algebra
  automorphisms (`main.tex:442`), Theorem 3.6 asserts for any regular quadratic BiHom-Novikov
  algebra `(A, μ, α, β, B)` that `[β(x), α(y)] ∈ Z(A)` for all `x, y ∈ A` and that the
  sub-adjacent BiHom-Lie algebra `HLie(A)` is `2`-step nilpotent.
- **Note**: `2`-step nilpotency of `HLie(A)` (and `[β(x), α(y)] ∈ C(HLie(A))`) holds
  unconditionally for arbitrary commuting automorphisms `α, β`, whereas `[β(x), α(y)] ∈ Z(A)`
  fails in general when `β² ≠ id` and `β` is not self-adjoint with respect to `B`—even in the
  Hom-Novikov case `α = β`. (The proof at `main.tex:554` also prints a typographical slip
  `α(x)(β(y)α(z)) - α(x)(β(y)α(z))`.)
- **Counterexample and formalization**: `thm3_6_counterexample` in
  `Papers/arxiv_1712_08000/Errata.lean` constructs the `6`-dimensional regular quadratic
  Hom-Novikov algebra `(V6 R, mulNilp6 R, scaleAut6 R, scaleAut6 R, bilinNilp6 R)` over any
  commutative ring `R` with invertible `2` and `α = β = diag(2, -1, -2, 1, -1, 2)`, showing
  `[α(e₀), α(e₁)] ∉ algCenter (mulNilp6 R)` whenever `(6 : R) ≠ 0`. In `Quadratic.lean`,
  `IsQuadraticBiHomNovikov.subAdjacent_twoStepNilpotent` proves `[β(y), α(z)] ∈ lieCenter` and
  `2`-step nilpotency of `HLie(A)` unconditionally for arbitrary commuting automorphisms `α, β`,
  while `IsQuadraticBiHomNovikov.commutator_mem_center_and_twoStepNilpotent_of_invol_right`
  (`β² = id`), `IsQuadraticBiHomNovikov.commutator_mem_center_and_twoStepNilpotent_of_selfAdj_right`
  (`B(β(x), y) = B(x, β(y))`), and `IsQuadraticNovikov.commutator_mem_center_and_twoStepNilpotent`
  (`α = β = id`) prove full membership in `algCenter μ`.

### 5. Definition 4.2 and Theorem 4.3 (`main.tex:585-600`)

- **Compiled statement**: Definition 4.2 defines `δ¹_hom` and `δ²_hom` with a twist `α⁻¹β` in
  `δ¹_hom`, a positive sign `+ β(x₂) * f(x₁, x₃)` in `δ²_hom`, and untwisted terms
  `f(x₁, x₂) * β(x₃)` and `f(x₂, x₁) * β(x₃)`, and Theorem 4.3 states that `δ²_hom ∘ δ¹_hom = 0`.
- **Note**: With the literal signs and twists printed in Definition 4.2,
  `δ²_hom ∘ δ¹_hom ≠ 0`, contradicting equation `(4.16)` (`main.tex:684`; rewritten at
  `main.tex:693` as `δ²_hom G_n = G_0 ∘_{α,β} G_n + G_n ∘_{α,β} G_0`) and the unnumbered degree-`1`
  equivalence identity in the proof of Theorem 4.8 (`main.tex:739`). (In addition, equations
  `(4.8)–(4.9)` at `main.tex:638-640` omit `∑_{i+j=n}` and equation `(4.17)` at `main.tex:688`
  prints `G_{n-1} ∘_{α,β} G_0` in place of `G_{n-1} ∘_{α,β} G_1`.)
- **Counterexample and formalization**: `thm4_3_raw_counterexample` in
  `Papers/arxiv_1712_08000/Errata.lean` evaluates the printed formula on
  `(A, μ, α, β) = (R, ·, id, id)` and `f = id`, obtaining `δ²_raw(δ¹_raw(id))(1, 1, 1) = 2 ≠ 0`
  whenever `(2 : R) ≠ 0`. In `Deformations.lean`, `coboundary1` and `coboundary2` use the
  canonical deformation-theoretic formulas matching `(4.16)` and `main.tex:693`, for which
  `coboundary2_coboundary1_eq_zero` proves `δ²_hom ∘ δ¹_hom = 0`.

### 6. Example 4.5 and Theorem 4.6 (`main.tex:654-671`)

- **Compiled statement**: For a commutative associative algebra `(A, μ)`, commuting algebra
  endomorphisms `α, β`, and a derivation `D` commuting with `α, β`, Example 4.5 takes
  `G₁(x, y) = α(x)β(y)` as an infinitesimal deformation of `(A, ⋆, α, β)` from Theorem 2.8, while
  Theorem 4.6 (equation `(4.15)`) states that `x *_{ξ} y = α(x) D(β(y)) + ξ x y` defines a
  BiHom-Novikov algebra `(A, *_{ξ}, α, β)` for every scalar `ξ`.
- **Note**: The infinitesimal cocycle `G₁(x, y) = α(x)β(y)` of Example 4.5 satisfies equations
  `(4.10)–(4.13)` for all commuting `α, β`, and the matching `(α, β)`-twisted perturbation
  `x *_{ξ} y = α(x) D(β(y)) + ξ α(x) β(y)` defines a BiHom-Novikov algebra for every scalar `ξ`
  and all commuting `α, β`. By contrast, because the perturbation term `ξ x y` printed in equation
  `(4.15)` is not twisted by `(α, β)`, BiHom-right-commutativity
  `(x *_{ξ} y) *_{ξ} α(z) = (x *_{ξ} z) *_{ξ} α(y)` fails in general when `α ≠ id`.
- **Counterexample and formalization**: `thm4_6_counterexample` in
  `Papers/arxiv_1712_08000/Errata.lean` shows that on `R × R` with coordinate-swap `α`, `β = id`,
  `D = 0`, and `ξ = 1`, BiHom-right-commutativity fails at `x = (1, 0), y = (1, 0), z = (0, 1)`.
  In `Deformations.lean`, `infinitesimalDerivation_isCocycle` and
  `infinitesimalDerivation_right_comm` prove Example 4.5 for arbitrary commuting `α, β`;
  `twistedDerivationDeformation_isBiHomNovikov` proves the matching twisted perturbation
  `α(x) D(β(y)) + ξ α(x) β(y)` for all commuting `α, β` and all `ξ ∈ R`; and
  `exactDerivationDeformation_isBiHomNovikov` proves the literal untwisted formula for
  `α = β = id` (with `ξ = 0` covered by `derivationTwist_isBiHomNovikov` in `Constructions.lean`).

### 7. Definition 4.7, Theorem 4.8, and Theorem 4.9 (`main.tex:702-774`)

- **Compiled statement**: Definition 4.7 (`main.tex:702`), Theorem 4.8 (`main.tex:719, 727-739`),
  and the proof of Theorem 4.9 (`main.tex:758-773`) write the constant term of `g_t` as
  `G_0(α⁻¹β(x), y)` while writing `g'_t(x, y) = ∑_{i ≥ 0} G'_i(x, y) t^i` and defining formal
  deformations in Definition 4.4 (`main.tex:618-620`) with `G_0(x, y) = x * y`.
- **Note**: With `G_0(α⁻¹β(x), y)` in `g_t` alongside `G'_0(x, y) = x * y` in `g'_t`, the
  degree-`0` intertwining equation fails even for `φ_t = id` whenever `α ≠ β`, and the degree-`1`
  equation produces the spurious `α⁻¹β` twist that conflicts with the canonical coboundary `δ¹_hom`
  of Theorem 4.3.
- **Formalization**: `FormalIsomorphism`, `AreEquivalentDeformations`, and
  `AreEquivalentDeformations.infinitesimal_cohomologous` (`Deformations.lean`) together with
  `IsRegularBiHomNovikov.analyticallyRigid_of_trivialSecondCohomology` (`Rigidity.lean`) remove
  the inconsistent `α⁻¹β` twist so that both `g_t` and `g'_t` match Definition 4.4
  (`G_0 = G'_0 = μ`).

## Source & Attribution

- **Title**: *The construction and deformation of BiHom-Novikov agebras*
- **Author(s)**: Shuangjian Guo, Xiaohui Zhang, Shengxiang Wang
- **Copyright**: Copyright © 2017 Shuangjian Guo, Xiaohui Zhang, Shengxiang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1712.08000 (`arXiv:1712.08000v1`); DOI: https://doi.org/10.1016/j.geomphys.2018.06.011; Journal of Geometry and Physics 2018
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Generality**: All algebraic structures and theorems are formalized over an arbitrary
  commutative ring `R` (generalizing the paper's ground field `K`) using `Mathlib` bilinear maps
  (`A →ₗ[R] A →ₗ[R] A`), `LinearEquiv`, `LinearMap.BilinForm R A`, `NonUnitalCommRing`,
  `NonUnitalAlgHom` with `R`-linear derivations (`D(x * y) = D(x) * y + x * D(y)`, without
  requiring a multiplicative identity in `A`), `LinearMap.IsLeftSymmetric`, `LinearMap.BilinLie`,
  and `FormalSeriesModule R A`.
- **Axioms**: Every theorem in `Papers.arxiv_1712_08000` depends exclusively on the standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Statement clarifications**: Seven formalization notes covering Sections 2–4 of
  `arXiv:1712.08000v1` are recorded in `## Formalization Notes` above, with compiling
  counterexamples in `Errata.lean` and sharp amended theorems in `Constructions.lean`,
  `Quadratic.lean`, and `Deformations.lean`.

## Module Overview

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1712_08000/Defs.lean` | Sections 1–3 | BiHom-associative, BiHom-Lie, Novikov, Hom-Novikov, BiHom-Novikov, Rota–Baxter predicates, centers, and non-commutative witnesses |
| `Papers/arxiv_1712_08000/Constructions.lean` | Section 2 | Sub-adjacent BiHom-Lie and Lie algebras (Prop. 2.2, Cor. 2.3, Prop. 2.7), Novikov twists (Props. 2.5–2.6), derivation twist (Thm. 2.8), Rota–Baxter double product (Thm. 2.10) |
| `Papers/arxiv_1712_08000/Quadratic.lean` | Section 3 | Quadratic BiHom-Lie and BiHom-Novikov algebras, twisted bilinear forms (Prop. 3.3, Cor. 3.4, Prop. 3.5), 2-step nilpotency (Thm. 3.6) |
| `Papers/arxiv_1712_08000/Deformations.lean` | Section 4 | BiHom-cochains, coboundary operators `δ¹_hom` and `δ²_hom`, `δ²_hom ∘ δ¹_hom = 0` (Thm. 4.3), formal deformations (Def. 4.4), derivation deformations (Ex. 4.5, Thm. 4.6), cohomological invariance (Thm. 4.8) |
| `Papers/arxiv_1712_08000/Rigidity.lean` | Section 4 | Formal gauge transformations and analytical rigidity when `H²_{α,β}(A, A) = 0` (Thm. 4.9) |
| `Papers/arxiv_1712_08000/Errata.lean` | Sections 2–4 | Compiling counterexamples on verified carriers for the source discrepancies recorded in `## Formalization Notes` |

## Statement Correspondence

Every definition, proposition, corollary, theorem, and example from `main.tex` (`arXiv:1712.08000v1`) is mapped below with its compiled `main.tex` line span and Lean 4 declarations under `Papers.arxiv_1712_08000`:

| Source Item | `main.tex` | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1.1 | `main.tex:187-200` | `IsBiHomAlg`, `IsBiHomAssoc`, `IsHomAssoc` |
| Section 1.2 | `main.tex:203-219` | `IsBiHomLie`, `IsHomLie`, `IsHomLie.toBiHomLie`, `IsBiHomLie.toHomLie_of_bijective` |
| Section 1.3 | `main.tex:221-227` | `IsHomNovikov` |
| Definition 2.1 | `main.tex:239-250` | `IsBiHomNovikov`, `IsNovikov`, `IsBiHomNovikov.isNovikov_of_id`, `IsNovikov.isBiHomNovikov_id`, `IsHomNovikov.isBiHomNovikov`, `IsBiHomNovikov.isHomNovikov_of_eq` |
| Proposition 2.2 | `main.tex:254-288` | `bihomNovikov_jacobi_left`, `bihomNovikov_jacobi_right`, `prop2_2_jacobi_right_counterexample` |
| Corollary 2.3 | `main.tex:290-294` | `subAdjacentBracket`, `IsRegularBiHomNovikov.subAdjacent_isBiHomLie` |
| Definition 2.4 | `main.tex:296-300` | `IsRegularBiHomNovikov`, `IsInvolutiveBiHomNovikov` |
| Proposition 2.5 | `main.tex:306-326` | `twistedMul`, `IsInvolutiveBiHomNovikov.twistedMul_isNovikov` |
| Proposition 2.6 | `main.tex:328-337` | `IsNovikov.twist_isBiHomNovikov` |
| Proposition 2.7 | `main.tex:340-364` | `untwistedBracket`, `IsRegularBiHomNovikov.untwistedBracket_isLie`, `IsRegularBiHomNovikov.untwistedBracketLieRing`, `IsRegularBiHomNovikov.untwistedBracketLieAlgebra`, `involutiveTwistedBracket`, `IsInvolutiveBiHomNovikov.involutiveTwistedBracket_isLie` |
| Theorem 2.8 | `main.tex:366-402` | `derivationTwistMul`, `derivationTwist_isBiHomNovikov` |
| Definition 2.9 | `main.tex:404-409` | `IsBiHomRotaBaxterOp` |
| Theorem 2.10 | `main.tex:411-436` | `rotaBaxterDoubleMul`, `IsBiHomRotaBaxterOp.doubleMul_isBiHomRotaBaxterOp`, `IsBiHomRotaBaxterOp.doubleMul_isBiHomNovikov` |
| Definition 3.1 | `main.tex:445-460` | `IsBiHomLieInvariant` (with `LinearMap.BilinForm.IsSymm`, `LinearMap.BilinForm.Nondegenerate`) |
| Definition 3.2 (BiHom-Lie) | `main.tex:462-467` | `IsQuadraticBiHomLie`, `IsQuadraticHomLie` |
| Definition 3.2 (BiHom-Novikov) | `main.tex:471-475` | `IsQuadraticBiHomNovikov`, `IsQuadraticNovikov` |
| Proposition 3.3 | `main.tex:477-504` | `twistedBilinForm`, `twistedBilinForm_isSymm`, `twistedBilinForm_nondegenerate`, `IsQuadraticBiHomNovikov.subAdjacent_isBiHomLieInvariant`, `IsQuadraticBiHomNovikov.subAdjacent_isQuadraticBiHomLie`, `IsQuadraticBiHomNovikov.subAdjacent_isQuadraticBiHomLie_of_id_left`, `IsQuadraticNovikov.subAdjacent_isQuadraticBiHomLie`, `prop3_3_counterexample` |
| Corollary 3.4 | `main.tex:506-523` | `IsQuadraticBiHomNovikov.involutiveTwistedBracket_isQuadraticHomLie`, `cor3_4_counterexample` |
| Proposition 3.5 | `main.tex:525-535` | `IsQuadraticBiHomNovikov.twistedMul_novikov_and_inv`, `IsQuadraticBiHomNovikov.twistedMul_isQuadraticNovikov_twistedBilinForm`, `IsQuadraticBiHomNovikov.twistedMul_isQuadraticNovikov_of_id`, `prop3_5_counterexample` |
| Centers (`Z(A)`, `C(A)`) | `main.tex:537-547` | `algCenter`, `lieCenter` |
| Theorem 3.6 | `main.tex:549-565` | `IsQuadraticBiHomNovikov.subAdjacent_twoStepNilpotent`, `IsQuadraticBiHomNovikov.commutator_mem_center_and_twoStepNilpotent_of_invol_right`, `IsQuadraticBiHomNovikov.commutator_mem_center_and_twoStepNilpotent_of_selfAdj_right`, `IsQuadraticNovikov.commutator_mem_center_and_twoStepNilpotent`, `thm3_6_counterexample` |
| Definition 4.1 | `main.tex:575-582` | `IsBiHomCochain1`, `IsBiHomCochain2`, `IsBiHomCochain3` |
| Definition 4.2 | `main.tex:585-595` | `coboundary1`, `biHomCircle`, `coboundary2`, `coboundary1_mem`, `coboundary2_mem` |
| Theorem 4.3 | `main.tex:597-605` | `coboundary2_coboundary1_eq_zero`, `IsBiHomCocycle2`, `IsBiHomCoboundary2`, `AreCohomologous2`, `HasTrivialSecondCohomology`, `cocycleSubmodule2`, `coboundarySubmodule2`, `SecondCohomology`, `thm4_3_raw_counterexample` |
| Definition 4.4 | `main.tex:614-642` | `IsFormalDeformation`, `IsFormalDeformation.coeff_right_comm`, `IsFormalDeformation.coeff_circle_sum`, `IsFormalDeformation.infinitesimal_cocycle`, `IsFormalDeformation.higher_coboundary` |
| Example 4.5 | `main.tex:654-659` | `infinitesimalDerivation_isCocycle`, `infinitesimalDerivation_right_comm` |
| Theorem 4.6 | `main.tex:666-671` | `twistedDerivationDeformationMul`, `twistedDerivationDeformation_isBiHomNovikov`, `exactDerivationDeformationMul`, `exactDerivationDeformation_isBiHomNovikov`, `thm4_6_counterexample` |
| Definition 4.7 | `main.tex:702-717` | `FormalIsomorphism`, `AreEquivalentDeformations`, `nullDeformation`, `IsTrivialDeformation`, `IsAnalyticallyRigid` |
| Theorem 4.8 | `main.tex:719-742` | `AreEquivalentDeformations.infinitesimal_cohomologous` |
| Theorem 4.9 | `main.tex:744-774` | `IsRegularBiHomNovikov.analyticallyRigid_of_trivialSecondCohomology` |
