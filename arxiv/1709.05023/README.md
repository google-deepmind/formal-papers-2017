# Formalization of `arxiv:1709.05023`

> This formalization is of v1 of the paper on arXiv (see [`formalization.yaml`](formalization.yaml) for details). The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Lifting shadings on symmetrically self-dual subfactor planar algebras*
- **Author(s)**: Zhengwei Liu, Kim Morrison, David Penneys
- **Copyright**: Copyright © 2017 Zhengwei Liu, Kim Morrison, David Penneys (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/1709.05023> (`arXiv:1709.05023v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Formalization License**: Apache-2.0
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint, prepared with the participation of Kim Morrison (one of the original authors). No endorsement by the other original authors or copyright holders is implied.

## Overview

This package formalizes the main theorem (**Theorem A**) of Liu, Morrison and Penneys, *Lifting shadings on symmetrically self-dual subfactor planar algebras* (`arXiv:1709.05023v1`), together with the classification of bicharacters in **Example 2.4** and the results on group subfactor planar algebras in Section 3 (**Thm. 3.1** and **Thm. 3.2**).

Theorem A says that a shaded planar algebra `P` with a symmetric self-duality `Φ : P ≅ P.dual`, `Φ² = id`, is the re-shading of an unshaded planar algebra supported in even degrees. Theorems 3.1 and 3.2 identify the self-dualities of the group subfactor planar algebra of a finite abelian group `A` with the non-degenerate bicharacters on `A`, the symmetric self-dualities corresponding to the symmetric bicharacters.

The Lean modules are in `Papers/arxiv_1709_05023/`.

Section 1 of the paper:

- `PlanarTangle.lean`: coloured operads presented by partial compositions, and `PlanarTangleSystem`, an interface for the operads of unshaded and shaded planar tangles with the operations `S ↦ S^op`, `S ↦ S^un` and `U ↦ sh(U)` of Notation 1.1, Remark 1.2 and Definition 1.6. The composition rule for `sh` in Definition 1.6 is derived from the interface.
- `PlanarAlgebra.lean`: algebras over a coloured operad, unshaded and shaded planar algebras, the dual planar algebra and (symmetric) self-dualities (Definition 1.3), re-shading (Definition 1.4), and shaded planar `∗`-algebras.
- `LiftShading.lean`: the unshaded planar algebra `Φ.lift` of Definition 1.7, **Theorem A**, Example 1.8 and Remark 1.9.
- `ConcreteWitness.lean`: a `PlanarTangleSystem` of cabling tangles with rotations, and a symmetrically self-dual shaded planar algebra over it with box spaces `ℂ × ℂ`, on which Theorem A and Example 1.8 are evaluated.

Sections 2 and 3:

- `Bicharacter.lean`: bicharacters on finite abelian groups, their orthogonality relations, and the classification of non-degenerate symmetric bicharacters on `ℤ/2 × ℤ/2` and on `ℤ/4` stated in **Example 2.4**.
- `TwoBox.lean`: the 2-box spaces `P^A_{2,±}` of the group subfactor planar algebra, with their multiplication, coproduct, adjoint, contragredient, trace and string Fourier transforms.
- `TwoBoxIso.lean`: **Theorems 3.1 and 3.2** on 2-boxes, proved unconditionally.
- `GroupSubfactor.lean`: **Theorems 3.1 and 3.2** for the whole planar algebra, for every `ExchangeRelationGroupSubfactor` (see "Scope & Omissions" below).
- `TwoBoxModel.lean`: a planar algebra satisfying the hypotheses of `ExchangeRelationGroupSubfactor`, for every finite abelian group.
- `GroupSubfactorWitness.lean`: Theorems 3.1 and 3.2 evaluated on `ℤ/2 × ℤ/2`, with a symmetric and a non-symmetric bicharacter.

## Main Results

All declarations are in the namespace `Papers.arxiv_1709_05023`.

| Source Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Definition 1.3 (dual, symmetric self-duality) | `ShadedPlanarAlgebra.dual`, `SymmetricSelfDuality` | `PlanarAlgebra.lean` |
| Definition 1.4 (re-shading) | `UnshadedPlanarAlgebra.reShade`, `UnshadedPlanarAlgebra.reShadeSymmetricSelfDuality` | `PlanarAlgebra.lean` |
| Definition 1.6 (composition rule for `sh`) | `PlanarTangleSystem.sh_partialComp_unshaded`, `PlanarTangleSystem.sh_partialComp_shaded` | `PlanarTangle.lean` |
| Definition 1.7 (the unshaded planar algebra `Q`) | `SymmetricSelfDuality.lift` | `LiftShading.lean` |
| **Theorem A** | `theorem_A` | `LiftShading.lean` |
| Example 1.8 (one-click rotation) | `example_1_8` | `LiftShading.lean` |
| Remark 1.9 (the correspondence is bijective) | `liftReShadeIso` | `LiftShading.lean` |
| Example 2.4, `ℤ/2 × ℤ/2` | `example_2_4_zmod2Prod` | `Bicharacter.lean` |
| Example 2.4, `ℤ/4` | `example_2_4_zmod4` | `Bicharacter.lean` |
| **Thm. 3.1** on 2-boxes | `twoBoxBicharacterEquiv`, `twoBoxIsoOfBicharacter_phiMinus_apply` | `TwoBoxIso.lean` |
| **Thm. 3.2** on 2-boxes | `theorem_3_2_twoBox` | `TwoBoxIso.lean` |
| **Thm. 3.1** | `ExchangeRelationGroupSubfactor.theorem_3_1`, with formulas `theorem_3_1_phiMinus_apply`, `theorem_3_1_phiPlus_apply`, `theorem_3_1_symm_apply` | `GroupSubfactor.lean` |
| **Thm. 3.2** | `ExchangeRelationGroupSubfactor.theorem_3_2` | `GroupSubfactor.lean` |
| Theorem A applied to `P^A_•` (end of Section 3) | `ExchangeRelationGroupSubfactor.liftOfSymmetricBicharacter` | `GroupSubfactor.lean` |
| Theorem A and Example 1.8 are not vacuous | `theorem_A_and_example_1_8_nonvacuous` | `ConcreteWitness.lean` |
| Theorems 3.1 and 3.2 are not vacuous | `theorem_3_1_and_3_2_nonvacuous`, `exchangeRelationGroupSubfactor_nonvacuous` | `GroupSubfactorWitness.lean` |

## Scope & Omissions

- **Planar tangles are axiomatized, not constructed.** Planar tangles up to isotopy are not built topologically. Section 1 is formalized over `PlanarTangleSystem`, which records the two operads of tangles, the operations `op`, `forget` and `sh`, and the properties of these that the paper uses, including the existence and uniqueness of the checkerboard shading (Definition 1.6) and the fact that the total number of boundary points of a tangle is even. Theorem A, Example 1.8 and Remark 1.9 hold for every such system. `ConcreteWitness.lean` shows that the interface is satisfiable in a non-trivial way: `cableTangleSystem` is a system of cabling tangles with rotations (rotations are recorded as integers, so a full rotation of an input disk is not identified with the identity, and the input disks are linearly ordered, so that relabelling the input disks of a tangle changes it, see `cableUnshaded_reindex_swap_ne`), and `swapShadedPlanarAlgebra` is a planar algebra over it with two different symmetric self-dualities.
- **Liu's theorem on exchange relation planar algebras is a hypothesis.** The paper deduces Theorems 3.1 and 3.2 from a computation with 2-boxes together with two results from the literature: the group subfactor planar algebra `P^A_•` is an exchange relation planar algebra (Landau, [Lan02]), and a map of 2-boxes of such a planar algebra extends uniquely to a `∗`-isomorphism of planar algebras once it is compatible with the adjoint, the trace, the contragredient, the multiplication and the coproduct (Liu, [Liu16, Thm. 2.26]). The 2-box computation is formalized in full: `twoBoxBicharacterEquiv` and `theorem_3_2_twoBox` are unconditional. Neither `P^A_•` in all degrees nor Liu's theorem is formalized. Instead, the structure `ExchangeRelationGroupSubfactor T A` records what the paper uses about `P^A_•`: a shaded planar `∗`-algebra whose 2-box spaces are identified with `TwoBoxPlus A` and `TwoBoxMinus A`, such that restriction to 2-boxes is a bijection from the `∗`-isomorphisms `P^A_• ≅ (P^A_•).dual` onto `GroupSubfactorTwoBoxIso A`, and such that a `∗`-automorphism which is the identity on 2-boxes is the identity. `ExchangeRelationGroupSubfactor.theorem_3_1` and `ExchangeRelationGroupSubfactor.theorem_3_2` are proved for every such structure. The hypotheses are jointly satisfiable: `twoBoxGroupSubfactor A` in `TwoBoxModel.lean` is an instance for every finite abelian group `A`. That instance is a small model, with box spaces `ℂ` in degree 0, `TwoBoxPlus A` and `TwoBoxMinus A` in degree 2 and zero in all other degrees; it is not Landau's planar algebra `P^A_•`.
- **Omitted results.** **Corollary B** (the existence of `ℤ/2`-graded unitary fusion categories with fusion graphs `4442` and `3333`) and **Examples 2.1, 2.2, 2.3 and 2.5** are not formalized, and neither are the Tambara-Yamagami categories of **Example 2.4** (only the classification of bicharacters stated there is). These depend on constructions that are not available in Mathlib or PaperLib: the spoke subfactor planar algebras of Morrison and Penneys ([MP15]) and the passage from factor planar algebras to unitary fusion categories of Brothier, Hartglass and Penneys ([BHP12], [HP17]). They are left out, without axioms.

## Formalization Notes

While formalizing `arXiv:1709.05023v1` we noticed a number of omissions, type mismatches, and typographical slips in the manuscript. None of them affects the truth of the main results once the statements are made precise; in each case the Lean development formalizes the corrected statement. Line numbers refer to `LiftingShadings.tex` of `v1`. The items are listed roughly in order of mathematical significance.

### Section 3 (group subfactors)

1. **Thm. 3.1, converse: the extracted bicharacter is non-degenerate (statement and proof, lines 357-358 and 437-475).** The forward direction assumes `χ` is a non-degenerate bicharacter, but the converse only concludes that the coefficients `χ(g, h)` of a shaded planar algebra `∗`-isomorphism form a bicharacter. Non-degeneracy is needed for the correspondence to be a bijection and is used in the proof of Thm. 3.2 (the orthogonality `∑_h χ(gk, h) = d^2 δ_{gk, e}`, lines 494-496) and in the parametrization of Example 2.4. It does hold, because `Φ_-` is invertible; we state the converse with the non-degeneracy conclusion and prove it in `bicharacterOfTwoBoxIso_isNonDegenerate`, so that `twoBoxBicharacterEquiv` and `ExchangeRelationGroupSubfactor.theorem_3_1` are bijections onto non-degenerate bicharacters.
2. **Thms. 3.1 and 3.2: the two string Fourier transforms (lines 346, 352, 379, 484, 496, 500, 510).** Line 346 types `ℱ : P^A_{2,+} → P^A_{2,-}`, but `ℱ` and `ℱ^{-1}` are subsequently applied on both shadings. For example `Φ_+ := ℱ^{-1} Φ_- ℱ` (line 352) needs a map `P^A_{2,+} → P^A_{2,-}` on the left, which `(ℱ_+)^{-1}` is not; similarly `(Φ_- ℱ)^2 = ℱ^2` (lines 484, 496, 500) composes `ℱ` with itself, and line 510 applies `ℱ^{-1}` to an element of `P^A_{2,+}`. The intended reading distinguishes the `+`-shaded 1-click rotation `ℱ_+ : P^A_{2,+} → P^A_{2,-}` (`stringFourierPlus`) from the `-`-shaded one `ℱ_- : P^A_{2,-} → P^A_{2,+}` (`stringFourierMinus`, with `ℱ_-(ℱ_+(P_k)) = P_{k^{-1}}`). Then `Φ_+ := ℱ_-^{-1} Φ_- ℱ_+`, `ℱ(P_{g^{-1}}) = ℱ_-^{-1}(P_g)`, and `Φ^2 = 1` if and only if `(Φ_- ℱ_+)^2 = ℱ_- ℱ_+`. The formalization uses this reading throughout (`GroupSubfactorTwoBoxIso`, `phiPlus_stringFourierMinus`).
3. **Proof of Thm. 3.1, converse: the trace-Fourier step (lines 468-473).** Line 468 rewrites `d Tr(ℱ(P_g) Φ_-^{-1}(P_{h_1 h_2}))` as `d Tr(P_g ℱ^{-1}(Φ_-^{-1}(P_{h_1 h_2})))`. With `ℱ^{-1}` read literally as `(ℱ_+)^{-1}` this equality is false: since `Tr_-(ℱ_+(P_g) ℱ_+(P_k)) = δ_{k, g^{-1}}` while `Tr_+(P_g P_k) = δ_{k, g}`, the right-hand side equals `χ(g^{-1}, h_1 h_2)` rather than `χ(g, h_1 h_2)`. The final equality on line 473 makes the compensating error, identifying `χ(g^{-1}, h_1) χ(g^{-1}, h_2)` with `χ(g, h_1) χ(g, h_2)`. The two errors cancel, so the conclusion is correct, but both displayed equalities fail whenever `χ` takes non-real values (for instance `χ(a, b) = i^{ab}` on `Z/4Z`). The repair uses `ℱ_-` in place of `ℱ^{-1}`: the adjunction `Tr_-(ℱ_+(x) u) = Tr_+(x ℱ_-(u))` (`traceMinus_stringFourierPlus_mul`) together with the fact that `ℱ_-` carries the coproduct of `P^A_{2,-}` to the product of `P^A_{2,+}` (`stringFourierMinus_coprod`); this is the argument formalized in the `map_mul_right'` field of `bicharacterOfTwoBoxIso`. The same display also drops the subscript in `Φ^{-1}(P_{h_2})` (lines 470-472, which should read `Φ_-^{-1}(P_{h_2})`) and has an extra opening parenthesis on line 470.
4. **Proof of Thm. 3.1, converse: the normalization `χ(g, e) = 1` (line 463).** The manuscript writes `χ(g, e) = d Tr(ℱ(P_g) P_e) = 1`, dropping the `Φ_-^{-1}` from `χ(g, h) = d Tr(ℱ(P_g) Φ_-^{-1}(P_h))`. As written the product `ℱ(P_g) P_e` mixes `P^A_{2,-}` and `P^A_{2,+}`, and reading `P_e` as `ℱ(P_e)` gives `d Tr_-(ℱ(P_g) ℱ(P_e)) = d δ_{g, e}` rather than `1`. The correct computation uses that `d P_e` is the unit for the coproduct of `P^A_{2,+}`, so `Φ_-^{-1}(d P_e) = ∑_k ℱ(P_k)` and `χ(g, e) = Tr_-(ℱ(P_g) ∑_k ℱ(P_k)) = 1`. This is how `χ(g, 1) = 1` is proved in the `map_one_right'` field of `bicharacterOfTwoBoxIso`.
5. **Proof of Thm. 3.1, Steps 1, 3 and 5: missing outer `Φ_-` (lines 376-382, 407-408, 427, 431-434).** In Step 1 the terms `ℱ(P_{g^{-1}}) = ℱ^{-1}(P_g) = (ℱ(P_g))^*` should each be wrapped in `Φ_-(...)`. In Step 3 the last two terms should read `Φ_-(ℱ(P_{g^{-1}})) = Φ_-(ℱ(\overline{P_g})) = Φ_-(\overline{ℱ(P_g)})`, the final equality being the one the step is meant to establish. In Step 5 the closing parenthesis of `Φ_-(ℱ(P_{g_2}))` is missing on line 427, and `ℱ(P_{g_2})`, `ℱ(P_{g_1} P_{g_2})` and `ℱ(P_{g_1}) * ℱ(P_{g_2})` on lines 431-434 should be `Φ_-(ℱ(P_{g_2}))`, `Φ_-(ℱ(P_{g_1} P_{g_2}))` and `Φ_-(ℱ(P_{g_1}) * ℱ(P_{g_2}))`. With `Φ_-` restored all five preservation properties hold and are proved in `twoBoxIsoOfBicharacter`.
6. **Proof of Thm. 3.1, converse: cross-reference (line 445).** "By the computation in Step 3" should be "Step 4": multiplicativity is Step 4, while Step 3 concerns the contragredient.
7. **Proof of Thm. 3.2: notation (line 494).** `χ(g + k, h)` should be `χ(gk, h)`; the group `A` is written multiplicatively everywhere else in Section 3.
8. **Section 3, closing paragraph (line 521).** "the unshaded planar algebra" is followed by the notation for the shaded planar algebra `P^A_•`; what is meant is the unshaded lift of `P^A_•` produced by Theorem A (formalized as `ExchangeRelationGroupSubfactor.liftOfSymmetricBicharacter`).

### Section 1 (Theorem A)

9. **Proof of Theorem A: omitted verifications (lines 130 and 178-252).** Line 130 says that the proof consists of showing that `Z_un` is well defined, and lines 178-252 verify `Z_un(U ∘_i V) = Z_un(U) ∘_i Z_un(V)` only when every disk of `U` and `V` has an even number of boundary points (an assumption not restated on line 179). Not addressed are (a) compositions involving tangles with an odd boundary disk, where `Z_un` is zero; these require the planar parity fact that the total number of boundary points over all disks of a tangle is even (`PlanarTangleSystem.even_sum`), so that an all-even composite cannot arise from gluing odd pieces; (b) identity tangles; and (c) the statement of Theorem A itself, namely that re-shading `Q_•` recovers `(P_•, Φ)`. For (c) one must check that `(id, Φ_+) : Q_•.reShade → P_•` intertwines the actions of all shaded tangles `S`, including those with `±_0(S) = -`, for which `sh(S^un) = S^op`. All three are proved: `SymmetricSelfDuality.lift` covers all unshaded tangles, and `reShadeLiftIso` and `reShadeLiftIso_intertwines` give the isomorphism `Q_•.reShade ≅ P_•` intertwining shading-swap with `Φ`, as packaged in `theorem_A`.
10. **Definition 1.7: indexing of `k_i` and the odd case (lines 111, 139-155, 203-204).** Notation 1.5 (line 111) defines `k_i(T)` as the number of boundary points of `D_i(T)`, but from line 153 on `k_i` denotes half that number (in `⊗_{i=1}^t P_{k_i,+} → P_{k_0,+}`, said on line 155 to define a map `⊗_{i=1}^t Q_{2k_i} → Q_{2k_0}`, and again in `id_{k_j,+}` on lines 203-204). Writing `k_i(U) = 2 m_i`, the map is `⊗_{i=1}^t P_{m_i,+} → P_{m_0,+}`. In addition, the definition begins "First, given an unshaded tangle `U` so that `k_i(U) ∈ 2Z` for all `i`" with no matching second clause; the intended definition is `Z_un(U) = 0` when some disk of `U` has an odd number of boundary points, since `Q_n = 0` for odd `n`. `SymmetricSelfDuality.liftZ` makes both points explicit (`liftZEven` on even tangles, zero otherwise).
11. **Proof of Theorem A, Case 2: swapped branch conditions (lines 200-208).** In the display computing `Φ_{±_j(sh V)} ∘ ψ_j(sh V)`, the conditions are interchanged: by Definition 1.7, `Φ_- ∘ Φ_+ = id` is the case `±_j(sh V) = -` and `Φ_+ ∘ id = Φ_+` is the case `±_j(sh V) = +`. The concluding identity `Φ_{±_j(sh V)} ∘ ψ_j(sh V) = ψ_j(sh V^op)` is correct as stated and is used in `LiftShading.lean`.
12. **Example 1.8: `k ≥ 1` (line 162).** For the 1-click rotation `F` to have shaded input disk (`sh(F) : P_{k,-} → P_{k,+}`), there must be at least two strands, i.e. `k ≥ 1`; with no strands the annulus is a single region and the shading cannot change. The concrete witnesses `cableOneClickRotation` and `theorem_A_and_example_1_8_nonvacuous` take `1 ≤ k` as a hypothesis.
13. **Minor slips in Section 1.** In Definition 1.6, the composition rule (line 118) does not repeat that `U` and `V` have an even number of boundary points on every disk (which is needed for `sh` to be defined), and the clause "where `∓_i(sh U) = -±_i(sh U)`" (line 126) defines a symbol that is first used on line 226. In Case 1 of the proof of Theorem A (line 189), the tensor product `⊗^u_{i=1} ψ_ℓ(sh U)` should be indexed by `ℓ = 1, ..., u`.

### Section 2 (examples)

14. **Example 2.4: qualifiers (lines 300, 309, 312-313, 335).** The counts "only two inequivalent symmetric bicharacters on `Z/2Z ⊕ Z/2Z`" and "only 2 inequivalent symmetric bicharacters on `Z/4Z`" are counts of *non-degenerate* symmetric bicharacters; if degenerate ones are included there are four classes on each group. Both `example_2_4_zmod2Prod` and `example_2_4_zmod4` state the non-degenerate classification. The group `A` is implicitly assumed finite on lines 300 and 335 (needed for `m ⊗ m = ⊕_{a ∈ A} a` and `d = √|A|`); Thm. 3.1 itself does say "finite", and all Section 2 and 3 results here assume `[Fintype A]`. On line 309, the equivalence of Tambara-Yamagami categories in [TY98] is equivalence as tensor (monoidal) categories. (The Tambara-Yamagami categories themselves are not formalized.)
15. **Example 2.2: spelling (line 288).** "principle graphs" should be "principal graphs". (Example 2.2 is not formalized.)
