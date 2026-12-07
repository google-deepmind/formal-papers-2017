# Small Loop Transfer Spaces with Respect to Subgroups of Fundamental Groups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Z. Pashaei, B. Mashayekhy, H. Torabi, and M. Abdullahi Rashid, *Small Loop Transfer Spaces with Respect to Subgroups of Fundamental Groups* (`arXiv:1704.07408`, submitted `2017-04-24`, updated `2017-04-26`).

## Formalization Notes

The notes below record two statements in S. Z. Pashaei, B. Mashayekhy, H. Torabi, and M. Abdullahi Rashid, *Small Loop Transfer Spaces with Respect to Subgroups of Fundamental Groups* (`arXiv:1704.07408`, submitted `2017-04-24`, updated `2017-04-26`, `main.tex`), whose literal hypotheses are insufficient for the stated conclusions, together with compiling counterexamples on canonical topological spaces and repaired formalizations proved under standard Lean axioms.

### 1. Corollary 3.3: Missing right `H`-saturation on `U ⊆ π₁(X, x₀)`

- **Source location**: Section 3, Corollary 3.3 (`main.tex`, lines 575–577).
- **Compiled statement**: Let $H \trianglelefteq \pi_1(X, x_0)$ and let $X$ be a locally path-connected $H$-SLT space at $x_0$. Then any subset $U \subseteq \pi_1(X, x_0)$ containing $H$ is open in $\pi_1^{wh}(X, x_0)$ if and only if it is open in $\pi_1^{qtop}(X, x_0)$.
- **Note**: Corollary 3.2 identifies the quotient topologies $\pi_1^{wh}(X, x_0) / H = \pi_1^{qtop}(X, x_0) / H$. A subset $U \subseteq \pi_1(X, x_0)$ descends to an open subset of the quotient space $\pi_1(X, x_0)/H$ precisely when $U$ is saturated with respect to the quotient projection $\pi_1(X, x_0) \to \pi_1(X, x_0)/H$, i.e., $U \cdot H = U$ ($\forall h \in H, \forall u \in U, u \cdot h \in U$). Containing the identity coset $H$ alone does not guarantee coset saturation for elements $u \in U \setminus H$.
- **Compiling counterexample**: [`exampleSpace_counterexample_cor33`](Papers/arxiv_1704_07408/SeparatingExample.lean) constructs an explicit counterexample satisfying every hypothesis of Corollary 3.3 on `ExampleSpace = S¹ ∨ HA` (the wedge of a circle and the Harmonic Archipelago) at the anchor point `x₁ = exampleAnchorPoint` with the normal subgroup `H = smallGeneratedSubgroup ExampleSpace exampleAnchorPoint`:
  - `ExampleSpace` is path-connected and locally path-connected, `H` is normal in `π₁(ExampleSpace, x₁)`, and `ExampleSpace` is `H`-SLT at `x₁` (in fact `H`-SLT everywhere).
  - Because `ExampleSpace` is semilocally simply connected at `x₁`, `WhiskerFundamentalGroup ExampleSpace x₁` has the discrete topology.
  - Choosing a loop `γ₀` representing `g₀ ∉ H` (a circle loop transported from the wedge basepoint to `x₁`) and setting `U = H ∪ {g₀}`, we have `H ⊆ U` and `U` is open in `whiskerGroupTopology ExampleSpace x₁`.
  - However, `U` is not open in `qtopTopology ExampleSpace x₁`: if `U` were `qtop`-open, then since `H` is `qtop`-open, `⊥ = H ∩ (fun β ↦ β * γ₀)⁻¹(U)` would also be `qtop`-open, forcing `ExampleSpace` to be SLT by Proposition 3.4, contradicting `not_isSLTSpace_exampleSpace`.
- **Amended formalization**:
  - [`isOpen_whisker_iff_isOpen_qtop_of_mul_subset`](Papers/arxiv_1704_07408/TopologyComparison.lean) proves the equivalence under the sharp right `H`-saturation hypothesis `∀ h ∈ H, ∀ u ∈ U, u * h ∈ U`.
  - [`isOpen_whisker_iff_isOpen_qtop_of_subgroup_le`](Papers/arxiv_1704_07408/TopologyComparison.lean) establishes the special case where `U = K` is any subgroup satisfying `H ≤ K`.
  - [`isOpen_whisker_iff_isOpen_tau_of_mul_subset`](Papers/arxiv_1704_07408/SubgroupOpenness.lean) provides the corresponding `H`-saturated comparison for `tauTopology` (Remark 3.11).

### 2. Corollary 3.9: Missing path-connectedness and local path-connectedness of `X`

- **Source location**: Section 3, Corollary 3.9 (`main.tex`, lines 673–675).
- **Compiled statement**: Let $p : \tilde{X} \to X$ be an $\mathbf{lpc}_0$-covering map with $p_* \pi_1(\tilde{X}, \tilde{x}_0) = H \le \pi_1(X, x_0)$ and let $X$ be $H$-SLT at $x_0$. If $|p^{-1}(x_0)| < \infty$, then $p$ is a semicovering map.
- **Note**: Even under the paper's standing hypothesis that $X$ is path-connected (Section 1, line 215), the proof of Corollary 3.9 invokes Proposition 3.5 (which requires $X$ to be locally path-connected) and concludes that openness of $H$ in $\pi_1^{qtop}(X, x_0)$ makes $p$ a semicovering map (which likewise requires local path-connectedness of $X$, since a semicovering map is a surjective local homeomorphism from the locally path-connected domain $\tilde{X}$). Without local path-connectedness of $X$, a finite-fiber $\mathbf{lpc}_0$-covering map over a path-connected $H$-SLT base need not be a local homeomorphism.
- **Compiling counterexample**: [`planarCombSpace_counterexample_cor39`](Papers/arxiv_1704_07408/SubgroupOpenness.lean) realizes a counterexample on the planar comb space `X = PlanarCombSpace` with basepoint `x₀ = PlanarCombSpace.zeroZero`, subgroup `H = ⊥`, and endpoint projection `p = endpointProjWh`:
  - `PlanarCombSpace` is path-connected (`PathConnectedSpace X`) and simply connected (hence semilocally simply connected and `⊥`-SLT at `x₀`).
  - `p` is bijective, so it has unique path lifting (making `p` an `IsLPC0CoveringMap`), satisfies `p_* π₁ = ⊥`, and has singleton fiber `|p⁻¹(x₀)| = 1 < ∞`.
  - If `p` were a semicovering map, it would be a continuous open bijection and hence a homeomorphism from the locally path-connected space `WhiskerEndpointSpace x₀ ⊥` onto `PlanarCombSpace`, contradicting `PlanarCombSpace.not_locallyPathConnectedSpace`.
- **Amended formalization**: [`isSemicoveringMap_of_isLPC0CoveringMap_of_finite_fiber`](Papers/arxiv_1704_07408/SubgroupOpenness.lean) proves the theorem with explicit `[PathConnectedSpace X]` and `[LocallyPathConnectedSpace X]` typeclass assumptions.

## Source & Attribution

- **Title**: *Small Loop Transfer Spaces with Respect to Subgroups of Fundamental Groups*
- **Author(s)**: S. Z. Pashaei, B. Mashayekhy, H. Torabi, M. Abdullahi Rashid
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1704.07408 (`arXiv:1704.07408v2`, submitted 2017-04-24, updated 2017-04-26); arXiv math.AT (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 26 numbered definitions, lemmas, propositions, theorems, and corollaries together with all 4 numbered remarks and examples from Sections 1–3 of `main.tex` (up to `\end{document}`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external theorem axioms.

Two compiled statements in the preprint omit necessary hypotheses:

- **Corollary 3.3** omits right `H`-saturation (`∀ h ∈ H, ∀ u ∈ U, u * h ∈ U`) on subsets `U ⊆ π₁(X, x₀)` containing `H`. The sharp saturated theorem is proved in `TopologyComparison.lean`, and an explicit counterexample without saturation on `S¹ ∨ HA` is proved in `SeparatingExample.lean`.
- **Corollary 3.9** omits local path-connectedness of `X` (as well as the blanket path-connectedness hypothesis). The amended criterion is proved in `SubgroupOpenness.lean` alongside a counterexample on the path-connected, non-locally-path-connected planar comb space `PlanarCombSpace`.

Details, compiling counterexamples, and amended statements are documented in `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [`EndpointSpace.lean`](Papers/arxiv_1704_07408/EndpointSpace.lean) | `H`-equivalence quotients, compact-open & whisker endpoint topologies, fibers, `π₁^qtop`, `π₁^wh` |
| [`PathLifting.lean`](Papers/arxiv_1704_07408/PathLifting.lean) | `IsSLTAt`, `IsSLTSpace`, `IsHSLTAt`, `IsHSLTSpace`, `IsHSLTPath`, relative Hausdorffness, `IsLPC0CoveringMap`, `IsSemicoveringMap`, Prop 1.3 |
| [`SmallLoopTransfer.lean`](Papers/arxiv_1704_07408/SmallLoopTransfer.lean) | Prop 2.1, Cor 2.3, Thms 2.4–2.5, Cors 2.6–2.9, Prop 2.12, Def 2.13 equivalences, Brazas–Fabel Lemma 9 |
| [`GeneralizedCoverings.lean`](Papers/arxiv_1704_07408/GeneralizedCoverings.lean) | Brazas Lemmas 5.9–5.10, Fischer–Zastrow semicovering theorem, Cor 2.14, Prop 2.15, Cor 2.16 |
| [`TopologyComparison.lean`](Papers/arxiv_1704_07408/TopologyComparison.lean) | Thm 3.1, Cor 3.2, repaired Cor 3.3, topological-group structure on `π₁^qtop / H` and `(p_H⁻¹(x₀))^top` |
| [`Examples.lean`](Papers/arxiv_1704_07408/Examples.lean) | Prop 3.4, hierarchy, Virk's `smallLoopSubgroup` and `smallGeneratedSubgroup`, 3D `HarmonicArchipelago` |
| [`SubgroupOpenness.lean`](Papers/arxiv_1704_07408/SubgroupOpenness.lean) | Prop 3.5, Rem 3.6, Lem 3.7, Cor 3.8, repaired Cor 3.9 + comb counterexample, `π₁^τ`, Brazas Prop 3.16, Rem 3.11 |
| [`SeparatingExample.lean`](Papers/arxiv_1704_07408/SeparatingExample.lean) | Nontriviality of `HarmonicArchipelago` petal loops, §2 HA witness, Example 3.10 on `S¹ ∨ HA`, Cor 3.3 counterexample |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Def 1.1 (L220–222) | `WhiskerEndpointSpace`, `whiskerTopology`, `isTopologicalBasis_whiskerWh`, `endpointProjWh` | `EndpointSpace.lean` |
| Def 1.2 (L229–231) | `IsSLTAt`, `IsSLTSpace` | `PathLifting.lean` |
| Prop 1.3(i)–(ii) (L246–257) | `isHomotopicallyHausdorffRel_of_hasUniquePathLifting`, `hasUniquePathLifting_endpointProjWh_of_isHomotopicallyPathHausdorffRel` | `PathLifting.lean` |
| §1 Brazas Lemmas 5.9–5.10 (L240, L478) | `isLPC0CoveringMap_endpointProjWh_iff_hasUniquePathLifting`, `lpc0CoveringHomeomorphEndpointWh`, `lpc0CoveringFiberHomeomorph` | `GeneralizedCoverings.lean` |
| §2 Normal fiber group (L286–288) | `fiberConcat`, `wellDefined_fiberConcat_iff_normal` | `EndpointSpace.lean` |
| Prop 2.1 (L297–299) | `continuous_fiberConcat_of_continuous_inv`, `isTopologicalGroup_whiskerFiber_of_continuous_inv` | `SmallLoopTransfer.lean` |
| Def 2.2 (L319–321) | `IsHSLTAt` | `PathLifting.lean` |
| Cor 2.3 & L342–343 | `isTopologicalGroup_whiskerFiber_of_isHSLTAt`, `isTopologicalGroup_whiskerQuotient_of_isHSLTAt`, `isTopologicalGroup_whiskerFundamentalGroup_of_isSLTAt` | `SmallLoopTransfer.lean` |
| §2 HA remark (L384) | `discreteTopology_whiskerFundamentalGroup_of_semilocallySimplyConnectedAt`, `isClosed_whisker_bot_haAnchorPoint`, `not_isHomotopicallyHausdorff_haAnchorPoint` | `SeparatingExample.lean` |
| Thm 2.4 (L352–354) | `isHomotopicallyPathHausdorffRel_iff_isHomotopicallyHausdorffRel` | `SmallLoopTransfer.lean` |
| Thm 2.5 (L390–392) | `isHomotopicallyHausdorffRel_iff_isClosed_whisker` | `SmallLoopTransfer.lean` |
| Cor 2.6 (L401–403) | `isHomotopicallyHausdorff_iff_t0Space_whisker` | `SmallLoopTransfer.lean` |
| Cor 2.7 (L407–409) | `isClosed_qtop_iff_isClosed_whisker` | `SmallLoopTransfer.lean` |
| §2 Brazas–Fabel Lem 9 (L417) | `isHomotopicallyPathHausdorffRel_iff_isClosed_qtop` | `SmallLoopTransfer.lean` |
| §2 Fischer–Zastrow semicovering (L416, L678) | `isSemicoveringMap_endpointProjWh_of_isOpen_qtop` | `GeneralizedCoverings.lean` |
| Cor 2.8 (L421–423) | `hasUniquePathLifting_endpointProjWh_iff_isClosed_qtop` | `SmallLoopTransfer.lean` |
| Cor 2.9 (L430–432) | `hasUniquePathLifting_endpointProjWh_of_le_normal` | `SmallLoopTransfer.lean` |
| Def 2.10 & Rem 2.11 (L446–453) | `conjSubgroup`, `IsHSLTSpace` | `PathLifting.lean` |
| Prop 2.12 (L458–460) | `isHSLTSpace_iff_continuous_fiberTransportWh`, `IsHSLTSpace.fiberTransportWhHomeomorph` | `SmallLoopTransfer.lean` |
| Def 2.13 (L471–473) | `IsHSLTPath`, `isHSLTPath_iff_conjSubgroup`, `isHSLTSpace_iff_forall_isHSLTPath` | `PathLifting.lean`, `SmallLoopTransfer.lean` |
| Cor 2.14 (L482–484) | `nonempty_fiberHomeomorph_of_isLPC0CoveringMap` | `GeneralizedCoverings.lean` |
| Prop 2.15 (L492–494) | `isHSLTPath_lift_of_isSemicoveringMap`, `isHSLTPath_lift_of_isSemicoveringMap_basepoint` | `GeneralizedCoverings.lean` |
| Cor 2.16 (L502–504) | `isSLTSpace_of_isSemicoveringMap` | `GeneralizedCoverings.lean` |
| Thm 3.1 (L529–531) | `isHSLTSpace_iff_whiskerTopology_eq_topTopology`, `isHSLTSpace_iff_forall_whiskerTopology_eq_topTopology`, `topEndpointSpaceHomeomorphWhisker` | `TopologyComparison.lean` |
| Cor 3.2 & L342 (L566–568) | `isHSLTAt_iff_isHomeomorph_topFiberEquivWhiskerFiber`, `isHSLTAt_iff_isHomeomorph_qtopQuotientEquivWhiskerQuotient`, `isTopologicalGroup_qtopQuotient_of_isHSLTAt`, `isTopologicalGroup_topFiber_of_isHSLTAt` | `TopologyComparison.lean` |
| Cor 3.3 (L575–577, repaired) | `isOpen_whisker_iff_isOpen_qtop_of_mul_subset`, `isOpen_whisker_iff_isOpen_qtop_of_subgroup_le`, `exampleSpace_counterexample_cor33` | `TopologyComparison.lean`, `SeparatingExample.lean` |
| Prop 3.4 (L608–610) | `isHSLTSpace_of_isOpen_qtop` | `Examples.lean` |
| Prop 3.5 (L623–625) | `isOpen_whisker_iff_isOpen_qtop_of_isHSLTAt` | `SubgroupOpenness.lean` |
| Rem 3.6 (L646–648) | `isOpen_overgroup_whisker_iff_isOpen_overgroup_qtop` | `SubgroupOpenness.lean` |
| Lem 3.7 (L654–656) | `isHomotopicallyHausdorffRel_iff_t2Space_whiskerFiber` | `SubgroupOpenness.lean` |
| Cor 3.8 (L666–668) | `IsLPC0CoveringMap.t2Space_fiber`, `t2Space_fiber_of_isLPC0CoveringMap` | `SubgroupOpenness.lean` |
| Cor 3.9 (L673–675, repaired) | `isSemicoveringMap_of_isLPC0CoveringMap_of_finite_fiber`, `planarCombSpace_counterexample_cor39` | `SubgroupOpenness.lean` |
| Ex 3.10 (L684–686) | `ExampleSpace`, `isSemilocallySmallGenerated_exampleSpace`, `example310_separates_isHSLTSpace_from_isSLTSpace` | `SeparatingExample.lean` |
| Rem 3.11 & Brazas Prop 3.16 (L689–691) | `TauFundamentalGroup`, `tauTopology`, `isOpen_tauTopology_iff_isOpen_qtopTopology_of_subgroup`, `isHSLTAt_iff_isHomeomorph_tauQuotientEquivWhiskerQuotient`, `isOpen_whisker_iff_isOpen_tau_of_mul_subset`, `isOpen_whisker_iff_isOpen_tau_of_isHSLTAt` | `SubgroupOpenness.lean` |

## Upstream Carriers Reused

- Endpoint spaces and quotient projections build on `TauCeti.UniversalCover.SubgroupQuotient` and `TauCeti.AlgebraicTopology.UniversalCover.Classification.SubgroupQuotient` (`TauCeti.UniversalCover.BasedPath`).
- Tube-neighborhood partition arguments reuse `TauCeti.Topology.Homotopy.TubeNeighborhood`.
- Separating examples reuse `Circle.fundamentalGroupMulEquiv_expLoop`, `TauCeti.WedgeSum`, `TauCeti.SemilocallySimplyConnectedSpace`, `TauCeti.circleChordHomotopy`, `TauCeti.normalizeToSphere`, and `EuclideanSpace ℝ (Fin 3)` (with `PlanarCombSpace` constructed directly in `SubgroupOpenness.lean`).

## Verification

Run from the package root:

```bash
lake build --no-ansi -q Papers_arxiv_1704_07408
```
