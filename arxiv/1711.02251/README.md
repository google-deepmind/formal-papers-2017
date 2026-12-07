# Formalization of `arXiv:1711.02251v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yongle Jiang's *"Continuous cocycle superrigidity for coinduced actions and relative ends"* (`arXiv:1711.02251v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Continuous cocycle superrigidity for coinduced actions and relative ends*
- **Author(s)**: Yongle Jiang
- **Copyright**: Copyright © 2017 Yongle Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1711.02251 (`arXiv:1711.02251v3`); arXiv math.DS (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_1711_02251/` live inside `namespace Papers.arxiv_1711_02251` and are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on conventions, numbering, and tacit hypotheses from the source paper (`arXiv:1711.02251v3`):

- **Source numbering convention**: In `main.tex`, Section 1 is *Introduction* and all theorem-like environments share section-scoped numbering. Several internal LaTeX labels carry an off-by-one suffix relative to the compiled PDF numbers (for example, Definition 3.2 uses internal label `def 2.6`, Lemma 3.3 uses `lemma 2.2`, Definition 4.1 uses `def 3.1`, and Definition 5.1 uses `def 4.1`). All references below use the compiled PDF numbers.
- **Proposition 2.5 (4), (6), (7), (8) finite-generation conventions**: In Proposition 2.5, item `(4)`, the $e(G)$ equality in `(7)`, and the $e(G/K)$ equality in `(8)` carry the standard tacit finite-generation assumption `[Group.FG G]` from their cited sources (Scott's left coset graph and `Group.groupEndCount`). Alongside the `[Group.FG G]` formulations, `geomEndCount_eq_endCount_leftCosetGraph` applies to any explicit finite generating set `S`, and `(7)`–`(8)` are also proved unconditionally in algebraic relative-end form (`tildeEndCount_eq_tildeEndCount_bot_of_finite`, `tildeEndCount_eq_tildeEndCount_quotient_of_normal`). Item `(6)` (`geomEndCount_mem_of_infiniteIndex_normalizer`) holds and is proved for arbitrary groups `G` and subgroups `K ≤ G` without `[Group.FG G]`.
- **Theorem 1.1 hypotheses**: `main_thm_1` makes the paper's standing discrete-topology convention on the target group `H` explicit via `[DiscreteTopology H]` and strictly generalizes the paper's statement by dropping five hypotheses not required by the proof: `[Infinite G]` (implied by `tildeEndCount G K = 1`), `[MetrizableSpace X]`, `[ContinuousConstSMul K X]`, `[DiscreteTopology G]`, and `[Countable H]`.
- **Theorem 1.2 target group**: `main_thm_2` uses `Multiplicative (ZMod 2)` as the target multiplicative group $\mathbb{Z}/2\mathbb{Z}$, matching the multiplicative cocycle definitions `IsContinuousCocycle` and `IsTrivialCocycle`.
- **Section 7 (Remarks) scope**: Section 7 (*Remarks*) consists of expository remarks and literature references with no additional theorem, lemma, or proposition environments.

## Module Architecture

- `Papers/arxiv_1711_02251/Defs.lean` — Commensurated subgroups (`commensurator_eq_top_iff_exists_finset_mul_subset`, Proposition 2.1), coinduced actions (`CosetSection`, `schreierCocycle`, `CoinducedSpace`, `ShiftSubspace`, `coinducedHomeomorphShiftSubspace`, `coinducedHomeomorphLift`), fixed points (`fixedPoint_coinduced_iff`, Proposition 2.2), B. H. Neumann finite-union index corollary (`finiteIndex_of_eq_biUnion_left_right`, Proposition 2.3), relative ends (`tildeEndCount`, `geomEndCount`), and continuous cocycles (`IsContinuousCocycle`, `IsTrivialCocycle`, `IsContinuousCocycle.exists_finset_eqOn`).
- `Papers/arxiv_1711_02251/CoinducedMeasure.lean` — Coinduced product probability measure (`coinducedProductMeasure`), measurability (`measurable_coinduced_smul`), measure preservation (`isFamilyMeasurePreserving_coinducedProductMeasure`, Proposition 2.4 (1)), and weak mixing (`isFamilyWeaklyMixing_coinducedProductMeasure`, Proposition 2.4 (2)).
- `Papers/arxiv_1711_02251/RelativeEnds.lean` — Finite-index vanishing (`geomEndCount_eq_zero_iff_finiteIndex`, `tildeEndCount_eq_zero_iff_finiteIndex`, Proposition 2.5 (1)), degree-1 cohomology formula (`tildeEndCount_eq_one_add_dimZ2_H1`, Proposition 2.5 (2)), comparison and one-ended descent (`geomEndCount_le_tildeEndCount`, `geomEndCount_eq_one_of_tildeEndCount_eq_one`, Proposition 2.5 (3)), left coset graph identification (`leftCosetGraph`, `geomEndCount_eq_endCount_leftCosetGraph`, `geomEndCount_eq_pairEndCount`, Proposition 2.5 (4)), commensurability invariance (`tildeEndCount_eq_of_commensurable`, `tildeEndCount_eq_groupEndCount_of_finite`, Proposition 2.5 (7)), and normal-subgroup quotient formula (`tildeEndCount_eq_tildeEndCount_quotient_of_normal`, `tildeEndCount_eq_groupEndCount_quotient_of_normal`, Proposition 2.5 (8)).
- `Papers/arxiv_1711_02251/EndsDichotomy.lean` — Three-point trichotomy $\{1, 2, \infty\}$ for algebraic relative ends (`tildeEndCount_mem_of_fg_infiniteIndex_commensurator`, Proposition 2.5 (5)).
- `Papers/arxiv_1711_02251/GeomEndsDichotomy.lean` — Three-point trichotomy $\{1, 2, \infty\}$ for geometric relative ends (`geomEndCount_mem_of_infiniteIndex_normalizer`, Proposition 2.5 (6)).
- `Papers/arxiv_1711_02251/CosetGraph.lean` — Conner–Mihalik coset graph `connerMihalikGraph`, word norm `cosetNorm`, balls `cosetBall`, neighborhoods `cosetNbhd`, local finiteness and connectedness (`connerMihalikGraph_locallyFinite`, `connerMihalikGraph_connected`, Proposition 3.1 (1)), graph end count (`connerMihalikGraph_endCount_eq_tildeEndCount`, Proposition 3.1 (2)), escape radius `escapeRadius` (Definition 3.2), and geodesic lemmas (`exists_geodesic_segment` Lemma 3.3, `exists_biinfinite_geodesic` Lemma 3.4, `nbhd_geodesic_inter_subset_ball` Lemma 3.5).
- `Papers/arxiv_1711_02251/CocycleRigidity.lean` — Cocycle locality radius (`cocycleLocalityRadius`, Definition 4.1), finitely supported configurations (`baseConfig`, `FinitelySupportedConfigs`, `configNorm`, Definition 4.2), walk invariance (`cocycle_walk_eqOn`, Lemma 4.3), transfer map (`cocycleAtBase`, `transferMapOnFinSupp`, Definition 5.1), far-element invariance (`transferMapOnFinSupp_eq_of_far`, Lemma 5.2), coboundary formula on finitely supported configurations (`cocycle_eq_transfer_on_finSupp`, Proposition 5.3), ball locality (`transferMapOnFinSupp_eqOn_ball`, Proposition 5.4), and continuous cocycle superrigidity (`main_thm_1`, Theorem 1.1), plus non-vacuity witness `main_thm_1_nonvacuous` on `(Multiplicative (ℤ × ℤ) × FreeGroup (Fin 2), ker fst)`.
- `Papers/arxiv_1711_02251/CounterexampleCocycle.lean` — Construction of a non-trivial `Multiplicative (ZMod 2)`-valued continuous cocycle on a coinduced action when $\widetilde{e}(G, K) > 1$ (`main_thm_2`, Theorem 1.2), plus non-vacuity witnesses `main_thm_2_nonvacuous_int` for `(Multiplicative ℤ, ⊥)` and `main_thm_2_nonvacuous_freeProd` for `(Multiplicative ℤ × FreeGroup (Fin 2), ker fst)`.

## Paper-to-Lean Correspondence

| Paper item | Lean declaration(s) in `Papers.arxiv_1711_02251` |
|:--- |:--- |
| Section 1 (`Continuous cocycle`, `Trivial`) | `IsContinuousCocycle`, `IsTrivialCocycle` |
| Theorem 1.1 | `main_thm_1`, `main_thm_1_nonvacuous` |
| Theorem 1.2 | `main_thm_2`, `main_thm_2_nonvacuous_int`, `main_thm_2_nonvacuous_freeProd` |
| Proposition 2.1 | `commensurator_eq_top_iff_exists_finset_mul_subset` |
| Section 2 (Coinduced action, $\delta$, shift model) | `CosetSection`, `schreierCocycle`, `CoinducedSpace`, `ShiftSubspace`, `coinducedHomeomorphShiftSubspace`, `coinducedHomeomorphLift` |
| Proposition 2.2 | `fixedPoint_coinduced_iff`, `exists_fixedPoint_coinduced_of_fixedPoint` |
| Proposition 2.3 | `finiteIndex_of_eq_biUnion_left_right` |
| Proposition 2.4 | `coinducedProductMeasure`, `isFamilyMeasurePreserving_coinducedProductMeasure`, `isFamilyWeaklyMixing_coinducedProductMeasure` |
| Section 2 ($\widetilde{e}(G, K)$, $e(G, K)$) | `dimZ2`, `kFiniteSubmodule`, `tildeEndCount`, `cosetFiniteSubmodule`, `geomEndCount` |
| Proposition 2.5 (1) | `geomEndCount_eq_zero_iff_finiteIndex`, `tildeEndCount_eq_zero_iff_finiteIndex` |
| Proposition 2.5 (2) | `tildeEndCount_eq_one_add_dimZ2_H1` |
| Proposition 2.5 (3) | `geomEndCount_le_tildeEndCount`, `geomEndCount_eq_one_of_tildeEndCount_eq_one` |
| Proposition 2.5 (4) | `leftCosetGraph`, `geomEndCount_eq_endCount_leftCosetGraph`, `geomEndCount_eq_pairEndCount` |
| Proposition 2.5 (5) | `tildeEndCount_mem_of_fg_infiniteIndex_commensurator` |
| Proposition 2.5 (6) | `geomEndCount_mem_of_infiniteIndex_normalizer` |
| Proposition 2.5 (7) | `tildeEndCount_eq_of_commensurable`, `tildeEndCount_eq_tildeEndCount_bot_of_finite`, `tildeEndCount_eq_groupEndCount_of_finite` |
| Proposition 2.5 (8) | `tildeEndCount_eq_tildeEndCount_quotient_of_normal`, `tildeEndCount_eq_groupEndCount_quotient_of_normal` |
| Proposition 3.1 (1)–(2) | `connerMihalikGraph_locallyFinite`, `connerMihalikGraph_connected`, `connerMihalikGraph_endCount_eq_tildeEndCount` |
| Definition 3.2 | `nonUnboundedSet`, `escapeRadius`, `escapeRadius_spec` |
| Lemma 3.3 | `exists_geodesic_segment` |
| Lemma 3.4 | `exists_biinfinite_geodesic` |
| Lemma 3.5 | `nbhd_geodesic_inter_subset_ball` |
| Definition 4.1 | `exists_cocycleLocalityRadius`, `cocycleLocalityRadius`, `cocycleLocalityRadius_spec` |
| Definition 4.2 | `baseConfig`, `FinitelySupportedConfigs`, `configNorm` |
| Lemma 4.3 | `cocycle_k_eqOn`, `cocycle_walk_eqOn` |
| Definition 5.1 | `cocycleAtBase`, `transferMapOnFinSupp` |
| Lemma 5.2 | `transferMapOnFinSupp_eq_of_far` |
| Proposition 5.3 | `cocycle_eq_transfer_on_finSupp` |
| Proposition 5.4 | `transferMapOnFinSupp_eqOn_ball` |
