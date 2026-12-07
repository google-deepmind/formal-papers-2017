# Dynamic Clustering to Minimize the Sum of Radii (`arXiv:1707.02577`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Monika Henzinger, Dariusz Leniowski, and Claire Mathieu,
*Dynamic clustering to minimize the sum of radii* (`arXiv:1707.02577`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Dynamic clustering to minimize the sum of radii*
- **Author(s)**: Monika Henzinger, Dariusz Leniowski, Claire Mathieu
- **Copyright**: Copyright © 2017 Monika Henzinger, Dariusz Leniowski, and Claire Mathieu (`\Copyright{Monika Henzinger, Dariusz Leniowski and Claire Mathieu}`)
- **Source**: https://arxiv.org/abs/1707.02577 (`arXiv:1707.02577v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Given a (possibly infinite) bounded metric space `(V, d)` of doubling dimension `κ` and diameter
upper bound `W`, together with a finite nonempty set of facilities `F ⊆ V` with strictly positive
opening costs `f_j` (`0 < f_min ≤ W`), the dynamic sum-of-radii clustering problem asks to maintain
a collection of balls `B(j, R_j)` centered at open facilities `j ∈ F` covering an evolving finite
set of live clients `C ⊆ V` while minimizing `∑ (f_j + R_j)`.

This formalization verifies the complete preprocessing hierarchy, laminar area decomposition,
offline tree dynamic program, and dynamic annotated dependency tree data structure of
`arXiv:1707.02577`, establishing:

1. **Radius discretization (Lemma 1)**: Any clustering can be discretized to radii `5^r` with
   `f_min ≤ f_j ≤ 5^r ≤ 5W` (`r ∈ [ρ_min, ρ_max]`) at cost at most `6 * OPT(C)`.
2. **Facility hierarchy and doubling bounds (Lemmas 2–4)**: Maximal `5^(r+1)`-separated subsets
   `J_r ⊆ {j ∈ F | f_j ≤ 5^r}` form a rooted abstract tree `T` of height at most
   `log_5(W / f_min) + 3` and branching factor at most `2^(4κ)` with nested big balls
   `B(j, 7 * 5^r) ⊆ B(j', 7 * 5^(r+1))`.
3. **Laminar area decomposition (Lemmas 5–6, Theorem 2)**: Assigning each point `p ∈ V` to its
   minimum-logradius closest covering pair `⟨j*, r*⟩` and all ancestors in `T` yields a laminar
   family `𝒜` of areas `A(j, r) ⊆ B(j, 7 * 5^r)` structured by `T` such that every ball cover `B`
   admits an area cover `S ⊆ Π` of cost at most `40 * 2^(2κ) * cost(B)`.
4. **Offline dynamic program and dynamic data structure (Section 3, Theorem 1)**: An annotated
   dependency tree `T_A` maintains `n_v`, `x_v`, `y_v = ∑_{w child of v} x_w`, and
   `posChildren v = {w ∈ children v | x_w > 0}` over arbitrary client insertion and deletion
   sequences, achieving worst-case update time at most `5 * 2^(6κ) * (log_5(W / f_min) + 3)`
   (deletions in `≤ log_5(W / f_min) + 4`), constant-time (`1`-step) cost queries returning a
   value in `[OPT(C), 40 * 2^(2κ) * OPT(C)]`, and solution queries in at most
   `max 1 (s * (log_5(W / f_min) + 3))` steps (`O(s log(W / f_min))`).

## Module Map & Source Correspondence

| Source item (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Definitions (§1, §2.1): doubling dimension, ball covers, `OPT`, `ρ_min`, `ρ_max` | `HasDoublingDim`, `IsValidBallCover`, `optCost`, `minLogRadius`, `maxLogRadius`, `numLogRadii` | `Defs.lean` |
| Lemma 1 (`lemma:preprocessing`, L348–360) | `discretize_ball_cover`, `lemma_preprocessing` | `Preprocessing.lean` |
| Sections 2.2–2.3: maximal nets `J_r`, `Π`, tree `T` (L366–408) | `exists_maximal_separated`, `PairHierarchy`, `buildPairHierarchy` | `Hierarchy.lean` |
| Lemma 2 (`lemma:inclusion-of-big-balls`, L410–415) | `PairHierarchy.lemma_inclusion_of_big_balls` | `Hierarchy.lean` |
| Lemma 3 (`lem:doubling_dimension`, L417–427) | `PairHierarchy.lem_doubling_dimension` | `Hierarchy.lean` |
| Lemma 4 (`lemma:degree`, L429–436) | `PairHierarchy.lemma_degree` | `Hierarchy.lean` |
| Section 2.4: laminar areas `A(j, r)` and Voronoi equivalence (L439–486) | `PairHierarchy.area`, `PairHierarchy.areas_laminar`, `PairHierarchy.iUnion_area_eq_iUnion_bigBall`, `PairHierarchy.home_eq_voronoi_properties` | `Areas.lean` |
| Lemma 5 (`lemma:area-contained-in-big-ball`, L457–462) | `PairHierarchy.lemma_area_contained_in_big_ball` | `Areas.lean` |
| Lemma 6 (`lemma:Areas-suffice`, L465–475) | `PairHierarchy.areas_cover_of_ball_cover`, `PairHierarchy.lemma_areas_suffice` | `Areas.lean` |
| Theorem 2 (`theorem:areas-structure`, L490–501) | `theorem_areas_structure`, `theorem_areas_structure_nonneg_levels`, `theorem_areas_structure_diam` | `Areas.lean` |
| Section 3.1: offline restricted DP & top-down solution extraction (L507–540) | `PairHierarchy.dpCost`, `PairHierarchy.dpCost_le_of_cover`, `PairHierarchy.extractSolOffline_spec`, `PairHierarchy.extractSolFast_spec`, `PairHierarchy.dpCost_root_approx` | `OfflineDP.lean` |
| Section 3.2: `Pairs(p, j, r)` search & annotated dependency tree `T_A` (L541–598) | `PairHierarchy.findCandidatePairs_spec`, `PairHierarchy.findHome_spec`, `DynState`, `PairHierarchy.DynInvariant`, `PairHierarchy.insertClient_spec`, `PairHierarchy.deleteClient_spec`, `PairHierarchy.costQuery_spec`, `PairHierarchy.solutionQuery_spec`, `PairHierarchy.runEvents_spec` | `Dynamic.lean` |
| Theorem 1 (`thm:main`, L280–290) | `thm_main`, `thm_main_log`, `thm_main_diam` | `Dynamic.lean` |
| Non-vacuity witness on infinite doubling metric space `[0, 100]` | `interval_hasDoublingDim_one`, `interval_diam_eq`, `nonvacuity_witness_interval` | `Witness.lean` |

## Formalization Notes

- **Explicit constants and standing scale**: Asymptotic `O(·)` bounds from `arXiv:1707.02577` are
  proved with explicit constants (`6 * OPT` in Lemma 1, `40 * 2^(2κ) * OPT` in Lemma 6 and
  Theorems 1–2, `log_5(W / f_min) + 3` for the number of logradii, and `5 * 2^(6κ) * (log_5(W / f_min) + 3)`
  for worst-case update step counts). Purely multiplicative `Real.log (W / f_min)` bounds
  (`numLogRadii_le_seven_mul_log`, `thm_main_log`) are also provided whenever `W ≥ 2 * f_min`.
- **Integer logradii and `r ≥ 0`**: Following Section 2.1 (`main.tex:349, 362`), logradii are
  modeled as integers `r : ℤ` in `[⌊log_5 f_min⌋, ⌈log_5 W⌉]`, which handles arbitrary positive
  `0 < f_min ≤ W` without rescaling. When `1 ≤ f_min` (equivalently after rescaling distances and
  opening costs by `1 / f_min`), `theorem_areas_structure_nonneg_levels` confirms `0 ≤ r` for
  every node of `T`, matching the wording of Theorem 2 (`main.tex:491`).
- **Closed balls and open-facility equivalence**: Balls `B(j, R)` are formalized as closed balls
  `Metric.closedBall j R` so that a ball of radius `W` centered at a facility covers the entire
  space of diameter `W`. Both ball-collection (`IsValidBallCover`) and deduplicated open-facility
  (`IsValidFacilitySolution`) formulations are proved to have identical `optCost`
  (`optCost_eq_sInf_facilitySolution`).
- **Solution query time**: Both the offline extraction scanning all children in
  `O(2^(4κ) log(W / f_min) |S|)` steps (`extractSolOffline_spec`, `main.tex:539`) and the dynamic
  extraction maintaining `posChildren v = {w ∈ children v | x_w > 0}` in `O(|S| log(W / f_min))`
  steps (`extractSolFast_spec`, `solutionQuery_spec`, `thm_main`, `main.tex:289`) are formalized.
