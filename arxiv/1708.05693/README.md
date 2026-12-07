# Coincidence Point Results Involving a Generalized Class of Simulation Functions (`arXiv:1708.05693v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of D. K. Patel, P. R. Patle, L. Budhia, and D. Gopal, *Coincidence point results involving a generalized class of simulation functions*.

Every theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms.

## Formalization Notes

All line citations below refer to the compiled source `main.tex` (`arXiv:1708.05693v1`, up to `\end{document}` at line 639).

### 1. Example 3.1 (`main.tex`, lines 364–382, specifically lines 371 and 380; `arXiv:1708.05693v1`)

- **Note**: Example 3.1 defines $f, g : [0, 1] \to [0, 1]$ by
  $$fx = \begin{cases} 0 & x \in [0, 1/4], \\ 1/20 & x \in (1/4, 1/2), \\ 4/25 & x \in [1/2, 1], \end{cases} \qquad gx = \begin{cases} x/3 & x \in [0, 1/4], \\ 1/4 & x \in (1/4, 1/2), \\ 1/3 & x \in [1/2, 1], \end{cases}$$
  and states on line 380 that $f$ and $g$ satisfy all assumptions of Theorems 3.1 and 3.3. Both theorems require $f(X) \subseteq g(X)$ (lines 190 and 301). However,
  $$g([0, 1]) = [0, 1/12] \cup \{1/4, 1/3\},$$
  so $f(1/2) = 4/25 = 0.16 \in (1/12, 1/4)$ does not belong to $g([0, 1])$.
- **Formal counterexample (`Papers/arxiv_1708_05693/Examples.lean`)**:
  - `ex31F` and `ex31G` define $f$ and $g$ on `Set.Icc (0 : ℝ) 1`.
  - `not_range_ex31F_subset_range_ex31G : ¬ Set.range ex31F ⊆ Set.range ex31G` proves that `⟨4 / 25, _⟩ = ex31F ⟨1 / 2, _⟩ ∉ Set.range ex31G`, while `isSuzukiZGContractionWith_ex31`, `not_isZGContraction_ex31`, `isComplete_range_ex31G`, and `areWeaklyCompatible_ex31` verify all other claimed properties of the printed maps.
- **Amended interval example (`Papers/arxiv_1708_05693/Examples.lean`)**:
  - `ex31RepairedF` replaces the branch values $(1/20, 4/25)$ by $(1/100, 1/12)$ while keeping the same interval partition and contraction witness $\zeta(t, s) = \frac{4}{5} s - t$, $G(s, t) = s - t$, $c_G = 0$.
  - `range_ex31RepairedF_subset_range_ex31G`, `isSuzukiZGContractionWith_ex31Repaired`, `not_isZGContractionWith_ex31Repaired`, and `existsUnique_common_fixedPt_ex31Repaired` verify every hypothesis of Theorems 3.1, 3.3, and 3.5 and yield the unique common fixed point $0$.

### 2. Theorem 4.1 (`main.tex`, lines 427–441) and Example 4.1 (`main.tex`, lines 537–550), `arXiv:1708.05693v1`

- **Statement discrepancy (a) — Omitted $gx \neq gy$ guard in `(4.1)` (line 430)**:
  Condition `(4.1)` in Theorem 4.1 requires
  $$C_G \le \frac{m(x, y)}{m(x, y) + 1} - d(fx, fy) < G(m(x, y), d(fx, fy))$$
  for $x, y \in X$ without restricting to $gx \neq gy$ (unlike Definitions 2.5, 2.6, 3.1, and 3.2). At any coincidence point $v \in X$ ($fv = gv$), evaluating `(4.1)` at $x = y = v$ yields $m(v, v) = d(fv, fv) = 0$ and thus $0 \le C_G \le 0 < G(0, 0)$. For any $G$ with $G(0, 0) \le C_G$ (which holds automatically for every $G$ having property $C_G^m$ by Definition 4.1(ii), and for every $C$-class function when $C_G \ge 0$ since $G(0, 0) \le 0$), the strict inequality $0 < G(0, 0)$ is impossible; hence the unguarded hypotheses preclude the existence of any coincidence point and render the unguarded theorem vacuously true on every nonempty metric space.
- **Statement discrepancy (b) — Choice of $(G, C_G)$ in Example 4.1 (line 549) and property $C_G^m$ in Theorem 4.1's proof (lines 415–422, 445–532)**:
  Example 4.1 selects $G(s, t) = s - t$ and $C_G = 0$ and states that $f, g : (-2, 2) \to (-2, 2)$ satisfy all hypotheses of Theorem 4.1. Although Theorem 4.1's statement mentions only that $G$ is a $C$-class function (line 432), its proof repeatedly invokes Definition 4.1 (modified property $C_G^m$, line 415: $G(s, t) > C_G \implies \frac{s}{s + 1} > t$). The map $G(s, t) = s - t$ at $C_G = 0$ does not have property $C_G^m$ (at $(s, t) = (2, 1)$, $G(2, 1) = 1 > 0$ whereas $1 \not< 2/3$). (Note also a minor LaTeX typesetting duplication on line 557, which repeats the text of Remark 4.1 from lines 551–553.)
- **Formal counterexamples (`Papers/arxiv_1708_05693/Contractions.lean`, `RationalQuasiContractions.lean`, `Examples.lean`)**:
  - `not_unrestricted_rationalQuasi_at_coincidence` and `not_exists_coincidence_of_unrestricted_rationalQuasi` prove on any `PseudoMetricSpace X` that $G(0, 0) \le c_G$ together with unguarded `(4.1)` implies no coincidence point exists.
  - `not_unrestricted_ex41_at_quarter` proves unguarded `(4.1)` fails for `(ex41F, ex41G)` with $G(s, t) = s - t$ and $c_G = 0$ at the coincidence point $1/4 \in (-2, 2)$.
  - `not_hasModCGProperty_sub_zero` proves `¬ HasModCGProperty (fun s t ↦ s - t) 0`.
- **Amended theorems and example (`RationalQuasiContractions.lean`, `Examples.lean`)**:
  - Adding the guard $gx \neq gy$ to `(4.1)` restores non-vacuity and proves the unique point of coincidence in three forms: sharp rational inequality form (`existsUnique_isPointOfCoincidence_of_quasiRat_le`), $C_G$-threshold form with $c_G \ge 0$ (`existsUnique_isPointOfCoincidence_of_quasiRat_cClass`), and modified-$C_G^m$ form matching the paper's proof (`existsUnique_isPointOfCoincidence_of_quasiRat_modCG`).
  - For Example 4.1, `ex41_contraction_both_G` verifies the guarded condition `(4.1)` on `(ex41F, ex41G)` for both $G(s, t) = s - t$ (for the $C_G$-threshold form) and $G(s, t) = s - (s + 1) t$ at $c_G = 0$, while `isCClassFunction_mul_add_sub` and `hasModCGProperty_mul_add_sub` verify that $G(s, t) = s - (s + 1) t$ satisfies both Definition 2.1 and Definition 4.1 at $c_G = 0$, yielding the unique coincidence point and unique point of coincidence $1/4$ (`existsUnique_isPointOfCoincidence_ex41`).

## Source & Attribution

- **Title**: Coincidence point results involving a generalized class of simulation functions
- **Authors**: D. K. Patel, P. R. Patle, L. Budhia, D. Gopal
- **Copyright**: Copyright © 2017 D. K. Patel, P. R. Patle, L. Budhia, and D. Gopal (retained by the authors under the source license; no separate copyright line appears in `main.tex`).
- **Source**: <https://arxiv.org/abs/1708.05693> (`arXiv:1708.05693v1`, `arXiv math.GN`, 2017-08-17; no DOI supplied).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — deed at <https://creativecommons.org/licenses/by/4.0/>, full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: The source work and this formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1708_05693/`, together with this `README.md`, are an AI-generated Lean 4 formalization adapted from `arXiv:1708.05693v1` (with formal repairs for the two statement discrepancies noted in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

This formalization covers all formalizable definitions, propositions, lemmas, theorems, corollaries, and examples from Sections 2–4 of `main.tex` (strictly up to `\end{document}`, line 639):

- **Section 1 (`Introduction`)**: Historical motivation and literature overview. Line 72 mentions an application to a fractional order functional differential equation, though no fractional differential equation section or theorem is present in `arXiv:1708.05693v1`.
- **Sections 2–3**: All coincidence definitions, Abbas–Jungck reduction, non-Cauchy five-limit extraction, $C$-class, property $C_G$, simulation and $C_G$-simulation functions, $(Z_G, g)$-contractions and Suzuki variants, Theorems 3.1–3.5, Corollary 3.6, Example 3.1 (together with a formal counterexample to range containment on the printed maps and a repaired interval witness), and Example 3.2 are formalized. Remark 3.1 (lines 358–360) is an informal literature remark mentioning Property (K) of Kumam et al. (2017) and asymptotic regularity; neither notion is defined in `main.tex`, and Corollary 3.6 holds directly without Property (K).
- **Section 4**: Orbit diameters, modified property $C_G^m$ (Definition 4.1), the five-term functional $m(x, y)$, Remark 4.1, Theorem 4.1, and Example 4.1 are formalized, together with formal disproofs and amended statements for the missing $gx \neq gy$ guard in `(4.1)` and the $G(s, t) = s - t$ / $c_G = 0$ choice in Example 4.1 (see `## Formalization Notes`). The closing open **Question** (lines 560–564) asking whether Theorem 4.1 extends under the Suzuki guard $\frac{1}{2} d(gx, fx) < d(gx, gy)$ is left open as in the paper.
- **Existence theorems on metric spaces**: Theorems 3.1–3.4 and Theorem 4.1 make the standard tacit nonemptiness assumption `[Nonempty X]` explicit, since an empty metric space admits no point of coincidence.

## Source-to-Module Mapping

| Source section & items (`main.tex`, `arXiv:1708.05693v1`) | Lean module & key declarations |
|:--- |:--- |
| Section 2: $C$-class functions (Def. 2.1, L77–84) | `PaperLib.Topology.FixedPoint.CClassFunction`: `IsCClassFunction`, `isCClassFunction_sub` |
| Section 2: Property $C_G$, simulation & $C_G$-simulation functions, coincidence points, Abbas–Jungck, 5-limit lemma (Defs. 2.2–2.4 & 2.7, Prop. 2.1, Lem. 2.2, L87–155) | `PaperLib.Topology.FixedPoint.SimulationFunction`: `HasCGProperty`, `IsSimulationFunction`, `IsCGSimulationFunction`, `Function.IsCoincidencePt`, `Function.IsPointOfCoincidence`, `Function.AreWeaklyCompatible`, `Function.AreWeaklyCompatible.existsUnique_common_fixedPt`, `exists_subseq_five_dist_tendsto_of_not_cauchySeq` |
| Section 2–3: $(Z_G, g)$-, generalized, Suzuki $(Z_G, g)$-, and Suzuki generalized $(Z_G, g)$-contractions (Defs. 2.5–2.6 & 3.1–3.2, L117–135, 164–183) | [`Contractions.lean`](Papers/arxiv_1708_05693/Contractions.lean): `ciricCoincidenceMax`, `IsZGContraction`, `IsGeneralizedZGContraction`, `IsSuzukiZGContraction`, `IsSuzukiZContractionWith`, `IsSuzukiGeneralizedZGContraction` |
| Section 3: Theorems 3.1–3.5, Corollary 3.6 (L186–356) | [`CoincidenceTheorems.lean`](Papers/arxiv_1708_05693/CoincidenceTheorems.lean): `existsUnique_isPointOfCoincidence_of_isSuzukiGeneralizedZGContraction_*`, `existsUnique_isPointOfCoincidence_of_isSuzukiZGContraction_*`, `existsUnique_common_fixedPt_*`, `existsUnique_fixedPt_of_isSuzukiZContractionWith` |
| Section 4: Orbit diameter, Def. 4.1 ($C_G^m$), $m(x, y)$, Theorem 4.1 (repaired), Remark 4.1 (L411–557) | [`Contractions.lean`](Papers/arxiv_1708_05693/Contractions.lean), [`CoincidenceTheorems.lean`](Papers/arxiv_1708_05693/CoincidenceTheorems.lean), [`RationalQuasiContractions.lean`](Papers/arxiv_1708_05693/RationalQuasiContractions.lean): `orbitDiam`, `HasModCGProperty`, `quasiM`, `existsUnique_isPointOfCoincidence_of_quasiRat_{le,cClass,modCG}`, `isCGSimulationFunction_div_one_add_sub`, `not_exists_coincidence_of_unrestricted_rationalQuasi` |
| Sections 3–4: Examples 3.1, 3.2, 4.1 & joint positive-threshold / connected non-vacuity witnesses (L364–408, 537–550) | [`Examples.lean`](Papers/arxiv_1708_05693/Examples.lean): `ex31F`, `ex31G`, `ex31RepairedF`, `not_range_ex31F_subset_range_ex31G`, `Ex32Space`, `ex32F`, `ex32G`, `existsUnique_common_fixedPt_ex32`, `ex41F`, `ex41G`, `existsUnique_isPointOfCoincidence_ex41`, `not_unrestricted_ex41_at_quarter`, `existsUnique_common_fixedPt_{posThresh,infPosThresh,connLinear}` |
