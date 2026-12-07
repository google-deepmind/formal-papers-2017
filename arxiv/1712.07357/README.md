# On $P$-Unique Hypergraphs (`arXiv:1712.07357v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **J. A. Makowsky and R. X. Zhang, *On $P$-unique hypergraphs*** (`arXiv:1712.07357v1`, 2017-12-20) in `namespace Papers.arxiv_1712_07357`.

## Source & Attribution

- **Title**: *On $P$-unique hypergraphs*
- **Author(s)**: J. A. Makowsky, R. X. Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1712.07357 (`arXiv:1712.07357v1`); arXiv math.CO (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every compiled definition, lemma, proposition, `Facts` item, and theorem of `Zhang-paper.tex` (`arXiv:1712.07357v1`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or assumed conjecture hypotheses:

- **Section 1.1 & Section 2 (`Defs.lean`)**: Isomorphism-invariant univariate hypergraph polynomials $P(H; X) \in \mathbb{Z}[X]$ on `Hypergraph V` and `TauCeti.UniformHypergraph r V`, $P$-uniqueness (`IsPUnique`), $r$-$P$-uniqueness (`IsUniformPUnique`), completeness, labeled and unlabeled order-$n$ hypergraph counts $\overline{\mathcal{H}}(n), \overline{\mathcal{H}}^r(n), \mathcal{H}(n), \mathcal{H}^r(n), \mathcal{U}_P(n), \mathcal{U}_P^r(n), \mathcal{B}_P(n), \mathcal{B}_P^r(n)$, asymptotic completeness and weak distinguishing predicates, Lemmas 6 and 7, and the repaired logarithmic-ratio limit criterion (Proposition 8).
- **Section 1.2 (`Polynomials.lean`, `ChromaticStructure.lean`, `LooseCycles.lean`, `Hypercycles.lean`, `BicyclicGluing.lean`, `BicyclicMate.lean`, `BicyclicPoly.lean`, `Bicyclic.lean`, `SunflowerPoly.lean`, `Sunflowers.lean`)**:
  - Falling-factorial and proper-coloring characterizations of the chromatic polynomial $\chi(H; X)$ (Proposition 1), the independence polynomial $\mathrm{Ind}(H; X)$, and the matching polynomial $\mathrm{M}(H; X)$, plus a $3$-uniform counterexample on `Fin 6` separating $2$-section adjacency isomorphism from hypergraph isomorphism.
  - Proposition 2(i)–(iv) on chromatic uniqueness of loose hypercycles $\mathcal{C}_m^r$, bicyclic hypergraphs $B_{p, p}^{2, 2}$ (constructed both symmetrically and as the literal extremity quotient gluing of $\mathcal{C}_p^r$ and $\mathcal{P}_{p-1}^r$), and sunflower hypergraphs $SH(n, p, r)$, including Sperner co-chromatic mates and sharp boundary counterexamples.
- **Sections 3 & 4 (`StirlingFacts.lean`, `MainTheorems.lean`)**:
  - `Facts 1`(i)–(iii): Stirling's formula $n! \sim \sqrt{2 \pi n} (n / e)^n$, strict log-concavity and unimodality of the Stirling numbers of the second kind $S(n, i)$, and mode asymptotics $K_n \sim n / \log n$.
  - Polynomial-count upper bounds (Lemma 9 and Section 4 bounds), ratio limits $\mathcal{B}_P(n) / \mathcal{H}(n) \to 0$ and $\mathcal{B}_P^r(n) / \mathcal{H}^r(n) \to 0$ (Theorems 10, 11, and 12), and the three main weak-distinguishing theorems: Theorem 3 ($\chi$, general and $r \ge 3$), Theorem 4 ($\mathrm{Ind}$, general and $r \ge 2$, including an elementary proof of the $r = 2$ graph case), and Theorem 5 ($\mathrm{M}$, general and $r \ge 3$).
- **Section 5**: Problems 1–3 in Section 5 are open research questions posed by the authors (including whether hypergraph Tutte and edge-elimination polynomials are almost complete) rather than theorem claims.
- **Statement discrepancies**: Six minor statement and proof-step discrepancies in `arXiv:1712.07357v1` (such as $2$-section vs. hyperedge isomorphism, missing uniformity/Sperner qualifiers in Proposition 2(ii)–(iii), unboundedness of $g$ in Proposition 8, $+1$ coefficient-choice shifts in Lemma 9 and Theorem 11, and the matching-count inequality in Theorem 12) are documented with compiling counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_1712_07357/Defs.lean`](Papers/arxiv_1712_07357/Defs.lean): Hypergraph polynomial bundle, $P$-uniqueness and $r$-$P$-uniqueness, order-$n$ labeled/unlabeled counts, Lemmas 6 & 7, and repaired Proposition 8.
- [`Papers/arxiv_1712_07357/Polynomials.lean`](Papers/arxiv_1712_07357/Polynomials.lean): Definitions and structural properties of $\chi(H; X)$ (Proposition 1), $\mathrm{Ind}(H; X)$, and $\mathrm{M}(H; X)$, plus the $3$-uniform `Fin 6` $2$-section counterexample.
- [`Papers/arxiv_1712_07357/ChromaticStructure.lean`](Papers/arxiv_1712_07357/ChromaticStructure.lean): Sperner hypergraphs (`IsSperner`, `IsSpernerPUnique`), powerset and broken-cycle expansions of $\chi(H; X)$, linearity recovery, and the monotone cycle-excess invariant `cycleExcess`.
- [`Papers/arxiv_1712_07357/LooseCycles.lean`](Papers/arxiv_1712_07357/LooseCycles.lean): Canonical $r$-uniform loose hypercycle $\mathcal{C}_m^r$ (`looseCycleUniform`, `looseCycleFin`), closed-form chromatic polynomial, and $r$-$\chi$-uniqueness (Proposition 2(i), positive half).
- [`Papers/arxiv_1712_07357/Hypercycles.lean`](Papers/arxiv_1712_07357/Hypercycles.lean): Connected Sperner co-chromatic mate `looseCycleMate` and refutation of $\chi$-uniqueness of $\mathcal{C}_m^r$ (Proposition 2(i), negative half).
- [`Papers/arxiv_1712_07357/BicyclicGluing.lean`](Papers/arxiv_1712_07357/BicyclicGluing.lean): Symmetric $r$-uniform bicyclic hypergraph $B_{p, p}^{2, 2}$ (`bicyclicUniform`, `bicyclicFin`), literal extremity quotient gluing `gluedBicyclicUniform` of $\mathcal{C}_p^r$ and $\mathcal{P}_{p-1}^r$, and explicit isomorphism `isoGluedBicyclicUniform`.
- [`Papers/arxiv_1712_07357/BicyclicMate.lean`](Papers/arxiv_1712_07357/BicyclicMate.lean): Connected Sperner co-chromatic mate `bicyclicMate` refuting unrestricted $\chi$-uniqueness in Proposition 2(ii).
- [`Papers/arxiv_1712_07357/BicyclicPoly.lean`](Papers/arxiv_1712_07357/BicyclicPoly.lean): Closed-form chromatic polynomial of $B_{p, p}^{2, 2}$, excess-count quotient polynomial (`excessCount`, `excessQuotPoly`), and supermodularity of `cycleExcess`.
- [`Papers/arxiv_1712_07357/Bicyclic.lean`](Papers/arxiv_1712_07357/Bicyclic.lean): Automorphisms of $\mathcal{C}_p^r$, attachment-pole alignment, and repaired $r$-$\chi$-uniqueness of $B_{p, p}^{2, 2}$ for all $r, p \ge 3$ (Proposition 2(ii), positive half).
- [`Papers/arxiv_1712_07357/SunflowerPoly.lean`](Papers/arxiv_1712_07357/SunflowerPoly.lean): Canonical sunflower hypergraphs $SH(n, p, r)$ (`sunflowerUniform`, `sunflowerFin`), closed-form and expanded chromatic polynomials, and Sperner/uniform coefficient recovery.
- [`Papers/arxiv_1712_07357/Sunflowers.lean`](Papers/arxiv_1712_07357/Sunflowers.lean): Full characterization of Sperner and $r$-uniform chromatic uniqueness for $SH(n, 1, r)$ and $SH(n, p, r)$ with boundary counterexamples (Proposition 2(iii)–(iv)).
- [`Papers/arxiv_1712_07357/StirlingFacts.lean`](Papers/arxiv_1712_07357/StirlingFacts.lean): Stirling's formula, strict log-concavity and unimodality of $S(n, i)$, mode asymptotics $K_n \sim n / \log n$ (`Facts 1`(i)–(iii)), and product upper bounds.
- [`Papers/arxiv_1712_07357/MainTheorems.lean`](Papers/arxiv_1712_07357/MainTheorems.lean): Polynomial-count upper bounds (Lemma 9), ratio limits (Theorems 10, 11, and 12), rank-threshold counterexamples, headline weak-distinguishing theorems (Theorems 3, 4, and 5), and intended-domain non-vacuity witnesses.

## Source-to-Lean Correspondence

| Source item (`Zhang-paper.tex`) | Lean declaration(s) in `Papers.arxiv_1712_07357` |
| :--- | :--- |
| §1.1 Definitions (`P`, $P$-unique, $r$-$P$-unique, $\mathcal{H}, \mathcal{U}_P$, almost complete, weakly distinguishing) | `HypergraphPolynomial`, `IsPUnique`, `IsUniformPUnique`, `IsComplete`, `IsUniformComplete`, `unlabeledCount`, `unlabeledUniformCount`, `uniqueCount`, `uniformUniqueCount`, `IsAlmostComplete`, `IsUniformAlmostComplete`, `IsWeaklyDistinguishing`, `IsUniformWeaklyDistinguishing` |
| §1.2 Proposition 1 | `chromaticPoly`, `eval_chromaticPoly_natCast`, `eq_chromaticPoly_of_forall_eval_natCast`, `chromaticPoly_eq_sum_Icc` |
| §1.2 Proposition 2(i) ($\mathcal{C}_m^r$) | `looseCycleUniform`, `looseCycleFin`, `isUniformPUnique_looseCycleUniform`, `isUniformPUnique_looseCycleFin`, `not_isPUnique_looseCycleUniform`, `not_isPUnique_looseCycleFin` |
| §1.2 Proposition 2(ii) ($B_{p, p}^{2, 2}$) | `bicyclicUniform`, `bicyclicFin`, `gluedBicyclicUniform`, `isoGluedBicyclicUniform`, `isUniformPUnique_bicyclicUniform`, `isUniformPUnique_bicyclicFin`, `isUniformPUnique_gluedBicyclicUniform`, `not_isPUnique_bicyclicUniform`, `not_isPUnique_gluedBicyclicUniform` |
| §1.2 Proposition 2(iii) ($SH(n, 1, r)$) | `isSpernerPUnique_chromaticPoly_sunflower`, `isSpernerPUnique_chromaticPoly_sunflowerFin`, `isPUnique_chromaticPoly_sunflower_one`, `not_isUniformPUnique_sunflower_two`, `not_isPUnique_sunflower_fin_four` |
| §1.2 Proposition 2(iv) ($SH(n, p, r)$) | `isUniformPUnique_chromaticPoly_sunflower_of_le_sub_two`, `isUniformPUnique_chromaticPoly_sunflowerFin_of_le_sub_two`, `isUniformPUnique_chromaticPoly_sunflower_pred_one_or_two`, `not_isUniformPUnique_chromaticPoly_sunflower_pred_of_three_le` |
| §1.2 Theorem 3 | `isWeaklyDistinguishing_chromatic`, `isUniformWeaklyDistinguishing_chromatic` |
| §1.2 Theorem 4 | `isWeaklyDistinguishing_independence`, `isUniformWeaklyDistinguishing_independence` |
| §1.2 Theorem 5 | `isWeaklyDistinguishing_matching`, `isUniformWeaklyDistinguishing_matching` |
| §2 Lemma 6 | `labeledCount_le`, `labeledCount_eq`, `labeledCount_le_unlabeledCount_mul_factorial`, `labeledUniformCount_le`, `labeledUniformCount_eq`, `labeledUniformCount_le_unlabeledUniformCount_mul_factorial` |
| §2 Lemma 7 | `uniformPolyCount_le_polyCount`, `uniqueCount_le_polyCount_and_le_unlabeledCount`, `uniformUniqueCount_le_uniformPolyCount_and_le_unlabeledUniformCount` |
| §2 Proposition 8 | `tendsto_div_zero_of_tendsto_log_div_zero`, `tendsto_div_zero_of_monotone_of_not_bddAbove`, `exists_monotone_tendsto_log_div_zero_not_tendsto_div_zero` |
| §3 Lemma 9 & Theorem 10 | `polyCount_chromatic_le_prod_stirlingSecond_add_one`, `prod_stirlingSecond_three_lt_uniformPolyCount_two_chromatic`, `tendsto_polyCount_chromatic_div`, `tendsto_uniformPolyCount_chromatic_div` |
| §3 `Facts 1`(i)–(iii) | `factorial_isEquivalent_stirling`, `stirlingSecond_unimodal`, `stirlingMode_isEquivalent` |
| §4 Theorem 11 | `polyCount_independence_le`, `tendsto_polyCount_independence_div`, `tendsto_uniformPolyCount_independence_div` |
| §4 Theorem 12 | `matchingCount_le_two_mul_succ_pow`, `polyCount_matching_le`, `tendsto_polyCount_matching_div`, `tendsto_uniformPolyCount_matching_div`, `matchingCount_complete_three_fin_six_gt_choose` |

## Formalization Notes

- **Paper**: *On $P$-unique hypergraphs*
- **Authors**: J. A. Makowsky, R. X. Zhang
- **Source version**: `arXiv:1712.07357v1` (`Zhang-paper.tex`, 2017-12-20)

This section records statement and proof-step discrepancies encountered while formalizing the compiled LaTeX source of `arXiv:1712.07357v1` under standard Lean axioms, together with the corresponding Lean counterexamples and repaired statements in `namespace Papers.arxiv_1712_07357`.

---

### 1. Section 1.1, Hypergraph Isomorphism Definition (`Zhang-paper.tex`, lines 93–98)

- **Compiled statement**: Two hypergraphs $H_1, H_2$ are defined as isomorphic ($H_1 \simeq H_2$) if there is a bijection $h : V(H_1) \to V(H_2)$ such that $u$ and $v$ are adjacent in $H_1$ if and only if $h(u)$ and $h(v)$ are adjacent in $H_2$ (i.e., isomorphism of $2$-sections, formalized as `IsTwoSectionIso`).
- **Discrepancy**: Pairwise vertex adjacency determines $2$-uniform hypergraphs (simple graphs), but for rank $r \ge 3$ it neither determines hyperedges nor preserves any of the three hypergraph polynomials studied in the paper ($\chi$, $\mathrm{Ind}$, $\mathrm{M}$). On $6$ vertices, the complete $3$-uniform hypergraph $K_6^{(3)}$ ($20$ hyperedges) and $K_6^{(3)} \setminus \{\{3, 4, 5\}\}$ ($19$ hyperedges) have complete $2$-sections and are therefore $2$-section isomorphic via the identity map, yet they have distinct sizes and distinct chromatic, independence, and matching polynomials.
- **Counterexample**: `Papers.arxiv_1712_07357.exists_uniform_three_fin_six_twoSectionIso_not_iso_and_polys_ne` (`Papers/arxiv_1712_07357/Polynomials.lean`).
- **Repair**: Hypergraph isomorphism is formalized using standard hyperedge-preserving vertex bijections (`Hypergraph.Iso` and `TauCeti.UniformHypergraph.IsIso`), which imply `IsTwoSectionIso` (`Iso.isTwoSectionIso`) and under which all three polynomials are invariant.

---

### 2. Section 1.2, Proposition 2(ii): Uniqueness of $B_{p, p}^{2, 2}$ (`Zhang-paper.tex`, lines 212–215)

- **Compiled statement**: Summarizing M. Borowiecki and E. Łazuka (*Discrete Mathematics*, 307:1418–1429, 2007) and R. Zhang (2016), Proposition 2(ii) writes: "For every $p, r \ge 3$, $B_{p, p}^{2, 2}$ is $\chi$-unique."
- **Discrepancy**: As in Proposition 2(i) for $\mathcal{C}_m^r$, $B_{p, p}^{2, 2}$ is $r$-$\chi$-unique (unique within the class of $r$-uniform hypergraphs, which is the setting of Borowiecki–Łazuka 2007) rather than $\chi$-unique among all finite hypergraphs (or even among connected Sperner hypergraphs). Replacing one internal branch edge of $B_{p, p}^{2, 2}$ by an $r$-edge and an $(r + 1)$-edge produces a connected loopless Sperner hypergraph of size $2p$ on the same vertex set with the exact same chromatic polynomial as $B_{p, p}^{2, 2}$ (size $2p - 1$).
- **Counterexamples**: `Papers.arxiv_1712_07357.bicyclicMate`, `chromaticPoly_bicyclicMate`, `not_isSpernerPUnique_bicyclicUniform`, `not_isPUnique_bicyclicUniform`, `not_isPUnique_bicyclicFin`, and `not_isPUnique_gluedBicyclicUniform` (`Papers/arxiv_1712_07357/BicyclicMate.lean`).
- **Repair**: Uniform chromatic uniqueness (`IsUniformPUnique r chromaticPoly`) for all $r \ge 3$ and $p \ge 3$ is proved on the symmetric carrier, on `Fin ((2 * p - 1) * (r - 1) - 1)`, and on the literal extremity quotient gluing of $\mathcal{C}_p^r$ and $\mathcal{P}_{p-1}^r$ in `isUniformPUnique_bicyclicUniform`, `isUniformPUnique_bicyclicFin`, and `isUniformPUnique_gluedBicyclicUniform` (`Papers/arxiv_1712_07357/Bicyclic.lean`).

---

### 3. Section 1.2, Proposition 2(iii): Uniqueness of $SH(n, 1, r)$ (`Zhang-paper.tex`, lines 216–217)

- **Compiled statement**: Summarizing I. Tomescu (*Discrete Mathematics*, 285:355–357, 2004), Proposition 2(iii) states: "The sunflower hypergraph $SH(n, 1, r)$ is $\chi$-unique."
- **Discrepancy**: Two standing conditions from Tomescu (2004) are omitted in the summary:
  1. **Rank threshold $r \ge 3$ (for $k \ge 3$ petals)**: At $r = 2, k = 3$ ($n = 4$), $SH(4, 1, 2) = K_{1, 3}$ and the $4$-vertex path $P_4$ are non-isomorphic $2$-uniform trees sharing the chromatic polynomial $X(X - 1)^3$.
  2. **Sperner (clutter) restriction**: Without excluding hyperedges that strictly contain another hyperedge, adjoining the full $4$-vertex set $V$ as an extra hyperedge to $SH(4, 1, 3)$ ($r = 3, k = 2, n = 4$) leaves every proper coloring unchanged (since any coloring non-monochromatic on a $3$-petal is already non-monochromatic on $V$), producing a non-isomorphic hypergraph with the same chromatic polynomial.
- **Counterexamples**: `Papers.arxiv_1712_07357.not_isUniformPUnique_sunflower_two`, `not_isPUnique_sunflower_two`, `not_isUniformPUnique_sunflowerFin_two`, `not_isPUnique_sunflowerUniform_three_two`, and `not_isPUnique_sunflower_fin_four` (`Papers/arxiv_1712_07357/Sunflowers.lean`).
- **Repair**: Under $r \ge 3$ and $k \ge 1$ ($n = r + k - 1$), $SH(n, 1, r)$ is proved Sperner $\chi$-unique (`IsSpernerPUnique chromaticPoly`, hence also $r$-$\chi$-unique) in `isSpernerPUnique_chromaticPoly_sunflower`, `isSpernerPUnique_chromaticPoly_sunflowerFin`, and `isUniformPUnique_chromaticPoly_sunflower_one_petal`, while the single-edge case $k = 1$ ($r \ge 2$) is proved unconditionally $\chi$-unique in `isPUnique_chromaticPoly_sunflower_one` and `isPUnique_chromaticPoly_sunflowerFin_self` (`Papers/arxiv_1712_07357/Sunflowers.lean`).

---

### 4. Section 2, Proposition 8 (`Zhang-paper.tex`, lines 394–400)

- **Compiled statement**: For non-decreasing real functions $f, g$, if $\lim_{n \to \infty} \frac{\log f(n)}{\log g(n)} = 0$, then $\lim_{n \to \infty} \frac{f(n)}{g(n)} = 0$.
- **Discrepancy**: Without requiring $g(n) \to +\infty$ (unboundedness of $g$), constant positive non-decreasing functions such as $f(x) = 1$ and $g(x) = 2$ satisfy $\frac{\log f(n)}{\log g(n)} = 0 \to 0$ while $\frac{f(n)}{g(n)} = \frac{1}{2} \not\to 0$.
- **Counterexample**: `Papers.arxiv_1712_07357.exists_monotone_tendsto_log_div_zero_not_tendsto_div_zero` (`Papers/arxiv_1712_07357/Defs.lean`).
- **Repair**: Adding $g(n) \to +\infty$ (`Tendsto g atTop atTop`, or equivalently `¬ BddAbove (Set.range g)` for non-decreasing $g$, satisfied by $\mathcal{H}(n)$ and $\mathcal{H}^r(n)$ in all downstream proofs) yields `tendsto_div_zero_of_tendsto_log_div_zero`, `tendsto_div_zero_of_monotone_of_not_bddAbove`, and `tendsto_div_zero_of_tendsto_logb_two_div_zero` (`Papers/arxiv_1712_07357/Defs.lean`).

---

### 5. Section 3, Lemma 9: Chromatic Polynomial Count Bound (`Zhang-paper.tex`, lines 418–423)

- **Compiled statement**: From $0 \le b_i(H) \le S(n, i)$, Lemma 9 (line 418) states $\mathcal{B}_\chi(n) \le \prod_{i=1}^n S(n, i)$ (and analogously the proof of Theorem 11(i) on line 592 writes $\mathcal{B}_{\mathrm{Ind}}(n) \le \prod_{i=1}^n \binom{n}{i}$).
- **Discrepancy**: An integer coefficient $b_i(H)$ in $[0, S(n, i)]$ takes at most $S(n, i) + 1$ values (including $0$). At $n = 3$, $\prod_{i=1}^3 S(3, i) = 1 \cdot 3 \cdot 1 = 3$, whereas the $4$ isomorphism classes of $2$-uniform graphs on $3$ vertices ($0, 1, 2, 3$ edges) realize $4$ distinct chromatic polynomials, so $\mathcal{B}_\chi^2(3) = 4 > 3$ and $\mathcal{B}_\chi(3) \ge 4 > 3$.
- **Counterexamples**: `Papers.arxiv_1712_07357.prod_stirlingSecond_three_lt_uniformPolyCount_two_chromatic` and `prod_stirlingSecond_three_lt_polyCount_chromatic` (`Papers/arxiv_1712_07357/MainTheorems.lean`).
- **Repair**: Replacing $S(n, i)$ by $S(n, i) + 1$ gives $\mathcal{B}_\chi(n) \le \prod_{i=1}^n (S(n, i) + 1)$ for $n \ge 1$ (`polyCount_chromatic_le_prod_stirlingSecond_add_one`) and $\mathcal{B}_{\mathrm{Ind}}(n) \le \prod_{i=0}^n (\binom{n}{i} + 1)$ (`polyCount_independence_le`), leaving all subsequent asymptotic limits unchanged.

---

### 6. Section 4, Theorems 11 and 12: Uniform Rank Bounds and Matching Count Inequality (`Zhang-paper.tex`, lines 567–583 and 695–716)

- **Compiled statements**:
  1. Theorem 11(ii) (lines 577–581) and Theorem 12(ii) (lines 701–705) state $\lim_{n \to \infty} \mathcal{B}_{\mathrm{Ind}}^r(n) / \mathcal{H}^r(n) = 0$ and $\lim_{n \to \infty} \mathcal{B}_{\mathrm{M}}^r(n) / \mathcal{H}^r(n) = 0$ without repeating the rank hypotheses $r \ge 2$ (from Theorem 4(ii)) and $r \ge 3$ (from Theorem 5(ii), where $r = 2$ is noted as open on line 310). Moreover, the proof of Theorem 11(ii) on lines 639–647 bounds $\mathcal{B}_{\mathrm{Ind}}^r(n)$ via $\mathcal{B}_{\mathrm{Ind}}(n)$, which suffices for $r \ge 3$ while $r = 2$ was cited to Makowsky–Rakita (2017) in Section 1.2.
  2. The proof of Theorem 12(i) on line 710 bounds the $i$-matching count $\mu_i(H)$ (denoted $\omega_i(\mathcal{H})$ in the proof) by $\binom{\lfloor n / k_H \rfloor}{i}$.
- **Discrepancies**:
  1. For $r \in \{0, 1\}$, every isomorphism class of $r$-uniform hypergraphs of order $n$ is uniquely determined by its independence polynomial and by its matching polynomial, so $\mathcal{B}_{\mathrm{Ind}}^r(n) / \mathcal{H}^r(n) = 1$ and $\mathcal{B}_{\mathrm{M}}^r(n) / \mathcal{H}^r(n) = 1$ for all $n$.
  2. An $i$-matching can choose $i$ pairwise disjoint hyperedges from anywhere in $E(H)$, not merely from a single fixed matching of size $\lfloor n / k_H \rfloor$. On $K_6^{(3)}$ ($n = 6, k_H = 3$), $\mu_1(K_6^{(3)}) = \binom{6}{3} = 20 > 2 = \binom{\lfloor 6 / 3 \rfloor}{1}$.
- **Counterexamples**: `Papers.arxiv_1712_07357.matchingCount_complete_three_fin_six_gt_choose`, `not_tendsto_uniformPolyCount_zero_independence_div`, `not_tendsto_uniformPolyCount_one_independence_div`, `not_tendsto_uniformPolyCount_zero_matching_div`, and `not_tendsto_uniformPolyCount_one_matching_div` (`Papers/arxiv_1712_07357/MainTheorems.lean`).
- **Repair**: Universal vertex-fiber encoding establishes $\mu_i(H) \le 2(i + 1)^n$ (`matchingCount_le_two_mul_succ_pow`) and $\mathcal{B}_{\mathrm{M}}(n) \le (2(n + 2)^n + 1)^{n + 1}$ (`polyCount_matching_le`), yielding `tendsto_polyCount_matching_div` and `tendsto_uniformPolyCount_matching_div` for all $r \ge 3$; for the independence polynomial, `tendsto_uniformPolyCount_independence_div` proves the limit for all $r \ge 2$ (including an elementary formalization of the $r = 2$ threshold split at $k_0 = \lfloor n / 4 \rfloor$).
