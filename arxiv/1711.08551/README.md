# A Note on Approximate Karush–Kuhn–Tucker Conditions in Locally Lipschitz Multiobjective Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of:

- **Authors**: Nguyen Van Tuyen, Jen-Chih Yao, Ching-Feng Wen
- **Title**: *A note on approximate Karush–Kuhn–Tucker conditions in locally Lipschitz multiobjective optimization*
- **Source**: `OPTL-D-17-00448_R2.tex` (`arXiv:1711.08551v2`, `DOI: 10.1007/s11590-018-1261-y`)

## Formalization Notes

Source file: `OPTL-D-17-00448_R2.tex` (`arXiv:1711.08551v2`, `DOI: 10.1007/s11590-018-1261-y`).

Each statement discrepancy below is mathematically falsifiable under the paper's stated hypotheses, has an explicit counterexample formalized in [`Papers/arxiv_1711_08551/Errata.lean`](Papers/arxiv_1711_08551/Errata.lean), and admits an adjusted formulation used in [`Papers/arxiv_1711_08551/SubdiffProperties.lean`](Papers/arxiv_1711_08551/SubdiffProperties.lean) and [`Papers/arxiv_1711_08551/Necessary.lean`](Papers/arxiv_1711_08551/Necessary.lean).

### 1. Nonnegative Scaling at `λ = 0` (Proposition 2.1, `OPTL-D-17-00448_R2.tex:129-130`)

- **Compiled statement**: For a function $\varphi : \mathbb{R}^n \to \overline{\mathbb{R}}$ lower semicontinuous around $\bar{x}$, $\partial(\lambda\varphi)(\bar{x}) = \lambda\,\partial\varphi(\bar{x})$ for all $\lambda \ge 0$.
- **Note**: At $\lambda = 0$, the identity fails when $\partial\varphi(\bar{x}) = \emptyset$. For the continuous (hence lower semicontinuous) finite function $\varphi(x) = -\sqrt{\|x\|}$ on $\mathbb{R}$, $\partial\varphi(0) = \emptyset$, so $0 \cdot \partial\varphi(0) = \emptyset$, whereas $0 \cdot \varphi \equiv 0$ satisfies $\partial(0 \cdot \varphi)(0) = \{0\}$.
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_1711_08551.exists_not_nonnegative_scaling_ereal` ([`Errata.lean`](Papers/arxiv_1711_08551/Errata.lean)).
  - Adjusted formulations: `mordukhovichSubdiff_smul_of_pos` ($\lambda > 0$), `mordukhovichSubdiff_smul_of_nonneg` (with `(mordukhovichSubdiff φ xBar).Nonempty`), and `mordukhovichSubdiffReal_smul_of_nonneg_of_isLocallyLipschitzAt` (for locally Lipschitz real functions, matching every call site in the paper).

### 2. Graph Closedness Without Attentive Value Convergence (Proposition 2.7, `OPTL-D-17-00448_R2.tex:165-166`)

- **Compiled statement**: If $\varphi : \mathbb{R}^n \to \overline{\mathbb{R}}$ is lower semicontinuous, then the set-valued map $\partial\varphi : \mathbb{R}^n \rightrightarrows \mathbb{R}^n$ has closed graph.
- **Note**: For general lower semicontinuous functions, sequences $x^k \to \bar{x}$ and $\xi^k \in \partial\varphi(x^k)$ with $\xi^k \to \xi$ only force $\xi \in \partial\varphi(\bar{x})$ when $\varphi(x^k) \to \varphi(\bar{x})$ ($\varphi$-attentive convergence; in Mordukhovich's definition of $\partial\varphi(\bar{x})$, approximating points on $\mathrm{epi}\,\varphi$ must approach $(\bar{x}, \varphi(\bar{x}))$). For $\varphi(x) = 0$ if $x \le 0$ and $\varphi(x) = \max(1, 2 - x)$ if $x > 0$ on $\mathbb{R}$, $\varphi$ is lower semicontinuous everywhere, $u_k = \frac{1}{k+2} \to 0$ has $-1 \in \partial\varphi(u_k)$ for all $k$, yet $-1 \notin \partial\varphi(0)$.
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_1711_08551.exists_not_closed_graph_mordukhovichSubdiff_lsc` ([`Errata.lean`](Papers/arxiv_1711_08551/Errata.lean)).
  - Adjusted formulations: `mordukhovichSubdiff_closed_of_tendsto_val` / `mem_mordukhovichSubdiff_of_tendsto` (adding `Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ xBar))`) and `mem_mordukhovichSubdiffReal_of_tendsto_of_isLocallyLipschitzAt` (unconditional for locally Lipschitz real functions, matching the call sites in `kkt_theorem`).

### 3. Per-Constraint Sign Normalization in `(E1)` (Theorem 3.1, `OPTL-D-17-00448_R2.tex:210-215`; Remark 3.1, `OPTL-D-17-00448_R2.tex:317-337`)

- **Compiled statement**: If $\bar{x}$ is a local weak efficient solution of `(MOP)`, there exist sequences $\{x^k\}$ and $\{(\lambda^k, \mu^k, \tau^k)\}$ satisfying AKKT, `(E1)` ($\tau_j^k = c_k h_j(x^k) \ge 0$ for all $j, k$), and `(E2)`.
- **Note**: The paper's own proof (lines 299–306) passes to a subsequence and flips the sign of any equality constraint $h_j$ having $h_j(x^k) < 0$ by setting $\bar{h}_j := -h_j$, so `(E1)` holds for the sign-normalized constraint vector $\varepsilon_j h_j$ ($\varepsilon_j \in \{1, -1\}$) rather than literally for the unflipped $h_j$. Without allowing $\varepsilon_j = -1$ (or allowing signed multipliers $\tau_j^k = c_k h_j(x^k)$ in `SGN` / dropping $\tau_j^k \ge 0$ in `(E1)`), literal `(E1)` + `AKKT` + `(E2)` does not hold even for the smooth linear problem $n = p = r = 1$, $m = 0$, $f_1(x) = x$, $h_1(x) = x$ at $\bar{x} = 0$: `(E1)` forces $x^k \ge 0$ and $\tau_1^k \ge 0$, `(E2)` gives $x^k + \frac{1}{2}\tau_1^k x^k \le 0$, hence $x^k = 0$ and $\tau_1^k = 0$, giving $\mathfrak{m}(x^k; \lambda^k, \mu^k, \tau^k) = 1 \not\to 0$.
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_1711_08551.necessary_theorem_literal_E1_false` and `Papers.arxiv_1711_08551.necessary_theorem_literal_E1_false_pos_dims` ([`Errata.lean`](Papers/arxiv_1711_08551/Errata.lean)).
  - Adjusted formulations:
    1. `necessary_theorem_signFlip_repair_witness` ([`Errata.lean`](Papers/arxiv_1711_08551/Errata.lean)) and `necessary_theorem_signFlip` ([`Necessary.lean`](Papers/arxiv_1711_08551/Necessary.lean)): proves `IsAKKTSeq`, `ConditionE1`, and `ConditionE2` for `P.signFlip eps` (`ε_j ∈ {1, -1}`), alongside `necessary_theorem_akkt` (`P.IsAKKT xBar`).
    2. `necessary_theorem_sgn` and `necessary_theorem_smooth_eq` ([`Necessary.lean`](Papers/arxiv_1711_08551/Necessary.lean)): retains the original unflipped problem `P`, yielding signed `tau k j = b k * P.h j (x k)` satisfying `ConditionSGN`, `ConditionE2`, and `IsAKKTSeq` (with `|tau k j|` in general, or `IsAKKTPrimeSeq` with signed `tau k j` directly when `h_j` is $C^1$).

## Source & Attribution

- **Title**: *A note on approximate Karush-Kuhn-Tucker conditions in locally Lipschitz multiobjective optimization*
- **Author(s)**: Nguyen Van Tuyen, Jen-Chih Yao, Ching-Feng Wen
- **Copyright**: Copyright © 2017 Nguyen Van Tuyen, Jen-Chih Yao, Ching-Feng Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1711.08551 (`arXiv:1711.08551v2`); DOI: https://doi.org/10.1007/s11590-018-1261-y; Published (math.OC, DOI 10.1007/s11590-018-1261-y)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, Section 2 Mordukhovich subdifferential calculus rules (Propositions 2.1–2.7), Section 3 necessary/sufficient AKKT and KKT theorems (Theorems 3.1–3.3), and Section 3 remark witnesses (Remarks 3.1–3.3) are verified cleanly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) over a finite-dimensional real inner product space `H` using canonical shared `Multiobjective` and `VariationalAnalysis` carriers from `PaperLib` and `TauCeti`.

See `## Formalization Notes` for three verified statement discrepancies in `OPTL-D-17-00448_R2.tex` (Proposition 2.1, Proposition 2.7, and the per-constraint sign normalization in `(E1)` of Theorem 3.1 and Remark 3.1), each accompanied by a genuine-carrier counterexample and adjusted formulation in `Papers.arxiv_1711_08551.Errata`.

## Module Map

| Module | Source Coverage | Key Public Declarations |
| --- | --- | --- |
| [`Papers.arxiv_1711_08551.Defs`](Papers/arxiv_1711_08551/Defs.lean) | Problem `(MOP)` & Definitions 3.1–3.5 (`OPTL-D-17-00448_R2.tex:168-213, 317-351, 403-420`) | `Problem`, `feasibleSet`, `IsWeakEfficient`, `IsLocalWeakEfficient`, `symSubdiff`, `mVal`, `mPrimeVal`, `IsAKKTSeq`, `IsAKKT`, `IsAKKTPrimeSeq`, `IsAKKTPrime`, `ConditionE1`, `ConditionE2`, `ConditionSGN`, `ConditionSCZ`, `IsKKT`, `IsQNCQ`, `signFlip` |
| [`Papers.arxiv_1711_08551.SubdiffProperties`](Papers/arxiv_1711_08551/SubdiffProperties.lean) | Section 2 subdifferential calculus, Propositions 2.1–2.7 (`OPTL-D-17-00448_R2.tex:129-166`) | `mordukhovichSubdiff_smul_of_pos`, `mordukhovichSubdiff_smul_of_nonneg`, `nonempty_isCompact_mordukhovichSubdiffReal`, `mordukhovichSubdiff_sum_subset`, `mordukhovichSubdiffReal_finsetSup'_subset`, `mordukhovichSubdiffReal_comp_subset`, `mordukhovichSubdiffReal_comp_eq_of_hasStrictDerivAt`, `zero_mem_mordukhovichSubdiff_of_isLocalMin`, `mem_mordukhovichSubdiff_of_tendsto`, `mem_mordukhovichSubdiffReal_of_tendsto_of_isLocallyLipschitzAt` |
| [`Papers.arxiv_1711_08551.Necessary`](Papers/arxiv_1711_08551/Necessary.lean) | Theorem 3.1 & Remarks 3.1–3.2 (`OPTL-D-17-00448_R2.tex:210-354`) | `necessary_theorem_signFlip`, `necessary_theorem_akkt`, `necessary_theorem_sgn`, `mVal_le_mPrimeVal`, `Problem.IsAKKTPrime.isAKKT`, `necessary_theorem_smooth_eq`, `Problem.ConditionE1.conditionSGN`, `conditionSCZ_of_conditionSGN_of_conditionE2`, `exists_akkt_scz_not_sgn_not_e2` |
| [`Papers.arxiv_1711_08551.Sufficient`](Papers/arxiv_1711_08551/Sufficient.lean) | Theorem 3.2 (`OPTL-D-17-00448_R2.tex:359-395`) | `sufficient_theorem_seq`, `sufficient_theorem`, `exists_nontrivial_sufficient_witness` |
| [`Papers.arxiv_1711_08551.KKT`](Papers/arxiv_1711_08551/KKT.lean) | Theorem 3.3 & Remark 3.3 (`OPTL-D-17-00448_R2.tex:422-455`) | `kkt_theorem`, `exists_isAKKT_conditionE1_isQNCQ_isKKT_witness`, `exists_not_isWeakEfficient_isQNCQ_not_isKKT`, `exists_isAKKT_isQNCQ_not_isKKT_without_E1` |
| [`Papers.arxiv_1711_08551.Errata`](Papers/arxiv_1711_08551/Errata.lean) | Counterexamples & adjusted formulations for Propositions 2.1, 2.7 & Theorem 3.1 / Remark 3.1 | `exists_not_nonnegative_scaling_ereal`, `exists_not_closed_graph_mordukhovichSubdiff_lsc`, `necessary_theorem_literal_E1_false`, `necessary_theorem_signFlip_repair_witness`, `exists_problem_standing_hypotheses_nonvacuous` |
