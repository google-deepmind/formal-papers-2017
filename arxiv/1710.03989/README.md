# Locally Lipschitz Vector Optimization Problems: Second-Order Constraint Qualifications, Regularity Condition and KKT Necessary Optimality Conditions

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1710.03989v4` (staged LaTeX manuscript `POST-D-18-00159-R1.tex`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
external megatheorems or conditional open-conjecture hypotheses.

## Formalization Notes

The notes below record two statement-level formalization notes encountered when formalizing the staged
LaTeX source `POST-D-18-00159-R1.tex` for `arXiv:1710.03989v4`
(*Locally Lipschitz vector optimization problems: second-order constraint qualifications,
regularity condition and KKT necessary optimality conditions*, by Yi-Bin Xiao, Nguyen Van Tuyen,
Jen-Chih Yao, and Ching-Feng Wen) under standard Lean axioms. All main optimality theorems in
Sections 4 and 5 (Lemmas 2.1–2.2, Proposition 3.1(i)–(ii), Theorems 4.1–4.2, Corollary 4.1,
Theorem 5.1, Corollaries 5.1–5.2, and Examples 4.1–4.2) hold without modification.

---

### 1. Proposition 3.1(iii): Upper-Finiteness Requirement on $g_j^{\circ\circ}(\bar{x}, u)$

- **Source location**: `arXiv:1710.03989v4`, `POST-D-18-00159-R1.tex`, Section 3,
  Proposition 3.1(iii) (line 369) and its proof (lines 463–471).
- **Statement in source**: Under the standing assumptions of Section 3 ($\bar{x} \in Q_0$,
  $f_i$ for $i \in I$ and $g_j$ for $j \in J(\bar{x})$ locally Lipschitz at $\bar{x}$, and $g_j$
  for $j \in J \setminus J(\bar{x})$ continuous at $\bar{x}$), Proposition 3.1(iii) states:
  $$\bigl(L_0^2(Q_0; \bar{x}, 0) \neq \emptyset\bigr) \;\Longrightarrow\;
    \bigl(L_0^2(Q_0; \bar{x}, u) \neq \emptyset,\; \forall u \in \mathcal{C}(\bar{x})\bigr).$$
- **Note**: In the proof (lines 465–470), given $v^0 \in L_0^2(Q_0; \bar{x}, 0)$
  (so $g_j^\circ(\bar{x}, v^0) < 0$ for all $j \in J(\bar{x})$) and $u \in \mathcal{C}(\bar{x})$,
  the authors set $v(t) := u + t v^0$ ($t > 0$) and deduce that for each $j \in J(\bar{x}; u)$,
  $$g_j^\circ(\bar{x}, v(t)) + g_j^{\circ\circ}(\bar{x}, u)
    \le t g_j^\circ(\bar{x}, v^0) + g_j^{\circ\circ}(\bar{x}, u) < 0$$
  for $t$ sufficiently large. While $g_j^\circ(\bar{x}, \cdot)$ is always real-valued under local
  Lipschitz continuity at $\bar{x}$, the Páles–Zeidan second-order upper generalized directional
  derivative (Definition 2.3(ii), citing Páles and Zeidan [42])
  $$g_j^{\circ\circ}(\bar{x}, u)
    = \limsup_{t \downarrow 0}
      \frac{g_j(\bar{x} + t u) - g_j(\bar{x}) - t g_j^\circ(\bar{x}, u)}{\tfrac{1}{2} t^2}$$
  takes values in $[-\infty, +\infty]$ and can equal $+\infty$ even for $C^1$ (hence locally
  Lipschitz) active constraint functions outside $C^{1,1}$. Whenever
  $g_j^{\circ\circ}(\bar{x}, u) = +\infty$ for some $j \in J(\bar{x}; u)$,
  $g_j^\circ(\bar{x}, v) + g_j^{\circ\circ}(\bar{x}, u) = +\infty$ for every $v \in X$, so
  $L_0^2(Q_0; \bar{x}, u) = \emptyset$.
- **Counterexample on genuine carriers**: On the Banach space $X = \mathbb{R}^2$
  (`EuclideanSpace ℝ (Fin 2)`) at $\bar{x} = (0, 0)$ with $p = 2$, $m = 1$,
  $$f_1(x_1, x_2) = -x_2 + x_1^2, \qquad
    f_2(x_1, x_2) = -x_2 + 2 x_1^2, \qquad
    g_1(x_1, x_2) = x_2 + |x_1|^{3/2},$$
  all component functions are $C^1$ and locally Lipschitz at $\bar{x} = (0, 0)$, $\bar{x}$ is a
  global (and local) Geoffrion properly efficient solution on $Q_0$, first-order MFCQ holds via
  $v^0 = (0, -1) \in L_0^2(Q_0; \bar{x}, 0)$, and $u = (1, 0) \in \mathcal{C}(\bar{x})$ is a
  critical direction with $1 \in J(\bar{x}; u)$, yet
  $$g_1^{\circ\circ}(\bar{x}, u)
    = \limsup_{t \downarrow 0} \frac{t^{3/2}}{\tfrac{1}{2} t^2}
    = \lim_{t \downarrow 0} \frac{2}{\sqrt{t}} = +\infty,$$
  so $L_0^2(Q_0; \bar{x}, u) = \emptyset$ (and geometrically $T^2(Q_0; \bar{x}, u) = \emptyset$ as
  well):
  - `Papers.arxiv_1710_03989.zero_mem_feasibleSet_prop31Counterexample`
  - `Papers.arxiv_1710_03989.isGeoffrionProperlyEfficient_prop31Counterexample`
  - `Papers.arxiv_1710_03989.isLocallyLipschitzAt_prop31CounterexampleObj`
  - `Papers.arxiv_1710_03989.isLocallyLipschitzAt_prop31CounterexampleCon`
  - `Papers.arxiv_1710_03989.hasMFCQ_prop31Counterexample`
  - `Papers.arxiv_1710_03989.mem_criticalDirections_prop31Counterexample`
  - `Papers.arxiv_1710_03989.clarkeSecondDirDeriv_prop31Counterexample_eq_top`
  - `Papers.arxiv_1710_03989.secondOrderTangentSet_prop31Counterexample_eq_empty`
  - `Papers.arxiv_1710_03989.not_hasMFSCQ_prop31Counterexample`
- **Sharp repaired characterization**: Under local Lipschitz continuity of active constraints at
  $\bar{x}$, finite constraint index set $J$, $L_0^2(Q_0; \bar{x}, 0) \neq \emptyset$, and
  $u \in \mathcal{C}(\bar{x})$, the condition $g_j^{\circ\circ}(\bar{x}, u) < +\infty$ for all
  $j \in J(\bar{x}; u)$ is **necessary and sufficient** for $L_0^2(Q_0; \bar{x}, u) \neq \emptyset$
  (`Papers.arxiv_1710_03989.HasMFCQ.hasMFSCQ_of_ne_top` and
  `Papers.arxiv_1710_03989.HasMFCQ.hasMFSCQ_iff_forall_ne_top`).

---

### 2. Example 5.1: Sign of $f_2^\circ(\bar{x}, u)$ at $\bar{x} = (0, 0)$

- **Source location**: `arXiv:1710.03989v4`, `POST-D-18-00159-R1.tex`, Section 5,
  Example 5.1 (lines 837–870, specifically line 848).
- **Statement in source**: For $f_1(x_1, x_2) := |x_1| + x_2^2$ and $f_2(x) := -f_1(x)$ on
  $\mathbb{R}^2$ at $\bar{x} = (0, 0)$, line 848 writes
  $$f_1^\circ(\bar{x}, u) = |u_1|, \qquad f_2^\circ(\bar{x}, u) = -|u_1|, \qquad
    g^\circ(\bar{x}, u) = u_2.$$
- **Note**: While the ordinary one-sided directional derivative of
  $f_2(x_1, x_2) = -|x_1| - x_2^2$ at $(0, 0)$ equals $-|u_1|$, Clarke's generalized directional
  derivative satisfies the reflection law $(-f_1)^\circ(\bar{x}, u) = f_1^\circ(\bar{x}, -u)$ (and
  is sublinear in $u$). Consequently,
  $$f_2^\circ(\bar{x}, u) = |-u_1| = |u_1|,$$
  which differs from $-|u_1|$ whenever $u_1 \neq 0$ (for instance at $u = (1, 0)$, taking
  $x_k = (-2/k, 0) \to (0, 0)$ and $t_k = 1/k \downarrow 0$ gives difference quotients equal to
  $+1$, so $f_2^\circ((0, 0), (1, 0)) = 1 \neq -1$).
- **Lean verification and downstream validity**:
  - `Papers.arxiv_1710_03989.clarkeDirDeriv_ex51Obj_one` proves $f_2^\circ(0, u) = |u_1|$ for all
    $u \in \mathbb{R}^2$, while `Papers.arxiv_1710_03989.clarkeDirDeriv_ex51Obj_one_ne_neg_abs`
    and `Papers.arxiv_1710_03989.clarkeDirDeriv_ex51Obj_one_single_zero` witness the discrepancy
    against $-|u_1|$ for $u_1 \neq 0$.
  - Because $f_1^\circ(0, u) = |u_1| \le 0$ already forces $u_1 = 0$, every subsequent equality and
    conclusion in Example 5.1 ($\mathcal{C}(0) = L(Q; 0) = \{(0, u_2) : u_2 \le 0\}$,
    $T(M^1; 0) = \{0\}$, $T(M^2; 0) = T(Q_0; 0) = Q_0$, failure of `(EGARC)`, satisfaction of
    `(WARC)`, and applicability of Corollary 5.2) holds unchanged and is proved in
    `Papers/arxiv_1710_03989/StrongOptimality.lean`
    (`criticalDirections_ex51`, `firstOrderLinearizedLevelSet_ex51`, `not_hasEGARC_ex51`,
    `hasWARC_ex51`, `not_exists_strongFirstOrderSystem_ex51`).

## Source & Attribution

- **Title**: *Locally Lipschitz vector optimization problems: second-order constraint qualifications, regularity condition and KKT necessary optimality conditions*
- **Author(s)**: Yi-Bin Xiao, Nguyen Van Tuyen, Jen-Chih Yao, Ching-Feng Wen
- **Copyright**: Copyright © 2017 Yi-Bin Xiao, Nguyen Van Tuyen, Jen-Chih Yao, Ching-Feng Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.03989 (`arXiv:1710.03989v4`); arXiv math.OC (2017; revised May 2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, literature
comparison remarks, and concrete examples in `POST-D-18-00159-R1.tex` (Sections 2–5; Section 6
contains concluding remarks without formal theorems). Results are proved over arbitrary real normed
spaces `X` (generalizing the paper's Banach-space setting without requiring completeness) and
arbitrary finite objective and constraint index types `I` and `J`:

- **Efficiency concepts & nonsmooth variational calculus (`Preliminaries.lean`)**:
  Pareto efficiency (`Multiobjective.IsEfficient`), weak Pareto efficiency
  (`Multiobjective.IsWeaklyEfficient`), Geoffrion proper efficiency
  (`Multiobjective.IsGeoffrionProperlyEfficient`), and their neighborhood localizations
  (`Multiobjective.IsLocallyEfficient`, `Multiobjective.IsLocallyWeaklyEfficient`,
  `Papers.arxiv_1710_03989.IsLocallyGeoffrionProperlyEfficient`) on
  `feasibleSet g = {x : X | ∀ j : J, g x j ≤ 0}`, together with Bouligand tangent cones
  (`posTangentConeAt`), second-order tangent sets (`secondOrderTangentSet`), Clarke generalized
  directional derivatives (`VariationalAnalysis.clarkeDirDeriv`), Páles–Zeidan second-order upper
  generalized directional derivatives (`clarkeSecondDirDeriv` in `EReal`), and the sequential
  directional inequalities of Lemmas 2.1 and 2.2.
- **Second-order constraint qualifications & regularity conditions (`ConstraintQualifications.lean`)**:
  Zangwill (`HasZSCQ`), Abadie (`HasASCQ`), and Mangasarian–Fromovitz (`HasMFSCQ`) second-order
  constraint qualifications, the weak Abadie second-order regularity condition (`HasWASRC`), their
  first-order specializations at `u = 0` (`HasZCQ`, `HasACQ`, `HasMFCQ`, `HasWARC`), and the
  implication diagram of Proposition 3.1 (`ZSCQ ⇒ ASCQ ⇒ WASRC`, `MFSCQ ⇒ ASCQ ⇒ WASRC`, and
  sharp `MFCQ ⇒ MFSCQ` propagation along critical directions when `g_j°°(xBar, u) ≠ ⊤`).
- **Primal first- and second-order KKT necessity for weak/Pareto efficiency (`WeakOptimality.lean`)**:
  Theorem 4.1 (`not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient`), Remark 4.1 comparing
  `HasWARC` with the Gupta–Srivastava regularity conditions, Theorem 4.2
  (`not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient`), Corollary 4.1
  (`not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient`), Remark 4.2 specializing to
  Ivanov's $C^1$ directional second-order setting, and Examples 4.1 and 4.2 on
  `EuclideanSpace ℝ (Fin 2)` demonstrating `WASRC ⇏ ZSCQ` and `WASRC ⇏ MFSCQ`.
- **Strong second-order primal KKT necessity for Geoffrion proper efficiency (`StrongOptimality.lean`)**:
  Theorem 5.1 (`not_exists_strongSecondOrderLexSystem_of_isLocallyGeoffrionProperlyEfficient`),
  Corollary 5.1 (`not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient`),
  Corollary 5.2 (`not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient`),
  Remark 5.1 comparing `HasWARC` with Zhao's `HasEGARC`, and Example 5.1 on
  `EuclideanSpace ℝ (Fin 2)` separating `HasWARC` from `HasEGARC` and simultaneously satisfying
  all hypotheses of Sections 4 and 5 across an infinite ray of critical directions.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §2 Preliminaries | `Papers/arxiv_1710_03989/Preliminaries.lean` | Definitions 2.1–2.3, `secondOrderTangentSet`, `clarkeSecondDirDeriv`, Lemma 2.1 (`clarkeDirDeriv_nonneg_of_seq_ge`), Lemma 2.2 (`clarkeDirDeriv_add_clarkeSecondDirDeriv_nonneg_of_seq_ge`) |
| §3 Second-Order CQs & RC | `Papers/arxiv_1710_03989/ConstraintQualifications.lean` | Definitions 3.1–3.2 (`HasZSCQ`, `HasASCQ`, `HasMFSCQ`, `HasWASRC`, `HasZCQ`, `HasACQ`, `HasMFCQ`, `HasWARC`), Proposition 3.1 (`HasZSCQ.hasASCQ`, `HasASCQ.hasWASRC`, `HasMFSCQ.hasASCQ`, `HasMFCQ.hasMFSCQ_iff_forall_ne_top`), Figure 1 relations, Proposition 3.1(iii) counterexample |
| §4 Second-Order Optimality for Efficiencies | `Papers/arxiv_1710_03989/WeakOptimality.lean` | Theorem 4.1, Remark 4.1, Theorem 4.2, Corollary 4.1, Remark 4.2, Example 4.1 (`not_hasZSCQ_ex41_zero`), Example 4.2 (`not_hasMFSCQ_ex42_zero`) |
| §5 Strong Second-Order Optimality for Geoffrion Efficiency | `Papers/arxiv_1710_03989/StrongOptimality.lean` | Theorem 5.1, Corollary 5.1, Corollary 5.2, Remark 5.1 (`HasEGARC.hasWARC`), Example 5.1 (`not_hasEGARC_ex51`, `forall_mem_criticalDirections_hasWASRC_ex51`) |
