# Conditions to the Existence of Center in Planar Systems and Center for Abel Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1707.02664v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five statement clarifications and discrepancies encountered while formalizing
**Anderson L. A. de Araujo, Abílio Lemos, and Alexandre M. Alves**, *"Conditions to the existence
of center in planar systems and center for Abel equations"*, `arXiv:1707.02664v1` (submitted
2017-07-09, https://arxiv.org/abs/1707.02664). Theorems 1.6, 1.7, and 1.8 hold as stated; Theorem
1.1 holds under the standard nonlinear degree assumption $n \ge 2$ noted in item 1 below.

---

### 1. Nonlinear Degree Hypothesis ($n \ge 2$) in Theorem 1.1, Example 1.2, and Remark 1.5 (`main.tex` lines 147–157, 224–244, 300–303, `arXiv:1707.02664v1`)

- **Compiled source statement**: Section 1.1 writes homogeneous components $P_{m_i}, Q_{m_i}$ of
  degree $m_i \ge 1$ (line 147) and introduces system `(1.2)` with homogeneous polynomials $P_n,
  Q_n$ of degree $n$ (line 157) without explicitly stating $n \ge 2$. Theorem 1.1 (system `(1.8)`),
  Example 1.2 (system `(1.9)`), and Remark 1.5 inherit this degree convention.
- **Note**: For $n = 1$, Cherkas's transformation `(1.6)` ($\gamma = r^{n-1} / (1 + B(\theta)
  r^{n-1})$) degenerates ($r^0 = 1$) and the degree-$1$ perturbation alters the linear part at the
  origin:
  - In Theorem 1.1 (and Example 1.2 with $N_1 + M_1 = N_2 + M_2 = 1$, $M_1 = 1$, $M_2 = 0$), taking
    $P_1(x, y) = 2 y$ and $Q_1(x, y) = 0$ satisfies degree-$1$ homogeneity and the odd/even
    trigonometric parity hypotheses, yet produces the linear saddle $\dot{x} = y$, $\dot{y} = x$,
    which does not have a center at the origin; similarly $P_1(x, y) = y$, $Q_1(x, y) = -x$ yields
    the zero vector field $\dot{x} = 0$, $\dot{y} = 0$.
  - In Remark 1.5, taking $P_1(x, y) = 2 x$ and $Q_1(x, y) = 0$ yields
    $\int_0^{2\pi} A(\theta)\, \mathrm{d}\theta = 2\pi \neq 0$, yet the linear system
    $\dot{x} = 2 x - y$, $\dot{y} = x$ has an improper node (repeated real eigenvalue $1$) rather
    than a spiral focus, and for $n = 1$ the Cherkas coefficient $g(\theta) = -B'(\theta)$
    integrates to $0$.
- **Formalized statement**: The formalization includes the explicit nonlinear degree hypothesis
  $n \ge 2$ (`hn : 2 ≤ n`) in:
  - Theorem 1.1: `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_of_odd_even` and
    `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_of_two_pi_sub`
    (`Papers/arxiv_1707_02664/PlanarCenter.lean`);
  - Example 1.2: `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_monomial` (or equivalently
    $M_2 > 0$ under the convention $0 \notin \mathbb{N}$ in
    `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_monomial_of_pos_even`,
    `Papers/arxiv_1707_02664/PlanarExamples.lean`);
  - Remark 1.5: `Papers.arxiv_1707_02664.hasPlanarFocusAtOrigin_of_integral_polarA_ne_zero`,
    `Papers.arxiv_1707_02664.not_hasPlanarCenterAtOrigin_of_integral_polarA_ne_zero`, and
    `Papers.arxiv_1707_02664.integral_polarA_eq_zero_of_hasPlanarCenterAtOrigin`
    (`Papers/arxiv_1707_02664/PlanarExamples.lean`).

---

### 2. Poincaré Reversibility Scope and Nonzero Coefficient in Example 1.2 (`main.tex` lines 235–244, `arXiv:1707.02664v1`)

- **Compiled source statement**: For the monomial system `(1.9)`,
  $$\dot{x} = -y + a x^{N_1} y^{M_1}, \qquad \dot{y} = x + b x^{N_2} y^{M_2}$$
  with $N_1 + M_1 = N_2 + M_2$, $M_1$ odd, $M_2$ even, and $a, b \in \mathbb{R}$, Example 1.2
  remarks that system `(1.9)` does not satisfy the Poincaré reversibility criterion when $N_2 = 0$.
- **Note**: Two scope details are made explicit in the formalization. First, failure of $y$-axis
  reversibility at $N_2 = 0$ requires $b \neq 0$ (when $b = 0$, the perturbation $Q(x, y) = 0$
  satisfies $Q(-x, y) = -Q(x, y)$ trivially, and if $N_1$ is even or $a = 0$ the system is
  $y$-axis reversible). Second, this remark refers specifically to $y$-axis Poincaré
  time-reversibility $(x, y, t) \mapsto (-x, y, -t)$, i.e., $P(-x, y) = P(x, y)$ and
  $Q(-x, y) = -Q(x, y)$; by contrast, every system in Example 1.2 — and in fact every system
  satisfying the odd/even hypotheses of Theorem 1.1 — satisfies $x$-axis Poincaré
  time-reversibility $(x, y, t) \mapsto (x, -y, -t)$, i.e., $P(x, -y) = -P(x, y)$ and
  $Q(x, -y) = Q(x, y)$.
- **Formalized statement**: `Papers.arxiv_1707_02664.IsPoincareYAxisReversible` explicitly models
  $y$-axis Poincaré reversibility, and
  `Papers.arxiv_1707_02664.not_isPoincareYAxisReversible_monomial_of_N2_eq_zero`
  (`Papers/arxiv_1707_02664/PlanarExamples.lean`) proves non-reversibility when $N_2 = 0$ under
  the explicit hypothesis `hb : b ≠ 0`.

---

### 3. Example 1.4 (`main.tex` lines 281–298, `arXiv:1707.02664v1`)

- **Compiled source statement**: For the cubic planar system `(1.14)`,
  $$\dot{x} = -y + 2 x^2 y, \qquad \dot{y} = x + x y^2$$
  ($n = 3$, $P_3(x, y) = 2 x^2 y$, $Q_3(x, y) = x y^2$), Example 1.4 computes
  $$f'(\theta) g(\theta) - f(\theta) g'(\theta) = -336 \sin(\theta) \cos(\theta)^9
    + 144 \sin(\theta) \cos(\theta)^7 + 192 \sin(\theta) \cos(\theta)^{11}$$
  and $g(\theta)^3 = (6 \cos(\theta)^3 \sin(\theta))^3$, concluding that
  $f'(\theta) g(\theta) - f(\theta) g'(\theta) \neq a g(\theta)^3$ for all $a \in \mathbb{R}$
  (equation `(1.13)`).
- **Note**: From the paper's definitions `(1.4)` and `(1.7)`,
  $A(\theta) = \cos\theta \sin\theta (\cos^2\theta + 1)$,
  $B(\theta) = -\cos^2\theta \sin^2\theta$,
  $f(\theta) = -2 A(\theta) B(\theta) = 2 \cos^3\theta \sin\theta (1 - \cos^4\theta)$, and
  $g(\theta) = 2 A(\theta) - B'(\theta) = 6 \cos^3\theta \sin\theta$. Differentiating gives
  $$f'(\theta) g(\theta) - f(\theta) g'(\theta)
    = 48 \sin\theta \cos^9\theta - 48 \sin\theta \cos^{11}\theta
    = 48 \sin^3\theta \cos^9\theta = \frac{2}{9} g(\theta)^3$$
  identically for all $\theta \in \mathbb{R}$, so condition `(1.13)` is in fact satisfied with
  $a = \frac{2}{9}$ (equivalent to $(f / g)' = \frac{d}{d\theta}[\frac{1}{3}(1 - \cos^4\theta)] =
  \frac{2}{9} g$).
- **Lean verification of the discrepancy**:
  - `Papers.arxiv_1707_02664.example1_4_wronskian_eq` and
    `Papers.arxiv_1707_02664.example1_4_satisfies_llz_condition` in
    `Papers/arxiv_1707_02664/PlanarSystem.lean`.
- **Formalized statement**: Replacing the coefficient $2$ with $3$, namely considering the degree-$3$
  homogeneous system $\dot{x} = -y + 3 x^2 y$, $\dot{y} = x + x y^2$ (`repairedEx1P`,
  `repairedEx1Q`), preserves all hypotheses of Theorem 1.1 (so the origin is a center) while
  satisfying $\forall a \in \mathbb{R},\ \exists \theta \in [0, 2\pi],\ f'(\theta) g(\theta) -
  f(\theta) g'(\theta) \neq a g(\theta)^3$:
  - `Papers.arxiv_1707_02664.repaired_example1_4_not_llz`
    (`Papers/arxiv_1707_02664/PlanarSystem.lean`)
  - `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_repairedEx1_and_not_llz`
    (`Papers/arxiv_1707_02664/PlanarExamples.lean`).

---

### 4. Section 2.1, Operator Domain in Equations `(2.1)`–`(2.3)` and Lemma 2.1 (`main.tex` lines 434–473, `arXiv:1707.02664v1`)

- **Compiled source statement**: After introducing the closed ball
  $B_M(0) = \{x \in C([-a, a]) : \|x\|_\infty \le M\}$, Section 2.1 writes
  $\Omega : C([-a, a]) \to C([-a, a])$ for
  $$\Omega(x)(t) = \frac{\rho}{1 - \rho \int_{-a}^t (f(s) x(s) + g(s))\, \mathrm{d}s}$$
  under $0 \le \rho < \frac{1}{4 a (F M + G)}$, and Lemma 2.1 states that $\Omega$
  is continuous on $C([-a, a])$ with $\|\Omega(x) - \Omega(y)\|_\infty \le 8 a \rho^2 F \|y - x\|_\infty$
  for all $x, y \in C([-a, a])$, before line 475 restricts $\Omega$ to $\Omega_M = \Omega|_{B_M(0)}$.
- **Note**: The denominator estimate
  $\rho \int_{-a}^t (f(s) x(s) + g(s))\, \mathrm{d}s \le 2 a \rho (F M + G) < \frac{1}{2}$ on line
  444 uses $\|x\|_\infty \le M$ ($x \in B_M(0)$). For unbounded choices of $x \in C([-a, a])$
  outside $B_M(0)$ when $f \not\equiv 0$ and $\rho > 0$ — for instance $a = 1$, $M = 1$, odd
  coefficients $f(t) = t$ and $g(t) = 0$, $\rho = \frac{1}{8} \in (0, \min(\frac{1}{2}, \frac{1}{4}))$,
  and $x(t) = 24 t \in C([-1, 1])$ — the quantity $1 - \rho \int_{-1}^t (f(s) x(s) + g(s))\, \mathrm{d}s$
  vanishes at $t = 0$, so the defining relation
  $(1 - \rho \int_{-1}^t (f(s) x(s) + g(s))\, \mathrm{d}s) y(t) = \rho$ admits no solution
  $y \in C([-1, 1])$.
- **Lean counterexample**:
  - `Papers.arxiv_1707_02664.lemma2_1_unbounded_domain_counterexample` in
    `Papers/arxiv_1707_02664/AbelOperator.lean`.
- **Formalized statement**: Restricting the domain to $B_M(0)$ (`closedBallIcc a M`, operator
  `abelBallOp`) guarantees $1 - \rho \int_{-a}^t (f(s) x(s) + g(s))\, \mathrm{d}s > \frac{1}{2}$
  uniformly and yields the stated Lipschitz bound and continuity on $B_M(0)$ (which is the exact
  domain used in Lemmas 2.2–2.3 and Theorems 1.6–1.8):
  - `Papers.arxiv_1707_02664.one_half_lt_abelIntegralDenom`,
    `Papers.arxiv_1707_02664.norm_abelBallOp_sub_le`, and
    `Papers.arxiv_1707_02664.continuous_abelBallOp`
    (`Papers/arxiv_1707_02664/AbelOperator.lean`).

---

### 5. Section 2.1, Parity Hypotheses in Lemma 2.3 (`main.tex` lines 526–570, `arXiv:1707.02664v1`)

- **Compiled source statement**: For the even subspace $E = \{x \in C([-a, a]) : x \text{ is even}\}$
  and closed ball $B_M^E(0) = \{x \in E : \|x\|_\infty \le M\}$, Lemma 2.3 states
  that $\Omega_E : B_M^E(0) \to C([-a, a])$ is compact and that under
  $0 \le \rho < \min\{\frac{M}{2}, \frac{1}{4 a (F M + G)}\}$ one has
  $\Omega_E(B_M^E(0)) \subset B_M^E(0)$, without stating in the lemma header that $f$ and $g$ are
  odd functions (which is then invoked on line 556 of the proof: *"As the functions $f, g$ are odd
  and $x$ is even, we have that $f x + g$ is an odd function"*).
- **Note**: Compactness of $\Omega_E : B_M^E(0) \to C([-a, a])$ holds for all
  continuous $f, g \in C([-a, a])$, but invariance of the even ball $B_M^E(0)$ requires parity on
  $f$ and $g$. For example, with $a = 1$, $M = 2$, $f(t) = 0$, $g(t) = 1$,
  $\rho = \frac{1}{10} \in [0, \min(1, \frac{1}{4}))$, and $x = 0 \in B_2^E(0)$, one obtains
  $\Omega_E(0)(1) = \frac{1}{8} \neq \frac{1}{10} = \Omega_E(0)(-1)$, so $\Omega_E(0) \notin B_2^E(0)$.
- **Lean counterexample**:
  - `Papers.arxiv_1707_02664.lemma2_3_without_odd_counterexample` in
    `Papers/arxiv_1707_02664/AbelOperator.lean`.
- **Formalized statement**: Compactness is proved unconditionally for arbitrary continuous
  $f, g \in C([-a, a])$ in `Papers.arxiv_1707_02664.isCompact_closure_range_abelEvenBallOp`, and
  invariance $\Omega_E(B_M^E(0)) \subseteq B_M^E(0)$ is proved under `IsOddIcc f` and `IsOddIcc g`
  (matching every call site in Sections 2.2–2.3) in
  `Papers.arxiv_1707_02664.abelEvenBallOp_mem_evenClosedBallIcc`
  (`Papers/arxiv_1707_02664/AbelOperator.lean`).

## Source & Attribution

- **Title**: *Conditions to the existence of center in planar systems and center for Abel equations*
- **Author(s)**: Anderson L. A. de Araujo, Abílio Lemos, Alexandre M. Alves
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1707.02664 (`arXiv:1707.02664v1`, submitted 2017-07-09); arXiv math.CA (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All definitions, lemmas, propositions, theorems, examples, and Remark 1.5's vanishing-mean
conditions and nonzero-mean focus criterion in the compiled source of `arXiv:1707.02664v1` are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_1707_02664`, with zero custom axioms. In Remark 1.5, Conti's general
center-or-focus dichotomy (`[Co, Theorem 7.1]`, which governs higher-order foci when
$\int_0^{2\pi} A(\theta)\, \mathrm{d}\theta = 0$) is external background literature cited by the
authors rather than proved in the paper; the paper's own claims in Remark 1.5 — vanishing of
$\int_0^{2\pi} A(\theta)\, \mathrm{d}\theta$ for both Cherkas Abel centers and planar centers, and
existence of a spiral focus at the origin whenever
$\int_0^{2\pi} A(\theta)\, \mathrm{d}\theta \neq 0$ (for $n \ge 2$) — are proved directly from the
differential equations:

- **Cubic-quadratic Abel differential equations** $x'(t) = f(t) x(t)^3 + g(t) x(t)^2$ on compact
  intervals $[a, b]$ and symmetric intervals $[-a, a]$:
  - Equivalence with the nonlinear integral equation
    $x(t) = \rho / (1 - \rho \int_{-a}^t (f(s) x(s) + g(s))\, \mathrm{d}s)$, two-sided Grönwall
    uniqueness, nonvanishing of nonzero solutions, and small-initial-value existence, uniqueness,
    and a priori supremum bounds.
  - Lipschitz continuity, uniform norm and equicontinuity bounds, Arzelà–Ascoli relative
    compactness, and closed-ball invariance for the operators $\Omega_M$ on $B_M(0)$ and $\Omega_E$
    on the even ball $B_M^E(0)$, together with Schauder fixed-point existence of closed even
    solutions for both positive and negative small initial values.
  - Characterization of infinitely many closed even solutions near $x = 0$ when either $f$ or $g$ is
    odd (Theorems 1.6 and 1.7), the Lijun–Yun necessary and sufficient integral condition for a
    center (Lemma 2.5), the sufficient center criterion when $f$ and $g$ are both odd continuous
    functions (Theorem 1.8), the Alwash–Lloyd composition center criterion (Proposition 1.10), and
    trigonometric Abel examples showing that the converse of Theorem 1.8 does not hold
    (Example 1.9).
- **Planar polynomial differential systems with homogeneous nonlinearities** ($n \ge 2$):
  $$\dot{x} = -y + P_n(x, y), \qquad \dot{y} = x + Q_n(x, y),$$
  modeled on bivariate homogeneous polynomials `MvPolynomial (Fin 2) ℝ` and smooth trajectories in
  $\mathbb{R}^2$:
  - Closed planar orbits surrounding $(0, 0)$ (`IsClosedPlanarOrbit`: non-constant periodic
    trajectories with continuous positive-radius polar lift and nonzero integer winding around the
    origin), planar centers (`HasPlanarCenterAtOrigin`, including Lyapunov orbital smallness), and
    attracting/repelling spiral foci (`HasPlanarFocusAtOrigin`), with mutual exclusion between
    centers and foci (`not_hasPlanarCenterAtOrigin_of_hasPlanarFocusAtOrigin`).
  - Polar-coordinate reduction, smoothness and bijectivity of Cherkas's transformation
    $\gamma = r^{n-1} / (1 + B(\theta) r^{n-1})$, and the full dynamical bridge showing that a
    center at $\gamma = 0$ of the associated Cherkas Abel equation on $[0, 2\pi]$ implies a planar
    center at $(0, 0) \in \mathbb{R}^2$.
  - Theorem 1.1: for $n \ge 2$, when $P_n(\cos\theta, \sin\theta)$ is odd and
    $Q_n(\cos\theta, \sin\theta)$ is even, the planar system has a center at the origin.
  - Remark 1.5: vanishing of $\int_0^{2\pi} A(\theta)\, \mathrm{d}\theta$ both under the hypotheses
    of Theorem 1.1 and as a necessary condition for either the Cherkas Abel equation or the planar
    system ($n \ge 2$) to have a center at the origin, together with existence of a spiral focus at
    $(0, 0)$ whenever $\int_0^{2\pi} A(\theta)\, \mathrm{d}\theta \neq 0$.
  - Examples 1.2, 1.3, and 1.4 (together with statement notes and repaired examples documented in
    `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section (`arXiv:1707.02664v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1.3 (Equation `(1.15)`) & Section 2.1 (Lemmas 2.1–2.3) | `Papers/arxiv_1707_02664/AbelOperator.lean` | `IsAbelSolIcc`, `IsClosedAbelSolIcc`, `HasAbelCenterIcc`, `isAbelSolIcc_and_init_iff_integral_eq`, `abelBallOp`, `abelEvenBallOp`, `norm_abelBallOp_sub_le`, `isCompact_closure_range_abelBallOp`, `abelEvenBallOp_mem_evenClosedBallIcc` |
| Section 1.3 (Theorems 1.6–1.8, Example 1.9, Proposition 1.10) & Sections 2.2–2.3 (Lemma 2.5) | `Papers/arxiv_1707_02664/AbelCenter.lean` | `infinite_small_closed_even_abelSolIcc_iff_isOddIcc_right`, `infinite_small_closed_even_abelSolIcc_iff_isOddIcc_left`, `hasAbelCenterIcc_symm_iff_exists_integral_eq_zero`, `hasAbelCenterIcc_of_isOddIcc`, `hasAbelCenterIcc_of_composition`, `example1_9_converse_counterexample` |
| Sections 1.1–1.2 (Equations `(1.2)`–`(1.7)`, Examples 1.3–1.4) & Section 2.4 | `Papers/arxiv_1707_02664/PlanarSystem.lean` | `planarSystemField`, `IsPlanarTrajectory`, `IsClosedPlanarOrbit`, `HasPlanarCenterAtOrigin`, `HasPlanarFocusAtOrigin`, `polarA`, `polarB`, `cherkasF`, `cherkasG`, `bijOn_cherkasMap`, `hasDerivAt_cherkas_of_polar`, `hasDerivAt_polar_of_cherkas`, `example1_4_satisfies_llz_condition`, `repaired_example1_4_not_llz` |
| Sections 1.1–1.2 (Theorem 1.1) & Section 2.4 | `Papers/arxiv_1707_02664/PlanarCenter.lean` | `exists_isAbelSolIcc_hitting_at`, `exists_cherkas_lift_on`, `hasPlanarCenterAtOrigin_of_hasAbelCenterIcc`, `hasPlanarCenterAtOrigin_of_odd_even`, `hasPlanarCenterAtOrigin_of_two_pi_sub` |
| Section 1.2 (Examples 1.2–1.4, Remark 1.5) & Benchmarks | `Papers/arxiv_1707_02664/PlanarExamples.lean` | `not_hasPlanarCenterAtOrigin_of_hasPlanarFocusAtOrigin`, `hasPlanarFocusAtOrigin_of_integral_polarA_ne_zero`, `integral_polarA_eq_zero_of_hasPlanarCenterAtOrigin`, `hasPlanarCenterAtOrigin_monomial`, `example1_3_converse_counterexample`, `hasPlanarCenterAtOrigin_repairedEx1_and_not_llz` |
