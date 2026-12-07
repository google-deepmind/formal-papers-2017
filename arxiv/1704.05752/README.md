# Criteria for the Application of Double Exponential Transformation (`arXiv:1704.05752v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of
Arezoo Khatibi and Omid Khatibi, *Criteria for the Application of Double Exponential Transformation*
(`arXiv:1704.05752v2`).

## Formalization Notes

The notes below record six mathematical discrepancies identified in the compiled LaTeX source of
Arezoo Khatibi and Omid Khatibi, *Criteria for the Application of Double Exponential Transformation*
(`arXiv:1704.05752v2`, `main.tex`, lines 1–842), together with
compiling Lean 4 counterexamples on genuine mathematical carriers and sharp amended statements.

---

### 1. Section 2, Theorem 2.1 (`main.tex`, lines 201–203; proof lines 204–273) — Error Bounds vs. Actual Errors

- **Source statement**: Theorem 2.1 states that in the Sinc-Galerkin setting, *"the approximation
  error arising from double exponential decay is less than the approximation error arising from
  single exponential decay."*
- **Note**: The proof (`lines 204–273`, via Lemma 2.2 at `lines 236–238`)
  compares the respective asymptotic upper bounds rather than actual pointwise errors, proving
  \[
    c' N^2 \exp\!\left(-\frac{c N}{\log N}\right)
    < c'' N^{5/2} \exp(-c\sqrt{N})
    \qquad \text{for all } N > N_0 \quad (c > 0,\; c'' > 0).
  \]
  Two individual functions satisfying these upper bounds need not satisfy the reverse inequality for
  their actual pointwise errors $|y_{\mathrm{DE}}(t) - y_{N,\mathrm{DE}}(t)| <
  |y_{\mathrm{SE}}(t) - y_{N,\mathrm{SE}}(t)|$ if the single-exponential approximant happens to be
  exact (or have smaller actual error) at $t$.
- **Lean counterexample**: `Papers.arxiv_1704_05752.actualError_comparison_counterexample` in
  `Papers/arxiv_1704_05752/QuadratureAndErrorBounds.lean` constructs explicit single- and
  double-exponentially decaying functions $y_{\mathrm{SE}} \equiv 0$ and
  $y_{\mathrm{DE}}(x) = B \exp(1 - \exp|x|)$ ($B = 9 \exp(-3 / \log 3) > 0$) with $c = c' = c'' =
  h = 1$, $n = 1$, and $t = 0$, verifying that both Sinc-Galerkin error estimates hold and
  `deErrorBound 1 1 3 < seErrorBound 1 1 3`, yet
  $|y_{\mathrm{SE}}(0) - y_{3,\mathrm{SE}}(0)| = 0 < B = |y_{\mathrm{DE}}(0) - y_{3,\mathrm{DE}}(0)|$.
- **Formalized statement**: `Papers.arxiv_1704_05752.deErrorBound_lt_seErrorBound`,
  `Papers.arxiv_1704_05752.tendsto_deErrorBound_div_seErrorBound_zero`, and
  `Papers.arxiv_1704_05752.abs_sub_lt_seErrorBound_of_deEstimate` in
  `Papers/arxiv_1704_05752/QuadratureAndErrorBounds.lean`, establishing strict asymptotic domination
  of `deErrorBound` over `seErrorBound`, convergence of their ratio to $0$, and strict domination of
  the actual double-exponential error over the single-exponential error bound for $2n + 1 > N_0$.

---

### 2. Section 5, Equation (5.2) (`main.tex`, line 451) — Sign in Euler's Formula

- **Source statement**: Following the Fourier integral definition
  $\hat{f}(w) = \int_{-\infty}^{+\infty} f(x) e^{i x w}\,\mathrm{d}x$ (`line 448`), Equation (5.2)
  writes $e^{i x w} = \cos(w x) - i \sin(w x)$.
- **Note**: For real $w$ and $x$, Euler's formula has $+ i \sin(w x)$ rather than
  $- i \sin(w x)$ (the minus sign corresponds instead to $e^{-i x w}$).
- **Lean counterexample**: `Papers.arxiv_1704_05752.euler_minus_sign_counterexample` in
  `Papers/arxiv_1704_05752/BoundaryValueAndFourier.lean` proves
  $\exp(i \cdot 1) \neq \cos 1 - i \sin 1$ by comparing imaginary parts ($\sin 1 > 0$).
- **Formalized statement**: `Papers.arxiv_1704_05752.euler_exp_I_mul_eq` and
  `Papers.arxiv_1704_05752.fourierTransform_ofReal_eq` in
  `Papers/arxiv_1704_05752/BoundaryValueAndFourier.lean`.

---

### 3. Section 5, Equation (5.12) (`main.tex`, lines 499–500) — Lower Integration Limit in the Transformed Fourier Integral

- **Source statement**: Under the substitution $X = M \varphi(t) / w$ (`line 491`), where
  $\varphi : \mathbb{R} \to (0, \infty)$ satisfies $\varphi(-\infty) = 0$ and $\varphi(+\infty) =
  +\infty$ (`lines 461–463`), Equation (5.12) (`line 499`) writes
  \[
    I_S = \int_0^\infty f_1(x) \sin(w x)\,\mathrm{d}x
    = \int_0^\infty f_1\!\left(M \frac{\varphi(t)}{w}\right) \sin(M \varphi(t))
      \frac{M \varphi'(t)}{w}\,\mathrm{d}t.
  \]
- **Note**: Since $\varphi$ maps $(-\infty, +\infty)$ onto $(0, +\infty)$ with
  $\varphi(-\infty) = 0$ (and for $\varphi_k(t) = t / (1 - \exp(-k \sinh t))$ with $k > 0$,
  $\varphi_k(0) = 1/k > 0$), the transformed integral ranges over $(-\infty, +\infty)$ rather than
  $(0, +\infty)$. Integrating over $(0, +\infty)$ omits the contribution from $t \in (-\infty, 0]$,
  corresponding to $X \in (0, M / (k w)]$.
- **Lean counterexample**: `Papers.arxiv_1704_05752.eq5_12_zeroLowerLimit_counterexample` in
  `Papers/arxiv_1704_05752/BoundaryValueAndFourier.lean` shows that for $f_1(x) = e^{-x}$ and
  $(k, M, w) = (2, 1, 1)$, `fourierSinIntegral f₁ 1` differs strictly from the integral of the
  Ooura–Mori pullback over $(0, \infty)$ because the omitted pullback integrand is strictly positive
  on $(-\infty, 0]$.
- **Formalized statement**: `Papers.arxiv_1704_05752.fourierSinIntegral_oouraMori_eq`,
  `Papers.arxiv_1704_05752.fourierCosIntegral_oouraMori_eq`,
  `Papers.arxiv_1704_05752.fourierSinIntegral_oouraMori_eq_of_two_le`, and
  `Papers.arxiv_1704_05752.fourierCosIntegral_oouraMori_eq_of_two_le` in
  `Papers/arxiv_1704_05752/BoundaryValueAndFourier.lean` (backed by
  `Papers.arxiv_1704_05752.integral_oouraMori_sin_eq` and
  `Papers.arxiv_1704_05752.integral_oouraMori_cos_eq` in
  `Papers/arxiv_1704_05752/OouraMori.lean`), integrating over $\mathbb{R}$.

---

### 4. Section 5, Equation (5.29) (`main.tex`, line 612) — Two-Sided $|t| > t_0$ Bound

- **Source statement**: In the proof of Theorem 5.1 (`lines 503–509`, which concerns the asymptotic
  limit $t \to -\infty$), Equation (5.29) (`line 612`) states $|t| > t_0 \implies |A_1(t)| <
  D e^{-(k/4) e^{|t|}}$ without restricting $t < 0$ (and `lines 591, 600, 687` write $t > t_0$ when
  invoking the $t \to -\infty$ denominator bound).
- **Note**: On the positive half-line $t > 0$, $|A_1(t)| = \frac{k t \cosh t}{|1 -
  e^{-k \sinh t}|}$ grows exponentially as $t \to +\infty$ while $D e^{-(k/4) e^t} \to 0$, so the
  two-sided $|t| > t_0$ bound fails for every $k > 0$, $D \in \mathbb{R}$, and $t_0 \in \mathbb{R}$.
- **Lean counterexample**: `Papers.arxiv_1704_05752.eq5_29_twoSided_counterexample` in
  `Papers/arxiv_1704_05752/BoundaryValueAndFourier.lean` proves that for all $k > 0$,
  $D \in \mathbb{R}$, and $t_0 \in \mathbb{R}$, there exists $t \in \mathbb{R}$ with $|t| > t_0$
  and $D \exp(-(k/4) \exp|t|) \le \left|\frac{k t \cosh t}{1 - \exp(-k \sinh t)}\right|$.
- **Formalized statement**: `Papers.arxiv_1704_05752.denom_lower_atBot`,
  `Papers.arxiv_1704_05752.secondTerm_doubleExp_decay`, and
  `Papers.arxiv_1704_05752.oouraMoriDeriv_doubleExp_decay` in
  `Papers/arxiv_1704_05752/BoundaryValueAndFourier.lean` state the decay bounds on the negative ray
  $t < t_0$ (while `denom_lower_atTop` also verifies the positive-ray denominator lower bound).

---

### 5. Section 5, Proof of Theorem 5.1 (`main.tex`, line 706) — Limit and Bound for $2 e^{k e^t / 2}$

- **Source statement**: Line 706 writes $\lim_{t \to -\infty} 2 e^{\frac{k}{2} e^t} = 1 \implies
  |t| > t_0, \, 2 e^{\frac{k}{2} e^t} < 1$.
- **Note**: Because $\lim_{t \to -\infty} e^{\frac{k}{2} e^t} = e^0 = 1$, the limit of
  $2 e^{\frac{k}{2} e^t}$ is $2$ rather than $1$. Moreover, for $k > 0$ and every $t \in \mathbb{R}$,
  $\frac{k}{2} e^t > 0$, so $2 e^{\frac{k}{2} e^t} > 2$ and the inequality $2 e^{\frac{k}{2} e^t} < 1$
  never holds.
- **Lean counterexample**: `Papers.arxiv_1704_05752.line706_exp_bound_counterexample` in
  `Papers/arxiv_1704_05752/BoundaryValueAndFourier.lean` proves
  $\neg (2 \exp(k e^t / 2) < 1)$ for every $k > 0$ and $t \in \mathbb{R}$.
- **Formalized statement**: On $t < 0$, $2 \exp(k e^t / 2) < 2 \exp(k / 2)$ gives a finite constant
  upper bound, which suffices to complete the proof of
  `Papers.arxiv_1704_05752.tendsto_abs_oouraMoriDeriv_mul_exp_atBot`
  (`Papers/arxiv_1704_05752/OouraMori.lean`) and
  `Papers.arxiv_1704_05752.oouraMoriDeriv_doubleExp_decay`
  (`Papers/arxiv_1704_05752/BoundaryValueAndFourier.lean`).

---

### 6. Appendix A, Galerkin Linear System (`main.tex`, lines 758, 763, 772) — Omitted Unknown Coefficients $c_k$

- **Source statement**: Expanding $(I - \lambda P_n K)\bigl(\sum_{k=1}^n c_k \psi_k\bigr) = P_n g$
  in the basis $\{\psi_k\}_{k=1}^n$ with $P_n K \psi_k = \sum_{j=1}^n c_{kj} \psi_j$ (`line 763`,
  where the dummy summation index $k$ is reused in place of $j$), `line 758` drops the scalar
  coefficients $c_k$ in the second sum and `line 772` prints the resulting linear system as
  \[
    c_i - \lambda \sum_{k=1}^n c_{ki} = d_i, \qquad i = 1, \dots, n.
  \]
- **Note**: By linearity of $P_n K$, $(P_n K)\bigl(\sum_{k=1}^n c_k \psi_k\bigr) =
  \sum_{k=1}^n c_k (P_n K \psi_k) = \sum_{i=1}^n \bigl(\sum_{k=1}^n c_{ki} c_k\bigr) \psi_i$, so
  each matrix entry $c_{ki}$ must be multiplied by the unknown coefficient $c_k$.
- **Lean counterexample**: `Papers.arxiv_1704_05752.appendixA_omitted_coeff_counterexample` and
  `Papers.arxiv_1704_05752.appendixA_omitted_coeff_shift_counterexample` in
  `Papers/arxiv_1704_05752/GalerkinMethod.lean` construct explicit operators on the infinite-dimensional
  complex Hilbert space $\ell^2(\mathbb{N})$ with the $2$-dimensional coordinate Galerkin projection
  $P_2$, showing that the vector $c'$ solving $c'_i - \lambda \sum_{k=0}^1 C_{ki} = d_i$ does not
  solve the projected operator equation $(I - \lambda P_2 K)\bigl(\sum_{k=0}^1 c'_k \psi_k\bigr) =
  P_2 g$.
- **Formalized statement**: `Papers.arxiv_1704_05752.galerkinLinearSystem` and
  `Papers.arxiv_1704_05752.galerkinApproxEq_iff_linearSystem` in
  `Papers/arxiv_1704_05752/GalerkinMethod.lean`, proving that
  $(I - \lambda P_n K)\bigl(\sum_{k=0}^{n-1} c_k \psi_k\bigr) = P_n g$ holds if and only if
  $c_i - \lambda \sum_{k=0}^{n-1} C_{ki} c_k = d_i$ for all $i$.

## Source & Attribution

- **Title**: *Criteria for the Application of Double Exponential Transformation*
- **Author(s)**: Arezoo Khatibi, Omid Khatibi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1704.05752 (`arXiv:1704.05752v2`); arXiv math.GM (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes all analytical, asymptotic, differential-equation, oscillatory-quadrature,
and operator-theoretic results across Sections 1–5 and Appendix A of `arXiv:1704.05752v2` (compiled
LaTeX source `main.tex`, lines 1–842 ending at `\end{document}`),
with zero `sorry`s and under standard Lean axioms:

- **Section 1 (Double Exponential Transformation and $\tanh\text{--}\sinh$ Quadrature)**:
  - Improper Lebesgue change-of-variables formula (`integral_deTransform_eq`,
    `integrable_deTransform_iff`) for strictly increasing differentiable maps $\varphi : \mathbb{R} \to (a, b)$.
  - Infinite and asymmetrically truncated double-exponential trapezoidal quadrature rules
    (`deTrapezoidalInf`, `deTrapezoidalTrunc`), index-count combinatorics
    (`deTrapezoidalTrunc_nodeCount`, `deTrapezoidalTrunc_nodeCount_example`), and pointwise
    double-exponential decay (`HasDoubleExpPointwiseDecay`).
  - Specialization to the $\tanh\text{--}\sinh$ transformation on $(-1, 1)$ and $(a, b)$
    (`deUnitMap`, `deUnitDeriv`, `deAbscissa`, `deWeight`, `deQuadTrunc`,
    `tanhSinhTrapezoidalTrunc`, `integral_tanhSinh_eq`, `deUnitDeriv_doubleExp_decay`).
- **Section 2 (Sinc-Galerkin Error Comparison)**:
  - Normalized cardinal Sinc basis (`sincBasis`), cardinal interpolation identities (`sincBasis_zero_node`,
    `sincBasis_intCast`), and $(2n + 1)$-node Sinc-Galerkin approximations (`sincGalerkinApprox`).
  - Single-exponential (`HasSingleExpDecay`) and double-exponential (`HasDoubleExpDecay`) decay
    classes and the implication `HasDoubleExpDecay.to_singleExpDecay`.
  - Quadratic-discriminant exponential domination (`exp_gt_mul`: $a t < e^t$ for $a > 0$, $t > 2a$)
    and asymptotic superiority of the double-exponential Sinc-Galerkin error bound
    $c' N^2 \exp(-c N / \log N)$ over the single-exponential bound $c'' N^{5/2} \exp(-c \sqrt{N})$
    (`exists_deErrorBound_lt_seErrorBound`, `deErrorBound_lt_seErrorBound`,
    `tendsto_deErrorBound_div_seErrorBound_zero`, `abs_sub_lt_seErrorBound_of_deEstimate`).
- **Section 3 (Numerical Experience Benchmark Integrals)**:
  - Interval integrability and exact analytical evaluations or bounds for the four benchmark integrals:
    - $I_1 = \int_0^1 x^{-1/4} \log(1/x)\,\mathrm{d}x = \frac{16}{9}$ (`numExpIntegral₁_eq`, plus
      its $\tanh\text{--}\sinh$ pullback identity `dePullback_numExpIntegral₁_eq`);
    - $I_2 = \int_0^1 \frac{1}{16(x - \pi/4)^2 + 1/16}\,\mathrm{d}x = \arctan(16 - 4\pi) + \arctan(4\pi)$
      (`numExpIntegral₂_eq`);
    - $I_3 = \int_0^\pi \cos(64 \sin x)\,\mathrm{d}x$ with $|I_3| \le \pi$ (`abs_numExpIntegral₃_le`);
    - $I_4 = \int_0^1 \exp(20(x - 1))\sin(256 x)\,\mathrm{d}x =
      \frac{20 \sin 256 - 256 \cos 256 + 256 e^{-20}}{20^2 + 256^2}$ (`numExpIntegral₄_eq`).
  - Decimal floating-point entries produced by Maple's `DEFINT` routine in Table 1 are not evaluated
    numerically; exact symbolic evaluations are proved in their place.
- **Section 4 (Second-Order Two-Point Boundary Value Problem Pullback)**:
  - Pullback coefficients `transformedMu`, `transformedNu`, `transformedSigma` and first- and
    second-derivative chain rules (`deriv_comp_pullback`, `secondDeriv_comp_pullback`).
  - Pointwise differential-operator identity (`transformed_secondOrderODE_pointwise`), global ODE
    equivalence on $\mathbb{R}$ (`transformed_secondOrderODE_iff`), and homogeneous Dirichlet
    boundary-limit equivalences (`transformed_bvp_boundary_atBot_iff`,
    `transformed_bvp_boundary_atTop_iff`).
  - Concrete instantiation on `deAbscissa` (`deAbscissa_bvp_equiv`), a concrete boundary
    value witness on $(-1, 1)$ (`deAbscissa_bvp_witness`), and the second-derivative ratio
    `deUnitMap_secondDeriv_ratio`.
- **Section 5 (Ooura–Mori Double-Exponential Transformation for Fourier Integrals)**:
  - Module `Papers.arxiv_1704_05752.OouraMori` formalizing
    $\varphi_k(t) = t / (1 - \exp(-k \sinh t))$ (`oouraMoriMap`), removable-singularity
    `dslope` representation, global real-analyticity and $C^\infty$ smoothness, positivity, global
    limits as $t \to \pm\infty$, strict monotonicity and surjectivity onto $(0, \infty)$ for
    $k \ge 2$, denominator lower bounds, double-exponential decay of $\varphi_k'(t)$ as
    $t \to -\infty$ for all $c < k / 2$ together with sharpness at $c = k / 2$, and improper
    Lebesgue pullback identities for Fourier sine and cosine integrals (`fourierSinIntegral_oouraMori_eq`,
    `fourierCosIntegral_oouraMori_eq`).
- **Appendix A (Galerkin Method on Banach Spaces)**:
  - Banach-space Galerkin projections (`GalerkinProjection`), coordinate uniqueness (`coord_unique`),
    idempotence ($P_n^2 = P_n$, `proj_idempotent`), and the exact equivalence between the projected
    operator equation $(I - \lambda P_n K) f_n = P_n g$ and the $n \times n$ linear system
    $c_i - \lambda \sum_k C_{ki} c_k = d_i$ (`galerkinApproxEq_iff_linearSystem`).
  - Concrete instantiation on the infinite-dimensional complex Hilbert space $\ell^2(\mathbb{N})$
    (`lpGalerkinProjection`, `galerkin_lp_witness`).

## Module Organization

| Source Section | Module | Summary of Contents |
|:--- |:--- |:--- |
| Sections 1–3 | `Papers/arxiv_1704_05752/QuadratureAndErrorBounds.lean` | DE quadrature, $\tanh\text{--}\sinh$ transformation and decay, Sinc-Galerkin error bound comparison (Theorem 2.1, Lemmas 2.2–2.3), and benchmark integrals $I_1$–$I_4$ |
| Section 5 (transform) | `Papers/arxiv_1704_05752/OouraMori.lean` | Ooura–Mori transformation, real-analyticity, decay rate $c < k/2$ and sharpness at $k/2$, and Lebesgue pullback theorems |
| Sections 4–5 | `Papers/arxiv_1704_05752/BoundaryValueAndFourier.lean` | Second-order BVP coordinate pullback, Euler decomposition, Ooura–Mori asymptotic decay (Theorem 5.1, Lemmas 5.2–5.4), and Fourier sine/cosine pullbacks |
| Appendix A | `Papers/arxiv_1704_05752/GalerkinMethod.lean` | Banach-space Galerkin projections, matrix system equivalence, and $\ell^2(\mathbb{N})$ Hilbert-space instantiation |
| Formalization Notes | `## Formalization Notes` | Six statement/proof discrepancies with compiling Lean counterexamples and amended theorems |
