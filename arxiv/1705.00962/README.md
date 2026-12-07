# A New Fractional Derivative and its Fractional Integral with Some Applications (`arXiv:1705.00962v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Fahed Zulfeqarr, Amit Ujlayan, and Priyanka Ahuja's
preprint *"A new fractional derivative and its fractional integral with some example"* (titled in
the compiled LaTeX body *"A New Fractional Derivative and its Fractional Integral with some
applications"*, `arXiv:1705.00962v1`, 2017-04-26), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record verified statement discrepancies in the compiled LaTeX source
`main.tex` of Fahed Zulfeqarr, Amit Ujlayan, and Priyanka Ahuja,
*"A new fractional derivative and its fractional integral with some example"* (`arXiv:1705.00962v1`,
2017-04-26).

### 1. Section 3, Theorem 3.3 (`main.tex` lines 335 and 359): Remainder Denominator $n!\,\alpha^n$ vs. $n!\,\alpha$

- **Source location**: `main.tex`, Section 3, Theorem 3.3 (line 335) and the concluding display of
  its proof (line 359), in `arXiv:1705.00962v1`.
- **Note**: In both displays, the $n$-th order remainder term is printed with denominator
  $n!\,\alpha$:
  $$
  f(a+h) = \sum_{k=0}^{n-1} \frac{h^k}{k!\,\alpha^k}
    \left(D^\alpha_k f(a) - \beta \frac{(1-\theta)^{k-n+1} h}{\alpha n} D^\alpha_k f(a+\theta h)\right)
    + \frac{h^n}{n!\,\alpha} D^\alpha_n f(a+\theta h).
  $$
  In equation (3) of the proof (`main.tex` line 351), the telescoping $\alpha$-derivative of the
  auxiliary function $\phi$ is correctly computed as
  $$
  D^\alpha \phi(t) = \frac{(a+h-t)^{n-1}}{\alpha^{n-1} (n-1)!} D^\alpha_n f(t)
    + \frac{A}{\alpha^n n!} \bigl(\beta (a+h-t)^n - \alpha n (a+h-t)^{n-1}\bigr).
  $$
  Substituting $t = a + \theta h$ into $D^\alpha \phi(a + \theta h) = \beta \phi(a + \theta h)$ and
  multiplying by $\frac{h}{\alpha n (1 - \theta)^{n-1}}$ to isolate $\frac{A h^n}{n!\,\alpha^n}$
  divides the coefficient $\frac{1}{\alpha^{n-1} (n-1)!}$ by $\alpha n$, yielding denominator
  $n!\,\alpha^n$ rather than $n!\,\alpha$.
- **Counterexample under all standing and local assumptions**: Take $f(t) = e^t$, $a = 0$, $h = 1$,
  $n = 2$, $\alpha = 1/4 \in (0, 1]$, and $\beta = 3/4$ ($\alpha + \beta = 1$). Since
  $D^\alpha_k(e^t) = e^t$ for every $k \in \mathbb{N}$, all iterated $\alpha$-derivatives exist and
  are smooth on $\mathbb{R}$. For every $\theta \in (0, 1)$, evaluating the printed right-hand side
  with denominator $2! \cdot (1/4) = 1/2$ gives
  $$
  5 - 4 e^\theta - \frac{3 e^\theta}{2(1-\theta)} < 5 - 4 - \frac{3}{2} = -\frac{1}{2} < 0 < e = f(0+1),
  $$
  so no $\theta \in (0, 1)$ can satisfy the printed equation. In Lean,
  `Papers.arxiv_1705_00962.taylor_unrepaired_exp_hypotheses` verifies all standing and local
  hypotheses on this example, and `Papers.arxiv_1705_00962.not_exists_taylor_unrepaired_exp`
  disproves the unedited formula (in `Papers/arxiv_1705_00962/MeanValueTaylor.lean`).
- **Formalized statement**: Replacing $n!\,\alpha$ by $n!\,\alpha^n$ in the remainder term (with
  integer exponentiation $(1-\theta)^{k-n+1}$ for $0 \le k \le n-1$) yields the exact identity
  proved in `Papers.arxiv_1705_00962.exists_taylor_deformableDeriv` and
  `Papers.arxiv_1705_00962.exists_taylor_deformableDeriv_of_add_eq_one`.

## Source & Attribution

- **Title**: *A new fractional derivative and its fractional integral with some example* (*A New Fractional Derivative and its Fractional Integral with some applications* in `main.tex`)
- **Author(s)**: Fahed Zulfeqarr, Amit Ujlayan, Priyanka Ahuja (Department of Applied Mathematics, Gautam Buddha University)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1705.00962 (`arXiv:1705.00962v1`, published 2017-04-26; arXiv math.CA (2017); `main.tex`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

For $\alpha \in [0, 1]$ with $\alpha + \beta = 1$, the paper defines the **deformable derivative**
of $f : \mathbb{R} \to \mathbb{R}$ at $t$ by the punctured limit
$$
D^\alpha f(t) = \lim_{\varepsilon \to 0} \frac{(1 + \varepsilon \beta) f(t + \varepsilon \alpha) - f(t)}{\varepsilon},
$$
and for $\alpha \in (0, 1]$ defines the companion **$\alpha$-fractional integral** with basepoint
$a$ by
$$
I^\alpha_a f(t) = \frac{1}{\alpha} e^{-\frac{\beta}{\alpha} t} \int_a^t e^{\frac{\beta}{\alpha} x} f(x)\,dx.
$$

Every definition, remark, lemma, proposition, theorem, corollary, and differential-equation example
in `main.tex` is formalized under standard Lean axioms inside
`namespace Papers.arxiv_1705_00962`:

1. **Preliminary equivalence and higher-order extension (`Defs.lean`)**: compatibility at
   $\alpha = 0$ ($D^0 f = f$) and $\alpha = 1$ ($D^1 f = f'$), the linear relation
   $D^\alpha f(t) = \beta f(t) + \alpha f'(t)$, local boundedness, continuity, equivalence between
   $\alpha$-differentiability and ordinary differentiability for $\alpha \ne 0$ (under the article's
   standing assumption $0 < \alpha \le 1$, together with a sharpness witness at $\alpha = 0$), and
   the higher-order fractional-part extension on $(n, n+1]$ via `Int.fract α` (with explicit
   evaluation $(n + 1 - \alpha) D^n f(t) + (\alpha - n) D^{n+1} f(t)$ on $(n, n+1)$).
2. **Algebraic properties and elementary functions (`Defs.lean`)**: linearity, second-order
   expansion and commutativity $D^{\alpha_1} D^{\alpha_2} = D^{\alpha_2} D^{\alpha_1}$ and
   $D^\alpha D^n = D^n D^\alpha$, constant rule $D^\alpha(k) = \beta k$, modified product rule
   $D^\alpha(fg) = (D^\alpha f)g + \alpha f g'$ and non-Leibniz witness for $\alpha \ne 1$, closed
   formulas for $t^r$ ($t > 0$), $t^n$, $e^t$, $\sin t$, $\cos t$, and $\log t$ ($t > 0$),
   continuity in $\alpha$, and convex-combination bounds between $f(t)$ and $f'(t)$.
3. **Rolle's, Mean Value, and Taylor's theorems (`MeanValueTaylor.lean`)**: deformable Rolle's and
   Mean Value theorems on $[a, b]$ ($a < b$), the auxiliary Taylor function $\phi(t)$ with its
   telescoping $\alpha$-derivative formula, the repaired deformable Taylor theorem with remainder
   denominator $n!\,\alpha^n$ (and integer exponent $(1-\theta)^{k-n+1}$), recovery of classical
   Lagrange-remainder Taylor's theorem at $\alpha = 1$, and a concrete counterexample on $f(t) = e^t$
   refuting the printed denominator $n!\,\alpha$ (documented in `## Formalization Notes`).
4. **Fractional integral and fractional differential equations (`IntegralAndFDE.lean`)**: linearity,
   the two-parameter resolvent identity and unconditional commutativity
   $I^{\alpha_1}_a I^{\alpha_2}_a = I^{\alpha_2}_a I^{\alpha_1}_a$, both directions of the
   Fundamental Theorem of Calculus ($D^\alpha I^\alpha_a f = f$ and
   $I^\alpha_a D^\alpha f(t) = f(t) - e^{\frac{\beta}{\alpha}(a-t)} f(a)$), elementary fractional
   integrals of $\sin t$, $e^t$, constants $\lambda$ ($\alpha \in (0, 1)$, plus $\alpha = 1$), and
   $t^n$ ($\alpha \in (0, 1)$, plus $\alpha = 1$), and complete if-and-only-if ODE reductions and
   general-solution characterizations for Examples 5.1–5.3 on both $\mathbb{R}$ and open intervals
   $(a, b)$.

## Section-to-Module Mapping

| Paper Section / Result (`main.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Intro (Definition 0.1 (`(*)`), Remark 0.2 on $\alpha = 0, 1$) | [`Papers/arxiv_1705_00962/Defs.lean`](Papers/arxiv_1705_00962/Defs.lean) | `deformableDiffQuot`, `HasDeformableDerivAt`, `DeformableDifferentiableAt`, `DeformableDifferentiableOn`, `deformableDeriv`, `iteratedDeformableDeriv`, `deformableDeriv_zero`, `deformableDeriv_one` |
| §1 Preliminary Results (Theorem 1.1, Lemma 1.2, Theorem 1.3, Corollary 1.4, Theorem 1.5, Remark 1.6, Definition 1.7) | [`Papers/arxiv_1705_00962/Defs.lean`](Papers/arxiv_1705_00962/Defs.lean) | `HasDerivAt.hasDeformableDerivAt`, `deformableDeriv_eq_of_differentiableAt`, `IsLocallyBoundedAt`, `DeformableDifferentiableAt.isLocallyBoundedAt`, `DeformableDifferentiableAt.continuousAt`, `HasDeformableDerivAt.hasDerivAt`, `deformableDifferentiableAt_iff_differentiableAt`, `deformableDifferentiableOn_Ioo_of_pos`, `HasHigherDeformableDerivAt`, `higherDeformableDeriv` |
| §2 Basic Properties (Theorem 2.1, Proposition 2.2, parameter continuity) | [`Papers/arxiv_1705_00962/Defs.lean`](Papers/arxiv_1705_00962/Defs.lean) | `deformableDeriv_linear_comb`, `deformableDeriv_comm_at`, `deformableDeriv_comm`, `deformableDeriv_iteratedDeriv_comm`, `deformableDeriv_const`, `deformableDeriv_mul`, `exists_deformableDeriv_mul_ne_leibniz`, `deformableDeriv_rpow`, `deformableDeriv_exp`, `deformableDeriv_sin`, `deformableDeriv_log`, `continuous_deformableDeriv_param`, `deformableDeriv_mem_uIcc` |
| §3 Useful Theorems (Theorems 3.1–3.3, remainder note) | [`Papers/arxiv_1705_00962/MeanValueTaylor.lean`](Papers/arxiv_1705_00962/MeanValueTaylor.lean) | `exists_deformableDeriv_eq_of_eq_on_Icc`, `exists_deformableDeriv_eq_slope`, `taylorAux`, `deformableDeriv_taylorAux`, `exists_taylor_deformableDeriv`, `exists_taylor_deformableDeriv_one`, `taylor_unrepaired_exp_hypotheses`, `not_exists_taylor_unrepaired_exp` |
| §4 Fractional Integral (Definition 4.1 (`(#)`), Theorems 4.2–4.3, Proposition 4.4) | [`Papers/arxiv_1705_00962/IntegralAndFDE.lean`](Papers/arxiv_1705_00962/IntegralAndFDE.lean) | `deformableIntegral`, `deformableIntegral_linear_comb`, `deformableIntegral_comp_eq_sub`, `deformableIntegral_comm_uIcc`, `deformableIntegral_comm_Icc`, `deformableDeriv_deformableIntegral_Ioo`, `deformableIntegral_eq_sub_exp_mul`, `deformableIntegral_sin`, `deformableIntegral_exp`, `deformableIntegral_const`, `deformableIntegral_zero_pow` |
| §5 Fractional Differential Equations (Examples 5.1–5.3) | [`Papers/arxiv_1705_00962/IntegralAndFDE.lean`](Papers/arxiv_1705_00962/IntegralAndFDE.lean) | `fde_homogeneous_at_iff`, `fde_homogeneous_iff_exists_const`, `fde_homogeneous_Ioo_iff_exists_const`, `fde_half_inhomogeneous_at_iff`, `fde_half_inhomogeneous_iff_exists_const`, `fde_second_order_iff_ode`, `fde_second_order_aux_roots_iff`, `fde_second_order_distinct_iff_exists_const`, `fde_second_order_repeated_iff_exists_const` |
