# Rearrangements and Leibniz-Type Rules of Mean Oscillations (`arXiv:1708.09263v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zoltán Léka, *Rearrangements and Leibniz-type rules of mean oscillations*
(`arXiv:1708.09263v1`). All definitions, intermediate lemmas, main theorems, and counterexamples are
proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following two minor sign discrepancies appear in `main.tex`
(`arXiv:1708.09263v1`). Both arise from the convention $\int_\Omega (u(x) - u(y))\,d\mu(x) = u_\Omega - u(y) = -(u(y) - u_\Omega)$ and leave all numbered theorems (`Lemma 3.1`, `Theorem 3.2`, `Theorem 4.1`, and `Theorem 4.3`) unaffected.

### 1. Sign of the Double Integral in the Proofs of Theorems 4.1 and 4.3 (Section 4, p. 7, line 430; p. 8, line 481)

- **Compiled statement**: In the proof of Theorem 4.1 (`main.tex`, line 430; and identically in the proof of Theorem 4.3, line 481), the unnumbered display writes
  $$\int_\Omega (fg - (fg)_\Omega) h \, d\mu = \iint_{\Omega \times \Omega} (f(x)g(x) - f(y)g(y)) h(y) \, d\mu(x) \, d\mu(y).$$
- **Note**: Because $\mu$ is a probability measure and $\int_\Omega (u(x) - u(y))\,d\mu(x) = u_\Omega - u(y) = -(u(y) - u_\Omega)$, integrating in $x$ first yields
  $$\iint_{\Omega \times \Omega} (f(x)g(x) - f(y)g(y)) h(y) \, d\mu(x) \, d\mu(y) = -\int_\Omega (fg - (fg)_\Omega) h \, d\mu.$$
- **Resolution & witness**: In `Papers/arxiv_1708_09263/DifferentialCalculus.lean`, the exact identity is formalized as `neg_integral_meanOsc_mul_eq_prod_of_memLp_top` (and `integral_meanOsc_mul_eq_half_iterated_neg_of_memLp_top`). On $([0, 1], dx)$ with $f_0 = \mathbf{1}_{[0, 1/2]}$, $g_0 = 1$, and $h_0 = f_0$, the theorem `integral_meanOsc_mul_ne_prod_unnegated` verifies that the left-hand side equals $+1/4$ whereas the unnegated double integral on the right-hand side equals $-1/4$. Replacing the dual test function $h$ by $-h$ preserves both $\|-h\|_{r'} = 1$ and $(-h)^* = h^*$, so Theorem 4.1 and Theorem 4.3 hold verbatim.

### 2. Sign of $\partial^* \partial f$ in Remark 4.2 (Section 4, p. 8, lines 453–454)

- **Compiled statement**: In Remark 4.2 (`main.tex`, lines 453–454), the preprint writes
  $$-2(f - f_\Omega) = \partial^* \partial f \qquad \text{and} \qquad -2(fg - (fg)_\Omega) = \partial^*(f \partial g) + \partial^*((\partial f) g).$$
- **Note**: For $(\partial f)(x, y) = f(x) - f(y)$ on $L^2(\Omega, \mu) \to L^2(\Omega \times \Omega, \mu \otimes \mu)$, the inner product $\langle \partial^* \partial f, f \rangle = \|\partial f\|_2^2 = 2\|f - f_\Omega\|_2^2 \ge 0$ is nonnegative, and $(\partial^* F)(y) = \int_\Omega (F(y, x) - F(x, y))\,d\mu(x)$ gives
  $$(\partial^* \partial f)(y) = \int_\Omega ((f(y) - f(x)) - (f(x) - f(y)))\,d\mu(x) = 2(f(y) - f_\Omega).$$
  Hence the exact identities have $+2$ rather than $-2$:
  $$+2(f - f_\Omega) = \partial^* \partial f \qquad \text{and} \qquad +2(fg - (fg)_\Omega) = \partial^*(f \partial g) + \partial^*((\partial f) g),$$
  while the subsequent formulas for $-\partial^*(f \partial g)$ and $-\partial^*((\partial f) g)$ on lines 456 and 458 hold verbatim as written.
- **Resolution & witness**: In `Papers/arxiv_1708_09263/DifferentialCalculus.lean`, the positive-semidefinite identities are formalized as `adjoint_diffCalcDeriv_apply_self` and `two_smul_meanOscL2_lpTopMul`, alongside the exact negative-adjoint formulas `coeFn_neg_adjoint_diffCalcDeriv_leftMulL2` and `coeFn_neg_adjoint_diffCalcDeriv_rightMulL2`. On $([0, 1], dx)$ with $f_0 = \mathbf{1}_{[0, 1/2]} \in L^2([0, 1], dx)$, the theorem `adjoint_diffCalcDeriv_apply_self_ne_neg_two_smul` proves $\partial^* \partial f_0 \neq (-2)(f_0 - (f_0)_\Omega)$.

## Source & Attribution

- **Title**: *Rearrangements and Leibniz-type rules of mean oscillations*
- **Author(s)**: Zoltán Léka
- **Copyright**: Copyright © 2017 Zoltán Léka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1708.09263 (`arXiv:1708.09263v1`); arXiv math.FA (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The formalization establishes every lemma, theorem, and formalizable remark in
`arXiv:1708.09263v1` (`main.tex`) — namely `Lemma 3.1`, `Theorem 3.2`, `Theorem 4.1`, `Remark 4.2`,
`Theorem 4.3(a)–(b)`, and the rearrangement invariance of the $p$-convexified functional
`pConvexNorm` in `Remark 4.5` (while `Remark 4.4` is a bibliographic pointer to Bennett–Sharpley's
method of retracts) — over arbitrary probability spaces $(\Omega, \mathcal{F}, \mu)$ (and, for
Banach function space results, over atomless or equal-mass purely atomic probability spaces), proved
unconditionally from Mathlib, TauCeti, and reusable Banach function space modules in `PaperLib`
under standard Lean axioms:

1. **Section 1 & Section 4 Remark 4.2 (`DifferentialCalculus.lean`)**: Leibniz seminorms on unital
   normed real algebras (`IsLeibnizSeminorm`), expected values $f_\Omega$ (`meanVal`) and mean
   oscillations $f - f_\Omega$ (`meanOsc`), the symmetric product identity
   $f(x)g(x) - f(y)g(y) = \tfrac{1}{2}(f(x)+f(y))(g(x)-g(y)) + \tfrac{1}{2}(f(x)-f(y))(g(x)+g(y))$,
   the $L^\infty(\Omega, \mu)$-bimodule structure and first-order derivation
   $\partial \colon L^2(\Omega, \mu) \to L^2(\Omega \times \Omega, \mu \otimes \mu)$ given by
   $(\partial f)(x, y) = f(x) - f(y)$, the exact Leibniz rule $\partial(fg) = f(\partial g) + (\partial f)g$,
   variance identities, the explicit integral formula for the Hilbert-space adjoint $\partial^*$,
   and unit-interval witnesses documenting two sign discrepancies in Remark 4.2 and the proofs of
   Theorems 4.1 and 4.3 (see `## Formalization Notes`).
2. **Section 3 (`RearrangementInequality.lean`)**: Strict support sets $\{f \neq 0\}$ (`supportSet`),
   symmetric grid indicators $\mathbf{1}_{\mathcal{F}}(x, y) = \mathbf{1}_f(x) \vee \mathbf{1}_f(y)$
   (`supportGrid`), the bilinear oscillation integral $I_{A,B}(f, g, h)$ (`oscIntegral`),
   Lemma 3.1 (`oscIntegral_compl_add_le`) estimating $I_{G^c, G}(f, g, h) + I_{G, G^c}(f, g, h)$ when
   $\operatorname{ess\,ran} f \subseteq \{-1, 0, 1\}$, $\int_\Omega g \, d\mu = 0$, and $|h| \le 1$,
   and Theorem 3.2 (`oscIntegral_univ_le_two_mul_decreasingRearrangement` and
   `integral_prod_add_mul_sub_le_two_mul_decreasingRearrangement`):
   $$\iint_{\Omega \times \Omega} (f(x)+f(y))(g(x)-g(y))h(y)\,d\mu(x)\,d\mu(y) \le 2 \int_0^\infty f^*(y)g^*(y)h^*(y)\,dy$$
   for $f, g \in L^\infty(\Omega, \mu)$ with $\int_\Omega g \, d\mu = 0$ and $h \in L^1(\Omega, \mu)$,
   proved via a 9-cell shift bound on $\{-1, 0, 1\}$-valued $(f, h)$ and the Peetre $K$-functional
   threshold decomposition on $g$, signed layer-cake slicing in $(f, h)$, and truncation with
   dominated convergence, together with extensions to unbounded $f, g \in L^1(\mu)$ with
   $fg \in L^1(\mu)$ and $h \in L^\infty(\mu)$.
3. **Section 4 (`LeibnizOscillation.lean`)**:
   - **Theorem 4.1** (`eLpNorm_meanOsc_mul_le`, `eLpNorm_meanOsc_lpTopMul_le`): for $f, g \in L^\infty(\Omega, \mu)$
     and $1 \le r, p_1, q_1, p_2, q_2 \le \infty$ with $r^{-1} = p_1^{-1} + q_1^{-1} = p_2^{-1} + q_2^{-1}$,
     $$\|fg - (fg)_\Omega\|_r \le \|f\|_{p_1} \|g - g_\Omega\|_{q_1} + \|g\|_{p_2} \|f - f_\Omega\|_{q_2}.$$
   - **Theorem 4.3(a)–(b)** (`norm_meanOscInBFS_prodInBFS_le`,
     `integral_abs_meanOsc_mul_associate_le`, `eLpNorm_meanOsc_mul_associate_le`): over atomless or
     equal-mass purely atomic probability spaces, for any rearrangement-invariant Banach function
     space $X$ with the Fatou property,
     $$\|fg - (fg)_\Omega\|_X \le \|f\|_\infty \|g - g_\Omega\|_X + \|g\|_\infty \|f - f_\Omega\|_X \qquad (f, g \in X \cap L^\infty)$$
     and
     $$\|fg - (fg)_\Omega\|_1 \le \|f\|_X \|g - g_\Omega\|_{X'} + \|g\|_{X'} \|f - f_\Omega\|_X \qquad (f \in X,\; g \in X').$$
   - **Remark 4.5** (`decreasingRearrangement_ofReal_abs_rpow`, `pConvexNorm`,
     `pConvexNorm_eq_of_equimeasurableENorm`): power commutation $(|f|^p)^* = (f^*)^p$ and
     rearrangement invariance of the $p$-convexified functional $\||f|^p\|_X^{1/p}$. (Remark 4.4 notes
     the classical Bennett–Sharpley method of retracts extending Theorem 4.3 to general probability
     spaces.)

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_1708_09263.DifferentialCalculus` | Leibniz seminorms, `meanVal`, `meanOsc`, symmetric decomposition (4.1), $L^2(\Omega, \mu)$ derivation $\partial$ and adjoint $\partial^*$ (Remark 4.2), and unit-interval sign witnesses. |
| `Papers.arxiv_1708_09263.RearrangementInequality` | `supportSet`, `supportGrid`, `oscIntegral`, Lemma 3.1, and Theorem 3.2 (iterated, product-measure, `Lp`, and integrable-product forms). |
| `Papers.arxiv_1708_09263.LeibnizOscillation` | Theorem 4.1 (`eLpNorm_meanOsc_mul_le`), Theorem 4.3(a)–(b) (`norm_meanOscInBFS_prodInBFS_le`, `integral_abs_meanOsc_mul_associate_le`, `eLpNorm_meanOsc_mul_associate_le`), and Remark 4.5 ($p$-convexification). |

### Supporting Banach Function Space Modules (`PaperLib`)

- `PaperLib.MeasureTheory.Function.BanachFunctionSpace.Associate`: Köthe associate space $X'(\mu)$, Köthe–Hölder inequality, unit-ball norm duality, and the Lorentz–Luxemburg theorem $X(\mu) \simeq_{\mathrm{li}} X''(\mu)$.
- `PaperLib.MeasureTheory.Function.BanachFunctionSpace.RearrangementInvariant`: monotone convergence for decreasing rearrangements, equal-mass purely atomic measures (`IsEqualMassAtomic`), rearrangement-invariant spaces (`IsRearrangementInvariant`), nested level-set attainment, and the Luxemburg–Hardy–Littlewood–Hölder inequality.
- `PaperLib.MeasureTheory.Function.BanachFunctionSpace.RearrangementInvariantProb`: automatic $L^1(\mu)$ integrability, continuous embeddings $L^\infty(\mu) \hookrightarrow X(\mu) \hookrightarrow L^1(\mu)$ on probability spaces, and co-monotone rearrangement realization.

## Source Correspondence

| Preprint Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_1708_09263`) |
|:--- |:--- |
| Section 1 (p. 2, lines 87–88): Leibniz seminorm | `IsLeibnizSeminorm`, `isLeibnizSeminorm_def`, `IsLeibnizSeminorm.apply_one`, `IsLeibnizSeminorm.apply_mul_le` |
| Section 1 (p. 2, line 135): Expected value & mean oscillation | `meanVal`, `meanOsc`, `integral_meanOsc_eq_zero` |
| Section 3 (p. 4, lines 223–230): Support, grid indicator, $I_{A,B}$ | `supportSet`, `supportGrid`, `oscIntegral` |
| Lemma 3.1 (p. 4, lines 233–240) | `oscIntegral_compl_add_le` |
| Theorem 3.2 (p. 4, lines 266–271) | `oscIntegral_univ_le_two_mul_decreasingRearrangement`, `integral_prod_add_mul_sub_le_two_mul_decreasingRearrangement`, `oscIntegral_univ_le_two_mul_decreasingRearrangement_lp`, `oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable_mul` |
| Theorem 4.1 (p. 7, lines 412–416) & Eq. (4.1) | `mul_sub_mul_eq_half_add_mul_sub`, `eLpNorm_meanOsc_mul_le`, `eLpNorm_meanOsc_lpTopMul_le` |
| Remark 4.2 (p. 8, lines 440–460) | `leftMulL2`, `rightMulL2`, `diffCalcDeriv`, `diffCalcDeriv_lpTopMul`, `norm_meanOscL2_sq`, `norm_diffCalcDeriv_sq`, `coeFn_adjoint_diffCalcDeriv`, `adjoint_diffCalcDeriv_apply_self`, `two_smul_meanOscL2_lpTopMul`, `coeFn_neg_adjoint_diffCalcDeriv_leftMulL2`, `coeFn_neg_adjoint_diffCalcDeriv_rightMulL2` |
| Theorem 4.3 (p. 8, lines 465–473) | `meanOscInBFS`, `prodInBFS`, `meanOscInAssociate`, `norm_meanOscInBFS_prodInBFS_le`, `integral_abs_meanOsc_mul_associate_le`, `eLpNorm_meanOsc_mul_associate_le` |
| Remark 4.5 (p. 9, lines 500–504) | `decreasingRearrangement_ofReal_abs_rpow`, `equimeasurableENorm_abs_rpow`, `pConvexNorm`, `pConvexNorm_eq_of_equimeasurableENorm` |
