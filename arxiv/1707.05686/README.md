# On the New Wave Behavior to the Longitudinal Wave Equation in a Magneto-Electro-Elastic Circular Rod

Lean 4 formalization of Onur Alp Ilhan, Hasan Bulut, Tukur A. Sulaiman, and Haci Mehmet
Baskonus, *On the new wave behavior to the longitudinal wave equation in a
magneto-electro-elastic circular rod*, `arXiv:1707.05686v1` (2017).

## Formalization Notes

The notes below record typographical and algebraic discrepancies identified in
`MEEequation.tex` (`arXiv:1707.05686v1`) during formalization,
together with their repairs and compiling counterexamples in
`Papers/arxiv_1707_05686/ErrataExamples.lean`.

### 1. Parameter Normalization Between Eq. (1.1) and Eq. (3.1)

- **Location**: Section 1, Eq. (1.1) (`MEEequation.tex:165-167`), vs. Section 3, Eq. (3.1)
  (`MEEequation.tex:271`).
- **Note**: Eq. (1.1) writes
  $$u_{tt} - v_0^2 u_{xx} - \Big(\frac{v_0}{2} u^2 + M u_{tt}\Big)_{xx} = 0,$$
  whereas Section 3 re-denotes the parameters by `(c₀, p)` in the travelling-wave NODE
  $$2 p k^2 \mu^2 U'' - 2(k^2 - c_0^2) U + c_0^2 U^2 = 0,$$
  which corresponds to replacing `v₀²` by `c₀²` in the linear term and `v₀ / 2` by `c₀² / 2`
  in the quadratic nonlinear term (with `M = p`), matching the standard MEE longitudinal wave
  model in C. X. Xue, E. Pan, and X. Y. Zhang (*Smart Mater. Struct.* 20, 2011, 035022).
- **Formalization**: `Equations.lean` defines both the literal raw residual
  `meeWaveResidualRaw` and the `(c₀, p)`-normalized residual `meeWaveResidual` (as well as
  `meeWaveResidualReal`), proves their exact algebraic difference in `meeWaveResidual_sub_raw`,
  and proves `isMeeWaveSolution_of_isMeeNodeSolution` for `meeWaveResidual`.

### 2. Sign of `ω'` in Eqs. (2.5)–(2.7)

- **Location**: Section 2, Eqs. (2.5)–(2.7) (`MEEequation.tex:212-231`).
- **Note**: Eq. (2.5) selects the positive square root `ω'(ζ) = sin(ω(ζ))` from
  `(ω')² = sin²(ω)`, and Eqs. (2.6)–(2.7) state `sin(ω(ζ)) = sech(ζ)` and
  `cos(ω(ζ)) = tanh(ζ)`. Differentiating `cos(ω(ζ)) = tanh(ζ)` gives
  `-sin(ω(ζ)) ω'(ζ) = sech²(ζ) = sin²(ω(ζ))`, so `ω'(ζ) = -sin(ω(ζ))` rather than
  `+sin(ω(ζ))` (whereas `ω'(ζ) = +sin(ω(ζ))` corresponds to `cos(ω(ζ)) = -tanh(ζ)`).
  The squared identity `(ω')² = sin²(ω)` used in the SGEM second-derivative expansion holds for
  both signs.
- **Counterexample and formalization**: `erratum_sng5_sng7_sign_discrepancy` proves at `ζ = 0` that no
  differentiable `ω` can satisfy both `ω'(0) = sin(ω(0))` and `cos(ω(ζ)) = tanh(ζ)`.
  `sgemPhase ζ = 2 arctan(exp(-ζ))` realizes `sin(ω) = sech(ζ)`, `cos(ω) = tanh(ζ)`, and
  `ω'(ζ) = -sin(ω(ζ))` (`sin_sgemPhase`, `cos_sgemPhase`, `hasDerivAt_sgemPhase`).

### 3. Coefficients `A₀` and `A₂` in `Case-1` vs. Eq. (3.4)

- **Location**: Section 3, `Case-1` (`MEEequation.tex:304`) vs. Eq. (3.4)
  (`MEEequation.tex:346-348`).
- **Note**: `Case-1` prints `A₀ = (4 / c₀²)(c₀² - k²)` and `A₂ = -(6 / c₀²)(c₀² - k²) = 6(k² - c₀²) / c₀²`,
  whereas Eq. (3.4) uses `A₀ = 6(k² - c₀²) / c₀²` and `A₂ = -6(k² - c₀²) / c₀²` (opposite sign to `Case-1`'s `A₂`) inside
  $$u_1(x, t) = \frac{k^2 - c_0^2}{c_0^2}\big(6 + 6 i \operatorname{sech}[\mu(x-kt)]\tanh[\mu(x-kt)] - 6\tanh^2[\mu(x-kt)]\big).$$
  Eq. (3.4) satisfies the NODE (3.1) and the MEE wave PDE identically, whereas the
  `Case-1` `A₀` value does not.
- **Counterexample and formalization**: `erratum_case1_A0_counterexample` shows that at
  `k = 2, c₀ = 1, μ = 3, p = 1/12, ζ = 0`, `A₀ = -12` gives NODE residual `432 ≠ 0`.
  `Solutions.lean` formalizes Eq. (3.4) directly in `profile1` / `wave1`.

### 4. Denominator Misprint in Eq. (3.5)

- **Location**: Section 3, `Case-2` (`MEEequation.tex:313`) vs. Eq. (3.5)
  (`MEEequation.tex:381`).
- **Note**: `Case-2` gives `B₂ = 6 p μ² (p μ² - 1) i / (p² μ⁴ - 1)`, while Eq. (3.5)
  misprints the denominator as `p² μ² - 1`.
- **Counterexample and formalization**: `erratum_eq_mee5_denominator_counterexample` proves that at the
  Fig. 3 parameters `k = 2, p = 1, μ = 3` (`c₀ = -2 √10`, `ζ = 1`), the misprinted denominator
  `p² μ² - 1 = 8` gives a nonzero NODE residual. `Solutions.lean` simplifies `Case-2`'s `B₂`
  via `case2_coeff_simplify` to `6 p μ² / (1 + p μ²)` and verifies `wave2_isMeeWaveSolution`.

### 5. Missing Square Root and Factor `6` in `Case-3` / Eq. (3.6)

- **Location**: Section 3, `Case-3` (`MEEequation.tex:318-321`) and Eq. (3.6)
  (`MEEequation.tex:401-408`).
- **Note**: `Case-3`'s printed coefficients
  `A₀ = 6(k² / c₀² - 1) = 6(k² - c₀²) / c₀²`,
  `A₂ = 6(1 - k² / c₀²) = -6(k² - c₀²) / c₀²`, and
  `B₂ = 6(1 - k² / c₀²) i = -6(k² - c₀²) i / c₀²`
  are exact for `μ = -√(k² - c₀²) / (k √p)` (which satisfies `p k² μ² = k² - c₀²`), whereas
  `Case-3` prints `μ = -(1 / (k √p))(k² - c₀²)` omitting the square root over `k² - c₀²`.
  With `ζ = μ(x - kt)` and `ξ = -ζ = (√(k² - c₀²) / (k √p))(x - kt)`, the exact solution is
  $$u_3(x, t) = \frac{6(c_0^2 - k^2)}{c_0^2}\big(-1 - i\operatorname{sech}[\xi]\tanh[\xi] + \tanh^2[\xi]\big),$$
  so Eq. (3.6) only omits the overall factor `6` and the square root over `k² - c₀²` in the
  hyperbolic argument.
- **Counterexample**: `erratum_case3_eq_mee6_counterexample` shows that at
  `k = 2, c₀ = 1, p = 1, ζ = 0`, the unscaled printed parameters yield NODE residual `-117 ≠ 0`.

### 6. Constant Amplitude `A₀` in `Case-4` / Eq. (3.7)

- **Location**: Section 3, `Case-4` (`MEEequation.tex:325-327`) and Eq. (3.7)
  (`MEEequation.tex:426-431`).
- **Note**: For `p = (k² - c₀²) / (4 k² μ²)` and `B₂ = 0`, `Case-4` and Eq. (3.7)
  print `A₀ = (c₀² - k²) / c₀²` and `A₂ = -3(c₀² - k²) / c₀²`, whereas the NODE balance system
  requires `A₀ = 3(k² - c₀²) / c₀²` and `A₂ = -3(k² - c₀²) / c₀²`, giving the bright soliton
  `u₄(x, t) = (3(k² - c₀²) / c₀²) sech²[μ(x - kt)]`.
- **Counterexample and formalization**: `erratum_case4_eq_mee7_counterexample` shows that at
  `k = 2, c₀ = 1, μ = 3, p = 1/48, ζ = 0`, `A₀ = -3, A₂ = 9` yields NODE residual `54 ≠ 0`.
  `Solutions.lean` formalizes the exact bright soliton in `profile4` / `wave4` / `wave4Real`.

### 7. Omitted Square Root in `Case-6`'s `μ`

- **Location**: Section 3, `Case-6` (`MEEequation.tex:340`) vs. Eq. (3.9)
  (`MEEequation.tex:471`).
- **Note**: `Case-6` prints `μ = (1 / (2 k √p))(k² - c₀²) i`, omitting the square root
  over `k² - c₀²` required for `4 p k² μ² = -(k² - c₀²)`. Eq. (3.9) restores
  `√(k² - c₀²) / (2 k √p)` inside `tan(...)` and is exact as written; `Solutions.lean`
  formalizes Eq. (3.9) verbatim in `profile6` / `wave6`.

## Source & Attribution

- **Title**: *On the new wave behavior to the longitudinal wave quation in a magneto-electro-elastic circular rod*
- **Author(s)**: Onur Alp Ilhan, Hasan Bulut, Tukur A. Sulaiman, Haci Mehmet Baskonus
- **Copyright**: Copyright © 2017 Onur Alp Ilhan, Hasan Bulut, Tukur A. Sulaiman, Haci Mehmet Baskonus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1707.05686 (`arXiv:1707.05686v1`); arXiv nlin.SI (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations and proofs in this formalization are verified in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized**:
  - The fourth-order nonlinear dispersive longitudinal wave partial differential equation in a
    magneto-electro-elastic (MEE) circular rod (Section 1, Eq. (1.1)) and its travelling-wave
    reduction `u(x, t) = U(μ (x - k t))` to the second-order nonlinear ordinary differential
    equation (NODE) (Section 3, Eq. (3.1)).
  - The sine-Gordon expansion method (SGEM) reduction from `u_{xx} - u_{tt} = n² sin(u)` to
    `(ω')² = sin²(ω)` (Section 2, Eqs. (2.1)–(2.10)), hyperbolic secant/tangent
    calculus, and the complete equivalence between solving the MEE NODE with a degree-2 SGEM
    profile and vanishing of the five polynomial coefficient balance equations (Section 3,
    Eqs. (3.2)–(3.3)).
  - All six analytical travelling-wave solution families (`Case-1` through `Case-6`,
    Eqs. (3.4)–(3.9)), verified against both the travelling-wave NODE and the full
    fourth-order MEE longitudinal wave PDE (away from the tangent pole locus in Case 6), along
    with the real/imaginary part decompositions and periodicity properties noted in Section 4.
  - Concrete compiling counterexamples for typographical coefficient and sign discrepancies in
    the source preprint (see `## Formalization Notes`).
- **Outside formal scope**: The 3D/2D numerical simulation plots (`Figs. 1–7`) generated in
  Wolfram Mathematica 9 for specific parameter values.

## Module Map

- `Papers/arxiv_1707_05686.lean`: Root re-export module for `Papers.arxiv_1707_05686`.
- `Papers/arxiv_1707_05686/Equations.lean`: Coordinate partial derivatives (`partialX`, `partialT`,
  `partialXX`, `partialTT`, `partialTTXX`), the raw and `(c₀, p)`-normalized MEE longitudinal
  wave PDE residuals (`meeWaveResidualRaw`, `meeWaveResidual`, `meeWaveResidualReal`), the
  travelling-wave NODE residual (`meeNodeResidual`), and the fourth-order PDE-NODE bridge
  `isMeeWaveSolution_of_isMeeNodeSolution`.
- `Papers/arxiv_1707_05686/SineGordonMethod.lean`: Travelling-wave reduction and first integral of
  the sine-Gordon equation (`sineGordon_wave_reduction`, `sineGordon_first_integral`,
  `sineGordon_zero_energy_ode`), hyperbolic `sech`/`tanh` calculus, general and degree-2 SGEM
  ansätze (`sgemAnsatz`, `sgemTrigAnsatz`, `sgemDegreeTwo`, `sgemReducedProfile`), and the
  equivalence theorem `isMeeNodeSolution_sgemReducedProfile_iff`.
- `Papers/arxiv_1707_05686/Solutions.lean`: Definitions and NODE/PDE verification theorems for all
  six travelling-wave families (`wave1` through `wave6`), real-valued bright/dark soliton
  specializations (`wave4Real`, `wave5Real`), real/imaginary decompositions (`wave1_re`,
  `wave1_im`), and periodicity (`profile6_periodic`).
- `Papers/arxiv_1707_05686/ErrataExamples.lean`: Compiling counterexamples demonstrating the
  discrepancies documented in `## Formalization Notes`.
