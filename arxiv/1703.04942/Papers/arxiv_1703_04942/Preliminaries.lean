module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Chen, Jie Shen, Li-Lian Wang,
   "Laguerre Functions and Their Applications to Tempered Fractional Differential Equations on
   Infinite Intervals", arXiv:1703.04942 (v1), https://arxiv.org/abs/1703.04942. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_04942.Preliminaries.ClassicalAndTempered
public import Papers.arxiv_1703_04942.Preliminaries.SchwartzTempered
public import Papers.arxiv_1703_04942.Preliminaries.SpecialFunctions
public import Papers.arxiv_1703_04942.Preliminaries.TemperedSobolev

/-!
# Preliminaries Umbrella (`arXiv:1703.04942`, Section 2 and Appendix A)

Re-exports the four formalization modules covering Section 2 and Appendix A of Chen–Shen–Wang
(`arXiv:1703.04942`):

* `ClassicalAndTempered`: classical Riemann–Liouville / Caputo calculus (`Section 2.1`), whole-line
  tempered fractional integrals, angular Fourier transform, Parseval identity, and $L^1$ multiplier
  identities (`Section 2.2`).
* `TemperedSobolev`: tempered fractional Sobolev spaces $W_\lambda^{\mu, 2}(\mathbb{R})$, bounded
  $L^2$ tempered integral operators, $L^2$ tempered fractional derivatives, Plancherel norm
  identities, composition/inversion laws, and $L^2$ reflection duality (`Section 2.2`).
* `SchwartzTempered`: differential operators $(D + \lambda)$ and $(\lambda - D)$ on `𝓢(ℝ, ℂ)`,
  density embedding `𝓢(ℝ, ℂ) ⊂ W_λ^{μ, 2}(ℝ)`, parametric differentiation, and a.e. Weyl
  coincidences (Proposition 2.1, Eqs. `(2.24)–(2.25)`).
* `SpecialFunctions`: Pochhammer symbols, generalized Laguerre polynomial identities
  (`Section 2.3`), fractional calculus of Laguerre polynomials (Lemma 2.2, `Appendix A`),
  Gautschi Gamma ratio asymptotics, and concrete non-vacuity witnesses.
-/

@[expose] public section
