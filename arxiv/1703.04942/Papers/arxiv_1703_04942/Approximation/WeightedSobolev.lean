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

public import Papers.arxiv_1703_04942.Approximation.WeightedSobolevDefs
public import Papers.arxiv_1703_04942.Approximation.WeightedSobolevLeft
public import Papers.arxiv_1703_04942.Approximation.WeightedSobolevLeftCoeff
public import Papers.arxiv_1703_04942.Approximation.WeightedSobolevRight

/-!
# Weighted Sobolev Spaces and GLF Approximation (`arXiv:1703.04942`, §3.2)

Re-exports the four formalization modules covering Section 3.2 (`L1321–L1513`) of Chen–Shen–Wang
(`arXiv:1703.04942v1`):

* `WeightedSobolevDefs`: Robbins–Stirling formula (`\label{stirlingfor}`), Gamma-ratio bounds,
  weighted Sobolev spaces $A_{\nu,\lambda}^m(\mathbb{R}^+)$ (`\label{Soblev Sp1}`) and
  $B_{\nu,\lambda}^r(\mathbb{R}^+)$ (`\label{Soblev Sp2}`), GLF projections `glfProjNegFun` /
  `glfProjPosFun`, and local-smoothness predicates `LocallyTemperedSmoothLeft` /
  `LocallyTemperedSmoothRight`.
* `WeightedSobolevLeftCoeff`: termwise left-sided differentiation, unconditional verification of
  `LocallyTemperedSmoothLeft` on finite GLF subspaces, and direct IBP/Fubini derivation of
  `glfCoeff_temperedDerivLeft_eq`.
* `WeightedSobolevLeft`: automatic origin vanishing for $0 < \nu < 1$, exact and asymptotic
  left-sided approximation theorems (`\label{ThmAppI}`, `\label{Thm31}`, `\label{Thm32}`), and
  non-vacuity witness `witness_thm_app_I`.
* `WeightedSobolevRight`: direct IBP/Fubini derivation of `glfCoeff_temperedDerivRightInf_eq`, exact
  and asymptotic right-sided approximation theorems (`\label{ThmAppII}`, `\label{Thm21}`), and
  non-vacuity witness `witness_thm_app_II`.
-/

@[expose] public section
