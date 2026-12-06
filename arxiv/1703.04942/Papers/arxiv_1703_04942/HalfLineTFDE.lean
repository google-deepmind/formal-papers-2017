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

public import Papers.arxiv_1703_04942.HalfLineTFDE.GalerkinAndBenchmark
public import Papers.arxiv_1703_04942.HalfLineTFDE.SpacesAndForm
public import Papers.arxiv_1703_04942.HalfLineTFDE.ZeroExtension

/-!
# Half-Line Tempered Fractional Diffusion Equation Umbrella (`arXiv:1703.04942`, Section 4)

Re-exports the three formalization modules covering Section 4 (`L3243–L3437`) of Chen–Shen–Wang
(`arXiv:1703.04942v1`):

* `ZeroExtension`: unweighted half-line measure `laguerreWeight_zero_eq_restrict_Ioi`, isometric
  zero-extension `halfLineZeroExtLp`, Remark 4.1 (`\label{temperFDEhalf}`), half-line basis
  `halfLineBasis` / `halfLineBasisLp`, $W_\lambda^{\mu, 2}(\mathbb{R})$ membership and Fourier
  coincidence for `genLaguerreFunHalfZeroExtLp` when $\max(0, \mu - 1/2) < \nu$.
* `SpacesAndForm`: half-line Sobolev spaces $H^{\mu, \lambda}(\mathbb{R}^+)$
  (`halfLineTemperedHSubmodule`) and $H_0^{\mu, \lambda}(\mathbb{R}^+)$
  (`halfLineTemperedHZeroSubmodule`), bump witness `halfLineBumpTest`, finite-dimensional GLF
  subspace `halfLineBasisSubspace`, boundary vanishing at $0^+$ and $\infty$, Plancherel-accretive
  bilinear form `halfLineBilinearForm`, and weak formulation `HalfLineWeakSol`
  (`\label{weakformhalf}`, `\label{Apq}`).
* `GalerkinAndBenchmark`: semi-discrete spectral-Galerkin scheme `HalfLineGalerkinSol`
  (`\label{Galerkinscheme_half}`), SPD mass matrix `halfLineMassMatrix`, positive-symmetric-part
  stiffness matrix `halfLineStiffMatrix`, Galerkin–ODE equivalence (`\label{MatrixSystem}`), unique
  global Duhamel solution, $L^2$ energy dissipation, and benchmark §4.3(i) verification.
-/

@[expose] public section
