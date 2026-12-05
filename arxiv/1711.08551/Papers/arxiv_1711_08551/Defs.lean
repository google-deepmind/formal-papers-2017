module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Jen-Chih Yao, Ching-Feng
   Wen, "A note on approximate Karush-Kuhn-Tucker conditions in locally Lipschitz multiobjective
   optimization", arXiv:1711.08551v2, https://arxiv.org/abs/1711.08551v2, DOI:
   https://doi.org/10.1007/s11590-018-1261-y. Original paper copyright (c) 2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Order.Basic

/-!
# Core Definitions for Approximate KKT Conditions in Locally Lipschitz MOPs

Defines the constrained multiobjective optimization problem (`MOP`) and sequential/exact
optimality and constraint-qualification predicates from Tuyen–Yao–Wen (`arXiv:1711.08551v2`),
stated over a real normed space `H` using canonical `Multiobjective` and `VariationalAnalysis`
carriers.

## Main declarations

- `Papers.arxiv_1711_08551.Problem`: constrained multiobjective problem data `(f, g, h)`
  with locally Lipschitz components on `H`.
- `Papers.arxiv_1711_08551.Problem.feasibleSet`: the feasible set
  `{x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}`.
- `Papers.arxiv_1711_08551.Problem.IsWeakEfficient`,
  `Papers.arxiv_1711_08551.Problem.IsLocalWeakEfficient`: global and local weak efficient
  solutions via `Multiobjective.IsWeaklyEfficient` and `Multiobjective.IsLocallyWeaklyEfficient`.
- `Papers.arxiv_1711_08551.Problem.symSubdiff`: symmetrized subdifferential
  `∂ h_j(x) ∪ ∂(-h_j)(x)`.
- `Papers.arxiv_1711_08551.Problem.mVal`,
  `Papers.arxiv_1711_08551.Problem.mPrimeVal`: primal-dual stationarity residuals
  `\mathfrak{m}` and `\mathfrak{m}'`.
- `Papers.arxiv_1711_08551.Problem.IsAKKTSeq`, `Papers.arxiv_1711_08551.Problem.IsAKKT`,
  `Papers.arxiv_1711_08551.Problem.IsAKKTPrimeSeq`,
  `Papers.arxiv_1711_08551.Problem.IsAKKTPrime`.
- `Papers.arxiv_1711_08551.Problem.ConditionE1`,
  `Papers.arxiv_1711_08551.Problem.ConditionE2`,
  `Papers.arxiv_1711_08551.Problem.ConditionSGN`,
  `Papers.arxiv_1711_08551.Problem.ConditionSCZ`.
- `Papers.arxiv_1711_08551.Problem.IsKKT`, `Papers.arxiv_1711_08551.Problem.IsQNCQ`.
- `Papers.arxiv_1711_08551.Problem.signFlip`: sign-flipped equality-constraint problem
  `(f, g, ε · h)`.

## Source correspondence

- Problem `(MOP)` (`OPTL-D-17-00448_R2.tex:168-178`): `Problem`, `Problem.feasibleSet`.
- Definition 3.1 (`OPTL-D-17-00448_R2.tex:180-187`): `Problem.IsWeakEfficient`,
  `Problem.IsLocalWeakEfficient`.
- Definition 3.2 (`OPTL-D-17-00448_R2.tex:192-205`): `Problem.symSubdiff`, `Problem.mVal`,
  `Problem.IsAKKTSeq`, `Problem.IsAKKT`.
- Theorem 3.1 conditions `(E1)` and `(E2)` (`OPTL-D-17-00448_R2.tex:212-213`):
  `Problem.ConditionE1`, `Problem.ConditionE2`, and `Problem.signFlip`.
- Remark 3.1 (`OPTL-D-17-00448_R2.tex:317-337`): `Problem.mPrimeVal`,
  `Problem.IsAKKTPrimeSeq`, `Problem.IsAKKTPrime`.
- Definition 3.3 (`OPTL-D-17-00448_R2.tex:339-351`): `Problem.ConditionSGN`,
  `Problem.ConditionSCZ`.
- Definitions 3.4–3.5 (`OPTL-D-17-00448_R2.tex:403-420`): `Problem.IsKKT`,
  `Problem.IsQNCQ`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) and `Papers.arxiv_1711_08551.Errata` for statement
discrepancies in `OPTL-D-17-00448_R2.tex` (Proposition 2.1, Proposition 2.7, and the
per-constraint sign normalization in `(E1)` of Theorem 3.1 and Remark 3.1).
-/

@[expose] public section

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology

namespace Papers.arxiv_1711_08551

/-- A constrained multiobjective optimization problem `\min_{\mathbb{R}^p_+} f(x)` subject to
`g(x) ≤ 0`, `h(x) = 0` on a real normed space `H`, where all component functions `f_l`, `g_i`,
and `h_j` are locally Lipschitz on `H`. -/
@[ext]
structure Problem (H : Type*) [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (p m r : ℕ) where
  /-- Objective functions `f_1, ..., f_p : H → ℝ`. -/
  f : Fin p → H → ℝ
  /-- Inequality constraint functions `g_1, ..., g_m : H → ℝ`. -/
  g : Fin m → H → ℝ
  /-- Equality constraint functions `h_1, ..., h_r : H → ℝ`. -/
  h : Fin r → H → ℝ
  /-- Each objective `f_l` is locally Lipschitz on `H`. -/
  hf_lip : ∀ l, LocallyLipschitz (f l)
  /-- Each inequality constraint `g_i` is locally Lipschitz on `H`. -/
  hg_lip : ∀ i, LocallyLipschitz (g i)
  /-- Each equality constraint `h_j` is locally Lipschitz on `H`. -/
  hh_lip : ∀ j, LocallyLipschitz (h j)

namespace Problem

section Core

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H] {p m r : ℕ}

/-- The feasible set `\mathcal{F} = \{x \in H : g(x) \le 0,\, h(x) = 0\}`. -/
def feasibleSet (P : Problem H p m r) : Set H :=
  {x | (∀ i, P.g i x ≤ 0) ∧ (∀ j, P.h j x = 0)}

/-- Definitional equality for `Problem.feasibleSet`. -/
theorem feasibleSet_def (P : Problem H p m r) :
    P.feasibleSet = {x | (∀ i, P.g i x ≤ 0) ∧ (∀ j, P.h j x = 0)} := rfl

/-- Membership characterization for `Problem.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {P : Problem H p m r} {x : H} :
    x ∈ P.feasibleSet ↔ (∀ i, P.g i x ≤ 0) ∧ (∀ j, P.h j x = 0) := Iff.rfl

/-- `xBar` is a global weak efficient solution of `P` iff `xBar ∈ P.feasibleSet` and there is
no `x ∈ P.feasibleSet` with `f_l(x) < f_l(xBar)` for all `l`. -/
def IsWeakEfficient (P : Problem H p m r) (xBar : H) : Prop :=
  IsWeaklyEfficient P.feasibleSet (fun x l ↦ P.f l x) xBar

/-- Definitional equality for `Problem.IsWeakEfficient`. -/
theorem isWeakEfficient_def (P : Problem H p m r) (xBar : H) :
    P.IsWeakEfficient xBar = IsWeaklyEfficient P.feasibleSet (fun x l ↦ P.f l x) xBar := rfl

/-- Logical characterization of `Problem.IsWeakEfficient`. -/
@[simp, grind =]
theorem isWeakEfficient_iff {P : Problem H p m r} {xBar : H} :
    P.IsWeakEfficient xBar ↔
      xBar ∈ P.feasibleSet ∧ ∀ x ∈ P.feasibleSet, ∃ l, P.f l xBar ≤ P.f l x := by
  rw [isWeakEfficient_def, isWeaklyEfficient_iff_exists_not_lt]
  simp only [not_lt]

/-- `xBar` is a local weak efficient solution of `P` iff `xBar ∈ P.feasibleSet` and `xBar` is
weakly efficient on `P.feasibleSet ∩ U` for some neighborhood `U ∈ 𝓝 xBar`. -/
def IsLocalWeakEfficient (P : Problem H p m r) (xBar : H) : Prop :=
  IsLocallyWeaklyEfficient P.feasibleSet (fun x l ↦ P.f l x) xBar

/-- Definitional equality for `Problem.IsLocalWeakEfficient`. -/
theorem isLocalWeakEfficient_def (P : Problem H p m r) (xBar : H) :
    P.IsLocalWeakEfficient xBar =
      IsLocallyWeaklyEfficient P.feasibleSet (fun x l ↦ P.f l x) xBar := rfl

/-- Neighborhood characterization of `Problem.IsLocalWeakEfficient`. -/
@[simp, grind =]
theorem isLocalWeakEfficient_iff {P : Problem H p m r} {xBar : H} :
    P.IsLocalWeakEfficient xBar ↔
      xBar ∈ P.feasibleSet ∧
        ∃ U ∈ 𝓝 xBar, IsWeaklyEfficient (P.feasibleSet ∩ U) (fun x l ↦ P.f l x) xBar :=
  isLocallyWeaklyEfficient_iff

/-- Closed-ball characterization of `Problem.IsLocalWeakEfficient`. -/
theorem isLocalWeakEfficient_iff_exists_closedBall_pos {P : Problem H p m r} {xBar : H} :
    P.IsLocalWeakEfficient xBar ↔
      xBar ∈ P.feasibleSet ∧
        ∃ δ > (0 : ℝ),
          IsWeaklyEfficient (P.feasibleSet ∩ Metric.closedBall xBar δ)
            (fun x l ↦ P.f l x) xBar := by
  rw [isLocalWeakEfficient_def, isLocallyWeaklyEfficient_iff_exists_ball_pos]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨R, hR, hW⟩
    refine ⟨R / 2, half_pos hR, hW.of_subset ?_
      ⟨hW.mem.1, Metric.mem_closedBall_self (half_pos hR).le⟩⟩
    exact Set.inter_subset_inter_right _ (Metric.closedBall_subset_ball (half_lt_self hR))
  · rintro ⟨δ, hδ, hW⟩
    refine ⟨δ, hδ, hW.of_subset ?_ ⟨hW.mem.1, Metric.mem_ball_self hδ⟩⟩
    exact Set.inter_subset_inter_right _ Metric.ball_subset_closedBall

/-- Symmetrized limiting subdifferential `\partial h_j(x) \cup \partial(-h_j)(x)`. -/
def symSubdiff (P : Problem H p m r) (j : Fin r) (x : H) : Set (StrongDual ℝ H) :=
  mordukhovichSubdiffReal (P.h j) x ∪ mordukhovichSubdiffReal (-P.h j) x

/-- Definitional equality for `Problem.symSubdiff`. -/
theorem symSubdiff_def (P : Problem H p m r) (j : Fin r) (x : H) :
    P.symSubdiff j x =
      mordukhovichSubdiffReal (P.h j) x ∪ mordukhovichSubdiffReal (-P.h j) x := rfl

/-- Membership characterization for `Problem.symSubdiff`. -/
@[simp, grind =]
theorem mem_symSubdiff_iff {P : Problem H p m r} {j : Fin r} {x : H} {γ : StrongDual ℝ H} :
    γ ∈ P.symSubdiff j x ↔
      γ ∈ mordukhovichSubdiffReal (P.h j) x ∨ γ ∈ mordukhovichSubdiffReal (-P.h j) x := Iff.rfl

/-- Primal-dual AKKT stationarity residual `\mathfrak{m}(x; λ, μ, τ)` defined as the infimum of
`‖∑_l λ_l ξ_l + ∑_i μ_i η_i + ∑_j τ_j γ_j‖` over `ξ_l ∈ ∂ f_l(x)`, `η_i ∈ ∂ g_i(x)`, and
`γ_j ∈ ∂ h_j(x) ∪ ∂(-h_j)(x)`. -/
noncomputable def mVal (P : Problem H p m r) (x : H)
    (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ) : ℝ :=
  sInf {s : ℝ | ∃ (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H)
      (gamma : Fin r → StrongDual ℝ H),
    (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) x) ∧
    (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) x) ∧
    (∀ j, gamma j ∈ P.symSubdiff j x) ∧
    s = ‖(∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • gamma j)‖}

/-- Definitional equality for `Problem.mVal`. -/
theorem mVal_def (P : Problem H p m r) (x : H)
    (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ) :
    P.mVal x lam mu tau =
      sInf {s : ℝ | ∃ (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H)
          (gamma : Fin r → StrongDual ℝ H),
        (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) x) ∧
        (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) x) ∧
        (∀ j, gamma j ∈ P.symSubdiff j x) ∧
        s = ‖(∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • gamma j)‖} := rfl

/-- The residual `mVal` is always nonnegative. -/
theorem mVal_nonneg (P : Problem H p m r) (x : H)
    (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ) :
    0 ≤ P.mVal x lam mu tau :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, hs⟩ ↦ hs ▸ norm_nonneg _

/-- Any valid choice of subgradients upper-bounds `P.mVal`. -/
theorem mVal_le {P : Problem H p m r} {x : H}
    {lam : Fin p → ℝ} {mu : Fin m → ℝ} {tau : Fin r → ℝ}
    {xi : Fin p → StrongDual ℝ H} {eta : Fin m → StrongDual ℝ H}
    {gamma : Fin r → StrongDual ℝ H}
    (hxi : ∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) x)
    (heta : ∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) x)
    (hgamma : ∀ j, gamma j ∈ P.symSubdiff j x) :
    P.mVal x lam mu tau ≤
      ‖(∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • gamma j)‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, _, _, hs⟩ ↦ hs ▸ norm_nonneg _⟩
    ⟨xi, eta, gamma, hxi, heta, hgamma, rfl⟩

/-- Smooth-equality variant `\mathfrak{m}'(x; λ, μ, τ)` using Fréchet derivatives `fderiv ℝ (h_j) x`
in place of `∂ h_j(x) ∪ ∂(-h_j)(x)`. -/
noncomputable def mPrimeVal (P : Problem H p m r) (x : H)
    (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ) : ℝ :=
  sInf {s : ℝ | ∃ (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H),
    (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) x) ∧
    (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) x) ∧
    s = ‖(∑ l, lam l • xi l) + (∑ i, mu i • eta i) +
      (∑ j, tau j • fderiv ℝ (P.h j) x)‖}

/-- Definitional equality for `Problem.mPrimeVal`. -/
theorem mPrimeVal_def (P : Problem H p m r) (x : H)
    (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ) :
    P.mPrimeVal x lam mu tau =
      sInf {s : ℝ | ∃ (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H),
        (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) x) ∧
        (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) x) ∧
        s = ‖(∑ l, lam l • xi l) + (∑ i, mu i • eta i) +
          (∑ j, tau j • fderiv ℝ (P.h j) x)‖} := rfl

/-- The residual `mPrimeVal` is always nonnegative. -/
theorem mPrimeVal_nonneg (P : Problem H p m r) (x : H)
    (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ) :
    0 ≤ P.mPrimeVal x lam mu tau :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hs⟩ ↦ hs ▸ norm_nonneg _

/-- Any valid choice of subgradients `(xi, eta)` upper-bounds `P.mPrimeVal`. -/
theorem mPrimeVal_le {P : Problem H p m r} {x : H}
    {lam : Fin p → ℝ} {mu : Fin m → ℝ} {tau : Fin r → ℝ}
    {xi : Fin p → StrongDual ℝ H} {eta : Fin m → StrongDual ℝ H}
    (hxi : ∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) x)
    (heta : ∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) x) :
    P.mPrimeVal x lam mu tau ≤
      ‖(∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • fderiv ℝ (P.h j) x)‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, hs⟩ ↦ hs ▸ norm_nonneg _⟩
    ⟨xi, eta, hxi, heta, rfl⟩

/-- Explicit sequence form of AKKT (conditions (A0)–(A3) together with multiplier nonnegativity)
at `xBar` for sequences `x`, `lam`, `mu`, `tau`. -/
def IsAKKTSeq (P : Problem H p m r) (xBar : H) (x : ℕ → H)
    (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) : Prop :=
  (∀ k l, 0 ≤ lam k l) ∧
  (∀ k i, 0 ≤ mu k i) ∧
  Tendsto x atTop (𝓝 xBar) ∧
  Tendsto (fun k ↦ P.mVal (x k) (lam k) (mu k) (tau k)) atTop (𝓝 0) ∧
  (∀ k, (∑ l, lam k l) = 1) ∧
  (∀ i, P.g i xBar < 0 → ∀ᶠ k in atTop, mu k i = 0)

/-- Definitional equality for `Problem.IsAKKTSeq`. -/
theorem isAKKTSeq_def (P : Problem H p m r) (xBar : H) (x : ℕ → H)
    (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) :
    P.IsAKKTSeq xBar x lam mu tau =
      ((∀ k l, 0 ≤ lam k l) ∧
       (∀ k i, 0 ≤ mu k i) ∧
       Tendsto x atTop (𝓝 xBar) ∧
       Tendsto (fun k ↦ P.mVal (x k) (lam k) (mu k) (tau k)) atTop (𝓝 0) ∧
       (∀ k, (∑ l, lam k l) = 1) ∧
       (∀ i, P.g i xBar < 0 → ∀ᶠ k in atTop, mu k i = 0)) := rfl

/-- Logical characterization of `Problem.IsAKKTSeq`. -/
@[simp, grind =]
theorem isAKKTSeq_iff {P : Problem H p m r} {xBar : H} {x : ℕ → H}
    {lam : ℕ → Fin p → ℝ} {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ} :
    P.IsAKKTSeq xBar x lam mu tau ↔
      (∀ k l, 0 ≤ lam k l) ∧
      (∀ k i, 0 ≤ mu k i) ∧
      Tendsto x atTop (𝓝 xBar) ∧
      Tendsto (fun k ↦ P.mVal (x k) (lam k) (mu k) (tau k)) atTop (𝓝 0) ∧
      (∀ k, (∑ l, lam k l) = 1) ∧
      (∀ i, P.g i xBar < 0 → ∀ᶠ k in atTop, mu k i = 0) := Iff.rfl

/-- `P` satisfies the approximate Karush–Kuhn–Tucker condition (AKKT) at `xBar` iff
`xBar ∈ P.feasibleSet` and there exist sequences satisfying `IsAKKTSeq`. -/
def IsAKKT (P : Problem H p m r) (xBar : H) : Prop :=
  xBar ∈ P.feasibleSet ∧
    ∃ (x : ℕ → H) (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
      P.IsAKKTSeq xBar x lam mu tau

/-- Definitional equality for `Problem.IsAKKT`. -/
theorem isAKKT_def (P : Problem H p m r) (xBar : H) :
    P.IsAKKT xBar =
      (xBar ∈ P.feasibleSet ∧
        ∃ (x : ℕ → H) (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
          P.IsAKKTSeq xBar x lam mu tau) := rfl

/-- Logical characterization of `Problem.IsAKKT`. -/
@[simp, grind =]
theorem isAKKT_iff {P : Problem H p m r} {xBar : H} :
    P.IsAKKT xBar ↔
      xBar ∈ P.feasibleSet ∧
        ∃ (x : ℕ → H) (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
          P.IsAKKTSeq xBar x lam mu tau := Iff.rfl

/-- Explicit sequence form of AKKT' (using `mPrimeVal` in place of `mVal`). -/
def IsAKKTPrimeSeq (P : Problem H p m r) (xBar : H) (x : ℕ → H)
    (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) : Prop :=
  (∀ k l, 0 ≤ lam k l) ∧
  (∀ k i, 0 ≤ mu k i) ∧
  Tendsto x atTop (𝓝 xBar) ∧
  Tendsto (fun k ↦ P.mPrimeVal (x k) (lam k) (mu k) (tau k)) atTop (𝓝 0) ∧
  (∀ k, (∑ l, lam k l) = 1) ∧
  (∀ i, P.g i xBar < 0 → ∀ᶠ k in atTop, mu k i = 0)

/-- Definitional equality for `Problem.IsAKKTPrimeSeq`. -/
theorem isAKKTPrimeSeq_def (P : Problem H p m r) (xBar : H) (x : ℕ → H)
    (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) :
    P.IsAKKTPrimeSeq xBar x lam mu tau =
      ((∀ k l, 0 ≤ lam k l) ∧
       (∀ k i, 0 ≤ mu k i) ∧
       Tendsto x atTop (𝓝 xBar) ∧
       Tendsto (fun k ↦ P.mPrimeVal (x k) (lam k) (mu k) (tau k)) atTop (𝓝 0) ∧
       (∀ k, (∑ l, lam k l) = 1) ∧
       (∀ i, P.g i xBar < 0 → ∀ᶠ k in atTop, mu k i = 0)) := rfl

/-- Logical characterization of `Problem.IsAKKTPrimeSeq`. -/
@[simp, grind =]
theorem isAKKTPrimeSeq_iff {P : Problem H p m r} {xBar : H} {x : ℕ → H}
    {lam : ℕ → Fin p → ℝ} {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ} :
    P.IsAKKTPrimeSeq xBar x lam mu tau ↔
      (∀ k l, 0 ≤ lam k l) ∧
      (∀ k i, 0 ≤ mu k i) ∧
      Tendsto x atTop (𝓝 xBar) ∧
      Tendsto (fun k ↦ P.mPrimeVal (x k) (lam k) (mu k) (tau k)) atTop (𝓝 0) ∧
      (∀ k, (∑ l, lam k l) = 1) ∧
      (∀ i, P.g i xBar < 0 → ∀ᶠ k in atTop, mu k i = 0) := Iff.rfl

/-- `P` satisfies `AKKT'` at `xBar` iff `xBar ∈ P.feasibleSet` and there exist sequences
satisfying `IsAKKTPrimeSeq`. -/
def IsAKKTPrime (P : Problem H p m r) (xBar : H) : Prop :=
  xBar ∈ P.feasibleSet ∧
    ∃ (x : ℕ → H) (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
      P.IsAKKTPrimeSeq xBar x lam mu tau

/-- Definitional equality for `Problem.IsAKKTPrime`. -/
theorem isAKKTPrime_def (P : Problem H p m r) (xBar : H) :
    P.IsAKKTPrime xBar =
      (xBar ∈ P.feasibleSet ∧
        ∃ (x : ℕ → H) (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
          P.IsAKKTPrimeSeq xBar x lam mu tau) := rfl

/-- Logical characterization of `Problem.IsAKKTPrime`. -/
@[simp, grind =]
theorem isAKKTPrime_iff {P : Problem H p m r} {xBar : H} :
    P.IsAKKTPrime xBar ↔
      xBar ∈ P.feasibleSet ∧
        ∃ (x : ℕ → H) (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
          P.IsAKKTPrimeSeq xBar x lam mu tau := Iff.rfl

/-- Condition `(E1)` for sequences `(x, mu, tau)`: there exist positive sequences `b, c : ℕ → ℝ`
such that `mu k i = b k * max (g_i (x k)) 0` and `tau k j = c k * h_j (x k) ≥ 0`. -/
def ConditionE1 (P : Problem H p m r) (x : ℕ → H)
    (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) : Prop :=
  ∃ b c : ℕ → ℝ, (∀ k, 0 < b k) ∧ (∀ k, 0 < c k) ∧
    (∀ k i, mu k i = b k * max (P.g i (x k)) 0 ∧ 0 ≤ mu k i) ∧
    (∀ k j, tau k j = c k * P.h j (x k) ∧ 0 ≤ tau k j)

/-- Definitional equality for `Problem.ConditionE1`. -/
theorem conditionE1_def (P : Problem H p m r) (x : ℕ → H)
    (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) :
    P.ConditionE1 x mu tau =
      (∃ b c : ℕ → ℝ, (∀ k, 0 < b k) ∧ (∀ k, 0 < c k) ∧
        (∀ k i, mu k i = b k * max (P.g i (x k)) 0 ∧ 0 ≤ mu k i) ∧
        (∀ k j, tau k j = c k * P.h j (x k) ∧ 0 ≤ tau k j)) := rfl

/-- Logical characterization of `Problem.ConditionE1`. -/
@[simp, grind =]
theorem conditionE1_iff {P : Problem H p m r} {x : ℕ → H}
    {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ} :
    P.ConditionE1 x mu tau ↔
      ∃ b c : ℕ → ℝ, (∀ k, 0 < b k) ∧ (∀ k, 0 < c k) ∧
        (∀ k i, mu k i = b k * max (P.g i (x k)) 0 ∧ 0 ≤ mu k i) ∧
        (∀ k j, tau k j = c k * P.h j (x k) ∧ 0 ≤ tau k j) := Iff.rfl

/-- Condition `(E2)` for sequences `(x, mu, tau)` at `xBar`:
`f_l(x_k) - f_l(xBar) + (1/2) * (∑_i μ_i^k g_i(x_k) + ∑_j τ_j^k h_j(x_k)) ≤ 0` for all `k, l`. -/
def ConditionE2 (P : Problem H p m r) (xBar : H) (x : ℕ → H)
    (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) : Prop :=
  ∀ k l, P.f l (x k) - P.f l xBar +
    (1 / 2 : ℝ) * ((∑ i, mu k i * P.g i (x k)) + (∑ j, tau k j * P.h j (x k))) ≤ 0

/-- Definitional equality for `Problem.ConditionE2`. -/
theorem conditionE2_def (P : Problem H p m r) (xBar : H) (x : ℕ → H)
    (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) :
    P.ConditionE2 xBar x mu tau =
      (∀ k l, P.f l (x k) - P.f l xBar +
        (1 / 2 : ℝ) * ((∑ i, mu k i * P.g i (x k)) + (∑ j, tau k j * P.h j (x k))) ≤ 0) :=
  rfl

/-- Logical characterization of `Problem.ConditionE2`. -/
@[simp, grind =]
theorem conditionE2_iff {P : Problem H p m r} {xBar : H} {x : ℕ → H}
    {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ} :
    P.ConditionE2 xBar x mu tau ↔
      ∀ k l, P.f l (x k) - P.f l xBar +
        (1 / 2 : ℝ) * ((∑ i, mu k i * P.g i (x k)) + (∑ j, tau k j * P.h j (x k))) ≤ 0 :=
  Iff.rfl

/-- Sign condition `(SGN)`: `μ_i^k g_i(x_k) ≥ 0` and `τ_j^k h_j(x_k) ≥ 0` for all `k, i, j`. -/
def ConditionSGN (P : Problem H p m r) (x : ℕ → H)
    (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) : Prop :=
  ∀ k, (∀ i, 0 ≤ mu k i * P.g i (x k)) ∧ (∀ j, 0 ≤ tau k j * P.h j (x k))

/-- Definitional equality for `Problem.ConditionSGN`. -/
theorem conditionSGN_def (P : Problem H p m r) (x : ℕ → H)
    (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) :
    P.ConditionSGN x mu tau =
      (∀ k, (∀ i, 0 ≤ mu k i * P.g i (x k)) ∧ (∀ j, 0 ≤ tau k j * P.h j (x k))) := rfl

/-- Logical characterization of `Problem.ConditionSGN`. -/
@[simp, grind =]
theorem conditionSGN_iff {P : Problem H p m r} {x : ℕ → H}
    {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ} :
    P.ConditionSGN x mu tau ↔
      ∀ k, (∀ i, 0 ≤ mu k i * P.g i (x k)) ∧ (∀ j, 0 ≤ tau k j * P.h j (x k)) := Iff.rfl

/-- Sum converging to zero condition `(SCZ)`:
`∑_i μ_i^k g_i(x_k) + ∑_j τ_j^k h_j(x_k) → 0` as `k → ∞`. -/
def ConditionSCZ (P : Problem H p m r) (x : ℕ → H)
    (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) : Prop :=
  Tendsto (fun k ↦ (∑ i, mu k i * P.g i (x k)) + (∑ j, tau k j * P.h j (x k))) atTop (𝓝 0)

/-- Definitional equality for `Problem.ConditionSCZ`. -/
theorem conditionSCZ_def (P : Problem H p m r) (x : ℕ → H)
    (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ) :
    P.ConditionSCZ x mu tau =
      Tendsto (fun k ↦ (∑ i, mu k i * P.g i (x k)) + (∑ j, tau k j * P.h j (x k)))
        atTop (𝓝 0) := rfl

/-- Logical characterization of `Problem.ConditionSCZ`. -/
@[simp, grind =]
theorem conditionSCZ_iff {P : Problem H p m r} {x : ℕ → H}
    {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ} :
    P.ConditionSCZ x mu tau ↔
      Tendsto (fun k ↦ (∑ i, mu k i * P.g i (x k)) + (∑ j, tau k j * P.h j (x k)))
        atTop (𝓝 0) := Iff.rfl

/-- Karush–Kuhn–Tucker optimality condition at `xBar`: `xBar ∈ P.feasibleSet` and there exist
multipliers `(λ, μ, τ)` with `λ ≥ 0`, `λ ≠ 0`, `μ ≥ 0`, complementarity `μ_i g_i(xBar) = 0`, and
`0 ∈ ∑_l λ_l ∂ f_l(xBar) + ∑_i μ_i ∂ g_i(xBar) + ∑_j τ_j [∂ h_j(xBar) ∪ ∂(-h_j)(xBar)]`. -/
def IsKKT (P : Problem H p m r) (xBar : H) : Prop :=
  xBar ∈ P.feasibleSet ∧
    ∃ (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ)
      (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H)
      (gamma : Fin r → StrongDual ℝ H),
      (∀ l, 0 ≤ lam l) ∧ (∃ l, 0 < lam l) ∧ (∀ i, 0 ≤ mu i) ∧
      (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) xBar) ∧
      (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) xBar) ∧
      (∀ j, gamma j ∈ P.symSubdiff j xBar) ∧
      (∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • gamma j) = 0 ∧
      (∀ i, mu i * P.g i xBar = 0)

/-- Definitional equality for `Problem.IsKKT`. -/
theorem isKKT_def (P : Problem H p m r) (xBar : H) :
    P.IsKKT xBar =
      (xBar ∈ P.feasibleSet ∧
        ∃ (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ)
          (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H)
          (gamma : Fin r → StrongDual ℝ H),
          (∀ l, 0 ≤ lam l) ∧ (∃ l, 0 < lam l) ∧ (∀ i, 0 ≤ mu i) ∧
          (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) xBar) ∧
          (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) xBar) ∧
          (∀ j, gamma j ∈ P.symSubdiff j xBar) ∧
          (∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • gamma j) = 0 ∧
          (∀ i, mu i * P.g i xBar = 0)) := rfl

/-- Logical characterization of `Problem.IsKKT`. -/
@[simp, grind =]
theorem isKKT_iff {P : Problem H p m r} {xBar : H} :
    P.IsKKT xBar ↔
      xBar ∈ P.feasibleSet ∧
        ∃ (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ)
          (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H)
          (gamma : Fin r → StrongDual ℝ H),
          (∀ l, 0 ≤ lam l) ∧ (∃ l, 0 < lam l) ∧ (∀ i, 0 ≤ mu i) ∧
          (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) xBar) ∧
          (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) xBar) ∧
          (∀ j, gamma j ∈ P.symSubdiff j xBar) ∧
          (∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • gamma j) = 0 ∧
          (∀ i, mu i * P.g i xBar = 0) := Iff.rfl

/-- Quasi-normality constraint qualification (`QNCQ`) at `xBar`: `xBar ∈ P.feasibleSet` and there is
no `(μ, τ) ∈ ℝ^m_+ × ℝ^r` with `(μ, τ) ≠ 0`, `0 ∈ ∑_i μ_i ∂ g_i(xBar) + ∑_j τ_j [∂ h_j(xBar) ∪
∂(-h_j)(xBar)]`, and arbitrarily close points `x` violating every `g_i` (`μ_i > 0`) and having
`τ_j h_j(x) > 0` (`τ_j ≠ 0`). -/
def IsQNCQ (P : Problem H p m r) (xBar : H) : Prop :=
  xBar ∈ P.feasibleSet ∧
    ¬ ∃ (mu : Fin m → ℝ) (tau : Fin r → ℝ)
        (eta : Fin m → StrongDual ℝ H) (gamma : Fin r → StrongDual ℝ H),
        (∀ i, 0 ≤ mu i) ∧
        ((∃ i, mu i ≠ 0) ∨ (∃ j, tau j ≠ 0)) ∧
        (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) xBar) ∧
        (∀ j, gamma j ∈ P.symSubdiff j xBar) ∧
        (∑ i, mu i • eta i) + (∑ j, tau j • gamma j) = 0 ∧
        ∀ U ∈ 𝓝 xBar, ∃ x ∈ U,
          (∀ i, 0 < mu i → 0 < P.g i x) ∧ (∀ j, tau j ≠ 0 → 0 < tau j * P.h j x)

/-- Definitional equality for `Problem.IsQNCQ`. -/
theorem isQNCQ_def (P : Problem H p m r) (xBar : H) :
    P.IsQNCQ xBar =
      (xBar ∈ P.feasibleSet ∧
        ¬ ∃ (mu : Fin m → ℝ) (tau : Fin r → ℝ)
            (eta : Fin m → StrongDual ℝ H) (gamma : Fin r → StrongDual ℝ H),
            (∀ i, 0 ≤ mu i) ∧
            ((∃ i, mu i ≠ 0) ∨ (∃ j, tau j ≠ 0)) ∧
            (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) xBar) ∧
            (∀ j, gamma j ∈ P.symSubdiff j xBar) ∧
            (∑ i, mu i • eta i) + (∑ j, tau j • gamma j) = 0 ∧
            ∀ U ∈ 𝓝 xBar, ∃ x ∈ U,
              (∀ i, 0 < mu i → 0 < P.g i x) ∧ (∀ j, tau j ≠ 0 → 0 < tau j * P.h j x)) := rfl

/-- Logical characterization of `Problem.IsQNCQ`. -/
theorem isQNCQ_iff {P : Problem H p m r} {xBar : H} :
    P.IsQNCQ xBar ↔
      xBar ∈ P.feasibleSet ∧
        ¬ ∃ (mu : Fin m → ℝ) (tau : Fin r → ℝ)
            (eta : Fin m → StrongDual ℝ H) (gamma : Fin r → StrongDual ℝ H),
            (∀ i, 0 ≤ mu i) ∧
            ((∃ i, mu i ≠ 0) ∨ (∃ j, tau j ≠ 0)) ∧
            (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) xBar) ∧
            (∀ j, gamma j ∈ P.symSubdiff j xBar) ∧
            (∑ i, mu i • eta i) + (∑ j, tau j • gamma j) = 0 ∧
            ∀ U ∈ 𝓝 xBar, ∃ x ∈ U,
              (∀ i, 0 < mu i → 0 < P.g i x) ∧ (∀ j, tau j ≠ 0 → 0 < tau j * P.h j x) :=
  Iff.rfl

/-- Sign-flipped problem replacing each equality constraint `h_j` by `x ↦ eps j * h_j(x)` for a
sign vector `eps : Fin r → ℝ` (`eps j = 1 ∨ eps j = -1`). -/
def signFlip (P : Problem H p m r) (eps : Fin r → ℝ) : Problem H p m r where
  f := P.f
  g := P.g
  h := fun j x ↦ eps j * P.h j x
  hf_lip := P.hf_lip
  hg_lip := P.hg_lip
  hh_lip := fun j ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro x
    obtain ⟨K, hK, U, hU, hLip⟩ :=
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp (P.hh_lip j)) x
    refine ⟨|eps j| * K, mul_nonneg (abs_nonneg _) hK, U, hU, fun y hy z hz ↦ ?_⟩
    calc
      |eps j * P.h j y - eps j * P.h j z|
          = |eps j| * |P.h j y - P.h j z| := by rw [← mul_sub, abs_mul]
      _ ≤ |eps j| * (K * ‖y - z‖) := mul_le_mul_of_nonneg_left (hLip y hy z hz) (abs_nonneg _)
      _ = (|eps j| * K) * ‖y - z‖ := by ring

@[simp]
theorem signFlip_f (P : Problem H p m r) (eps : Fin r → ℝ) :
    (P.signFlip eps).f = P.f := rfl

@[simp]
theorem signFlip_g (P : Problem H p m r) (eps : Fin r → ℝ) :
    (P.signFlip eps).g = P.g := rfl

@[simp]
theorem signFlip_h (P : Problem H p m r) (eps : Fin r → ℝ) (j : Fin r) (x : H) :
    (P.signFlip eps).h j x = eps j * P.h j x := rfl

/-- Replacing each `h_j` by `ε_j h_j` with `ε_j ∈ {-1, 1}` preserves the feasible set. -/
@[simp]
theorem feasibleSet_signFlip {P : Problem H p m r} {eps : Fin r → ℝ}
    (heps : ∀ j, eps j = 1 ∨ eps j = -1) :
    (P.signFlip eps).feasibleSet = P.feasibleSet := by
  ext x
  simp only [mem_feasibleSet_iff, signFlip_g, signFlip_h, and_congr_right_iff]
  intro _
  refine forall_congr' fun j ↦ ?_
  rcases heps j with hj | hj <;> simp [hj]

/-- Replacing each `h_j` by `ε_j h_j` with `ε_j ∈ {-1, 1}` preserves `symSubdiff`. -/
@[simp]
theorem symSubdiff_signFlip {P : Problem H p m r} {eps : Fin r → ℝ}
    (heps : ∀ j, eps j = 1 ∨ eps j = -1) (j : Fin r) (x : H) :
    (P.signFlip eps).symSubdiff j x = P.symSubdiff j x := by
  simp only [symSubdiff_def]
  rcases heps j with hj | hj
  · have h1 : (P.signFlip eps).h j = P.h j := by ext z; simp [hj]
    rw [h1]
  · have h1 : (P.signFlip eps).h j = -P.h j := by ext z; simp [hj]
    rw [h1, neg_neg, Set.union_comm]

/-- Replacing each `h_j` by `ε_j h_j` with `ε_j ∈ {-1, 1}` preserves `mVal`. -/
@[simp]
theorem mVal_signFlip {P : Problem H p m r} {eps : Fin r → ℝ}
    (heps : ∀ j, eps j = 1 ∨ eps j = -1) (x : H)
    (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ) :
    (P.signFlip eps).mVal x lam mu tau = P.mVal x lam mu tau := by
  simp only [mVal_def, signFlip_f, signFlip_g, symSubdiff_signFlip heps]

/-- Replacing each `h_j` by `ε_j h_j` with `ε_j ∈ {-1, 1}` preserves `IsWeakEfficient`. -/
theorem isWeakEfficient_signFlip {P : Problem H p m r} {eps : Fin r → ℝ}
    (heps : ∀ j, eps j = 1 ∨ eps j = -1) {xBar : H} :
    (P.signFlip eps).IsWeakEfficient xBar ↔ P.IsWeakEfficient xBar := by
  simp [isWeakEfficient_iff, feasibleSet_signFlip heps]

/-- Replacing each `h_j` by `ε_j h_j` with `ε_j ∈ {-1, 1}` preserves `IsLocalWeakEfficient`. -/
theorem isLocalWeakEfficient_signFlip {P : Problem H p m r} {eps : Fin r → ℝ}
    (heps : ∀ j, eps j = 1 ∨ eps j = -1) {xBar : H} :
    (P.signFlip eps).IsLocalWeakEfficient xBar ↔ P.IsLocalWeakEfficient xBar := by
  simp only [isLocalWeakEfficient_iff, feasibleSet_signFlip heps, signFlip_f]

/-- Replacing each `h_j` by `ε_j h_j` with `ε_j ∈ {-1, 1}` preserves `IsAKKT`. -/
theorem isAKKT_signFlip {P : Problem H p m r} {eps : Fin r → ℝ}
    (heps : ∀ j, eps j = 1 ∨ eps j = -1) {xBar : H} :
    (P.signFlip eps).IsAKKT xBar ↔ P.IsAKKT xBar := by
  simp [isAKKT_iff, feasibleSet_signFlip heps, mVal_signFlip heps]

/-- Replacing each `h_j` by `ε_j h_j` with `ε_j ∈ {-1, 1}` preserves `IsKKT`. -/
theorem isKKT_signFlip {P : Problem H p m r} {eps : Fin r → ℝ}
    (heps : ∀ j, eps j = 1 ∨ eps j = -1) {xBar : H} :
    (P.signFlip eps).IsKKT xBar ↔ P.IsKKT xBar := by
  simp [isKKT_iff, feasibleSet_signFlip heps, symSubdiff_signFlip heps]

end Core

end Problem

end Papers.arxiv_1711_08551
