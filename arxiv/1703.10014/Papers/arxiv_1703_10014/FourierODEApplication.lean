module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: E. Athanasiadou and C. Papachristodoulos,
"Remarks and improvement regarding the theorem of continuous dependence of solutions of F.D.E.,
using some new results for continuous convergences", arXiv:1703.10014 (arXiv:1703.10014v1),
https://arxiv.org/abs/1703.10014v1. Original paper copyright (c) 2017 E. Athanasiadou and
C. Papachristodoulos, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.Summability.DirichletJordan
public import Papers.arxiv_1703_10014.ContinuousDependence

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Trigonometric Fourier Continuous Convergence and Scalar ODE Approximation

Continuous convergence of real `2π`-periodic trigonometric Fourier partial sums under continuity
and bounded Jordan variation, global noncontinuable solution existence for periodic autonomous
scalar ODEs, and uniform approximation of autonomous periodic bounded-variation scalar
initial-value problems via trigonometric Fourier partial sums.

## Main declarations

* `Papers.arxiv_1703_10014.realFourierPartialSum_two_pi_eq`
* `Papers.arxiv_1703_10014.tendstoContinuously_trigFourierPartialSum_of_boundedVariationOn`
* `Papers.arxiv_1703_10014.autonomousScalarField`,
  `Papers.arxiv_1703_10014.autonomousScalarField_def`,
  `Papers.arxiv_1703_10014.autonomousScalarField_apply`
* `Papers.arxiv_1703_10014.scalarInitHistory`, `Papers.arxiv_1703_10014.scalarInitHistory_def`,
  `Papers.arxiv_1703_10014.scalarInitHistory_apply`
* `Papers.arxiv_1703_10014.isCaratheodoryOn_autonomousScalarField`
* `Papers.arxiv_1703_10014.horizon_eq_top_of_periodic_autonomousScalarField`
* `Papers.arxiv_1703_10014.exists_isNoncontinuableFDESolIco_autonomousScalarField_periodic`
* `Papers.arxiv_1703_10014.fourier_partial_sum_ode_approximation`
* `Papers.arxiv_1703_10014.fourier_partial_sum_scalar_ode_approximation`

## Source correspondence

* `main.tex` (`arXiv:1703.10014v1`):
  - Applications 3.9 (lines 453–479).

## Formalization Notes

* Applications 3.9 (lines 453–479): continuity, $2\pi$-periodicity, and bounded variation on
  $[0, 2\pi]$ ensure uniform and continuous convergence $S_n f \to f$ and global existence on
  $[0, \infty)$, but do not by themselves imply uniqueness of the limit initial-value problem
  $\dot{x}(t) = f(x(t))$, $x(0) = c$ (see
  `Papers.arxiv_1703_10014.peanoPeriodicBV_counterexample`), which is
  included explicitly when invoking continuous dependence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_1703_10014

/-- Explicit `2π`-periodic Euler–Fourier formula for `FourierSeries.realFourierPartialSum`:
`S_n f (x) = a_0 / 2 + ∑ k ∈ Icc 1 n, (a_k cos(k x) + b_k sin(k x))` with
`a_k = (1 / π) ∫_0^{2π} f(t) cos(k t) dt` and `b_k = (1 / π) ∫_0^{2π} f(t) sin(k t) dt`. -/
theorem realFourierPartialSum_two_pi_eq (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    FourierSeries.realFourierPartialSum (2 * Real.pi) f n x =
      ((1 / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi), f t) / 2 +
        ∑ k ∈ Finset.Icc 1 n,
          (((1 / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos ((k : ℝ) * t)) *
              Real.cos ((k : ℝ) * x) +
            ((1 / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin ((k : ℝ) * t)) *
              Real.sin ((k : ℝ) * x)) := by
  have hfreq : ∀ k : ℕ, FourierSeries.fourierFreq (2 * Real.pi) k = (k : ℝ) := fun k ↦ by
    rw [FourierSeries.fourierFreq_def, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have hscale : (2 : ℝ) / (2 * Real.pi) = 1 / Real.pi := by
    field_simp [Real.pi_ne_zero]
  rw [FourierSeries.realFourierPartialSum_def]
  congr 1
  · rw [FourierSeries.realFourierCosCoeff_def, hfreq 0, hscale]
    simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [FourierSeries.realFourierCosCoeff_def, FourierSeries.realFourierSinCoeff_def,
      hfreq k, hscale]

/-- **Continuous convergence of trigonometric Fourier partial sums**: if `f : ℝ → ℝ` is
continuous, `2π`-periodic, and of bounded Jordan variation on `[0, 2π]`, then its real
trigonometric Fourier partial sums `FourierSeries.realFourierPartialSum (2 * Real.pi) f n`
converge continuously on `ℝ` to `f`. -/
theorem tendstoContinuously_trigFourierPartialSum_of_boundedVariationOn {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) :
    TendstoContinuously (fun n ↦ FourierSeries.realFourierPartialSum (2 * Real.pi) f n) f :=
  tendstoContinuously_of_tendstoUniformly
    (FourierSeries.tendstoUniformly_realFourierPartialSum_of_boundedVariationOn
      Real.two_pi_pos hf_cont hf_per hbv)
    fun n ↦ FourierSeries.continuous_realFourierPartialSum (2 * Real.pi) f n

/-- Lift of a scalar autonomous right-hand side `g : ℝ → ℝ` to the `N = 1`, `r = 0` FDE phase
space `ℝ × C([0, 0], ℝ) → ℝ¹` via evaluation at `θ = 0`. -/
def autonomousScalarField (g : ℝ → ℝ) :
    ℝ × HistorySpace (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 1) :=
  fun p ↦ EuclideanSpace.equiv (Fin 1) ℝ |>.symm fun _ ↦ g (p.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.autonomousScalarField`. -/
theorem autonomousScalarField_def (g : ℝ → ℝ) :
    autonomousScalarField g =
      fun p : ℝ × HistorySpace (0 : ℝ) 1 ↦
        EuclideanSpace.equiv (Fin 1) ℝ |>.symm fun _ ↦ g (p.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0) := by
  rfl

@[simp, grind =]
theorem autonomousScalarField_apply (g : ℝ → ℝ)
    (p : ℝ × HistorySpace (0 : ℝ) 1) (i : Fin 1) :
    autonomousScalarField g p i = g (p.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0) := by
  rfl

/-- Constant initial history `φ_c ∈ C([0, 0], ℝ¹)` for a scalar initial value `c : ℝ`. -/
def scalarInitHistory (c : ℝ) : HistorySpace (0 : ℝ) 1 :=
  ContinuousMap.const _ ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ c)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.scalarInitHistory`. -/
theorem scalarInitHistory_def (c : ℝ) :
    scalarInitHistory c =
      ContinuousMap.const _ ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ c) := by
  rfl

@[simp, grind =]
theorem scalarInitHistory_apply (c : ℝ) (θ : Set.Icc (-(0 : ℝ)) 0) (i : Fin 1) :
    scalarInitHistory c θ i = c := by
  rfl

private lemma norm_autonomousScalarField_eq_abs (g : ℝ → ℝ) (p : ℝ × HistorySpace (0 : ℝ) 1) :
    ‖autonomousScalarField g p‖ = |g (p.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0)| := by
  have heq : autonomousScalarField g p =
      (g (p.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0)) •
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 : ℝ)) := by
    ext i
    simp [autonomousScalarField_apply]
  have hnorm_e0 : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (1 : ℝ))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [heq, norm_smul, Real.norm_eq_abs, hnorm_e0, mul_one]

/-- Every continuous scalar function `g : ℝ → ℝ` induces a Carathéodory FDE vector field
`autonomousScalarField g` on `Set.univ : Set (ℝ × C([0, 0], ℝ¹))`. -/
theorem isCaratheodoryOn_autonomousScalarField {g : ℝ → ℝ} (hg : Continuous g) :
    IsCaratheodoryOn (autonomousScalarField g) (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) := by
  have heval_0 :
      Continuous (fun p : ℝ × HistorySpace (0 : ℝ) 1 ↦
        p.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      ((continuous_eval_const (⟨0, ⟨by norm_num, le_rfl⟩⟩ : Set.Icc (-(0 : ℝ)) 0)).comp
        continuous_snd)
  have hcomp : Continuous (fun p : ℝ × HistorySpace (0 : ℝ) 1 ↦
      (g (p.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0)) •
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 : ℝ))) :=
    (hg.comp heval_0).smul continuous_const
  have hcont : Continuous (autonomousScalarField g) := by
    refine hcomp.congr fun p ↦ ?_
    ext i
    simp [autonomousScalarField_apply]
  exact IsCaratheodoryOn.of_continuousOn isOpen_univ hcont.continuousOn

/-- A continuous `2π`-periodic function `g : ℝ → ℝ` is globally bounded on `ℝ`. -/
private lemma exists_bound_of_continuous_periodic {g : ℝ → ℝ}
    (hg : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi)) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, |g y| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y ↦ ?_⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := hg_per.exists_mem_Ico (a := 0) Real.two_pi_pos y
  have hz_icc : z ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨hz_mem.1, by linarith [hz_mem.2]⟩
  have hgb : |g z| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC z hz_icc
  have hgy : g y = g z := hz_eq
  rw [hgy]
  exact hgb.trans (le_max_left _ _)

/-- For a continuous `2π`-periodic scalar right-hand side `g : ℝ → ℝ`, any noncontinuable
Carathéodory solution of `autonomousScalarField g` on `Set.univ` with initial time `0` has
maximal right endpoint `b = ⊤` (i.e., global domain `[0, ∞)`). -/
theorem horizon_eq_top_of_periodic_autonomousScalarField {g : ℝ → ℝ}
    (hg : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    {c : ℝ} {b : EReal} {x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hx : IsNoncontinuableFDESolIco (autonomousScalarField g)
      (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 b (scalarInitHistory c) x) :
    b = ⊤ := by
  by_contra hne_top
  have h0b : (0 : EReal) < b :=
    (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx.sol).2.1
  have hne_bot : b ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe 0) h0b)
  lift b to ℝ using ⟨hne_top, hne_bot⟩ with βend
  obtain ⟨M, _, hM_bound⟩ := exists_bound_of_continuous_periodic hg hg_per
  have hbdd : ∀ (t : ℝ) (ht : 0 ≤ t ∧ (t : EReal) < (βend : EReal)),
      ‖autonomousScalarField g (t, halfOpenHistorySeg hx.sol t ht)‖ ≤ M := fun t ht ↦ by
    rw [norm_autonomousScalarField_eq_abs]
    exact hM_bound _
  obtain ⟨ψ, ⟨_, hnot_D⟩, _⟩ :=
    exists_tendsto_closure_diff_of_bdd_along_of_isNoncontinuableFDESolIco
      isOpen_univ (isCaratheodoryOn_autonomousScalarField hg) hx hbdd
  exact hnot_D (Set.mem_univ _)

/-- Existence of a global noncontinuable solution on `[0, ∞)` for any continuous `2π`-periodic
scalar field `autonomousScalarField g`. -/
theorem exists_isNoncontinuableFDESolIco_autonomousScalarField_periodic {g : ℝ → ℝ}
    (hg : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi)) (c : ℝ) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
      IsNoncontinuableFDESolIco (autonomousScalarField g)
        (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 ⊤ (scalarInitHistory c) x := by
  obtain ⟨b, x, hx⟩ := exists_isNoncontinuableFDESolIco (r := 0) (N := 1)
    isOpen_univ (isCaratheodoryOn_autonomousScalarField hg) le_rfl
    (Set.mem_univ (0, scalarInitHistory c))
  have hb_top : b = ⊤ := horizon_eq_top_of_periodic_autonomousScalarField hg hg_per hx
  subst hb_top
  exact ⟨x, hx⟩

private lemma tendstoContinuouslyOn_autonomousScalarField_of_trigFourier
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) :
    TendstoContinuouslyOn
      (fun n ↦ autonomousScalarField (FourierSeries.realFourierPartialSum (2 * Real.pi) f n))
      (autonomousScalarField f)
      (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) := by
  have hcont_S := tendstoContinuously_trigFourierPartialSum_of_boundedVariationOn hf_cont hf_per hbv
  rw [tendstoContinuouslyOn_iff]
  intro p₀ _ p _ hptend
  have heval_cont : Continuous (fun p : ℝ × HistorySpace (0 : ℝ) 1 ↦
      p.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      ((continuous_eval_const (⟨0, ⟨by norm_num, le_rfl⟩⟩ : Set.Icc (-(0 : ℝ)) 0)).comp
        continuous_snd)
  have hu_tend : Tendsto (fun n ↦ (p n).2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0) atTop
      (𝓝 (p₀.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0)) :=
    (heval_cont.tendsto p₀).comp hptend
  have hSn_tend := hcont_S.tendsto hu_tend
  have hvec : Tendsto
      (fun n ↦
        (FourierSeries.realFourierPartialSum (2 * Real.pi) f n
          ((p n).2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0)) •
          ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 : ℝ)))
      atTop
      (𝓝 ((f (p₀.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0)) •
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 : ℝ)))) :=
    hSn_tend.smul tendsto_const_nhds
  have hvec2 : Tendsto
      (fun n ↦ autonomousScalarField (FourierSeries.realFourierPartialSum (2 * Real.pi) f n) (p n))
      atTop (𝓝 (autonomousScalarField f p₀)) := by
    have hlim_eq : (f (p₀.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0)) •
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 : ℝ)) =
        autonomousScalarField f p₀ := by
      ext i; simp [autonomousScalarField_apply]
    rw [← hlim_eq]
    refine hvec.congr fun n ↦ ?_
    ext i; simp [autonomousScalarField_apply]
  exact hvec2

/-- **Uniform Fourier approximation of autonomous periodic BV ODEs (FDE phase-space form)**:
if `f : ℝ → ℝ` is continuous, `2π`-periodic, and of bounded variation on `[0, 2π]`, and the
initial-value problem `x'(t) = f(x(t)), x(0) = c` has a unique global Carathéodory solution `x₀`
on `[0, ∞)`, then the global solutions `x_n` of `x'(t) = S_n f(x(t)), x(0) = c` converge
continuously on `[0, ∞)` and uniformly on every compact interval `[0, T]` (`0 ≤ T`) to `x₀`. -/
theorem fourier_partial_sum_ode_approximation {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi)))
    {c : ℝ}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)} {x₀ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hx : ∀ n, IsNoncontinuableFDESolIco
      (autonomousScalarField (FourierSeries.realFourierPartialSum (2 * Real.pi) f n))
      (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 ⊤ (scalarInitHistory c) (x n))
    (hx₀ : IsNoncontinuableFDESolIco (autonomousScalarField f)
      (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 ⊤ (scalarInitHistory c) x₀)
    (hx₀_uniq : ∀ (b : EReal) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNoncontinuableFDESolIco (autonomousScalarField f)
        (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 b (scalarInitHistory c) y →
        b = ⊤ ∧ Set.EqOn y x₀ (Set.Ici (0 : ℝ))) :
    TendstoContinuouslyPartial (fun _ : ℕ ↦ Set.Ici (0 : ℝ)) x (Set.Ici (0 : ℝ)) x₀ ∧
    ∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn x x₀ atTop (Set.Icc 0 T) := by
  have hD : IsOpen (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) := isOpen_univ
  have hf_all : ∀ n, IsCaratheodoryOn
      (autonomousScalarField (FourierSeries.realFourierPartialSum (2 * Real.pi) f n)) Set.univ :=
    fun n ↦ isCaratheodoryOn_autonomousScalarField
      (FourierSeries.continuous_realFourierPartialSum (2 * Real.pi) f n)
  have hf₀ : IsCaratheodoryOn (autonomousScalarField f) Set.univ :=
    isCaratheodoryOn_autonomousScalarField hf_cont
  have hcont := tendstoContinuouslyOn_autonomousScalarField_of_trigFourier hf_cont hf_per hbv
  have hdom : halfOpenTrajDomain (0 : ℝ) 0 (⊤ : EReal) = Set.Ici (0 : ℝ) := by
    ext t
    rw [mem_halfOpenTrajDomain_iff (EReal.coe_lt_top 0), sub_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, EReal.coe_lt_top t⟩⟩
  have huniq' : ∀ (b : EReal) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNoncontinuableFDESolIco (autonomousScalarField f)
        (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 b (scalarInitHistory c) y →
        b = ⊤ ∧ Set.EqOn y x₀ (halfOpenTrajDomain 0 0 ⊤) := by
    intro b y hy
    simpa only [hdom] using hx₀_uniq b y hy
  have hcd := continuous_dependence_retarded_fde hD hf_all hf₀ hcont
    tendsto_const_nhds tendsto_const_nhds hx hx₀ huniq'
  refine ⟨by simpa only [hdom] using hcd.2.1, fun T hT ↦ ?_⟩
  have ha'_pos : 0 < T + 1 := by linarith
  have ha'_lt : ((0 + (T + 1) : ℝ) : EReal) < (⊤ : EReal) := EReal.coe_lt_top _
  have hsub := continuous_dependence_on_compact_subhorizon hD hf_all hf₀ hcont
    tendsto_const_nhds tendsto_const_nhds hx hx₀ huniq' ha'_pos ha'_lt
  have h_unif := hsub.2
  rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢
  intro ε hε
  filter_upwards [h_unif ε hε] with n hn t ht
  simpa only [zero_add, neg_zero] using hn t ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma isNoncontinuableFDESolIco_autonomousScalarField_of_hasDerivAt {g : ℝ → ℝ}
    (hg : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    {c : ℝ} {x : ℝ → ℝ}
    (hx_init : x 0 = c) (hx_deriv : ∀ t ≥ 0, HasDerivAt x (g (x t)) t) :
    IsNoncontinuableFDESolIco (autonomousScalarField g)
      (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 ⊤ (scalarInitHistory c)
      (fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ x t) := by
  let x_vec : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ x t
  have hx_cont_ici : ContinuousOn x (Set.Ici 0) := by
    intro t ht
    exact (hx_deriv t ht).continuousAt.continuousWithinAt
  have hx_vec_cont_ici : ContinuousOn x_vec (Set.Ici 0) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun _ ↦ hx_cont_ici)
  have hx_sol_on : ∀ a : ℝ, 0 < a → IsCaratheodoryFDESolCurveOn (autonomousScalarField g)
      (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 a (scalarInitHistory c) x_vec := by
    intro a ha
    have hxc : ContinuousOn x_vec (Set.Icc (0 - 0) (0 + a)) :=
      hx_vec_cont_ici.mono fun t ht ↦ by
        have ht0 : 0 ≤ t := by linarith [ht.1]
        exact ht0
    have hinit : curveHistorySeg (r := 0) x_vec 0
        (hxc.mono (Set.Icc_subset_Icc le_rfl (by linarith))) = scalarInitHistory c := by
      refine ContinuousMap.ext fun θ ↦ ?_
      have hθ0 : (θ : ℝ) = 0 := le_antisymm θ.2.2 (by linarith [θ.2.1])
      ext i
      simp [curveHistorySeg_apply, scalarInitHistory_apply, x_vec, hθ0, hx_init]
    have hderiv_all : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) (0 + a)),
        HasDerivAt x_vec
          (autonomousScalarField g (t, curveHistorySeg (r := 0) x_vec t
            (hxc.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2)))) t := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hbase := hx_deriv t ht0
      have hvec_d : HasDerivAt x_vec
          ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ g (x t)) t := by
        have hpi : HasDerivAt (fun u (_ : Fin 1) ↦ x u) (fun _ ↦ g (x t)) t :=
          hasDerivAt_pi.2 fun _ ↦ hbase
        exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.hasFDerivAt
          |>.comp_hasDerivAt t hpi)
      refine hvec_d.congr_deriv ?_
      ext i
      simp [autonomousScalarField_apply, x_vec]
    have hac : AbsolutelyContinuousOnInterval x_vec 0 (0 + a) := by
      obtain ⟨M, hM_pos, hM_bound⟩ := exists_bound_of_continuous_periodic hg hg_per
      let Mnn : ℝ≥0 := ⟨M, hM_pos.le⟩
      have hlip : LipschitzOnWith Mnn x_vec (Set.uIcc 0 (0 + a)) := by
        rw [Set.uIcc_of_le (by linarith)]
        refine (convex_Icc 0 (0 + a)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (f' := fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ g (x t))
          (fun t ht ↦ ?_) fun t ht ↦ ?_
        · have hpi : HasDerivAt (fun u (_ : Fin 1) ↦ x u) (fun _ ↦ g (x t)) t :=
            hasDerivAt_pi.2 fun _ ↦ hx_deriv t ht.1
          exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.hasFDerivAt
            |>.comp_hasDerivAt t hpi).hasDerivWithinAt
        · change ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ g (x t))‖₊ ≤ Mnn
          refine NNReal.coe_le_coe.mp ?_
          rw [coe_nnNorm]
          have hnorm_e : ‖autonomousScalarField g (t, curveHistorySeg (r := 0) x_vec t
              (hxc.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2)))‖ ≤ M := by
            rw [norm_autonomousScalarField_eq_abs]
            exact hM_bound _
          have heq_f : (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ g (x t)) =
              autonomousScalarField g (t, curveHistorySeg (r := 0) x_vec t
                (hxc.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2))) := by
            ext i; simp [autonomousScalarField_apply, x_vec]
          rw [heq_f]
          exact hnorm_e
      exact hlip.absolutelyContinuousOnInterval
    rw [isCaratheodoryFDESolCurveOn_def]
    refine ⟨le_rfl, ha, hxc, hinit, fun _ ↦ Set.mem_univ _, hac, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact ⟨Set.Ico_subset_Icc_self ht, hderiv_all t (Set.Ico_subset_Icc_self ht)⟩
  rw [isNoncontinuableFDESolIco_def, isCaratheodoryFDESolCurveIco_def]
  refine ⟨⟨le_rfl, EReal.coe_lt_top 0, fun a ha _ ↦ hx_sol_on a ha⟩, ?_⟩
  rintro ⟨c_end, y, hc_gt, _⟩
  exact not_lt_of_ge le_top hc_gt

/-- **Scalar ODE Fourier partial-sum approximation (`x'(t) = f(x(t)), x(0) = c`)**:
if `f : ℝ → ℝ` is continuous, `2π`-periodic, and of bounded variation on `[0, 2π]`, and
`x'(t) = f(x(t)), x(0) = c` admits a unique global continuously differentiable solution `x₀ : ℝ → ℝ`
on `[0, ∞)` (among all Carathéodory solutions on `[0, ∞)`), then for any sequence of global
`C¹` solutions `x_n : ℝ → ℝ` of `x'(t) = S_n f(x(t)), x(0) = c` on `[0, ∞)`, `x_n → x₀` uniformly
on every compact interval `[0, T]` (`0 ≤ T`). -/
theorem fourier_partial_sum_scalar_ode_approximation {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi)))
    {c : ℝ} {x : ℕ → ℝ → ℝ} {x₀ : ℝ → ℝ}
    (hx_init : ∀ n, x n 0 = c)
    (hx_deriv : ∀ n, ∀ t ≥ 0,
      HasDerivAt (x n) (FourierSeries.realFourierPartialSum (2 * Real.pi) f n (x n t)) t)
    (hx₀_init : x₀ 0 = c)
    (hx₀_deriv : ∀ t ≥ 0, HasDerivAt x₀ (f (x₀ t)) t)
    (hx₀_uniq : ∀ (b : EReal) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNoncontinuableFDESolIco (autonomousScalarField f)
        (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 b (scalarInitHistory c) y →
        b = ⊤ ∧ Set.EqOn y (fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ x₀ t)
          (Set.Ici (0 : ℝ))) :
    ∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn x x₀ atTop (Set.Icc 0 T) := by
  let x_vec : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun n t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ x n t
  let x₀_vec : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ x₀ t
  have hx_sol : ∀ n, IsNoncontinuableFDESolIco
      (autonomousScalarField (FourierSeries.realFourierPartialSum (2 * Real.pi) f n))
      (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 ⊤ (scalarInitHistory c) (x_vec n) :=
    fun n ↦ isNoncontinuableFDESolIco_autonomousScalarField_of_hasDerivAt
      (FourierSeries.continuous_realFourierPartialSum (2 * Real.pi) f n)
      (FourierSeries.realFourierPartialSum_periodic Real.two_pi_pos.ne' f n)
      (hx_init n) (hx_deriv n)
  have hx₀_sol := isNoncontinuableFDESolIco_autonomousScalarField_of_hasDerivAt
    hf_cont hf_per hx₀_init hx₀_deriv
  have hunif := (fourier_partial_sum_ode_approximation hf_cont hf_per hbv
    hx_sol hx₀_sol hx₀_uniq).2
  intro T hT
  have hunif_T := hunif T hT
  rw [Metric.tendstoUniformlyOn_iff] at hunif_T ⊢
  intro ε hε
  filter_upwards [hunif_T ε hε] with n hn t ht
  have ht_d := hn t ht
  rw [dist_eq_norm] at ht_d ⊢
  have heq_norm : ‖x₀ t - x n t‖ = ‖x₀_vec t - x_vec n t‖ := by
    have hvec_sub : x₀_vec t - x_vec n t =
        (x₀ t - x n t) • ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 : ℝ)) := by
      ext i
      simp [x₀_vec, x_vec]
    have hnorm_e0 : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (1 : ℝ))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp
    rw [hvec_sub, norm_smul, Real.norm_eq_abs, hnorm_e0, mul_one]
  rwa [heq_norm]

end Papers.arxiv_1703_10014
