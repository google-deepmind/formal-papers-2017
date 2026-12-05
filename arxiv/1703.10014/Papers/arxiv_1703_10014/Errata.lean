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

public import Papers.arxiv_1703_10014.RetardedContinuation

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Counterexamples for Source Statement Discrepancies

Explicit one-dimensional counterexamples on the canonical retarded functional differential equation
carriers ($r = 0$, $N = 1$, $D = \mathbb{R} \times C([0, 0], \mathbb{R}^1)$) clarifying three
hypotheses and domain conventions in `arXiv:1703.10014v1`:

1. **Closed vs. strict zero-initial ball**: an explicit globally continuous Carathéodory vector
   field (`Papers.arxiv_1703_10014.strictBallCounterField`) whose Hale integral operator maps the
   strict
   perturbation ball $\|\eta\| < 1$ (`Papers.arxiv_1703_10014.strictZeroInitBall`) into itself
   without admitting
   any fixed point in the strict ball, illustrating why the closed ball $\|\eta\| \le \beta$
   (`Papers.arxiv_1703_10014.zeroInitBall`) is needed for fixed-point existence.
2. **Exhaustion of finite maximal blow-up horizons**: an explicit Riccati sequence
   $\dot{x} = (1 + \frac{1}{k+1}) x^2$ converging continuously to $\dot{x} = x^2$ with constant
   initial value $1$, where the unique noncontinuable limit solution blows up at $a_0 = 1$ while
   each approximating noncontinuable solution blows up at $a_k = \frac{k+1}{k+2} < 1$, illustrating
   that for finite $a_0$ one obtains $a_k > a'$ eventually for every $a' \in (0, a_0)$ (and hence
   $\liminf_{k \to \infty} a_k \ge a_0$) rather than $a_k \ge a_0$ eventually.
3. **Uniqueness hypothesis in Fourier continuous-dependence approximation**: an explicit continuous,
   $2\pi$-periodic scalar function of bounded variation
   (`Papers.arxiv_1703_10014.peanoPeriodicBV`) for which
   the autonomous initial-value problem $\dot{x}(t) = f(x(t))$, $x(0) = 0$ admits two distinct
   global $C^1$ (and noncontinuable Carathéodory) solutions on $[0, \infty)$, so no single sequence
   of approximating trajectories can converge simultaneously to every solution without an additional
   uniqueness assumption on the limit problem.

## Main declarations

* **Strict vs. closed zero-initial ball**:
  `Papers.arxiv_1703_10014.strictBallCounterField`,
  `Papers.arxiv_1703_10014.strictBallCounterField_counterexample`.
* **Finite blow-up horizon sequence**:
  `Papers.arxiv_1703_10014.riccatiInitHistory`, `Papers.arxiv_1703_10014.riccatiLimitField`,
  `Papers.arxiv_1703_10014.riccatiSeqField`,
  `Papers.arxiv_1703_10014.riccatiLimitSol`, `Papers.arxiv_1703_10014.riccatiHorizon`,
  `Papers.arxiv_1703_10014.riccatiSeqSol`,
  `Papers.arxiv_1703_10014.riccatiHorizon_counterexample`.
* **Periodic bounded-variation non-uniqueness**:
  `Papers.arxiv_1703_10014.peanoBump`, `Papers.arxiv_1703_10014.peanoPeriodicBV`,
  `Papers.arxiv_1703_10014.peanoPeriodicField`,
  `Papers.arxiv_1703_10014.peanoZeroSol`, `Papers.arxiv_1703_10014.peanoNontrivialSol`,
  `Papers.arxiv_1703_10014.peanoPeriodicBV_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:1703.10014v1`):
  - Section 3 preliminaries and Fact 3.3 (lines 130, 171–173): zero-initial ball definition and
    operator fixed-point invariance.
  - Theorem 3.8 (lines 318–339, 444): maximal existence intervals $[\sigma_k - r, \sigma_k + a_k)$
    under continuous convergence.
  - Applications 3.9 (lines 453–479): uniform approximation of $\dot{x}(t) = f(x(t))$, $x(0) = c$
    for continuous $2\pi$-periodic $f$ of bounded variation.

## Formalization Notes

* Line 130 & Fact 3.3 (lines 171–173): writing $A(a, \beta)$ with $\|\eta\| < \beta$ rather than
  $\|\eta\| \le \beta$ allows $T(A(a, \beta)) \subseteq A(a, \beta)$ without a fixed point in
  $A(a, \beta)$ (`Papers.arxiv_1703_10014.strictBallCounterField_counterexample`).
* Theorem 3.8 (lines 336, 444): from $a_k \ge a'$ for $k \ge k_0(a')$ at each fixed $a' < a_0$, the
  threshold $k_0(a')$ depends on $a'$; when $a_0 < \infty$ one can have $a_k < a_0$ for every $k$
  with $a_k \to a_0$ (`Papers.arxiv_1703_10014.riccatiHorizon_counterexample`).
* Applications 3.9 (lines 453–479): continuity, $2\pi$-periodicity, and bounded variation on
  $[0, 2\pi]$ do not by themselves imply uniqueness for $\dot{x}(t) = f(x(t))$, $x(0) = c$, which
  is required to invoke Theorem 3.8 (`Papers.arxiv_1703_10014.peanoPeriodicBV_counterexample`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1703_10014

/-! ### Private Scalar–$\mathbb{R}^1$ Helpers -/

private def realEuclid1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun c := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ c)
  invFun v := v.ofLp 0
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i
    rfl
  map_add' _ _ := by
    ext i
    fin_cases i
    rfl
  map_smul' _ _ := by
    ext i
    fin_cases i
    rfl
  norm_map' c := by
    change ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ c)‖ = ‖c‖
    have hsq : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ c)‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      rfl
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ c)), norm_nonneg c]

@[simp]
private lemma realEuclid1Equiv_ofLp_zero (c : ℝ) :
    (realEuclid1Equiv c).ofLp 0 = c := rfl

@[simp]
private lemma realEuclid1Equiv_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    realEuclid1Equiv.symm v = v.ofLp 0 := rfl

private lemma norm_euclid1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ = |v.ofLp 0| := by
  rw [← Real.norm_eq_abs, ← realEuclid1Equiv_symm_apply, LinearIsometryEquiv.norm_map]

private lemma zero_mem_Icc_zero : (0 : ℝ) ∈ Set.Icc (-(0 : ℝ)) 0 :=
  Set.right_mem_Icc.mpr neg_zero.le

private lemma hasDerivAt_const_mul_id (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  have h := (hasDerivAt_const t c).mul (hasDerivAt_id t)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [id]
  ring

private lemma hasDerivAt_sq_real (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
  have h := (hasDerivAt_id t).mul (hasDerivAt_id t)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq s)).congr_deriv ?_
  dsimp only [id]
  ring

private lemma exists_real_between_ereal {a : ℝ} {b : EReal} (hlt : (a : EReal) < b) :
    ∃ w : ℝ, a < w ∧ (w : EReal) < b := by
  obtain ⟨w, hw1, hw2⟩ := exists_between hlt
  have hw_nbot : w ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe a) hw1)
  have hw_ntop : w ≠ ⊤ := ne_top_of_lt hw2
  lift w to ℝ using ⟨hw_ntop, hw_nbot⟩
  exact ⟨w, EReal.coe_lt_coe_iff.mp hw1, hw2⟩

/-! ### 1. Strict vs. Closed Zero-Initial Perturbation Ball -/

/-- Globally continuous scalar vector field on $\mathbb{R} \times C([0, 0], \mathbb{R}^1)$ defined
by $f(t, \psi) = \min(1, \|\psi(0)\| + 1 - \max(0, t))\,e_0$. -/
def strictBallCounterField (p : ℝ × HistorySpace 0 1) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦
    min 1 (‖p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩‖ + 1 - max 0 p.1)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.strictBallCounterField`. -/
theorem strictBallCounterField_def (p : ℝ × HistorySpace 0 1) :
    strictBallCounterField p =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦
        min 1 (‖p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩‖ + 1 - max 0 p.1) := by
  rfl

@[simp, grind =]
theorem strictBallCounterField_apply (p : ℝ × HistorySpace 0 1) (i : Fin 1) :
    (strictBallCounterField p).ofLp i =
      min 1 (‖p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩‖ + 1 - max 0 p.1) := by
  rfl

private lemma continuous_strictBallCounterField : Continuous strictBallCounterField := by
  have heval : Continuous (fun p : ℝ × HistorySpace 0 1 ↦
      p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩) :=
    (continuous_eval_const _).comp continuous_snd
  have hscalar : Continuous (fun p : ℝ × HistorySpace 0 1 ↦
      min 1 (‖p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩‖ + 1 - max 0 p.1)) :=
    continuous_const.min
      ((heval.norm.add continuous_const).sub (continuous_const.max continuous_fst))
  exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ hscalar)

private lemma isCaratheodoryOn_strictBallCounterField :
    IsCaratheodoryOn strictBallCounterField Set.univ :=
  IsCaratheodoryOn.of_continuousOn isOpen_univ continuous_strictBallCounterField.continuousOn

private lemma strictBall_fdeIntegrand_eq (η : BaseTrajectorySpace 0 1 1)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    fdeIntegrand (le_refl 0) zero_le_one strictBallCounterField 0 0 η s =
      realEuclid1Equiv (min 1 (‖η ⟨s, ⟨by linarith [hs.1], hs.2⟩⟩‖ + 1 - s)) := by
  rw [fdeIntegrand_of_mem_Icc (le_refl 0) zero_le_one strictBallCounterField 0 0 η hs]
  ext i
  fin_cases i
  have htilde : tildeHistorySeg (le_refl 0) (0 : HistorySpace 0 1) s = 0 :=
    ContinuousMap.ext fun _ ↦ tildeHistorySeg_apply (le_refl 0) 0 s _
  have hseg : ((tildeHistorySeg (le_refl 0) (0 : HistorySpace 0 1) s + baseHistorySeg η s hs :
        HistorySpace 0 1) ⟨0, zero_mem_Icc_zero⟩) = η ⟨s, ⟨by linarith [hs.1], hs.2⟩⟩ := by
    rw [htilde, zero_add, baseHistorySeg_apply]
    congr 1
    ext
    exact add_zero s
  simp only [strictBallCounterField_apply, zero_add, max_eq_right hs.1]
  rw [show (tildeHistorySeg (le_refl 0) (0 : HistorySpace 0 1) s + baseHistorySeg η s hs)
    ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩ = η ⟨s, ⟨by linarith [hs.1], hs.2⟩⟩ from hseg]
  rfl

private lemma integral_min_one_add_sub_lt_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∫ s in (0 : ℝ)..1, min 1 (c + 1 - s) < 1 := by
  let h : ℝ → ℝ := fun s ↦ min 1 (c + 1 - s)
  have hh_cont : Continuous h :=
    continuous_const.min (continuous_const.sub continuous_id)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (μ := volume) 0 c)
    (hh_cont.intervalIntegrable (μ := volume) c 1)
  have hint1 : ∫ s in (0 : ℝ)..c, h s = c := by
    have heq : EqOn h (fun _ ↦ (1 : ℝ)) (Set.uIcc 0 c) := by
      rw [Set.uIcc_of_le hc0]
      intro s hs
      exact min_eq_left (by linarith [hs.2])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
  have hint2 : ∫ s in c..1, h s = (1 - c ^ 2) / 2 := by
    have heq : EqOn h (fun s ↦ c + 1 - s) (Set.uIcc c 1) := by
      rw [Set.uIcc_of_le hc1.le]
      intro s hs
      exact min_eq_right (by linarith [hs.1])
    rw [intervalIntegral.integral_congr heq]
    let F : ℝ → ℝ := fun s ↦ (c + 1) * s - s ^ 2 / 2
    have hderiv : ∀ s ∈ Set.uIcc c 1, HasDerivAt F (c + 1 - s) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ (c + 1) * u) (c + 1) s :=
        hasDerivAt_const_mul_id (c + 1) s
      have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
        simpa only [mul_div_cancel_left₀ s (two_ne_zero' ℝ)] using
          (hasDerivAt_sq_real s).div_const 2
      exact (hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable (μ := volume) c 1)]
    dsimp only [F]
    ring
  have hval : ∫ s in (0 : ℝ)..1, h s = 1 - (1 - c) ^ 2 / 2 := by
    rw [← hsplit, hint1, hint2]
    ring
  change ∫ s in (0 : ℝ)..1, h s < 1
  rw [hval]
  nlinarith

private lemma mapsTo_strictBallCounterField :
    Set.MapsTo (fdeOperator (le_refl 0) zero_le_one strictBallCounterField 0 0)
      (strictZeroInitBall 0 1 1 1) (strictZeroInitBall 0 1 1 1) := by
  intro η hη
  rcases mem_strictZeroInitBall_iff.mp hη with ⟨_, hη_lt⟩
  refine mem_strictZeroInitBall_iff.mpr
    ⟨fun t ht ↦ fdeOperator_apply_nonpos (le_refl 0) zero_le_one _ 0 0 η t ht, ?_⟩
  refine (ContinuousMap.norm_lt_iff _ zero_lt_one).mpr fun t ↦ ?_
  rcases le_or_gt (t : ℝ) 0 with ht | ht
  · rw [fdeOperator_apply_nonpos (le_refl 0) zero_le_one _ 0 0 η t ht, norm_zero]
    exact zero_lt_one
  · rw [fdeOperator_apply_nonneg_of_isCaratheodoryOn isCaratheodoryOn_strictBallCounterField
      isOpen_univ (le_refl 0) zero_le_one 0 0 η (fun _ _ ↦ trivial) t ht.le]
    let c : ℝ := ‖η‖
    let h : ℝ → ℝ := fun s ↦ min 1 (c + 1 - s)
    have hh_cont : Continuous h := continuous_const.min (continuous_const.sub continuous_id)
    have hb1 : ‖∫ s in (0 : ℝ)..(t : ℝ),
        fdeIntegrand (le_refl 0) zero_le_one strictBallCounterField 0 0 η s‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), h s := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.le ?_
        (hh_cont.intervalIntegrable (μ := volume) 0 (t : ℝ))
      exact Eventually.of_forall fun s hs ↦ by
        have hs_Icc : s ∈ Set.Icc 0 1 := ⟨hs.1.le, hs.2.trans t.2.2⟩
        rw [strictBall_fdeIntegrand_eq η hs_Icc, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
        have hnn : 0 ≤ min 1 (‖η ⟨s, ⟨by linarith [hs_Icc.1], hs_Icc.2⟩⟩‖ + 1 - s) :=
          le_min zero_le_one (by linarith [norm_nonneg (η ⟨s, ⟨by linarith [hs_Icc.1], hs_Icc.2⟩⟩),
            hs_Icc.2])
        rw [abs_of_nonneg hnn]
        have hle_c : ‖η ⟨s, ⟨by linarith [hs_Icc.1], hs_Icc.2⟩⟩‖ ≤ c :=
          ContinuousMap.norm_coe_le_norm η _
        exact min_le_min_left 1 (by linarith)
    have hb2 : ∫ s in (0 : ℝ)..(t : ℝ), h s ≤ ∫ s in (0 : ℝ)..1, h s := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable (μ := volume) 0 (t : ℝ))
        (hh_cont.intervalIntegrable (μ := volume) (t : ℝ) 1)
      have hnn_rest : 0 ≤ ∫ s in (t : ℝ)..1, h s :=
        intervalIntegral.integral_nonneg t.2.2 fun s hs ↦
          le_min zero_le_one (by linarith [norm_nonneg η, hs.2])
      linarith
    exact (hb1.trans hb2).trans_lt (integral_min_one_add_sub_lt_one (norm_nonneg η) hη_lt)

private lemma no_fixedPt_strictBallCounterField :
    ¬ ∃ η ∈ strictZeroInitBall 0 1 1 1,
        fdeOperator (le_refl 0) zero_le_one strictBallCounterField 0 0 η = η := by
  rintro ⟨η, hη, hfix⟩
  have hη_lt : ‖η‖ < 1 := (mem_strictZeroInitBall_iff.mp hη).2
  have hra : -(0 : ℝ) ≤ 1 := by norm_num
  let y : ℝ → ℝ := fun s ↦ (η (Set.projIcc (-(0 : ℝ)) 1 hra s)).ofLp 0
  have hy_cont : Continuous y :=
    (realEuclid1Equiv.symm.toContinuousLinearEquiv.continuous.comp η.continuous).comp
      continuous_projIcc
  let g : ℝ → ℝ := fun s ↦ min 1 (|y s| + 1 - s)
  have hg_cont : Continuous g :=
    continuous_const.min ((hy_cont.abs.add continuous_const).sub continuous_id)
  have hy_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, y t = ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    have ht_sub : t ∈ Set.Icc (-(0 : ℝ)) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hp : Set.projIcc (-(0 : ℝ)) 1 hra t = ⟨t, ht_sub⟩ := Set.projIcc_of_mem hra ht_sub
    dsimp only [y]
    rw [hp]
    have h1 : η ⟨t, ht_sub⟩ =
        ∫ s in (0 : ℝ)..t, fdeIntegrand (le_refl 0) zero_le_one strictBallCounterField 0 0 η s := by
      conv_lhs => rw [← hfix]
      exact fdeOperator_apply_nonneg_of_isCaratheodoryOn isCaratheodoryOn_strictBallCounterField
        isOpen_univ (le_refl 0) zero_le_one 0 0 η (fun _ _ ↦ trivial) ⟨t, ht_sub⟩ ht.1
    have h2 : ∫ s in (0 : ℝ)..t,
        fdeIntegrand (le_refl 0) zero_le_one strictBallCounterField 0 0 η s =
        realEuclid1Equiv (∫ s in (0 : ℝ)..t, g s) := by
      have hcongr : EqOn (fdeIntegrand (le_refl 0) zero_le_one strictBallCounterField 0 0 η)
          (fun s ↦ realEuclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap (g s))
          (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1]
        intro s hs
        have hs1 : s ∈ Set.Icc 0 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hs_sub : s ∈ Set.Icc (-(0 : ℝ)) 1 := ⟨by linarith [hs1.1], hs1.2⟩
        rw [strictBall_fdeIntegrand_eq η hs1]
        dsimp only [g, y]
        rw [Set.projIcc_of_mem hra hs_sub, norm_euclid1_eq_abs]
        rfl
      rw [intervalIntegral.integral_congr hcongr]
      exact ContinuousLinearMap.intervalIntegral_comp_comm
        realEuclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap
        (hg_cont.intervalIntegrable (μ := volume) 0 t)
    rw [h1, h2, realEuclid1Equiv_ofLp_zero]
  have hy_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ y t ∧ y t ≤ t := by
    intro t ht
    rw [hy_eq t ht]
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      le_min zero_le_one (by linarith [abs_nonneg (y s), hs.2, ht.2]), ?_⟩
    have hle1 : ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht.1 (hg_cont.intervalIntegrable (μ := volume) 0 t)
        intervalIntegrable_const fun s _ ↦ min_le_left _ _
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hle1
  let u : ℝ → ℝ := fun s ↦ s - y s
  have hu_cont : Continuous u := continuous_id.sub hy_cont
  have hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t ≤ 0 + ∫ s in (0 : ℝ)..t, 1 * u s := by
    intro t ht
    have hg_u : EqOn g (fun s ↦ 1 - u s) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]
      intro s hs
      have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      obtain ⟨hnn, hle⟩ := hy_bounds s hs1
      dsimp only [g, u]
      rw [abs_of_nonneg hnn, min_eq_right (by linarith)]
      ring
    have hint : ∫ s in (0 : ℝ)..t, g s = t - ∫ s in (0 : ℝ)..t, u s := by
      rw [intervalIntegral.integral_congr hg_u,
        intervalIntegral.integral_sub intervalIntegrable_const
          (hu_cont.intervalIntegrable (μ := volume) 0 t),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hyt := hy_eq t ht
    rw [hint] at hyt
    simp only [zero_add, one_mul]
    dsimp only [u]
    linarith
  have hu_le_zero := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont.continuousOn
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ zero_le_one) hu_eq 1 ⟨zero_le_one, le_rfl⟩
  rw [zero_mul] at hu_le_zero
  have hu_nn : 0 ≤ u 1 := sub_nonneg.mpr (hy_bounds 1 ⟨zero_le_one, le_rfl⟩).2
  have hy1 : y 1 = 1 := by dsimp only [u] at hu_le_zero hu_nn; linarith
  have h1_mem : (1 : ℝ) ∈ Set.Icc (-(0 : ℝ)) 1 := ⟨hra, le_rfl⟩
  have hnorm1 : ‖η ⟨1, h1_mem⟩‖ = 1 := by
    rw [norm_euclid1_eq_abs]
    have hp : Set.projIcc (-(0 : ℝ)) 1 hra 1 = ⟨1, h1_mem⟩ := Set.projIcc_of_mem hra h1_mem
    have hy1' : (η ⟨1, h1_mem⟩).ofLp 0 = 1 := by
      dsimp only [y] at hy1
      rwa [hp] at hy1
    rw [hy1', abs_one]
  have hle_norm : ‖η ⟨1, h1_mem⟩‖ ≤ ‖η‖ := ContinuousMap.norm_coe_le_norm η ⟨1, h1_mem⟩
  linarith

/-- **Strict-ball fixed-point counterexample**: `strictBallCounterField` satisfies the Carathéodory
condition on all of $\mathbb{R} \times C([0, 0], \mathbb{R}^1)$ and its Hale integral operator maps
the strict zero-initial ball $\|\eta\| < 1$ into itself, yet admits no fixed point in the strict
zero-initial ball. -/
theorem strictBallCounterField_counterexample :
    IsCaratheodoryOn strictBallCounterField Set.univ ∧
    Set.MapsTo (fdeOperator (le_refl 0) zero_le_one strictBallCounterField 0 0)
      (strictZeroInitBall 0 1 1 1) (strictZeroInitBall 0 1 1 1) ∧
    ¬ ∃ η ∈ strictZeroInitBall 0 1 1 1,
        fdeOperator (le_refl 0) zero_le_one strictBallCounterField 0 0 η = η :=
  ⟨isCaratheodoryOn_strictBallCounterField, mapsTo_strictBallCounterField,
    no_fixedPt_strictBallCounterField⟩

/-! ### 2. Finite Blow-Up Horizon Approximation Sequence -/

/-- Constant initial history segment $\varphi \equiv 1\,e_0$ in $C([0, 0], \mathbb{R}^1)$. -/
def riccatiInitHistory : HistorySpace 0 1 :=
  ContinuousMap.const _ ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.riccatiInitHistory`. -/
theorem riccatiInitHistory_def :
    riccatiInitHistory =
      ContinuousMap.const _ ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1) := by
  rfl

@[simp, grind =]
theorem riccatiInitHistory_apply (θ : Set.Icc (-(0 : ℝ)) 0) (i : Fin 1) :
    (riccatiInitHistory θ).ofLp i = 1 := by
  rfl

/-- Autonomous Riccati limit vector field $f_0(t, \psi) = (\psi(0)_0)^2\,e_0$ on
$\mathbb{R} \times C([0, 0], \mathbb{R}^1)$. -/
def riccatiLimitField (p : ℝ × HistorySpace 0 1) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦
    ((p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩).ofLp 0) ^ 2

/-- Definitional unfolding of `Papers.arxiv_1703_10014.riccatiLimitField`. -/
theorem riccatiLimitField_def (p : ℝ × HistorySpace 0 1) :
    riccatiLimitField p =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦
        ((p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩).ofLp 0) ^ 2 := by
  rfl

@[simp, grind =]
theorem riccatiLimitField_apply (p : ℝ × HistorySpace 0 1) (i : Fin 1) :
    (riccatiLimitField p).ofLp i =
      ((p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩).ofLp 0) ^ 2 := by
  rfl

/-- Scaled Riccati vector-field sequence $f_k(t, \psi) = (1 + \frac{1}{k+1}) f_0(t, \psi)$. -/
def riccatiSeqField (k : ℕ) (p : ℝ × HistorySpace 0 1) : EuclideanSpace ℝ (Fin 1) :=
  (1 + 1 / ((k : ℝ) + 1)) • riccatiLimitField p

/-- Definitional unfolding of `Papers.arxiv_1703_10014.riccatiSeqField`. -/
theorem riccatiSeqField_def (k : ℕ) (p : ℝ × HistorySpace 0 1) :
    riccatiSeqField k p = (1 + 1 / ((k : ℝ) + 1)) • riccatiLimitField p := by
  rfl

@[simp, grind =]
theorem riccatiSeqField_apply (k : ℕ) (p : ℝ × HistorySpace 0 1) (i : Fin 1) :
    (riccatiSeqField k p).ofLp i =
      (1 + 1 / ((k : ℝ) + 1)) * ((p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩).ofLp 0) ^ 2 := by
  rfl

/-- Exact blow-up trajectory $x^{(0)}(t) = \frac{1}{1 - t}\,e_0$ for $t < 1$ (extended by $0$ for
$t \ge 1$) of `riccatiLimitField` with initial value $1$. -/
def riccatiLimitSol (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if t < 1 then (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1 / (1 - t)) else 0

/-- Definitional unfolding of `Papers.arxiv_1703_10014.riccatiLimitSol`. -/
theorem riccatiLimitSol_def (t : ℝ) :
    riccatiLimitSol t =
      if t < 1 then (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1 / (1 - t)) else 0 := by
  rfl

/-- Maximal existence horizon $a_k = \frac{k + 1}{k + 2} < 1$ of the $k$-th Riccati problem. -/
def riccatiHorizon (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / ((k : ℝ) + 2)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.riccatiHorizon`. -/
theorem riccatiHorizon_def (k : ℕ) :
    riccatiHorizon k = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  rfl

/-- Exact blow-up trajectory $x^{(k)}(t) = \frac{1}{1 - (1 + \frac{1}{k+1}) t}\,e_0$ for
$t < a_k$ (extended by $0$ for $t \ge a_k$) of `riccatiSeqField k` with initial value $1$. -/
def riccatiSeqSol (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if t < riccatiHorizon k then
    (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1 / (1 - (1 + 1 / ((k : ℝ) + 1)) * t))
  else 0

/-- Definitional unfolding of `Papers.arxiv_1703_10014.riccatiSeqSol`. -/
theorem riccatiSeqSol_def (k : ℕ) (t : ℝ) :
    riccatiSeqSol k t =
      if t < riccatiHorizon k then
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1 / (1 - (1 + 1 / ((k : ℝ) + 1)) * t))
      else 0 := by
  rfl

private lemma continuous_riccatiLimitField : Continuous riccatiLimitField := by
  have heval : Continuous (fun p : ℝ × HistorySpace 0 1 ↦
      p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩) :=
    (continuous_eval_const _).comp continuous_snd
  have hcoord : Continuous (fun p : ℝ × HistorySpace 0 1 ↦
      ((p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩).ofLp 0) ^ 2) :=
    (realEuclid1Equiv.symm.toContinuousLinearEquiv.continuous.comp heval).pow 2
  exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ hcoord)

private def scaledRiccatiSol (α : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if t < 1 / α then realEuclid1Equiv (1 / (1 - α * t)) else 0

private lemma hasDerivAt_inv_one_sub_mul {α t : ℝ} (hpos : 0 < 1 - α * t) :
    HasDerivAt (fun s : ℝ ↦ 1 / (1 - α * s)) (α * (1 / (1 - α * t)) ^ 2) t := by
  have hd_mul : HasDerivAt (fun s : ℝ ↦ α * s) α t := hasDerivAt_const_mul_id α t
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 - α * s) (-α) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).sub hd_mul).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (zero_sub α)
  have hd_inv := hd_lin.inv hpos.ne'
  refine hd_inv.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ one_div (1 - α * s)) |>.congr_deriv ?_
  field_simp [hpos.ne']

private lemma scaledRiccati_solCurveIco {α : ℝ} (hα : 0 < α) :
    IsCaratheodoryFDESolCurveIco (fun p ↦ α • riccatiLimitField p) Set.univ 0
      ((1 / α : ℝ) : EReal) riccatiInitHistory (scaledRiccatiSol α) := by
  have hT : 0 < 1 / α := div_pos one_pos hα
  have hcar : IsCaratheodoryOn (fun p ↦ α • riccatiLimitField p) Set.univ :=
    IsCaratheodoryOn.of_continuousOn isOpen_univ
      (continuous_riccatiLimitField.const_smul α).continuousOn
  rw [isCaratheodoryFDESolCurveIco_def]
  refine ⟨le_rfl, EReal.coe_lt_coe_iff.mpr hT, fun a ha hlt ↦ ?_⟩
  have haT : a < 1 / α := by
    have h1 := EReal.coe_lt_coe_iff.mp hlt
    linarith
  rw [isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral isOpen_univ hcar]
  have hpos_on : ∀ u ∈ Set.Icc (0 - (0 : ℝ)) (0 + a), 0 < 1 - α * u := fun u hu ↦ by
    have hαa : a * α < 1 := (lt_div_iff₀ hα).mp haT
    have hle : α * u ≤ α * a := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hα.le
    nlinarith
  have hcont_g : ContinuousOn (fun u : ℝ ↦ 1 / (1 - α * u)) (Set.Icc (0 - (0 : ℝ)) (0 + a)) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun u hu ↦ (hpos_on u hu).ne'
  have hcont_sol : ContinuousOn (scaledRiccatiSol α) (Set.Icc (0 - (0 : ℝ)) (0 + a)) :=
    (realEuclid1Equiv.toContinuousLinearEquiv.continuous.comp_continuousOn hcont_g).congr
      fun u hu ↦ by
        dsimp only [scaledRiccatiSol]
        exact ite_eq_left (lt_of_le_of_lt (by linarith [hu.2]) haT)
  refine ⟨le_rfl, ha, hcont_sol, ?_, fun _ ↦ trivial, fun t ht ↦ ?_⟩
  · refine ContinuousMap.ext fun θ ↦ ?_
    have hθ0 : (θ : ℝ) = 0 := le_antisymm θ.2.2 (by linarith [θ.2.1])
    rw [curveHistorySeg_apply, hθ0, add_zero]
    dsimp only [scaledRiccatiSol]
    rw [ite_eq_left hT, mul_zero, sub_zero, div_one]
    ext i
    fin_cases i
    rfl
  · have ht_lt : t < 1 / α := lt_of_le_of_lt (by linarith [ht.2]) haT
    have h0_val : scaledRiccatiSol α 0 = realEuclid1Equiv 1 := by
      dsimp only [scaledRiccatiSol]
      rw [ite_eq_left hT, mul_zero, sub_zero, div_one]
    have ht_val : scaledRiccatiSol α t = realEuclid1Equiv (1 / (1 - α * t)) := by
      dsimp only [scaledRiccatiSol]
      rw [ite_eq_left ht_lt]
    rw [ht_val, h0_val]
    let g : ℝ → ℝ := fun s ↦ 1 / (1 - α * s)
    have hint_eq : (∫ s in (0 : ℝ)..t,
        α • riccatiLimitField (s, curveHistorySeg (r := 0) (scaledRiccatiSol α)
          (Set.projIcc 0 (0 + a) (by linarith) s)
          (hcont_sol.mono (Set.Icc_subset_Icc
            (by linarith [(Set.projIcc 0 (0 + a) (by linarith) s).2.1])
            (Set.projIcc 0 (0 + a) (by linarith) s).2.2)))) =
        ∫ s in (0 : ℝ)..t,
          realEuclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap (α * (g s) ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hs_a : s ∈ Set.Icc (0 : ℝ) (0 + a) := ⟨hs.1, hs.2.trans ht.2⟩
      have hs_lt : s < 1 / α := lt_of_le_of_lt (by linarith [hs_a.2]) haT
      have hseg0 : curveHistorySeg (r := 0) (scaledRiccatiSol α)
          (Set.projIcc 0 (0 + a) (by linarith) s)
          (hcont_sol.mono (Set.Icc_subset_Icc
            (by linarith [(Set.projIcc 0 (0 + a) (by linarith) s).2.1])
            (Set.projIcc 0 (0 + a) (by linarith) s).2.2))
          ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩ = scaledRiccatiSol α s := by
        rw [curveHistorySeg_apply, add_zero]
        congr 1
        exact congrArg Subtype.val (Set.projIcc_of_mem (by linarith) hs_a)
      ext i
      fin_cases i
      change α * (riccatiLimitField _).ofLp 0 = α * (g s) ^ 2
      rw [riccatiLimitField_apply, hseg0]
      dsimp only [scaledRiccatiSol, g]
      rw [ite_eq_left hs_lt, realEuclid1Equiv_ofLp_zero]
    rw [hint_eq]
    have hcont_dg : ContinuousOn (fun s : ℝ ↦ α * (g s) ^ 2) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]
      exact continuousOn_const.mul ((hcont_g.mono (Set.Icc_subset_Icc (by norm_num) ht.2)).pow 2)
    have hii_dg : IntervalIntegrable (fun s : ℝ ↦ α * (g s) ^ 2) volume 0 t :=
      hcont_dg.intervalIntegrable
    rw [ContinuousLinearMap.intervalIntegral_comp_comm
      realEuclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap hii_dg]
    have hftc : ∫ s in (0 : ℝ)..t, α * (g s) ^ 2 = g t - 1 := by
      have hg0 : g 0 = 1 := by dsimp only [g]; norm_num
      rw [← hg0]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) hii_dg
      rw [Set.uIcc_of_le ht.1] at hs
      exact hasDerivAt_inv_one_sub_mul (hpos_on s ⟨by linarith [hs.1], hs.2.trans ht.2⟩)
    change realEuclid1Equiv (g t) = realEuclid1Equiv 1 + realEuclid1Equiv (∫ s in (0 : ℝ)..t, _)
    rw [hftc, ← map_add, add_sub_cancel]

private lemma scaledRiccati_unique_on_Icc {α c : ℝ} (hα : 0 < α)
    {z : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hz : IsCaratheodoryFDESolCurveOn (fun p ↦ α • riccatiLimitField p) Set.univ 0 c
      riccatiInitHistory z) :
    c < 1 / α ∧ ∀ t ∈ Set.Icc (0 : ℝ) c, z t = scaledRiccatiSol α t := by
  rw [isCaratheodoryFDESolCurveOn_def] at hz
  rcases hz with ⟨_, hc, hzc, hinit, _, hac, hderiv⟩
  let y : ℝ → ℝ := fun t ↦ (z t).ofLp 0
  have hy_ac : AbsolutelyContinuousOnInterval y 0 c := by
    have hac' : AbsolutelyContinuousOnInterval z 0 c := by simpa only [zero_add] using hac
    exact (realEuclid1Equiv.symm.isometry.absolutelyContinuousOnInterval_comp_iff (γ := z)).mpr hac'
  have hy_cont : ContinuousOn y (Set.Icc 0 c) := by
    simpa only [Set.uIcc_of_le hc.le] using hy_ac.continuousOn
  have hy0 : y 0 = 1 := by
    have happ := DFunLike.congr_fun hinit ⟨0, zero_mem_Icc_zero⟩
    rw [curveHistorySeg_apply, add_zero] at happ
    dsimp only [y]
    rw [happ, riccatiInitHistory_apply]
  have hy_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), HasDerivAt y (α * (y t) ^ 2) t := by
    have hset : Set.Ico (0 : ℝ) (0 + c) =ᵐ[volume] Set.Icc 0 c := by
      simpa only [zero_add] using (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := c))
    rw [← Measure.restrict_congr_set hset]
    filter_upwards [hderiv] with t ⟨ht, hd⟩
    let L := realEuclid1Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hd_y := L.hasFDerivAt.comp_hasDerivAt t hd
    have hval : L (α • riccatiLimitField
        (t, curveHistorySeg (r := 0) z t
          (hzc.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2)))) = α * (y t) ^ 2 := by
      rw [map_smul, smul_eq_mul]
      congr 1
      change (riccatiLimitField _).ofLp 0 = (y t) ^ 2
      rw [riccatiLimitField_apply, curveHistorySeg_apply, add_zero]
    exact (hd_y.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv hval
  have hint_rhs : IntegrableOn (fun s : ℝ ↦ α * (y s) ^ 2) (Set.Icc 0 c) volume :=
    (continuousOn_const.mul (hy_cont.pow 2)).integrableOn_Icc
  have hy_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hc.le hint_rhs).mp ⟨hy_ac, hy_deriv⟩
  have hy_ge_one : ∀ t ∈ Set.Icc 0 c, 1 ≤ y t := fun t ht ↦ by
    rw [hy_int t ht, hy0]
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, α * (y s) ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ mul_nonneg hα.le (sq_nonneg _)
    linarith
  have hy_ne : ∀ t ∈ Set.uIcc 0 c, y t ≠ 0 := fun t ht ↦ by
    rw [Set.uIcc_of_le hc.le] at ht
    linarith [hy_ge_one t ht]
  have hw_ac : AbsolutelyContinuousOnInterval y⁻¹ 0 c := hy_ac.inv hy_ne
  have hw_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), HasDerivAt y⁻¹ (-α) t := by
    filter_upwards [hy_deriv, ae_restrict_mem measurableSet_Icc] with t hdy ht
    have hyt_ne : y t ≠ 0 := by linarith [hy_ge_one t ht]
    have hd_inv : HasDerivAt (fun s ↦ (y s)⁻¹) (-α) t := by
      refine (hdy.inv hyt_ne).congr_deriv ?_
      field_simp [hyt_ne]
    exact hd_inv.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hw_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hc.le (integrableOn_const (hs := measure_Icc_lt_top.ne))).mp ⟨hw_ac, hw_deriv⟩
  have hw_eq : ∀ t ∈ Set.Icc 0 c, (y t)⁻¹ = 1 - α * t := fun t ht ↦ by
    have h1 := hw_int t ht
    simp only [Pi.inv_apply, hy0, inv_one, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at h1
    linarith
  have hc_lt : c < 1 / α := by
    have hwc : 0 < (y c)⁻¹ := inv_pos.mpr (by linarith [hy_ge_one c ⟨hc.le, le_rfl⟩])
    rw [hw_eq c ⟨hc.le, le_rfl⟩] at hwc
    exact (lt_div_iff₀ hα).mpr (by linarith)
  refine ⟨hc_lt, fun t ht ↦ ?_⟩
  have ht_lt : t < 1 / α := lt_of_le_of_lt ht.2 hc_lt
  have hyt : y t = 1 / (1 - α * t) := by
    have hinv := hw_eq t ht
    rw [← inv_inv (y t), hinv, one_div]
  dsimp only [scaledRiccatiSol]
  rw [ite_eq_left ht_lt]
  ext i
  fin_cases i
  exact hyt

private lemma scaledRiccati_noncontinuable {α : ℝ} (hα : 0 < α) :
    IsNoncontinuableFDESolIco (fun p ↦ α • riccatiLimitField p) Set.univ 0
      ((1 / α : ℝ) : EReal) riccatiInitHistory (scaledRiccatiSol α) := by
  rw [isNoncontinuableFDESolIco_def]
  refine ⟨scaledRiccati_solCurveIco hα, ?_⟩
  rintro ⟨b', y, hlt, _, hy_sol⟩
  rw [isCaratheodoryFDESolCurveIco_def] at hy_sol
  obtain ⟨w, hw1, hw2⟩ := exists_real_between_ereal hlt
  have hw_pos : 0 < w := (div_pos one_pos hα).trans hw1
  have hy_on := hy_sol.2.2 w hw_pos (by simpa only [zero_add] using hw2)
  have hw_lt := (scaledRiccati_unique_on_Icc hα hy_on).1
  exact (lt_irrefl w) (hw_lt.trans hw1)

private lemma riccatiLimitSol_eq_scaled : riccatiLimitSol = scaledRiccatiSol 1 := by
  funext t
  dsimp only [riccatiLimitSol, scaledRiccatiSol]
  simp only [div_one, one_mul]
  rfl

private lemma riccatiSeqSol_eq_scaled (k : ℕ) :
    riccatiSeqSol k = scaledRiccatiSol (1 + 1 / ((k : ℝ) + 1)) := by
  funext t
  have hhor : riccatiHorizon k = 1 / (1 + 1 / ((k : ℝ) + 1)) := by
    rw [riccatiHorizon_def]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  dsimp only [riccatiSeqSol, scaledRiccatiSol]
  rw [hhor]
  rfl

private lemma riccatiLimit_unique_noncontinuable :
    ∀ (b : EReal) (z : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNoncontinuableFDESolIco riccatiLimitField Set.univ 0 b riccatiInitHistory z →
        b = (1 : EReal) ∧ Set.EqOn z riccatiLimitSol (halfOpenTrajDomain 0 0 (1 : EReal)) := by
  intro b z hz
  rw [isNoncontinuableFDESolIco_def] at hz
  rcases hz with ⟨hz_ico, hz_nomax⟩
  have hf_eq : (fun p ↦ (1 : ℝ) • riccatiLimitField p) = riccatiLimitField := by
    funext p; exact one_smul ℝ _
  have hz_sol : IsCaratheodoryFDESolCurveIco (fun p ↦ (1 : ℝ) • riccatiLimitField p) Set.univ
      0 b riccatiInitHistory z := by
    simpa only [hf_eq] using hz_ico
  rw [isCaratheodoryFDESolCurveIco_def] at hz_sol hz_ico
  have hb_le : b ≤ (1 : EReal) := by
    by_contra! hgt
    rw [← EReal.coe_one] at hgt
    obtain ⟨w, hw1, hw2⟩ := exists_real_between_ereal hgt
    have hw_on := hz_sol.2.2 w (zero_lt_one.trans hw1) (by simpa only [zero_add] using hw2)
    have hw_lt := (scaledRiccati_unique_on_Icc one_pos hw_on).1
    rw [div_one] at hw_lt
    exact (lt_irrefl w) (hw_lt.trans hw1)
  have heq_lt : ∀ t : ℝ, 0 ≤ t → (t : EReal) < b → z t = riccatiLimitSol t := by
    intro t ht0 htb
    obtain ⟨w, htw, hwb⟩ := exists_real_between_ereal htb
    have hw_on := hz_sol.2.2 w (ht0.trans_lt htw) (by simpa only [zero_add] using hwb)
    rw [riccatiLimitSol_eq_scaled]
    exact (scaledRiccati_unique_on_Icc one_pos hw_on).2 t ⟨ht0, htw.le⟩
  have hb_eq : b = (1 : EReal) := by
    rcases hb_le.lt_or_eq with hlt | heq
    · exfalso
      refine hz_nomax ⟨(1 : EReal), riccatiLimitSol, hlt, ?_, ?_⟩
      · intro t ht
        have ht' := (mem_halfOpenTrajDomain_iff hz_ico.2.1).mp ht
        exact heq_lt t (by linarith [ht'.1]) ht'.2
      · rw [riccatiLimitSol_eq_scaled, ← hf_eq]
        simpa only [div_one, EReal.coe_one] using scaledRiccati_solCurveIco one_pos
    · exact heq
  subst hb_eq
  refine ⟨rfl, fun t ht ↦ ?_⟩
  have ht' := (mem_halfOpenTrajDomain_iff (by norm_num : ((0 : ℝ) : EReal) < 1)).mp ht
  exact heq_lt t (by linarith [ht'.1]) ht'.2

private lemma tendsto_inv_nat_add_const (c : ℝ) (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + c)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos (by positivity)),
    div_lt_iff₀ (by positivity)]
  have hMk : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
  nlinarith

/-- **Finite blow-up horizon counterexample**: the Carathéodory Riccati vector fields
`riccatiSeqField k` converge continuously on $\mathbb{R} \times C([0, 0], \mathbb{R}^1)$ to
`riccatiLimitField`, `riccatiLimitSol` is the unique noncontinuable solution of the limit problem
with maximal horizon $a_0 = 1$, and for every $k \in \mathbb{N}$, `riccatiSeqSol k` is a
noncontinuable solution of the $k$-th problem whose maximal horizon satisfies $a_k < 1$ (so
$a_k \ge 1$ fails for all $k$, while $a_k \to 1$). -/
theorem riccatiHorizon_counterexample :
    IsCaratheodoryOn riccatiLimitField Set.univ ∧
    (∀ k : ℕ, IsCaratheodoryOn (riccatiSeqField k) Set.univ) ∧
    (∀ p₀ : ℝ × HistorySpace 0 1, ∀ p : ℕ → ℝ × HistorySpace 0 1,
      Tendsto p atTop (𝓝 p₀) →
        Tendsto (fun k ↦ riccatiSeqField k (p k)) atTop (𝓝 (riccatiLimitField p₀))) ∧
    IsNoncontinuableFDESolIco riccatiLimitField Set.univ 0 (1 : EReal)
      riccatiInitHistory riccatiLimitSol ∧
    (∀ (b : EReal) (z : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNoncontinuableFDESolIco riccatiLimitField Set.univ 0 b riccatiInitHistory z →
        b = (1 : EReal) ∧
          Set.EqOn z riccatiLimitSol (halfOpenTrajDomain 0 0 (1 : EReal))) ∧
    (∀ k : ℕ,
      IsNoncontinuableFDESolIco (riccatiSeqField k) Set.univ 0 (riccatiHorizon k : EReal)
        riccatiInitHistory (riccatiSeqSol k) ∧
      riccatiHorizon k < 1) ∧
    (¬ ∀ᶠ k in atTop, (1 : ℝ) ≤ riccatiHorizon k) ∧
    Tendsto riccatiHorizon atTop (𝓝 1) := by
  have hcar0 : IsCaratheodoryOn riccatiLimitField Set.univ :=
    IsCaratheodoryOn.of_continuousOn isOpen_univ continuous_riccatiLimitField.continuousOn
  have hcar_seq : ∀ k : ℕ, IsCaratheodoryOn (riccatiSeqField k) Set.univ := fun k ↦
    IsCaratheodoryOn.of_continuousOn isOpen_univ
      (continuous_riccatiLimitField.const_smul (1 + 1 / ((k : ℝ) + 1))).continuousOn
  have hcc : ∀ p₀ : ℝ × HistorySpace 0 1, ∀ p : ℕ → ℝ × HistorySpace 0 1,
      Tendsto p atTop (𝓝 p₀) →
        Tendsto (fun k ↦ riccatiSeqField k (p k)) atTop (𝓝 (riccatiLimitField p₀)) := by
    intro p₀ p hp
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_nat_add_const 1 one_pos)
    have h2 : Tendsto (fun k : ℕ ↦ riccatiLimitField (p k)) atTop (𝓝 (riccatiLimitField p₀)) :=
      continuous_riccatiLimitField.tendsto p₀ |>.comp hp
    simpa only [add_zero, one_smul, riccatiSeqField_def] using h1.smul h2
  have hmax0 : IsNoncontinuableFDESolIco riccatiLimitField Set.univ 0 (1 : EReal)
      riccatiInitHistory riccatiLimitSol := by
    have hf_eq : (fun p ↦ (1 : ℝ) • riccatiLimitField p) = riccatiLimitField := by
      funext p; exact one_smul ℝ _
    rw [riccatiLimitSol_eq_scaled, ← hf_eq]
    simpa only [div_one, EReal.coe_one] using scaledRiccati_noncontinuable one_pos
  have hlt1 : ∀ k : ℕ, riccatiHorizon k < 1 := fun k ↦ by
    rw [riccatiHorizon_def]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hseq_max : ∀ k : ℕ,
      IsNoncontinuableFDESolIco (riccatiSeqField k) Set.univ 0 (riccatiHorizon k : EReal)
        riccatiInitHistory (riccatiSeqSol k) ∧ riccatiHorizon k < 1 := fun k ↦ by
    refine ⟨?_, hlt1 k⟩
    have hα : 0 < (1 : ℝ) + 1 / ((k : ℝ) + 1) := by positivity
    have hhor : riccatiHorizon k = 1 / (1 + 1 / ((k : ℝ) + 1)) := by
      rw [riccatiHorizon_def]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [riccatiSeqSol_eq_scaled k, hhor]
    exact scaledRiccati_noncontinuable hα
  have hnot_ev : ¬ ∀ᶠ k in atTop, (1 : ℝ) ≤ riccatiHorizon k := fun hev ↦ by
    obtain ⟨k, hk⟩ := hev.exists
    exact (not_lt_of_ge hk) (hlt1 k)
  have htend_hor : Tendsto riccatiHorizon atTop (𝓝 1) := by
    have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_nat_add_const 2 two_pos)
    rw [sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [riccatiHorizon_def]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  exact ⟨hcar0, hcar_seq, hcc, hmax0, riccatiLimit_unique_noncontinuable, hseq_max,
    hnot_ev, htend_hor⟩

/-! ### 3. Non-Uniqueness for Continuous Periodic Bounded-Variation Systems -/

/-- Nonnegative bump function supported on $[0, 1]$ with square-root cusps at $0$ and $1$:
equal to $0$ on $(-\infty, 0]$, $2\sqrt{y}$ on $(0, 1/2]$, $2\sqrt{1 - y}$ on $(1/2, 1)$, and $0$
on $[1, \infty)$. -/
def peanoBump (y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if y ≤ 1 / 2 then 2 * Real.sqrt y
  else if y < 1 then 2 * Real.sqrt (1 - y)
  else 0

/-- Definitional unfolding of `Papers.arxiv_1703_10014.peanoBump`. -/
theorem peanoBump_def (y : ℝ) :
    peanoBump y =
      if y ≤ 0 then 0
      else if y ≤ 1 / 2 then 2 * Real.sqrt y
      else if y < 1 then 2 * Real.sqrt (1 - y)
      else 0 := by
  rfl

/-- Continuous $2\pi$-periodic function of bounded variation obtained by periodizing `peanoBump`
with period $2\pi$. -/
def peanoPeriodicBV (y : ℝ) : ℝ :=
  peanoBump (2 * Real.pi * Int.fract (y / (2 * Real.pi)))

/-- Definitional unfolding of `Papers.arxiv_1703_10014.peanoPeriodicBV`. -/
theorem peanoPeriodicBV_def (y : ℝ) :
    peanoPeriodicBV y = peanoBump (2 * Real.pi * Int.fract (y / (2 * Real.pi))) := by
  rfl

/-- Autonomous vector field $f(t, \psi) = \mathrm{peanoPeriodicBV}(\psi(0)_0)\,e_0$ on
$\mathbb{R} \times C([0, 0], \mathbb{R}^1)$. -/
def peanoPeriodicField (p : ℝ × HistorySpace 0 1) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦
    peanoPeriodicBV ((p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩).ofLp 0)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.peanoPeriodicField`. -/
theorem peanoPeriodicField_def (p : ℝ × HistorySpace 0 1) :
    peanoPeriodicField p =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦
        peanoPeriodicBV ((p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩).ofLp 0) := by
  rfl

@[simp, grind =]
theorem peanoPeriodicField_apply (p : ℝ × HistorySpace 0 1) (i : Fin 1) :
    (peanoPeriodicField p).ofLp i =
      peanoPeriodicBV ((p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩).ofLp 0) := by
  rfl

/-- Trivial global zero solution $x(t) \equiv 0$ of $\dot{x} = \mathrm{peanoPeriodicBV}(x)$ with
$x(0) = 0$. -/
def peanoZeroSol : ℝ → EuclideanSpace ℝ (Fin 1) := 0

/-- Definitional unfolding of `Papers.arxiv_1703_10014.peanoZeroSol`. -/
theorem peanoZeroSol_def : peanoZeroSol = 0 := by rfl

@[simp, grind =]
theorem peanoZeroSol_apply (t : ℝ) : peanoZeroSol t = 0 := by rfl

/-- Nontrivial global $C^1$ Peano trajectory of $\dot{x} = \mathrm{peanoPeriodicBV}(x)$ with
$x(0) = 0$, transitioning smoothly from $0$ to $1$ on $[0, \sqrt{2}]$. -/
def peanoNontrivialSol (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦
    if t ≤ 0 then 0
    else if t ≤ Real.sqrt 2 / 2 then t ^ 2
    else if t < Real.sqrt 2 then 1 - (Real.sqrt 2 - t) ^ 2
    else 1

/-- Definitional unfolding of `Papers.arxiv_1703_10014.peanoNontrivialSol`. -/
theorem peanoNontrivialSol_def (t : ℝ) :
    peanoNontrivialSol t =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦
        if t ≤ 0 then 0
        else if t ≤ Real.sqrt 2 / 2 then t ^ 2
        else if t < Real.sqrt 2 then 1 - (Real.sqrt 2 - t) ^ 2
        else 1 := by
  rfl

private lemma peanoBump_eq_sqrt_max_min (y : ℝ) :
    peanoBump y = 2 * Real.sqrt (max 0 (min y (1 - y))) := by
  rw [peanoBump_def]
  split_ifs with h1 h2 h3
  · have hm : max 0 (min y (1 - y)) = 0 := max_eq_left ((min_le_left _ _).trans h1)
    rw [hm, Real.sqrt_zero, mul_zero]
  · push Not at h1
    have hm : max 0 (min y (1 - y)) = y := by
      rw [min_eq_left (by linarith), max_eq_right h1.le]
    rw [hm]
  · push Not at h1 h2
    have hm : max 0 (min y (1 - y)) = 1 - y := by
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hm]
  · push Not at h3
    have hm : max 0 (min y (1 - y)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [hm, Real.sqrt_zero, mul_zero]

private lemma continuous_peanoBump : Continuous peanoBump := by
  have heq : peanoBump = fun y ↦ 2 * Real.sqrt (max 0 (min y (1 - y))) :=
    funext peanoBump_eq_sqrt_max_min
  rw [heq]
  exact continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.max (continuous_id.min (continuous_const.sub continuous_id))))

private lemma abs_peanoBump_le_two (y : ℝ) : |peanoBump y| ≤ 2 := by
  rw [peanoBump_eq_sqrt_max_min, abs_of_nonneg (by positivity)]
  have hle1 : max 0 (min y (1 - y)) ≤ 1 := by
    refine max_le zero_le_one ?_
    rcases le_total y 0 with hy | hy
    · exact (min_le_left _ _).trans (hy.trans zero_le_one)
    · exact (min_le_right _ _).trans (by linarith)
  have hsqrt : Real.sqrt (max 0 (min y (1 - y))) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hle1
  linarith

private lemma periodic_peanoPeriodicBV :
    Function.Periodic peanoPeriodicBV (2 * Real.pi) := by
  intro y
  dsimp only [peanoPeriodicBV]
  have hne : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  rw [add_div, div_self hne, Int.fract_add_one]

private lemma peanoPeriodicBV_eq_peanoBump_on_Icc :
    Set.EqOn peanoPeriodicBV peanoBump (Set.Icc (-1) (2 * Real.pi)) := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  intro y hy
  rcases hy with ⟨hy1, hy2⟩
  rcases lt_or_ge y 0 with hneg | hnn
  · have hdiv_gt : -1 < y / (2 * Real.pi) := by
      rw [lt_div_iff₀ h2pi_pos]
      linarith
    have hdiv_lt : y / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos hneg h2pi_pos
    let u : ℝ := y / (2 * Real.pi) + 1
    have hu : u ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
    have hfract : Int.fract (y / (2 * Real.pi)) = u := by
      have heq : y / (2 * Real.pi) = u - 1 := by dsimp only [u]; ring
      rw [heq, Int.fract_sub_one, Int.fract_eq_self.mpr hu]
    dsimp only [peanoPeriodicBV]
    rw [hfract]
    have hprod : 2 * Real.pi * u = y + 2 * Real.pi := by
      dsimp only [u]
      field_simp [h2pi_pos.ne']
    rw [hprod]
    have hb1 : peanoBump (y + 2 * Real.pi) = 0 := by
      rw [peanoBump_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith)]
    have hb2 : peanoBump y = 0 := by
      rw [peanoBump_def, ite_eq_left hneg.le]
    rw [hb1, hb2]
  · rcases hy2.lt_or_eq with hlt | rfl
    · have hu : y / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨div_nonneg hnn h2pi_pos.le, (div_lt_one h2pi_pos).mpr hlt⟩
      dsimp only [peanoPeriodicBV]
      rw [Int.fract_eq_self.mpr hu, mul_div_cancel₀ y h2pi_pos.ne']
    · dsimp only [peanoPeriodicBV]
      rw [div_self h2pi_pos.ne', Int.fract_one, mul_zero]
      have hb0 : peanoBump 0 = 0 := by rw [peanoBump_def, ite_eq_left le_rfl]
      have hb2pi : peanoBump (2 * Real.pi) = 0 := by
        rw [peanoBump_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right (by linarith)]
      rw [hb0, hb2pi]

private lemma continuous_peanoPeriodicBV : Continuous peanoPeriodicBV := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  let k : ℤ := ⌊y₀ / (2 * Real.pi)⌋
  have hshift_eq : y₀ - (k : ℝ) * (2 * Real.pi) =
      2 * Real.pi * Int.fract (y₀ / (2 * Real.pi)) := by
    dsimp only [Int.fract, k]
    field_simp [h2pi_pos.ne']
  have hmem_y₀ : y₀ - (k : ℝ) * (2 * Real.pi) ∈ Set.Ioo (-1 : ℝ) (2 * Real.pi) := by
    rw [hshift_eq]
    have hf0 : 0 ≤ Int.fract (y₀ / (2 * Real.pi)) := Int.fract_nonneg _
    have hf1 : Int.fract (y₀ / (2 * Real.pi)) < 1 := Int.fract_lt_one _
    refine ⟨by nlinarith, by nlinarith⟩
  have hopen : IsOpen {y : ℝ | y - (k : ℝ) * (2 * Real.pi) ∈ Set.Ioo (-1 : ℝ) (2 * Real.pi)} :=
    isOpen_Ioo.preimage (continuous_id.sub continuous_const)
  have hca : ContinuousAt (fun y : ℝ ↦ peanoBump (y - (k : ℝ) * (2 * Real.pi))) y₀ :=
    (continuous_peanoBump.comp (continuous_id.sub continuous_const)).continuousAt
  refine hca.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hmem_y₀] with y hy
  have hper_k : peanoPeriodicBV (y - (k : ℝ) * (2 * Real.pi)) = peanoPeriodicBV y := by
    simpa only [zsmul_eq_mul] using periodic_peanoPeriodicBV.sub_zsmul_eq (x := y) k
  exact hper_k.symm.trans (peanoPeriodicBV_eq_peanoBump_on_Icc ⟨hy.1.le, hy.2.le⟩)

private lemma boundedVariationOn_peanoPeriodicBV :
    BoundedVariationOn peanoPeriodicBV (Set.Icc 0 (2 * Real.pi)) := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hcongr : eVariationOn peanoPeriodicBV (Set.Icc 0 (2 * Real.pi)) =
      eVariationOn peanoBump (Set.Icc 0 (2 * Real.pi)) :=
    eVariationOn.congr (peanoPeriodicBV_eq_peanoBump_on_Icc.mono
      (Set.Icc_subset_Icc (by norm_num) le_rfl))
  have hbv1 : BoundedVariationOn peanoBump (Set.Icc 0 (1 / 2)) := by
    have hmono : MonotoneOn peanoBump (Set.Icc 0 (1 / 2)) := by
      intro x hx y hy hxy
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      rw [peanoBump_eq_sqrt_max_min, peanoBump_eq_sqrt_max_min,
        min_eq_left (by linarith), max_eq_right hx1,
        min_eq_left (by linarith), max_eq_right hy1]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) zero_le_two
    exact hmono.boundedVariationOn fun x _ ↦ abs_peanoBump_le_two x
  have hbv2 : BoundedVariationOn peanoBump (Set.Icc (1 / 2) (2 * Real.pi)) := by
    have hmono_neg : MonotoneOn (-peanoBump) (Set.Icc (1 / 2) (2 * Real.pi)) := by
      intro x hx y hy hxy
      have hx1 : (1 : ℝ) / 2 ≤ x := hx.1
      have hy1 : (1 : ℝ) / 2 ≤ y := hy.1
      simp only [Pi.neg_apply, neg_le_neg_iff]
      rw [peanoBump_eq_sqrt_max_min, peanoBump_eq_sqrt_max_min,
        min_eq_right (by linarith), min_eq_right (by linarith)]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (max_le_max_left 0 (by linarith))) zero_le_two
    have hbv_neg : BoundedVariationOn (-peanoBump) (Set.Icc (1 / 2) (2 * Real.pi)) :=
      hmono_neg.boundedVariationOn fun x _ ↦ by
        simp only [Pi.neg_apply, abs_neg]
        exact abs_peanoBump_le_two x
    have hcomp := (LipschitzWith.id.neg).comp_boundedVariationOn hbv_neg
    have hneg_neg : ((-id) ∘ (-peanoBump)) = peanoBump :=
      funext fun u ↦ neg_neg (peanoBump u)
    rwa [hneg_neg] at hcomp
  have hsplit := eVariationOn.Icc_add_Icc peanoBump (s := Set.univ)
    (a := (0 : ℝ)) (b := 1 / 2) (c := 2 * Real.pi) (by norm_num) (by linarith) trivial
  simp only [Set.univ_inter] at hsplit
  change eVariationOn peanoPeriodicBV (Set.Icc 0 (2 * Real.pi)) ≠ ⊤
  rw [hcongr, ← hsplit]
  exact ENNReal.add_ne_top.mpr ⟨hbv1, hbv2⟩

private lemma hasDerivAt_of_left_right {f g h : ℝ → ℝ} {a δ d : ℝ} (hδ : 0 < δ)
    (hfg : ∀ s ∈ Set.Icc (a - δ) a, f s = g s)
    (hfh : ∀ s ∈ Set.Icc a (a + δ), f s = h s)
    (hg : HasDerivAt g d a) (hh : HasDerivAt h d a) :
    HasDerivAt f d a := by
  have hleft : HasDerivWithinAt f d (Set.Iic a) a := by
    refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hfg a ⟨by linarith, le_rfl⟩)
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by linarith : a - δ < a) (by linarith : a < a + δ)] with s hs hsa
    exact hfg s ⟨hs.1.le, hsa⟩
  have hright : HasDerivWithinAt f d (Set.Ici a) a := by
    refine hh.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hfh a ⟨le_rfl, by linarith⟩)
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by linarith : a - δ < a) (by linarith : a < a + δ)] with s hs has
    exact hfh s ⟨has, hs.2.le⟩
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := a)]
  exact hleft.union hright

private def peanoScalarSol (t : ℝ) : ℝ :=
  (peanoNontrivialSol t).ofLp 0

private lemma peanoScalarSol_eq (t : ℝ) :
    peanoScalarSol t =
      if t ≤ 0 then 0
      else if t ≤ Real.sqrt 2 / 2 then t ^ 2
      else if t < Real.sqrt 2 then 1 - (Real.sqrt 2 - t) ^ 2
      else 1 := rfl

private lemma hasDerivAt_one_sub_sq_sub (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - (c - s) ^ 2) (2 * (c - t)) t := by
  have hd_sub : HasDerivAt (fun s : ℝ ↦ c - s) (-1) t :=
    ((hasDerivAt_const t c).sub (hasDerivAt_id t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (zero_sub 1)
  have hd_sq : HasDerivAt (fun s : ℝ ↦ (c - s) ^ 2) (-2 * (c - t)) t :=
    (hd_sub.mul hd_sub).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ sq (c - s)) |>.congr_deriv (by ring)
  exact ((hasDerivAt_const t (1 : ℝ)).sub hd_sq).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)

private lemma hasDerivAt_peanoScalarSol (t : ℝ) :
    HasDerivAt peanoScalarSol (peanoPeriodicBV (peanoScalarSol t)) t := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hhalf_sq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by linear_combination hs2_sq / 4
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hbv_01 : ∀ y ∈ Set.Icc (0 : ℝ) 1, peanoPeriodicBV y = peanoBump y := fun y hy ↦
    peanoPeriodicBV_eq_peanoBump_on_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hval : peanoScalarSol t = 0 := by rw [peanoScalarSol_eq, ite_eq_left ht0.le]
    rw [hval, hbv_01 0 ⟨le_rfl, zero_le_one⟩, peanoBump_def, ite_eq_left le_rfl]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with s hs
    rw [peanoScalarSol_eq, ite_eq_left hs.out.le]
  · have hval : peanoScalarSol 0 = 0 := by rw [peanoScalarSol_eq, ite_eq_left le_rfl]
    rw [hval, hbv_01 0 ⟨le_rfl, zero_le_one⟩, peanoBump_def, ite_eq_left le_rfl]
    refine hasDerivAt_of_left_right (g := fun _ ↦ 0) (h := fun s ↦ s ^ 2)
      (δ := Real.sqrt 2 / 2) (by positivity)
      (fun s hs ↦ by rw [peanoScalarSol_eq, ite_eq_left hs.2])
      (fun s hs ↦ by
        rw [peanoScalarSol_eq]
        rcases hs.1.eq_or_lt with rfl | hpos
        · rw [ite_eq_left le_rfl]; norm_num
        · rw [ite_eq_right (not_le.mpr hpos), ite_eq_left (by linarith [hs.2])])
      (hasDerivAt_const 0 0)
      (by simpa only [mul_zero] using hasDerivAt_sq_real 0)
  · rcases lt_trichotomy t (Real.sqrt 2 / 2) with hth | rfl | hth
    · have hval : peanoScalarSol t = t ^ 2 := by
        rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr ht0), ite_eq_left hth.le]
      have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
      have ht_sq_le : t ^ 2 ≤ 1 / 2 := by
        rw [← hhalf_sq]
        exact sq_le_sq₀ ht0.le (by positivity) |>.mpr hth.le
      rw [hval, hbv_01 (t ^ 2) ⟨ht_sq_pos.le, by linarith⟩, peanoBump_def,
        ite_eq_right (not_le.mpr ht_sq_pos), ite_eq_left ht_sq_le, Real.sqrt_sq ht0.le]
      refine (hasDerivAt_sq_real t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 hth] with s hs
      rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr hs.1), ite_eq_left hs.2.le]
    · have hval : peanoScalarSol (Real.sqrt 2 / 2) = 1 / 2 := by
        rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr (by positivity)),
          ite_eq_left le_rfl, hhalf_sq]
      have hsqrt_half : 2 * Real.sqrt (1 / 2) = Real.sqrt 2 := by
        rw [← hhalf_sq, Real.sqrt_sq (by positivity)]
        ring
      rw [hval, hbv_01 (1 / 2) ⟨by norm_num, by norm_num⟩, peanoBump_def,
        ite_eq_right (by norm_num), ite_eq_left le_rfl, hsqrt_half]
      refine hasDerivAt_of_left_right (g := fun s ↦ s ^ 2)
        (h := fun s ↦ 1 - (Real.sqrt 2 - s) ^ 2)
        (δ := Real.sqrt 2 / 4) (by positivity)
        (fun s hs ↦ by
          rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr (by linarith [hs.1])),
            ite_eq_left hs.2])
        (fun s hs ↦ by
          rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr (by linarith [hs.1]))]
          rcases hs.1.eq_or_lt with heq | hgt
          · rw [← heq, ite_eq_left le_rfl]
            linear_combination 2 * hhalf_sq
          · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left (by linarith [hs.2])])
        (by
          simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
            using hasDerivAt_sq_real (Real.sqrt 2 / 2))
        (by
          simpa only [show 2 * (Real.sqrt 2 - Real.sqrt 2 / 2) = Real.sqrt 2 by ring]
            using hasDerivAt_one_sub_sq_sub (Real.sqrt 2) (Real.sqrt 2 / 2))
    · rcases lt_trichotomy t (Real.sqrt 2) with hts | rfl | hts
      · have hval : peanoScalarSol t = 1 - (Real.sqrt 2 - t) ^ 2 := by
          rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr ht0),
            ite_eq_right (not_le.mpr hth), ite_eq_left hts]
        have hdiff_pos : 0 < Real.sqrt 2 - t := sub_pos.mpr hts
        have hdiff_lt : Real.sqrt 2 - t < Real.sqrt 2 / 2 := by linarith
        have hsq_lt : (Real.sqrt 2 - t) ^ 2 < 1 / 2 := by
          rw [← hhalf_sq]
          exact sq_lt_sq₀ hdiff_pos.le (by positivity) |>.mpr hdiff_lt
        have hsq_pos : 0 < (Real.sqrt 2 - t) ^ 2 := sq_pos_of_pos hdiff_pos
        rw [hval, hbv_01 _ ⟨by linarith, by linarith⟩, peanoBump_def,
          ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_left (by linarith),
          show 1 - (1 - (Real.sqrt 2 - t) ^ 2) = (Real.sqrt 2 - t) ^ 2 by ring,
          Real.sqrt_sq hdiff_pos.le]
        refine (hasDerivAt_one_sub_sq_sub (Real.sqrt 2) t).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hth hts] with s hs
        rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr (by linarith [hs.1])),
          ite_eq_right (not_le.mpr hs.1), ite_eq_left hs.2]
      · have hval : peanoScalarSol (Real.sqrt 2) = 1 := by
          rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr hs2_pos),
            ite_eq_right (by linarith), ite_eq_right (lt_irrefl _)]
        rw [hval, hbv_01 1 ⟨zero_le_one, le_rfl⟩, peanoBump_def, ite_eq_right (by norm_num),
          ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
        refine hasDerivAt_of_left_right (g := fun s ↦ 1 - (Real.sqrt 2 - s) ^ 2)
          (h := fun _ ↦ 1) (δ := Real.sqrt 2 / 4) (by positivity)
          (fun s hs ↦ by
            rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr (by linarith [hs.1])),
              ite_eq_right (not_le.mpr (by linarith [hs.1]))]
            rcases hs.2.lt_or_eq with hlt | rfl
            · rw [ite_eq_left hlt]
            · rw [ite_eq_right (lt_irrefl _), sub_self]; norm_num)
          (fun s hs ↦ by
            rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr (by linarith [hs.1])),
              ite_eq_right (not_le.mpr (by linarith [hs.1])),
              ite_eq_right (not_lt.mpr hs.1)])
          (by
            simpa only [sub_self, mul_zero]
              using hasDerivAt_one_sub_sq_sub (Real.sqrt 2) (Real.sqrt 2))
          (hasDerivAt_const (Real.sqrt 2) 1)
      · have hval : peanoScalarSol t = 1 := by
          rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr ht0), ite_eq_right (by linarith),
            ite_eq_right (not_lt.mpr hts.le)]
        rw [hval, hbv_01 1 ⟨zero_le_one, le_rfl⟩, peanoBump_def, ite_eq_right (by norm_num),
          ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
        refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hts] with s hs
        rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr (hs2_pos.trans hs.out)),
          ite_eq_right (by linarith [hs.out]), ite_eq_right (not_lt.mpr hs.out.le)]

private lemma isNoncontinuable_top_of_global_scalar_ode
    (hcar : IsCaratheodoryOn peanoPeriodicField Set.univ)
    {x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hx_eq : ∀ t : ℝ, x t = realEuclid1Equiv ((x t).ofLp 0))
    (hx0 : (x 0).ofLp 0 = 0)
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ (x s).ofLp 0) (peanoPeriodicBV ((x t).ofLp 0)) t) :
    IsNoncontinuableFDESolIco peanoPeriodicField Set.univ 0 ⊤ 0 x := by
  let y : ℝ → ℝ := fun s ↦ (x s).ofLp 0
  have hy_cont : Continuous y := Differentiable.continuous fun t ↦ (hderiv t).differentiableAt
  have hx_cont : Continuous x := by
    have heq : x = fun t ↦ realEuclid1Equiv (y t) := funext hx_eq
    rw [heq]
    exact realEuclid1Equiv.toContinuousLinearEquiv.continuous.comp hy_cont
  rw [isNoncontinuableFDESolIco_def]
  refine ⟨?_, fun ⟨c, _, hlt, _⟩ ↦ not_top_lt hlt⟩
  rw [isCaratheodoryFDESolCurveIco_def]
  refine ⟨le_rfl, EReal.coe_lt_top 0, fun a ha _ ↦ ?_⟩
  rw [isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral isOpen_univ hcar]
  refine ⟨le_rfl, ha, hx_cont.continuousOn, ?_, fun _ ↦ trivial, fun t ht ↦ ?_⟩
  · refine ContinuousMap.ext fun θ ↦ ?_
    have hθ0 : (θ : ℝ) = 0 := le_antisymm θ.2.2 (by linarith [θ.2.1])
    rw [curveHistorySeg_apply, hθ0, add_zero, hx_eq 0, hx0, map_zero, ContinuousMap.zero_apply]
  · have hle_a : (0 : ℝ) ≤ 0 + a := by linarith
    have hcongr : EqOn
        (fun s : ℝ ↦ peanoPeriodicField
          (s, curveHistorySeg (r := 0) x (Set.projIcc 0 (0 + a) hle_a s)
            (hx_cont.continuousOn.mono (Set.Icc_subset_Icc
              (by linarith [(Set.projIcc 0 (0 + a) hle_a s).2.1])
              (Set.projIcc 0 (0 + a) hle_a s).2.2))))
        (fun s : ℝ ↦ realEuclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap
          (peanoPeriodicBV (y s)))
        (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]
      intro s hs
      have hs_a : s ∈ Set.Icc (0 : ℝ) (0 + a) := ⟨hs.1, hs.2.trans ht.2⟩
      have hp : Set.projIcc 0 (0 + a) hle_a s = ⟨s, hs_a⟩ := Set.projIcc_of_mem hle_a hs_a
      ext i
      fin_cases i
      simp only [peanoPeriodicField_apply, curveHistorySeg_apply, hp, add_zero, y]
      rfl
    rw [intervalIntegral.integral_congr hcongr]
    have hii : IntervalIntegrable (fun s : ℝ ↦ peanoPeriodicBV (y s)) volume 0 t :=
      (continuous_peanoPeriodicBV.comp hy_cont).intervalIntegrable (μ := volume) 0 t
    rw [ContinuousLinearMap.intervalIntegral_comp_comm
      realEuclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap hii]
    have hftc : ∫ s in (0 : ℝ)..t, peanoPeriodicBV (y s) = y t - y 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hii
    rw [hx_eq t, hx_eq 0]
    change realEuclid1Equiv (y t) = realEuclid1Equiv (y 0) +
      realEuclid1Equiv (∫ s in (0 : ℝ)..t, peanoPeriodicBV (y s))
    rw [hftc, ← map_add, add_sub_cancel]

/-- **Periodic bounded-variation non-uniqueness counterexample**: `peanoPeriodicBV` is continuous,
$2\pi$-periodic, and of bounded variation on $[0, 2\pi]$, yet the autonomous initial-value problem
$\dot{x}(t) = \mathrm{peanoPeriodicBV}(x(t))$, $x(0) = 0$ admits two distinct global $C^1$ (and
noncontinuable Carathéodory) solutions `peanoZeroSol` and `peanoNontrivialSol` on $[0, \infty)$
with $0 = x_1(\sqrt{2}) \ne x_2(\sqrt{2}) = 1$, precluding convergence of any single approximating
sequence to every solution. -/
theorem peanoPeriodicBV_counterexample :
    Continuous peanoPeriodicBV ∧
    Function.Periodic peanoPeriodicBV (2 * Real.pi) ∧
    BoundedVariationOn peanoPeriodicBV (Set.Icc 0 (2 * Real.pi)) ∧
    IsCaratheodoryOn peanoPeriodicField Set.univ ∧
    IsNoncontinuableFDESolIco peanoPeriodicField Set.univ 0 ⊤ 0 peanoZeroSol ∧
    ((peanoZeroSol 0).ofLp 0 = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ (peanoZeroSol s).ofLp 0)
          (peanoPeriodicBV ((peanoZeroSol t).ofLp 0)) t) ∧
    IsNoncontinuableFDESolIco peanoPeriodicField Set.univ 0 ⊤ 0 peanoNontrivialSol ∧
    ((peanoNontrivialSol 0).ofLp 0 = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ (peanoNontrivialSol s).ofLp 0)
          (peanoPeriodicBV ((peanoNontrivialSol t).ofLp 0)) t) ∧
    peanoZeroSol (Real.sqrt 2) ≠ peanoNontrivialSol (Real.sqrt 2) ∧
    ¬ ∃ u : ℕ → ℝ → EuclideanSpace ℝ (Fin 1),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
          IsNoncontinuableFDESolIco peanoPeriodicField Set.univ 0 ⊤ 0 x →
            Tendsto (fun n ↦ u n (Real.sqrt 2)) atTop (𝓝 (x (Real.sqrt 2))) := by
  have heval : Continuous (fun p : ℝ × HistorySpace 0 1 ↦
      p.2 ⟨0, Set.right_mem_Icc.mpr neg_zero.le⟩) :=
    (continuous_eval_const _).comp continuous_snd
  have hcont_field : Continuous peanoPeriodicField :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_peanoPeriodicBV.comp
        (realEuclid1Equiv.symm.toContinuousLinearEquiv.continuous.comp heval))
  have hcar : IsCaratheodoryOn peanoPeriodicField Set.univ :=
    IsCaratheodoryOn.of_continuousOn isOpen_univ hcont_field.continuousOn
  have hzero_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (peanoZeroSol s).ofLp 0)
        (peanoPeriodicBV ((peanoZeroSol t).ofLp 0)) t := fun t ↦ by
    have hb0 : peanoPeriodicBV 0 = 0 := by
      rw [peanoPeriodicBV_eq_peanoBump_on_Icc ⟨by norm_num, Real.two_pi_pos.le⟩,
        peanoBump_def, ite_eq_left le_rfl]
    simp only [peanoZeroSol_apply, WithLp.ofLp_zero, Pi.zero_apply, hb0]
    exact hasDerivAt_const t 0
  have hzero_max : IsNoncontinuableFDESolIco peanoPeriodicField Set.univ 0 ⊤ 0 peanoZeroSol :=
    isNoncontinuable_top_of_global_scalar_ode hcar
      (fun t ↦ by simp only [peanoZeroSol_apply, WithLp.ofLp_zero, Pi.zero_apply, map_zero])
      rfl hzero_deriv
  have hnontriv_0 : (peanoNontrivialSol 0).ofLp 0 = 0 := by
    change peanoScalarSol 0 = 0
    rw [peanoScalarSol_eq, ite_eq_left le_rfl]
  have hnontriv_max :
      IsNoncontinuableFDESolIco peanoPeriodicField Set.univ 0 ⊤ 0 peanoNontrivialSol :=
    isNoncontinuable_top_of_global_scalar_ode hcar
      (fun t ↦ (realEuclid1Equiv.right_inv (peanoNontrivialSol t)).symm)
      hnontriv_0 hasDerivAt_peanoScalarSol
  have hne_sqrt2 : peanoZeroSol (Real.sqrt 2) ≠ peanoNontrivialSol (Real.sqrt 2) := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hval1 : (peanoNontrivialSol (Real.sqrt 2)).ofLp 0 = 1 := by
      change peanoScalarSol (Real.sqrt 2) = 1
      rw [peanoScalarSol_eq, ite_eq_right (not_le.mpr hs2_pos), ite_eq_right (by linarith),
        ite_eq_right (lt_irrefl _)]
    rw [peanoZeroSol_apply, WithLp.ofLp_zero, Pi.zero_apply, hval1] at h0
    exact zero_ne_one h0
  have hno_seq : ¬ ∃ u : ℕ → ℝ → EuclideanSpace ℝ (Fin 1),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
        IsNoncontinuableFDESolIco peanoPeriodicField Set.univ 0 ⊤ 0 x →
          Tendsto (fun n ↦ u n (Real.sqrt 2)) atTop (𝓝 (x (Real.sqrt 2))) := by
    rintro ⟨u, hu⟩
    exact hne_sqrt2 (tendsto_nhds_unique (hu peanoZeroSol hzero_max)
      (hu peanoNontrivialSol hnontriv_max))
  exact ⟨continuous_peanoPeriodicBV, periodic_peanoPeriodicBV, boundedVariationOn_peanoPeriodicBV,
    hcar, hzero_max, ⟨rfl, fun t _ ↦ hzero_deriv t⟩,
    hnontriv_max, ⟨hnontriv_0, fun t _ ↦ hasDerivAt_peanoScalarSol t⟩,
    hne_sqrt2, hno_seq⟩

end Papers.arxiv_1703_10014
