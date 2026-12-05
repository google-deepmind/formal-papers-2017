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

public import Papers.arxiv_1703_10014.Errata
public import Papers.arxiv_1703_10014.FourierODEApplication

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intended-Domain Non-Vacuity Witnesses for Continuous Dependence and Fourier ODE Approximation

Concrete, non-degenerate witnesses verifying that all hypotheses of the main continuous-dependence
and Fourier-approximation theorems hold simultaneously on their intended function-space domains:

1. **Finite blow-up horizon Riccati family**
   (`Papers.arxiv_1703_10014.tendstoContinuously_riccatiSeqField`,
   `Papers.arxiv_1703_10014.witness_riccati_finite_horizon_nonvacuous`): connects
   `Papers.arxiv_1703_10014.riccatiSeqField`
   directly to `Papers.arxiv_1703_10014.TendstoContinuously` and instantiates
   `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde_finite` on $[0, a_k) \to [0, 1)$
   where
   $a_k = \frac{k + 1}{k + 2} < 1$ for every $k \in \mathbb{N}$.
2. **Infinite-dimensional retarded delay ($r = 1$, $N = 2$), time-discontinuous, non-uniformly
   bounded Carathéodory family** (`Papers.arxiv_1703_10014.delayedLimitField2D`,
   `Papers.arxiv_1703_10014.delayedSeqField2D`,
   `Papers.arxiv_1703_10014.witness_retarded_fde_r1_n2_nonvacuous`):
   instantiates `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde` on
   $C([-1, 0], \mathbb{R}^2)$ with genuine delay $\psi(-1)$, shifted starting times
   $\sigma_k = \frac{1}{k + 1} \to 0$, non-constant initial histories, time-discontinuous $f_k$,
   and $\sup_p \|f_k(p)\| = \infty$ as $k \to \infty$ (strictly beyond uniformly bounded $(f_k)$).
3. **Non-smooth $2\pi$-periodic bounded-variation Fourier ODE system**
   (`Papers.arxiv_1703_10014.witness_fourier_ode_absSinHalf_nonvacuous`): instantiates
   `Papers.arxiv_1703_10014.fourier_partial_sum_ode_approximation` on $f(y) = |\sin(y / 2)|$ (not
   in
   $C^1(\mathbb{R})$) with initial value $c = 1$ and non-constant unique global trajectory on
   $[0, \infty)$.

## Main declarations

* `Papers.arxiv_1703_10014.tendstoContinuously_riccatiSeqField`
* `Papers.arxiv_1703_10014.witness_riccati_finite_horizon_nonvacuous`
* `Papers.arxiv_1703_10014.delayedLimitField2D`,
  `Papers.arxiv_1703_10014.delayedLimitField2D_def`
* `Papers.arxiv_1703_10014.delayedSeqField2D`, `Papers.arxiv_1703_10014.delayedSeqField2D_def`
* `Papers.arxiv_1703_10014.delayedInitHistory2D`,
  `Papers.arxiv_1703_10014.delayedInitHistory2D_def`
* `Papers.arxiv_1703_10014.delayedSeqHistory2D`,
  `Papers.arxiv_1703_10014.delayedSeqHistory2D_def`
* `Papers.arxiv_1703_10014.witness_retarded_fde_r1_n2_nonvacuous`
* `Papers.arxiv_1703_10014.absSinHalf`, `Papers.arxiv_1703_10014.absSinHalf_def`,
  `Papers.arxiv_1703_10014.absSinHalf_apply`
* `Papers.arxiv_1703_10014.witness_fourier_ode_absSinHalf_nonvacuous`

## Source correspondence

* `main.tex` (`arXiv:1703.10014v1`):
  - Theorem 3.8 (lines 318–450) and Applications 3.9 (lines 453–479).

## Formalization Notes

* None beyond the items documented in `Papers/arxiv_1703_10014/Errata.lean`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1703_10014

/-! ### 1. Finite Blow-Up Horizon Witness (`riccatiSeqField`) -/

/-- The Riccati vector fields `riccatiSeqField k` converge continuously on
$\mathbb{R} \times C([0, 0], \mathbb{R}^1)$ to `riccatiLimitField`. -/
theorem tendstoContinuously_riccatiSeqField :
    TendstoContinuously riccatiSeqField riccatiLimitField :=
  tendstoContinuously_iff.mpr riccatiHorizon_counterexample.2.2.1

/-- Joint finite-horizon continuous-dependence witness: `riccatiSeqField` and `riccatiLimitField`
satisfy every hypothesis of `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde_finite`,
yielding
eventual sub-horizon exhaustion $a' < a_k$, varying-domain continuous convergence on
$[0, a_k) \to [0, 1)$, and uniform convergence on $[0, d]$ for all $0 \le d < 1$ while
$a_k < 1$ for every $k \in \mathbb{N}$. -/
theorem witness_riccati_finite_horizon_nonvacuous :
    TendstoContinuouslyOn riccatiSeqField riccatiLimitField Set.univ ∧
    (∀ k : ℕ, riccatiHorizon k < 1) ∧
    (∀ a' : ℝ, 0 < a' → a' < 1 → ∀ᶠ k in atTop, a' < riccatiHorizon k) ∧
    TendstoContinuouslyPartial
      (fun k ↦ Set.Ico 0 (riccatiHorizon k)) riccatiSeqSol
      (Set.Ico 0 1) riccatiLimitSol ∧
    ∀ d : ℝ, 0 ≤ d → d < 1 →
      (∀ᶠ k in atTop, Set.Icc 0 d ⊆ Set.Ico 0 (riccatiHorizon k)) ∧
      TendstoUniformlyOn riccatiSeqSol riccatiLimitSol atTop (Set.Icc 0 d) := by
  rcases riccatiHorizon_counterexample with
    ⟨hcar0, hcar_seq, _, hmax0, huniq0, hseq, _, _⟩
  have hcont_on : TendstoContinuouslyOn riccatiSeqField riccatiLimitField Set.univ :=
    tendstoContinuouslyOn_iff.mpr fun p₀ _ p _ hp ↦ tendstoContinuously_riccatiSeqField.tendsto hp
  have ha_pos : ∀ k : ℕ, 0 < riccatiHorizon k := fun k ↦ by
    rw [riccatiHorizon_def]
    positivity
  have hx_seq : ∀ k : ℕ, IsNoncontinuableFDESolIco (riccatiSeqField k) Set.univ 0
      ((0 + riccatiHorizon k : ℝ) : EReal) riccatiInitHistory (riccatiSeqSol k) := fun k ↦ by
    simpa only [zero_add] using (hseq k).1
  have hx0' : IsNoncontinuableFDESolIco riccatiLimitField Set.univ 0
      ((0 + 1 : ℝ) : EReal) riccatiInitHistory riccatiLimitSol := by
    simpa only [zero_add, EReal.coe_one] using hmax0
  have huniq0' : ∀ (c : EReal) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNoncontinuableFDESolIco riccatiLimitField Set.univ 0 c riccatiInitHistory y →
        c = ((0 + 1 : ℝ) : EReal) ∧
        Set.EqOn y riccatiLimitSol (halfOpenTrajDomain 0 0 ((0 + 1 : ℝ) : EReal)) := by
    intro c y hy
    simpa only [zero_add, EReal.coe_one] using huniq0 c y hy
  have hcd := continuous_dependence_retarded_fde_finite isOpen_univ hcar_seq hcar0 hcont_on
    tendsto_const_nhds tendsto_const_nhds one_pos ha_pos hx_seq hx0' huniq0'
  refine ⟨hcont_on, fun k ↦ (hseq k).2, hcd.1, ?_, ?_⟩
  · simpa only [sub_zero, zero_add] using hcd.2.1
  · intro d hd0 hd1
    have hsub0 : Set.Icc 0 d ⊆ Set.Ico (0 - 0) (0 + 1) := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hev_k : ∀ᶠ k in atTop, Set.Icc 0 d ⊆ Set.Ico (0 - 0) (0 + riccatiHorizon k) := by
      have ha' : 0 < (d + 1) / 2 := by linarith
      have ha'_lt : (d + 1) / 2 < 1 := by linarith
      filter_upwards [hcd.1 ((d + 1) / 2) ha' ha'_lt] with k hk t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hunif := hcd.2.2.1 0 d hsub0 hev_k
    exact ⟨by simpa only [sub_zero, zero_add] using hev_k, hunif⟩

/-! ### 2. Infinite-Dimensional Delay ($r = 1$, $N = 2$) Non-Uniformly Bounded Witness -/

private lemma negOneMemIcc : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨le_rfl, by norm_num⟩

private def negOnePt : Set.Icc (-1 : ℝ) 0 := ⟨-1, negOneMemIcc⟩

private def euclid2Vec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦ if i = 0 then a else b

@[simp]
private lemma euclid2Vec_ofLp_zero (a b : ℝ) : (euclid2Vec a b).ofLp 0 = a := rfl

@[simp]
private lemma euclid2Vec_ofLp_one (a b : ℝ) : (euclid2Vec a b).ofLp 1 = b := rfl

private lemma norm_euclid2Vec_zero_right (a : ℝ) : ‖euclid2Vec a 0‖ = |a| := by
  have hsq : ‖euclid2Vec a 0‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [euclid2Vec, Real.norm_eq_abs]
  nlinarith [norm_nonneg (euclid2Vec a 0), abs_nonneg a]

/-- Limit retarded vector field $f_0(t, \psi) = \psi(-1)$ on
$\mathbb{R} \times C([-1, 0], \mathbb{R}^2)$. -/
def delayedLimitField2D (p : ℝ × HistorySpace 1 2) : EuclideanSpace ℝ (Fin 2) :=
  p.2 ⟨-1, ⟨le_rfl, by norm_num⟩⟩

/-- Definitional unfolding of `Papers.arxiv_1703_10014.delayedLimitField2D`. -/
theorem delayedLimitField2D_def (p : ℝ × HistorySpace 1 2) :
    delayedLimitField2D p = p.2 ⟨-1, ⟨le_rfl, by norm_num⟩⟩ := by rfl

private def delayedPerturbScalar (k : ℕ) (t : ℝ) : ℝ :=
  Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ 1 / ((k : ℝ) + 1)) t +
    ((k : ℝ) + 1) * max 0 (1 - |t - ((k : ℝ) + 2)|)

/-- Approximating Carathéodory vector fields on $\mathbb{R} \times C([-1, 0], \mathbb{R}^2)$ with
delay $\psi(-1)$, a jump discontinuity at $t = 0$, and an escaping bump of height $k + 1$ at
$t = k + 2$. -/
def delayedSeqField2D (k : ℕ) (p : ℝ × HistorySpace 1 2) : EuclideanSpace ℝ (Fin 2) :=
  delayedLimitField2D p +
    (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
      if i = 0 then
        Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ 1 / ((k : ℝ) + 1)) p.1 +
          ((k : ℝ) + 1) * max 0 (1 - |p.1 - ((k : ℝ) + 2)|)
      else 0

/-- Definitional unfolding of `Papers.arxiv_1703_10014.delayedSeqField2D`. -/
theorem delayedSeqField2D_def (k : ℕ) (p : ℝ × HistorySpace 1 2) :
    delayedSeqField2D k p =
      delayedLimitField2D p +
        (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
          if i = 0 then
            Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ 1 / ((k : ℝ) + 1)) p.1 +
              ((k : ℝ) + 1) * max 0 (1 - |p.1 - ((k : ℝ) + 2)|)
          else 0 := by rfl

/-- Non-constant limit initial history $\varphi_0(\theta) = (1, \theta)$ in
$C([-1, 0], \mathbb{R}^2)$. -/
def delayedInitHistory2D : HistorySpace 1 2 where
  toFun θ := (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦ if i = 0 then 1 else (θ : ℝ)
  continuous_toFun :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact continuous_subtype_val)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.delayedInitHistory2D`. -/
theorem delayedInitHistory2D_def (θ : Set.Icc (-1 : ℝ) 0) :
    delayedInitHistory2D θ =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦ if i = 0 then 1 else (θ : ℝ) := by rfl

/-- Perturbed initial histories $\varphi_k(\theta) = (1 + \frac{1}{k + 1}, \theta)$ in
$C([-1, 0], \mathbb{R}^2)$. -/
def delayedSeqHistory2D (k : ℕ) : HistorySpace 1 2 where
  toFun θ := (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
    if i = 0 then 1 + 1 / ((k : ℝ) + 1) else (θ : ℝ)
  continuous_toFun :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact continuous_subtype_val)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.delayedSeqHistory2D`. -/
theorem delayedSeqHistory2D_def (k : ℕ) (θ : Set.Icc (-1 : ℝ) 0) :
    delayedSeqHistory2D k θ =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
        if i = 0 then 1 + 1 / ((k : ℝ) + 1) else (θ : ℝ) := by rfl

private lemma delayedSeqField2D_eq_add_vec (k : ℕ) (p : ℝ × HistorySpace 1 2) :
    delayedSeqField2D k p =
      delayedLimitField2D p + euclid2Vec (delayedPerturbScalar k p.1) 0 := rfl

private lemma abs_delayedPerturbScalar_le (k : ℕ) (t : ℝ) :
    |delayedPerturbScalar k t| ≤ 1 + ((k : ℝ) + 1) := by
  dsimp only [delayedPerturbScalar]
  have h1 : 0 ≤ Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ 1 / ((k : ℝ) + 1)) t := by
    by_cases ht : t ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem ht]; positivity
    · rw [Set.indicator_of_notMem ht]
  have h1_le : Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ 1 / ((k : ℝ) + 1)) t ≤ 1 := by
    by_cases ht : t ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem ht]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    · rw [Set.indicator_of_notMem ht]; exact zero_le_one
  have h2 : 0 ≤ max 0 (1 - |t - ((k : ℝ) + 2)|) := le_max_left _ _
  have h2_le : max 0 (1 - |t - ((k : ℝ) + 2)|) ≤ 1 :=
    max_le zero_le_one (by linarith [abs_nonneg (t - ((k : ℝ) + 2))])
  have hprod_le : ((k : ℝ) + 1) * max 0 (1 - |t - ((k : ℝ) + 2)|) ≤ (k : ℝ) + 1 := by
    nlinarith
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma continuous_delayedLimitField2D : Continuous delayedLimitField2D :=
  (continuous_eval_const negOnePt).comp continuous_snd

private lemma isCaratheodoryOn_delayedLimitField2D :
    IsCaratheodoryOn delayedLimitField2D Set.univ :=
  IsCaratheodoryOn.of_continuousOn isOpen_univ continuous_delayedLimitField2D.continuousOn

private lemma isCaratheodoryOn_delayedSeqField2D (k : ℕ) :
    IsCaratheodoryOn (delayedSeqField2D k) Set.univ := by
  rw [isCaratheodoryOn_def]
  refine ⟨fun φ ↦ ?_, fun t ↦ ?_, fun p _ ↦ ?_⟩
  · let dom := {t : ℝ | (t, φ) ∈ (Set.univ : Set (ℝ × HistorySpace 1 2))}
    have hm_ind : Measurable (fun t : dom ↦
        Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ 1 / ((k : ℝ) + 1)) (t : ℝ)) :=
      (measurable_const.indicator measurableSet_Ici).comp measurable_subtype_coe
    have hm_tent : Measurable (fun t : dom ↦
        ((k : ℝ) + 1) * max 0 (1 - |(t : ℝ) - ((k : ℝ) + 2)|)) :=
      (continuous_const.mul (continuous_const.max
        (continuous_const.sub (continuous_subtype_val.sub continuous_const).abs))).measurable
    have hm_sc : Measurable (fun t : dom ↦ delayedPerturbScalar k (t : ℝ)) :=
      Measurable.add hm_ind hm_tent
    have hm_vec : Measurable (fun t : dom ↦ euclid2Vec (delayedPerturbScalar k (t : ℝ)) 0) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp ?_
      rw [measurable_pi_iff]
      intro i
      fin_cases i
      · exact hm_sc
      · exact measurable_const
    change Measurable fun t : dom ↦
      φ negOnePt + euclid2Vec (delayedPerturbScalar k (t : ℝ)) 0
    exact measurable_const.add hm_vec
  · change ContinuousOn
      (fun φ : HistorySpace 1 2 ↦ φ negOnePt + euclid2Vec (delayedPerturbScalar k t) 0) _
    exact ((continuous_eval_const negOnePt).add continuous_const).continuousOn
  · let C : ℝ := ‖p.2‖ + 1 + (1 + ((k : ℝ) + 1))
    let m : ℝ → ℝ := Set.indicator (Set.Icc (p.1 - 1) (p.1 + 1)) fun _ ↦ C
    refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p one_pos, m,
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc,
      fun q hq ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
    have hq1 : q.1 ∈ Set.Icc (p.1 - 1) (p.1 + 1) := by
      have habs : |q.1 - p.1| < 1 := by simpa only [Real.dist_eq] using hq.1
      rw [abs_lt] at habs
      exact ⟨by linarith, by linarith⟩
    have hm_eq : m q.1 = C := Set.indicator_of_mem hq1 _
    rw [hm_eq, delayedSeqField2D_eq_add_vec]
    have hψ : ‖delayedLimitField2D q‖ ≤ ‖p.2‖ + 1 := by
      have hd : ‖q.2 - p.2‖ < 1 := by simpa only [dist_eq_norm] using hq.2
      have hle1 : ‖delayedLimitField2D q‖ ≤ ‖q.2‖ := ContinuousMap.norm_coe_le_norm q.2 _
      have hle2 := norm_sub_norm_le q.2 p.2
      linarith
    have hp_le : ‖euclid2Vec (delayedPerturbScalar k q.1) 0‖ ≤ 1 + ((k : ℝ) + 1) := by
      rw [norm_euclid2Vec_zero_right]
      exact abs_delayedPerturbScalar_le k q.1
    exact (norm_add_le _ _).trans (by dsimp only [C]; linarith)

private lemma not_continuous_delayedSeqField2D (k : ℕ) :
    ¬ Continuous (delayedSeqField2D k) := by
  intro hcont
  have hscalar : Continuous (fun t : ℝ ↦ (delayedSeqField2D k (t, 0)).ofLp 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
      (hcont.comp (continuous_id.prodMk continuous_const))
  have htend : Tendsto (fun n : ℕ ↦ (delayedSeqField2D k (-1 / ((n : ℝ) + 2), 0)).ofLp 0)
      atTop (𝓝 ((delayedSeqField2D k (0, 0)).ofLp 0)) := by
    have h_arg : Tendsto (fun n : ℕ ↦ -1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
        refine ⟨M, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
        have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
        nlinarith
      simpa only [neg_div, neg_zero] using hinv.neg
    exact (hscalar.tendsto 0).comp h_arg
  have h_neg : ∀ n : ℕ, (delayedSeqField2D k (-1 / ((n : ℝ) + 2), 0)).ofLp 0 = 0 := fun n ↦ by
    let t : ℝ := -1 / ((n : ℝ) + 2)
    have ht_neg : t < 0 := by
      dsimp only [t]
      rw [neg_div]
      exact neg_neg_of_pos (by positivity)
    have ht_gt : -1 < t := by
      dsimp only [t]
      rw [neg_div, neg_lt_neg_iff]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    have hind : Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ 1 / ((k : ℝ) + 1)) t = 0 :=
      Set.indicator_of_notMem (fun h ↦ not_lt_of_ge h ht_neg) _
    have htent : max 0 (1 - |t - ((k : ℝ) + 2)|) = 0 := by
      have habs : |t - ((k : ℝ) + 2)| = (k : ℝ) + 2 - t := by
        rw [abs_of_neg (by linarith), neg_sub]
      rw [habs]
      exact max_eq_left (by linarith)
    change (delayedSeqField2D k (t, 0)).ofLp 0 = 0
    have h0 : (delayedLimitField2D (t, 0)).ofLp 0 = 0 := rfl
    rw [delayedSeqField2D_eq_add_vec, PiLp.add_apply, h0, euclid2Vec_ofLp_zero,
      delayedPerturbScalar, hind, htent, mul_zero, add_zero, add_zero]
  have h_zero_val : (delayedSeqField2D k (0, 0)).ofLp 0 = 1 / ((k : ℝ) + 1) := by
    have hind : Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ 1 / ((k : ℝ) + 1)) 0 =
        1 / ((k : ℝ) + 1) :=
      Set.indicator_of_mem (Set.mem_Ici.mpr le_rfl) _
    have htent : max 0 (1 - |(0 : ℝ) - ((k : ℝ) + 2)|) = 0 := by
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      exact max_eq_left (by linarith)
    have h0 : (delayedLimitField2D (0, 0)).ofLp 0 = 0 := rfl
    rw [delayedSeqField2D_eq_add_vec, PiLp.add_apply, h0, euclid2Vec_ofLp_zero,
      delayedPerturbScalar, hind, htent, mul_zero, add_zero, zero_add]
  simp only [h_neg, h_zero_val] at htend
  have heq := tendsto_nhds_unique htend tendsto_const_nhds
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

private lemma not_uniformly_bounded_delayedSeqField2D :
    ¬ ∃ M : ℝ, ∀ k : ℕ, ∀ p : ℝ × HistorySpace 1 2, ‖delayedSeqField2D k p‖ ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hval : delayedSeqField2D k ((k : ℝ) + 2, 0) =
      euclid2Vec (1 / ((k : ℝ) + 1) + ((k : ℝ) + 1)) 0 := by
    rw [delayedSeqField2D_eq_add_vec]
    have h0 : delayedLimitField2D ((k : ℝ) + 2, 0) = 0 := rfl
    rw [h0, zero_add]
    congr 1
    dsimp only [delayedPerturbScalar]
    have hmem : ((k : ℝ) + 2) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
    rw [Set.indicator_of_mem hmem]
    simp only [sub_self, abs_zero, sub_zero, max_eq_right zero_le_one, mul_one]
  have hnorm : (k : ℝ) + 1 ≤ ‖delayedSeqField2D k ((k : ℝ) + 2, 0)‖ := by
    rw [hval, norm_euclid2Vec_zero_right, abs_of_pos (by positivity)]
    have hdiv_nn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  linarith [hM k ((k : ℝ) + 2, 0)]

private lemma tendstoContinuouslyOn_delayedSeqField2D :
    TendstoContinuouslyOn delayedSeqField2D delayedLimitField2D Set.univ := by
  rw [tendstoContinuouslyOn_iff]
  intro p₀ _ p _ hp
  have hlim_base : Tendsto (fun k ↦ delayedLimitField2D (p k)) atTop
      (𝓝 (delayedLimitField2D p₀)) :=
    (continuous_delayedLimitField2D.tendsto p₀).comp hp
  have hlim_sc : Tendsto (fun k ↦ delayedPerturbScalar k (p k).1) atTop (𝓝 0) := by
    have hp1 : Tendsto (fun k ↦ (p k).1) atTop (𝓝 p₀.1) :=
      (continuous_fst.tendsto p₀).comp hp
    have hev_lt : ∀ᶠ (k : ℕ) in atTop, (p k).1 < p₀.1 + 1 :=
      hp1.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt p₀.1
    have hev_tent : ∀ᶠ (k : ℕ) in atTop,
        ((k : ℝ) + 1) * max 0 (1 - |(p k).1 - ((k : ℝ) + 2)|) = 0 := by
      filter_upwards [hev_lt, eventually_ge_atTop K₀] with k hk_lt hk_ge
      have hK_le : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
      have habs : |(p k).1 - ((k : ℝ) + 2)| = (k : ℝ) + 2 - (p k).1 := by
        rw [abs_of_neg (by linarith), neg_sub]
      rw [habs, max_eq_left (by linarith), mul_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / ε)
    filter_upwards [hev_tent, eventually_ge_atTop K₁] with k htent hk₁
    dsimp only [delayedPerturbScalar]
    rw [htent, add_zero, Real.dist_eq, sub_zero]
    have hind_le : |Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ 1 / ((k : ℝ) + 1)) (p k).1| ≤
        1 / ((k : ℝ) + 1) := by
      by_cases hm : (p k).1 ∈ Set.Ici (0 : ℝ)
      · rw [Set.indicator_of_mem hm, abs_of_pos (by positivity)]
      · rw [Set.indicator_of_notMem hm, abs_zero]; positivity
    have hlt_ε : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (K₁ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₁
      have hle : (K₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk₁
      nlinarith
    exact lt_of_le_of_lt hind_le hlt_ε
  have hlim_vec : Tendsto (fun k ↦ euclid2Vec (delayedPerturbScalar k (p k).1) 0) atTop (𝓝 0) := by
    have he0 : euclid2Vec 0 0 = 0 := by ext i; fin_cases i <;> rfl
    rw [← he0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto
      (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 0) |>.comp ?_
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact hlim_sc
    · exact tendsto_const_nhds
  simpa only [delayedSeqField2D_eq_add_vec, add_zero] using hlim_base.add hlim_vec

private lemma horizon_eq_top_of_unit_delay_bound
    {F : ℝ × HistorySpace 1 2 → EuclideanSpace ℝ (Fin 2)}
    (hcar : IsCaratheodoryOn F Set.univ)
    {C : ℝ} (hC : 0 ≤ C)
    (hF_le : ∀ p : ℝ × HistorySpace 1 2, ‖F p‖ ≤ ‖p.2 ⟨-1, negOneMemIcc⟩‖ + C)
    {σ : ℝ} {b : EReal} {φ : HistorySpace 1 2} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsNoncontinuableFDESolIco F Set.univ σ b φ x) :
    b = ⊤ := by
  by_contra hne_top
  have hσb : (σ : EReal) < b := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx.sol).2.1
  have hne_bot : b ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe σ) hσb)
  lift b to ℝ using ⟨hne_top, hne_bot⟩ with βend
  rw [EReal.coe_lt_coe_iff] at hσb
  have hinit_bound : ∀ t ∈ Set.Icc (σ - 1) σ, ‖x t‖ ≤ ‖φ‖ := by
    obtain ⟨w, hw1, hw2⟩ := exists_between hσb
    have ha_pos : 0 < w - σ := sub_pos.mpr hw1
    have hw_lt : ((σ + (w - σ) : ℝ) : EReal) < (βend : EReal) := by
      simpa only [add_sub_cancel] using EReal.coe_lt_coe_iff.mpr hw2
    have hsol_w := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx.sol).2.2 (w - σ) ha_pos hw_lt
    rcases (isCaratheodoryFDESolCurveOn_def _ _ _ _ _ _ ▸ hsol_w) with ⟨_, _, _, hinit, _⟩
    intro t ht
    have hθ : t - σ ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have happ := DFunLike.congr_fun hinit ⟨t - σ, hθ⟩
    rw [curveHistorySeg_apply, show σ + (t - σ) = t by ring] at happ
    rw [happ]
    exact ContinuousMap.norm_coe_le_norm φ ⟨t - σ, hθ⟩
  have hstep : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℝ, σ - 1 ≤ t → t < min βend (σ + (m : ℝ)) → ‖x t‖ ≤ B := by
    intro m
    induction m with
    | zero =>
      refine ⟨‖φ‖, norm_nonneg φ, fun t ht1 ht2 ↦ ?_⟩
      rw [Nat.cast_zero, add_zero, min_eq_right hσb.le] at ht2
      exact hinit_bound t ⟨ht1, ht2.le⟩
    | succ m ih =>
      rcases ih with ⟨Bm, hBm_nn, hBm⟩
      let B' : ℝ := max ‖φ‖ (‖x σ‖ + ((m : ℝ) + 1) * (Bm + C))
      refine ⟨B', le_trans (norm_nonneg φ) (le_max_left _ _), fun t ht1 ht2 ↦ ?_⟩
      rcases le_or_gt t σ with htσ | htσ
      · exact (hinit_bound t ⟨ht1, htσ⟩).trans (le_max_left _ _)
      · have ht_β : t < βend := lt_of_lt_of_le ht2 (min_le_left _ _)
        have ht_m1 : t < σ + ((m : ℝ) + 1) := by
          simpa only [Nat.cast_succ] using lt_of_lt_of_le ht2 (min_le_right _ _)
        obtain ⟨g, _, hg_eq, hx_int⟩ :=
          eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco isOpen_univ hcar hx.sol
            le_rfl htσ.le (EReal.coe_lt_coe_iff.mpr ht_β)
        have hg_bound : ∀ s ∈ Set.Icc σ t, ‖g s‖ ≤ Bm + C := fun s hs ↦ by
          rw [hg_eq s hs]
          have h1 := hF_le (s, halfOpenHistorySeg hx.sol s
            ⟨hs.1, EReal.coe_lt_coe_iff.mpr (lt_of_le_of_lt hs.2 ht_β)⟩)
          rw [halfOpenHistorySeg_apply] at h1
          have hs_prev : s + (-1 : ℝ) < min βend (σ + (m : ℝ)) :=
            lt_min (by linarith [hs.2]) (by linarith [hs.2])
          have hs_low : σ - 1 ≤ s + (-1 : ℝ) := by linarith [hs.1]
          exact h1.trans (by linarith [hBm (s + (-1 : ℝ)) hs_low hs_prev])
        have hint_le : ‖∫ s in σ..t, g s‖ ≤ (Bm + C) * (t - σ) := by
          have hraw : ‖∫ s in σ..t, g s‖ ≤ (Bm + C) * |t - σ| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
            rw [Set.uIoc_of_le htσ.le] at hs
            exact hg_bound s ⟨hs.1.le, hs.2⟩
          rwa [abs_of_pos (sub_pos.mpr htσ)] at hraw
        have hxt_eq : x t = x σ + ∫ s in σ..t, g s := eq_add_of_sub_eq' hx_int
        have hxt_le : ‖x t‖ ≤ ‖x σ‖ + ((m : ℝ) + 1) * (Bm + C) := by
          rw [hxt_eq]
          have htri := norm_add_le (x σ) (∫ s in σ..t, g s)
          have hmul : (Bm + C) * (t - σ) ≤ ((m : ℝ) + 1) * (Bm + C) := by nlinarith
          linarith
        exact hxt_le.trans (le_max_right _ _)
  obtain ⟨M_step, hM_step⟩ := exists_nat_gt (βend - σ)
  obtain ⟨B, _, hB⟩ := hstep M_step
  have hmin_eq : min βend (σ + (M_step : ℝ)) = βend := min_eq_left (by linarith)
  rw [hmin_eq] at hB
  have hbdd_F : ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (βend : EReal)),
      ‖F (t, halfOpenHistorySeg hx.sol t ht)‖ ≤ B + C := fun t ht ↦ by
    have ht_β : t < βend := EReal.coe_lt_coe_iff.mp ht.2
    have h1 := hF_le (t, halfOpenHistorySeg hx.sol t ht)
    rw [halfOpenHistorySeg_apply] at h1
    exact h1.trans (by linarith [hB (t + (-1 : ℝ)) (by linarith [ht.1]) (by linarith)])
  obtain ⟨ψ, ⟨_, hnot_D⟩, _⟩ :=
    exists_tendsto_closure_diff_of_bdd_along_of_isNoncontinuableFDESolIco
      isOpen_univ hcar hx hbdd_F
  exact hnot_D (Set.mem_univ _)

private lemma unique_delayedLimitField2D_on_Icc {a : ℝ} (ha : 0 < a)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy₁ : IsCaratheodoryFDESolCurveOn delayedLimitField2D Set.univ 0 a delayedInitHistory2D y₁)
    (hy₂ : IsCaratheodoryFDESolCurveOn delayedLimitField2D Set.univ 0 a delayedInitHistory2D y₂) :
    Set.EqOn y₁ y₂ (Set.Icc (-1 : ℝ) a) := by
  have hy₁_int := (isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral
    isOpen_univ isCaratheodoryOn_delayedLimitField2D).mp hy₁
  have hy₂_int := (isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral
    isOpen_univ isCaratheodoryOn_delayedLimitField2D).mp hy₂
  rcases hy₁_int with ⟨_, _, hy₁_c, hy₁_init, _, hy₁_eq⟩
  rcases hy₂_int with ⟨_, _, hy₂_c, hy₂_init, _, hy₂_eq⟩
  have h_init_eq : ∀ t ∈ Set.Icc (-1 : ℝ) 0, y₁ t = y₂ t := fun t ht ↦ by
    have h1 := DFunLike.congr_fun hy₁_init ⟨t, ht⟩
    have h2 := DFunLike.congr_fun hy₂_init ⟨t, ht⟩
    rw [curveHistorySeg_apply, zero_add] at h1 h2
    exact h1.trans h2.symm
  have hle_a : (0 : ℝ) ≤ 0 + a := by linarith
  have hstep : ∀ m : ℕ, ∀ t ∈ Set.Icc (-1 : ℝ) (min a (m : ℝ)), y₁ t = y₂ t := by
    intro m
    induction m with
    | zero =>
      intro t ht
      rw [Nat.cast_zero, min_eq_right ha.le] at ht
      exact h_init_eq t ht
    | succ m ih =>
      intro t ht
      rcases le_or_gt t 0 with ht0 | ht0
      · exact h_init_eq t ⟨ht.1, ht0⟩
      · have ht_a : t ≤ a := ht.2.trans (min_le_left _ _)
        have ht_m1 : t ≤ (m : ℝ) + 1 := by
          simpa only [Nat.cast_succ] using ht.2.trans (min_le_right _ _)
        have h0_eq : y₁ 0 = y₂ 0 := h_init_eq 0 ⟨by norm_num, le_rfl⟩
        rw [hy₁_eq t ⟨ht0.le, by linarith⟩, hy₂_eq t ⟨ht0.le, by linarith⟩, h0_eq]
        congr 1
        refine intervalIntegral.integral_congr ?_
        rw [Set.uIcc_of_le ht0.le]
        intro s hs
        have hs_a : s ∈ Set.Icc (0 : ℝ) (0 + a) := ⟨hs.1, by linarith [hs.2]⟩
        have hp : Set.projIcc 0 (0 + a) hle_a s = ⟨s, hs_a⟩ := Set.projIcc_of_mem hle_a hs_a
        change delayedLimitField2D (s, _) = delayedLimitField2D (s, _)
        simp only [delayedLimitField2D_def, hp, curveHistorySeg_apply]
        exact ih (s + (-1 : ℝ))
          ⟨by linarith [hs.1], le_min (by linarith [hs.2]) (by linarith [hs.2])⟩
  obtain ⟨M_step, hM_step⟩ := exists_nat_gt a
  have hmin_eq : min a (M_step : ℝ) = a := min_eq_left hM_step.le
  intro t ht
  exact hstep M_step t (by rwa [hmin_eq])

/-- **Infinite-dimensional ($r = 1$, $N = 2$), time-discontinuous, non-uniformly-bounded witness**
for `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde`: `delayedSeqField2D` is
discontinuous in
$(t, \psi)$ for every $k$ and unbounded in supremum norm as $k \to \infty$, yet satisfies all
Carathéodory and continuous-convergence hypotheses on $\mathbb{R} \times C([-1, 0], \mathbb{R}^2)$
with perturbed initial times $\sigma_k = \frac{1}{k + 1} \to 0$ and histories
$\varphi_k \to \varphi_0$, yielding varying-domain continuous convergence and compact uniform
convergence to a non-constant unique global limit trajectory $x_0$. -/
theorem witness_retarded_fde_r1_n2_nonvacuous :
    (∀ k : ℕ, IsCaratheodoryOn (delayedSeqField2D k) Set.univ ∧
      ¬ Continuous (delayedSeqField2D k)) ∧
    (¬ ∃ M : ℝ, ∀ k : ℕ, ∀ p : ℝ × HistorySpace 1 2, ‖delayedSeqField2D k p‖ ≤ M) ∧
    IsCaratheodoryOn delayedLimitField2D Set.univ ∧
    TendstoContinuouslyOn delayedSeqField2D delayedLimitField2D Set.univ ∧
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) ∧
    Tendsto delayedSeqHistory2D atTop (𝓝 delayedInitHistory2D) ∧
    ∃ (x : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)) (x₀ : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ k : ℕ, IsNoncontinuableFDESolIco (delayedSeqField2D k) Set.univ
        (1 / ((k : ℝ) + 1)) ⊤ (delayedSeqHistory2D k) (x k)) ∧
      IsNoncontinuableFDESolIco delayedLimitField2D Set.univ 0 ⊤ delayedInitHistory2D x₀ ∧
      (∀ (c : EReal) (y : ℝ → EuclideanSpace ℝ (Fin 2)),
        IsNoncontinuableFDESolIco delayedLimitField2D Set.univ 0 c delayedInitHistory2D y →
          c = ⊤ ∧ Set.EqOn y x₀ (halfOpenTrajDomain 0 1 ⊤)) ∧
      x₀ 1 ≠ x₀ 0 ∧
      TendstoContinuouslyPartial
        (fun k : ℕ ↦ Set.Ici (1 / ((k : ℝ) + 1) - 1)) x (Set.Ici (-1 : ℝ)) x₀ ∧
      ∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn x x₀ atTop (Set.Icc 0 T) := by
  have hσ_tend : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    have hMk : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    nlinarith
  have hφ_tend : Tendsto delayedSeqHistory2D atTop (𝓝 delayedInitHistory2D) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hσ_tend ε hε] with k hk
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun θ ↦ ?_
    have hdiff : delayedSeqHistory2D k θ - delayedInitHistory2D θ =
        euclid2Vec (1 / ((k : ℝ) + 1)) 0 := by
      ext i
      fin_cases i
      · simp [delayedSeqHistory2D_def, delayedInitHistory2D_def, euclid2Vec]
      · simp [delayedSeqHistory2D_def, delayedInitHistory2D_def, euclid2Vec]
    rw [ContinuousMap.sub_apply, hdiff, norm_euclid2Vec_zero_right]
    simpa only [Real.dist_eq, sub_zero] using hk
  have hex_k : ∀ k : ℕ, ∃ xk : ℝ → EuclideanSpace ℝ (Fin 2),
      IsNoncontinuableFDESolIco (delayedSeqField2D k) Set.univ
        (1 / ((k : ℝ) + 1)) ⊤ (delayedSeqHistory2D k) xk := fun k ↦ by
    obtain ⟨bk, xk, hxk⟩ := exists_isNoncontinuableFDESolIco isOpen_univ
      (isCaratheodoryOn_delayedSeqField2D k) zero_le_one
      (Set.mem_univ (1 / ((k : ℝ) + 1), delayedSeqHistory2D k))
    have hbk : bk = ⊤ := horizon_eq_top_of_unit_delay_bound (isCaratheodoryOn_delayedSeqField2D k)
      (C := 1 + ((k : ℝ) + 1)) (by positivity)
      (fun p ↦ by
        rw [delayedSeqField2D_eq_add_vec]
        have h1 : ‖delayedLimitField2D p‖ = ‖p.2 ⟨-1, negOneMemIcc⟩‖ := rfl
        have h2 : ‖euclid2Vec (delayedPerturbScalar k p.1) 0‖ ≤ 1 + ((k : ℝ) + 1) := by
          rw [norm_euclid2Vec_zero_right]
          exact abs_delayedPerturbScalar_le k p.1
        exact (norm_add_le _ _).trans (by linarith))
      hxk
    subst hbk
    exact ⟨xk, hxk⟩
  choose x hx using hex_k
  obtain ⟨b₀, x₀, hx₀_raw⟩ := exists_isNoncontinuableFDESolIco isOpen_univ
    isCaratheodoryOn_delayedLimitField2D zero_le_one (Set.mem_univ (0, delayedInitHistory2D))
  have hb₀ : b₀ = ⊤ := horizon_eq_top_of_unit_delay_bound isCaratheodoryOn_delayedLimitField2D
    (C := 0) le_rfl (fun p ↦ by simp [delayedLimitField2D_def]) hx₀_raw
  subst hb₀
  have huniq₀ : ∀ (c : EReal) (y : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsNoncontinuableFDESolIco delayedLimitField2D Set.univ 0 c delayedInitHistory2D y →
        c = ⊤ ∧ Set.EqOn y x₀ (halfOpenTrajDomain 0 1 ⊤) := by
    intro c y hy
    have hc : c = ⊤ := horizon_eq_top_of_unit_delay_bound isCaratheodoryOn_delayedLimitField2D
      (C := 0) le_rfl (fun p ↦ by simp [delayedLimitField2D_def]) hy
    subst hc
    refine ⟨rfl, fun t ht ↦ ?_⟩
    have ht' := (mem_halfOpenTrajDomain_iff (EReal.coe_lt_top 0)).mp ht
    let a : ℝ := max 1 (t + 1)
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hy_on := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hy.sol).2.2 a ha_pos
      (EReal.coe_lt_top _)
    have hx₀_on := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx₀_raw.sol).2.2 a ha_pos
      (EReal.coe_lt_top _)
    exact unique_delayedLimitField2D_on_Icc ha_pos hy_on hx₀_on
      ⟨by linarith [ht'.1], le_trans (by linarith) (le_max_right _ _)⟩
  have hx₀_nonconst : x₀ 1 ≠ x₀ 0 := by
    intro heq
    have hx₀_on1 := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx₀_raw.sol).2.2 1 one_pos
      (EReal.coe_lt_top _)
    rcases (isCaratheodoryFDESolCurveOn_def _ _ _ _ _ _ ▸ hx₀_on1) with
      ⟨_, _, _, hx₀_init, _⟩
    have h_hist : ∀ u ∈ Set.Icc (-1 : ℝ) 0, (x₀ u).ofLp 0 = 1 := fun u hu ↦ by
      have happ := DFunLike.congr_fun hx₀_init ⟨u, hu⟩
      rw [curveHistorySeg_apply, zero_add] at happ
      rw [happ, delayedInitHistory2D_def]
      rfl
    obtain ⟨g, hg_int, hg_eq, hx₀_diff⟩ :=
      eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco isOpen_univ
        isCaratheodoryOn_delayedLimitField2D hx₀_raw.sol le_rfl zero_le_one (EReal.coe_lt_top 1)
    let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hii_g : IntervalIntegrable g volume 0 1 :=
      hg_int.mono_set (by rw [Set.uIcc_of_le zero_le_one]) |>.intervalIntegrable
    have hproj_int := ContinuousLinearMap.intervalIntegral_comp_comm proj0 hii_g
    have hcongr : EqOn (fun s ↦ proj0 (g s)) (fun _ ↦ (1 : ℝ)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro s hs
      dsimp only
      rw [hg_eq s hs]
      change (delayedLimitField2D (s, _)).ofLp 0 = 1
      rw [delayedLimitField2D_def, halfOpenHistorySeg_apply]
      exact h_hist (s + (-1 : ℝ)) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := congrArg proj0 hx₀_diff
    rw [heq, sub_self, map_zero, ← hproj_int, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
    exact zero_ne_one h1
  have hcd := continuous_dependence_retarded_fde isOpen_univ isCaratheodoryOn_delayedSeqField2D
    isCaratheodoryOn_delayedLimitField2D tendstoContinuouslyOn_delayedSeqField2D hσ_tend hφ_tend
    hx hx₀_raw huniq₀
  have hdom0 : halfOpenTrajDomain (0 : ℝ) 1 (⊤ : EReal) = Set.Ici (-1 : ℝ) := by
    ext t
    rw [mem_halfOpenTrajDomain_iff (EReal.coe_lt_top 0), zero_sub]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, EReal.coe_lt_top t⟩⟩
  have hdomk : ∀ k : ℕ,
      halfOpenTrajDomain (1 / ((k : ℝ) + 1)) 1 (⊤ : EReal) =
        Set.Ici (1 / ((k : ℝ) + 1) - 1) := fun k ↦ by
    ext t
    rw [mem_halfOpenTrajDomain_iff (EReal.coe_lt_top _)]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, EReal.coe_lt_top t⟩⟩
  refine ⟨fun k ↦ ⟨isCaratheodoryOn_delayedSeqField2D k, not_continuous_delayedSeqField2D k⟩,
    not_uniformly_bounded_delayedSeqField2D, isCaratheodoryOn_delayedLimitField2D,
    tendstoContinuouslyOn_delayedSeqField2D, hσ_tend, hφ_tend, x, x₀, hx, hx₀_raw, huniq₀,
    hx₀_nonconst, by simpa only [hdom0, hdomk] using hcd.2.1, fun T hT ↦ ?_⟩
  exact (hcd.2.2.2 0 T hT (by norm_num) (EReal.coe_lt_top T)).2

/-! ### 3. Non-Smooth Periodic Bounded-Variation Fourier ODE Witness (`absSinHalf`) -/

/-- Non-smooth `2π`-periodic function `f(y) = |sin(y / 2)|` used to instantiate autonomous
Fourier partial-sum ODE approximation outside `C¹(ℝ)`. -/
def absSinHalf (y : ℝ) : ℝ := |Real.sin (y / 2)|

/-- Definitional unfolding of `Papers.arxiv_1703_10014.absSinHalf`. -/
theorem absSinHalf_def (y : ℝ) : absSinHalf y = |Real.sin (y / 2)| := by rfl

@[simp, grind =]
theorem absSinHalf_apply (y : ℝ) : absSinHalf y = |Real.sin (y / 2)| := by rfl

private lemma abs_absSinHalf_sub_le (u v : ℝ) :
    |absSinHalf u - absSinHalf v| ≤ |u - v| := by
  rw [absSinHalf_apply, absSinHalf_apply]
  have h1 := abs_abs_sub_abs_le_abs_sub (Real.sin (u / 2)) (Real.sin (v / 2))
  have h2 := Real.abs_sin_sub_sin_le (u / 2) (v / 2)
  have h3 : |u / 2 - v / 2| = |u - v| / 2 := by
    have h2_abs : |(2 : ℝ)| = 2 := by norm_num
    rw [← sub_div, abs_div, h2_abs]
  linarith [abs_nonneg (u - v)]

private lemma continuous_absSinHalf : Continuous absSinHalf :=
  (Real.continuous_sin.comp (continuous_id.div_const 2)).abs

private lemma periodic_absSinHalf : Function.Periodic absSinHalf (2 * Real.pi) := fun y ↦ by
  rw [absSinHalf_apply, absSinHalf_apply, show (y + 2 * Real.pi) / 2 = y / 2 + Real.pi by ring,
    Real.sin_add_pi, abs_neg]

private lemma boundedVariationOn_absSinHalf :
    BoundedVariationOn absSinHalf (Set.Icc 0 (2 * Real.pi)) := by
  have hlip : LipschitzWith 1 absSinHalf :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_absSinHalf_sub_le u v
  have hid_bv : BoundedVariationOn (fun x : ℝ ↦ x) (Set.Icc 0 (2 * Real.pi)) :=
    (monotoneOn_id (s := Set.Icc 0 (2 * Real.pi))).boundedVariationOn fun x hx ↦ by
      dsimp only [id]
      rw [abs_of_nonneg hx.1]
      exact hx.2
  exact hlip.comp_boundedVariationOn hid_bv

private lemma not_differentiableAt_absSinHalf_zero : ¬ DifferentiableAt ℝ absSinHalf 0 := by
  intro hd
  have h0 := hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt
  have hsin0 : HasDerivAt Real.sin 1 0 := by
    simpa only [Real.cos_zero] using Real.hasDerivAt_sin 0
  have hsin := hasDerivAt_iff_tendsto_slope_zero.mp hsin0
  let w : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 2))
  let u : ℕ → ℝ := fun n ↦ 2 * w n
  have hw_lim : Tendsto w atTop (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M, fun n hn ↦ ?_⟩
    dsimp only [w]
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    nlinarith
  have hw_tend : Tendsto w atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hw_lim, Eventually.of_forall fun n ↦
        Set.mem_compl_singleton_iff.mpr (by dsimp only [w]; positivity)⟩
  have hu_tend : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [mul_zero] using hw_lim.const_mul 2,
       Eventually.of_forall fun n ↦
         Set.mem_compl_singleton_iff.mpr (by dsimp only [u, w]; positivity)⟩
  have hnu_tend : Tendsto (fun n ↦ -u n) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_zero, mul_zero] using (hw_lim.const_mul 2).neg,
       Eventually.of_forall fun n ↦
         Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (by dsimp only [u, w]; positivity))⟩
  have hpos_lim :
      Tendsto (fun n ↦ (u n)⁻¹ • (absSinHalf (0 + u n) - absSinHalf 0))
        atTop (𝓝 (deriv absSinHalf 0)) := h0.comp hu_tend
  have hneg_lim :
      Tendsto (fun n ↦ (-u n)⁻¹ • (absSinHalf (0 + -u n) - absSinHalf 0))
        atTop (𝓝 (deriv absSinHalf 0)) := h0.comp hnu_tend
  have hsin_lim :
      Tendsto (fun n ↦ (1 / 2 : ℝ) * ((w n)⁻¹ • (Real.sin (0 + w n) - Real.sin 0)))
        atTop (𝓝 ((1 / 2 : ℝ) * 1)) :=
    (hsin.comp hw_tend).const_mul (1 / 2)
  have hpos_eq :
      (fun n ↦ (u n)⁻¹ • (absSinHalf (0 + u n) - absSinHalf 0)) =
        fun n ↦ (1 / 2 : ℝ) * ((w n)⁻¹ • (Real.sin (0 + w n) - Real.sin 0)) := by
    ext n
    have hw_nn : 0 ≤ w n := by dsimp only [w]; positivity
    have hw_pi : w n ≤ Real.pi := by
      dsimp only [w]
      have hle1 : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [Real.two_le_pi]
    have hsin_nn : 0 ≤ Real.sin (w n) := Real.sin_nonneg_of_nonneg_of_le_pi hw_nn hw_pi
    have hhalf_u : u n / 2 = w n := by dsimp only [u]; ring
    simp only [zero_add, absSinHalf_apply, zero_div, Real.sin_zero, abs_zero, sub_zero,
      hhalf_u, abs_of_nonneg hsin_nn, smul_eq_mul]
    dsimp only [u]
    ring
  have hneg_eq :
      (fun n ↦ (-u n)⁻¹ • (absSinHalf (0 + -u n) - absSinHalf 0)) =
        fun n ↦ -((u n)⁻¹ • (absSinHalf (0 + u n) - absSinHalf 0)) := by
    ext n
    simp only [zero_add, absSinHalf_apply, neg_div, Real.sin_neg, abs_neg, zero_div,
      Real.sin_zero, abs_zero, sub_zero, smul_eq_mul, inv_neg, neg_mul]
  have hd_half : deriv absSinHalf 0 = 1 / 2 := by
    rw [hpos_eq] at hpos_lim
    simpa using tendsto_nhds_unique hpos_lim hsin_lim
  have hd_nhalf : deriv absSinHalf 0 = -(deriv absSinHalf 0) := by
    rw [hneg_eq] at hneg_lim
    exact tendsto_nhds_unique hneg_lim hpos_lim.neg
  linarith

private lemma norm_autonomousScalarField_sub_eq_abs (g : ℝ → ℝ)
    (p₁ p₂ : ℝ × HistorySpace (0 : ℝ) 1) :
    ‖autonomousScalarField g p₁ - autonomousScalarField g p₂‖ =
      |g (p₁.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0) - g (p₂.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0)| := by
  have hdiff : autonomousScalarField g p₁ - autonomousScalarField g p₂ =
      (g (p₁.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0) - g (p₂.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ 0)) •
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 : ℝ)) := by
    ext i
    simp [autonomousScalarField_apply]
  have hnorm_e0 : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (1 : ℝ))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [hdiff, norm_smul, Real.norm_eq_abs, hnorm_e0, mul_one]

/-- **Non-smooth $2\pi$-periodic bounded-variation Fourier ODE witness**: $f(y) = |\sin(y / 2)|$
is continuous, $2\pi$-periodic, and of bounded variation on $[0, 2\pi]$, yet is not differentiable
at $0$; nevertheless, for initial value $c = 1$ the autonomous initial-value problem
$\dot{x}(t) = |\sin(x(t) / 2)|$, $x(0) = 1$ admits a unique, non-constant global noncontinuable
solution $x_0$ on $[0, \infty)$ to which the Fourier-partial-sum trajectories $x_n$ converge
continuously on $[0, \infty)$ and uniformly on every $[0, T]$ ($0 \le T$). -/
theorem witness_fourier_ode_absSinHalf_nonvacuous :
    Continuous absSinHalf ∧
    Function.Periodic absSinHalf (2 * Real.pi) ∧
    BoundedVariationOn absSinHalf (Set.Icc 0 (2 * Real.pi)) ∧
    ¬ DifferentiableAt ℝ absSinHalf 0 ∧
    ∃ (x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)) (x₀ : ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ n : ℕ, IsNoncontinuableFDESolIco
        (autonomousScalarField (FourierSeries.realFourierPartialSum (2 * Real.pi) absSinHalf n))
        (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 ⊤ (scalarInitHistory 1) (x n)) ∧
      IsNoncontinuableFDESolIco (autonomousScalarField absSinHalf)
        (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 ⊤ (scalarInitHistory 1) x₀ ∧
      (∀ (b : EReal) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsNoncontinuableFDESolIco (autonomousScalarField absSinHalf)
          (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 b (scalarInitHistory 1) y →
          b = ⊤ ∧ Set.EqOn y x₀ (Set.Ici (0 : ℝ))) ∧
      x₀ 1 ≠ x₀ 0 ∧
      TendstoContinuouslyPartial (fun _ : ℕ ↦ Set.Ici (0 : ℝ)) x (Set.Ici (0 : ℝ)) x₀ ∧
      ∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn x x₀ atTop (Set.Icc 0 T) := by
  have hex_n : ∀ n : ℕ, ∃ xn : ℝ → EuclideanSpace ℝ (Fin 1),
      IsNoncontinuableFDESolIco
        (autonomousScalarField (FourierSeries.realFourierPartialSum (2 * Real.pi) absSinHalf n))
        (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 ⊤ (scalarInitHistory 1) xn := fun n ↦
    exists_isNoncontinuableFDESolIco_autonomousScalarField_periodic
      (FourierSeries.continuous_realFourierPartialSum (2 * Real.pi) absSinHalf n)
      (FourierSeries.realFourierPartialSum_periodic Real.two_pi_pos.ne' absSinHalf n) 1
  choose x hx using hex_n
  obtain ⟨x₀, hx₀⟩ := exists_isNoncontinuableFDESolIco_autonomousScalarField_periodic
    continuous_absSinHalf periodic_absSinHalf 1
  have hcar₀ : IsCaratheodoryOn (autonomousScalarField absSinHalf) Set.univ :=
    isCaratheodoryOn_autonomousScalarField continuous_absSinHalf
  have hx₀_uniq : ∀ (b : EReal) (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNoncontinuableFDESolIco (autonomousScalarField absSinHalf)
        (Set.univ : Set (ℝ × HistorySpace (0 : ℝ) 1)) 0 b (scalarInitHistory 1) y →
        b = ⊤ ∧ Set.EqOn y x₀ (Set.Ici (0 : ℝ)) := by
    intro b y hy
    have hb : b = ⊤ := horizon_eq_top_of_periodic_autonomousScalarField
      continuous_absSinHalf periodic_absSinHalf hy
    subst hb
    refine ⟨rfl, fun t ht ↦ ?_⟩
    let T : ℝ := t + 1
    have hT_pos : 0 < T := by dsimp only [T]; linarith [ht.out]
    have hy_on := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hy.sol).2.2 T hT_pos
      (EReal.coe_lt_top _)
    have hx₀_on := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx₀.sol).2.2 T hT_pos
      (EReal.coe_lt_top _)
    rcases (isCaratheodoryFDESolCurveOn_def _ _ _ _ _ _ ▸ hy_on) with ⟨_, _, hy_c, hy_init, _⟩
    rcases (isCaratheodoryFDESolCurveOn_def _ _ _ _ _ _ ▸ hx₀_on) with ⟨_, _, hx₀_c, hx₀_init, _⟩
    have h0_eq : y 0 = x₀ 0 := by
      have h1 := DFunLike.congr_fun hy_init ⟨0, ⟨by norm_num, le_rfl⟩⟩
      have h2 := DFunLike.congr_fun hx₀_init ⟨0, ⟨by norm_num, le_rfl⟩⟩
      rw [curveHistorySeg_apply, zero_add] at h1 h2
      exact h1.trans h2.symm
    let u : ℝ → ℝ := fun s ↦ ‖y s - x₀ s‖
    have hu_cont : ContinuousOn u (Set.Icc 0 T) := by
      have hy_c' : ContinuousOn y (Set.Icc 0 T) := by simpa only [sub_zero, zero_add] using hy_c
      have hx₀_c' : ContinuousOn x₀ (Set.Icc 0 T) := by simpa only [sub_zero, zero_add] using hx₀_c
      exact (hy_c'.sub hx₀_c').norm
    have hu_gron : ∀ s ∈ Set.Icc 0 T, u s ≤ 0 + ∫ τ in (0 : ℝ)..s, 1 * u τ := fun s hs ↦ by
      obtain ⟨gy, hgy_int, hgy_eq, hy_diff⟩ :=
        eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco isOpen_univ hcar₀ hy.sol
          le_rfl hs.1 (EReal.coe_lt_top s)
      obtain ⟨gx, hgx_int, hgx_eq, hx₀_diff⟩ :=
        eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco isOpen_univ hcar₀ hx₀.sol
          le_rfl hs.1 (EReal.coe_lt_top s)
      have hii_gy : IntervalIntegrable gy volume 0 s :=
        hgy_int.mono_set (by rw [Set.uIcc_of_le hs.1]) |>.intervalIntegrable
      have hii_gx : IntervalIntegrable gx volume 0 s :=
        hgx_int.mono_set (by rw [Set.uIcc_of_le hs.1]) |>.intervalIntegrable
      have hdiff : y s - x₀ s = ∫ τ in (0 : ℝ)..s, (gy τ - gx τ) := by
        have hsub : y s - x₀ s = (y s - y 0) - (x₀ s - x₀ 0) := by
          rw [h0_eq]; abel
        rw [hsub, hy_diff, hx₀_diff, intervalIntegral.integral_sub hii_gy hii_gx]
      dsimp only [u]
      rw [zero_add, hdiff]
      refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_
        (ContinuousOn.intervalIntegrable_of_Icc hs.1
          ((continuousOn_const.mul hu_cont).mono (Set.Icc_subset_Icc le_rfl hs.2)))
      exact Eventually.of_forall fun τ hτ ↦ by
        have hτ_icc : τ ∈ Set.Icc 0 s := ⟨hτ.1.le, hτ.2⟩
        rw [hgy_eq τ hτ_icc, hgx_eq τ hτ_icc, norm_autonomousScalarField_sub_eq_abs, one_mul]
        simp only [halfOpenHistorySeg_apply, add_zero]
        refine (abs_absSinHalf_sub_le (y τ 0) (x₀ τ 0)).trans ?_
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y τ - x₀ τ) 0
    have hu_le := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ zero_le_one) hu_gron t ⟨ht.out, by dsimp only [T]; linarith⟩
    rw [zero_mul] at hu_le
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hu_le)
  have hx₀_nonconst : x₀ 1 ≠ x₀ 0 := by
    intro heq
    have hx₀_on1 := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx₀.sol).2.2 1 one_pos
      (EReal.coe_lt_top _)
    rcases (isCaratheodoryFDESolCurveOn_def _ _ _ _ _ _ ▸ hx₀_on1) with
      ⟨_, _, hx₀_c, hx₀_init, _⟩
    have hx₀_0 : x₀ 0 0 = 1 := by
      have happ := DFunLike.congr_fun hx₀_init ⟨0, ⟨by norm_num, le_rfl⟩⟩
      rw [curveHistorySeg_apply, zero_add] at happ
      have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) happ
      simpa only [scalarInitHistory_apply] using hc0
    have hsin_pos : 0 < absSinHalf 1 := by
      rw [absSinHalf_apply]
      exact abs_pos.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by norm_num)
        (by linarith [Real.two_le_pi])))
    have hx₀_c' : ContinuousOn (fun s : ℝ ↦ absSinHalf (x₀ s 0)) (Set.Icc 0 1) := by
      have hc_vec : ContinuousOn x₀ (Set.Icc 0 1) := by simpa only [sub_zero, zero_add] using hx₀_c
      exact continuous_absSinHalf.comp_continuousOn
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn hc_vec)
    obtain ⟨δ, hδ_pos, hδ_gt⟩ := Metric.continuousWithinAt_iff.mp (hx₀_c' 0 ⟨le_rfl, zero_le_one⟩)
      (absSinHalf 1 / 2) (half_pos hsin_pos)
    let η : ℝ := min (1 / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ_pos)
    have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
    obtain ⟨gx, hgx_int, hgx_eq, hx₀_diff⟩ :=
      eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco isOpen_univ hcar₀ hx₀.sol
        le_rfl zero_le_one (EReal.coe_lt_top 1)
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hii_gx : IntervalIntegrable gx volume 0 1 :=
      hgx_int.mono_set (by rw [Set.uIcc_of_le zero_le_one]) |>.intervalIntegrable
    have hproj_int := ContinuousLinearMap.intervalIntegral_comp_comm proj0 hii_gx
    have hcongr : EqOn (fun s ↦ proj0 (gx s))
        (fun s ↦ absSinHalf (x₀ s 0)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro s hs
      dsimp only
      rw [hgx_eq s hs]
      change autonomousScalarField absSinHalf _ 0 = _
      simp [autonomousScalarField_apply, halfOpenHistorySeg_apply]
    have h1_coord := congrArg proj0 hx₀_diff
    rw [heq, sub_self, map_zero, ← hproj_int, intervalIntegral.integral_congr hcongr] at h1_coord
    have hint_zero : ∫ s in (0 : ℝ)..1, absSinHalf (x₀ s 0) = 0 := h1_coord.symm
    have hii1 : IntervalIntegrable (fun s ↦ absSinHalf (x₀ s 0)) volume 0 η :=
      ContinuousOn.intervalIntegrable_of_Icc hη_pos.le
        (hx₀_c'.mono (Set.Icc_subset_Icc le_rfl hη_le1))
    have hii2 : IntervalIntegrable (fun s ↦ absSinHalf (x₀ s 0)) volume η 1 :=
      ContinuousOn.intervalIntegrable_of_Icc hη_le1
        (hx₀_c'.mono (Set.Icc_subset_Icc hη_pos.le le_rfl))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hii1 hii2
    have hpart2_nn : 0 ≤ ∫ s in η..1, absSinHalf (x₀ s 0) :=
      intervalIntegral.integral_nonneg hη_le1 fun s _ ↦ by
        rw [absSinHalf_apply]
        exact abs_nonneg _
    have hpart1_ge : η * (absSinHalf 1 / 2) ≤
        ∫ s in (0 : ℝ)..η, absSinHalf (x₀ s 0) := by
      have hconst : η * (absSinHalf 1 / 2) = ∫ _ in (0 : ℝ)..η, (absSinHalf 1 / 2) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hη_pos.le intervalIntegrable_const hii1 fun s hs ↦ ?_
      have hs_δ : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos))
      have hd_val := hδ_gt ⟨hs.1, hs.2.trans hη_le1⟩ hs_δ
      rw [hx₀_0, Real.dist_eq] at hd_val
      linarith [(abs_lt.mp hd_val).1]
    have hpos_prod : 0 < η * (absSinHalf 1 / 2) := mul_pos hη_pos (half_pos hsin_pos)
    linarith
  have hf_approx := fourier_partial_sum_ode_approximation continuous_absSinHalf
    periodic_absSinHalf boundedVariationOn_absSinHalf hx hx₀ hx₀_uniq
  exact ⟨continuous_absSinHalf, periodic_absSinHalf, boundedVariationOn_absSinHalf,
    not_differentiableAt_absSinHalf_zero, x, x₀, hx, hx₀, hx₀_uniq, hx₀_nonconst,
    hf_approx.1, hf_approx.2⟩

end Papers.arxiv_1703_10014
