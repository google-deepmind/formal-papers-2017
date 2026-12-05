module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, "Asymptotic
   behavior for the radial eigenvalues of p-Laplacian in certain annular domains",
   arXiv:1705.05182v1, https://arxiv.org/abs/1705.05182v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LinearDirichlet
public import Papers.arxiv_1705_05182.RadialSpectrum

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Expanding-Annulus Asymptotics for Radial $p$-Laplacian Eigenvalues

This module formalizes Lin's expanding-annulus lemma and the main asymptotic eigenvalue theorems of
`main.tex` (`arXiv:1705.05182v1`) as $R \to +\infty$ on
$\Omega_{R, R + 1} \subset \mathbb{R}^N$ under standard Lean axioms.

## Main declarations
* `linAlpha`, `linEigenvalue`, `lin_unit_eigenvalue`, `lin_lemma`,
  `linEigenvalue_zero_eq_annularEigenvalue`, `linEigenvalue_zero_eq_radialPDEEigenvalue`.
* `tendstoUniformlyOn_annularWeight_of_endpoints`, `tendsto_qBarMinus_of_endpoints`,
  `tendsto_qBarPlus_of_endpoints`, `tendsto_annularEigenvalue_of_endpoints`,
  `tendsto_radialPDEEigenvalue_of_endpoints`.
* `tendsto_euler_atTop`, `tendsto_critWeight_zero_atTop`, `tendsto_critWeight_one_atTop`,
  `tendstoUniformlyOn_annularWeight_crit`, `theorem_1_2_i_qBar`, `unit_pLaplace_eigenvalue_eq`,
  `theorem_1_2_i`, `theorem_1_2_i_nat`.
* `pow_add_one_sub_pow_eq_geom_sum`, `tendsto_subcritWeight_two_zero_atTop`,
  `tendsto_subcritWeight_two_one_atTop`, `tendstoUniformlyOn_annularWeight_two`,
  `theorem_1_2_ii_qBar`, `unit_laplace_eigenvalue_eq`, `theorem_1_2_ii`.
* `subcritWeight_odd_dim_lt_one_zero`, `one_lt_subcritWeight_odd_dim_one`,
  `tendsto_subcritWeight_odd_dim_zero_atTop`, `tendsto_subcritWeight_odd_dim_one_atTop`,
  `tendstoUniformlyOn_annularWeight_odd_dim`, `section_3_qBar_tendsto`, `section_3_limit_eq`,
  `section_3_eigenvalue_tendsto`, `nonvacuity_crit_dim_three`, `nonvacuity_laplace_dim_three`,
  `nonvacuity_odd_dim_five`.

## Source correspondence
* `main.tex` (`arXiv:1705.05182v1`):
  - Lemma 1.1 (Lin 1995, Lemma A.1, L192–213): `linAlpha`, `linEigenvalue`, `lin_lemma`,
    `linEigenvalue_zero_eq_annularEigenvalue`, `linEigenvalue_zero_eq_radialPDEEigenvalue`.
  - Theorem 1.2(i) (Eqs. (1.9)–(1.11), L218–235, L323–391): `tendsto_euler_atTop`,
    `theorem_1_2_i_qBar`, `theorem_1_2_i`.
  - Theorem 1.2(ii) (Eqs. (1.12)–(1.14), L236–254, L393–481): `pow_add_one_sub_pow_eq_geom_sum`,
    `theorem_1_2_ii_qBar`, `theorem_1_2_ii`.
  - Section 3 (Eqs. (3.1)–(3.2), L487–553): `section_3_qBar_tendsto`, `section_3_limit_eq`,
    `section_3_eigenvalue_tendsto`.
-/

public section
noncomputable section
namespace Papers.arxiv_1705_05182
open Filter MeasureTheory ODE Real Set
open scoped Topology

/-! ### Section 1: Lin's Lemma and $p = 2$ Radial Consistency -/

/-- Angular separation parameter $\alpha_k = k(k + N - 2)$ on $S^{N-1}$. -/
def linAlpha (N k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) + (N : ℝ) - 2)

/-- Definitional unfolding of `linAlpha`. -/
theorem linAlpha_def (N k : ℕ) : linAlpha N k = (k : ℝ) * ((k : ℝ) + (N : ℝ) - 2) := by
  rw [linAlpha]

/-- Vanishing of the radial angular parameter $\alpha_0 = 0$ at $k = 0$. -/
@[simp, grind =]
theorem linAlpha_zero (N : ℕ) : linAlpha N 0 = 0 := by simp [linAlpha_def]

/-- Separated radial Dirichlet eigenvalue $\lambda_{k,j}(R, \overline{R})$ of
$\phi'' + \frac{N - 1}{r}\phi' - \frac{\alpha_k}{r^2}\phi = -\lambda \phi$. -/
def linEigenvalue (N k : ℕ) (R Rbar : ℝ) (j : ℕ) : ℝ :=
  ODE.radialLinearDirichletEig N (linAlpha N k) R Rbar j

/-- Definitional unfolding of `linEigenvalue`. -/
theorem linEigenvalue_def (N k : ℕ) (R Rbar : ℝ) (j : ℕ) :
    linEigenvalue N k R Rbar j = ODE.radialLinearDirichletEig N (linAlpha N k) R Rbar j := by
  rw [linEigenvalue]

/-- Exact evaluation $\lambda_j = (j\pi)^2$ of $\phi'' = -\lambda \phi$ on $(0, 1)$ ($j \ge 1$). -/
theorem lin_unit_eigenvalue {j : ℕ} (hj : 0 < j) :
    ODE.linearDirichletEig (fun _ ↦ 0) 0 1 j = ((j : ℝ) * Real.pi) ^ 2 := by
  rw [ODE.linearDirichletEig_zero zero_lt_one hj, sub_zero, div_one]

/-- Existence of a $C^2([R, \overline{R}])$ eigenfunction with $j - 1$ interior zeros for
`linEigenvalue N k R Rbar j` when $0 < R < \overline{R}$ and $j \ge 1$. -/
theorem linEigenvalue_spec (N k : ℕ) {R Rbar : ℝ} {j : ℕ} (hR : 0 < R) (hRbar : R < Rbar)
    (hj : 0 < j) :
    ∃ φ : ℝ → ℝ, ODE.IsRadialLinearDirichletEigenpair N (linAlpha N k) R Rbar j
      (linEigenvalue N k R Rbar j) φ := by
  rw [linEigenvalue_def]; exact ODE.radialLinearDirichletEig_spec N (linAlpha N k) hR hRbar hj

/-- Asymptotic convergence $\lim_{R \to +\infty} \lambda_{k,j}(R, R + 1) = (j\pi)^2$ of all
separated Dirichlet Laplacian eigenvalues on $(R, R + 1)$ ($N, k \in \mathbb{N}$, $j \ge 1$). -/
theorem lin_lemma (N k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun R : ℝ ↦ linEigenvalue N k R (R + 1) j) atTop
        (𝓝 (ODE.linearDirichletEig (fun _ ↦ 0) 0 1 j)) ∧
      Tendsto (fun R : ℝ ↦ linEigenvalue N k R (R + 1) j) atTop (𝓝 (((j : ℝ) * Real.pi) ^ 2)) := by
  have ht : Tendsto (fun R : ℝ ↦ linEigenvalue N k R (R + 1) j) atTop
      (𝓝 (((j : ℝ) * Real.pi) ^ 2)) := by
    simp only [linEigenvalue_def]; exact ODE.tendsto_radialLinearDirichletEig_atTop N _ hj
  exact ⟨by rwa [lin_unit_eigenvalue hj], ht⟩

/-- Consistency of `linEigenvalue N 0 R Rbar j` with `annularEigenvalue N 2 R Rbar j`. -/
theorem linEigenvalue_zero_eq_annularEigenvalue {N : ℕ} (hN : 2 ≤ N) {R Rbar : ℝ} (hR : 0 < R)
    (hRbar : R < Rbar) {j : ℕ} (hj : 1 ≤ j) :
    linEigenvalue N 0 R Rbar j = annularEigenvalue N 2 R Rbar j := by
  obtain ⟨φ, hφ⟩ := linEigenvalue_spec N 0 hR hRbar hj
  rw [linAlpha_zero, ODE.isRadialLinearDirichletEigenpair_iff] at hφ
  obtain ⟨_, hsol, hfin, hcard⟩ := hφ
  have hrad := (isRadialLinearDirichletSolOn_zero_iff_isRadialODESolOn (by omega) hR hRbar
    (ODE.isRadialLinearDirichletSolOn_iff.mp hsol).1).mp hsol
  have hode := (isRadialODEEigenpair_iff_isHalfLinearDirichletEigenpair hj).mp
    (isRadialODEEigenpair_iff.mpr ⟨hj, hrad, hfin, hcard⟩)
  rw [eq_radialODEEigenvalue_of_isHalfLinearDirichletEigenpair one_lt_two hR hRbar hj hode,
    annularEigenvalue_eq_radialODEEigenvalue one_lt_two (by exact_mod_cast hN) hR hRbar hj]

/-- Consistency of `linEigenvalue N 0 R Rbar j` with `radialPDEEigenvalue N 2 R Rbar j`. -/
theorem linEigenvalue_zero_eq_radialPDEEigenvalue {N : ℕ} (hN : 2 ≤ N) {R Rbar : ℝ} (hR : 0 < R)
    (hRbar : R < Rbar) {j : ℕ} (hj : 1 ≤ j) :
    linEigenvalue N 0 R Rbar j = radialPDEEigenvalue N 2 R Rbar j := by
  rw [linEigenvalue_zero_eq_annularEigenvalue hN hR hRbar hj,
    annularEigenvalue_eq_radialPDEEigenvalue one_lt_two (by exact_mod_cast hN) hR hRbar hj]

/-! ### Section 2: General Monotone-Weight Asymptotic Engine -/

private lemma abs_sub_one_le_max_endpoints {N : ℕ} {p R t : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (ht : t ∈ Icc 0 1) :
    |1 - annularWeight N p R (R + 1) t| ≤
      max |1 - annularWeight N p R (R + 1) 0| |1 - annularWeight N p R (R + 1) 1| := by
  obtain ⟨_, h0, h1⟩ := annularWeight_bounds_on_Icc hp hpN hR (lt_add_one R) ht
  have hm0 := le_max_left |1 - annularWeight N p R (R + 1) 0| |1 - annularWeight N p R (R + 1) 1|
  have hm1 := le_max_right |1 - annularWeight N p R (R + 1) 0| |1 - annularWeight N p R (R + 1) 1|
  exact abs_le.mpr ⟨by linarith [neg_abs_le (1 - annularWeight N p R (R + 1) 1)],
    by linarith [le_abs_self (1 - annularWeight N p R (R + 1) 0)]⟩

private lemma tendsto_max_endpoint_err {N : ℕ} {p : ℝ}
    (h0 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 0) atTop (𝓝 1))
    (h1 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 1) atTop (𝓝 1)) :
    Tendsto (fun R : ℝ ↦
      max |1 - annularWeight N p R (R + 1) 0| |1 - annularWeight N p R (R + 1) 1|) atTop (𝓝 0) := by
  have hm0 : Tendsto (fun R : ℝ ↦ |1 - annularWeight N p R (R + 1) 0|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, abs_sub_comm] using tendsto_iff_norm_sub_tendsto_zero.mp h0
  have hm1 : Tendsto (fun R : ℝ ↦ |1 - annularWeight N p R (R + 1) 1|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, abs_sub_comm] using tendsto_iff_norm_sub_tendsto_zero.mp h1
  simpa only [max_self] using hm0.max hm1

private lemma tendsto_unit_integral_of_abs_le {F : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hM : Tendsto M atTop (𝓝 0)) (hc : ∀ R > 0, ContinuousOn (F R) (Icc 0 1))
    (hbdd : ∀ R > 0, ∀ t ∈ Icc (0 : ℝ) 1, |F R t - 1| ≤ M R) :
    Tendsto (fun R ↦ ∫ t in (0 : ℝ)..1, F R t) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [show (∫ t in (0 : ℝ)..1, F R t) - 1 = ∫ t in (0 : ℝ)..1, (F R t - 1) by
    rw [intervalIntegral.integral_sub ((hc R hR).intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const]; simp]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M R)
      (f := fun t ↦ F R t - 1) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs]
        exact hbdd R hR t (Ioc_subset_Icc_self ht)

/-- Uniform convergence $\lim_{R \to +\infty} q_{R, R+1}(t) = 1$ on $[0, 1]$ from endpoint limits
$q(0) \to 1$ and $q(1) \to 1$ ($1 < p \le N$). -/
theorem tendstoUniformlyOn_annularWeight_of_endpoints {N : ℕ} {p : ℝ} (hp : 1 < p)
    (hpN : p ≤ (N : ℝ)) (h0 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 0) atTop (𝓝 1))
    (h1 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 1) atTop (𝓝 1)) :
    TendstoUniformlyOn (fun R t ↦ annularWeight N p R (R + 1) t) (fun _ ↦ 1) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_max_endpoint_err h0 h1).eventually (gt_mem_nhds hε)] with R hR hM t ht
  exact Real.dist_eq _ _ ▸ (abs_sub_one_le_max_endpoints hp hpN hR ht).trans_lt hM

/-- Convergence $\lim_{R \to +\infty} \bar{q}_-(R, R + 1) = 1$ from endpoint limits $q(0), q(1)
\to 1$ ($1 < p \le N$). -/
theorem tendsto_qBarMinus_of_endpoints {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (h0 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 0) atTop (𝓝 1))
    (h1 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 1) atTop (𝓝 1)) :
    Tendsto (fun R : ℝ ↦ qBarMinus N p R (R + 1)) atTop (𝓝 1) := by
  simp only [qBarMinus_eq_integral_abs]
  refine tendsto_unit_integral_of_abs_le (tendsto_max_endpoint_err h0 h1) (fun R hR ↦
    (((continuousOn_const.add (continuousOn_annularWeight hp hpN hR (lt_add_one R))).sub
      (continuousOn_const.sub (continuousOn_annularWeight hp hpN hR (lt_add_one R))).abs).div_const
      2)) fun R hR t ht ↦ ?_
  let q := annularWeight N p R (R + 1) t
  exact (abs_le.mpr ⟨by linarith [le_abs_self (1 - q)],
    by linarith [neg_abs_le (1 - q), abs_nonneg (1 - q)]⟩).trans
    (abs_sub_one_le_max_endpoints hp hpN hR ht)

/-- Convergence $\lim_{R \to +\infty} \bar{q}_+(R, R + 1) = 1$ from endpoint limits $q(0), q(1)
\to 1$ ($1 < p \le N$). -/
theorem tendsto_qBarPlus_of_endpoints {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (h0 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 0) atTop (𝓝 1))
    (h1 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 1) atTop (𝓝 1)) :
    Tendsto (fun R : ℝ ↦ qBarPlus N p R (R + 1)) atTop (𝓝 1) := by
  simp only [qBarPlus_eq_integral_abs]
  refine tendsto_unit_integral_of_abs_le (tendsto_max_endpoint_err h0 h1) (fun R hR ↦
    (((continuousOn_const.add (continuousOn_annularWeight hp hpN hR (lt_add_one R))).add
      (continuousOn_const.sub (continuousOn_annularWeight hp hpN hR (lt_add_one R))).abs).div_const
      2)) fun R hR t ht ↦ ?_
  let q := annularWeight N p R (R + 1) t
  exact (abs_le.mpr ⟨by linarith [le_abs_self (1 - q), abs_nonneg (1 - q)],
    by linarith [neg_abs_le (1 - q)]⟩).trans (abs_sub_one_le_max_endpoints hp hpN hR ht)

/-- Asymptotic convergence $\lim_{R \to +\infty} \lambda_k(R, R + 1) = (k\pi_p)^p$ of
`annularEigenvalue` from $q(0), q(1) \to 1$ ($1 < p \le N$, $k \ge 1$). -/
theorem tendsto_annularEigenvalue_of_endpoints {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (h0 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 0) atTop (𝓝 1))
    (h1 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 1) atTop (𝓝 1)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun R : ℝ ↦ annularEigenvalue N p R (R + 1) k) atTop
      (𝓝 (((k : ℝ) * Real.zhangPiP p) ^ p)) := by
  have hb : (k : ℝ) * Real.zhangPiP p ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr hk) (Real.zhangPiP_pos hp)).ne'
  have hlim : ∀ g : ℝ → ℝ, Tendsto g atTop (𝓝 1) →
      Tendsto (fun R ↦ ((k : ℝ) * Real.zhangPiP p / g R) ^ p) atTop
        (𝓝 (((k : ℝ) * Real.zhangPiP p) ^ p)) :=
    fun _ hg ↦ by
      have hdiv := (tendsto_const_nhds (x := (k : ℝ) * Real.zhangPiP p)).div hg one_ne_zero
      rw [div_one] at hdiv
      exact (Real.continuousAt_rpow_const _ p (Or.inl hb)).tendsto.comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlim _ (tendsto_qBarPlus_of_endpoints hp hpN h0 h1))
    (hlim _ (tendsto_qBarMinus_of_endpoints hp hpN h0 h1)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (zhang_bounds_annularEigenvalue hp hpN hR (lt_add_one R) hk).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (zhang_bounds_annularEigenvalue hp hpN hR (lt_add_one R) hk).2

/-- Asymptotic convergence $\lim_{R \to +\infty} \lambda_k^{\mathrm{rad}}(R, R + 1) = (k\pi_p)^p$
of `radialPDEEigenvalue` on $\Omega_{R, R+1}$ from endpoint limits $q(0) \to 1$ and $q(1) \to 1$
($1 < p \le N$, $k \ge 1$). -/
theorem tendsto_radialPDEEigenvalue_of_endpoints {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (h0 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 0) atTop (𝓝 1))
    (h1 : Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 1) atTop (𝓝 1)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun R : ℝ ↦ radialPDEEigenvalue N p R (R + 1) k) atTop
      (𝓝 (((k : ℝ) * Real.zhangPiP p) ^ p)) :=
  (tendsto_annularEigenvalue_of_endpoints hp hpN h0 h1 hk).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact annularEigenvalue_eq_radialPDEEigenvalue hp hpN hR (lt_add_one R) hk

/-! ### Section 3: Critical Case $p = N$ -/

private lemma tendsto_one_add_inv : Tendsto (fun R : ℝ ↦ 1 + 1 / R) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)

private lemma tendsto_one_sub_inv_add_one : Tendsto (fun R : ℝ ↦ 1 - 1 / (R + 1)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right atTop 1 tendsto_id))

private lemma tendsto_mul_log_one_add_inv_atTop :
    Tendsto (fun R : ℝ ↦ R * Real.log (1 + 1 / R)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun R : ℝ ↦ 1 / R) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id,
      eventually_atTop.mpr ⟨1, fun _ hR ↦ one_div_ne_zero (zero_lt_one.trans_le hR).ne'⟩⟩
  simpa only [Function.comp_def, smul_eq_mul, one_div, inv_inv, Real.log_one, sub_zero, inv_one]
    using (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero.comp hinv

/-- Euler's limit $\lim_{R \to +\infty} (1 + 1 / R)^R = e$. -/
theorem tendsto_euler_atTop : Tendsto (fun R : ℝ ↦ (1 + 1 / R) ^ R) atTop (𝓝 (Real.exp 1)) :=
  (Real.continuous_exp.continuousAt.tendsto.comp tendsto_mul_log_one_add_inv_atTop).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [Function.comp_def, Real.rpow_def_of_pos (by positivity : 0 < 1 + 1 / R), mul_comm]

private lemma tendsto_log_euler_atTop :
    Tendsto (fun R : ℝ ↦ Real.log ((1 + 1 / R) ^ R)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.log_exp] using
    (Real.continuousAt_log (Real.exp_pos 1).ne').tendsto.comp tendsto_euler_atTop

/-- Left-endpoint limit $\lim_{R \to +\infty} q_{R, R+1}(0) = 1$ for `critWeight`. -/
theorem tendsto_critWeight_zero_atTop (p : ℝ) :
    Tendsto (fun R : ℝ ↦ critWeight p R (R + 1) 0) atTop (𝓝 1) := by
  have hp0 : Tendsto (fun R : ℝ ↦ (Real.log ((1 + 1 / R) ^ R)) ^ p) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp tendsto_log_euler_atTop
  refine hp0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [critWeight_def, Real.rpow_zero, mul_one, show (R + 1) / R = 1 + 1 / R by field_simp [hR.ne'],
    Real.log_rpow (by positivity)]

/-- Right-endpoint limit $\lim_{R \to +\infty} q_{R, R+1}(1) = 1$ for `critWeight`. -/
theorem tendsto_critWeight_one_atTop (p : ℝ) :
    Tendsto (fun R : ℝ ↦ critWeight p R (R + 1) 1) atTop (𝓝 1) := by
  have hlog2 : Tendsto (fun R : ℝ ↦ Real.log (1 + 1 / R)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_one_add_inv
  have hsum : Tendsto (fun R : ℝ ↦ Real.log ((1 + 1 / R) ^ R) + Real.log (1 + 1 / R))
      atTop (𝓝 1) := by simpa using tendsto_log_euler_atTop.add hlog2
  have hp1 : Tendsto (fun R : ℝ ↦ (Real.log ((1 + 1 / R) ^ R) + Real.log (1 + 1 / R)) ^ p)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hsum
  refine hp1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [critWeight_def, Real.rpow_one, mul_div_cancel₀ _ hR.ne',
    show (R + 1) / R = 1 + 1 / R by field_simp [hR.ne'], Real.log_rpow (by positivity),
    add_mul, one_mul]

private lemma crit_endpoints_tendsto {N : ℕ} {p : ℝ} (hpN : p = (N : ℝ)) :
    Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 0) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ annularWeight N p R (R + 1) 1) atTop (𝓝 1) :=
  ⟨by simpa only [annularWeight_of_eq hpN] using tendsto_critWeight_zero_atTop p,
    by simpa only [annularWeight_of_eq hpN] using tendsto_critWeight_one_atTop p⟩

/-- Uniform convergence $\lim_{R \to +\infty} q_{R, R+1}(t) = 1$ on $[0, 1]$ for $1 < p = N$. -/
theorem tendstoUniformlyOn_annularWeight_crit {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p = (N : ℝ)) :
    TendstoUniformlyOn (fun R t ↦ annularWeight N p R (R + 1) t) (fun _ ↦ 1) atTop (Icc 0 1) :=
  tendstoUniformlyOn_annularWeight_of_endpoints hp hpN.le (crit_endpoints_tendsto hpN).1
    (crit_endpoints_tendsto hpN).2

/-- Convergence $\lim_{R \to +\infty} \bar{q}_+(R, R + 1) = \lim_{R \to +\infty} \bar{q}_-(R, R + 1)
= 1$ for $1 < p = N$. -/
theorem theorem_1_2_i_qBar {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p = (N : ℝ)) :
    Tendsto (fun R : ℝ ↦ qBarPlus N p R (R + 1)) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ qBarMinus N p R (R + 1)) atTop (𝓝 1) := by
  obtain ⟨h0, h1⟩ := crit_endpoints_tendsto (N := N) hpN
  exact ⟨tendsto_qBarPlus_of_endpoints hp hpN.le h0 h1,
    tendsto_qBarMinus_of_endpoints hp hpN.le h0 h1⟩

/-- Exact constant-weight Dirichlet $p$-Laplacian spectrum $(k\pi_p)^p$ on $(0, 1)$ ($p > 1$,
$k \ge 1$). -/
theorem unit_pLaplace_eigenvalue_eq {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) :
    ODE.halfLinearDirichletEig p (fun _ ↦ 1) (fun _ ↦ 1) 0 1 k =
      ((k : ℝ) * Real.zhangPiP p) ^ p := by
  rw [ODE.halfLinearDirichletEig_one hp zero_lt_one hk, sub_zero, div_one]

/-- Critical-exponent expanding-annulus eigenvalue asymptotics ($1 < p = N$, $k \ge 1$): both
`annularEigenvalue` and `radialPDEEigenvalue` converge as $R \to +\infty$ to $(k\pi_p)^p$, the
$k$-th Dirichlet eigenvalue of $(|v'|^{p-2}v')' + \lambda |v|^{p-2}v = 0$ on $(0, 1)$. -/
theorem theorem_1_2_i {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p = (N : ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun R : ℝ ↦ annularEigenvalue N p R (R + 1) k) atTop
        (𝓝 (((k : ℝ) * Real.zhangPiP p) ^ p)) ∧
      Tendsto (fun R : ℝ ↦ radialPDEEigenvalue N p R (R + 1) k) atTop
        (𝓝 (((k : ℝ) * Real.zhangPiP p) ^ p)) ∧
      Tendsto (fun R : ℝ ↦ radialPDEEigenvalue N p R (R + 1) k) atTop
        (𝓝 (ODE.halfLinearDirichletEig p (fun _ ↦ 1) (fun _ ↦ 1) 0 1 k)) := by
  obtain ⟨h0, h1⟩ := crit_endpoints_tendsto (N := N) hpN
  have hr := tendsto_radialPDEEigenvalue_of_endpoints hp hpN.le h0 h1 hk
  exact ⟨tendsto_annularEigenvalue_of_endpoints hp hpN.le h0 h1 hk, hr,
    by rwa [unit_pLaplace_eigenvalue_eq hp hk]⟩

/-- Specialization of `theorem_1_2_i` to integer critical exponent $p = N$ ($N \ge 2$). -/
theorem theorem_1_2_i_nat {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun R : ℝ ↦ radialPDEEigenvalue N (N : ℝ) R (R + 1) k) atTop
      (𝓝 (((k : ℝ) * Real.zhangPiP (N : ℝ)) ^ (N : ℝ))) :=
  (theorem_1_2_i (by exact_mod_cast (by omega : 1 < N)) rfl hk).2.1

/-! ### Section 4: Subcritical Laplacian Case $p = 2, N \ge 3$ -/

private lemma tendsto_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ} {c : ℕ → ℝ}
    (hf : ∀ j ∈ Finset.range n, Tendsto (f j) atTop (𝓝 (c j))) :
    Tendsto (fun R ↦ ∑ j ∈ Finset.range n, f j R) atTop (𝓝 (∑ j ∈ Finset.range n, c j)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Finset.mem_range_succ_iff.mpr (Finset.mem_range.mp hj).le)).add
      (hf m (Finset.self_mem_range_succ m))

private lemma tendsto_sq_div_geom_sum {N : ℕ} (hN : 3 ≤ N) {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 1))
    (e : ℕ → ℕ) :
    Tendsto (fun R ↦ 1 / ((N : ℝ) - 2) ^ 2 *
      (b R * ∑ j ∈ Finset.range (N - 2), b R ^ e j) ^ 2) atTop (𝓝 1) := by
  have hN2_ne : (N : ℝ) - 2 ≠ 0 := by linarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hsum : Tendsto (fun R ↦ ∑ j ∈ Finset.range (N - 2), b R ^ e j) atTop (𝓝 ((N : ℝ) - 2)) := by
    have ht := tendsto_sum_range (n := N - 2) (c := fun _ ↦ 1) fun j _ ↦ by
      simpa only [one_pow] using hb.pow (e j)
    rwa [show (∑ _j ∈ Finset.range (N - 2), (1 : ℝ)) = (N : ℝ) - 2 by
      simp [Nat.cast_sub (by omega : 2 ≤ N)]] at ht
  have h1 := ((hb.mul hsum).pow 2).const_mul (1 / ((N : ℝ) - 2) ^ 2)
  rwa [show 1 / ((N : ℝ) - 2) ^ 2 * (1 * ((N : ℝ) - 2)) ^ 2 = 1 by field_simp [hN2_ne]] at h1

private lemma geom_sum_sub_pow (a b : ℝ) (d : ℕ) :
    (a - b) * ∑ j ∈ Finset.range (d + 1), a ^ (d - j) * b ^ j = a ^ (d + 1) - b ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.succ_sub_succ_eq_sub, pow_succ']
    have hsum : (∑ x ∈ Finset.range (d + 1), a ^ (d - x) * (b * b ^ x)) =
        b * ∑ x ∈ Finset.range (d + 1), a ^ (d - x) * b ^ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; linear_combination b * ih

/-- Geometric-sum factorization $(R + 1)^{N - 2} - R^{N - 2} =
\sum_{j = 0}^{N - 3} (R + 1)^{N - 3 - j} R^j$ for $N \ge 3$. -/
theorem pow_add_one_sub_pow_eq_geom_sum {N : ℕ} (hN : 3 ≤ N) (R : ℝ) :
    (R + 1) ^ (N - 2) - R ^ (N - 2) =
      ∑ j ∈ Finset.range (N - 2), (R + 1) ^ (N - 3 - j) * R ^ j := by
  have h := geom_sum_sub_pow (R + 1) R (N - 3)
  rw [add_sub_cancel_left, one_mul, show N - 3 + 1 = N - 2 by omega] at h; exact h.symm

/-- Left-endpoint limit $\lim_{R \to +\infty} q_{R, R+1}(0) = 1$ for $p = 2$ and $N \ge 3$. -/
theorem tendsto_subcritWeight_two_zero_atTop {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (fun R : ℝ ↦ subcritWeight N 2 R (R + 1) 0) atTop (𝓝 1) := by
  have hN2_ne : (N : ℝ) - 2 ≠ 0 := by linarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  refine (tendsto_sq_div_geom_sum hN tendsto_one_sub_inv_add_one fun j ↦ j).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hR1_ne : R + 1 ≠ 0 := by linarith
  have hratio : R / (R + 1) = 1 - 1 / (R + 1) := by field_simp [hR1_ne]; ring
  have hterm : (∑ j ∈ Finset.range (N - 2), (R + 1) ^ (N - 3 - j) * R ^ j) / (R + 1) ^ (N - 3) =
      ∑ j ∈ Finset.range (N - 2), (1 - 1 / (R + 1)) ^ j := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ N - 3 := by have := Finset.mem_range.mp hj; omega
    rw [show (R + 1) ^ (N - 3) = (R + 1) ^ (N - 3 - j) * (R + 1) ^ j by
      rw [← pow_add, Nat.sub_add_cancel hj_le],
      mul_div_mul_left _ _ (pow_ne_zero _ hR1_ne), ← div_pow, hratio]
  rw [subcritWeight_two_zero hN hR (lt_add_one R), pow_add_one_sub_pow_eq_geom_sum hN R, ← hterm,
    show (R + 1) ^ (N - 2) = (R + 1) * (R + 1) ^ (N - 3) by
      conv_lhs => rw [show N - 2 = (N - 3) + 1 by omega, pow_succ'], ← hratio]
  field_simp [hN2_ne, hR1_ne]

/-- Right-endpoint limit $\lim_{R \to +\infty} q_{R, R+1}(1) = 1$ for $p = 2$ and $N \ge 3$. -/
theorem tendsto_subcritWeight_two_one_atTop {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (fun R : ℝ ↦ subcritWeight N 2 R (R + 1) 1) atTop (𝓝 1) := by
  have hN2_ne : (N : ℝ) - 2 ≠ 0 := by linarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  refine (tendsto_sq_div_geom_sum hN tendsto_one_add_inv fun j ↦ N - 3 - j).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hratio : (R + 1) / R = 1 + 1 / R := by field_simp [hR.ne']
  have hterm : (∑ j ∈ Finset.range (N - 2), (R + 1) ^ (N - 3 - j) * R ^ j) / R ^ (N - 3) =
      ∑ j ∈ Finset.range (N - 2), (1 + 1 / R) ^ (N - 3 - j) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ N - 3 := by have := Finset.mem_range.mp hj; omega
    rw [show R ^ (N - 3) = R ^ (N - 3 - j) * R ^ j by rw [← pow_add, Nat.sub_add_cancel hj_le],
      mul_div_mul_right _ _ (pow_ne_zero _ hR.ne'), ← div_pow, hratio]
  rw [subcritWeight_two_one hN hR (lt_add_one R), pow_add_one_sub_pow_eq_geom_sum hN R, ← hterm,
    show R ^ (N - 2) = R * R ^ (N - 3) by
      conv_lhs => rw [show N - 2 = (N - 3) + 1 by omega, pow_succ'], ← hratio]
  field_simp [hN2_ne, hR.ne']

private lemma subcrit_two_endpoints_tendsto {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (fun R : ℝ ↦ annularWeight N 2 R (R + 1) 0) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ annularWeight N 2 R (R + 1) 1) atTop (𝓝 1) := by
  have hpN : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  exact ⟨by simpa only [annularWeight_of_lt hpN] using tendsto_subcritWeight_two_zero_atTop hN,
    by simpa only [annularWeight_of_lt hpN] using tendsto_subcritWeight_two_one_atTop hN⟩

/-- Uniform convergence $\lim_{R \to +\infty} q_{R, R+1}(t) = 1$ on $[0, 1]$ ($p = 2, N \ge 3$). -/
theorem tendstoUniformlyOn_annularWeight_two {N : ℕ} (hN : 3 ≤ N) :
    TendstoUniformlyOn (fun R t ↦ annularWeight N 2 R (R + 1) t) (fun _ ↦ 1) atTop (Icc 0 1) :=
  tendstoUniformlyOn_annularWeight_of_endpoints one_lt_two (by exact_mod_cast (by omega : 2 ≤ N))
    (subcrit_two_endpoints_tendsto hN).1 (subcrit_two_endpoints_tendsto hN).2

/-- Convergence $\lim_{R \to +\infty} \bar{q}_+(R, R + 1) = \lim_{R \to +\infty} \bar{q}_-(R, R + 1)
= 1$ for $p = 2$ and $N \ge 3$. -/
theorem theorem_1_2_ii_qBar {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (fun R : ℝ ↦ qBarPlus N 2 R (R + 1)) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ qBarMinus N 2 R (R + 1)) atTop (𝓝 1) := by
  have hpN : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  obtain ⟨h0, h1⟩ := subcrit_two_endpoints_tendsto hN
  exact ⟨tendsto_qBarPlus_of_endpoints one_lt_two hpN h0 h1,
    tendsto_qBarMinus_of_endpoints one_lt_two hpN h0 h1⟩

/-- Exact Dirichlet Laplacian spectrum $(k\pi)^2$ on $(0, 1)$ in both linear and $p = 2$
half-linear formulations ($k \ge 1$). -/
theorem unit_laplace_eigenvalue_eq {k : ℕ} (hk : 1 ≤ k) :
    ODE.linearDirichletEig (fun _ ↦ 0) 0 1 k = ((k : ℝ) * Real.pi) ^ 2 ∧
      ODE.halfLinearDirichletEig 2 (fun _ ↦ 1) (fun _ ↦ 1) 0 1 k = ((k : ℝ) * Real.pi) ^ 2 :=
  ⟨lin_unit_eigenvalue hk, by
    rw [unit_pLaplace_eigenvalue_eq one_lt_two hk, Real.zhangPiP_two, Real.rpow_two]⟩

/-- Subcritical Dirichlet Laplacian expanding-annulus eigenvalue asymptotics ($p = 2$, $N \ge 3$,
$k \ge 1$): both `annularEigenvalue` and `radialPDEEigenvalue` converge as $R \to +\infty$ to
$(k\pi)^2$, the $k$-th Dirichlet eigenvalue of $v'' + \lambda v = 0$ on $(0, 1)$. -/
theorem theorem_1_2_ii {N : ℕ} (hN : 3 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun R : ℝ ↦ annularEigenvalue N 2 R (R + 1) k) atTop
        (𝓝 (((k : ℝ) * Real.pi) ^ 2)) ∧
      Tendsto (fun R : ℝ ↦ radialPDEEigenvalue N 2 R (R + 1) k) atTop
        (𝓝 (((k : ℝ) * Real.pi) ^ 2)) ∧
      Tendsto (fun R : ℝ ↦ radialPDEEigenvalue N 2 R (R + 1) k) atTop
        (𝓝 (ODE.linearDirichletEig (fun _ ↦ 0) 0 1 k)) := by
  have hpN : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  obtain ⟨h0, h1⟩ := subcrit_two_endpoints_tendsto hN
  have ha := tendsto_annularEigenvalue_of_endpoints one_lt_two hpN h0 h1 hk
  have hr := tendsto_radialPDEEigenvalue_of_endpoints one_lt_two hpN h0 h1 hk
  rw [Real.zhangPiP_two, Real.rpow_two] at ha hr
  exact ⟨ha, hr, by rwa [lin_unit_eigenvalue hk]⟩

/-! ### Section 5: Odd-Dimensional Subcritical Family $p = r + 1, N = 2r + 1$ -/

/-- Strict bound $q_{R, R+1}(0) < 1$ when $p = r + 1$, $N = 2r + 1$ ($r \ge 1$), and $R > 0$. -/
theorem subcritWeight_odd_dim_lt_one_zero {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : 0 < R) :
    subcritWeight (2 * r + 1) ((r : ℝ) + 1) R (R + 1) 0 < 1 := by
  rw [subcritWeight_odd_dim_unit_gap_zero hr hR]
  exact pow_lt_one₀ (div_nonneg hR.le (by linarith))
    ((div_lt_one (by linarith)).mpr (lt_add_one R)) (by omega)

/-- Strict bound $1 < q_{R, R+1}(1)$ when $p = r + 1$, $N = 2r + 1$ ($r \ge 1$), and $R > 0$. -/
theorem one_lt_subcritWeight_odd_dim_one {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : 0 < R) :
    1 < subcritWeight (2 * r + 1) ((r : ℝ) + 1) R (R + 1) 1 := by
  rw [subcritWeight_odd_dim_unit_gap_one hr hR]
  exact one_lt_pow₀ ((one_lt_div hR).mpr (lt_add_one R)) (by omega)

/-- Left-endpoint limit $\lim_{R \to +\infty} q_{R, R+1}(0) = 1$ for $p = r + 1, N = 2r + 1$
($r \ge 1$). -/
theorem tendsto_subcritWeight_odd_dim_zero_atTop {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun R : ℝ ↦ subcritWeight (2 * r + 1) ((r : ℝ) + 1) R (R + 1) 0) atTop (𝓝 1) := by
  refine (by simpa only [one_pow] using tendsto_one_sub_inv_add_one.pow (r + 1) :
      Tendsto (fun R : ℝ ↦ (1 - 1 / (R + 1)) ^ (r + 1)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hR1_ne : R + 1 ≠ 0 := by linarith
  rw [subcritWeight_odd_dim_unit_gap_zero hr hR]; congr 1; field_simp [hR1_ne]; ring

/-- Right-endpoint limit $\lim_{R \to +\infty} q_{R, R+1}(1) = 1$ for $p = r + 1, N = 2r + 1$
($r \ge 1$). -/
theorem tendsto_subcritWeight_odd_dim_one_atTop {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun R : ℝ ↦ subcritWeight (2 * r + 1) ((r : ℝ) + 1) R (R + 1) 1) atTop (𝓝 1) := by
  refine (by simpa only [one_pow] using tendsto_one_add_inv.pow (r + 1) :
      Tendsto (fun R : ℝ ↦ (1 + 1 / R) ^ (r + 1)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [subcritWeight_odd_dim_unit_gap_one hr hR]; congr 1; field_simp [hR.ne']

private lemma odd_dim_endpoints_tendsto {r : ℕ} (hr : 1 ≤ r) :
    (1 < (r : ℝ) + 1 ∧ (r : ℝ) + 1 ≤ ((2 * r + 1 : ℕ) : ℝ)) ∧
      Tendsto (fun R : ℝ ↦ annularWeight (2 * r + 1) ((r : ℝ) + 1) R (R + 1) 0) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ annularWeight (2 * r + 1) ((r : ℝ) + 1) R (R + 1) 1) atTop (𝓝 1) := by
  have hp : 1 < (r : ℝ) + 1 := by linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
  have hpN : (r : ℝ) + 1 < ((2 * r + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show r + 1 < 2 * r + 1 by omega)
  exact ⟨⟨hp, hpN.le⟩,
    by simpa only [annularWeight_of_lt hpN] using tendsto_subcritWeight_odd_dim_zero_atTop hr,
    by simpa only [annularWeight_of_lt hpN] using tendsto_subcritWeight_odd_dim_one_atTop hr⟩

/-- Uniform convergence $\lim_{R \to +\infty} q_{R, R+1}(t) = 1$ on $[0, 1]$ for $p = r + 1,
N = 2r + 1$ ($r \ge 1$). -/
theorem tendstoUniformlyOn_annularWeight_odd_dim {r : ℕ} (hr : 1 ≤ r) :
    TendstoUniformlyOn (fun R t ↦ annularWeight (2 * r + 1) ((r : ℝ) + 1) R (R + 1) t)
      (fun _ ↦ 1) atTop (Icc 0 1) := by
  obtain ⟨⟨hp, hpN⟩, h0, h1⟩ := odd_dim_endpoints_tendsto hr
  exact tendstoUniformlyOn_annularWeight_of_endpoints hp hpN h0 h1

/-- Convergence $\lim_{R \to +\infty} \bar{q}_+(R, R + 1) = \lim_{R \to +\infty} \bar{q}_-(R, R + 1)
= 1$ for $p = r + 1$ and $N = 2r + 1$ ($r \ge 1$). -/
theorem section_3_qBar_tendsto {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun R : ℝ ↦ qBarPlus (2 * r + 1) ((r : ℝ) + 1) R (R + 1)) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ qBarMinus (2 * r + 1) ((r : ℝ) + 1) R (R + 1)) atTop (𝓝 1) := by
  obtain ⟨⟨hp, hpN⟩, h0, h1⟩ := odd_dim_endpoints_tendsto hr
  exact ⟨tendsto_qBarPlus_of_endpoints hp hpN h0 h1, tendsto_qBarMinus_of_endpoints hp hpN h0 h1⟩

/-- Algebraic identity $(k\pi_{r+1})^{(r : \mathbb{R}) + 1} = (\pi_{r+1} k)^{r + 1}$. -/
theorem section_3_limit_eq (r k : ℕ) :
    ((k : ℝ) * Real.zhangPiP ((r : ℝ) + 1)) ^ ((r : ℝ) + 1) =
      (Real.zhangPiP ((r : ℝ) + 1) * (k : ℝ)) ^ (r + 1) := by
  rw [mul_comm (k : ℝ), show ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast]

/-- Expanding-annulus eigenvalue asymptotics for $p = r + 1, N = 2r + 1$ ($r \ge 1$, $k \ge 1$):
both `annularEigenvalue` and `radialPDEEigenvalue` converge to
$(k\pi_{r+1})^{r+1} = (\pi_{r+1} k)^{r+1}$ as $R \to +\infty$. -/
theorem section_3_eigenvalue_tendsto {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun R : ℝ ↦ annularEigenvalue (2 * r + 1) ((r : ℝ) + 1) R (R + 1) k) atTop
        (𝓝 ((Real.zhangPiP ((r : ℝ) + 1) * (k : ℝ)) ^ (r + 1))) ∧
      Tendsto (fun R : ℝ ↦ radialPDEEigenvalue (2 * r + 1) ((r : ℝ) + 1) R (R + 1) k) atTop
        (𝓝 (((k : ℝ) * Real.zhangPiP ((r : ℝ) + 1)) ^ ((r : ℝ) + 1))) := by
  obtain ⟨⟨hp, hpN⟩, h0, h1⟩ := odd_dim_endpoints_tendsto hr
  have ha := tendsto_annularEigenvalue_of_endpoints hp hpN h0 h1 hk
  rw [section_3_limit_eq r k] at ha
  exact ⟨ha, tendsto_radialPDEEigenvalue_of_endpoints hp hpN h0 h1 hk⟩

/-! ### Section 6: Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness in critical dimension $N = p = 3$ on $\Omega_{2, 3} \subset
\mathbb{R}^3$ at $k = 2$: exhibits a weak radial $3$-Laplacian eigenpair with one interior nodal
sphere, positive eigenvalue, Zhang bounds, and convergence to $(2\pi_3)^3$ as $R \to +\infty$. -/
theorem nonvacuity_crit_dim_three :
    (∃ w : ℝ → ℝ, IsRadialWeakAnnularEigenpair 3 3 2 3 2 (radialPDEEigenvalue 3 3 2 3 2) w ∧
      {r ∈ Ioo 2 3 | w r = 0}.ncard = 1) ∧
    0 < radialPDEEigenvalue 3 3 2 3 2 ∧
    radialPDEEigenvalue 3 3 2 3 2 = annularEigenvalue 3 3 2 3 2 ∧
    (((2 : ℝ) * Real.zhangPiP 3 / qBarPlus 3 3 2 3) ^ (3 : ℝ) ≤ radialPDEEigenvalue 3 3 2 3 2 ∧
      radialPDEEigenvalue 3 3 2 3 2 ≤
        ((2 : ℝ) * Real.zhangPiP 3 / qBarMinus 3 3 2 3) ^ (3 : ℝ)) ∧
    Tendsto (fun R : ℝ ↦ radialPDEEigenvalue 3 3 R (R + 1) 2) atTop
      (𝓝 ((2 * Real.zhangPiP 3) ^ (3 : ℝ))) := by
  have hN : 1 ≤ (3 : ℕ) := by decide
  have hp : (1 : ℝ) < 3 := by norm_num
  have hpN : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have hR : (0 : ℝ) < 2 := by norm_num
  have hRbar : (2 : ℝ) < 3 := by norm_num
  have hk : 1 ≤ (2 : ℕ) := by decide
  obtain ⟨w, hw⟩ := radialPDEEigenvalue_spec hN hp hR hRbar hk
  obtain ⟨_, _, _, _, _, _, _, _, hncard, _⟩ := isRadialWeakAnnularEigenpair_iff.mp hw
  refine ⟨⟨w, hw, by simpa using hncard⟩, radialPDEEigenvalue_pos hN hp hR hRbar hk,
    (annularEigenvalue_eq_radialPDEEigenvalue hp hpN.le hR hRbar hk).symm,
    zhang_bounds_radialPDEEigenvalue hp hpN.le hR hRbar hk, ?_⟩
  simpa using (theorem_1_2_i (N := 3) hp hpN hk).2.1

/-- Joint non-vacuity witness for the Dirichlet Laplacian ($p = 2, N = 3$) on $\Omega_{2, 3}
\subset \mathbb{R}^3$ at $k = 2$: exhibits both a classical $C^2$ Dirichlet Laplacian eigenfunction
and a weak radial $W^{1,2}_0$ eigenpair with `radialPDEEigenvalue 3 2 2 3 2 =
linEigenvalue 3 0 2 3 2`, converging to $(2\pi)^2$ as $R \to +\infty$. -/
theorem nonvacuity_laplace_dim_three :
    (∃ φ : ℝ → ℝ,
      IsClassicalAnnularLaplaceEigenpair 3 2 3 (linEigenvalue 3 0 2 3 2)
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ ‖x‖) ∧
      {r ∈ Ioo 2 3 | φ r = 0}.ncard = 1) ∧
    (∃ w : ℝ → ℝ, IsRadialWeakAnnularEigenpair 3 2 2 3 2 (radialPDEEigenvalue 3 2 2 3 2) w) ∧
    radialPDEEigenvalue 3 2 2 3 2 = linEigenvalue 3 0 2 3 2 ∧
    Tendsto (fun R : ℝ ↦ radialPDEEigenvalue 3 2 R (R + 1) 2) atTop (𝓝 ((2 * Real.pi) ^ 2)) := by
  have hR : (0 : ℝ) < 2 := by norm_num
  have hRbar : (2 : ℝ) < 3 := by norm_num
  have hj : 1 ≤ (2 : ℕ) := by decide
  obtain ⟨φ, hφ⟩ := linEigenvalue_spec 3 0 hR hRbar hj
  rw [linAlpha_zero, ODE.isRadialLinearDirichletEigenpair_iff] at hφ
  obtain ⟨_, hsol, _, hcard⟩ := hφ
  have hcl := (isClassicalAnnularLaplaceEigenpair_comp_norm_iff (by decide : 1 ≤ 3) hR hRbar
    (ODE.isRadialLinearDirichletSolOn_iff.mp hsol).1).mpr hsol
  refine ⟨⟨φ, hcl, by simpa using hcard⟩,
    radialPDEEigenvalue_spec (by decide) one_lt_two hR hRbar hj,
    (linEigenvalue_zero_eq_radialPDEEigenvalue (by decide) hR hRbar hj).symm, ?_⟩
  simpa using (theorem_1_2_ii (N := 3) (by decide) hj).2.1

/-- Joint non-vacuity witness for the odd-dimensional subcritical family at $r = 2$ ($p = 3,
N = 5$) on $\Omega_{2, 3} \subset \mathbb{R}^5$ at $k = 2$: exhibits a weak radial $3$-Laplacian
eigenpair with one interior nodal sphere, $q(0) = (2/3)^3 < 1 < (3/2)^3 = q(1)$, and convergence to
$(2\pi_3)^3$ as $R \to +\infty$. -/
theorem nonvacuity_odd_dim_five :
    (∃ w : ℝ → ℝ, IsRadialWeakAnnularEigenpair 5 3 2 3 2 (radialPDEEigenvalue 5 3 2 3 2) w ∧
      {r ∈ Ioo 2 3 | w r = 0}.ncard = 1) ∧
    (annularWeight 5 3 2 3 0 = (2 / 3 : ℝ) ^ 3 ∧ annularWeight 5 3 2 3 0 < 1 ∧
      1 < annularWeight 5 3 2 3 1 ∧ annularWeight 5 3 2 3 1 = (3 / 2 : ℝ) ^ 3) ∧
    Tendsto (fun R : ℝ ↦ radialPDEEigenvalue 5 3 R (R + 1) 2) atTop
      (𝓝 ((2 * Real.zhangPiP 3) ^ (3 : ℝ))) := by
  have hr : 1 ≤ (2 : ℕ) := by decide
  have hR : (0 : ℝ) < 2 := by norm_num
  have hRbar : (2 : ℝ) < 3 := by norm_num
  have hk : 1 ≤ (2 : ℕ) := by decide
  obtain ⟨w, hw⟩ := radialPDEEigenvalue_spec (N := 5) (p := 3) (by decide) (by norm_num)
    hR hRbar hk
  obtain ⟨_, _, _, _, _, _, _, _, hncard, _⟩ := isRadialWeakAnnularEigenpair_iff.mp hw
  have hq0 : annularWeight 5 3 2 3 0 = (2 / 3 : ℝ) ^ 3 := by
    rw [annularWeight_of_lt (by norm_num)]
    have h0 := subcritWeight_odd_dim_unit_gap_zero hr hR; norm_num at h0 ⊢; exact h0
  have hq1 : annularWeight 5 3 2 3 1 = (3 / 2 : ℝ) ^ 3 := by
    rw [annularWeight_of_lt (by norm_num)]
    have h1 := subcritWeight_odd_dim_unit_gap_one hr hR; norm_num at h1 ⊢; exact h1
  refine ⟨⟨w, hw, by simpa using hncard⟩,
    ⟨hq0, by rw [hq0]; norm_num, by rw [hq1]; norm_num, hq1⟩, ?_⟩
  have ht := (section_3_eigenvalue_tendsto hr hk).2; norm_num at ht ⊢; exact ht

end Papers.arxiv_1705_05182

end
