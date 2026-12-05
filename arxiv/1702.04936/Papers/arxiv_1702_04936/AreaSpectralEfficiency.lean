module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Yang, Ming Ding, Guoqiang Mao, Xiaohu
   Ge, "Performance Analysis of Dense Small Cell Networks with Generalized Fading",
   arXiv:1702.04936 (v1), https://arxiv.org/abs/1702.04936. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_1702_04936.CellAssociation
public import Papers.arxiv_1702_04936.CoverageProbability
public import Papers.arxiv_1702_04936.NakagamiFading

/-!
# Area Spectral Efficiency and Intended-Domain Parameter Verification

Formalizes the area spectral efficiency (ASE) identity
`ASE(λ) = λ * E[log_2(1 + SINR)] = (λ / ln 2) * ∫_{0}^{∞} p_c(λ, u) / (u + 1) du`,
bridges it directly to the semantic downlink network SINR `networkSinr`, `coverageProb`, and the
Theorem 2 Gil–Pelaez/PGFL double integrals `tierCoverageIntegral`, defines the Gauss–Chebyshev
quadrature nodes and weights used for numerical evaluation, and verifies joint satisfiability of
the system-model parameter hypotheses on the concrete small-cell network configuration used in the
paper.

## Main declarations

- `Papers.arxiv_1702_04936.areaSpectralEfficiency`: expected area spectral efficiency
  `lam * ∫ ω, Real.logb 2 (1 + sinr ω) ∂P`.
- `Papers.arxiv_1702_04936.ase_eq_integral_tail`: Tonelli layer-cake integral representation
  `areaSpectralEfficiency P sinr lam =`
  `(lam / Real.log 2) * ∫ u in Ioi 0, P.real {ω | u < sinr ω} / (u + 1)`.
- `Papers.arxiv_1702_04936.ase_networkSinr_eq_integral_coverageProb`,
  `Papers.arxiv_1702_04936.ase_networkSinr_eq_integral_tierCoverageIntegral`: specialization of
  the ASE layer-cake identity to `networkSinr` and end-to-end bridge to Theorem 2's analytical
  coverage integrals.
- `Papers.arxiv_1702_04936.gcqNode`, `Papers.arxiv_1702_04936.gcqWeight`: Gauss–Chebyshev
  quadrature nodes and weights.
- `Papers.arxiv_1702_04936.smallCellBenchmark_joint_satisfiable`: joint non-vacuity check on the
  concrete paper benchmark parameters.

## Source correspondence

- `Draft_ICC2017_v4.tex` (`arXiv:1702.04936v1`):
  - Section III-D (Eqs. (25)–(27), lines 467–488):
    `areaSpectralEfficiency`, `ase_eq_integral_tail`,
    `ase_networkSinr_eq_integral_coverageProb`,
    `ase_networkSinr_eq_integral_tierCoverageIntegral`,
    `gcqNode`, `gcqWeight`, `gcqNode_pos`, `gcqWeight_pos`.
  - Section IV (lines 494–497): `smallCellBenchmark_joint_satisfiable`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_1702_04936

/-- Area spectral efficiency `ASE(λ) = λ * E[log_2(1 + SINR)]` in `bps/Hz/km^2`. -/
@[expose] def areaSpectralEfficiency {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (sinr : Ω → ℝ) (lam : ℝ) : ℝ :=
  lam * ∫ ω, Real.logb 2 (1 + sinr ω) ∂P

/-- Defining equation for `areaSpectralEfficiency`. -/
theorem areaSpectralEfficiency_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (sinr : Ω → ℝ) (lam : ℝ) :
    areaSpectralEfficiency P sinr lam = lam * ∫ ω, Real.logb 2 (1 + sinr ω) ∂P :=
  rfl

/-- Gauss–Chebyshev quadrature node `u_n = tan(π/4 * cos((2n - 1)/(2 N_G) * π) + π/4)`. -/
@[expose] def gcqNode (N_G n : ℕ) : ℝ :=
  Real.tan (Real.pi / 4 * Real.cos (((2 * (n : ℝ) - 1) / (2 * (N_G : ℝ))) * Real.pi) +
    Real.pi / 4)

/-- Defining equation for `gcqNode`. -/
theorem gcqNode_def (N_G n : ℕ) :
    gcqNode N_G n =
      Real.tan (Real.pi / 4 * Real.cos (((2 * (n : ℝ) - 1) / (2 * (N_G : ℝ))) * Real.pi) +
        Real.pi / 4) :=
  rfl

/-- Gauss–Chebyshev quadrature weight `w_n`. -/
@[expose] def gcqWeight (N_G n : ℕ) : ℝ :=
  Real.pi ^ 2 * Real.sin (((2 * (n : ℝ) - 1) / (2 * (N_G : ℝ))) * Real.pi) /
    (4 * (N_G : ℝ) *
      (Real.cos (Real.pi / 4 * Real.cos (((2 * (n : ℝ) - 1) / (2 * (N_G : ℝ))) * Real.pi) +
        Real.pi / 4)) ^ 2)

/-- Defining equation for `gcqWeight`. -/
theorem gcqWeight_def (N_G n : ℕ) :
    gcqWeight N_G n =
      Real.pi ^ 2 * Real.sin (((2 * (n : ℝ) - 1) / (2 * (N_G : ℝ))) * Real.pi) /
        (4 * (N_G : ℝ) *
          (Real.cos (Real.pi / 4 * Real.cos (((2 * (n : ℝ) - 1) / (2 * (N_G : ℝ))) * Real.pi) +
            Real.pi / 4)) ^ 2) :=
  rfl

private theorem gcq_angle_mem_Ioo {N_G n : ℕ} (hN : 1 ≤ N_G) (hn1 : 1 ≤ n) (hn2 : n ≤ N_G) :
    ((2 * (n : ℝ) - 1) / (2 * (N_G : ℝ))) * Real.pi ∈ Ioo (0 : ℝ) Real.pi := by
  have hN_pos : (0 : ℝ) < (N_G : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one hN)
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2_r : (n : ℝ) ≤ (N_G : ℝ) := by exact_mod_cast hn2
  constructor
  · exact mul_pos (div_pos (by linarith) (by linarith)) Real.pi_pos
  · calc
      ((2 * (n : ℝ) - 1) / (2 * (N_G : ℝ))) * Real.pi
          < 1 * Real.pi := by
            gcongr
            rw [div_lt_one (by linarith)]
            linarith
      _ = Real.pi := one_mul _

/-- Positivity of Gauss–Chebyshev quadrature nodes `gcqNode N_G n > 0` for `1 ≤ n ≤ N_G`. -/
theorem gcqNode_pos {N_G n : ℕ} (hN : 1 ≤ N_G) (hn1 : 1 ≤ n) (hn2 : n ≤ N_G) :
    0 < gcqNode N_G n := by
  unfold gcqNode
  set θ := ((2 * (n : ℝ) - 1) / (2 * (N_G : ℝ))) * Real.pi
  have hθ := gcq_angle_mem_Ioo hN hn1 hn2
  have hcos_gt : -1 < Real.cos θ := by
    simpa [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  have hcos_lt : Real.cos θ < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have harg_pos : 0 < Real.pi / 4 * Real.cos θ + Real.pi / 4 := by
    nlinarith [Real.pi_pos]
  have harg_lt : Real.pi / 4 * Real.cos θ + Real.pi / 4 < Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two harg_pos harg_lt

/-- Positivity of Gauss–Chebyshev quadrature weights `gcqWeight N_G n > 0` for `1 ≤ n ≤ N_G`. -/
theorem gcqWeight_pos {N_G n : ℕ} (hN : 1 ≤ N_G) (hn1 : 1 ≤ n) (hn2 : n ≤ N_G) :
    0 < gcqWeight N_G n := by
  unfold gcqWeight
  have hN_pos : (0 : ℝ) < (N_G : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one hN)
  set θ := ((2 * (n : ℝ) - 1) / (2 * (N_G : ℝ))) * Real.pi
  have hθ := gcq_angle_mem_Ioo hN hn1 hn2
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hcos_gt : -1 < Real.cos θ := by
    simpa [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  have hcos_lt : Real.cos θ < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have harg_gt : -(Real.pi / 2) < Real.pi / 4 * Real.cos θ + Real.pi / 4 := by
    nlinarith [Real.pi_pos]
  have harg_lt : Real.pi / 4 * Real.cos θ + Real.pi / 4 < Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have hcos2_pos :
      0 < Real.cos (Real.pi / 4 * Real.cos θ + Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨harg_gt, harg_lt⟩
  positivity

private theorem log_one_add_eq_lintegral {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.log (1 + x)) =
      ∫⁻ u in Ioi (0 : ℝ), {v : ℝ | v < x}.indicator (fun v ↦ ENNReal.ofReal ((v + 1)⁻¹)) u := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ (u + 1)⁻¹) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    rw [uIcc_of_le hx] at hu
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := linarith [hu.1]))
  have hint_eq : Real.log (1 + x) = ∫ u in Ioc (0 : ℝ) x, (u + 1)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hx]
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (u + 1)⁻¹ u := by
      intro u hu
      rw [uIcc_of_le hx] at hu
      have hu1 : u + 1 ≠ 0 := by linarith [hu.1]
      have hd := (Real.hasDerivAt_log hu1).comp u ((hasDerivAt_id u).add_const (1 : ℝ))
      exact hd.congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [add_comm]
  rw [hint_eq]
  have hint_on : IntegrableOn (fun u : ℝ ↦ (u + 1)⁻¹) (Ioc (0 : ℝ) x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hint
  rw [ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
      have hu0 : 0 < u := hu.1
      positivity)]
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton x)] with u hu
  have hne : u ≠ x := by simpa using hu
  simp only [indicator, mem_Ioc, mem_Ioi, mem_ofPred_eq]
  by_cases hu0 : 0 < u
  · by_cases hux : u < x
    · simp [hu0, hux, hux.le]
    · have hgt : ¬ u ≤ x := by
        push Not at hux; exact not_le.2 (lt_of_le_of_ne hux hne.symm)
      simp [hu0, hux, hgt]
  · simp [hu0]

/-- Layer-cake tail-integral identity for the Area Spectral Efficiency (Eq. (25)):
`ASE(λ) = λ * E[log_2(1 + SINR)] = (λ / ln 2) * ∫_{0}^{∞} Pr[SINR > u] / (u + 1) du`. -/
theorem ase_eq_integral_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {sinr : Ω → ℝ} (hmeas : Measurable sinr) (hnonneg : ∀ ω, 0 ≤ sinr ω)
    (hint : Integrable (fun ω ↦ Real.log (1 + sinr ω)) P) (lam : ℝ) :
    areaSpectralEfficiency P sinr lam =
      (lam / Real.log 2) * ∫ u in Ioi (0 : ℝ), P.real {ω | u < sinr ω} / (u + 1) := by
  unfold areaSpectralEfficiency
  have hlogb : (fun ω ↦ Real.logb 2 (1 + sinr ω)) =
      fun ω ↦ Real.log (1 + sinr ω) / Real.log 2 := by
    ext ω; rfl
  have hlog_nn : ∀ ω, 0 ≤ Real.log (1 + sinr ω) := fun ω ↦
    Real.log_nonneg (by linarith [hnonneg ω])
  have hS_meas : MeasurableSet {p : Ω × ℝ | p.2 < sinr p.1} :=
    measurableSet_lt measurable_snd (hmeas.comp measurable_fst)
  have hf_meas : AEMeasurable
      (fun p : Ω × ℝ ↦ {q : Ω × ℝ | q.2 < sinr q.1}.indicator
        (fun q ↦ ENNReal.ofReal ((q.2 + 1)⁻¹)) p)
      (P.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((ENNReal.measurable_ofReal.comp
      ((measurable_snd.add measurable_const).inv)).indicator hS_meas).aemeasurable
  have hton := lintegral_prod _ hf_meas
  have hton_symm := lintegral_prod_symm _ hf_meas
  have hlhs : ∫⁻ ω, ENNReal.ofReal (Real.log (1 + sinr ω)) ∂P =
      ∫⁻ ω, ∫⁻ u in Ioi (0 : ℝ),
        {q : Ω × ℝ | q.2 < sinr q.1}.indicator
          (fun q ↦ ENNReal.ofReal ((q.2 + 1)⁻¹)) (ω, u) ∂volume ∂P := by
    congr 1
    ext ω
    rw [log_one_add_eq_lintegral (hnonneg ω)]
    congr 1
  have hrhs : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ ω,
      {q : Ω × ℝ | q.2 < sinr q.1}.indicator
        (fun q ↦ ENNReal.ofReal ((q.2 + 1)⁻¹)) (ω, u) ∂P ∂volume =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (P.real {ω | u < sinr ω} / (u + 1)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hset_u : MeasurableSet {ω | u < sinr ω} := measurableSet_lt measurable_const hmeas
    have hcongr_u : (fun ω ↦ {q : Ω × ℝ | q.2 < sinr q.1}.indicator
        (fun q ↦ ENNReal.ofReal ((q.2 + 1)⁻¹)) (ω, u)) =
        {ω | u < sinr ω}.indicator (fun _ ↦ ENNReal.ofReal ((u + 1)⁻¹)) := by
      ext ω; simp [indicator]
    rw [hcongr_u, lintegral_indicator hset_u, setLIntegral_const, mul_comm,
      div_eq_mul_inv, ENNReal.ofReal_mul measureReal_nonneg]
    congr 1
    exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
  have heq_enn : ENNReal.ofReal (∫ ω, Real.log (1 + sinr ω) ∂P) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (P.real {ω | u < sinr ω} / (u + 1)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hlog_nn),
      hlhs, ← hton, hton_symm, hrhs]
  have hnn_tail : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ P.real {ω | u < sinr ω} / (u + 1) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    exact div_nonneg measureReal_nonneg (by linarith)
  have hint_tail : IntegrableOn (fun u : ℝ ↦ P.real {ω | u < sinr ω} / (u + 1)) (Ioi (0 : ℝ)) := by
    refine ⟨?_, ?_⟩
    · have hmeas_p : Measurable (fun u : ℝ ↦ P {ω | u < sinr ω}) := by
        have h1 : (fun u : ℝ ↦ P {ω | u < sinr ω}) =
            fun u : ℝ ↦ ∫⁻ ω, {q : Ω × ℝ | q.2 < sinr q.1}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (ω, u) ∂P := by
          ext u
          have hset_u : MeasurableSet {ω | u < sinr ω} := measurableSet_lt measurable_const hmeas
          have hcongr_u : (fun ω ↦ {q : Ω × ℝ | q.2 < sinr q.1}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (ω, u)) =
              {ω | u < sinr ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            ext ω; simp [indicator]
          rw [hcongr_u, lintegral_indicator hset_u, setLIntegral_const, one_mul]
        rw [h1]
        exact Measurable.lintegral_prod_left' (measurable_const.indicator hS_meas)
      exact ((hmeas_p.ennreal_toReal.div (measurable_id.add measurable_const)).aestronglyMeasurable)
    · rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi hnn_tail),
        ← heq_enn]
      exact ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint_tail
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn_tail)] at heq_enn
  have hmain : ∫ ω, Real.log (1 + sinr ω) ∂P =
      ∫ u in Ioi (0 : ℝ), P.real {ω | u < sinr ω} / (u + 1) :=
    (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg hlog_nn)
      (integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi hnn_tail))).1 heq_enn
  rw [hlogb, integral_div, hmain]
  ring

/-- Specialization of `ase_eq_integral_tail` to the random network SINR `networkSinr` of Eq. (6)
under strongest-received-power BS association, bridging `areaSpectralEfficiency` directly to the
semantic SINR coverage probability `coverageProb` (Section III-D, Eq. (25)):
`ASE(λ) = (λ / ln 2) * ∫_{0}^{∞} p_c(λ, u) / (u + 1) du`. -/
theorem ase_networkSinr_eq_integral_coverageProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {αNL αL η : ℝ} (hη : 0 ≤ η)
    {NNL NL : Ω → Measure ℝ} (hNNL : Measurable NNL) (hNL : Measurable NL)
    (hint : Integrable (fun ω ↦ Real.log (1 + networkSinr αNL αL η NNL NL ω)) P)
    (lam : ℝ) :
    areaSpectralEfficiency P (networkSinr αNL αL η NNL NL) lam =
      (lam / Real.log 2) *
        ∫ u in Ioi (0 : ℝ), coverageProb P αNL αL η NNL NL u / (u + 1) := by
  rw [ase_eq_integral_tail P (measurable_networkSinr αNL αL η hNNL hNL)
    (networkSinr_nonneg hη NNL NL) hint lam]
  simp only [coverageProb_def]

/-- End-to-end Area Spectral Efficiency evaluation (Section III-D, Eq. (25) combined with
Theorem 2, Eqs. (10)–(12)): expresses `areaSpectralEfficiency` of the semantic random network SINR
`networkSinr` directly in terms of the analytical NLOS and LOS Gil–Pelaez/PGFL double integrals
`tierCoverageIntegral`. -/
theorem ase_networkSinr_eq_integral_tierCoverageIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {NNL NL : Ω → Measure ℝ} {ΛNL ΛL lamNL lamL : ℝ → ℝ}
    (hNNL : IsPoissonRandomMeasure P NNL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t)))
    (hNL : IsPoissonRandomMeasure P NL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t)))
    (hindep : IndepFun NNL NL P)
    (hlamNL_meas : Measurable lamNL) (hlamNL_nonneg : ∀ t, 0 ≤ lamNL t)
    (hlamL_meas : Measurable lamL) (hlamL_nonneg : ∀ t, 0 ≤ lamL t)
    {αNL αL η : ℝ} (hαNL : 0 < αNL) (hαL : 0 < αL) (hη : 0 < η)
    (hΛNL_nonneg : ∀ r > 0, 0 ≤ ΛNL r)
    (hΛNL_eq : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t))
        (Ioc (0 : ℝ) r) = ENNReal.ofReal (ΛNL r))
    (hΛL_nonneg : ∀ r > 0, 0 ≤ ΛL r)
    (hΛL_eq : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t))
        (Ioc (0 : ℝ) r) = ENNReal.ofReal (ΛL r))
    (hintL : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αNL * t ^ (-αL)| 1 * lamL t)
      (Ioi (y ^ (αNL / αL))))
    (hintNL : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αNL * t ^ (-αNL)| 1 * lamNL t)
      (Ioi y))
    (hintNL_cross : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αL * t ^ (-αNL)| 1 * lamNL t)
      (Ioi (y ^ (αL / αNL))))
    (hintL_self : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αL * t ^ (-αL)| 1 * lamL t)
      (Ioi y))
    (hint_cf_NL : ∀ y > 0,
      Integrable (fun ω : ℝ ↦ condCharFunInvSinr αNL αL lamNL lamL η y ω))
    (hint_cf_L : ∀ y > 0,
      Integrable (fun ω : ℝ ↦ condCharFunInvSinr αL αNL lamL lamNL η y ω))
    (hint_log : Integrable (fun ω ↦ Real.log (1 + networkSinr αNL αL η NNL NL ω)) P)
    (lam : ℝ) :
    areaSpectralEfficiency P (networkSinr αNL αL η NNL NL) lam =
      (lam / Real.log 2) * ∫ u in Ioi (0 : ℝ),
        (tierCoverageIntegral αNL αL ΛNL ΛL lamNL lamL η u +
          tierCoverageIntegral αL αNL ΛL ΛNL lamL lamNL η u) / (u + 1) := by
  have := hNNL.isProbabilityMeasure
  rw [ase_networkSinr_eq_integral_coverageProb P hη.le hNNL.measurable hNL.measurable
    hint_log lam]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [coverageProb_eq_tierCoverageIntegral hNNL hNL hindep
    hlamNL_meas hlamNL_nonneg hlamL_meas hlamL_nonneg
    hαNL hαL hη hu hΛNL_nonneg hΛNL_eq hΛL_nonneg hΛL_eq
    hintL hintNL hintNL_cross hintL_self hint_cf_NL hint_cf_L]

/-- Joint non-vacuity verification on the concrete small-cell network benchmark parameters
from Section IV (`P_t = 24 dBm`, `A^NL = 10^(-3.29)`, `A^L = 10^(-4.14)`, `α^NL = 3.75`,
`α^L = 2.09`, `η = -95 dBm`, `d = 250 m`, `λ = 10 BSs/km^2`, `m^NL = 2`, `m^L = 4`, `N_G = 30`):
all positivity, path-loss exponent, Nakagami-`m`, and Gauss–Chebyshev quadrature conditions hold
simultaneously with strictly positive intensity densities. -/
theorem smallCellBenchmark_joint_satisfiable :
    ∃ (B_NL B_L α_NL α_L η d lam m_NL m_L : ℝ) (N_G : ℕ),
      0 < B_NL ∧ 0 < B_L ∧ 2 < α_NL ∧ 2 < α_L ∧ 0 < η ∧ 0 < d ∧ 0 < lam ∧
      0 < m_NL ∧ 0 < m_L ∧ 1 ≤ N_G ∧
      0 < nakagamiNlosIntensity m_NL B_NL α_NL lam d 1 ∧
      0 < nakagamiLosIntensity m_L B_L α_L lam d 1 ∧
      0 < gcqNode N_G 1 ∧ 0 < gcqWeight N_G 1 := by
  refine ⟨10 ^ (-3.29 : ℝ), 10 ^ (-4.14 : ℝ), 3.75, 2.09, 10 ^ (-9.5 : ℝ),
    250, 10, 2, 4, 30, ?_⟩
  refine ⟨by positivity, by positivity, by norm_num, by norm_num, by positivity,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [nakagamiNlosIntensity_def]
    have h1 : 0 < Real.Gamma 2 := Real.Gamma_pos_of_pos (by norm_num)
    have h2 : 0 < Real.upperIncompleteGamma (2 / 3.75 + 2)
        (2 / (10 : ℝ) ^ (-3.29 : ℝ) * (250 / 1) ^ (3.75 : ℝ)) :=
      Real.upperIncompleteGamma_pos (by norm_num) _
    positivity
  · rw [nakagamiLosIntensity_def]
    have h1 : 0 < Real.Gamma 4 := Real.Gamma_pos_of_pos (by norm_num)
    have hreg : 0 < TauCeti.regularizedGamma (2 / 2.09 + 4)
        (4 / (10 : ℝ) ^ (-4.14 : ℝ) * (250 / 1) ^ (2.09 : ℝ)) :=
      TauCeti.regularizedGamma_pos (by norm_num) (by positivity)
    have h2 : 0 < TauCeti.lowerIncompleteGamma (2 / 2.09 + 4)
        (4 / (10 : ℝ) ^ (-4.14 : ℝ) * (250 / 1) ^ (2.09 : ℝ)) := by
      have hdiv := TauCeti.regularizedGamma_eq_div (2 / 2.09 + 4)
        (4 / (10 : ℝ) ^ (-4.14 : ℝ) * (250 / 1) ^ (2.09 : ℝ))
      have hmul : TauCeti.lowerIncompleteGamma (2 / 2.09 + 4)
          (4 / (10 : ℝ) ^ (-4.14 : ℝ) * (250 / 1) ^ (2.09 : ℝ)) =
          TauCeti.regularizedGamma (2 / 2.09 + 4)
            (4 / (10 : ℝ) ^ (-4.14 : ℝ) * (250 / 1) ^ (2.09 : ℝ)) *
          Real.Gamma (2 / 2.09 + 4) := by
        rw [hdiv, div_mul_cancel₀ _ (Real.Gamma_pos_of_pos (by norm_num)).ne']
      rw [hmul]
      have hG : 0 < Real.Gamma (2 / 2.09 + 4) := Real.Gamma_pos_of_pos (by norm_num)
      positivity
    positivity
  · exact gcqNode_pos (by norm_num) le_rfl (by norm_num)
  · exact gcqWeight_pos (by norm_num) le_rfl (by norm_num)

end Papers.arxiv_1702_04936
