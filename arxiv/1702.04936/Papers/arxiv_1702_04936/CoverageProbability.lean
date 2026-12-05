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

public import Papers.arxiv_1702_04936.GilPelaezPgfl

import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
import PaperLib.Probability.StochasticGeometry.PalmCalculus
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# SINR Coverage Probability under Generalized Fading (Theorem 2)

Formalizes the semantic random downlink network SINR `networkSinr` on `(Ω, P)` induced by displaced
1D NLOS and LOS point processes under strongest-received-power base-station association, defines the
event-probability coverage functions `coverageProbNlos`, `coverageProbLos`, and `coverageProb`, and
proves Theorem 2 (Eqs. (10)–(12)) via nearest-point reduced Slivnyak–Mecke Palm conditioning,
disjoint Poisson restriction independence, and zero-measure cross-tier tie elimination.

## Main declarations

- `Papers.arxiv_1702_04936.tierCoverageIntegral`: analytical Gil–Pelaez/PGFL double integral from
  Eqs. (11)–(12) for a serving/interfering tier pair `(S, I)`.
- `Papers.arxiv_1702_04936.tierSinr`,
  `Papers.arxiv_1702_04936.networkSinr`: random downlink SINR when associated with the strongest
  BS in a given tier and under strongest-received-power selection across NLOS and LOS tiers
  (Eqs. (6)–(8)).
- `Papers.arxiv_1702_04936.coverageProbNlos`,
  `Papers.arxiv_1702_04936.coverageProbLos`,
  `Papers.arxiv_1702_04936.coverageProb`: semantic event-probability definitions of
  `p_c^NL(λ, T) = Pr[SINR > T ∧ P^NL > P^L]`, `p_c^L(λ, T) = Pr[SINR > T ∧ P^L > P^NL]`, and
  `p_c(λ, T) = Pr[SINR > T]` on `(Ω, P)`.
- `Papers.arxiv_1702_04936.coverageProb_eq_totalProb`: Law of Total Probability decomposition
  `coverageProb = coverageProbNlos + coverageProbLos` (Eq. (10)), eliminating cross-tier received
  power ties via atomlessness of the continuous intensity measure.
- `Papers.arxiv_1702_04936.coverageProbNlos_eq_tierCoverageIntegral_of_ae_ne`,
  `Papers.arxiv_1702_04936.coverageProbLos_eq_tierCoverageIntegral_of_ae_ne`,
  `Papers.arxiv_1702_04936.coverageProbNlos_eq_tierCoverageIntegral`,
  `Papers.arxiv_1702_04936.coverageProbLos_eq_tierCoverageIntegral`,
  `Papers.arxiv_1702_04936.coverageProb_eq_tierCoverageIntegral`: Theorem 2 (Eqs. (10)–(12))
  equating the semantic SINR coverage probabilities to the analytical Gil–Pelaez/PGFL double
  integrals.

## Source correspondence

- `Draft_ICC2017_v4.tex` (`arXiv:1702.04936v1`):
  - Section II-A & II-B, Eqs. (6)–(8): `tierSinr`, `networkSinr`.
  - Section III-A, Eq. (9) & Theorem 2 (Eqs. (10)–(12)):
    `coverageProb`, `coverageProbNlos`, `coverageProbLos`, `tierCoverageIntegral`,
    `coverageProb_eq_totalProb`, `coverageProbNlos_eq_tierCoverageIntegral`,
    `coverageProbLos_eq_tierCoverageIntegral`, `coverageProb_eq_tierCoverageIntegral`.
  - Appendix (Eqs. (28)–(34)): nearest-point reduced Slivnyak–Mecke Palm conditioning proof of
    Theorem 2.

## Formalization notes

- Theorem 2 makes explicit `0 < η`, interference-tail integrability for the Campbell/Kingman PGFL
  evaluation, and `L¹` integrability of conditional characteristic functions (`hint_cf_NL`,
  `hint_cf_L`) for Gil–Pelaez dominated convergence and atomlessness of `1 / SINR` at `1 / T`;
  see `Papers/arxiv-1702.04936/README.md`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1702_04936

/-- Semantic NLOS-associated SINR coverage probability
`p_c^NL(λ, T) = Pr[SINR > T ∧ P^NL > P^L]` on `(Ω, P)` (Appendix Eq. (28)). -/
@[expose] def coverageProbNlos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (αNL αL η : ℝ) (NNL NL : Ω → Measure ℝ) (T : ℝ) : ℝ :=
  P.real {u | T < networkSinr αNL αL η NNL NL u ∧
    (nearestPointDistance (NL u)) ^ (-αL) < (nearestPointDistance (NNL u)) ^ (-αNL)}

/-- Defining equation for `coverageProbNlos`. -/
theorem coverageProbNlos_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (αNL αL η : ℝ) (NNL NL : Ω → Measure ℝ) (T : ℝ) :
    coverageProbNlos P αNL αL η NNL NL T =
      P.real {u | T < networkSinr αNL αL η NNL NL u ∧
        (nearestPointDistance (NL u)) ^ (-αL) < (nearestPointDistance (NNL u)) ^ (-αNL)} :=
  rfl

/-- Semantic LOS-associated SINR coverage probability
`p_c^L(λ, T) = Pr[SINR > T ∧ P^L > P^NL]` on `(Ω, P)` (Appendix Eq. (28)). -/
@[expose] def coverageProbLos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (αNL αL η : ℝ) (NNL NL : Ω → Measure ℝ) (T : ℝ) : ℝ :=
  P.real {u | T < networkSinr αNL αL η NNL NL u ∧
    (nearestPointDistance (NNL u)) ^ (-αNL) < (nearestPointDistance (NL u)) ^ (-αL)}

/-- Defining equation for `coverageProbLos`. -/
theorem coverageProbLos_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (αNL αL η : ℝ) (NNL NL : Ω → Measure ℝ) (T : ℝ) :
    coverageProbLos P αNL αL η NNL NL T =
      P.real {u | T < networkSinr αNL αL η NNL NL u ∧
        (nearestPointDistance (NNL u)) ^ (-αNL) < (nearestPointDistance (NL u)) ^ (-αL)} :=
  rfl

/-- Semantic total downlink SINR coverage probability `p_c(λ, T) = Pr[SINR > T]` on `(Ω, P)`
(Section III-A, Eq. (9)). -/
@[expose] def coverageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (αNL αL η : ℝ) (NNL NL : Ω → Measure ℝ) (T : ℝ) : ℝ :=
  P.real {u | T < networkSinr αNL αL η NNL NL u}

/-- Defining equation for `coverageProb`. -/
theorem coverageProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (αNL αL η : ℝ) (NNL NL : Ω → Measure ℝ) (T : ℝ) :
    coverageProb P αNL αL η NNL NL T =
      P.real {u | T < networkSinr αNL αL η NNL NL u} :=
  rfl

/-! ### Nearest-point reduced Slivnyak–Mecke conditioning and Theorem 2 -/

private lemma intensity_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ} {lam : ℝ → ℝ}
    (hN : IsPoissonRandomMeasure P N
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lam t)))
    (hfin_Ioc : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lam t))
        (Ioc (0 : ℝ) r) < ∞) :
    let μ : Measure ℝ :=
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lam t)
    SigmaFinite μ ∧ NullSingletonClass μ ∧ μ (Iic 0) = 0 ∧
      ∀ᵐ u ∂P, (N u).IsIntegerValued ∧ (∀ R > 0, N u (Ioc 0 R) < ∞) ∧
        N u (Iic 0) = 0 ∧ ∀ x : ℝ, N u {x} ≤ 1 := by
  intro μ
  have hIic : μ (Iic (0 : ℝ)) = 0 := by
    dsimp [μ]
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hempty : Iic (0 : ℝ) ∩ Ioi (0 : ℝ) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_lt_of_ge hx.1 hx.2
    simp [hempty]
  have hsf : SigmaFinite μ := by
    refine ⟨⟨⟨fun n : ℕ ↦ Iic ((n : ℝ) + 1), fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
    · have hsub : Iic ((n : ℝ) + 1) ⊆ Iic (0 : ℝ) ∪ Ioc (0 : ℝ) ((n : ℝ) + 1) :=
        fun x hx ↦ (le_or_gt x 0).imp id fun hx0 ↦ ⟨hx0, hx⟩
      refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
      rw [hIic, zero_add]
      exact hfin_Ioc ((n : ℝ) + 1) (by positivity)
    · ext x
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, by linarith⟩
  have hnull : NullSingletonClass μ := ⟨fun x ↦ by
    dsimp [μ]
    rw [withDensity_apply _ (measurableSet_singleton x)]
    have h0 : (volume.restrict (Ioi (0 : ℝ))) {x} = 0 :=
      nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le (Ioi (0 : ℝ)) {x}).trans_eq Real.volume_singleton)
    simp [Measure.restrict_eq_zero.mpr h0]⟩
  have := hN.isProbabilityMeasure
  have hae_int : ∀ᵐ u ∂P, (N u).IsIntegerValued := hN.ae_isIntegerValued
  have hae_simp : ∀ᵐ u ∂P, ∀ x : ℝ, N u {x} ≤ 1 := hN.ae_apply_singleton_le_one
  have hae_fin : ∀ᵐ u ∂P, ∀ R > 0, N u (Ioc 0 R) < ∞ := by
    have hnat : ∀ᵐ u ∂P, ∀ n : ℕ, N u (Ioc 0 ((n : ℝ) + 1)) < ∞ :=
      ae_all_iff.mpr fun n ↦ hN.ae_lt_top measurableSet_Ioc (hfin_Ioc ((n : ℝ) + 1) (by positivity))
    filter_upwards [hnat] with u hu R _
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact (measure_mono (Ioc_subset_Ioc_right (by linarith : R ≤ (n : ℝ) + 1))).trans_lt (hu n)
  have hae_Iic : ∀ᵐ u ∂P, N u (Iic 0) = 0 := by
    have hv := hN.voidProb_eq (A := Iic (0 : ℝ)) measurableSet_Iic
    rw [Measure.voidProb_def, hIic, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff
      (measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Iic).comp hN.measurable)
        measurable_const)).mpr hv
  refine ⟨hsf, hnull, hIic, ?_⟩
  filter_upwards [hae_int, hae_fin, hae_Iic, hae_simp] with u h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private lemma measurable_restrict_Ioi_prod :
    Measurable fun p : ℝ × Measure ℝ ↦ p.2.restrict (Ioi p.1) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun p : ℝ × Measure ℝ ↦ (p.2.restrict (Ioi p.1)) A) =
      fun p : ℝ × Measure ℝ ↦
        ⨆ q : ℚ, {y : ℝ | y < (q : ℝ)}.indicator (fun _ ↦ p.2 (A ∩ Ioi (q : ℝ))) p.1 := by
    ext ⟨y, ν⟩
    rw [Measure.restrict_apply hA]
    refine le_antisymm ?_ (iSup_le fun q ↦ ?_)
    · let B : ℕ → Set ℝ := fun n ↦ A ∩ Ioi (y + 1 / ((n : ℝ) + 1))
      have hB_mono : Monotone B := fun m n hmn z hz ↦
        ⟨hz.1, lt_of_le_of_lt (by gcongr) hz.2⟩
      have hB_union : (⋃ n : ℕ, B n) = A ∩ Ioi y := by
        refine Subset.antisymm
          (iUnion_subset fun n z hz ↦
            ⟨hz.1, lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hz.2⟩)
          fun z hz ↦ ?_
        have hyz : y < z := hz.2
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hyz)
        exact mem_iUnion.mpr ⟨n, hz.1, mem_Ioi.mpr (by linarith)⟩
      rw [← hB_union, hB_mono.measure_iUnion]
      refine iSup_le fun n ↦ ?_
      obtain ⟨q, hyq, hqn⟩ :=
        exists_rat_btwn (lt_add_of_pos_right y (by positivity : 0 < 1 / ((n : ℝ) + 1)))
      have hsub : B n ⊆ A ∩ Ioi (q : ℝ) := fun z hz ↦ ⟨hz.1, lt_trans hqn hz.2⟩
      refine (measure_mono hsub).trans ?_
      exact le_iSup_of_le q (by simp [hyq])
    · by_cases hyq : y < (q : ℝ)
      · simp only [mem_ofPred_eq, hyq, indicator_of_mem]
        exact measure_mono fun z hz ↦ ⟨hz.1, lt_trans hyq hz.2⟩
      · simp [hyq]
  rw [heq]
  refine Measurable.iSup fun q : ℚ ↦ ?_
  have hm1 : Measurable fun p : ℝ × Measure ℝ ↦ p.2 (A ∩ Ioi (q : ℝ)) :=
    (Measure.measurable_coe (hA.inter measurableSet_Ioi)).comp measurable_snd
  have hs1 : MeasurableSet {p : ℝ × Measure ℝ | p.1 < (q : ℝ)} :=
    measurableSet_lt measurable_fst measurable_const
  convert hm1.indicator hs1 using 1
  ext ⟨y, ν⟩
  by_cases hyq : y < (q : ℝ) <;> simp [hyq]

private def voidAfter (r : ℝ) (ν : Measure ℝ) : Prop :=
  ∃ q : ℚ, r < (q : ℝ) ∧ ν (Ioc 0 (q : ℝ)) = 0

private lemma measurableSet_voidAfter :
    MeasurableSet {p : ℝ × Measure ℝ | voidAfter p.1 p.2} := by
  have heq : {p : ℝ × Measure ℝ | voidAfter p.1 p.2} =
      ⋃ q : ℚ, {r : ℝ | r < (q : ℝ)} ×ˢ {ν : Measure ℝ | ν (Ioc 0 (q : ℝ)) = 0} := by
    ext ⟨r, ν⟩
    simp [voidAfter]
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦
    (measurableSet_lt measurable_id measurable_const).prod
      (measurableSet_eq_fun (Measure.measurable_coe measurableSet_Ioc) measurable_const)

private lemma voidAfter_iff {ν : Measure ℝ} (hint : ν.IsIntegerValued)
    (hfin : ∀ R > 0, ν (Ioc 0 R) < ∞) {r : ℝ} (hr : 0 < r) :
    voidAfter r ν ↔ ν (Ioc 0 r) = 0 := by
  refine ⟨fun ⟨q, hrq, hq0⟩ ↦ measure_mono_null (Ioc_subset_Ioc_right hrq.le) hq0, fun h0 ↦ ?_⟩
  let E : ℕ → Set ℝ := fun n ↦ Ioc 0 (r + 1 / ((n : ℝ) + 1))
  have hE_anti : Antitone E := fun m n hmn ↦ Ioc_subset_Ioc_right (by gcongr)
  have hE_inter : (⋂ n : ℕ, E n) = Ioc 0 r := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (subset_iInter fun n ↦ Ioc_subset_Ioc_right (le_add_of_nonneg_right (by positivity)))
    refine ⟨(mem_iInter.mp hx 0).1, ?_⟩
    by_contra! hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    have hxn : x ≤ r + 1 / ((n : ℝ) + 1) := (mem_iInter.mp hx n).2
    linarith
  have hE0_fin : ∃ n : ℕ, ν (E n) ≠ ∞ :=
    ⟨0, (hfin (r + 1 / (((0 : ℕ) : ℝ) + 1)) (by positivity)).ne⟩
  have hiInf : (⨅ n : ℕ, ν (E n)) = 0 := by
    rw [← hE_anti.measure_iInter (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hE0_fin,
      hE_inter, h0]
  have hex : ∃ n : ℕ, ν (E n) = 0 := by
    by_contra! hall
    have hge1 : (1 : ℝ≥0∞) ≤ ⨅ n : ℕ, ν (E n) :=
      le_iInf fun n ↦ hint.one_le_apply (hall n)
    exact absurd (hiInf ▸ hge1) (by norm_num)
  obtain ⟨n, hn0⟩ := hex
  obtain ⟨q, hrq, hqn⟩ :=
    exists_rat_btwn (lt_add_of_pos_right r (by positivity : 0 < 1 / ((n : ℝ) + 1)))
  exact ⟨q, hrq, measure_mono_null (Ioc_subset_Ioc_right hqn.le) hn0⟩

private def palmEventSet (αS αI η T : ℝ) : Set (ℝ × Measure ℝ × Measure ℝ) :=
  {p | 0 < p.1 ∧
    voidAfter p.1 p.2.1 ∧
    voidAfter (p.1 ^ (αS / αI)) p.2.2 ∧
    (interferenceFunctional αI (p.2.2.restrict (Ioi (p.1 ^ (αS / αI)))) +
      interferenceFunctional αS (p.2.1.restrict (Ioi p.1)) + η) * p.1 ^ αS < 1 / T}

private lemma measurableSet_palmEventSet (αS αI η T : ℝ) :
    MeasurableSet (palmEventSet αS αI η T) := by
  have hm1 : MeasurableSet {p : ℝ × Measure ℝ × Measure ℝ | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hm2 : MeasurableSet {p : ℝ × Measure ℝ × Measure ℝ | voidAfter p.1 p.2.1} :=
    measurableSet_voidAfter.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm3 : MeasurableSet {p : ℝ × Measure ℝ × Measure ℝ | voidAfter (p.1 ^ (αS / αI)) p.2.2} :=
    measurableSet_voidAfter.preimage
      (((by fun_prop : Measurable fun x : ℝ ↦ x ^ (αS / αI)).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  have hresI : Measurable fun p : ℝ × Measure ℝ × Measure ℝ ↦
      p.2.2.restrict (Ioi (p.1 ^ (αS / αI))) :=
    measurable_restrict_Ioi_prod.comp
      (((by fun_prop : Measurable fun x : ℝ ↦ x ^ (αS / αI)).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  have hresS : Measurable fun p : ℝ × Measure ℝ × Measure ℝ ↦ p.2.1.restrict (Ioi p.1) :=
    measurable_restrict_Ioi_prod.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hI : Measurable fun p : ℝ × Measure ℝ × Measure ℝ ↦
      interferenceFunctional αI (p.2.2.restrict (Ioi (p.1 ^ (αS / αI)))) :=
    ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αI)).stronglyMeasurable.integral_kernel
      (κ := ⟨_, hresI⟩)).measurable
  have hS : Measurable fun p : ℝ × Measure ℝ × Measure ℝ ↦
      interferenceFunctional αS (p.2.1.restrict (Ioi p.1)) :=
    ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αS)).stronglyMeasurable.integral_kernel
      (κ := ⟨_, hresS⟩)).measurable
  have hm4 : MeasurableSet {p : ℝ × Measure ℝ × Measure ℝ |
      (interferenceFunctional αI (p.2.2.restrict (Ioi (p.1 ^ (αS / αI)))) +
        interferenceFunctional αS (p.2.1.restrict (Ioi p.1)) + η) * p.1 ^ αS < 1 / T} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact hm1.inter (hm2.inter (hm3.inter hm4))

private lemma palm_pointwise_identity {αS αI η T : ℝ}
    (hαS : 0 < αS) (hαI : 0 < αI) (hη : 0 < η) (hT : 0 < T)
    {μS μI : Measure ℝ}
    (hintS : μS.IsIntegerValued) (hfinS : ∀ R > 0, μS (Ioc 0 R) < ∞)
    (hIicS : μS (Iic 0) = 0) (hsimpS : ∀ x, μS {x} ≤ 1)
    (hintI : μI.IsIntegerValued) (hfinI : ∀ R > 0, μI (Ioc 0 R) < ∞) :
    {p : Measure ℝ × Measure ℝ |
        T < tierSinr αS αI η p.1 p.2 ∧
          (nearestPointDistance p.2) ^ (-αI) < (nearestPointDistance p.1) ^ (-αS)}.indicator
      (1 : Measure ℝ × Measure ℝ → ℝ≥0∞) (μS, μI) =
      ∫⁻ x, (palmEventSet αS αI η T).indicator 1 (x, μS - Measure.dirac x, μI) ∂μS := by
  let f : ℝ → ℝ≥0∞ := fun x ↦
    (palmEventSet αS αI η T).indicator 1 (x, μS - Measure.dirac x, μI)
  by_cases hIoi : μS (Ioi 0) = 0
  · have hμS_zero : μS = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
      rw [huniv]
      exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp [hIicS, hIoi]))
    have hy0 : nearestPointDistance μS = 0 := nearestPointDistance_eq_zero_of_Ioi_eq_zero hIoi
    have hnot : (μS, μI) ∉ {p : Measure ℝ × Measure ℝ |
        T < tierSinr αS αI η p.1 p.2 ∧
          (nearestPointDistance p.2) ^ (-αI) < (nearestPointDistance p.1) ^ (-αS)} := by
      rintro ⟨_, hlt⟩
      dsimp only at hlt
      rw [hy0, Real.zero_rpow (neg_ne_zero.mpr hαS.ne')] at hlt
      exact not_lt_of_ge (Real.rpow_nonneg (nearestPointDistance_nonneg μI) (-αI)) hlt
    change ({p : Measure ℝ × Measure ℝ |
        T < tierSinr αS αI η p.1 p.2 ∧
          (nearestPointDistance p.2) ^ (-αI) < (nearestPointDistance p.1) ^ (-αS)}.indicator
      (1 : Measure ℝ × Measure ℝ → ℝ≥0∞) (μS, μI)) = ∫⁻ x, f x ∂μS
    rw [indicator_of_notMem hnot, hμS_zero, lintegral_zero_measure]
  · obtain ⟨hy₀_pos, hy₀_mem, hIoo_zero⟩ := nearestPointDistance_pos_and_mem hintS hfinS hIoi
    set y₀ : ℝ := nearestPointDistance μS
    have hf_meas : Measurable f := by
      have hcov : (⋃ n : ℕ, Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1)) = univ := by
        ext z
        simp only [mem_iUnion, mem_Ioo, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge |z|
        exact ⟨n, by linarith [(abs_lt.mp (lt_of_le_of_lt hn (lt_add_one (n : ℝ)))).1],
          by linarith [(abs_lt.mp (lt_of_le_of_lt hn (lt_add_one (n : ℝ)))).2]⟩
      have hfin_cov (n : ℕ) : μS (Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1)) < ∞ := by
        have hsub : Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) ⊆ Iic 0 ∪ Ioc 0 ((n : ℝ) + 1) :=
          fun z hz ↦ (le_or_gt z 0).imp id fun hz0 ↦ ⟨hz0, hz.2.le⟩
        refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
        rw [hIicS, zero_add]
        exact hfinS ((n : ℝ) + 1) (by positivity)
      have hm_sub := (Measure.measurable_indicator_forall_lt_top_sub_dirac
        (fun _ ↦ measurableSet_Ioo) hcov).comp
        (measurable_id.prodMk (measurable_const (a := μS)))
      have heq_sub (x : ℝ) : μS - Measure.dirac x =
          {q : ℝ × Measure ℝ | ∀ n : ℕ, q.2 (Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1)) < ∞}.indicator
            (fun q ↦ q.2 - Measure.dirac q.1) (x, μS) := by
        simp [hfin_cov]
      change Measurable fun x : ℝ ↦
        (palmEventSet αS αI η T).indicator 1 (x, μS - Measure.dirac x, μI)
      simp_rw [heq_sub]
      exact (Measurable.indicator measurable_const (measurableSet_palmEventSet αS αI η T)).comp
        (measurable_id.prodMk (hm_sub.prodMk (measurable_const (a := μI))))
    have hy₀_sing : μS {y₀} = 1 := by
      refine le_antisymm (hsimpS y₀) ?_
      have hunion : Ioc 0 y₀ = Ioo 0 y₀ ∪ {y₀} := (Ioo_union_right hy₀_pos).symm
      have hle := hy₀_mem.trans (hunion ▸ measure_union_le (Ioo 0 y₀) {y₀})
      simpa [hIoo_zero] using hle
    have hsub_Ioc : (μS - Measure.dirac y₀) (Ioc 0 y₀) = 0 := by
      have hunion : Ioc 0 y₀ = Ioo 0 y₀ ∪ {y₀} := (Ioo_union_right hy₀_pos).symm
      rw [hunion]
      refine nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans ?_)
      have h1 : (μS - Measure.dirac y₀) (Ioo 0 y₀) = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.sub_le (Ioo 0 y₀)).trans_eq hIoo_zero)
      rw [h1, Measure.sub_dirac_apply_singleton, hy₀_sing]
      simp
    have hcompl_zero : ∫⁻ x in {y₀}ᶜ, f x ∂μS = 0 := by
      have hIio_zero : μS (Iio y₀) = 0 := by
        have hsub : Iio y₀ ⊆ Iic 0 ∪ Ioo 0 y₀ := fun x hx ↦
          (le_or_gt x 0).imp id fun hx0 ↦ ⟨hx0, hx⟩
        exact nonpos_iff_eq_zero.mp
          ((measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hIicS, hIoo_zero])))
      have hcompl_eq : ({y₀}ᶜ : Set ℝ) = Iio y₀ ∪ Ioi y₀ := by
        ext z
        simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
        exact ne_iff_lt_or_gt
      rw [hcompl_eq]
      have hnull_Iio : μS.restrict (Iio y₀) = 0 := Measure.restrict_eq_zero.mpr hIio_zero
      have hdisj : Disjoint (Iio y₀) (Ioi y₀) := disjoint_left.mpr fun z hz1 hz2 ↦
        not_lt_of_ge (le_of_lt hz1) hz2
      rw [Measure.restrict_union hdisj measurableSet_Ioi, hnull_Iio, zero_add]
      refine (setLIntegral_eq_zero_iff measurableSet_Ioi hf_meas).mpr ?_
      refine ae_of_all _ fun x hx ↦ ?_
      have hy₀x : y₀ < x := hx
      have hnot_void : ¬ voidAfter x (μS - Measure.dirac x) := by
        rw [voidAfter_iff (hintS.sub_dirac x)
          (fun R hR ↦ (Measure.sub_le (Ioc 0 R)).trans_lt (hfinS R hR)) (lt_trans hy₀_pos hy₀x)]
        intro h0
        have hy₀_ne : x ∉ ({y₀} : Set ℝ) := fun h ↦ hy₀x.ne' (mem_singleton_iff.mp h)
        have h1 : (1 : ℝ≥0∞) ≤ (μS - Measure.dirac x) (Ioc 0 x) := by
          calc (1 : ℝ≥0∞) = μS {y₀} := hy₀_sing.symm
            _ = (μS - Measure.dirac x) {y₀} :=
                (Measure.sub_dirac_apply_of_notMem μS (measurableSet_singleton y₀) hy₀_ne).symm
            _ ≤ (μS - Measure.dirac x) (Ioc 0 x) :=
                measure_mono (singleton_subset_iff.mpr ⟨hy₀_pos, hy₀x.le⟩)
        exact absurd (h0 ▸ h1) (by norm_num)
      exact indicator_of_notMem (s := palmEventSet αS αI η T) (fun hp ↦ hnot_void hp.2.1) 1
    have hsing_int : ∫⁻ x in {y₀}, f x ∂μS = f y₀ := by
      have hcongr : ∫⁻ x in {y₀}, f x ∂μS = ∫⁻ _ in {y₀}, f y₀ ∂μS :=
        setLIntegral_congr_fun (measurableSet_singleton y₀) fun x hx ↦ by
          rw [mem_singleton_iff.mp hx]
      rw [hcongr, lintegral_const, Measure.restrict_apply_univ, hy₀_sing, mul_one]
    have hsplit : ∫⁻ x, f x ∂μS = f y₀ := by
      rw [← lintegral_add_compl f (measurableSet_singleton y₀), hsing_int, hcompl_zero, add_zero]
    change _ = ∫⁻ x, f x ∂μS
    rw [hsplit]
    dsimp [f]
    have hvoid_S : voidAfter y₀ (μS - Measure.dirac y₀) :=
      (voidAfter_iff (hintS.sub_dirac y₀)
        (fun R hR ↦ (Measure.sub_le (Ioc 0 R)).trans_lt (hfinS R hR)) hy₀_pos).mpr hsub_Ioc
    have hvoid_I_iff : voidAfter (y₀ ^ (αS / αI)) μI ↔
        (nearestPointDistance μI) ^ (-αI) < y₀ ^ (-αS) :=
      (voidAfter_iff hintI hfinI (Real.rpow_pos_of_pos hy₀_pos _)).trans
        (nearestPointDistance_rpow_neg_lt_iff hintI hfinI hαI hy₀_pos).symm
    have hres_S : (μS - Measure.dirac y₀).restrict (Ioi y₀) =
        μS.restrict (Ioi (0 : ℝ) \ {y₀}) := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
        Measure.sub_dirac_apply_of_notMem μS (hA.inter measurableSet_Ioi)
          (fun h ↦ lt_irrefl y₀ h.2)]
      have hset : A ∩ (Ioi (0 : ℝ) \ {y₀}) = (A ∩ Ioo 0 y₀) ∪ (A ∩ Ioi y₀) := by
        ext z
        simp only [mem_inter_iff, mem_Ioi, Set.mem_sdiff, mem_singleton_iff, mem_union, mem_Ioo]
        constructor
        · rintro ⟨hzA, hz0, hzy⟩
          rcases lt_trichotomy z y₀ with hlt | rfl | hgt
          · exact Or.inl ⟨hzA, hz0, hlt⟩
          · exact False.elim (hzy rfl)
          · exact Or.inr ⟨hzA, hgt⟩
        · rintro (⟨hzA, hz0, hlt⟩ | ⟨hzA, hgt⟩)
          · exact ⟨hzA, hz0, hlt.ne⟩
          · exact ⟨hzA, lt_trans hy₀_pos hgt, hgt.ne'⟩
      rw [hset, measure_union
        (disjoint_left.mpr fun z (hz1 : z ∈ A ∩ Ioo 0 y₀) (hz2 : z ∈ A ∩ Ioi y₀) ↦
          not_lt_of_ge hz1.2.2.le hz2.2)
        (hA.inter measurableSet_Ioi),
        measure_mono_null inter_subset_right hIoo_zero, zero_add]
    by_cases hdom : (nearestPointDistance μI) ^ (-αI) < y₀ ^ (-αS)
    · have hdom_Ioc : μI (Ioc 0 (y₀ ^ (αS / αI))) = 0 :=
        (nearestPointDistance_rpow_neg_lt_iff hintI hfinI hαI hy₀_pos).mp hdom
      have hres_I : μI.restrict (Ioi (y₀ ^ (αS / αI))) = μI.restrict (Ioi (0 : ℝ)) := by
        set a : ℝ := y₀ ^ (αS / αI)
        have ha_pos : 0 < a := Real.rpow_pos_of_pos hy₀_pos _
        ext A hA
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
        have hset : A ∩ Ioi (0 : ℝ) = (A ∩ Ioc 0 a) ∪ (A ∩ Ioi a) := by
          ext z
          simp only [mem_inter_iff, mem_Ioi, mem_union, mem_Ioc]
          refine ⟨fun ⟨hzA, hz0⟩ ↦ (le_or_gt z a).imp (fun hza ↦ ⟨hzA, hz0, hza⟩)
            (fun hza ↦ ⟨hzA, hza⟩), ?_⟩
          rintro (⟨hzA, hz0, _⟩ | ⟨hzA, hza⟩)
          · exact ⟨hzA, hz0⟩
          · exact ⟨hzA, lt_trans ha_pos hza⟩
        rw [hset, measure_union
          (disjoint_left.mpr fun z (hz1 : z ∈ A ∩ Ioc 0 a) (hz2 : z ∈ A ∩ Ioi a) ↦
            not_lt_of_ge hz1.2.2 hz2.2)
          (hA.inter measurableSet_Ioi),
          measure_mono_null inter_subset_right hdom_Ioc, zero_add]
      have hvoid_I : voidAfter (y₀ ^ (αS / αI)) μI := hvoid_I_iff.mpr hdom
      set II := interferenceFunctional αI (μI.restrict (Ioi (0 : ℝ)))
      set IS := interferenceFunctional αS (μS.restrict (Ioi (0 : ℝ) \ {y₀}))
      have hII_nn : 0 ≤ II := integral_nonneg_of_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          Real.rpow_nonneg (mem_Ioi.mp ht).le (-αI))
      have hIS_nn : 0 ≤ IS := integral_nonneg_of_ae
        (ae_restrict_of_forall_mem (measurableSet_Ioi.diff (measurableSet_singleton _))
          fun t ht ↦ Real.rpow_nonneg (mem_Ioi.mp ht.1).le (-αS))
      have hD_pos : 0 < II + IS + η := by linarith
      have hy_pow_pos : 0 < y₀ ^ αS := Real.rpow_pos_of_pos hy₀_pos αS
      have hsinr_iff : T < tierSinr αS αI η μS μI ↔ (II + IS + η) * y₀ ^ αS < 1 / T := by
        rw [tierSinr_def]
        change T < y₀ ^ (-αS) / (II + IS + η) ↔ (II + IS + η) * y₀ ^ αS < 1 / T
        rw [lt_div_iff₀ hD_pos, Real.rpow_neg hy₀_pos.le, inv_eq_one_div,
          lt_div_iff₀ hy_pow_pos, lt_div_iff₀ hT]
        have hcomm : (T * (II + IS + η)) * y₀ ^ αS = ((II + IS + η) * y₀ ^ αS) * T := by ring
        constructor <;> intro h <;> linarith
      by_cases hsinr : T < tierSinr αS αI η μS μI
      · have hmemL : (μS, μI) ∈ {p : Measure ℝ × Measure ℝ |
            T < tierSinr αS αI η p.1 p.2 ∧
              (nearestPointDistance p.2) ^ (-αI) < (nearestPointDistance p.1) ^ (-αS)} :=
          ⟨hsinr, hdom⟩
        have hmemR : (y₀, μS - Measure.dirac y₀, μI) ∈ palmEventSet αS αI η T := by
          dsimp [palmEventSet]
          rw [hres_S, hres_I]
          exact ⟨hy₀_pos, hvoid_S, hvoid_I, hsinr_iff.mp hsinr⟩
        rw [indicator_of_mem hmemL, indicator_of_mem hmemR]
        rfl
      · have hnotL : (μS, μI) ∉ {p : Measure ℝ × Measure ℝ |
            T < tierSinr αS αI η p.1 p.2 ∧
              (nearestPointDistance p.2) ^ (-αI) < (nearestPointDistance p.1) ^ (-αS)} :=
          fun h ↦ hsinr h.1
        have hnotR : (y₀, μS - Measure.dirac y₀, μI) ∉ palmEventSet αS αI η T := by
          dsimp [palmEventSet]
          rw [hres_S, hres_I]
          exact fun h ↦ mt hsinr_iff.mpr hsinr h.2.2.2
        rw [indicator_of_notMem hnotL, indicator_of_notMem hnotR]
    · have hnot_void_I : ¬ voidAfter (y₀ ^ (αS / αI)) μI := mt hvoid_I_iff.mp hdom
      have hnotL : (μS, μI) ∉ {p : Measure ℝ × Measure ℝ |
          T < tierSinr αS αI η p.1 p.2 ∧
            (nearestPointDistance p.2) ^ (-αI) < (nearestPointDistance p.1) ^ (-αS)} :=
        fun h ↦ hdom h.2
      have hnotR : (y₀, μS - Measure.dirac y₀, μI) ∉ palmEventSet αS αI η T :=
        fun h ↦ hnot_void_I h.2.2.1
      rw [indicator_of_notMem hnotL, indicator_of_notMem hnotR]

private lemma indep_four_pieces_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {NS NI : Ω → Measure ℝ} {lamS lamI : ℝ → ℝ}
    (hNS : IsPoissonRandomMeasure P NS
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamS t)))
    (hNI : IsPoissonRandomMeasure P NI
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamI t)))
    (hindep : IndepFun NS NI P) {αS αI η T y : ℝ} :
    let a : ℝ := y ^ (αS / αI)
    P {u | NS u (Ioc 0 y) = 0 ∧ NI u (Ioc 0 a) = 0 ∧
        (interferenceFunctional αI ((NI u).restrict (Ioi a)) +
          interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T} =
      P {u | NS u (Ioc 0 y) = 0} * P {u | NI u (Ioc 0 a) = 0} *
        P {u | (interferenceFunctional αI ((NI u).restrict (Ioi a)) +
          interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T} := by
  intro a
  have := hNS.isProbabilityMeasure
  let rIoc (r : ℝ) : Measure ℝ → Measure ℝ := fun μ ↦ μ.restrict (Ioc 0 r)
  let rIoi (r : ℝ) : Measure ℝ → Measure ℝ := fun μ ↦ μ.restrict (Ioi r)
  have hrIoc (r : ℝ) : Measurable (rIoc r) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa [rIoc, Measure.restrict_apply hs] using
        Measure.measurable_coe (hs.inter measurableSet_Ioc)
  have hrIoi (r : ℝ) : Measurable (rIoi r) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa [rIoi, Measure.restrict_apply hs] using
        Measure.measurable_coe (hs.inter measurableSet_Ioi)
  let Z0 : Ω → Measure ℝ := rIoc y ∘ NS
  let Z1 : Ω → Measure ℝ := rIoi y ∘ NS
  let Z2 : Ω → Measure ℝ := rIoc a ∘ NI
  let Z3 : Ω → Measure ℝ := rIoi a ∘ NI
  have hZ0 : Measurable Z0 := (hrIoc y).comp hNS.measurable
  have hZ1 : Measurable Z1 := (hrIoi y).comp hNS.measurable
  have hZ2 : Measurable Z2 := (hrIoc a).comp hNI.measurable
  have hZ3 : Measurable Z3 := (hrIoi a).comp hNI.measurable
  have hdisj_Ioc_Ioi (r : ℝ) : Disjoint (Ioc 0 r) (Ioi r) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
  have hind01 : IndepFun Z0 Z1 P :=
    hNS.indepFun_restrict measurableSet_Ioc measurableSet_Ioi (hdisj_Ioc_Ioi y)
  have hind23 : IndepFun Z2 Z3 P :=
    hNI.indepFun_restrict measurableSet_Ioc measurableSet_Ioi (hdisj_Ioc_Ioi a)
  have hind_SI : IndepFun (fun u ↦ (Z0 u, Z1 u)) (fun u ↦ (Z2 u, Z3 u)) P :=
    hindep.comp ((hrIoc y).prodMk (hrIoi y)) ((hrIoc a).prodMk (hrIoi a))
  have hind13 : IndepFun Z1 Z3 P := hindep.comp (hrIoi y) (hrIoi a)
  let B0 : Set (Measure ℝ) := {μ | μ univ = 0}
  let B2 : Set (Measure ℝ) := {μ | μ univ = 0}
  let B13 : Set (Measure ℝ × Measure ℝ) :=
    {p | (interferenceFunctional αI p.2 + interferenceFunctional αS p.1 + η) * y ^ αS < 1 / T}
  have hB0 : MeasurableSet B0 :=
    measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
  have hB2 : MeasurableSet B2 := hB0
  have hB13 : MeasurableSet B13 := by
    have hI : Measurable fun p : Measure ℝ × Measure ℝ ↦ interferenceFunctional αI p.2 :=
      ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αI)).stronglyMeasurable.integral_kernel
        (κ := ⟨Prod.snd, measurable_snd⟩)).measurable
    have hS : Measurable fun p : Measure ℝ × Measure ℝ ↦ interferenceFunctional αS p.1 :=
      ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αS)).stronglyMeasurable.integral_kernel
        (κ := ⟨Prod.fst, measurable_fst⟩)).measurable
    exact measurableSet_lt (by fun_prop) measurable_const
  let Φ : (Measure ℝ × Measure ℝ) × (Measure ℝ × Measure ℝ) → ℝ≥0∞ :=
    fun q ↦ B0.indicator 1 q.1.1 * B2.indicator 1 q.2.1 * B13.indicator 1 (q.1.2, q.2.2)
  have hΦ : Measurable Φ :=
    (((measurable_one.indicator hB0).comp (measurable_fst.comp measurable_fst)).mul
      ((measurable_one.indicator hB2).comp (measurable_fst.comp measurable_snd))).mul
      ((measurable_one.indicator hB13).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hlhs : P {u | NS u (Ioc 0 y) = 0 ∧ NI u (Ioc 0 a) = 0 ∧
      (interferenceFunctional αI ((NI u).restrict (Ioi a)) +
        interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T} =
      ∫⁻ u, Φ ((Z0 u, Z1 u), (Z2 u, Z3 u)) ∂P := by
    let S_all : Set Ω := (Z0 ⁻¹' B0) ∩ ((Z2 ⁻¹' B2) ∩ ((fun u ↦ (Z1 u, Z3 u)) ⁻¹' B13))
    have hset_eq : {u | NS u (Ioc 0 y) = 0 ∧ NI u (Ioc 0 a) = 0 ∧
        (interferenceFunctional αI ((NI u).restrict (Ioi a)) +
          interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T} =
        S_all := by
      ext u
      simp only [S_all, mem_ofPred_eq, mem_inter_iff, mem_preimage, Z0, Z1, Z2, Z3, rIoc, rIoi,
        Function.comp_apply, B0, B2, B13, Measure.restrict_apply_univ]
    have hset_m : MeasurableSet S_all :=
      (hB0.preimage hZ0).inter ((hB2.preimage hZ2).inter (hB13.preimage (hZ1.prodMk hZ3)))
    rw [hset_eq, ← lintegral_indicator_one hset_m]
    refine lintegral_congr fun u ↦ ?_
    by_cases h0 : Z0 u ∈ B0 <;> by_cases h2 : Z2 u ∈ B2 <;> by_cases h13 : (Z1 u, Z3 u) ∈ B13 <;>
      simp [S_all, Φ, h0, h2, h13]
  rw [hlhs, ← lintegral_map hΦ ((hZ0.prodMk hZ1).prodMk (hZ2.prodMk hZ3)),
    hind_SI.map_prod_eq_prod_map_map (hZ0.prodMk hZ1).aemeasurable (hZ2.prodMk hZ3).aemeasurable,
    hind01.map_prod_eq_prod_map_map hZ0.aemeasurable hZ1.aemeasurable,
    hind23.map_prod_eq_prod_map_map hZ2.aemeasurable hZ3.aemeasurable]
  rw [lintegral_prod Φ hΦ.aemeasurable]
  have hstep1 (p01 : Measure ℝ × Measure ℝ) :
      ∫⁻ p23, Φ (p01, p23) ∂(P.map Z2).prod (P.map Z3) =
        B0.indicator 1 p01.1 * (P.map Z2) B2 *
          ∫⁻ z3, B13.indicator 1 (p01.2, z3) ∂P.map Z3 := by
    have hm_p23 : Measurable fun p23 : Measure ℝ × Measure ℝ ↦ Φ (p01, p23) :=
      hΦ.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod (fun p23 ↦ Φ (p01, p23)) hm_p23.aemeasurable]
    have hinner (z2 : Measure ℝ) :
        ∫⁻ z3, Φ (p01, (z2, z3)) ∂P.map Z3 =
          (B0.indicator 1 p01.1 * B2.indicator 1 z2) *
            ∫⁻ z3, B13.indicator 1 (p01.2, z3) ∂P.map Z3 := by
      change (∫⁻ z3, (B0.indicator 1 p01.1 * B2.indicator 1 z2) *
          B13.indicator 1 (p01.2, z3) ∂P.map Z3) = _
      exact lintegral_const_mul (B0.indicator 1 p01.1 * B2.indicator 1 z2)
        ((measurable_one.indicator hB13).comp (measurable_const.prodMk measurable_id))
    simp_rw [hinner]
    rw [lintegral_mul_const _ ((measurable_one.indicator hB2).const_mul _),
      lintegral_const_mul _ (measurable_one.indicator hB2),
      lintegral_indicator_one hB2, mul_assoc]
  simp_rw [hstep1]
  have hm_z1 : Measurable fun z1 : Measure ℝ ↦ ∫⁻ z3, B13.indicator 1 (z1, z3) ∂P.map Z3 :=
    Measurable.lintegral_prod_right' (measurable_one.indicator hB13)
  let g01 : Measure ℝ × Measure ℝ → ℝ≥0∞ := fun x ↦
    B0.indicator 1 x.1 * (P.map Z2) B2 * ∫⁻ z3, B13.indicator 1 (x.2, z3) ∂P.map Z3
  have hg01 : Measurable g01 :=
    (((measurable_one.indicator hB0).comp measurable_fst).mul_const _).mul
      (hm_z1.comp measurable_snd)
  change ∫⁻ x, g01 x ∂(P.map Z0).prod (P.map Z1) = _
  rw [lintegral_prod g01 hg01.aemeasurable]
  dsimp only [g01]
  have hstep2 (z0 : Measure ℝ) :
      ∫⁻ z1, B0.indicator 1 z0 * (P.map Z2) B2 *
          (∫⁻ z3, B13.indicator 1 (z1, z3) ∂P.map Z3) ∂P.map Z1 =
        (B0.indicator 1 z0 * (P.map Z2) B2) *
          ∫⁻ z1, ∫⁻ z3, B13.indicator 1 (z1, z3) ∂P.map Z3 ∂P.map Z1 :=
    lintegral_const_mul (B0.indicator 1 z0 * (P.map Z2) B2) hm_z1
  simp_rw [hstep2]
  rw [lintegral_mul_const _ ((measurable_one.indicator hB0).mul_const _),
    lintegral_mul_const _ (measurable_one.indicator hB0),
    lintegral_indicator_one hB0]
  have hp0 : (P.map Z0) B0 = P {u | NS u (Ioc 0 y) = 0} := by
    rw [Measure.map_apply hZ0 hB0]
    congr 1; ext u; simp [Z0, rIoc, B0]
  have hp2 : (P.map Z2) B2 = P {u | NI u (Ioc 0 a) = 0} := by
    rw [Measure.map_apply hZ2 hB2]
    congr 1; ext u; simp [Z2, rIoc, B2]
  have hp13 : (∫⁻ z1, ∫⁻ z3, B13.indicator 1 (z1, z3) ∂P.map Z3 ∂P.map Z1) =
      P {u | (interferenceFunctional αI ((NI u).restrict (Ioi a)) +
        interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T} := by
    rw [← lintegral_prod (B13.indicator 1) (measurable_one.indicator hB13).aemeasurable,
      ← hind13.map_prod_eq_prod_map_map hZ1.aemeasurable hZ3.aemeasurable,
      lintegral_map (measurable_one.indicator hB13) (hZ1.prodMk hZ3)]
    have hind_comp : (fun u : Ω ↦ B13.indicator (1 : Measure ℝ × Measure ℝ → ℝ≥0∞) (Z1 u, Z3 u)) =
        ((fun u ↦ (Z1 u, Z3 u)) ⁻¹' B13).indicator 1 := by
      ext u; by_cases h : (Z1 u, Z3 u) ∈ B13 <;> simp [h]
    rw [hind_comp, lintegral_indicator_one (hB13.preimage (hZ1.prodMk hZ3))]
    rfl
  rw [hp0, hp2, hp13]

private lemma ae_pos_scaledInvSinr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (NS NI : Ω → Measure ℝ) {αS αI η y : ℝ} (hη : 0 < η) (hy : 0 < y) :
    ∀ᵐ u ∂P, 0 <
      (interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) +
        interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS := by
  have ha_pos : 0 < y ^ (αS / αI) := Real.rpow_pos_of_pos hy _
  refine ae_of_all _ fun u ↦ ?_
  have h1 : 0 ≤ interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      Real.rpow_nonneg (lt_trans ha_pos ht).le (-αI))
  have h2 : 0 ≤ interferenceFunctional αS ((NS u).restrict (Ioi y)) :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      Real.rpow_nonneg (lt_trans hy ht).le (-αS))
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos hy αS)

private lemma measurable_scaledInvSinr {Ω : Type*} [MeasurableSpace Ω]
    {NS NI : Ω → Measure ℝ} (hNS : Measurable NS) (hNI : Measurable NI) (αS αI η y : ℝ) :
    Measurable fun u : Ω ↦
      (interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) +
        interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS := by
  have hresI : Measurable fun u : Ω ↦ (NI u).restrict (Ioi (y ^ (αS / αI))) :=
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa [Measure.restrict_apply hs] using
        Measure.measurable_coe (hs.inter measurableSet_Ioi)).comp hNI
  have hresS : Measurable fun u : Ω ↦ (NS u).restrict (Ioi y) :=
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa [Measure.restrict_apply hs] using
        Measure.measurable_coe (hs.inter measurableSet_Ioi)).comp hNS
  have h1 : Measurable fun u : Ω ↦
      interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) :=
    ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αI)).stronglyMeasurable.integral_kernel
      (κ := ⟨_, hresI⟩)).measurable
  have h2 : Measurable fun u : Ω ↦ interferenceFunctional αS ((NS u).restrict (Ioi y)) :=
    ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αS)).stronglyMeasurable.integral_kernel
      (κ := ⟨_, hresS⟩)).measurable
  fun_prop

private lemma tierEvent_prob_eq_tierCoverageIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {NS NI : Ω → Measure ℝ} {ΛS ΛI lamS lamI : ℝ → ℝ}
    (hNS : IsPoissonRandomMeasure P NS
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamS t)))
    (hNI : IsPoissonRandomMeasure P NI
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamI t)))
    (hindep : IndepFun NS NI P)
    (hlamS_meas : Measurable lamS) (hlamS_nonneg : ∀ t, 0 ≤ lamS t)
    (hlamI_meas : Measurable lamI) (hlamI_nonneg : ∀ t, 0 ≤ lamI t)
    {αS αI η T : ℝ} (hαS : 0 < αS) (hαI : 0 < αI) (hη : 0 < η) (hT : 0 < T)
    (hΛS_nonneg : ∀ r > 0, 0 ≤ ΛS r)
    (hΛS_eq : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamS t))
        (Ioc (0 : ℝ) r) = ENNReal.ofReal (ΛS r))
    (hΛI_nonneg : ∀ r > 0, 0 ≤ ΛI r)
    (hΛI_eq : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamI t))
        (Ioc (0 : ℝ) r) = ENNReal.ofReal (ΛI r))
    (hintI : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αS * t ^ (-αI)| 1 * lamI t)
      (Ioi (y ^ (αS / αI))))
    (hintS : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αS * t ^ (-αS)| 1 * lamS t) (Ioi y))
    (hint_ω : ∀ y > 0,
      Integrable (fun ω : ℝ ↦ tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω))
    (hX_ne : ∀ y > 0, ∀ᵐ u ∂P,
      (interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) +
        interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS ≠ 1 / T) :
    P.real {u | T < tierSinr αS αI η (NS u) (NI u) ∧
        (nearestPointDistance (NI u)) ^ (-αI) < (nearestPointDistance (NS u)) ^ (-αS)} =
      tierCoverageIntegral αS αI ΛS ΛI lamS lamI η T := by
  have := hNS.isProbabilityMeasure
  let μS : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamS t)
  let μI : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamI t)
  obtain ⟨hsfS, _, _, haeS⟩ :=
    intensity_props hNS fun r hr ↦ by rw [hΛS_eq r hr]; exact ENNReal.ofReal_lt_top
  obtain ⟨_, _, _, haeI⟩ :=
    intensity_props hNI fun r hr ↦ by rw [hΛI_eq r hr]; exact ENNReal.ofReal_lt_top
  let E_pair : Set (Measure ℝ × Measure ℝ) :=
    {p | T < tierSinr αS αI η p.1 p.2 ∧
      (nearestPointDistance p.2) ^ (-αI) < (nearestPointDistance p.1) ^ (-αS)}
  have hE_pair_m : MeasurableSet E_pair :=
    (measurableSet_lt measurable_const (measurable_tierSinr αS αI η)).inter
      (measurableSet_lt
        ((by fun_prop : Measurable fun x : ℝ ↦ x ^ (-αI)).comp
          (measurable_nearestPointDistance.comp measurable_snd))
        ((by fun_prop : Measurable fun x : ℝ ↦ x ^ (-αS)).comp
          (measurable_nearestPointDistance.comp measurable_fst)))
  let D : ℕ → Set ℝ := disjointed (spanningSets μS)
  have hDm (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets μS) n
  have hDcov : ⋃ n, D n = univ :=
    (iUnion_disjointed (f := spanningSets μS)).trans (iUnion_spanningSets μS)
  have hDlt (n : ℕ) : μS (D n) < ∞ :=
    (measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top μS n)
  let subΨ : ℝ × Measure ℝ → Measure ℝ := fun q ↦
    {q : ℝ × Measure ℝ | ∀ n, q.2 (D n) < ∞}.indicator (fun q ↦ q.2 - Measure.dirac q.1) q
  have hsubΨ : Measurable subΨ := Measure.measurable_indicator_forall_lt_top_sub_dirac hDm hDcov
  let gRed : Measure ℝ × ℝ × Measure ℝ → ℝ≥0∞ := fun q ↦
    (palmEventSet αS αI η T).indicator 1 (q.2.1, subΨ q.2, q.1)
  have hgRed : Measurable gRed :=
    (Measurable.indicator measurable_const (measurableSet_palmEventSet αS αI η T)).comp
      ((measurable_fst.comp measurable_snd).prodMk
        ((hsubΨ.comp measurable_snd).prodMk measurable_fst))
  let Ψ : Measure ℝ × Measure ℝ → ℝ≥0∞ := fun p ↦
    ∑' n, {q : Measure ℝ × Measure ℝ | q.2 (D n) < ∞}.indicator
      (fun q ↦ ∫⁻ x in D n, gRed (q.1, x, q.2) ∂q.2) (p.2, p.1)
  have hΨ : Measurable Ψ :=
    (Measurable.tsum fun n ↦
      Measure.measurable_indicator_lt_top_setLIntegral_param (hDm n) hgRed).comp measurable_swap
  have hΨ_eq (νS νI : Measure ℝ) (hνS : ∀ n, νS (D n) < ∞) :
      Ψ (νS, νI) =
        ∫⁻ x, (palmEventSet αS αI η T).indicator 1 (x, νS - Measure.dirac x, νI) ∂νS := by
    have hterm (n : ℕ) :
        {q : Measure ℝ × Measure ℝ | q.2 (D n) < ∞}.indicator
          (fun q ↦ ∫⁻ x in D n, gRed (q.1, x, q.2) ∂q.2) (νI, νS) =
        ∫⁻ x in D n, (palmEventSet αS αI η T).indicator 1 (x, νS - Measure.dirac x, νI) ∂νS := by
      simp only [mem_ofPred_eq, hνS n, indicator_of_mem]
      exact setLIntegral_congr_fun (hDm n) fun x _ ↦ by simp [gRed, subΨ, hνS]
    dsimp [Ψ]
    simp_rw [hterm]
    rw [← lintegral_sum_measure, ← Measure.restrict_iUnion (disjoint_disjointed _) hDm,
      hDcov, Measure.restrict_univ]
  have haeD : ∀ᵐ u ∂P, ∀ n, NS u (D n) < ∞ :=
    ae_all_iff.mpr fun n ↦ hNS.ae_lt_top (hDm n) (hDlt n)
  have hPE_step1 : P {u | (NS u, NI u) ∈ E_pair} = ∫⁻ u, Ψ (NS u, NI u) ∂P := by
    change P ((fun u ↦ (NS u, NI u)) ⁻¹' E_pair) = _
    rw [← lintegral_indicator_one (hE_pair_m.preimage (hNS.measurable.prodMk hNI.measurable))]
    refine lintegral_congr_ae ?_
    filter_upwards [haeS, haeI, haeD] with u ⟨hS1, hS2, hS3, hS4⟩ ⟨hI1, hI2, _, _⟩ hD_u
    have hpre_ind : ((fun v ↦ (NS v, NI v)) ⁻¹' E_pair).indicator (1 : Ω → ℝ≥0∞) u =
        E_pair.indicator 1 (NS u, NI u) := by
      by_cases h : (NS u, NI u) ∈ E_pair <;> simp [h]
    rw [hpre_ind, hΨ_eq (NS u) (NI u) hD_u]
    exact palm_pointwise_identity hαS hαI hη hT hS1 hS2 hS3 hS4 hI1 hI2
  have hNS_id : IsPoissonRandomMeasure (P.map NS) id μS :=
    hNS.of_identDistrib measurable_id
      ⟨hNS.measurable.aemeasurable, measurable_id.aemeasurable, Measure.map_id.symm⟩
  have haeD_map : ∀ᵐ νS ∂P.map NS, ∀ n, νS (D n) < ∞ :=
    ae_all_iff.mpr fun n ↦ hNS_id.ae_lt_top (hDm n) (hDlt n)
  have hPE_mecke : ∫⁻ u, Ψ (NS u, NI u) ∂P =
      ∫⁻ y, P {u | (y, NS u, NI u) ∈ palmEventSet αS αI η T} ∂μS := by
    rw [← lintegral_map hΨ (hNS.measurable.prodMk hNI.measurable),
      hindep.map_prod_eq_prod_map_map hNS.measurable.aemeasurable hNI.measurable.aemeasurable,
      lintegral_prod_symm Ψ hΨ.aemeasurable]
    have dinner (νI : Measure ℝ) :
        ∫⁻ νS, Ψ (νS, νI) ∂P.map NS =
          ∫⁻ y, ∫⁻ νS, (palmEventSet αS αI η T).indicator 1 (y, νS, νI) ∂P.map NS ∂μS := by
      have hae1 : (fun νS ↦ Ψ (νS, νI)) =ᵐ[P.map NS] fun νS ↦
          ∫⁻ x, (palmEventSet αS αI η T).indicator 1 (x, νS - Measure.dirac x, νI) ∂νS :=
        haeD_map.mono fun νS hνS ↦ hΨ_eq νS νI hνS
      rw [lintegral_congr_ae hae1]
      exact hNS_id.lintegral_reduced_mecke
        ((Measurable.indicator measurable_const (measurableSet_palmEventSet αS αI η T)).comp
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    simp_rw [dinner]
    have hswap_m : Measurable fun q : Measure ℝ × ℝ ↦
        ∫⁻ νS, (palmEventSet αS αI η T).indicator 1 (q.2, νS, q.1) ∂P.map NS :=
      Measurable.lintegral_prod_right'
        ((Measurable.indicator measurable_const (measurableSet_palmEventSet αS αI η T)).comp
          ((measurable_snd.comp measurable_fst).prodMk
            (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
    rw [lintegral_lintegral_swap hswap_m.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    have hy_m : Measurable fun p : Measure ℝ × Measure ℝ ↦
        (palmEventSet αS αI η T).indicator (1 : ℝ × Measure ℝ × Measure ℝ → ℝ≥0∞) (y, p.1, p.2) :=
      (Measurable.indicator measurable_const (measurableSet_palmEventSet αS αI η T)).comp
        (measurable_const.prodMk measurable_id)
    rw [← lintegral_prod_symm _ hy_m.aemeasurable,
      ← hindep.map_prod_eq_prod_map_map hNS.measurable.aemeasurable hNI.measurable.aemeasurable,
      lintegral_map hy_m (hNS.measurable.prodMk hNI.measurable)]
    have hset_y : MeasurableSet ((fun u ↦ (y, NS u, NI u)) ⁻¹' palmEventSet αS αI η T) :=
      (measurableSet_palmEventSet αS αI η T).preimage
        (measurable_const.prodMk (hNS.measurable.prodMk hNI.measurable))
    change _ = P ((fun u ↦ (y, NS u, NI u)) ⁻¹' palmEventSet αS αI η T)
    rw [← lintegral_indicator_one hset_y]
    refine lintegral_congr fun u ↦ ?_
    by_cases h : (y, NS u, NI u) ∈ palmEventSet αS αI η T <;> simp [h]
  let innerRe : ℝ → ℝ := fun y ↦
    (∫ ω : ℝ, tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω).re
  have hpoint_y (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      P {u | (y, NS u, NI u) ∈ palmEventSet αS αI η T} * ENNReal.ofReal (lamS y) =
        ENNReal.ofReal (innerRe y) ∧ 0 ≤ innerRe y := by
    have hy_pos : 0 < y := hy
    set a : ℝ := y ^ (αS / αI)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hy_pos _
    have hae_eq : ({u | (y, NS u, NI u) ∈ palmEventSet αS αI η T} : Set Ω) =ᵐ[P]
        {u | NS u (Ioc 0 y) = 0 ∧ NI u (Ioc 0 a) = 0 ∧
          (interferenceFunctional αI ((NI u).restrict (Ioi a)) +
            interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T} := by
      refine (haeS.and haeI).mono fun u ⟨⟨hS1, hS2, _, _⟩, ⟨hI1, hI2, _, _⟩⟩ ↦ ?_
      dsimp [palmEventSet]
      rw [and_iff_right hy_pos, voidAfter_iff hS1 hS2 hy_pos, voidAfter_iff hI1 hI2 ha_pos]
    rw [measure_congr hae_eq, indep_four_pieces_prob hNS hNI hindep]
    have hvoidS := void_prob_Ioc_eq_expNeg hNS (hΛS_nonneg y hy_pos) (hΛS_eq y hy_pos)
    have hinner := tierCoverage_inner_eq_prob_mul_density hNS hNI hindep
      hlamS_meas hlamS_nonneg hlamI_meas hlamI_nonneg hy_pos
      (hΛI_nonneg a ha_pos) (hΛI_eq a ha_pos)
      (hintI y hy_pos) (hintS y hy_pos) (hint_ω y hy_pos)
      (ae_pos_scaledInvSinr P NS NI hη hy_pos) (hX_ne y hy_pos)
    have hnn_rhs : 0 ≤ innerRe y := by
      dsimp [innerRe]
      rw [hinner, nearestPointDensity_def]
      exact mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
        (mul_nonneg (hlamS_nonneg y) (Real.exp_nonneg _))
    refine ⟨?_, hnn_rhs⟩
    dsimp [innerRe]
    rw [hinner, hvoidS, nearestPointDensity_def]
    have hp2_eq : P {u | NI u (Ioc 0 a) = 0} =
        ENNReal.ofReal (P.real {u | NI u (Ioc 0 a) = 0}) :=
      (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    have hp3_eq : P {u | (interferenceFunctional αI ((NI u).restrict (Ioi a)) +
          interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T} =
        ENNReal.ofReal (P.real {u | (interferenceFunctional αI ((NI u).restrict (Ioi a)) +
          interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T}) :=
      (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    rw [hp2_eq, hp3_eq,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)
        measureReal_nonneg)]
    congr 1
    ring
  have hPE_int : P {u | (NS u, NI u) ∈ E_pair} =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (innerRe y) := by
    rw [hPE_step1, hPE_mecke]
    dsimp [μS]
    have hm_P : Measurable fun y : ℝ ↦ P {u | (y, NS u, NI u) ∈ palmEventSet αS αI η T} := by
      have heq_P : (fun y : ℝ ↦ P {u | (y, NS u, NI u) ∈ palmEventSet αS αI η T}) =
          fun y : ℝ ↦ ∫⁻ u, (palmEventSet αS αI η T).indicator 1 (y, NS u, NI u) ∂P := by
        ext y
        change P ((fun u ↦ (y, NS u, NI u)) ⁻¹' palmEventSet αS αI η T) = _
        rw [← lintegral_indicator_one ((measurableSet_palmEventSet αS αI η T).preimage
          (measurable_const.prodMk (hNS.measurable.prodMk hNI.measurable)))]
        refine lintegral_congr fun u ↦ ?_
        by_cases h : (y, NS u, NI u) ∈ palmEventSet αS αI η T <;> simp [h]
      rw [heq_P]
      exact Measurable.lintegral_prod_right'
        ((Measurable.indicator measurable_const (measurableSet_palmEventSet αS αI η T)).comp
          (measurable_fst.prodMk ((hNS.measurable.prodMk hNI.measurable).comp measurable_snd)))
    rw [lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun t : ℝ ↦ ENNReal.ofReal (lamS t) from
        ENNReal.measurable_ofReal.comp hlamS_meas) hm_P]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [mul_comm]
    exact (hpoint_y y hy).1
  have hinnerRe_aem : AEStronglyMeasurable innerRe (volume.restrict (Ioi (0 : ℝ))) := by
    let p3 : ℝ → ℝ := fun y ↦ P.real {u |
      (interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) +
        interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T}
    let gMeas : ℝ → ℝ := fun y ↦
      p3 y * Real.exp (-(μI (Ioc 0 (y ^ (αS / αI)))).toReal) *
        (lamS y * Real.exp (-(μS (Ioc 0 y)).toReal))
    have hp3_m : Measurable p3 := by
      have hresI : Measurable fun q : ℝ × Ω ↦ (NI q.2).restrict (Ioi (q.1 ^ (αS / αI))) :=
        measurable_restrict_Ioi_prod.comp
          (((by fun_prop : Measurable fun x : ℝ ↦ x ^ (αS / αI)).comp measurable_fst).prodMk
            (hNI.measurable.comp measurable_snd))
      have hresS : Measurable fun q : ℝ × Ω ↦ (NS q.2).restrict (Ioi q.1) :=
        measurable_restrict_Ioi_prod.comp
          (measurable_fst.prodMk (hNS.measurable.comp measurable_snd))
      have hI : Measurable fun q : ℝ × Ω ↦
          interferenceFunctional αI ((NI q.2).restrict (Ioi (q.1 ^ (αS / αI)))) :=
        ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αI)).stronglyMeasurable.integral_kernel
          (κ := ⟨_, hresI⟩)).measurable
      have hS : Measurable fun q : ℝ × Ω ↦
          interferenceFunctional αS ((NS q.2).restrict (Ioi q.1)) :=
        ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αS)).stronglyMeasurable.integral_kernel
          (κ := ⟨_, hresS⟩)).measurable
      let S_q : Set (ℝ × Ω) := {q : ℝ × Ω |
        (interferenceFunctional αI ((NI q.2).restrict (Ioi (q.1 ^ (αS / αI)))) +
          interferenceFunctional αS ((NS q.2).restrict (Ioi q.1)) + η) * q.1 ^ αS < 1 / T}
      have hset : MeasurableSet S_q := measurableSet_lt (by fun_prop) measurable_const
      have heq_p (y : ℝ) : P {u |
          (interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) +
            interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T} =
          ∫⁻ u, S_q.indicator 1 (y, u) ∂P := by
        change P ((fun u : Ω ↦ (y, id u)) ⁻¹' S_q) = _
        rw [← lintegral_indicator_one (hset.preimage (measurable_const.prodMk measurable_id))]
        refine lintegral_congr fun u ↦ ?_
        by_cases h : (y, u) ∈ S_q
        · rw [indicator_of_mem (show u ∈ (fun v : Ω ↦ (y, id v)) ⁻¹' S_q from h),
            indicator_of_mem h]
          rfl
        · rw [indicator_of_notMem (show u ∉ (fun v : Ω ↦ (y, id v)) ⁻¹' S_q from h),
            indicator_of_notMem h]
      dsimp [p3, Measure.real]
      simp_rw [heq_p]
      exact (Measurable.lintegral_prod_right' (measurable_one.indicator hset)).ennreal_toReal
    have hm_μS : Measurable fun r : ℝ ↦ (μS (Ioc 0 r)).toReal :=
      ((Monotone.measurable fun _ _ hr ↦ measure_mono (Ioc_subset_Ioc_right hr))).ennreal_toReal
    have hm_μI : Measurable fun r : ℝ ↦ (μI (Ioc 0 r)).toReal :=
      ((Monotone.measurable fun _ _ hr ↦ measure_mono (Ioc_subset_Ioc_right hr))).ennreal_toReal
    have hm_expI : Measurable fun y : ℝ ↦ Real.exp (-(μI (Ioc 0 (y ^ (αS / αI)))).toReal) :=
      Real.continuous_exp.measurable.comp
        ((hm_μI.comp (by fun_prop : Measurable fun y : ℝ ↦ y ^ (αS / αI))).neg)
    have hm_expS : Measurable fun y : ℝ ↦ Real.exp (-(μS (Ioc 0 y)).toReal) :=
      Real.continuous_exp.measurable.comp hm_μS.neg
    have hgMeas : Measurable gMeas :=
      (hp3_m.mul hm_expI).mul (hlamS_meas.mul hm_expS)
    refine hgMeas.aestronglyMeasurable.congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
    have hy_pos : 0 < y := hy
    set a : ℝ := y ^ (αS / αI)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hy_pos _
    have hinner := tierCoverage_inner_eq_prob_mul_density hNS hNI hindep
      hlamS_meas hlamS_nonneg hlamI_meas hlamI_nonneg hy_pos
      (hΛI_nonneg a ha_pos) (hΛI_eq a ha_pos)
      (hintI y hy_pos) (hintS y hy_pos) (hint_ω y hy_pos)
      (ae_pos_scaledInvSinr P NS NI hη hy_pos) (hX_ne y hy_pos)
    have hvoidI := void_prob_Ioc_eq_expNeg hNI (hΛI_nonneg a ha_pos) (hΛI_eq a ha_pos)
    have hvoidI_real : P.real {u | NI u (Ioc 0 a) = 0} = Real.exp (-ΛI a) := by
      unfold Measure.real
      rw [hvoidI, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have hΛS_tr : (μS (Ioc 0 y)).toReal = ΛS y := by
      dsimp [μS]
      rw [hΛS_eq y hy_pos, ENNReal.toReal_ofReal (hΛS_nonneg y hy_pos)]
    have hΛI_tr : (μI (Ioc 0 a)).toReal = ΛI a := by
      dsimp [μI]
      rw [hΛI_eq a ha_pos, ENNReal.toReal_ofReal (hΛI_nonneg a ha_pos)]
    dsimp [gMeas, innerRe, p3]
    rw [hinner, hvoidI_real, nearestPointDensity_def, hΛS_tr, hΛI_tr]
  have hint_innerRe : IntegrableOn innerRe (Ioi (0 : ℝ)) := by
    refine ⟨hinnerRe_aem, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ (hpoint_y y hy).2),
      ← hPE_int]
    exact measure_lt_top P _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_innerRe
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ (hpoint_y y hy).2)] at hPE_int
  have hnn_int : 0 ≤ ∫ y in Ioi (0 : ℝ), innerRe y :=
    integral_nonneg_of_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ (hpoint_y y hy).2)
  change (P {u | (NS u, NI u) ∈ E_pair}).toReal = tierCoverageIntegral αS αI ΛS ΛI lamS lamI η T
  rw [hPE_int, ENNReal.toReal_ofReal hnn_int, tierCoverageIntegral_def]

private lemma cross_tier_tie_prob_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {NNL NL : Ω → Measure ℝ} {lamNL lamL : ℝ → ℝ}
    (hNNL : IsPoissonRandomMeasure P NNL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t)))
    (hNL : IsPoissonRandomMeasure P NL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t)))
    (hindep : IndepFun NNL NL P)
    (hfinNL : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t))
        (Ioc (0 : ℝ) r) < ∞)
    (hfinL : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t))
        (Ioc (0 : ℝ) r) < ∞)
    {αNL αL η T : ℝ} (hαNL : 0 < αNL) (hαL : 0 < αL) (hT : 0 ≤ T) :
    P {u | T < networkSinr αNL αL η NNL NL u ∧
        (nearestPointDistance (NNL u)) ^ (-αNL) = (nearestPointDistance (NL u)) ^ (-αL)} = 0 := by
  have := hNNL.isProbabilityMeasure
  obtain ⟨_, _, _, haeNL⟩ := intensity_props hNNL hfinNL
  obtain ⟨_, hnullL, _, haeL⟩ := intensity_props hNL hfinL
  have : NullSingletonClass
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t)) := hnullL
  let TieSup : Set (ℝ × Measure ℝ) :=
    {x : ℝ | 0 < x} ×ˢ univ ∩
      ⋂ m : ℕ, ⋃ q1 : ℚ, ⋃ q2 : ℚ,
        {x : ℝ | (q1 : ℝ) < x ∧ x < (q2 : ℝ) ∧ (q2 : ℝ) - (q1 : ℝ) < 1 / ((m : ℝ) + 1)} ×ˢ
          {μ : Measure ℝ | 1 ≤ μ (Ioo (q1 : ℝ) (q2 : ℝ))}
  have hTieSup_m : MeasurableSet TieSup :=
    ((measurableSet_lt measurable_const measurable_id).prod MeasurableSet.univ).inter
      (MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun q1 ↦ MeasurableSet.iUnion fun q2 ↦
        ((measurableSet_lt measurable_const measurable_id).inter
          ((measurableSet_lt measurable_id measurable_const).inter
            (MeasurableSet.const _))).prod
          (measurableSet_le measurable_const (Measure.measurable_coe measurableSet_Ioo)))
  let fPow : Measure ℝ → ℝ := fun μ ↦ (nearestPointDistance μ) ^ (αNL / αL)
  have hfPow : Measurable fPow :=
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ (αNL / αL)).comp measurable_nearestPointDistance
  have hae_sub : ∀ᵐ u ∂P,
      (T < networkSinr αNL αL η NNL NL u ∧
        (nearestPointDistance (NNL u)) ^ (-αNL) = (nearestPointDistance (NL u)) ^ (-αL)) →
      (fPow (NNL u), NL u) ∈ TieSup := by
    filter_upwards [haeNL, haeL] with u _ ⟨hL_int, hL_fin, _, _⟩ ⟨hsinr, htie⟩
    by_cases hyNL0 : nearestPointDistance (NNL u) = 0
    · have hpNL0 : (nearestPointDistance (NNL u)) ^ (-αNL) = 0 := by
        rw [hyNL0, Real.zero_rpow (neg_ne_zero.mpr hαNL.ne')]
      have hpL0 : (nearestPointDistance (NL u)) ^ (-αL) = 0 := htie.symm.trans hpNL0
      rw [networkSinr_def, hpNL0, hpL0] at hsinr
      simp only [le_rfl, ↓reduceIte] at hsinr
      rw [tierSinr_def, hyNL0, Real.zero_rpow (neg_ne_zero.mpr hαNL.ne'), zero_div] at hsinr
      exact False.elim (not_lt_of_ge hT hsinr)
    · have hyNL_pos : 0 < nearestPointDistance (NNL u) :=
        lt_of_le_of_ne (nearestPointDistance_nonneg (NNL u)) (Ne.symm hyNL0)
      have hpNL_pos : 0 < (nearestPointDistance (NNL u)) ^ (-αNL) :=
        Real.rpow_pos_of_pos hyNL_pos (-αNL)
      have hpL_pos : 0 < (nearestPointDistance (NL u)) ^ (-αL) := htie ▸ hpNL_pos
      have hyL_ne0 : nearestPointDistance (NL u) ≠ 0 := fun h0 ↦ by
        rw [h0, Real.zero_rpow (neg_ne_zero.mpr hαL.ne')] at hpL_pos
        exact lt_irrefl 0 hpL_pos
      have hyL_pos : 0 < nearestPointDistance (NL u) :=
        lt_of_le_of_ne (nearestPointDistance_nonneg (NL u)) hyL_ne0.symm
      have hL_Ioi : NL u (Ioi 0) ≠ 0 :=
        mt nearestPointDistance_eq_zero_of_Ioi_eq_zero hyL_ne0
      obtain ⟨_, hyL_mem, hyL_Ioo⟩ := nearestPointDistance_pos_and_mem hL_int hL_fin hL_Ioi
      set yL := nearestPointDistance (NL u)
      have hyL_sing : 1 ≤ NL u {yL} := by
        have hunion : Ioc 0 yL = Ioo 0 yL ∪ {yL} := (Ioo_union_right hyL_pos).symm
        have hle := hyL_mem.trans (hunion ▸ measure_union_le (Ioo 0 yL) {yL})
        simpa [hyL_Ioo] using hle
      have hyL_eq : yL = fPow (NNL u) := by
        have hpow_eq : (fPow (NNL u)) ^ (-αL) = yL ^ (-αL) := by
          dsimp [fPow]
          rw [← Real.rpow_mul hyNL_pos.le,
            show (αNL / αL) * (-αL) = -αNL by field_simp [hαL.ne'], htie]
        have hf_pos : 0 < fPow (NNL u) := Real.rpow_pos_of_pos hyNL_pos _
        have h1 : (yL ^ (-αL)) ^ (-1 / αL) = ((fPow (NNL u)) ^ (-αL)) ^ (-1 / αL) := by
          rw [hpow_eq]
        rw [← Real.rpow_mul hyL_pos.le, ← Real.rpow_mul hf_pos.le,
          show (-αL) * (-1 / αL) = 1 by field_simp [hαL.ne'],
          Real.rpow_one, Real.rpow_one] at h1
        exact h1
      rw [← hyL_eq]
      refine ⟨⟨hyL_pos, trivial⟩, mem_iInter.mpr fun m ↦ ?_⟩
      obtain ⟨q1, hq1_lo, hq1_hi⟩ :=
        exists_rat_btwn (sub_lt_self yL (by positivity : 0 < 1 / (2 * ((m : ℝ) + 1))))
      obtain ⟨q2, hq2_lo, hq2_hi⟩ :=
        exists_rat_btwn (lt_add_of_pos_right yL (by positivity : 0 < 1 / (2 * ((m : ℝ) + 1))))
      refine mem_iUnion.mpr ⟨q1, mem_iUnion.mpr ⟨q2, ⟨hq1_hi, hq2_lo, ?_⟩, ?_⟩⟩
      · have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
          field_simp [hm1]
          ring
        linarith
      · exact hyL_sing.trans (measure_mono (singleton_subset_iff.mpr ⟨hq1_hi, hq2_lo⟩))
  have hprob_sup : P {u | (fPow (NNL u), NL u) ∈ TieSup} = 0 := by
    have hind_f : IndepFun (fPow ∘ NNL) NL P := hindep.comp hfPow measurable_id
    have hmap_eq : P {u | (fPow (NNL u), NL u) ∈ TieSup} =
        ((P.map (fPow ∘ NNL)).prod (P.map NL)) TieSup := by
      rw [← hind_f.map_prod_eq_prod_map_map (hfPow.comp hNNL.measurable).aemeasurable
        hNL.measurable.aemeasurable,
        Measure.map_apply ((hfPow.comp hNNL.measurable).prodMk hNL.measurable) hTieSup_m]
      rfl
    rw [hmap_eq, ← lintegral_indicator_one hTieSup_m,
      lintegral_prod (TieSup.indicator 1) (measurable_one.indicator hTieSup_m).aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
    have hx_set : MeasurableSet {μ : Measure ℝ | (x, μ) ∈ TieSup} :=
      hTieSup_m.preimage (measurable_const.prodMk measurable_id)
    have hind_x : (∫⁻ μ, TieSup.indicator 1 (x, μ) ∂P.map NL) =
        (P.map NL) {μ | (x, μ) ∈ TieSup} := by
      rw [← lintegral_indicator_one hx_set]
      exact lintegral_congr fun μ ↦ by by_cases h : (x, μ) ∈ TieSup <;> simp [h]
    dsimp only [Pi.zero_apply]
    rw [hind_x, Measure.map_apply hNL.measurable hx_set]
    change P {u | (x, NL u) ∈ TieSup} = 0
    by_cases hx_pos : 0 < x
    · have hae_x0 : ∀ᵐ u ∂P, NL u {x} = 0 := by
        have hv := hNL.voidProb_eq (A := ({x} : Set ℝ)) (measurableSet_singleton x)
        have hμ0 : ((volume.restrict (Ioi (0 : ℝ))).withDensity
            fun t ↦ ENNReal.ofReal (lamL t)) {x} = 0 := measure_singleton x
        rw [Measure.voidProb_def, hμ0, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
        rw [ae_iff]
        exact (prob_compl_eq_zero_iff
          (measurableSet_eq_fun
            ((Measure.measurable_coe (measurableSet_singleton x)).comp hNL.measurable)
            measurable_const)).mpr hv
      refine measure_mono_null (t := {u | ¬ ((x, NL u) ∉ TieSup)})
        (fun u hu hnot ↦ hnot hu) (ae_iff.mp ?_)
      filter_upwards [haeL, hae_x0] with u ⟨_, hL_fin, hL_Iic, _⟩ hux0 hmem
      let B : ℕ → Set ℝ := fun m ↦ Ioo (x - 1 / ((m : ℝ) + 1)) (x + 1 / ((m : ℝ) + 1))
      have hB_anti : Antitone B := fun m n hmn z hz ↦ by
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hB_inter : (⋂ m : ℕ, B m) = {x} := by
        refine Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr ?_)
          (subset_iInter fun m ↦ singleton_subset_iff.mpr
            ⟨sub_lt_self x (by positivity), lt_add_of_pos_right x (by positivity)⟩)
        by_contra hne
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
        have hzm := mem_iInter.mp hz m
        dsimp [B] at hzm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr hlt)] at hm; linarith [hzm.1]
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hm; linarith [hzm.2]
      have hB0_fin : ∃ m : ℕ, NL u (B m) ≠ ∞ := ⟨0, by
        have hsub : B 0 ⊆ Iic 0 ∪ Ioc 0 (x + 1) := fun z hz ↦
          (le_or_gt z 0).imp id fun hz0 ↦ ⟨hz0, by dsimp [B] at hz; linarith [hz.2]⟩
        refine ((measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)).ne
        rw [hL_Iic, zero_add]
        exact hL_fin (x + 1) (by positivity)⟩
      have hge1 : ∀ m : ℕ, 1 ≤ NL u (B m) := fun m ↦ by
        have hm_mem := mem_iInter.mp hmem.2 m
        simp only [mem_iUnion, mem_prod, mem_ofPred_eq] at hm_mem
        obtain ⟨q1, q2, ⟨hq1x, hxq2, hlen⟩, h1_q⟩ := hm_mem
        refine h1_q.trans (measure_mono fun z hz ↦ ?_)
        dsimp [B]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hiInf : 1 ≤ NL u {x} := by
        rw [← hB_inter,
          hB_anti.measure_iInter (fun _ ↦ measurableSet_Ioo.nullMeasurableSet) hB0_fin]
        exact le_iInf hge1
      exact absurd (hux0 ▸ hiInf) (by norm_num)
    · have hempty : {u | (x, NL u) ∈ TieSup} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ hx_pos h.1.1
      simp [hempty]
  have hsub_null : P {u | T < networkSinr αNL αL η NNL NL u ∧
      (nearestPointDistance (NNL u)) ^ (-αNL) = (nearestPointDistance (NL u)) ^ (-αL)} ≤
      P ({u | (fPow (NNL u), NL u) ∈ TieSup} ∪
        {u | ¬ ((T < networkSinr αNL αL η NNL NL u ∧
          (nearestPointDistance (NNL u)) ^ (-αNL) = (nearestPointDistance (NL u)) ^ (-αL)) →
            (fPow (NNL u), NL u) ∈ TieSup)}) :=
    measure_mono fun u hu ↦ by
      by_cases h : (fPow (NNL u), NL u) ∈ TieSup
      · exact Or.inl h
      · exact Or.inr fun imp ↦ h (imp hu)
  refine nonpos_iff_eq_zero.mp (hsub_null.trans ((measure_union_le _ _).trans ?_))
  rw [hprob_sup, ae_iff.mp hae_sub]
  simp

/-- **Theorem 2, Part (a) — Law of Total Probability Decomposition (Eq. (10))**: For independent
displaced 1D NLOS and LOS Poisson random measures `NNL` and `NL` with finite cumulative intensities
on bounded `(0, r]` intervals, positive path-loss exponents `αNL, αL > 0`, and nonnegative SINR
threshold `T ≥ 0`, the semantic coverage probability `coverageProb P αNL αL η NNL NL T` equals the
sum of the NLOS-associated and LOS-associated coverage probabilities
`coverageProbNlos + coverageProbLos`. -/
theorem coverageProb_eq_totalProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {NNL NL : Ω → Measure ℝ} {lamNL lamL : ℝ → ℝ}
    (hNNL : IsPoissonRandomMeasure P NNL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t)))
    (hNL : IsPoissonRandomMeasure P NL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t)))
    (hindep : IndepFun NNL NL P)
    (hfinNL : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t))
        (Ioc (0 : ℝ) r) < ∞)
    (hfinL : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t))
        (Ioc (0 : ℝ) r) < ∞)
    {αNL αL η T : ℝ} (hαNL : 0 < αNL) (hαL : 0 < αL) (hT : 0 ≤ T) :
    coverageProb P αNL αL η NNL NL T =
      coverageProbNlos P αNL αL η NNL NL T + coverageProbLos P αNL αL η NNL NL T := by
  have := hNNL.isProbabilityMeasure
  rw [coverageProb_def, coverageProbNlos_def, coverageProbLos_def]
  let pNL : Ω → ℝ := fun u ↦ (nearestPointDistance (NNL u)) ^ (-αNL)
  let pL : Ω → ℝ := fun u ↦ (nearestPointDistance (NL u)) ^ (-αL)
  have hpNL : Measurable pNL :=
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ (-αNL)).comp
      (measurable_nearestPointDistance.comp hNNL.measurable)
  have hpL : Measurable pL :=
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ (-αL)).comp
      (measurable_nearestPointDistance.comp hNL.measurable)
  have hsinr_m : Measurable (networkSinr αNL αL η NNL NL) :=
    measurable_networkSinr αNL αL η hNNL.measurable hNL.measurable
  let ENL : Set Ω := {u | T < networkSinr αNL αL η NNL NL u ∧ pL u < pNL u}
  let EL : Set Ω := {u | T < networkSinr αNL αL η NNL NL u ∧ pNL u < pL u}
  let ETie : Set Ω := {u | T < networkSinr αNL αL η NNL NL u ∧ pNL u = pL u}
  have hEL_m : MeasurableSet EL :=
    (measurableSet_lt measurable_const hsinr_m).inter (measurableSet_lt hpNL hpL)
  have hdisj : Disjoint ENL EL :=
    disjoint_left.mpr fun u hu1 hu2 ↦ lt_asymm hu1.2 hu2.2
  have hunion : {u | T < networkSinr αNL αL η NNL NL u} = (ENL ∪ EL) ∪ ETie := by
    ext u
    simp only [mem_ofPred_eq, mem_union, ENL, EL, ETie]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases lt_trichotomy (pNL u) (pL u) with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inl ⟨h, hgt⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have htie0 : P ETie = 0 :=
    cross_tier_tie_prob_zero hNNL hNL hindep hfinNL hfinL hαNL hαL hT
  have hmeas_eq : P {u | T < networkSinr αNL αL η NNL NL u} = P (ENL ∪ EL) := by
    rw [hunion]
    exact le_antisymm
      ((measure_union_le _ _).trans (by simp [htie0]))
      (measure_mono subset_union_left)
  change P.real {u | T < networkSinr αNL αL η NNL NL u} = P.real ENL + P.real EL
  rw [Measure.real, hmeas_eq, ← Measure.real, measureReal_union hdisj hEL_m]

/-- **Theorem 2, Part (b) — NLOS Coverage Probability Integral (Eq. (11), general
a.e.-non-atomic form)**: Evaluates the semantic NLOS coverage probability `coverageProbNlos` to the
analytical double integral `tierCoverageIntegral αNL αL ΛNL ΛL lamNL lamL η T`. -/
theorem coverageProbNlos_eq_tierCoverageIntegral_of_ae_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {NNL NL : Ω → Measure ℝ} {ΛNL ΛL lamNL lamL : ℝ → ℝ}
    (hNNL : IsPoissonRandomMeasure P NNL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t)))
    (hNL : IsPoissonRandomMeasure P NL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t)))
    (hindep : IndepFun NNL NL P)
    (hlamNL_meas : Measurable lamNL) (hlamNL_nonneg : ∀ t, 0 ≤ lamNL t)
    (hlamL_meas : Measurable lamL) (hlamL_nonneg : ∀ t, 0 ≤ lamL t)
    {αNL αL η T : ℝ} (hαNL : 0 < αNL) (hαL : 0 < αL) (hη : 0 < η) (hT : 0 < T)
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
    (hintNL : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αNL * t ^ (-αNL)| 1 * lamNL t) (Ioi y))
    (hint_ω : ∀ y > 0,
      Integrable (fun ω : ℝ ↦ tierCoverageIntegrand αNL αL ΛNL ΛL lamNL lamL η T y ω))
    (hX_ne : ∀ y > 0, ∀ᵐ u ∂P,
      (interferenceFunctional αL ((NL u).restrict (Ioi (y ^ (αNL / αL)))) +
        interferenceFunctional αNL ((NNL u).restrict (Ioi y)) + η) * y ^ αNL ≠ 1 / T) :
    coverageProbNlos P αNL αL η NNL NL T =
      tierCoverageIntegral αNL αL ΛNL ΛL lamNL lamL η T := by
  rw [coverageProbNlos_def]
  have hset_eq : {u | T < networkSinr αNL αL η NNL NL u ∧
      (nearestPointDistance (NL u)) ^ (-αL) < (nearestPointDistance (NNL u)) ^ (-αNL)} =
      {u | T < tierSinr αNL αL η (NNL u) (NL u) ∧
        (nearestPointDistance (NL u)) ^ (-αL) < (nearestPointDistance (NNL u)) ^ (-αNL)} := by
    ext u
    simp only [mem_ofPred_eq, networkSinr_def]
    by_cases hlt : (nearestPointDistance (NL u)) ^ (-αL) <
        (nearestPointDistance (NNL u)) ^ (-αNL)
    · simp [hlt, hlt.le]
    · simp [hlt]
  rw [hset_eq]
  exact tierEvent_prob_eq_tierCoverageIntegral hNNL hNL hindep
    hlamNL_meas hlamNL_nonneg hlamL_meas hlamL_nonneg
    hαNL hαL hη hT hΛNL_nonneg hΛNL_eq hΛL_nonneg hΛL_eq hintL hintNL hint_ω hX_ne

/-- **Theorem 2, Part (c) — LOS Coverage Probability Integral (Eq. (12), general
a.e.-non-atomic form)**: Evaluates the semantic LOS coverage probability `coverageProbLos` to the
analytical double integral `tierCoverageIntegral αL αNL ΛL ΛNL lamL lamNL η T`. -/
theorem coverageProbLos_eq_tierCoverageIntegral_of_ae_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {NNL NL : Ω → Measure ℝ} {ΛNL ΛL lamNL lamL : ℝ → ℝ}
    (hNNL : IsPoissonRandomMeasure P NNL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t)))
    (hNL : IsPoissonRandomMeasure P NL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t)))
    (hindep : IndepFun NNL NL P)
    (hlamNL_meas : Measurable lamNL) (hlamNL_nonneg : ∀ t, 0 ≤ lamNL t)
    (hlamL_meas : Measurable lamL) (hlamL_nonneg : ∀ t, 0 ≤ lamL t)
    {αNL αL η T : ℝ} (hαNL : 0 < αNL) (hαL : 0 < αL) (hη : 0 < η) (hT : 0 < T)
    (hΛNL_nonneg : ∀ r > 0, 0 ≤ ΛNL r)
    (hΛNL_eq : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t))
        (Ioc (0 : ℝ) r) = ENNReal.ofReal (ΛNL r))
    (hΛL_nonneg : ∀ r > 0, 0 ≤ ΛL r)
    (hΛL_eq : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t))
        (Ioc (0 : ℝ) r) = ENNReal.ofReal (ΛL r))
    (hintNL_cross : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αL * t ^ (-αNL)| 1 * lamNL t)
      (Ioi (y ^ (αL / αNL))))
    (hintL_self : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αL * t ^ (-αL)| 1 * lamL t) (Ioi y))
    (hint_ω : ∀ y > 0,
      Integrable (fun ω : ℝ ↦ tierCoverageIntegrand αL αNL ΛL ΛNL lamL lamNL η T y ω))
    (hX_ne : ∀ y > 0, ∀ᵐ u ∂P,
      (interferenceFunctional αNL ((NNL u).restrict (Ioi (y ^ (αL / αNL)))) +
        interferenceFunctional αL ((NL u).restrict (Ioi y)) + η) * y ^ αL ≠ 1 / T) :
    coverageProbLos P αNL αL η NNL NL T =
      tierCoverageIntegral αL αNL ΛL ΛNL lamL lamNL η T := by
  rw [coverageProbLos_def]
  have hset_eq : {u | T < networkSinr αNL αL η NNL NL u ∧
      (nearestPointDistance (NNL u)) ^ (-αNL) < (nearestPointDistance (NL u)) ^ (-αL)} =
      {u | T < tierSinr αL αNL η (NL u) (NNL u) ∧
        (nearestPointDistance (NNL u)) ^ (-αNL) < (nearestPointDistance (NL u)) ^ (-αL)} := by
    ext u
    simp only [mem_ofPred_eq, networkSinr_def]
    by_cases hlt : (nearestPointDistance (NNL u)) ^ (-αNL) <
        (nearestPointDistance (NL u)) ^ (-αL)
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt]
  rw [hset_eq]
  exact tierEvent_prob_eq_tierCoverageIntegral hNL hNNL hindep.symm
    hlamL_meas hlamL_nonneg hlamNL_meas hlamNL_nonneg
    hαL hαNL hη hT hΛL_nonneg hΛL_eq hΛNL_nonneg hΛNL_eq hintNL_cross hintL_self hint_ω hX_ne

/-- **Theorem 2 — NLOS Coverage Probability Integral (Eq. (11))**: When `condCharFunInvSinr` is
integrable in `ω` for each `y > 0`, both the Gil–Pelaez integrand integrability and non-atomicity
at `1 / T` hold automatically for every `T > 0`, so
`coverageProbNlos P αNL αL η NNL NL T = tierCoverageIntegral αNL αL ΛNL ΛL lamNL lamL η T`. -/
theorem coverageProbNlos_eq_tierCoverageIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {NNL NL : Ω → Measure ℝ} {ΛNL ΛL lamNL lamL : ℝ → ℝ}
    (hNNL : IsPoissonRandomMeasure P NNL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t)))
    (hNL : IsPoissonRandomMeasure P NL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t)))
    (hindep : IndepFun NNL NL P)
    (hlamNL_meas : Measurable lamNL) (hlamNL_nonneg : ∀ t, 0 ≤ lamNL t)
    (hlamL_meas : Measurable lamL) (hlamL_nonneg : ∀ t, 0 ≤ lamL t)
    {αNL αL η T : ℝ} (hαNL : 0 < αNL) (hαL : 0 < αL) (hη : 0 < η) (hT : 0 < T)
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
    (hintNL : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αNL * t ^ (-αNL)| 1 * lamNL t) (Ioi y))
    (hint_cf : ∀ y > 0, Integrable (fun ω : ℝ ↦ condCharFunInvSinr αNL αL lamNL lamL η y ω)) :
    coverageProbNlos P αNL αL η NNL NL T =
      tierCoverageIntegral αNL αL ΛNL ΛL lamNL lamL η T := by
  have := hNNL.isProbabilityMeasure
  refine coverageProbNlos_eq_tierCoverageIntegral_of_ae_ne hNNL hNL hindep
    hlamNL_meas hlamNL_nonneg hlamL_meas hlamL_nonneg
    hαNL hαL hη hT hΛNL_nonneg hΛNL_eq hΛL_nonneg hΛL_eq hintL hintNL
    (fun y hy ↦ integrable_tierCoverageIntegrand_of_integrable_condCharFun (hint_cf y hy))
    fun y hy ↦ ?_
  refine ae_ne_of_integrable_charFun P
    (measurable_scaledInvSinr hNNL.measurable hNL.measurable αNL αL η y) (1 / T) ?_
  refine (hint_cf y hy).congr (ae_of_all _ fun ω ↦ ?_)
  exact (condCharFunInvSinr_eq_expectation hNNL hNL hindep
    hlamNL_meas hlamNL_nonneg hlamL_meas hlamL_nonneg hy (hintL y hy) (hintNL y hy) ω).symm

/-- **Theorem 2 — LOS Coverage Probability Integral (Eq. (12))**: When `condCharFunInvSinr` is
integrable in `ω` for each `y > 0`,
`coverageProbLos P αNL αL η NNL NL T = tierCoverageIntegral αL αNL ΛL ΛNL lamL lamNL η T`. -/
theorem coverageProbLos_eq_tierCoverageIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {NNL NL : Ω → Measure ℝ} {ΛNL ΛL lamNL lamL : ℝ → ℝ}
    (hNNL : IsPoissonRandomMeasure P NNL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t)))
    (hNL : IsPoissonRandomMeasure P NL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t)))
    (hindep : IndepFun NNL NL P)
    (hlamNL_meas : Measurable lamNL) (hlamNL_nonneg : ∀ t, 0 ≤ lamNL t)
    (hlamL_meas : Measurable lamL) (hlamL_nonneg : ∀ t, 0 ≤ lamL t)
    {αNL αL η T : ℝ} (hαNL : 0 < αNL) (hαL : 0 < αL) (hη : 0 < η) (hT : 0 < T)
    (hΛNL_nonneg : ∀ r > 0, 0 ≤ ΛNL r)
    (hΛNL_eq : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t))
        (Ioc (0 : ℝ) r) = ENNReal.ofReal (ΛNL r))
    (hΛL_nonneg : ∀ r > 0, 0 ≤ ΛL r)
    (hΛL_eq : ∀ r > 0,
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t))
        (Ioc (0 : ℝ) r) = ENNReal.ofReal (ΛL r))
    (hintNL_cross : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αL * t ^ (-αNL)| 1 * lamNL t)
      (Ioi (y ^ (αL / αNL))))
    (hintL_self : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αL * t ^ (-αL)| 1 * lamL t) (Ioi y))
    (hint_cf : ∀ y > 0, Integrable (fun ω : ℝ ↦ condCharFunInvSinr αL αNL lamL lamNL η y ω)) :
    coverageProbLos P αNL αL η NNL NL T =
      tierCoverageIntegral αL αNL ΛL ΛNL lamL lamNL η T := by
  have := hNNL.isProbabilityMeasure
  refine coverageProbLos_eq_tierCoverageIntegral_of_ae_ne hNNL hNL hindep
    hlamNL_meas hlamNL_nonneg hlamL_meas hlamL_nonneg
    hαNL hαL hη hT hΛNL_nonneg hΛNL_eq hΛL_nonneg hΛL_eq hintNL_cross hintL_self
    (fun y hy ↦ integrable_tierCoverageIntegrand_of_integrable_condCharFun (hint_cf y hy))
    fun y hy ↦ ?_
  refine ae_ne_of_integrable_charFun P
    (measurable_scaledInvSinr hNL.measurable hNNL.measurable αL αNL η y) (1 / T) ?_
  refine (hint_cf y hy).congr (ae_of_all _ fun ω ↦ ?_)
  exact (condCharFunInvSinr_eq_expectation hNL hNNL hindep.symm
    hlamL_meas hlamL_nonneg hlamNL_meas hlamNL_nonneg hy
    (hintNL_cross y hy) (hintL_self y hy) ω).symm

/-- **Theorem 2 (Coverage Probability, Eqs. (10)–(12))**: For independent displaced 1D NLOS and
LOS Poisson random measures `NNL` and `NL` with cumulative intensity functions `ΛNL`, `ΛL` and
intensity densities `lamNL`, `lamL`, the semantic downlink SINR coverage probability
`coverageProb P αNL αL η NNL NL T = P.real {u | T < networkSinr αNL αL η NNL NL u}` equals the sum
of the NLOS and LOS Gil–Pelaez/PGFL double integrals of Eqs. (11) and (12). -/
theorem coverageProb_eq_tierCoverageIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {NNL NL : Ω → Measure ℝ} {ΛNL ΛL lamNL lamL : ℝ → ℝ}
    (hNNL : IsPoissonRandomMeasure P NNL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamNL t)))
    (hNL : IsPoissonRandomMeasure P NL
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamL t)))
    (hindep : IndepFun NNL NL P)
    (hlamNL_meas : Measurable lamNL) (hlamNL_nonneg : ∀ t, 0 ≤ lamNL t)
    (hlamL_meas : Measurable lamL) (hlamL_nonneg : ∀ t, 0 ≤ lamL t)
    {αNL αL η T : ℝ} (hαNL : 0 < αNL) (hαL : 0 < αL) (hη : 0 < η) (hT : 0 < T)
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
    (hintNL : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αNL * t ^ (-αNL)| 1 * lamNL t) (Ioi y))
    (hintNL_cross : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αL * t ^ (-αNL)| 1 * lamNL t)
      (Ioi (y ^ (αL / αNL))))
    (hintL_self : ∀ y > 0, IntegrableOn (fun t : ℝ ↦ min |y ^ αL * t ^ (-αL)| 1 * lamL t) (Ioi y))
    (hint_cf_NL : ∀ y > 0, Integrable (fun ω : ℝ ↦ condCharFunInvSinr αNL αL lamNL lamL η y ω))
    (hint_cf_L : ∀ y > 0, Integrable (fun ω : ℝ ↦ condCharFunInvSinr αL αNL lamL lamNL η y ω)) :
    coverageProb P αNL αL η NNL NL T =
      tierCoverageIntegral αNL αL ΛNL ΛL lamNL lamL η T +
        tierCoverageIntegral αL αNL ΛL ΛNL lamL lamNL η T := by
  rw [coverageProb_eq_totalProb hNNL hNL hindep
      (fun r hr ↦ by rw [hΛNL_eq r hr]; exact ENNReal.ofReal_lt_top)
      (fun r hr ↦ by rw [hΛL_eq r hr]; exact ENNReal.ofReal_lt_top)
      hαNL hαL hT.le,
    coverageProbNlos_eq_tierCoverageIntegral hNNL hNL hindep
      hlamNL_meas hlamNL_nonneg hlamL_meas hlamL_nonneg
      hαNL hαL hη hT hΛNL_nonneg hΛNL_eq hΛL_nonneg hΛL_eq hintL hintNL hint_cf_NL,
    coverageProbLos_eq_tierCoverageIntegral hNNL hNL hindep
      hlamNL_meas hlamNL_nonneg hlamL_meas hlamL_nonneg
      hαNL hαL hη hT hΛNL_nonneg hΛNL_eq hΛL_nonneg hΛL_eq hintNL_cross hintL_self hint_cf_L]

end Papers.arxiv_1702_04936
