module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Arthur J. Parzygnat, "Discrete probabilistic and algebraic
dynamics: a stochastic commutative Gelfand-Naimark Theorem", arXiv:1708.00091
(v2), https://arxiv.org/abs/1708.00091. Original paper copyright (c) 2017 Arthur
J. Parzygnat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.Category.CompHaus.Basic
public import Papers.arxiv_1708_00091.MeasuresVague

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Compact Hausdorff Spaces and Continuous Stochastic Maps

Formalization of Section 4.3 ("Continuous stochastic maps", lines 4198–4786) of
Arthur J. Parzygnat, *"Discrete probabilistic and algebraic dynamics: a stochastic
commutative Gelfand-Naimark Theorem"*, `arXiv:1708.00091v2`.

## Main declarations

* `RegProbMeas.continuous_dirac`, `RegProbMeas.lowerSemicontinuous_eval_of_isOpen`,
  `RegProbMeas.upperSemicontinuous_eval_of_isClosed`, `RegProbMeas.measurable_eval_ennreal`,
  `RegProbMeas.dynkin_pi_lambda`, `RegProbMeas.measurable_eval`, `RegProbMeas.bind`: continuity of
  Dirac point masses, Dynkin's `π`-`λ` theorem, lower/upper semicontinuity and Borel measurability
  of set evaluation on `RegProbMeas Y`, and Giry-monad composition preserving regularity.
* `RegProbMeas.exists_open_eval_not_continuous_unitInterval`,
  `RegProbMeas.exists_isOpen_not_continuous_eval`: explicit counterexample on `unitInterval`
  showing that open-set evaluation `μ ↦ μ(U)` is lower semicontinuous but not continuous in the
  vague topology.
* `CompHausStoch`, `CompHausStoch.of`, `CompHausStoch.deltaObj`, `CompHausStoch.Hom`: objects and
  continuous stochastic morphisms of the category `CompHausStoch`.
* `CompHausStoch.diracStoch`, `CompHausStoch.id`, `CompHausStoch.Hom.comp`,
  `CompHausStoch.comp_assoc`, `CompHausStoch.instCategory`: Dirac deterministic stochastic maps,
  composition, associativity, and the `Category` instance on `CompHausStoch`.
* `CompHausStoch.compositionRegularityProofGap_singleton`,
  `CompHausStoch.compositionRegularityProofGap_Ioc`: formal witnesses on `unitInterval` showing
  the sign/absolute-value gap in the source proof of regularity of composed stochastic maps.
* `CompHausStoch.deltaFunctor`, `CompHausStoch.deltaFunctor_not_full`: the faithful (non-full)
  Dirac functor `CompHaus ⥤ CompHausStoch`.

## Source correspondence

* `states_arXiv_v2.tex` (Section 4.3, lines 4198–4786):
  * Section 4.3: `CompHausStoch`
  * Definition 4.57: `CompHausStoch`, `CompHausStoch.Hom`
  * Example 4.58: `RegProbMeas.continuous_dirac`, `CompHausStoch.diracStoch`,
    `CompHausStoch.id`
  * Figure 3: heuristic composition integral formula
    formalized in `CompHausStoch.comp_eval_real`
  * Lemma 4.64: `RegProbMeas.lowerSemicontinuous_eval_of_isOpen`,
    `RegProbMeas.upperSemicontinuous_eval_of_isClosed`, `RegProbMeas.measurable_eval_ennreal`,
    `RegProbMeas.measurable_eval`
  * Theorem 4.66: `RegProbMeas.dynkin_pi_lambda`
  * Remark 4.72: `RegProbMeas.exists_open_eval_not_continuous_unitInterval`,
    `RegProbMeas.exists_isOpen_not_continuous_eval`
  * Lemma 4.76: `CompHausStoch.Hom.measurable_eval`,
    `CompHausStoch.Hom.measurable_eval_ennreal`,
    `CompHausStoch.Hom.lowerSemicontinuous_eval_of_isOpen`,
    `CompHausStoch.Hom.upperSemicontinuous_eval_of_isClosed`
  * Proposition 4.79, Equation (4.80):
    `RegProbMeas.bind`, `CompHausStoch.Hom.comp`, `CompHausStoch.comp_eval_ennreal`,
    `CompHausStoch.comp_eval_real`
  * Equation (4.86), Equation (4.87), Equation (4.88):
    source regularity proof equations examined in
    `CompHausStoch.compositionRegularityProofGap_singleton` and
    `CompHausStoch.compositionRegularityProofGap_Ioc`
  * Equation (4.93), Equation (4.96):
    integral exchange for continuity of composition, formalized via `RegProbMeas.integral_bind` in
    `CompHausStoch.Hom.comp`
  * Proposition 4.99, Equation (4.100):
    `CompHausStoch.comp_assoc`
  * Theorem 4.102: `CompHausStoch.instCategory`, `CompHausStoch.deltaFunctor`,
    `CompHausStoch.instFaithfulDeltaFunctor`, `CompHausStoch.deltaFunctor_not_full`

-/

@[expose] public section

noncomputable section

open CategoryTheory Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_1708_00091

namespace RegProbMeas

section Evaluation

section ContinuousIntegral

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y]

private lemma continuous_integral_complex (φ : C(Y, ℂ)) :
    Continuous fun μ : RegProbMeas Y ↦ ∫ y, φ y ∂(μ : Measure Y) := by
  rw [continuous_iff_continuousAt]
  intro μ
  exact (tendsto_iff_forall_integral_tendsto.mp continuous_id.continuousAt) φ

private lemma continuous_integral (g : C(Y, ℝ)) :
    Continuous fun μ : RegProbMeas Y ↦ ∫ y, g y ∂(μ : Measure Y) := by
  let φ : C(Y, ℂ) := ⟨fun y ↦ (g y : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have h_eq : (fun μ : RegProbMeas Y ↦ ∫ y, g y ∂(μ : Measure Y)) =
      fun μ : RegProbMeas Y ↦ (∫ y, φ y ∂(μ : Measure Y)).re := by
    ext μ
    change ∫ y, g y ∂(μ : Measure Y) = (∫ y, (g y : ℂ) ∂(μ : Measure Y)).re
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [h_eq]
  exact Complex.continuous_re.comp (continuous_integral_complex φ)

end ContinuousIntegral

section IndicatorHelpers

variable {Y : Type*} [MeasurableSpace Y]

private lemma integral_indicator_one_eq_measureReal (μ : Measure Y)
    {E : Set Y} (hE : MeasurableSet E) :
    ∫ y, E.indicator (fun _ ↦ (1 : ℝ)) y ∂μ = μ.real E := by
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]

private lemma integrable_indicator_one (μ : Measure Y) [IsFiniteMeasure μ]
    {E : Set Y} (hE : MeasurableSet E) :
    Integrable (E.indicator (fun _ ↦ (1 : ℝ))) μ :=
  (integrableOn_const (hs := measure_ne_top μ E)).integrable_indicator hE

end IndicatorHelpers

private lemma measureReal_open_bddAbove {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {U : Set Y} (hU : IsOpen U) :
    BddAbove { ∫ y, φ y ∂μ |
      (φ : C(Y, ℝ)) (_ : ∀ y, 0 ≤ φ y ∧ φ y ≤ U.indicator (fun _ ↦ (1 : ℝ)) y) } := by
  refine ⟨μ.real U, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  rw [← integral_indicator_one_eq_measureReal μ hU.measurableSet]
  exact integral_mono (φ.integrable _) (integrable_indicator_one μ hU.measurableSet)
    fun y ↦ (hφ y).2

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The Dirac point-mass embedding `y ↦ RegProbMeas.dirac y` is continuous into the vague
topology on regular probability measures (Example 4.58). -/
theorem continuous_dirac : Continuous (dirac : Y → RegProbMeas Y) := by
  rw [continuous_iff_continuousAt]
  intro y
  change Tendsto dirac (𝓝 y) (𝓝 (dirac y))
  rw [tendsto_iff_forall_integral_tendsto]
  intro φ
  simp_rw [toMeasure_dirac, integral_dirac]
  exact φ.continuous.continuousAt

private lemma measureReal_open_eq_sSup (μ : Measure Y) [IsFiniteMeasure μ] [μ.Regular]
    {U : Set Y} (hU : IsOpen U) :
    μ.real U = sSup { ∫ y, φ y ∂μ |
      (φ : C(Y, ℝ)) (_ : ∀ y, 0 ≤ φ y ∧ φ y ≤ U.indicator (fun _ ↦ (1 : ℝ)) y) } := by
  rw [← integral_indicator_one_eq_measureReal μ hU.measurableSet]
  exact integral_eq_sSup_continuousMap μ (lowerSemicontinuous_indicator_one_of_isOpen hU)
    (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    (integrable_indicator_one μ hU.measurableSet)

/-- Evaluation `μ ↦ μ(U)` on an open set `U` is lower semicontinuous on `RegProbMeas Y` with the
vague topology (Lemma 4.64). -/
theorem lowerSemicontinuous_eval_of_isOpen {U : Set Y} (hU : IsOpen U) :
    LowerSemicontinuous fun μ : RegProbMeas Y ↦ (μ : Measure Y).real U := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  let F := { f : C(Y, ℝ) // ∀ y, 0 ≤ f y ∧ f y ≤ U.indicator (fun _ ↦ (1 : ℝ)) y }
  have h_eq :
      (fun μ : RegProbMeas Y ↦ (μ : Measure Y).real U) ⁻¹' Set.Ioi a =
        ⋃ φ : F, { μ : RegProbMeas Y | a < ∫ y, φ.1 y ∂(μ : Measure Y) } := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
    have hne : ({ ∫ y, φ y ∂(μ : Measure Y) |
        (φ : C(Y, ℝ)) (_ : ∀ y, 0 ≤ φ y ∧ φ y ≤ U.indicator (fun _ ↦ (1 : ℝ)) y) } :
          Set ℝ).Nonempty :=
      ⟨0, 0, fun y ↦ ⟨le_rfl, Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y⟩, by simp⟩
    rw [measureReal_open_eq_sSup (μ : Measure Y) hU,
      lt_csSup_iff (measureReal_open_bddAbove (μ : Measure Y) hU) hne]
    exact ⟨fun ⟨_, ⟨φ, hφ, rfl⟩, hr⟩ ↦ ⟨⟨φ, hφ⟩, hr⟩,
      fun ⟨φ, hφ⟩ ↦ ⟨∫ y, φ.1 y ∂(μ : Measure Y), ⟨φ.1, φ.2, rfl⟩, hφ⟩⟩
  rw [h_eq]
  exact isOpen_iUnion fun φ ↦ isOpen_Ioi.preimage (continuous_integral φ.1)

/-- Evaluation `μ ↦ μ(K)` on a closed set `K` is upper semicontinuous on `RegProbMeas Y` with the
vague topology (Lemma 4.64). -/
theorem upperSemicontinuous_eval_of_isClosed {K : Set Y} (hK : IsClosed K) :
    UpperSemicontinuous fun μ : RegProbMeas Y ↦ (μ : Measure Y).real K := by
  have h_eq : (fun μ : RegProbMeas Y ↦ (μ : Measure Y).real K) =
      fun μ : RegProbMeas Y ↦ 1 + (-(fun ν : RegProbMeas Y ↦ (ν : Measure Y).real Kᶜ) μ) := by
    ext μ
    have hcomp := probReal_compl_eq_one_sub (μ := (μ : Measure Y)) hK.measurableSet
    linarith
  rw [h_eq]
  exact upperSemicontinuous_const.add
    (lowerSemicontinuous_eval_of_isOpen hK.isOpen_compl).neg

/-- For every Borel set `E ⊆ Y`, the `ℝ≥0∞`-valued evaluation map `μ ↦ μ(E)` is Borel measurable
on `RegProbMeas Y` (Lemma 4.64, Theorem 4.66). -/
theorem measurable_eval_ennreal [mRP : MeasurableSpace (RegProbMeas Y)]
    [hBRP : BorelSpace (RegProbMeas Y)] {E : Set Y} (hE : MeasurableSet E) :
    Measurable fun μ : RegProbMeas Y ↦ (μ : Measure Y) E := by
  induction E, hE using MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq (α := Y)) isPiSystem_isOpen with
  | empty => simp [measurable_const]
  | basic U hU =>
    have h_eq : (fun μ : RegProbMeas Y ↦ (μ : Measure Y) U) =
        fun μ : RegProbMeas Y ↦ ENNReal.ofReal ((μ : Measure Y).real U) := by
      ext μ; exact (ofReal_measureReal (μ := (μ : Measure Y)) (s := U)).symm
    rw [h_eq]
    exact ENNReal.continuous_ofReal.measurable.comp
      (lowerSemicontinuous_eval_of_isOpen hU).measurable
  | compl E hEm ih =>
    have h_eq : (fun μ : RegProbMeas Y ↦ (μ : Measure Y) Eᶜ) =
        fun μ : RegProbMeas Y ↦ 1 - (μ : Measure Y) E := by
      ext μ; exact prob_compl_eq_one_sub hEm
    rw [h_eq]
    exact measurable_const.sub ih
  | iUnion f hfd hfm ihf =>
    have h_eq : (fun μ : RegProbMeas Y ↦ (μ : Measure Y) (⋃ i, f i)) =
        fun μ : RegProbMeas Y ↦ ∑' i, (μ : Measure Y) (f i) := by
      ext μ; exact measure_iUnion hfd hfm
    rw [h_eq]
    exact Measurable.tsum ihf

/-- **Dynkin's $\pi$-$\lambda$ Theorem** (Theorem 4.66, lines 4347–4365): if $P$ is a
$\pi$-system and $L$ is a $\lambda$-system (containing $\emptyset$, closed under complements and
countable pairwise-disjoint unions) with $P \subseteq L$, then every set in the $\sigma$-algebra
generated by $P$ belongs to $L$. -/
theorem dynkin_pi_lambda {X : Type*} {P L : Set (Set X)}
    (hP : IsPiSystem P)
    (hL_empty : ∅ ∈ L)
    (hL_compl : ∀ E ∈ L, Eᶜ ∈ L)
    (hL_iUnion : ∀ f : ℕ → Set X,
      Pairwise (Function.onFun Disjoint f) → (∀ n, f n ∈ L) → (⋃ n, f n) ∈ L)
    (hPL : P ⊆ L) :
    ∀ E : Set X, MeasurableSet[MeasurableSpace.generateFrom P] E → E ∈ L := by
  intro E hE
  induction E, hE using MeasurableSpace.induction_on_inter rfl hP with
  | empty => exact hL_empty
  | basic s hs => exact hPL hs
  | compl s _ ih => exact hL_compl s ih
  | iUnion f hfd _ ih => exact hL_iUnion f hfd ih

/-- For every Borel set `E ⊆ Y`, the real-valued evaluation map `μ ↦ μ.real E` is Borel
measurable on `RegProbMeas Y` (Lemma 4.64,
Theorem 4.66). -/
theorem measurable_eval [mRP : MeasurableSpace (RegProbMeas Y)]
    [hBRP : BorelSpace (RegProbMeas Y)] {E : Set Y} (hE : MeasurableSet E) :
    Measurable fun μ : RegProbMeas Y ↦ (μ : Measure Y).real E :=
  ENNReal.measurable_toReal.comp (measurable_eval_ennreal hE)

/-- A continuous map `f : X → RegProbMeas Y` from a Borel space induces a measurable map
`x ↦ (f x : Measure Y)` into the Giry measurable space on `Measure Y`. -/
theorem measurable_toMeasure_of_continuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → RegProbMeas Y} (hf : Continuous f) :
    Measurable fun x ↦ (f x : Measure Y) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have h_eval := @measurable_eval_ennreal Y _ _ _ _ _ (_root_.borel (RegProbMeas Y))
    (@BorelSpace.mk (RegProbMeas Y) _ (_root_.borel (RegProbMeas Y)) rfl) E hE
  rw [BorelSpace.measurable_eq (α := X)]
  exact h_eval.comp hf.borel_measurable

end Evaluation

section NonContinuousEvalExample

/-- Explicit counterexample on `unitInterval` (Remark 4.72): for every `ε ∈ (0, 1)`,
there exist an open dense set `U ⊆ [0, 1]` containing `[0, 1] ∩ ℚ` with
`volume U ≤ ENNReal.ofReal ε` (hence `< 1`), a point `x∞ ∉ U`, and a rational sequence `xₙ → x∞`
such that `RegProbMeas.dirac (xₙ) → RegProbMeas.dirac x∞` in the vague topology while
`(RegProbMeas.dirac (xₙ)).real U = 1` and `(RegProbMeas.dirac x∞).real U = 0`. -/
theorem exists_open_eval_not_continuous_unitInterval (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (U : Set unitInterval) (xInf : unitInterval) (x : ℕ → unitInterval),
      IsOpen U ∧
      (∀ y : unitInterval, (∃ r : ℚ, (y : ℝ) = r) → y ∈ U) ∧
      volume U ≤ ENNReal.ofReal ε ∧
      xInf ∉ U ∧
      (∀ n, ∃ r : ℚ, (x n : ℝ) = r) ∧
      Tendsto x atTop (𝓝 xInf) ∧
      Tendsto (fun n ↦ RegProbMeas.dirac (x n)) atTop (𝓝 (RegProbMeas.dirac xInf)) ∧
      (∀ n, (RegProbMeas.dirac (x n) : Measure unitInterval).real U = 1 ∧
        (RegProbMeas.dirac (x n) : Measure unitInterval).real Uᶜ = 0) ∧
      ((RegProbMeas.dirac xInf : Measure unitInterval).real U = 0 ∧
        (RegProbMeas.dirac xInf : Measure unitInterval).real Uᶜ = 1) ∧
      ¬ ContinuousAt (fun μ : RegProbMeas unitInterval ↦ (μ : Measure unitInterval).real U)
        (RegProbMeas.dirac xInf) := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let B : ℕ → Set ℝ := fun n ↦ Metric.ball (q n : ℝ) (ε / 2 ^ (n + 2))
  let U : Set unitInterval := ⋃ n : ℕ, Subtype.val ⁻¹' B n
  have hU_open : IsOpen U :=
    isOpen_iUnion fun n ↦ Metric.isOpen_ball.preimage continuous_subtype_val
  have hU_rat : ∀ y : unitInterval, (∃ r : ℚ, (y : ℝ) = r) → y ∈ U := by
    rintro y ⟨r, hr⟩
    obtain ⟨n, rfl⟩ := hq r
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [B, Set.mem_preimage, Metric.mem_ball, Real.dist_eq, hr, sub_self, abs_zero]
    positivity
  have hU_vol_le : volume U ≤ ENNReal.ofReal ε := by
    have hle_sum : volume U ≤ ∑' n : ℕ, volume (Subtype.val ⁻¹' B n : Set unitInterval) :=
      measure_iUnion_le _
    have hterm : ∀ n : ℕ,
        volume (Subtype.val ⁻¹' B n : Set unitInterval) ≤
          ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := by
      intro n
      rw [unitInterval.volume_apply]
      calc volume ((Subtype.val : unitInterval → ℝ) '' (Subtype.val ⁻¹' B n))
          ≤ volume (B n) := measure_mono (Set.image_preimage_subset _ _)
        _ = ENNReal.ofReal (2 * (ε / 2 ^ (n + 2))) := Real.volume_ball _ _
        _ = ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := by
          congr 1; simp only [one_div, inv_pow, pow_succ]; ring
    have hsum_real : HasSum (fun n : ℕ ↦ ε * (1 / 2 : ℝ) ^ (n + 1)) ε := by
      have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
        have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        norm_num at h
        exact h
      have hmul := hgeom.mul_left (ε * (1 / 2))
      convert hmul using 1
      · ext n; rw [pow_succ']; ring
      · ring
    have hsum_enn : ∑' n : ℕ, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real.summable,
        hsum_real.tsum_eq]
    calc volume U ≤ ∑' n : ℕ, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) :=
          hle_sum.trans (tsum_le_tsum hterm)
      _ = ENNReal.ofReal ε := hsum_enn
  have hU_vol : volume U < 1 :=
    hU_vol_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hε1 |>.trans_eq
      ENNReal.ofReal_one)
  have hne_univ : U ≠ Set.univ := by
    intro h
    rw [h, measure_univ] at hU_vol
    exact lt_irrefl _ hU_vol
  obtain ⟨xInf, hxInf⟩ : ∃ xInf : unitInterval, xInf ∉ U := by
    by_contra h
    push Not at h
    exact hne_univ (Set.eq_univ_of_forall h)
  have hex_seq : ∀ n : ℕ, ∃ y : unitInterval,
      (∃ r : ℚ, (y : ℝ) = r) ∧ |(y : ℝ) - (xInf : ℝ)| < 1 / ((n : ℝ) + 1) := by
    intro n
    set δ : ℝ := min (1 / 2) (1 / ((n : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_inv : δ ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
    by_cases hx : (xInf : ℝ) ≤ 1 / 2
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right (xInf : ℝ) hδ_pos)
      refine ⟨⟨r, xInf.2.1.trans hr1.le, by linarith⟩, ⟨r, rfl⟩, ?_⟩
      rw [abs_of_pos (sub_pos.mpr hr1)]
      linarith
    · push Not at hx
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (sub_lt_self (xInf : ℝ) hδ_pos)
      refine ⟨⟨r, by linarith, hr2.le.trans xInf.2.2⟩, ⟨r, rfl⟩, ?_⟩
      rw [abs_of_neg (sub_neg.mpr hr2)]
      linarith
  choose x hx_rat hx_dist using hex_seq
  have hx_tend : Tendsto x atTop (𝓝 xInf) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hle : ((N : ℝ) + 1) ≤ ((n : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hn 1
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    exact (hx_dist n).trans (hinv.trans_lt hN)
  have hdirac_tend : Tendsto (fun n ↦ RegProbMeas.dirac (x n)) atTop (𝓝 (RegProbMeas.dirac xInf)) :=
    continuous_dirac.continuousAt.tendsto.comp hx_tend
  have hxn_eval : ∀ n, (RegProbMeas.dirac (x n) : Measure unitInterval).real U = 1 ∧
      (RegProbMeas.dirac (x n) : Measure unitInterval).real Uᶜ = 0 := fun n ↦ by
    have hmem : x n ∈ U := hU_rat (x n) (hx_rat n)
    have h1 : (RegProbMeas.dirac (x n) : Measure unitInterval).real U = 1 := by
      rw [toMeasure_dirac, measureReal_def, Measure.dirac_apply' _ hU_open.measurableSet,
        Set.indicator_of_mem hmem]; simp
    exact ⟨h1, by rw [probReal_compl_eq_one_sub hU_open.measurableSet, h1, sub_self]⟩
  have hxInf_eval : (RegProbMeas.dirac xInf : Measure unitInterval).real U = 0 ∧
      (RegProbMeas.dirac xInf : Measure unitInterval).real Uᶜ = 1 := by
    have h0 : (RegProbMeas.dirac xInf : Measure unitInterval).real U = 0 := by
      rw [toMeasure_dirac, measureReal_def, Measure.dirac_apply' _ hU_open.measurableSet,
        Set.indicator_of_notMem hxInf]; simp
    exact ⟨h0, by rw [probReal_compl_eq_one_sub hU_open.measurableSet, h0, sub_zero]⟩
  refine ⟨U, xInf, x, hU_open, hU_rat, hU_vol_le, hxInf, hx_rat, hx_tend, hdirac_tend, hxn_eval,
    hxInf_eval, ?_⟩
  intro hcont
  have ht := hcont.tendsto.comp hdirac_tend
  have h_const : (fun n ↦ (RegProbMeas.dirac (x n) : Measure unitInterval).real U) = fun _ ↦ 1 := by
    ext n; exact (hxn_eval n).1
  rw [Function.comp_def, h_const, hxInf_eval.1] at ht
  exact zero_ne_one (tendsto_nhds_unique ht (tendsto_const_nhds (x := (1 : ℝ))))

/-- There exists an open subset `U ⊆ unitInterval` whose evaluation function `μ ↦ μ.real U` is
not vaguely continuous on `RegProbMeas unitInterval` (Remark 4.72). -/
theorem exists_isOpen_not_continuous_eval :
    ∃ U : Set unitInterval, IsOpen U ∧
      ¬ Continuous fun μ : RegProbMeas unitInterval ↦ (μ : Measure unitInterval).real U := by
  obtain ⟨U, xInf, _, hU, _, _, _, _, _, _, _, _, hnot⟩ :=
    exists_open_eval_not_continuous_unitInterval (1 / 2) (by norm_num) (by norm_num)
  exact ⟨U, hU, fun hcont ↦ hnot (hcont.continuousAt)⟩

end NonContinuousEvalExample

section Bind

variable {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z]

private def continuousMapToKernel (ν : C(Y, RegProbMeas Z)) : ProbabilityTheory.Kernel Y Z where
  toFun y := (ν y : Measure Z)
  measurable' := measurable_toMeasure_of_continuous ν.continuous

private instance (ν : C(Y, RegProbMeas Z)) :
    ProbabilityTheory.IsMarkovKernel (continuousMapToKernel ν) where
  isProbabilityMeasure y := inferInstanceAs (IsProbabilityMeasure (ν y : Measure Z))

/-- Composition of a regular probability measure with a vaguely continuous family of regular
probability measures is regular (Proposition 4.79, part ii). -/
theorem regular_bind (μ₀ : RegProbMeas Y) (ν : C(Y, RegProbMeas Z)) :
    ((μ₀ : Measure Y).bind fun y ↦ (ν y : Measure Z)).Regular := by
  let M : Measure Z := (μ₀ : Measure Y).bind fun y ↦ (ν y : Measure Z)
  have h_meas_nu : Measurable fun y ↦ (ν y : Measure Z) :=
    measurable_toMeasure_of_continuous ν.continuous
  have : IsProbabilityMeasure M :=
    isProbabilityMeasure_bind h_meas_nu.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  have hM_real : ∀ {E : Set Z}, MeasurableSet E →
      M.real E = ∫ y, (ν y : Measure Z).real E ∂(μ₀ : Measure Y) := by
    intro E hE
    simp_rw [measureReal_def]
    rw [Measure.bind_apply hE h_meas_nu.aemeasurable]
    exact (integral_toReal (f := fun y ↦ (ν y : Measure Z) E)
      ((Measure.measurable_coe hE).comp h_meas_nu).aemeasurable
      (ae_of_all _ fun y ↦ measure_lt_top _ _)).symm
  let L : C(Z, ℝ) →ₗ[ℝ] ℝ :=
    { toFun φ := ∫ y, (∫ z, φ z ∂(ν y : Measure Z)) ∂(μ₀ : Measure Y)
      map_add' φ₁ φ₂ := by
        have h1 : Integrable (fun y ↦ ∫ z, φ₁ z ∂(ν y : Measure Z)) (μ₀ : Measure Y) :=
          ((continuous_integral φ₁).comp ν.continuous).integrable_of_compactSpace
        have h2 : Integrable (fun y ↦ ∫ z, φ₂ z ∂(ν y : Measure Z)) (μ₀ : Measure Y) :=
          ((continuous_integral φ₂).comp ν.continuous).integrable_of_compactSpace
        rw [← integral_add h1 h2]
        exact integral_congr_ae (ae_of_all _ fun y ↦ integral_add (φ₁.integrable _)
          (φ₂.integrable _))
      map_smul' c φ := by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ integral_smul c φ) }
  have hL_nonneg : ∀ φ : C(Z, ℝ), 0 ≤ φ → 0 ≤ L φ := fun φ hφ ↦
    integral_nonneg fun y ↦ integral_nonneg fun z ↦ hφ z
  have hL1 : L 1 = 1 := by
    change ∫ y, (∫ z, (1 : ℝ) ∂(ν y : Measure Z)) ∂(μ₀ : Measure Y) = 1
    simp
  obtain ⟨ρ, hρ_prob, hρ_reg, hρ_eq⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by linarith) hL_nonneg
  have hρ_int : ∀ φ : C(Z, ℝ), ∫ z, φ z ∂ρ = L φ := fun φ ↦ by rw [hρ_eq, hL1, div_one]
  have h_open : ∀ U : Set Z, IsOpen U → M U = ρ U := by
    intro U hU
    have hg_lsc : LowerSemicontinuous fun y ↦ (ν y : Measure Z).real U :=
      (lowerSemicontinuous_eval_of_isOpen hU).comp ν.continuous
    have hg_int : Integrable (fun y ↦ (ν y : Measure Z).real U) (μ₀ : Measure Y) :=
      Integrable.of_mem_Icc 0 1 hg_lsc.measurable.aemeasurable
        (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    have hρ_le_M : ρ.real U ≤ M.real U := by
      rw [measureReal_open_eq_sSup ρ hU]
      refine csSup_le ⟨0, 0, fun z ↦
        ⟨le_rfl, Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z⟩, by simp⟩ ?_
      rintro _ ⟨φ, hφ, rfl⟩
      rw [hρ_int φ, hM_real hU.measurableSet]
      refine integral_mono (((continuous_integral φ).comp ν.continuous).integrable_of_compactSpace)
        hg_int fun y ↦ ?_
      rw [← integral_indicator_one_eq_measureReal (ν y : Measure Z) hU.measurableSet]
      exact integral_mono (φ.integrable _)
        (integrable_indicator_one (ν y : Measure Z) hU.measurableSet) fun z ↦ (hφ z).2
    have hM_le_ρ : M.real U ≤ ρ.real U := by
      have h_supY := integral_eq_sSup_continuousMap (μ₀ : Measure Y) hg_lsc
        (fun _ ↦ measureReal_nonneg) hg_int
      rw [hM_real hU.measurableSet, h_supY]
      refine csSup_le ⟨0, 0, fun _ ↦ ⟨le_rfl, measureReal_nonneg⟩, by simp⟩ ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let F := { φ : C(Z, ℝ) // ∀ z, 0 ≤ φ z ∧ φ z ≤ U.indicator (fun _ ↦ (1 : ℝ)) z }
      let W : F → Set Y := fun φ ↦ { y : Y | ψ y - ε < ∫ z, φ.1 z ∂(ν y : Measure Z) }
      have hW_open : ∀ φ : F, IsOpen (W φ) := fun φ ↦
        isOpen_lt (ψ.continuous.sub continuous_const) ((continuous_integral φ.1).comp ν.continuous)
      have hW_cover : Set.univ ⊆ ⋃ φ : F, W φ := by
        intro y _
        have hlt : ψ y - ε < (ν y : Measure Z).real U := by linarith [(hψ y).2]
        have hne_y : ({ ∫ z, φ z ∂(ν y : Measure Z) |
            (φ : C(Z, ℝ)) (_ : ∀ z, 0 ≤ φ z ∧ φ z ≤ U.indicator (fun _ ↦ (1 : ℝ)) z) } :
              Set ℝ).Nonempty :=
          ⟨0, 0, fun z ↦ ⟨le_rfl, Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z⟩, by simp⟩
        rw [measureReal_open_eq_sSup (ν y : Measure Z) hU,
          lt_csSup_iff (measureReal_open_bddAbove (ν y : Measure Z) hU) hne_y] at hlt
        obtain ⟨r, ⟨φ, hφ, rfl⟩, hr⟩ := hlt
        exact Set.mem_iUnion.mpr ⟨⟨φ, hφ⟩, hr⟩
      obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover W hW_open hW_cover
      obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure (μ₀ : Measure Y)
      have hs_ne : s.Nonempty := by
        by_contra hs_emp
        rw [Finset.not_nonempty_iff_eq_empty.mp hs_emp] at hs_cov
        simpa using hs_cov (Set.mem_univ y₀)
      let Φ : C(Z, ℝ) := s.sup' hs_ne fun φ ↦ φ.1
      have hΦ_bound : ∀ z, 0 ≤ Φ z ∧ Φ z ≤ U.indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
        refine ⟨?_, ?_⟩
        · obtain ⟨φ₀, hφ₀⟩ := hs_ne
          exact (φ₀.2 z).1.trans (Finset.le_sup' (fun φ : F ↦ φ.1) hφ₀ z)
        · change (s.sup' hs_ne fun φ ↦ φ.1) z ≤ _
          rw [ContinuousMap.sup'_apply]
          exact Finset.sup'_le hs_ne _ fun φ _ ↦ (φ.2 z).2
      have h_pt : ∀ y : Y, ψ y - ε ≤ ∫ z, Φ z ∂(ν y : Measure Z) := by
        intro y
        have hy_mem := hs_cov (Set.mem_univ y)
        simp only [Set.mem_iUnion, exists_prop] at hy_mem
        obtain ⟨φ, hφs, hφW⟩ := hy_mem
        have hφ_le : φ.1 ≤ Φ := Finset.le_sup' (fun φ : F ↦ φ.1) hφs
        exact hφW.le.trans (integral_mono (φ.1.integrable _) (Φ.integrable _) fun z ↦ hφ_le z)
      have h_int_sub : ∫ y, (ψ y - ε) ∂(μ₀ : Measure Y) ≤ L Φ :=
        integral_mono ((ψ.integrable _).sub (integrable_const ε))
          (((continuous_integral Φ).comp ν.continuous).integrable_of_compactSpace) h_pt
      have h_lhs : ∫ y, (ψ y - ε) ∂(μ₀ : Measure Y) = ∫ y, ψ y ∂(μ₀ : Measure Y) - ε := by
        rw [integral_sub (ψ.integrable _) (integrable_const ε)]; simp
      have h_rhs : L Φ ≤ ρ.real U := by
        rw [← hρ_int Φ, ← integral_indicator_one_eq_measureReal ρ hU.measurableSet]
        exact integral_mono (Φ.integrable _) (integrable_indicator_one ρ hU.measurableSet)
          fun z ↦ (hΦ_bound z).2
      linarith
    have h_real : M.real U = ρ.real U := le_antisymm hM_le_ρ hρ_le_M
    rw [← ofReal_measureReal (μ := M) (s := U), ← ofReal_measureReal (μ := ρ) (s := U), h_real]
  have hM_eq_ρ : M = ρ := by
    refine Measure.ext fun E hE ↦ ?_
    induction E, hE using MeasurableSpace.induction_on_inter
        (BorelSpace.measurable_eq (α := Z)) isPiSystem_isOpen with
    | empty => simp
    | basic U hU => exact h_open U hU
    | compl E hEm ih => rw [prob_compl_eq_one_sub hEm, prob_compl_eq_one_sub hEm, ih]
    | iUnion f hfd hfm ihf =>
      rw [measure_iUnion hfd hfm, measure_iUnion hfd hfm]; simp_rw [ihf]
  change M.Regular
  rwa [hM_eq_ρ]

/-- Giry-monad composition of a regular probability measure `μ₀` on `Y` with a vaguely continuous
family `ν : C(Y, RegProbMeas Z)` (Proposition 4.79). -/
def bind (μ₀ : RegProbMeas Y) (ν : C(Y, RegProbMeas Z)) : RegProbMeas Z :=
  have : IsProbabilityMeasure ((μ₀ : Measure Y).bind fun y ↦ (ν y : Measure Z)) :=
    isProbabilityMeasure_bind (measurable_toMeasure_of_continuous ν.continuous).aemeasurable
      (ae_of_all _ fun _ ↦ inferInstance)
  ⟨((μ₀ : Measure Y).bind fun y ↦ (ν y : Measure Z)).toProbabilityMeasure, regular_bind μ₀ ν⟩

@[simp]
theorem toMeasure_bind (μ₀ : RegProbMeas Y) (ν : C(Y, RegProbMeas Z)) :
    (μ₀.bind ν : Measure Z) = (μ₀ : Measure Y).bind fun y ↦ (ν y : Measure Z) := rfl

/-- Set evaluation formula in `ℝ≥0∞` for `RegProbMeas.bind`
(Equation (4.80)). -/
theorem bind_apply_ennreal (μ₀ : RegProbMeas Y) (ν : C(Y, RegProbMeas Z))
    {E : Set Z} (hE : MeasurableSet E) :
    (μ₀.bind ν : Measure Z) E = ∫⁻ y, (ν y : Measure Z) E ∂(μ₀ : Measure Y) := by
  rw [toMeasure_bind,
    Measure.bind_apply hE (measurable_toMeasure_of_continuous ν.continuous).aemeasurable]

/-- Set evaluation formula in `ℝ` for `RegProbMeas.bind`
(Equation (4.80)). -/
theorem bind_apply_real (μ₀ : RegProbMeas Y) (ν : C(Y, RegProbMeas Z))
    {E : Set Z} (hE : MeasurableSet E) :
    (μ₀.bind ν : Measure Z).real E = ∫ y, (ν y : Measure Z).real E ∂(μ₀ : Measure Y) := by
  simp_rw [measureReal_def]
  rw [bind_apply_ennreal μ₀ ν hE]
  have hmeas : Measurable fun y ↦ (ν y : Measure Z) :=
    measurable_toMeasure_of_continuous ν.continuous
  exact (integral_toReal (f := fun y ↦ (ν y : Measure Z) E)
    ((Measure.measurable_coe hE).comp hmeas).aemeasurable
    (ae_of_all _ fun y ↦ measure_lt_top _ _)).symm

/-- Bochner integral identity for `RegProbMeas.bind`
(Equation (4.96)). -/
theorem integral_bind {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ₀ : RegProbMeas Y) (ν : C(Y, RegProbMeas Z)) {f : Z → E}
    (hf : Integrable f (μ₀.bind ν : Measure Z)) :
    ∫ z, f z ∂(μ₀.bind ν : Measure Z) =
      ∫ y, (∫ z, f z ∂(ν y : Measure Z)) ∂(μ₀ : Measure Y) := by
  rw [toMeasure_bind] at hf ⊢
  let κ := continuousMapToKernel ν
  have hcomp : ((κ ∘ₖ ProbabilityTheory.Kernel.const Unit (μ₀ : Measure Y)) ()) =
      (μ₀ : Measure Y).bind fun y ↦ (ν y : Measure Z) := rfl
  rw [← hcomp] at hf ⊢
  rw [ProbabilityTheory.Kernel.integral_comp hf]
  rfl

end Bind

end RegProbMeas

universe u

/-- Objects of the category `CompHausStoch` (Section 4.3,
Definition 4.57): compact Hausdorff spaces equipped with a compatible
Borel measurable structure. -/
structure CompHausStoch : Type (u + 1) where
  /-- The underlying compact Hausdorff Borel space. -/
  carrier : Type u
  /-- The topology on `carrier`. -/
  [top : TopologicalSpace carrier]
  /-- Compactness of `carrier`. -/
  [compact : CompactSpace carrier]
  /-- Hausdorffness of `carrier`. -/
  [t2 : T2Space carrier]
  /-- The measurable structure on `carrier`. -/
  [meas : MeasurableSpace carrier]
  /-- Compatibility of `meas` with the Borel σ-algebra of `top`. -/
  [borel : BorelSpace carrier]

namespace CompHausStoch

/-- Coercion from an object of `CompHausStoch` to its underlying type. -/
instance : CoeSort CompHausStoch.{u} (Type u) :=
  ⟨carrier⟩

/-- The bundled `TopologicalSpace` structure on an object of `CompHausStoch`. -/
instance (X : CompHausStoch.{u}) : TopologicalSpace X := X.top

/-- The bundled `CompactSpace` instance on an object of `CompHausStoch`. -/
instance (X : CompHausStoch.{u}) : CompactSpace X := X.compact

/-- The bundled `T2Space` instance on an object of `CompHausStoch`. -/
instance (X : CompHausStoch.{u}) : T2Space X := X.t2

/-- The bundled `MeasurableSpace` structure on an object of `CompHausStoch`. -/
instance (X : CompHausStoch.{u}) : MeasurableSpace X := X.meas

/-- The bundled `BorelSpace` instance on an object of `CompHausStoch`. -/
instance (X : CompHausStoch.{u}) : BorelSpace X := X.borel

/-- Default singleton object in `CompHausStoch`. -/
instance : Inhabited CompHausStoch.{u} :=
  ⟨⟨PUnit⟩⟩

/-- Construct an object of `CompHausStoch` from a compact Hausdorff Borel space. -/
abbrev of (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] : CompHausStoch.{u} :=
  ⟨X⟩

/-- Unfolding formula for the underlying type of `CompHausStoch.of`. -/
lemma of_carrier (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] : (of X : Type u) = X := rfl

/-- Equip an object `X : CompHaus` with its Borel σ-algebra to obtain an object of
`CompHausStoch` (Theorem 4.102). -/
def deltaObj (X : CompHaus.{u}) : CompHausStoch.{u} where
  carrier := X
  meas := _root_.borel X
  borel := @BorelSpace.mk X _ (_root_.borel X) rfl

/-- Unfolding formula for the underlying type of `deltaObj`. -/
lemma deltaObj_carrier (X : CompHaus.{u}) : (deltaObj X : Type u) = X := rfl

/-- Continuous stochastic maps `μ : X ⇝ Y` between compact Hausdorff Borel spaces
(Definition 4.57): continuous functions `X → RegProbMeas Y`
with respect to the vague topology. -/
structure Hom (X Y : CompHausStoch.{u}) : Type u where
  /-- The underlying continuous map into regular Borel probability measures. -/
  toContinuousMap : C(X, RegProbMeas Y)

namespace Hom

/-- Coercion of a continuous stochastic map `Hom X Y` to `X → RegProbMeas Y`. -/
instance {X Y : CompHausStoch.{u}} : FunLike (Hom X Y) X (RegProbMeas Y) where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    cases f; cases g
    simp only [mk.injEq]
    exact DFunLike.coe_injective h

/-- Extensionality for continuous stochastic maps `Hom X Y`. -/
@[ext]
protected theorem ext {X Y : CompHausStoch.{u}} {f g : Hom X Y} (h : ∀ x : X, f x = g x) :
    f = g :=
  DFunLike.ext f g h

@[simp]
lemma toFun_eq_coe {X Y : CompHausStoch.{u}} (f : Hom X Y) :
    (f.toContinuousMap : X → RegProbMeas Y) = f := rfl

@[simp]
lemma mk_apply {X Y : CompHausStoch.{u}} (f : C(X, RegProbMeas Y)) (x : X) :
    (⟨f⟩ : Hom X Y) x = f x := rfl

/-- Underlying continuity of a stochastic map `μ : Hom X Y`. -/
protected lemma continuous {X Y : CompHausStoch.{u}} (μ : Hom X Y) : Continuous μ :=
  μ.toContinuousMap.continuous

/-- For any Borel set `E ⊆ Y`, `x ↦ (μ x : Measure Y) E` is Borel measurable
(Lemma 4.76). -/
theorem measurable_eval_ennreal {X Y : CompHausStoch.{u}} (μ : Hom X Y) {E : Set Y}
    (hE : MeasurableSet E) :
    Measurable fun x ↦ (μ x : Measure Y) E := by
  have hev := @RegProbMeas.measurable_eval_ennreal Y _ _ _ _ _ (_root_.borel (RegProbMeas Y))
    (@BorelSpace.mk (RegProbMeas Y) _ (_root_.borel (RegProbMeas Y)) rfl) E hE
  rw [BorelSpace.measurable_eq (α := X)]
  exact hev.comp μ.continuous.borel_measurable

/-- For any Borel set `E ⊆ Y`, `x ↦ (μ x : Measure Y).real E` is Borel measurable
(Lemma 4.76). -/
theorem measurable_eval {X Y : CompHausStoch.{u}} (μ : Hom X Y) {E : Set Y}
    (hE : MeasurableSet E) :
    Measurable fun x ↦ (μ x : Measure Y).real E :=
  ENNReal.measurable_toReal.comp (μ.measurable_eval_ennreal hE)

/-- For any open set `U ⊆ Y`, `x ↦ (μ x : Measure Y).real U` is lower semicontinuous
(Lemma 4.76). -/
theorem lowerSemicontinuous_eval_of_isOpen {X Y : CompHausStoch.{u}} (μ : Hom X Y) {U : Set Y}
    (hU : IsOpen U) :
    LowerSemicontinuous fun x ↦ (μ x : Measure Y).real U :=
  (RegProbMeas.lowerSemicontinuous_eval_of_isOpen hU).comp μ.continuous

/-- For any closed set `K ⊆ Y`, `x ↦ (μ x : Measure Y).real K` is upper semicontinuous
(Lemma 4.76). -/
theorem upperSemicontinuous_eval_of_isClosed {X Y : CompHausStoch.{u}} (μ : Hom X Y) {K : Set Y}
    (hK : IsClosed K) :
    UpperSemicontinuous fun x ↦ (μ x : Measure Y).real K :=
  (RegProbMeas.upperSemicontinuous_eval_of_isClosed hK).comp μ.continuous

/-- Composition `ν ∘ μ : X ⇝ Z` of stochastic maps `μ : X ⇝ Y` and `ν : Y ⇝ Z`
(Proposition 4.79, Equation (4.93),
Equation (4.96)). -/
protected def comp {X Y Z : CompHausStoch.{u}} (ν : Hom Y Z) (μ : Hom X Y) : Hom X Z where
  toContinuousMap :=
    { toFun x := (μ x).bind ν.toContinuousMap
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro x
        change Tendsto (fun x' ↦ (μ x').bind ν.toContinuousMap) (𝓝 x)
          (𝓝 ((μ x).bind ν.toContinuousMap))
        rw [RegProbMeas.tendsto_iff_forall_integral_tendsto]
        intro φ
        have h_cont : Continuous fun y : Y ↦ ∫ z, φ z ∂(ν y : Measure Z) := by
          rw [continuous_iff_continuousAt]
          intro y
          exact (RegProbMeas.tendsto_iff_forall_integral_tendsto.mp
            ν.continuous.continuousAt) φ
        let ψ : C(Y, ℂ) := ⟨fun y ↦ ∫ z, φ z ∂(ν y : Measure Z), h_cont⟩
        have h_eq :
            (fun x' : X ↦
              ∫ z, φ z ∂(((μ x').bind ν.toContinuousMap : RegProbMeas Z) : Measure Z)) =
              fun x' : X ↦ ∫ y, ψ y ∂(μ x' : Measure Y) := by
          ext x'
          exact RegProbMeas.integral_bind (μ x') ν.toContinuousMap (φ.integrable _)
        have h_lim :
            ∫ z, φ z ∂(((μ x).bind ν.toContinuousMap : RegProbMeas Z) : Measure Z) =
              ∫ y, ψ y ∂(μ x : Measure Y) :=
          congrFun h_eq x
        rw [h_eq, h_lim]
        exact (RegProbMeas.tendsto_iff_forall_integral_tendsto.mp
          μ.continuous.continuousAt) ψ }

/-- Unfolding formula for `Hom.comp`. -/
lemma comp_def {X Y Z : CompHausStoch.{u}} (ν : Hom Y Z) (μ : Hom X Y) (x : X) :
    Hom.comp ν μ x = (μ x).bind ν.toContinuousMap := rfl

end Hom

/-- The Dirac deterministic stochastic map `δ_f : X ⇝ Y` associated to a continuous map
`f : C(X, Y)` (Example 4.58). -/
def diracStoch {X Y : CompHausStoch.{u}} (f : C(X, Y)) : Hom X Y where
  toContinuousMap :=
    ⟨fun x ↦ RegProbMeas.dirac (f x), RegProbMeas.continuous_dirac.comp f.continuous⟩

@[simp]
lemma diracStoch_apply {X Y : CompHausStoch.{u}} (f : C(X, Y)) (x : X) :
    diracStoch f x = RegProbMeas.dirac (f x) := rfl

/-- Composition of Dirac stochastic maps corresponds to composition of continuous maps
(Example 4.58). -/
theorem diracStoch_comp {X Y Z : CompHausStoch.{u}} (f : C(X, Y)) (g : C(Y, Z)) :
    Hom.comp (diracStoch g) (diracStoch f) = diracStoch (g.comp f) := by
  refine Hom.ext fun x ↦ RegProbMeas.ext fun s hs ↦ ?_
  rw [Hom.comp_def, RegProbMeas.toMeasure_bind, diracStoch_apply, diracStoch_apply,
    RegProbMeas.toMeasure_dirac]
  have hmeas : Measurable fun y : Y ↦ ((diracStoch g).toContinuousMap y : Measure Z) :=
    Measure.measurable_of_measurable_coe _ fun t ht ↦ (diracStoch g).measurable_eval_ennreal ht
  rw [Measure.dirac_bind hmeas]
  rfl

/-- The identity stochastic map on `X : CompHausStoch`, sending `x ↦ RegProbMeas.dirac x`
(Example 4.58). -/
protected def id (X : CompHausStoch.{u}) : Hom X X :=
  diracStoch (ContinuousMap.id X)

@[simp]
lemma id_def_apply (X : CompHausStoch.{u}) (x : X) :
    CompHausStoch.id X x = RegProbMeas.dirac x := rfl

/-- Associativity of composition of continuous stochastic maps
(Proposition 4.99, Equation (4.100)). -/
theorem comp_assoc {W X Y Z : CompHausStoch.{u}} (ξ : Hom Y Z) (ν : Hom X Y) (μ : Hom W X) :
    Hom.comp ξ (Hom.comp ν μ) = Hom.comp (Hom.comp ξ ν) μ := by
  refine Hom.ext fun w ↦ RegProbMeas.ext fun E hE ↦ ?_
  simp only [Hom.comp_def, RegProbMeas.toMeasure_bind]
  have hν : AEMeasurable (fun y : X ↦ (ν.toContinuousMap y : Measure Y)) (μ w : Measure X) :=
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ ν.measurable_eval_ennreal hs).aemeasurable
  have hξ : AEMeasurable (fun y : Y ↦ (ξ.toContinuousMap y : Measure Z))
      ((μ w : Measure X).bind fun y ↦ (ν.toContinuousMap y : Measure Y)) :=
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ ξ.measurable_eval_ennreal hs).aemeasurable
  rw [Measure.bind_bind hν hξ]
  rfl

/-- Category structure on `CompHausStoch` with Giry-monad composition of continuous stochastic
maps (Theorem 4.102). -/
noncomputable instance instCategory : CategoryTheory.Category CompHausStoch.{u} where
  Hom := Hom
  id := CompHausStoch.id
  comp μ ν := Hom.comp ν μ
  id_comp {X Y} μ := by
    refine Hom.ext fun x ↦ RegProbMeas.ext fun E hE ↦ ?_
    rw [Hom.comp_def, RegProbMeas.toMeasure_bind, id_def_apply, RegProbMeas.toMeasure_dirac]
    have hmeas : Measurable fun y : X ↦ (μ.toContinuousMap y : Measure Y) :=
      Measure.measurable_of_measurable_coe _ fun s hs ↦ μ.measurable_eval_ennreal hs
    rw [Measure.dirac_bind hmeas x]
    rfl
  comp_id {X Y} μ := by
    refine Hom.ext fun x ↦ RegProbMeas.ext fun E hE ↦ ?_
    rw [Hom.comp_def, RegProbMeas.toMeasure_bind]
    change ((μ x : Measure Y).bind Measure.dirac) E = _
    rw [Measure.bind_dirac]
  assoc μ ν ξ := comp_assoc ξ ν μ

/-- Coercion from a morphism `μ : X ⟶ Y` in `CompHausStoch` to `X → RegProbMeas Y`. -/
instance {X Y : CompHausStoch.{u}} : CoeFun (X ⟶ Y) (fun _ ↦ X → RegProbMeas Y) :=
  ⟨fun f ↦ DFunLike.coe (F := Hom X Y) f⟩

/-- Extensionality for morphisms in `CompHausStoch`. -/
@[ext]
lemma hom_ext {X Y : CompHausStoch.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  Hom.ext h

@[simp]
lemma id_apply (X : CompHausStoch.{u}) (x : X) : (𝟙 X : X ⟶ X) x = RegProbMeas.dirac x := rfl

@[simp]
lemma comp_apply {X Y Z : CompHausStoch.{u}} (μ : X ⟶ Y) (ν : Y ⟶ Z) (x : X) :
    (μ ≫ ν) x = (μ x).bind ν.toContinuousMap := rfl

/-- Evaluation formula in `ℝ≥0∞` for the composition of stochastic maps
(Equation (4.80)). -/
theorem comp_eval_ennreal {X Y Z : CompHausStoch.{u}} (μ : X ⟶ Y) (ν : Y ⟶ Z) (x : X)
    {E : Set Z} (hE : MeasurableSet E) :
    ((μ ≫ ν) x : Measure Z) E = ∫⁻ y, (ν y : Measure Z) E ∂(μ x : Measure Y) :=
  RegProbMeas.bind_apply_ennreal (μ x) ν.toContinuousMap hE

/-- Evaluation formula in `ℝ` for the composition of stochastic maps
(Equation (4.80)). -/
theorem comp_eval_real {X Y Z : CompHausStoch.{u}} (μ : X ⟶ Y) (ν : Y ⟶ Z) (x : X)
    {E : Set Z} (hE : MeasurableSet E) :
    ((μ ≫ ν) x : Measure Z).real E = ∫ y, (ν y : Measure Z).real E ∂(μ x : Measure Y) :=
  RegProbMeas.bind_apply_real (μ x) ν.toContinuousMap hE

section CompositionProofGap

private lemma exists_mem_open_zero_lt {V : Set unitInterval} (hV : IsOpen V)
    (h0V : (0 : unitInterval) ∈ V) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ y' ∈ V, 0 < (y' : ℝ) ∧ (y' : ℝ) < b := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let y' : unitInterval :=
    ⟨min (δ / 2) (b / 2), le_min (by positivity) (by positivity),
      (min_le_right _ _).trans (by linarith)⟩
  have hy'_mem : y' ∈ V := by
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(y' : ℝ) - (0 : ℝ)| < δ
    rw [sub_zero, abs_of_nonneg y'.2.1]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  exact ⟨y', hy'_mem, lt_min (half_pos hδ_pos) (half_pos hb),
    (min_le_right _ _).trans_lt (half_lt_self hb)⟩

/-- Witness on `Y = Z = unitInterval` (`ν = id`, `E = {0}`, `y₀ = 0`, `ε = 1 / 2`, `K = {0}`,
`U = [0, 1/2)`) showing the sign/absolute-value gap in the regularity argument of
Proposition 4.79 (`states_arXiv_v2.tex`, lines 4604–4633): every open
neighborhood `V` of `0` contains a point `y' ∈ V` satisfying both one-sided bounds
`ν_0(U) - ν_{y'}(U) ≤ ε / 3` and `ν_{y'}(K) - ν_0(K) ≤ ε / 3` (Equation (4.87)),
yet `|ν_0(K) - ν_{y'}(K)| = 1 > ε / 3` and `ν_{y'}(U) - ν_{y'}(K) = 1 > ε`. -/
theorem compositionRegularityProofGap_singleton :
    let Y : CompHausStoch.{0} := CompHausStoch.of unitInterval
    let ν : Y ⟶ Y := 𝟙 Y
    let y₀ : Y := (0 : unitInterval)
    let ε : ℝ := 1 / 2
    let E : Set unitInterval := {0}
    let K : Set unitInterval := {0}
    let U : Set unitInterval := { x : unitInterval | (x : ℝ) < 1 / 2 }
    IsClosed K ∧ IsOpen U ∧ K ⊆ E ∧ E ⊆ U ∧
      (ν y₀ : Measure Y).real U - (ν y₀ : Measure Y).real K < ε / 3 ∧
      ∀ V : Set unitInterval, IsOpen V → y₀ ∈ V →
        ∃ y' ∈ V,
          (ν y₀ : Measure Y).real U - (ν y' : Measure Y).real U ≤ ε / 3 ∧
          (ν y' : Measure Y).real K - (ν y₀ : Measure Y).real K ≤ ε / 3 ∧
          |(ν y₀ : Measure Y).real K - (ν y' : Measure Y).real K| = 1 ∧
          ε / 3 < |(ν y₀ : Measure Y).real K - (ν y' : Measure Y).real K| ∧
          ε < (ν y' : Measure Y).real U - (ν y' : Measure Y).real K := by
  intro Y ν y₀ ε E K U
  have hK : IsClosed K := isClosed_singleton
  have hU : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
  have hEU : E ⊆ U := fun x hx ↦ by
    simp only [E, Set.mem_singleton_iff] at hx; simp [U, hx]
  have hy0_U : (ν y₀ : Measure Y).real U = 1 := by
    rw [id_apply, RegProbMeas.toMeasure_dirac, measureReal_def,
      Measure.dirac_apply' _ hU.measurableSet, Set.indicator_of_mem (by simp [U, y₀])]; simp
  have hy0_K : (ν y₀ : Measure Y).real K = 1 := by
    rw [id_apply, RegProbMeas.toMeasure_dirac, measureReal_def,
      Measure.dirac_apply' _ hK.measurableSet, Set.indicator_of_mem (by simp [K, y₀])]; simp
  refine ⟨hK, hU, Subset.rfl, hEU, by linarith, fun V hV h0V ↦ ?_⟩
  obtain ⟨y', hy'_mem, hy'_pos, hy'_lt⟩ :=
    exists_mem_open_zero_lt hV h0V (b := 1 / 2) (by norm_num) (by norm_num)
  have hy'_ne0 : y' ≠ y₀ := fun h ↦ by
    have hv := congrArg Subtype.val h; change (y' : ℝ) = 0 at hv; linarith
  have hy'_U : (ν y' : Measure Y).real U = 1 := by
    rw [id_apply, RegProbMeas.toMeasure_dirac, measureReal_def,
      Measure.dirac_apply' _ hU.measurableSet, Set.indicator_of_mem hy'_lt]; simp
  have hy'_K : (ν y' : Measure Y).real K = 0 := by
    rw [id_apply, RegProbMeas.toMeasure_dirac, measureReal_def,
      Measure.dirac_apply' _ hK.measurableSet,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy'_ne0)]; simp
  refine ⟨y', hy'_mem, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hy0_U, hy0_K, hy'_U, hy'_K, ε] <;> norm_num

/-- Dual witness on `Y = Z = unitInterval` (`ν = id`, `E = (0, 1]`, `y₀ = 0`, `ε = 1 / 2`,
`K = ∅`, `U = (0, 1]`): every open neighborhood `V` of `0` contains `y' ∈ V` satisfying both
one-sided bounds in (Equation (4.87)), yet `|ν_{y'}(U) - ν_0(U)| = 1 > ε / 3` and
`ν_{y'}(U) - ν_{y'}(K) = 1 > ε`. -/
theorem compositionRegularityProofGap_Ioc :
    let Y : CompHausStoch.{0} := CompHausStoch.of unitInterval
    let ν : Y ⟶ Y := 𝟙 Y
    let y₀ : Y := (0 : unitInterval)
    let ε : ℝ := 1 / 2
    let E : Set unitInterval := { x : unitInterval | (0 : ℝ) < x }
    let K : Set unitInterval := ∅
    let U : Set unitInterval := { x : unitInterval | (0 : ℝ) < x }
    IsClosed K ∧ IsOpen U ∧ K ⊆ E ∧ E ⊆ U ∧
      (ν y₀ : Measure Y).real U - (ν y₀ : Measure Y).real K < ε / 3 ∧
      ∀ V : Set unitInterval, IsOpen V → y₀ ∈ V →
        ∃ y' ∈ V,
          (ν y₀ : Measure Y).real U - (ν y' : Measure Y).real U ≤ ε / 3 ∧
          (ν y' : Measure Y).real K - (ν y₀ : Measure Y).real K ≤ ε / 3 ∧
          |(ν y' : Measure Y).real U - (ν y₀ : Measure Y).real U| = 1 ∧
          ε / 3 < |(ν y' : Measure Y).real U - (ν y₀ : Measure Y).real U| ∧
          ε < (ν y' : Measure Y).real U - (ν y' : Measure Y).real K := by
  intro Y ν y₀ ε E K U
  have hK : IsClosed K := isClosed_empty
  have hU : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
  have hy0_U : (ν y₀ : Measure Y).real U = 0 := by
    rw [id_apply, RegProbMeas.toMeasure_dirac, measureReal_def,
      Measure.dirac_apply' _ hU.measurableSet, Set.indicator_of_notMem (by simp [U, y₀])]; simp
  have hy0_K : (ν y₀ : Measure Y).real K = 0 := by simp [K]
  refine ⟨hK, hU, Set.empty_subset _, Subset.rfl, by linarith, fun V hV h0V ↦ ?_⟩
  obtain ⟨y', hy'_mem, hy'_pos, _⟩ :=
    exists_mem_open_zero_lt hV h0V (b := 1) zero_lt_one le_rfl
  have hy'_U : (ν y' : Measure Y).real U = 1 := by
    rw [id_apply, RegProbMeas.toMeasure_dirac, measureReal_def,
      Measure.dirac_apply' _ hU.measurableSet, Set.indicator_of_mem hy'_pos]; simp
  have hy'_K : (ν y' : Measure Y).real K = 0 := by simp [K]
  refine ⟨y', hy'_mem, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hy0_U, hy0_K, hy'_U, hy'_K, ε] <;> norm_num

end CompositionProofGap

section DeltaFunctor

/-- The canonical Dirac embedding functor `δ : CompHaus ⥤ CompHausStoch`, sending a compact
Hausdorff space `X` to `deltaObj X` and a continuous map `f : X ⟶ Y` to `diracStoch f`
(Theorem 4.102). -/
noncomputable def deltaFunctor : CompHaus.{u} ⥤ CompHausStoch.{u} where
  obj X := deltaObj X
  map {X Y} f :=
    diracStoch (X := deltaObj X) (Y := deltaObj Y)
      ⟨(ConcreteCategory.hom f : X → Y), (ConcreteCategory.hom f).continuous⟩
  map_id _ := Hom.ext fun _ ↦ rfl
  map_comp {X Y Z} f g :=
    (diracStoch_comp
      (X := deltaObj X) (Y := deltaObj Y) (Z := deltaObj Z)
      ⟨(ConcreteCategory.hom f : X → Y), (ConcreteCategory.hom f).continuous⟩
      ⟨(ConcreteCategory.hom g : Y → Z), (ConcreteCategory.hom g).continuous⟩).symm

/-- Unfolding formula for the object action of `deltaFunctor`. -/
lemma deltaFunctor_obj (X : CompHaus.{u}) : deltaFunctor.obj X = deltaObj X := rfl

/-- Unfolding formula for the morphism action of `deltaFunctor`. -/
lemma deltaFunctor_map_apply {X Y : CompHaus.{u}} (f : X ⟶ Y) (x : X) :
    (deltaFunctor.map f) x = RegProbMeas.dirac (Y := deltaObj Y) (f x) := rfl

/-- The Dirac functor `deltaFunctor : CompHaus ⥤ CompHausStoch` is faithful
(Theorem 4.102). -/
instance instFaithfulDeltaFunctor : deltaFunctor.{u}.Faithful where
  map_injective {X Y} f g h := by
    ext x
    by_contra hne
    obtain ⟨U, V, hU, -, hfx, hgx, hdisj⟩ := t2_separation hne
    let U' : Set (deltaObj Y) := U
    let fx : deltaObj Y := f x
    let gx : deltaObj Y := g x
    have hU_meas : MeasurableSet U' := IsOpen.measurableSet (α := deltaObj Y) hU
    have hfx_eq : RegProbMeas.dirac fx = RegProbMeas.dirac gx :=
      congrArg (fun φ : deltaObj X ⟶ deltaObj Y ↦ φ x) h
    have h_eval := congrArg (fun ρ : RegProbMeas (deltaObj Y) ↦ (ρ : Measure (deltaObj Y)) U')
      hfx_eq
    have hfU : (RegProbMeas.dirac fx : Measure (deltaObj Y)) U' = 1 := by
      rw [RegProbMeas.toMeasure_dirac, Measure.dirac_apply' _ hU_meas,
        Set.indicator_of_mem (show fx ∈ U' from hfx), Pi.one_apply]
    have hgU : (RegProbMeas.dirac gx : Measure (deltaObj Y)) U' = 0 := by
      have hgx_not : gx ∉ U' := Set.disjoint_right.mp hdisj hgx
      rw [RegProbMeas.toMeasure_dirac, Measure.dirac_apply' _ hU_meas,
        Set.indicator_of_notMem hgx_not]
    rw [hfU, hgU] at h_eval
    exact one_ne_zero h_eval

/-- The Dirac functor `deltaFunctor : CompHaus.{u} ⥤ CompHausStoch.{u}` is not full, witnessed by
the uniform coin-flip morphism `CompHaus.of (ULift PUnit) ⇝ CompHaus.of (ULift (Fin 2))` sending
the point to `(1 / 2) δ₀ + (1 / 2) δ₁` (Theorem 4.102). -/
theorem deltaFunctor_not_full : ¬ deltaFunctor.{u}.Full := by
  intro hfull
  let X₀ : CompHausStoch.{u} := deltaObj (CompHaus.of (ULift.{u} PUnit))
  let Y₀ : CompHausStoch.{u} := deltaObj (CompHaus.of (ULift.{u} (Fin 2)))
  let z0 : Y₀ := ULift.up (0 : Fin 2)
  let z1 : Y₀ := ULift.up (1 : Fin 2)
  have hz01 : z0 ≠ z1 := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := congrArg ULift.down h
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  have : Finite Y₀ := inferInstanceAs (Finite (ULift.{u} (Fin 2)))
  have : DiscreteTopology Y₀ := inferInstanceAs (DiscreteTopology (ULift.{u} (Fin 2)))
  let m : Measure Y₀ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac z0 + (1 / 2 : ℝ≥0∞) • Measure.dirac z1
  have hm_prob : IsProbabilityMeasure m := by
    refine ⟨?_⟩
    simp only [m, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hm_reg : m.Regular :=
    regular_of_finite_discrete m
  let halfCoin : RegProbMeas Y₀ := ⟨m.toProbabilityMeasure, hm_reg⟩
  let μ : X₀ ⟶ Y₀ := ⟨ContinuousMap.const X₀ halfCoin⟩
  let f : CompHaus.of (ULift.{u} PUnit) ⟶ CompHaus.of (ULift.{u} (Fin 2)) :=
    deltaFunctor.preimage (X := CompHaus.of (ULift.{u} PUnit))
      (Y := CompHaus.of (ULift.{u} (Fin 2))) μ
  have hf : deltaFunctor.map f = μ :=
    deltaFunctor.map_preimage (X := CompHaus.of (ULift.{u} PUnit))
      (Y := CompHaus.of (ULift.{u} (Fin 2))) μ
  let S0 : Set Y₀ := {z0}
  have h0_meas : MeasurableSet S0 := (isClosed_singleton : IsClosed S0).measurableSet
  let fp : Y₀ := f (ULift.up PUnit.unit)
  have h_at : RegProbMeas.dirac fp = halfCoin :=
    congrArg (fun φ : X₀ ⟶ Y₀ ↦ φ (ULift.up PUnit.unit)) hf
  have h_eval := congrArg (fun ρ : RegProbMeas Y₀ ↦ (ρ : Measure Y₀) S0) h_at
  have h_rhs : (halfCoin : Measure Y₀) S0 = (1 / 2 : ℝ≥0∞) := by
    change m S0 = 1 / 2
    have h10 : z1 ∉ S0 := Set.mem_singleton_iff.not.mpr hz01.symm
    simp only [m, add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' z0 h0_meas, Measure.dirac_apply' z1 h0_meas,
      Set.indicator_of_mem (Set.mem_singleton z0), Set.indicator_of_notMem h10]
    simp
  rw [RegProbMeas.toMeasure_dirac, Measure.dirac_apply' fp h0_meas, h_rhs] at h_eval
  have h_real := congrArg ENNReal.toReal h_eval
  by_cases h0 : fp = z0
  · have hmem : fp ∈ S0 := h0
    rw [Set.indicator_of_mem hmem] at h_real
    norm_num at h_real
  · have hnmem : fp ∉ S0 := h0
    rw [Set.indicator_of_notMem hnmem] at h_real
    norm_num at h_real

end DeltaFunctor

end CompHausStoch

end Papers.arxiv_1708_00091
