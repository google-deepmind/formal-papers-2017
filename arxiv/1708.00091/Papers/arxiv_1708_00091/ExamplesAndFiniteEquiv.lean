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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1708_00091.CompHausStoch
public import Papers.arxiv_1708_00091.GelfandDeterministic

import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.UrysohnsLemma

/-!
# Vague-Convergence Counterexamples, Finite Equivalences, Cubes, and Completeness Bridges

Formalization of Remark 4.142, Example 4.156 (Equation (4.157)), Section 5.1,
and textbook completeness bridges from Sections 2.4 and 4.1–4.2 of
Arthur J. Parzygnat, *"Discrete probabilistic and algebraic dynamics: a stochastic commutative
Gelfand-Naimark Theorem"*, `arXiv:1708.00091v2`
(`states_arXiv_v2.tex`).

## Main declarations

* **Remark 4.142**: `uniformGridPoint`, `uniformGridMeas`,
  `unitIntervalVolume`, `tendsto_uniformGridMeas_vague`, `unitIntervalRat`,
  `uniformGridMeas_rat_eq_one`, `unitIntervalVolume_rat_eq_zero`,
  `not_tendsto_eval_rat_uniformGridMeas`.
* **Example 4.156 (Equation (4.157))**: `gaussianHeatUnnorm`, `gaussianHeatNormConst`,
  `gaussianHeatDensity`, `gaussianHeatMeasure`, `gaussianApproxMeas`,
  `tendsto_gaussianApproxMeas_vague`, `negOneOneIrrat`, `gaussianApproxMeas_irrat_eq_zero`,
  `gaussianHeatMeasure_irrat_eq_one`, `RegProbMeas.toComplexReg`,
  `one_le_tv_gaussianApproxMeas_sub_heat`, `not_tendsto_tv_gaussianApproxMeas`.
* **Section 5.1**: `finite_characterSpace_of_finiteDimensional`,
  `finiteCommCStarEquivFun`, `finSetFunOpEquivFdcCAlg`, `finSetStochOpEquivFdcCAlgPos`,
  `discreteCompHaus`, `finSetFunToCompHaus`, `stochHomToCompHausStoch`,
  `finSetStochToCompHausStoch`, `classicalCube_left_face`, `classicalCube_top_face_iso`,
  `quantumCube_top_face`, `quantumCube_bottom_face`, `quantumCube_left_face`,
  `quantumCube_right_face`, `quantumCube_front_face`, `quantumCube_back_face`,
  `StateEvolutionCat`, `stateEquivUnitalCPHom`, `stateEvolutionObjEquiv`,
  `stateEvolutionHom_comm`, `stateEvolutionHomEquiv`.
* **Textbook completeness bridges**: `unique_cstarNorm_matrix`,
  `unique_cstarNorm_matrix_starAlgEquiv`, `monotone_convergence_borel`,
  `complexMeasure_totalVariation_norm_core`, `complexReg_totalVariation_norm_eq`,
  `complexReg_completeSpace`.

## Source correspondence

* `states_arXiv_v2.tex`:
  * Section 2.4 (lines 1661–1678): `unique_cstarNorm_matrix`, `unique_cstarNorm_matrix_starAlgEquiv`
  * Section 4.1 (lines 3803–3843): `monotone_convergence_borel`,
    `complexMeasure_totalVariation_norm_core`
  * Section 4.2 (lines 4071–4078): `complexReg_totalVariation_norm_eq`, `complexReg_completeSpace`
  * Section 4.5 (Remark 4.142, lines 5328–5360): `uniformGridMeas`,
    `unitIntervalVolume`, `tendsto_uniformGridMeas_vague`, `unitIntervalRat`,
    `uniformGridMeas_rat_eq_one`, `unitIntervalVolume_rat_eq_zero`
  * Section 4.5 (Example 4.156, Equation (4.157), lines 5493–5623): `gaussianHeatUnnorm`,
    `gaussianHeatNormConst`, `gaussianHeatDensity`, `gaussianHeatMeasure`, `gaussianApproxMeas`,
    `tendsto_gaussianApproxMeas_vague`, `negOneOneIrrat`, `gaussianApproxMeas_irrat_eq_zero`,
    `gaussianHeatMeasure_irrat_eq_one`, `not_tendsto_tv_gaussianApproxMeas`
  * Section 5.1 (lines 5831–5958):
    `finite_characterSpace_of_finiteDimensional`, `finSetFunOpEquivFdcCAlg`,
    `finSetStochOpEquivFdcCAlgPos`, `finSetFunToCompHaus`, `finSetStochToCompHausStoch`,
    `classicalCube_left_face`, `classicalCube_top_face_iso`, quantum cube face commutativities,
    `StateEvolutionCat`, `stateEvolutionObjEquiv`, `stateEvolutionHom_comm`,
    `stateEvolutionHomEquiv`

-/

@[expose] public section

noncomputable section

open CategoryTheory Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_1708_00091

universe u

/-! ### Textbook completeness bridges (Sections 2.4, 4.1, 4.2) -/

section TextbookBridges

/-- Uniqueness of the $C^*$-algebra norm on $M_n(\mathcal{A})$ (`states_arXiv_v2.tex`,
lines 1661–1678): any $*$-isomorphism from `CStarMatrix n n A` to a unital $C^*$-algebra `B` is
an isometry. -/
theorem unique_cstarNorm_matrix {n A B : Type*} [Fintype n]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B]
    (e : CStarMatrix n n A ≃⋆ₐ[ℂ] B) (M : CStarMatrix n n A) : ‖e M‖ = ‖M‖ :=
  StarAlgEquiv.norm_map e M

/-- Any two unital $C^*$-algebra models $*$-isomorphic to the $*$-algebra `Matrix n n A` induce
the exact same norm on every matrix (`states_arXiv_v2.tex`, lines 1661–1678). -/
theorem unique_cstarNorm_matrix_starAlgEquiv {n A B₁ B₂ : Type*} [Fintype n]
    [CStarAlgebra A] [CStarAlgebra B₁] [CStarAlgebra B₂]
    (e₁ : Matrix n n A ≃⋆ₐ[ℂ] B₁) (e₂ : Matrix n n A ≃⋆ₐ[ℂ] B₂) (M : Matrix n n A) :
    ‖e₁ M‖ = ‖e₂ M‖ := by
  have h := StarAlgEquiv.norm_map (e₁.symm.trans e₂) (e₁ M)
  simpa using h.symm

/-- Monotone Convergence Theorem (`states_arXiv_v2.tex`, lines 3803–3817): for an increasing
sequence `φ : ℕ → Y → ℝ≥0∞` of measurable functions on a measurable space `Y`, the pointwise limit
`⨆ n, φ n` is measurable and `∫⁻ y, ⨆ n, φ n y ∂μ = ⨆ n, ∫⁻ y, φ n y ∂μ` (with `Tendsto`
convergence). -/
theorem monotone_convergence_borel {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {φ : ℕ → Y → ℝ≥0∞} (hmeas : ∀ n, Measurable (φ n)) (hmono : Monotone φ) :
    Measurable (fun y ↦ ⨆ n, φ n y) ∧
      Tendsto (fun n ↦ ∫⁻ y, φ n y ∂μ) atTop (𝓝 (∫⁻ y, ⨆ n, φ n y ∂μ)) ∧
      ∫⁻ y, ⨆ n, φ n y ∂μ = ⨆ n, ∫⁻ y, φ n y ∂μ := by
  refine ⟨Measurable.iSup hmeas, ?_, lintegral_iSup hmeas hmono⟩
  rw [lintegral_iSup hmeas hmono]
  exact tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono (hmono hmn)

/-- The space $\mathbb{C}\mathrm{Meas}(Y)$ of all complex Borel measures equipped with the total
variation norm $\mu \mapsto |\mu|(Y)$ is a normed complex vector space (`states_arXiv_v2.tex`,
Section 4.1, lines 3831–3843). -/
theorem complexMeasure_totalVariation_norm_core (Y : Type*) [MeasurableSpace Y] :
    @NormedSpace.Core ℂ (ComplexMeasure Y) _ _ _ ⟨fun μ ↦ μ.variation.real Set.univ⟩ := by
  let _ : Norm (ComplexMeasure Y) := ⟨fun μ ↦ μ.variation.real Set.univ⟩
  exact
    { norm_nonneg := fun μ ↦ apply_nonneg PolarDecomp.tvNormSeminorm μ
      norm_eq_zero_iff := fun μ ↦ PolarDecomp.tvNormSeminorm_eq_zero_iff μ
      norm_smul := fun c μ ↦ map_smul_eq_mul PolarDecomp.tvNormSeminorm c μ
      norm_triangle := fun μ ν ↦ PolarDecomp.tvNormSeminorm.add_le' μ ν }

/-- On regular complex Borel measures $\mathbb{C}\mathrm{Reg}(Y)$, the operator norm of
`ComplexRadon.toDualLinearIsometryEquiv μ` on `C(Y, ℂ)` equals the total variation norm `|μ|(Y)`
(`states_arXiv_v2.tex`, Section 4.2, lines 4071–4078). -/
theorem complexReg_totalVariation_norm_eq {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : VectorMeasure.regularSubmodule Y ℂ) :
    ‖ComplexRadon.toDualLinearIsometryEquiv μ‖ =
      (μ : ComplexMeasure Y).variation.real Set.univ := by
  rw [(ComplexRadon.toDualLinearIsometryEquiv (X := Y)).norm_map,
    VectorMeasure.regularSubmodule.norm_def]

/-- The space $\mathbb{C}\mathrm{Reg}(Y)$ of regular complex Borel measures equipped with the
total variation norm is a Banach space for every compact Hausdorff space $Y$
(`states_arXiv_v2.tex`, lines 4071–4078). -/
theorem complexReg_completeSpace (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    CompleteSpace (VectorMeasure.regularSubmodule Y ℂ) :=
  ((ComplexRadon.toDualLinearIsometryEquiv (X := Y)).isometry.isUniformInducing.completeSpace_congr
    (ComplexRadon.toDualLinearIsometryEquiv (X := Y)).surjective).mpr inferInstance

end TextbookBridges

/-! ### Embedding `RegProbMeas` into `VectorMeasure.regularSubmodule` -/

section ComplexRegEmbed

/-- Embed a regular Borel probability measure on `Y` into `VectorMeasure.regularSubmodule Y ℂ`
via `μ ↦ μ.withDensityᵥ 1`. -/
def RegProbMeas.toComplexReg {Y : Type*} [TopologicalSpace Y] [R1Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : RegProbMeas Y) :
    VectorMeasure.regularSubmodule Y ℂ :=
  ⟨(μ : Measure Y).withDensityᵥ (fun _ ↦ (1 : ℂ)), by
    rw [VectorMeasure.mem_regularSubmodule, Measure.variation_withDensityᵥ_one]
    exact μ.2⟩

/-- Evaluation of `RegProbMeas.toComplexReg μ` on a measurable set `E` yields `(μ.real E : ℂ)`. -/
theorem RegProbMeas.toComplexReg_apply {Y : Type*} [TopologicalSpace Y] [R1Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : RegProbMeas Y) {E : Set Y} (hE : MeasurableSet E) :
    ((μ.toComplexReg : VectorMeasure.regularSubmodule Y ℂ) : ComplexMeasure Y) E =
      ((μ : Measure Y).real E : ℂ) := by
  change ((μ : Measure Y).withDensityᵥ (fun _ ↦ (1 : ℂ))) E = _
  rw [withDensityᵥ_apply (integrable_const _) hE, setIntegral_const, Complex.real_smul, mul_one]

end ComplexRegEmbed

section FiniteMeasureSumHelpers

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_and_integral_finset_sum_measure {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {μ : ι → Measure α} {f : α → E}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    have hfa : Integrable f (μ a) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hints⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hfa.add_measure hfs, (integral_add_measure hfa hfs).trans (congrArg _ hints)⟩

private lemma integral_finset_sum_measure {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {μ : ι → Measure α} {f : α → E}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) :=
  (integrable_and_integral_finset_sum_measure hf).2

end FiniteMeasureSumHelpers

/-! ### Remark 4.142: uniform grid on `[0, 1]` -/

section UniformGridExample

/-- The `k`-th right-endpoint grid point `(k + 1) / n` in `[0, 1]` for `0 < n`. -/
def uniformGridPoint (n : ℕ) (hn : 0 < n) (k : Fin n) : unitInterval :=
  ⟨((k.1 + 1 : ℕ) : ℝ) / n, by positivity, by
    rw [div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast k.isLt⟩

@[simp]
lemma uniformGridPoint_coe (n : ℕ) (hn : 0 < n) (k : Fin n) :
    (uniformGridPoint n hn k : ℝ) = ((k.1 + 1 : ℕ) : ℝ) / n := rfl

/-- The uniform sum of Dirac point masses
$\mu_n = \frac{1}{n} \sum_{k=1}^{n} \delta_{k/n}$ on $[0, 1]$ (Remark 4.142). -/
def uniformGridMeas (n : ℕ) (hn : 0 < n) : RegProbMeas unitInterval :=
  have : IsProbabilityMeasure
      ((1 / (n : ℝ≥0∞)) • ∑ k : Fin n, Measure.dirac (uniformGridPoint n hn k)) := by
    refine ⟨?_⟩
    rw [smul_apply, measure_finset_sum_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul,
      one_div]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)
  ⟨((1 / (n : ℝ≥0∞)) • ∑ k : Fin n, Measure.dirac (uniformGridPoint n hn k)).toProbabilityMeasure,
    inferInstance⟩

/-- Underlying measure formula for `uniformGridMeas`. -/
theorem toMeasure_uniformGridMeas (n : ℕ) (hn : 0 < n) :
    (uniformGridMeas n hn : Measure unitInterval) =
      (1 / (n : ℝ≥0∞)) • ∑ k : Fin n, Measure.dirac (uniformGridPoint n hn k) := rfl

/-- The standard Lebesgue probability measure on `[0, 1]` as a `RegProbMeas unitInterval`
(Remark 4.142). -/
def unitIntervalVolume : RegProbMeas unitInterval :=
  ⟨(volume : Measure unitInterval).toProbabilityMeasure, inferInstance⟩

@[simp]
theorem toMeasure_unitIntervalVolume :
    (unitIntervalVolume : Measure unitInterval) = (volume : Measure unitInterval) := rfl

/-- Integration of a continuous complex function against `uniformGridMeas n hn`. -/
theorem integral_uniformGridMeas (n : ℕ) (hn : 0 < n) (φ : C(unitInterval, ℂ)) :
    ∫ x, φ x ∂(uniformGridMeas n hn : Measure unitInterval) =
      ((1 / (n : ℝ)) : ℝ) • ∑ k : Fin n, φ (uniformGridPoint n hn k) := by
  rw [toMeasure_uniformGridMeas, integral_smul_measure]
  have htoReal : (1 / (n : ℝ≥0∞)).toReal = (1 / (n : ℝ)) := by simp
  rw [htoReal]
  congr 1
  rw [integral_finset_sum_measure (fun k _ ↦ φ.integrable _)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_dirac φ (uniformGridPoint n hn k)

private lemma integral_unitIntervalVolume_eq_intervalIntegral (φ : C(unitInterval, ℂ)) :
    ∫ x, φ x ∂(unitIntervalVolume : Measure unitInterval) =
      ∫ x in (0 : ℝ)..1, φ (Set.projIcc (0 : ℝ) 1 zero_le_one x) := by
  let g : ℝ → ℂ := fun x ↦ φ (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hcomp : ∫ x : unitInterval, φ x ∂volume = ∫ x : unitInterval, g x ∂volume := by
    congr 1; ext x
    change φ x = φ (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    rw [Set.projIcc_of_mem zero_le_one x.2]
  rw [toMeasure_unitIntervalVolume, hcomp,
    unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe g,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- The uniform Dirac grid sequence `μ_{n+1}` converges to Lebesgue measure on `[0, 1]` in the
vague topology (Remark 4.142). -/
theorem tendsto_uniformGridMeas_vague :
    Tendsto (fun n : ℕ ↦ uniformGridMeas (n + 1) (Nat.succ_pos n))
      atTop (𝓝 unitIntervalVolume) := by
  rw [RegProbMeas.tendsto_iff_forall_integral_tendsto]
  intro φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hm_lt : (1 : ℝ) / m < δ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
  let g : ℝ → ℂ := fun x ↦ φ (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hg_cont : Continuous g := φ.continuous.comp continuous_projIcc
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / m
  have ha0 : a 0 = 0 := by simp [a]
  have ham : a m = 1 := by simp [a, hm_pos.ne']
  have ha_sub (k : ℕ) : a (k + 1) - a k = 1 / m := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have ha_le (k : ℕ) : a k ≤ a (k + 1) := by linarith [ha_sub k, show (0 : ℝ) < 1 / m by positivity]
  have hint_split :
      ∫ x in (0 : ℝ)..1, g x = ∑ k ∈ Finset.range m, ∫ x in a k..a (k + 1), g x := by
    rw [← ha0, ← ham]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hg_cont.intervalIntegrable _ _)).symm
  have hgrid_sum :
      ∫ x, φ x ∂(uniformGridMeas m (Nat.succ_pos n) : Measure unitInterval) =
        ∑ k ∈ Finset.range m, ∫ _ in a k..a (k + 1), g (a (k + 1)) := by
    rw [integral_uniformGridMeas, Finset.smul_sum]
    have hstep :
        ∑ k : Fin m, ((1 / (m : ℝ)) : ℝ) • φ (uniformGridPoint m (Nat.succ_pos n) k) =
          ∑ k : Fin m, ((1 / (m : ℝ)) : ℝ) • g (a (k.1 + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have hmem : a (k.1 + 1) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [show a (k.1 + 1) = ((k.1 + 1 : ℕ) : ℝ) / m by simp [a], div_le_one hm_pos]
        exact_mod_cast k.isLt
      change φ (uniformGridPoint m (Nat.succ_pos n) k) =
        φ (Set.projIcc (0 : ℝ) 1 zero_le_one (a (k.1 + 1)))
      rw [Set.projIcc_of_mem zero_le_one hmem]; rfl
    rw [hstep, Fin.sum_univ_eq_sum_range (fun k ↦ ((1 / (m : ℝ)) : ℝ) • g (a (k + 1)))]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, ha_sub k]
  rw [dist_eq_norm, integral_unitIntervalVolume_eq_intervalIntegral, hgrid_sum, hint_split,
    ← Finset.sum_sub_distrib]
  have hterm (k : ℕ) (hk : k ∈ Finset.range m) :
      ‖(∫ _ in a k..a (k + 1), g (a (k + 1))) - (∫ x in a k..a (k + 1), g x)‖ ≤
        (ε / 2) * (1 / m) := by
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hg_cont.intervalIntegrable _ _)]
    have hbd : ∀ x ∈ Set.uIoc (a k) (a (k + 1)), ‖g (a (k + 1)) - g x‖ ≤ ε / 2 := by
      intro x hx
      rw [Set.uIoc_of_le (ha_le k)] at hx
      have hxk : a (k + 1) ≤ 1 := by
        have hk' : k + 1 ≤ m := Finset.mem_range.mp hk
        rw [show a (k + 1) = ((k + 1 : ℕ) : ℝ) / m by simp [a], div_le_one hm_pos]
        exact_mod_cast hk'
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(by positivity : (0 : ℝ) ≤ a k).trans hx.1.le, hx.2.trans hxk⟩
      have ha_mem : a (k + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hxk⟩
      have hdist : dist (Set.projIcc (0 : ℝ) 1 zero_le_one (a (k + 1)))
          (Set.projIcc (0 : ℝ) 1 zero_le_one x) < δ := by
        rw [Set.projIcc_of_mem zero_le_one ha_mem, Set.projIcc_of_mem zero_le_one hx_mem,
          Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
        linarith [hx.1, ha_sub k, hm_lt]
      simpa [g, dist_eq_norm] using (hδ hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr (ha_le k)), ha_sub k] at hnorm
  calc
    ‖∑ k ∈ Finset.range m,
        ((∫ _ in a k..a (k + 1), g (a (k + 1))) - ∫ x in a k..a (k + 1), g x)‖
      ≤ ∑ k ∈ Finset.range m,
        ‖(∫ _ in a k..a (k + 1), g (a (k + 1))) - ∫ x in a k..a (k + 1), g x‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range m, (ε / 2) * (1 / m) := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hm_pos.ne']
    _ < ε := half_lt_self hε

/-- The rational subset $\mathbb{Q} \cap [0, 1]$ inside `unitInterval`
(Remark 4.142). -/
def unitIntervalRat : Set unitInterval :=
  { x | (x : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) }

/-- `unitIntervalRat` is countable. -/
theorem unitIntervalRat_countable : unitIntervalRat.Countable :=
  (Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective

/-- `unitIntervalRat` is a Borel measurable subset of `unitInterval`. -/
theorem measurableSet_unitIntervalRat : MeasurableSet unitIntervalRat :=
  unitIntervalRat_countable.measurableSet

/-- Every uniform grid measure `uniformGridMeas n hn` assigns probability `1` to `ℚ ∩ [0, 1]`
(Remark 4.142). -/
theorem uniformGridMeas_rat_eq_one (n : ℕ) (hn : 0 < n) :
    (uniformGridMeas n hn : Measure unitInterval) unitIntervalRat = 1 := by
  rw [toMeasure_uniformGridMeas, smul_apply, measure_finset_sum_apply]
  have hmem (k : Fin n) : uniformGridPoint n hn k ∈ unitIntervalRat :=
    ⟨((k.1 + 1 : ℕ) : ℚ) / n, by simp [uniformGridPoint_coe]⟩
  simp only [Measure.dirac_apply' _ measurableSet_unitIntervalRat,
    Set.indicator_of_mem (hmem _), Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul, one_div]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

/-- Lebesgue measure on `[0, 1]` assigns probability `0` to `ℚ ∩ [0, 1]`
(Remark 4.142). -/
theorem unitIntervalVolume_rat_eq_zero :
    (unitIntervalVolume : Measure unitInterval) unitIntervalRat = 0 :=
  unitIntervalRat_countable.measure_zero volume

/-- The set-evaluation sequence `n ↦ μ_{n+1}(ℚ ∩ [0, 1])` fails to converge to
`unitIntervalVolume(ℚ ∩ [0, 1])` (Remark 4.142). -/
theorem not_tendsto_eval_rat_uniformGridMeas :
    ¬ Tendsto (fun n : ℕ ↦ (uniformGridMeas (n + 1) (Nat.succ_pos n) : Measure unitInterval)
        unitIntervalRat) atTop
      (𝓝 ((unitIntervalVolume : Measure unitInterval) unitIntervalRat)) := by
  simp_rw [uniformGridMeas_rat_eq_one, unitIntervalVolume_rat_eq_zero]
  intro ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end UniformGridExample

/-! ### Example 4.156 (Equation (4.157)): Gaussian heat distribution on `[-1, 1]` -/

section GaussianHeatExample

/-- Unnormalized Gaussian heat kernel $\exp(-100 x^2)$ (Equation (4.157)). -/
def gaussianHeatUnnorm (x : ℝ) : ℝ :=
  Real.exp (-100 * x ^ 2)

/-- Unfolding formula for `gaussianHeatUnnorm`. -/
lemma gaussianHeatUnnorm_def (x : ℝ) : gaussianHeatUnnorm x = Real.exp (-100 * x ^ 2) := rfl

/-- `gaussianHeatUnnorm` is continuous on `ℝ`. -/
theorem continuous_gaussianHeatUnnorm : Continuous gaussianHeatUnnorm := by
  unfold gaussianHeatUnnorm; fun_prop

/-- `gaussianHeatUnnorm` is strictly positive everywhere. -/
theorem gaussianHeatUnnorm_pos (x : ℝ) : 0 < gaussianHeatUnnorm x :=
  Real.exp_pos _

/-- Normalization constant $\int_{-1}^{1} \exp(-100 y^2)\,dy$ (Equation (4.157)). -/
def gaussianHeatNormConst : ℝ :=
  ∫ y in (-1 : ℝ)..1, gaussianHeatUnnorm y

/-- Unfolding formula for `gaussianHeatNormConst`. -/
lemma gaussianHeatNormConst_def :
    gaussianHeatNormConst = ∫ y in (-1 : ℝ)..1, gaussianHeatUnnorm y := rfl

/-- The Gaussian heat normalization constant on `[-1, 1]` is strictly positive. -/
theorem gaussianHeatNormConst_pos : 0 < gaussianHeatNormConst := by
  have hmono :
      ∫ _ in (-1 : ℝ)..1, Real.exp (-100) ≤ ∫ y in (-1 : ℝ)..1, gaussianHeatUnnorm y := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (continuous_gaussianHeatUnnorm.intervalIntegrable _ _) fun x hx ↦ ?_
    rw [gaussianHeatUnnorm_def]
    apply Real.exp_le_exp.mpr
    have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    linarith
  have hconst : ∫ _ in (-1 : ℝ)..1, Real.exp (-100) = 2 * Real.exp (-100) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hpos : 0 < 2 * Real.exp (-100) := by positivity
  rw [gaussianHeatNormConst_def]; linarith

/-- Normalized Gaussian heat density
$\rho(x) = \exp(-100 x^2) / \int_{-1}^{1} \exp(-100 y^2)\,dy$ (Equation (4.157)). -/
def gaussianHeatDensity (x : ℝ) : ℝ :=
  gaussianHeatUnnorm x / gaussianHeatNormConst

/-- Unfolding formula for `gaussianHeatDensity`. -/
lemma gaussianHeatDensity_def (x : ℝ) :
    gaussianHeatDensity x = gaussianHeatUnnorm x / gaussianHeatNormConst := rfl

/-- `gaussianHeatDensity` is continuous on `ℝ`. -/
theorem continuous_gaussianHeatDensity : Continuous gaussianHeatDensity :=
  continuous_gaussianHeatUnnorm.div_const _

/-- `gaussianHeatDensity` is strictly positive everywhere. -/
theorem gaussianHeatDensity_pos (x : ℝ) : 0 < gaussianHeatDensity x :=
  div_pos (gaussianHeatUnnorm_pos x) gaussianHeatNormConst_pos

/-- The normalized Gaussian heat density integrates to `1` over `[-1, 1]` (Equation (4.157)). -/
theorem integral_gaussianHeatDensity :
    ∫ x in (-1 : ℝ)..1, gaussianHeatDensity x = 1 := by
  simp_rw [gaussianHeatDensity_def, intervalIntegral.integral_div, ← gaussianHeatNormConst_def]
  exact div_self gaussianHeatNormConst_pos.ne'

private lemma measurableEmbedding_negOneOne :
    MeasurableEmbedding (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

private lemma measurePreserving_negOneOne :
    MeasurePreserving (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  ⟨continuous_subtype_val.measurable, map_comap_subtype_coe measurableSet_Icc volume⟩

private lemma negOneOneLebesgue_singleton (x : Set.Icc (-1 : ℝ) 1) :
    (Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume) {x} = 0 := by
  rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ hs ↦ measurableEmbedding_negOneOne.measurableSet_image.mpr hs) _
      (measurableSet_singleton x),
    Set.image_singleton, Real.volume_singleton]

/-- The Gaussian heat probability measure $\rho\,d\mu_{\mathrm{Lebesgue}}$ on `[-1, 1]`
(Equation (4.157)). -/
def gaussianHeatMeasure : RegProbMeas (Set.Icc (-1 : ℝ) 1) :=
  have : IsProbabilityMeasure
      ((Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume).withDensity
        fun x ↦ ENNReal.ofReal (gaussianHeatDensity x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      measurePreserving_negOneOne.lintegral_comp_emb measurableEmbedding_negOneOne
        (fun y ↦ ENNReal.ofReal (gaussianHeatDensity y))]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] gaussianHeatDensity :=
      ae_of_all _ fun x ↦ (gaussianHeatDensity_pos x).le
    have hint : IntegrableOn gaussianHeatDensity (Set.Icc (-1 : ℝ) 1) volume :=
      continuous_gaussianHeatDensity.integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_gaussianHeatDensity,
      ENNReal.ofReal_one]
  ⟨((Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume).withDensity
      fun x ↦ ENNReal.ofReal (gaussianHeatDensity x)).toProbabilityMeasure, inferInstance⟩

/-- Underlying measure formula for `gaussianHeatMeasure`. -/
theorem toMeasure_gaussianHeatMeasure :
    (gaussianHeatMeasure : Measure (Set.Icc (-1 : ℝ) 1)) =
      (Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume).withDensity
        fun x ↦ ENNReal.ofReal (gaussianHeatDensity x) := rfl

/-- Integration of a continuous complex function against `gaussianHeatMeasure` equals the
weighted interval integral on `[-1, 1]`. -/
theorem integral_gaussianHeatMeasure (φ : C(Set.Icc (-1 : ℝ) 1, ℂ)) :
    ∫ x, φ x ∂(gaussianHeatMeasure : Measure (Set.Icc (-1 : ℝ) 1)) =
      ∫ x in (-1 : ℝ)..1,
        (gaussianHeatDensity x : ℂ) * φ (Set.projIcc (-1 : ℝ) 1 (by norm_num) x) := by
  have hmeas : Measurable fun x : Set.Icc (-1 : ℝ) 1 ↦ ENNReal.ofReal (gaussianHeatDensity x) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_gaussianHeatDensity.comp continuous_subtype_val).measurable
  rw [toMeasure_gaussianHeatMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let g : ℝ → ℂ := fun x ↦
    (gaussianHeatDensity x : ℂ) * φ (Set.projIcc (-1 : ℝ) 1 (by norm_num) x)
  have hfn :
      ∫ x : Set.Icc (-1 : ℝ) 1, (ENNReal.ofReal (gaussianHeatDensity x)).toReal • φ x
          ∂(Measure.comap Subtype.val volume) =
        ∫ x : Set.Icc (-1 : ℝ) 1, g x ∂(Measure.comap Subtype.val volume) := by
    congr 1; ext x
    change (ENNReal.ofReal (gaussianHeatDensity x)).toReal • φ x =
      (gaussianHeatDensity x : ℂ) * φ (Set.projIcc (-1 : ℝ) 1 (by norm_num) x)
    rw [ENNReal.toReal_ofReal (gaussianHeatDensity_pos x).le,
      Set.projIcc_of_mem (by norm_num) x.2, Complex.real_smul]
  rw [hfn, measurePreserving_negOneOne.integral_comp measurableEmbedding_negOneOne g,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]

/-- The `k`-th subinterval midpoint $-1 + \frac{2k + 1}{n} \in [-1, 1]$ (Equation (4.157)). -/
def gaussianApproxPoint (n : ℕ) (hn : 0 < n) (k : Fin n) : Set.Icc (-1 : ℝ) 1 :=
  ⟨-1 + (2 * (k.1 : ℝ) + 1) / n, by
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnn : 0 ≤ (2 * (k.1 : ℝ) + 1) / n := by positivity
    linarith, by
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk : (k.1 : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hle : (2 * (k.1 : ℝ) + 1) / n ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
    linarith⟩

@[simp]
lemma gaussianApproxPoint_coe (n : ℕ) (hn : 0 < n) (k : Fin n) :
    (gaussianApproxPoint n hn k : ℝ) = -1 + (2 * (k.1 : ℝ) + 1) / n := rfl

/-- The `k`-th subinterval weight $\int_{-1 + 2k/n}^{-1 + 2(k+1)/n} \rho(x)\,dx$
(Equation (4.157)). -/
def gaussianApproxWeight (n : ℕ) (k : Fin n) : ℝ :=
  ∫ x in (-1 + 2 * (k.1 : ℝ) / n)..(-1 + 2 * ((k.1 + 1 : ℕ) : ℝ) / n), gaussianHeatDensity x

/-- Each subinterval weight `gaussianApproxWeight n k` is nonnegative. -/
theorem gaussianApproxWeight_nonneg (n : ℕ) (hn : 0 < n) (k : Fin n) :
    0 ≤ gaussianApproxWeight n k := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : -1 + 2 * (k.1 : ℝ) / n ≤ -1 + 2 * ((k.1 + 1 : ℕ) : ℝ) / n := by
    have : (k.1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k.1
    gcongr
  exact intervalIntegral.integral_nonneg hle fun x _ ↦ (gaussianHeatDensity_pos x).le

/-- The subinterval weights `gaussianApproxWeight n k` sum to `1`. -/
theorem sum_gaussianApproxWeight (n : ℕ) (hn : 0 < n) :
    ∑ k : Fin n, gaussianApproxWeight n k = 1 := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : ℕ → ℝ := fun k ↦ -1 + 2 * (k : ℝ) / n
  have ha0 : a 0 = -1 := by simp [a]
  have han : a n = 1 := by simp only [a]; field_simp [hpos.ne']; ring
  have hstep :
      ∑ k : Fin n, gaussianApproxWeight n k =
        ∑ k : Fin n, ∫ x in a k.1..a (k.1 + 1), gaussianHeatDensity x :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hstep, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in a k..a (k + 1), gaussianHeatDensity x),
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ continuous_gaussianHeatDensity.intervalIntegrable _ _), ha0, han,
    integral_gaussianHeatDensity]

/-- The midpoint convex-sum Dirac approximation
$\mu_n = \sum_{k=1}^n \left(\int_{-1+2(k-1)/n}^{-1+2k/n} \rho(x)\,dx\right)\delta_{-1+(2k-1)/n}$
on `[-1, 1]` (Equation (4.157)). -/
def gaussianApproxMeas (n : ℕ) (hn : 0 < n) : RegProbMeas (Set.Icc (-1 : ℝ) 1) :=
  have : IsProbabilityMeasure
      (∑ k : Fin n, ENNReal.ofReal (gaussianApproxWeight n k) •
        Measure.dirac (gaussianApproxPoint n hn k)) := by
    refine ⟨?_⟩
    rw [measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ gaussianApproxWeight_nonneg n hn k),
      sum_gaussianApproxWeight n hn, ENNReal.ofReal_one]
  ⟨(∑ k : Fin n, ENNReal.ofReal (gaussianApproxWeight n k) •
      Measure.dirac (gaussianApproxPoint n hn k)).toProbabilityMeasure, inferInstance⟩

/-- Underlying measure formula for `gaussianApproxMeas`. -/
theorem toMeasure_gaussianApproxMeas (n : ℕ) (hn : 0 < n) :
    (gaussianApproxMeas n hn : Measure (Set.Icc (-1 : ℝ) 1)) =
      ∑ k : Fin n,
        ENNReal.ofReal (gaussianApproxWeight n k) • Measure.dirac (gaussianApproxPoint n hn k) :=
  rfl

/-- Integration of a continuous complex function against `gaussianApproxMeas n hn`. -/
theorem integral_gaussianApproxMeas (n : ℕ) (hn : 0 < n) (φ : C(Set.Icc (-1 : ℝ) 1, ℂ)) :
    ∫ x, φ x ∂(gaussianApproxMeas n hn : Measure (Set.Icc (-1 : ℝ) 1)) =
      ∑ k : Fin n, (gaussianApproxWeight n k : ℂ) * φ (gaussianApproxPoint n hn k) := by
  rw [toMeasure_gaussianApproxMeas, integral_finset_sum_measure (fun k _ ↦ by
    have : IsFiniteMeasure (ENNReal.ofReal (gaussianApproxWeight n k) •
        Measure.dirac (gaussianApproxPoint n hn k)) := ⟨by simp⟩
    exact φ.integrable _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (gaussianApproxWeight_nonneg n hn k),
    integral_dirac, Complex.real_smul]

/-- The midpoint Dirac approximations `gaussianApproxMeas (n + 1)` converge vaguely to
`gaussianHeatMeasure` (Equation (4.157)). -/
theorem tendsto_gaussianApproxMeas_vague :
    Tendsto (fun n : ℕ ↦ gaussianApproxMeas (n + 1) (Nat.succ_pos n))
      atTop (𝓝 gaussianHeatMeasure) := by
  rw [RegProbMeas.tendsto_iff_forall_integral_tendsto]
  intro φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hm_lt : (1 : ℝ) / m < δ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
  let g : ℝ → ℂ := fun x ↦ φ (Set.projIcc (-1 : ℝ) 1 (by norm_num) x)
  have hg_cont : Continuous g := φ.continuous.comp continuous_projIcc
  have hρg_cont : Continuous fun x ↦ (gaussianHeatDensity x : ℂ) * g x :=
    (Complex.continuous_ofReal.comp continuous_gaussianHeatDensity).mul hg_cont
  let a : ℕ → ℝ := fun k ↦ -1 + 2 * (k : ℝ) / m
  let mid : ℕ → ℝ := fun k ↦ -1 + (2 * (k : ℝ) + 1) / m
  have ha0 : a 0 = -1 := by simp [a]
  have ham : a m = 1 := by simp only [a]; field_simp [hm_pos.ne']; ring
  have ha_le (k : ℕ) : a k ≤ a (k + 1) := by
    have h : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    dsimp only [a]; gcongr
  have hint_split :
      ∫ x in (-1 : ℝ)..1, (gaussianHeatDensity x : ℂ) * g x =
        ∑ k ∈ Finset.range m, ∫ x in a k..a (k + 1), (gaussianHeatDensity x : ℂ) * g x := by
    rw [← ha0, ← ham]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hρg_cont.intervalIntegrable _ _)).symm
  have happrox_sum :
      ∫ x, φ x ∂(gaussianApproxMeas m (Nat.succ_pos n) : Measure (Set.Icc (-1 : ℝ) 1)) =
        ∑ k ∈ Finset.range m,
          ∫ x in a k..a (k + 1), (gaussianHeatDensity x : ℂ) * g (mid k) := by
    rw [integral_gaussianApproxMeas]
    have hstep :
        ∑ k : Fin m, (gaussianApproxWeight m k : ℂ) * φ (gaussianApproxPoint m (Nat.succ_pos n) k) =
          ∑ k : Fin m,
            ((∫ x in a k.1..a (k.1 + 1), gaussianHeatDensity x : ℝ) : ℂ) * g (mid k.1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have hmem : mid k.1 ∈ Set.Icc (-1 : ℝ) 1 := (gaussianApproxPoint m (Nat.succ_pos n) k).2
      change φ (gaussianApproxPoint m (Nat.succ_pos n) k) =
        φ (Set.projIcc (-1 : ℝ) 1 (by norm_num) (mid k.1))
      rw [Set.projIcc_of_mem (by norm_num) hmem]; rfl
    rw [hstep, Fin.sum_univ_eq_sum_range
      (fun k ↦ ((∫ x in a k..a (k + 1), gaussianHeatDensity x : ℝ) : ℂ) * g (mid k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const]
  rw [dist_eq_norm, integral_gaussianHeatMeasure, happrox_sum, hint_split, ← Finset.sum_sub_distrib]
  have hterm (k : ℕ) (hk : k ∈ Finset.range m) :
      ‖(∫ x in a k..a (k + 1), (gaussianHeatDensity x : ℂ) * g (mid k)) -
          (∫ x in a k..a (k + 1), (gaussianHeatDensity x : ℂ) * g x)‖ ≤
        (ε / 2) * ∫ x in a k..a (k + 1), gaussianHeatDensity x := by
    have hconst_int :
        IntervalIntegrable (fun x ↦ (gaussianHeatDensity x : ℂ) * g (mid k)) volume
          (a k) (a (k + 1)) :=
      ((Complex.continuous_ofReal.comp continuous_gaussianHeatDensity).mul
        continuous_const).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hconst_int (hρg_cont.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_integral_norm (ha_le k)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    have hnorm_cont : Continuous fun x ↦
        ‖(gaussianHeatDensity x : ℂ) * g (mid k) - (gaussianHeatDensity x : ℂ) * g x‖ :=
      (((Complex.continuous_ofReal.comp continuous_gaussianHeatDensity).mul continuous_const).sub
        hρg_cont).norm
    refine intervalIntegral.integral_mono_on (ha_le k) (hnorm_cont.intervalIntegrable _ _)
      ((continuous_const.mul continuous_gaussianHeatDensity).intervalIntegrable _ _) fun x hx ↦ ?_
    have hk_le : k + 1 ≤ m := Finset.mem_range.mp hk
    have ha_ge : -1 ≤ a k := by
      have hnn : (0 : ℝ) ≤ 2 * (k : ℝ) / m := by positivity
      dsimp only [a]; linarith
    have ha_le1 : a (k + 1) ≤ 1 := by
      have h2 : 2 * ((k + 1 : ℕ) : ℝ) / m ≤ 2 := by
        rw [div_le_iff₀ hm_pos]
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk_le
        linarith
      dsimp only [a]; linarith
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨ha_ge.trans hx.1, hx.2.trans ha_le1⟩
    have hmid_mem : mid k ∈ Set.Icc (-1 : ℝ) 1 :=
      (gaussianApproxPoint m (Nat.succ_pos n) ⟨k, Finset.mem_range.mp hk⟩).2
    have habs : |mid k - x| ≤ 1 / m := by
      have h1 : mid k - a k = 1 / m := by dsimp only [mid, a]; ring
      have h2 : a (k + 1) - mid k = 1 / m := by
        simp only [mid, a, Nat.cast_add, Nat.cast_one]; ring
      exact abs_le.mpr ⟨by linarith [hx.2, h2], by linarith [hx.1, h1]⟩
    have hdist : dist (Set.projIcc (-1 : ℝ) 1 (by norm_num) (mid k))
        (Set.projIcc (-1 : ℝ) 1 (by norm_num) x) < δ := by
      rw [Set.projIcc_of_mem (by norm_num) hmid_mem, Set.projIcc_of_mem (by norm_num) hx_mem,
        Subtype.dist_eq, Real.dist_eq]
      exact habs.trans_lt hm_lt
    have hφ_bd : ‖g (mid k) - g x‖ ≤ ε / 2 := by simpa [g, dist_eq_norm] using (hδ hdist).le
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianHeatDensity_pos x).le,
      mul_comm]
    exact mul_le_mul_of_nonneg_right hφ_bd (gaussianHeatDensity_pos x).le
  calc
    ‖∑ k ∈ Finset.range m,
        ((∫ x in a k..a (k + 1), (gaussianHeatDensity x : ℂ) * g (mid k)) -
          ∫ x in a k..a (k + 1), (gaussianHeatDensity x : ℂ) * g x)‖
      ≤ ∑ k ∈ Finset.range m,
        ‖(∫ x in a k..a (k + 1), (gaussianHeatDensity x : ℂ) * g (mid k)) -
          ∫ x in a k..a (k + 1), (gaussianHeatDensity x : ℂ) * g x‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range m, (ε / 2) * ∫ x in a k..a (k + 1), gaussianHeatDensity x :=
        Finset.sum_le_sum hterm
    _ = (ε / 2) * ∑ k ∈ Finset.range m, ∫ x in a k..a (k + 1), gaussianHeatDensity x := by
        rw [Finset.mul_sum]
    _ = (ε / 2) * 1 := by
        rw [intervalIntegral.sum_integral_adjacent_intervals
          (fun k _ ↦ continuous_gaussianHeatDensity.intervalIntegrable _ _), ha0, ham,
          integral_gaussianHeatDensity]
    _ = ε / 2 := mul_one _
    _ < ε := half_lt_self hε

/-- The irrational subset $[-1, 1] \cap (\mathbb{R} \setminus \mathbb{Q})$ inside
`Set.Icc (-1 : ℝ) 1` (Equation (4.157)). -/
def negOneOneIrrat : Set (Set.Icc (-1 : ℝ) 1) :=
  { x | (x : ℝ) ∉ Set.range ((↑) : ℚ → ℝ) }

private lemma negOneOneIrrat_compl_countable : negOneOneIrratᶜ.Countable := by
  have h_eq : negOneOneIrratᶜ = Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) := by
    ext x; simp [negOneOneIrrat]
  rw [h_eq]
  exact (Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective

/-- `negOneOneIrrat` is a Borel measurable subset of `Set.Icc (-1 : ℝ) 1`. -/
theorem measurableSet_negOneOneIrrat : MeasurableSet negOneOneIrrat :=
  negOneOneIrrat_compl_countable.measurableSet.of_compl

/-- Every midpoint approximation `gaussianApproxMeas n hn` assigns measure `0` to the irrationals
in `[-1, 1]` (Equation (4.157)). -/
theorem gaussianApproxMeas_irrat_eq_zero (n : ℕ) (hn : 0 < n) :
    (gaussianApproxMeas n hn : Measure (Set.Icc (-1 : ℝ) 1)) negOneOneIrrat = 0 := by
  rw [toMeasure_gaussianApproxMeas, measure_finset_sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hnotmem : gaussianApproxPoint n hn k ∉ negOneOneIrrat := by
    simp only [negOneOneIrrat, Set.mem_ofPred_eq, not_not]
    exact ⟨-1 + (2 * (k.1 : ℚ) + 1) / n, by simp [gaussianApproxPoint_coe]⟩
  rw [smul_apply, Measure.dirac_apply' _ measurableSet_negOneOneIrrat,
    Set.indicator_of_notMem hnotmem, smul_zero]

/-- The Gaussian heat measure `gaussianHeatMeasure` assigns measure `1` to the irrationals
in `[-1, 1]` (Equation (4.157)). -/
theorem gaussianHeatMeasure_irrat_eq_one :
    (gaussianHeatMeasure : Measure (Set.Icc (-1 : ℝ) 1)) negOneOneIrrat = 1 := by
  have : NullSingletonClass (Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume) :=
    ⟨negOneOneLebesgue_singleton⟩
  have hcompl_leb :
      (Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume) negOneOneIrratᶜ = 0 :=
    negOneOneIrrat_compl_countable.measure_zero _
  have hcompl : (gaussianHeatMeasure : Measure (Set.Icc (-1 : ℝ) 1)) negOneOneIrratᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ hcompl_leb
  have h := prob_compl_eq_one_sub (μ := (gaussianHeatMeasure : Measure (Set.Icc (-1 : ℝ) 1)))
    measurableSet_negOneOneIrrat
  rw [hcompl] at h
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h.symm)

/-- Lower bound `1 ≤ ‖μ_n - μ‖` in total variation norm on `VectorMeasure.regularSubmodule`
for the Gaussian heat approximation (Equation (4.157)). -/
theorem one_le_tv_gaussianApproxMeas_sub_heat (n : ℕ) (hn : 0 < n) :
    (1 : ℝ) ≤ ‖(gaussianApproxMeas n hn).toComplexReg - gaussianHeatMeasure.toComplexReg‖ := by
  have hle := VectorMeasure.regularSubmodule.norm_apply_le
    ((gaussianApproxMeas n hn).toComplexReg - gaussianHeatMeasure.toComplexReg) negOneOneIrrat
  have heval :
      (((gaussianApproxMeas n hn).toComplexReg - gaussianHeatMeasure.toComplexReg :
          VectorMeasure.regularSubmodule (Set.Icc (-1 : ℝ) 1) ℂ) :
        ComplexMeasure (Set.Icc (-1 : ℝ) 1)) negOneOneIrrat = -1 := by
    rw [Submodule.coe_sub, sub_apply,
      RegProbMeas.toComplexReg_apply _ measurableSet_negOneOneIrrat,
      RegProbMeas.toComplexReg_apply _ measurableSet_negOneOneIrrat,
      Measure.real, gaussianApproxMeas_irrat_eq_zero n hn,
      Measure.real, gaussianHeatMeasure_irrat_eq_one]
    simp
  rw [heval, norm_neg, norm_one] at hle
  exact hle

/-- The midpoint Dirac approximations `gaussianApproxMeas (n + 1)` do not converge to
`gaussianHeatMeasure` in the total variation norm topology on regular complex Borel measures
(Equation (4.157)). -/
theorem not_tendsto_tv_gaussianApproxMeas :
    ¬ Tendsto (fun n : ℕ ↦ (gaussianApproxMeas (n + 1) (Nat.succ_pos n)).toComplexReg)
      atTop (𝓝 gaussianHeatMeasure.toComplexReg) := by
  intro ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) 1 zero_lt_one)
  have hlt := hN N le_rfl
  rw [dist_eq_norm] at hlt
  linarith [one_le_tv_gaussianApproxMeas_sub_heat (N + 1) (Nat.succ_pos N)]

end GaussianHeatExample

/-! ### Section 5.1: Finite equivalences, embeddings, classical/quantum cubes, and slice category -/

section ClassicalAndQuantumCubes

/-- The character space (Gelfand spectrum) of a finite-dimensional commutative unital $C^*$-algebra
is finite (Section 5.1). -/
theorem finite_characterSpace_of_finiteDimensional (A : Type*) [CommCStarAlgebra A]
    [FiniteDimensional ℂ A] : Finite (WeakDual.characterSpace ℂ A) := by
  classical
  by_contra hnotfin
  have : Infinite (WeakDual.characterSpace ℂ A) := not_finite_iff_infinite.mp hnotfin
  let Y := WeakDual.characterSpace ℂ A
  let d : ℕ := Module.finrank ℂ A
  let f : Fin (d + 1) ↪ Y := (Fin.valEmbedding (n := d + 1)).trans (Infinite.natEmbedding Y)
  have hsep : ∀ i : Fin (d + 1),
      ∃ g : C(Y, ℂ), g (f i) = 1 ∧ ∀ j : Fin (d + 1), j ≠ i → g (f j) = 0 := by
    intro i
    let S : Set Y := f '' { j : Fin (d + 1) | j ≠ i }
    have hdisj : Disjoint S {f i} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨j, hji, hfj⟩; exact hji (f.injective hfj)
    obtain ⟨u, huS, hui, _⟩ :=
      exists_continuous_zero_one_of_isClosed (Set.toFinite S).isClosed isClosed_singleton hdisj
    refine ⟨u.realToRCLike ℂ, ?_, fun j hji ↦ ?_⟩
    · have h1 : u (f i) = 1 := hui (Set.mem_singleton (f i))
      simp [h1]
    · have h0 : u (f j) = 0 := huS ⟨j, hji, rfl⟩
      simp [h0]
  choose g hg_one hg_zero using hsep
  have hlin : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval := DFunLike.congr_fun hc (f i)
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply] at hval
    rw [Finset.sum_eq_single i] at hval
    · simpa [hg_one i] using hval
    · intro j _ hji; simp [hg_zero j i hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have : FiniteDimensional ℂ C(Y, ℂ) :=
    (gelfandStarTransform A).toAlgEquiv.toLinearEquiv.finiteDimensional
  have hcard : Fintype.card (Fin (d + 1)) ≤ Module.finrank ℂ C(Y, ℂ) :=
    hlin.fintype_card_le_finrank
  have hrank : Module.finrank ℂ C(Y, ℂ) = d :=
    (gelfandStarTransform A).toAlgEquiv.toLinearEquiv.finrank_eq.symm
  rw [Fintype.card_fin, hrank] at hcard
  omega

/-- Every finite-dimensional commutative unital $C^*$-algebra `A` is $*$-isomorphic to the function
algebra `WeakDual.characterSpace ℂ A → ℂ` (Section 5.1). -/
def finiteCommCStarEquivFun (A : Type u) [CommCStarAlgebra A] [FiniteDimensional ℂ A] :
    A ≃⋆ₐ[ℂ] (WeakDual.characterSpace ℂ A → ℂ) :=
  have : Finite (WeakDual.characterSpace ℂ A) := finite_characterSpace_of_finiteDimensional A
  have : DiscreteTopology (WeakDual.characterSpace ℂ A) := Finite.instDiscreteTopology
  (gelfandStarTransform A).trans
    { toFun := fun φ ↦ φ
      invFun := fun f ↦ ⟨f, continuous_of_discreteTopology⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }

/-- Essential surjectivity of `finSetFunToFdcCAlg : FintypeCatᵒᵖ ⥤ fdcCAlg`. -/
instance instEssSurjFinSetFunToFdcCAlg : finSetFunToFdcCAlg.{u}.EssSurj where
  mem_essImage A := by
    have : Finite (WeakDual.characterSpace ℂ A) := finite_characterSpace_of_finiteDimensional A
    let X : FintypeCat.{u} := FintypeCat.of (WeakDual.characterSpace ℂ A)
    let e := finiteCommCStarEquivFun A
    refine ⟨Opposite.op X, ⟨{
      hom := e.symm.toStarAlgHom
      inv := e.toStarAlgHom
      hom_inv_id := fdcCAlg.hom_ext fun φ ↦ e.apply_symm_apply φ
      inv_hom_id := fdcCAlg.hom_ext fun a ↦ e.symm_apply_apply a }⟩⟩

/-- `finSetFunToFdcCAlg` is an equivalence of categories. -/
instance instIsEquivalenceFinSetFunToFdcCAlg : finSetFunToFdcCAlg.{u}.IsEquivalence where

/-- Categorical duality $\mathbf{FinSetFun}^{\op} \simeq \mathbf{fdcC\text{*-}Alg}$ (front-top edge
of the classical cube, Section 5.1). -/
def finSetFunOpEquivFdcCAlg : FintypeCat.{u}ᵒᵖ ≌ fdcCAlg.{u} :=
  finSetFunToFdcCAlg.{u}.asEquivalence

/-- Essential surjectivity of `finSetStochToFdcCAlgPos : FinSetStochᵒᵖ ⥤ fdcCAlgPos`. -/
instance instEssSurjFinSetStochToFdcCAlgPos : finSetStochToFdcCAlgPos.{u}.EssSurj where
  mem_essImage A := by
    have : Finite (WeakDual.characterSpace ℂ A) := finite_characterSpace_of_finiteDimensional A
    let _ : Fintype (WeakDual.characterSpace ℂ A) := Fintype.ofFinite _
    let X : FinSetStoch.{u} := FinSetStoch.of (WeakDual.characterSpace ℂ A)
    let e := finiteCommCStarEquivFun A
    refine ⟨Opposite.op X, ⟨{
      hom := starAlgHomToUnitalCPHom e.symm.toStarAlgHom
      inv := starAlgHomToUnitalCPHom e.toStarAlgHom
      hom_inv_id := fdcCAlgPos.hom_ext fun φ ↦ e.apply_symm_apply φ
      inv_hom_id := fdcCAlgPos.hom_ext fun a ↦ e.symm_apply_apply a }⟩⟩

/-- `finSetStochToFdcCAlgPos` is an equivalence of categories. -/
instance instIsEquivalenceFinSetStochToFdcCAlgPos :
    finSetStochToFdcCAlgPos.{u}.IsEquivalence where

/-- Categorical duality $\mathbf{FinSetStoch}^{\op} \simeq \mathbf{fdcC\text{*-}AlgPos}$
(front-bottom edge of the classical cube, Section 5.1). -/
def finSetStochOpEquivFdcCAlgPos : FinSetStoch.{u}ᵒᵖ ≌ fdcCAlgPos.{u} :=
  finSetStochToFdcCAlgPos.{u}.asEquivalence

/-- Equip a finite type with its discrete compact Hausdorff topology
(Section 5.1). -/
def discreteCompHaus (X : Type u) [Finite X] : CompHaus.{u} :=
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  CompHaus.of X

/-- The topology on `discreteCompHaus X` is discrete. -/
theorem discreteTopology_discreteCompHaus (X : Type u) [Finite X] :
    DiscreteTopology (discreteCompHaus X) := ⟨rfl⟩

private lemma discreteMeasurableSpace_deltaObj_discrete (X : Type u) [Finite X] :
    DiscreteMeasurableSpace (CompHausStoch.deltaObj (discreteCompHaus X)) := by
  have : DiscreteTopology (CompHausStoch.deltaObj (discreteCompHaus X)) := ⟨rfl⟩
  exact ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩

/-- Fully faithful embedding $\mathbf{FinSetFun} \hookrightarrow \mathcal{H}$ equipping each finite
set with the discrete topology (Section 5.1). -/
def finSetFunToCompHaus : FintypeCat.{u} ⥤ CompHaus.{u} where
  obj X := discreteCompHaus X
  map {X Y} f :=
    have : DiscreteTopology (discreteCompHaus X) := discreteTopology_discreteCompHaus X
    ConcreteCategory.ofHom (C := CompHaus.{u})
      (⟨(f : X → Y), continuous_of_discreteTopology⟩ : C(discreteCompHaus X, discreteCompHaus Y))
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Underlying carrier equality for `finSetFunToCompHaus.obj`. -/
lemma finSetFunToCompHaus_obj (X : FintypeCat.{u}) :
    (finSetFunToCompHaus.obj X : Type u) = X := rfl

@[simp]
lemma finSetFunToCompHaus_map_apply {X Y : FintypeCat.{u}} (f : X ⟶ Y) (x : X) :
    finSetFunToCompHaus.map f x = f x := rfl

/-- Fullness of `finSetFunToCompHaus : FintypeCat ⥤ CompHaus`. -/
instance instFullFinSetFunToCompHaus : finSetFunToCompHaus.{u}.Full where
  map_surjective g := ⟨FintypeCat.homMk g, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩

/-- Faithfulness of `finSetFunToCompHaus : FintypeCat ⥤ CompHaus`. -/
instance instFaithfulFinSetFunToCompHaus : finSetFunToCompHaus.{u}.Faithful where
  map_injective h := FintypeCat.hom_ext _ _ fun x ↦ congrArg (fun k ↦ k x) h

/-- Top face of the classical cube (Section 5.1): natural isomorphism
$C \circ (\mathbf{FinSetFun}^{\op} \hookrightarrow \mathcal{H}^{\op}) \cong
(\mathbf{fdcC\text{*-}Alg} \hookrightarrow \mathbf{cC\text{*-}Alg}) \circ C_{\mathrm{fin}}$. -/
def classicalCube_top_face_iso :
    finSetFunToCompHaus.{u}.op ⋙ compHausToCCAlg.{u} ≅
      finSetFunToFdcCAlg.{u} ⋙ fdcCAlgToCCAlg.{u} :=
  NatIso.ofComponents
    (fun X ↦
      let Z : CompHaus.{u} := (finSetFunToCompHaus.op.obj X).unop
      have : DiscreteTopology Z := discreteTopology_discreteCompHaus X.unop
      { hom :=
          { toFun := fun (φ : C(Z, ℂ)) ↦ (φ : X.unop → ℂ),
            map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
            map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
        inv :=
          { toFun := fun f ↦ (⟨f, continuous_of_discreteTopology⟩ : C(Z, ℂ)), map_one' := rfl,
            map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
            commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
        hom_inv_id := cCAlg.hom_ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
        inv_hom_id := cCAlg.hom_ext fun _ ↦ funext fun _ ↦ rfl })
    fun _ ↦ cCAlg.hom_ext fun _ ↦ funext fun _ ↦ rfl

private lemma comp_toPMF_eq_bind {X Y Z : FinSetStoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    ((f ≫ g) x).toPMF = (f x).toPMF.bind fun y ↦ (g y).toPMF := by
  ext z
  have hnn : ∀ y ∈ (Finset.univ : Finset Y), 0 ≤ g y z * f x y := fun y _ ↦
    mul_nonneg ((g y).apply_nonneg z) ((f x).apply_nonneg y)
  rw [FinProbMeas.toPMF_apply, FinSetStoch.comp_apply, PMF.bind_apply, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [FinProbMeas.toPMF_apply, FinProbMeas.toPMF_apply, mul_comm,
    ENNReal.ofReal_mul ((f x).apply_nonneg y)]

/-- Convert a finite stochastic map `f : X ⟶ Y` into a morphism in `CompHausStoch` on the
corresponding discrete compact Hausdorff Borel spaces. -/
def stochHomToCompHausStoch {X Y : FinSetStoch.{u}} (f : X ⟶ Y) :
    CompHausStoch.deltaObj (discreteCompHaus X) ⟶ CompHausStoch.deltaObj (discreteCompHaus Y) :=
  let Y' := CompHausStoch.deltaObj (discreteCompHaus Y)
  have : DiscreteTopology (CompHausStoch.deltaObj (discreteCompHaus X)) := ⟨rfl⟩
  have : DiscreteTopology Y' := ⟨rfl⟩
  have : Finite Y' := inferInstanceAs (Finite Y)
  ⟨⟨fun x ↦
    let μY : ProbabilityMeasure Y' := @FinProbMeas.toProbabilityMeasure Y Y.fintype Y'.meas (f x)
    ⟨μY, regular_of_finite_discrete (μY : Measure Y')⟩,
    continuous_of_discreteTopology⟩⟩

/-- Fully faithful embedding $\mathbf{FinSetStoch} \hookrightarrow \mathcal{H}_{\mathrm{Stoch}}$
equipping finite sets with the discrete topology and Borel σ-algebra
(Section 5.1). -/
def finSetStochToCompHausStoch : FinSetStoch.{u} ⥤ CompHausStoch.{u} where
  obj X := CompHausStoch.deltaObj (discreteCompHaus X)
  map f := stochHomToCompHausStoch f
  map_id X := by
    let X' := CompHausStoch.deltaObj (discreteCompHaus X)
    let _ : MeasurableSpace X := X'.meas
    refine CompHausStoch.hom_ext fun (x : X) ↦ RegProbMeas.ext fun (s : Set X) _ ↦ ?_
    change ((FinProbMeas.dirac x).toProbabilityMeasure : Measure X) s = Measure.dirac x s
    rw [FinProbMeas.toProbabilityMeasure_dirac]
    rfl
  map_comp {X Y Z} f g := by
    let Y' := CompHausStoch.deltaObj (discreteCompHaus Y)
    let Z' := CompHausStoch.deltaObj (discreteCompHaus Z)
    let _ : MeasurableSpace Y := Y'.meas
    let _ : MeasurableSpace Z := Z'.meas
    have : DiscreteMeasurableSpace Y := discreteMeasurableSpace_deltaObj_discrete Y
    refine CompHausStoch.hom_ext fun (x : X) ↦ RegProbMeas.ext fun (E : Set Z) hE ↦ ?_
    rw [CompHausStoch.comp_eval_ennreal (stochHomToCompHausStoch f)
      (stochHomToCompHausStoch g) x hE]
    change ((f ≫ g) x).toPMF.toMeasure E =
      ∫⁻ y : Y, (g y).toPMF.toMeasure E ∂(f x).toPMF.toMeasure
    rw [comp_toPMF_eq_bind f g x, (f x).toPMF.toMeasure_bind_apply _ E hE, tsum_fintype,
      lintegral_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_comm, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)]

/-- Underlying object formula for `finSetStochToCompHausStoch`. -/
lemma finSetStochToCompHausStoch_obj (X : FinSetStoch.{u}) :
    (finSetStochToCompHausStoch.obj X : Type u) = X := rfl

@[simp]
lemma finSetStochToCompHausStoch_map_toProbabilityMeasure {X Y : FinSetStoch.{u}} (f : X ⟶ Y)
    (x : X) :
    ((finSetStochToCompHausStoch.map f x : RegProbMeas (finSetStochToCompHausStoch.obj Y)) :
        ProbabilityMeasure (finSetStochToCompHausStoch.obj Y)) =
      @FinProbMeas.toProbabilityMeasure Y Y.fintype
        (finSetStochToCompHausStoch.obj Y).meas (f x) := rfl

/-- Fullness of `finSetStochToCompHausStoch : FinSetStoch ⥤ CompHausStoch`. -/
instance instFullFinSetStochToCompHausStoch : finSetStochToCompHausStoch.{u}.Full where
  map_surjective {X Y} μ := by
    let _ : MeasurableSpace Y := (finSetStochToCompHausStoch.obj Y).meas
    have : DiscreteMeasurableSpace Y := discreteMeasurableSpace_deltaObj_discrete Y
    refine ⟨⟨fun x ↦ FinProbMeas.ofProbabilityMeasure (X := Y) (μ x).1⟩, ?_⟩
    refine CompHausStoch.hom_ext fun (x : X) ↦ Subtype.ext ?_
    exact FinProbMeas.toProbabilityMeasure_ofProbabilityMeasure (X := Y) (μ x).1

/-- Faithfulness of `finSetStochToCompHausStoch : FinSetStoch ⥤ CompHausStoch`. -/
instance instFaithfulFinSetStochToCompHausStoch : finSetStochToCompHausStoch.{u}.Faithful where
  map_injective {X Y} f g h := by
    let _ : MeasurableSpace Y := (finSetStochToCompHausStoch.obj Y).meas
    have : DiscreteMeasurableSpace Y := discreteMeasurableSpace_deltaObj_discrete Y
    refine FinSetStoch.hom_ext fun x ↦ ?_
    have hx := congrArg (fun k : finSetStochToCompHausStoch.obj X ⟶
      finSetStochToCompHausStoch.obj Y ↦ (k x).1) h
    have hprob := congrArg (FinProbMeas.ofProbabilityMeasure (X := Y)) hx
    change FinProbMeas.ofProbabilityMeasure (f x).toProbabilityMeasure =
      FinProbMeas.ofProbabilityMeasure (g x).toProbabilityMeasure at hprob
    simpa only [FinProbMeas.ofProbabilityMeasure_toProbabilityMeasure] using hprob

/-- Left face of the classical cube (Section 5.1): strict commutativity
$\delta_{\mathrm{fin}} \ggg (\mathbf{FinSetStoch} \hookrightarrow \mathcal{H}_{\mathrm{Stoch}})
= (\mathbf{FinSetFun} \hookrightarrow \mathcal{H}) \ggg \delta_{\mathcal{H}}$. -/
theorem classicalCube_left_face :
    deltaFunctor.{u} ⋙ finSetStochToCompHausStoch.{u} =
      finSetFunToCompHaus.{u} ⋙ CompHausStoch.deltaFunctor.{u} := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  let _ : Fintype Y := Y.fintype
  let Y' := CompHausStoch.deltaObj (discreteCompHaus Y)
  let _ : MeasurableSpace Y := Y'.meas
  change stochHomToCompHausStoch (deltaFunctor.map f) =
    𝟙 _ ≫ CompHausStoch.deltaFunctor.map (finSetFunToCompHaus.map f) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  refine CompHausStoch.hom_ext fun (x : X) ↦ RegProbMeas.ext fun (E : Set Y) _ ↦ ?_
  change ((FinProbMeas.dirac (X := Y) (f x)).toProbabilityMeasure : Measure Y) E =
    Measure.dirac (f x) E
  rw [FinProbMeas.toProbabilityMeasure_dirac]
  rfl

/-- Top face of the quantum cube (Section 5.1):
`fdcCAlg ⥤ cCAlg ⥤ CAlg` equals `fdcCAlg ⥤ fdCAlg ⥤ CAlg`. -/
theorem quantumCube_top_face :
    fdcCAlgToCCAlg.{u} ⋙ cCAlgToCAlg.{u} = fdcCAlgToFdCAlg.{u} ⋙ fdCAlgToCAlg.{u} := rfl

/-- Bottom face of the quantum cube (Section 5.1):
`fdcCAlgPos ⥤ cCAlgPos ⥤ CPCAlg` equals `fdcCAlgPos ⥤ CPfdCAlg ⥤ CPCAlg`. -/
theorem quantumCube_bottom_face :
    fdcCAlgPosToCCAlgPos.{u} ⋙ cCAlgPosToCPCAlg.{u} =
      fdcCAlgPosToCPfdCAlg.{u} ⋙ cpFdCAlgToCPCAlg.{u} := rfl

/-- Left face of the quantum cube (shared with the classical cube, Section 5.1):
`fdcCAlg ⥤ cCAlg ⥤ cCAlgPos` equals `fdcCAlg ⥤ fdcCAlgPos ⥤ cCAlgPos`. -/
theorem quantumCube_left_face :
    fdcCAlgToCCAlg.{u} ⋙ cCAlgToCCAlgPos.{u} =
      fdcCAlgToFdcCAlgPos.{u} ⋙ fdcCAlgPosToCCAlgPos.{u} := rfl

/-- Right face of the quantum cube (Section 5.1):
`fdCAlg ⥤ CAlg ⥤ CPCAlg` equals `fdCAlg ⥤ CPfdCAlg ⥤ CPCAlg`. -/
theorem quantumCube_right_face :
    fdCAlgToCAlg.{u} ⋙ CAlgToCPCAlg.{u} =
      fdCAlgToCPfdCAlg.{u} ⋙ cpFdCAlgToCPCAlg.{u} := rfl

/-- Front face of the quantum cube (Section 5.1):
`fdcCAlg ⥤ fdCAlg ⥤ CPfdCAlg` equals `fdcCAlg ⥤ fdcCAlgPos ⥤ CPfdCAlg`. -/
theorem quantumCube_front_face :
    fdcCAlgToFdCAlg.{u} ⋙ fdCAlgToCPfdCAlg.{u} =
      fdcCAlgToFdcCAlgPos.{u} ⋙ fdcCAlgPosToCPfdCAlg.{u} := rfl

/-- Back face of the quantum cube (Section 5.1):
`cCAlg ⥤ CAlg ⥤ CPCAlg` equals `cCAlg ⥤ cCAlgPos ⥤ CPCAlg`. -/
theorem quantumCube_back_face :
    cCAlgToCAlg.{u} ⋙ CAlgToCPCAlg.{u} =
      cCAlgToCCAlgPos.{u} ⋙ cCAlgPosToCPCAlg.{u} := rfl

/-! ### Slice category $\mathbf{C\text{*-}AlgCP}/_{\mathbb{C}}$ (`lines 5948–5957`) -/

/-- The slice category $\mathbf{C\text{*-}AlgCP}/_{\mathbb{C}}$ encoding simultaneous evolution of
observables and states (`states_arXiv_v2.tex`, lines 5948–5957). -/
abbrev StateEvolutionCat := CategoryTheory.Over (CPCAlg.of ℂ)

/-- View a unital completely positive functional `UnitalCPHom A ℂ` as a state in
`TauCeti.stateSpace A`. -/
def unitalCPHomToState {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : UnitalCPHom A ℂ) : TauCeti.stateSpace A :=
  (stateEquivUnitalPosFunctional A).symm ⟨φ.toUnitalPosMap.toPositiveLinearMap, φ.map_one'⟩

@[simp]
lemma unitalCPHomToState_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : UnitalCPHom A ℂ) (a : A) : (unitalCPHomToState φ).1 a = φ a := rfl

/-- Canonical bijection between states `TauCeti.stateSpace A` and unital completely positive maps
`UnitalCPHom A ℂ` (`states_arXiv_v2.tex`, lines 5942–5951). -/
def stateEquivUnitalCPHom (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    TauCeti.stateSpace A ≃ UnitalCPHom A ℂ where
  toFun := stateToUnitalCPHom
  invFun := unitalCPHomToState
  left_inv _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  right_inv _ := UnitalCPHom.ext fun _ ↦ rfl

@[simp]
lemma stateEquivUnitalCPHom_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : TauCeti.stateSpace A) (a : A) :
    stateEquivUnitalCPHom A ω a = ω.1 a := rfl

@[simp]
lemma stateEquivUnitalCPHom_symm_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : UnitalCPHom A ℂ) (a : A) :
    ((stateEquivUnitalCPHom A).symm φ).1 a = φ a := rfl

/-- Objects of `StateEvolutionCat` correspond bijectively to pairs `(A, ω)` consisting of a unital
$C^*$-algebra `A : CPCAlg.{0}` equipped with a state `ω ∈ TauCeti.stateSpace A`
(`states_arXiv_v2.tex`, lines 5950–5951). -/
def stateEvolutionObjEquiv :
    ((A : CPCAlg.{0}) × TauCeti.stateSpace A) ≃ StateEvolutionCat where
  toFun p := CategoryTheory.Over.mk (stateToUnitalCPHom p.2)
  invFun S := ⟨S.left, unitalCPHomToState S.hom⟩
  left_inv p := by
    cases p with
    | mk A ω =>
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)))
  right_inv S := by
    cases S with
    | mk left right hom =>
      cases right
      congr 1

@[simp]
lemma stateEvolutionObjEquiv_apply_left (p : (A : CPCAlg.{0}) × TauCeti.stateSpace A) :
    (stateEvolutionObjEquiv p).left = p.1 := rfl

/-- Evaluation formula for `(stateEvolutionObjEquiv p).hom`. -/
lemma stateEvolutionObjEquiv_apply_hom (p : (A : CPCAlg.{0}) × TauCeti.stateSpace A) (a : p.1) :
    (stateEvolutionObjEquiv p).hom a = p.2.1 a := rfl

/-- Every morphism `f : S₁ ⟶ S₂` in `StateEvolutionCat` is a UCP map `f.left : S₁.left ⟶ S₂.left`
satisfying the state-evolution law $\xi = \omega \circ f$ (`states_arXiv_v2.tex`,
lines 5952–5954). -/
theorem stateEvolutionHom_comm {S₁ S₂ : StateEvolutionCat} (f : S₁ ⟶ S₂) (b : S₁.left) :
    S₁.hom b = S₂.hom (f.left b) := by
  have hw := CategoryTheory.Over.w f
  exact (DFunLike.congr_fun (F := UnitalCPHom _ _) hw b).symm

/-- Morphisms `S₁ ⟶ S₂` in `StateEvolutionCat` correspond bijectively to UCP maps
`f : S₁.left ⟶ S₂.left` satisfying `∀ b, S₁.hom b = S₂.hom (f b)` (`states_arXiv_v2.tex`,
lines 5952–5954). -/
def stateEvolutionHomEquiv (S₁ S₂ : StateEvolutionCat) :
    (S₁ ⟶ S₂) ≃ { f : S₁.left ⟶ S₂.left // ∀ b : S₁.left, S₁.hom b = S₂.hom (f b) } where
  toFun f := ⟨f.left, stateEvolutionHom_comm f⟩
  invFun g := CategoryTheory.Over.homMk g.1 (CPCAlg.hom_ext fun b ↦ (g.2 b).symm)
  left_inv f := by ext b; rfl
  right_inv _ := Subtype.ext rfl

@[simp]
lemma stateEvolutionHomEquiv_apply {S₁ S₂ : StateEvolutionCat} (f : S₁ ⟶ S₂) :
    (stateEvolutionHomEquiv S₁ S₂ f).1 = f.left := rfl

@[simp]
lemma stateEvolutionHomEquiv_symm_left {S₁ S₂ : StateEvolutionCat}
    (g : { f : S₁.left ⟶ S₂.left // ∀ b : S₁.left, S₁.hom b = S₂.hom (f b) }) :
    ((stateEvolutionHomEquiv S₁ S₂).symm g).left = g.1 := rfl

end ClassicalAndQuantumCubes

end Papers.arxiv_1708_00091
