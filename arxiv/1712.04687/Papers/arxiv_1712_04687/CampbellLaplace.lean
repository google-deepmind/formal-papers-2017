module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atchutananda Surampudi, Sankalp Shirish
   Chapalgaonkar, Paventhan Arumugam, "Can Balloons Produce Li-Fi? A Disaster Management
   Perspective", arXiv:1712.04687 (v1), https://arxiv.org/abs/1712.04687. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_1712_04687.Defs
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Poisson.SizeBias
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Campbell First-Moment Interference and Laplace Functional Analysis in LiBNet

This module formalizes the general, 1D, and 2D Campbell mean co-channel interference theorems
from Section III-B (Theorem 1) and the inhomogeneous Laplace functional derivation from
Appendix A (Eqs. (3)–(4)) of Surampudi, Chapalgaonkar, and Arumugam (`arXiv:1712.04687v1`).

## Main declarations

- `Papers.arxiv_1712_04687.theorem1_general`,
  `Papers.arxiv_1712_04687.theorem1_real`,
  `Papers.arxiv_1712_04687.theorem1_euclidean2`: general and 1D/2D Campbell first-moment
  mean co-channel interference formulas for inhomogeneous Poisson balloon networks.
- `Papers.arxiv_1712_04687.laplaceFunctional_cochannelInterference_real`,
  `Papers.arxiv_1712_04687.hasDerivAt_laplaceFunctional_cochannelInterference`,
  `Papers.arxiv_1712_04687.theorem1_via_laplace`: real-valued Laplace functional of
  co-channel interference, its first derivative for $s > 0$, and recovery of the mean
  interference via dominated convergence as $s \to 0^+$.

## Source correspondence

- `paperballoon.tex` (`arXiv:1712.04687v1`):
  - Section III-B, Theorem 1: `theorem1_general`, `theorem1_real`, `theorem1_euclidean2`.
  - Appendix A, Eqs. (3)–(4):
    `laplaceFunctional_cochannelInterference_real`,
    `hasDerivAt_laplaceFunctional_cochannelInterference`, `theorem1_via_laplace`.

## Formalization notes

- In Appendix A, Eqs. (3)–(4), the inhomogeneous Laplace exponent integrates
  $(1 - e^{-s f(x)}) \lambda(x)$ over the space rather than factoring $\lambda(x)$ outside the
  integral, and differentiating $e^{-\int (1 - e^{-s f(x)})\lambda(x)}$ produces a factor
  $e^{-s f(x)}$ inside the spatial integral.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Real ENNReal NNReal Topology

namespace Papers.arxiv_1712_04687

/-! ### Private Measure-Theoretic and Campbell Helpers -/

private lemma restrict_compl_zero_withDensity {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Zero X] (μ : Measure X) [NullSingletonClass μ]
    (lam : X → ℝ) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (lam x))).restrict ({0}ᶜ) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (lam x)) := by
  let Λ : Measure X := μ.withDensity (fun x ↦ ENNReal.ofReal (lam x))
  have hzero : Λ {0} = 0 := by
    dsimp only [Λ]
    rw [withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr (measure_singleton 0), lintegral_zero_measure]
  change Λ.restrict ({0}ᶜ) = Λ
  conv_rhs => rw [← Measure.restrict_univ (μ := Λ)]
  refine Measure.restrict_congr_set ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
  simp [hx]

private lemma integrable_withDensity_ofReal_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {lam : X → ℝ} (hlam_meas : Measurable lam)
    (hlam_nonneg : ∀ x, 0 ≤ lam x) (f : X → ℝ) :
    Integrable f (μ.withDensity (fun x ↦ ENNReal.ofReal (lam x))) ↔
      Integrable (fun x ↦ lam x * f x) μ := by
  rw [integrable_withDensity_iff_integrable_smul' hlam_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hlam_nonneg x), smul_eq_mul]

private lemma integral_withDensity_ofReal_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {lam : X → ℝ} (hlam_meas : Measurable lam)
    (hlam_nonneg : ∀ x, 0 ≤ lam x) (f : X → ℝ) :
    ∫ x, f x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (lam x))) =
      ∫ x, lam x * f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hlam_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hlam_nonneg x), smul_eq_mul]

private lemma one_sub_exp_neg_le_self {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ u := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), ?_⟩
  linarith [Real.add_one_le_exp (-u)]

private lemma poisson_bind_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : IsPoissonRandomMeasure P N Λ) : P.bind N = Λ := by
  let := h.isProbabilityMeasure
  ext A hA
  rw [Measure.bind_apply hA h.measurable.aemeasurable]
  by_cases hfin : Λ A < ∞
  · have hcomp := (h.hasLaw hA hfin).lintegral_comp (f := fun y : ℝ≥0∞ ↦ y)
      measurable_id.aemeasurable
    have hmap : ∫⁻ y, y ∂((poissonMeasure (Λ A).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) =
        ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure (Λ A).toNNReal :=
      lintegral_map measurable_id Measurable.of_discrete
    rw [hcomp, hmap, lintegral_natCast_poissonMeasure, ENNReal.coe_toNNReal hfin.ne]
  · have hΛ : Λ A = ∞ := top_unique (not_lt.mp hfin)
    rw [hΛ, lintegral_congr_ae (h.ae_eq_top hA hΛ)]
    simp

private lemma poisson_lintegral_lintegral_eq {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂Λ := by
  rw [← Measure.lintegral_bind h.measurable.aemeasurable (poisson_bind_eq h ▸ hf.aemeasurable),
    poisson_bind_eq h]

private lemma poisson_ae_integrable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ) :
    ∀ᵐ ω ∂P, Integrable g (N ω) := by
  have hmeas : Measurable fun ω ↦ ∫⁻ x, ‖g x‖ₑ ∂N ω :=
    (Measure.measurable_lintegral hg.eNorm).comp h.measurable
  have hlt : ∫⁻ ω, (∫⁻ x, ‖g x‖ₑ ∂N ω) ∂P < ∞ := by
    rw [poisson_lintegral_lintegral_eq h hg.eNorm]; exact hint.2
  filter_upwards [MeasureTheory.ae_lt_top hmeas hlt.ne] with ω hω
  exact ⟨hg.aestronglyMeasurable, hω⟩

private lemma poisson_integrable_and_integral_nonneg {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : IsPoissonRandomMeasure P N Λ) {u : X → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    (huint : Integrable u Λ) :
    Integrable (fun ω ↦ ∫ x, u x ∂N ω) P ∧ ∫ ω, (∫ x, u x ∂N ω) ∂P = ∫ x, u x ∂Λ := by
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (u x) ∂N ω
  have hF_meas : Measurable F :=
    (Measure.measurable_lintegral hu.ennreal_ofReal).comp h.measurable
  have heq_u : ∀ x, ENNReal.ofReal (u x) = ‖u x‖ₑ := fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (hu0 x)]
  have hF_lt : ∫⁻ ω, F ω ∂P < ∞ := by
    dsimp [F]; rw [poisson_lintegral_lintegral_eq h hu.ennreal_ofReal]
    simpa only [heq_u] using (show ∫⁻ x, ‖u x‖ₑ ∂Λ < ∞ from huint.2)
  have hpoint (ω : Ω) : ∫ x, u x ∂N ω = (F ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable
  simp_rw [hpoint]
  refine ⟨integrable_toReal_of_lintegral_ne_top hF_meas.aemeasurable hF_lt.ne, ?_⟩
  rw [integral_toReal hF_meas.aemeasurable (MeasureTheory.ae_lt_top hF_meas hF_lt.ne)]
  dsimp [F]
  rw [poisson_lintegral_lintegral_eq h hu.ennreal_ofReal,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable]

private lemma poisson_integrable_and_integral_signed {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g) (hint : Integrable g Λ) :
    Integrable (fun ω ↦ ∫ x, g x ∂N ω) P ∧ ∫ ω, (∫ x, g x ∂N ω) ∂P = ∫ x, g x ∂Λ := by
  let uPos : X → ℝ := fun x ↦ max (g x) 0
  let uNeg : X → ℝ := fun x ↦ max (-g x) 0
  have huPos : Measurable uPos := hg.max measurable_const
  have huNeg : Measurable uNeg := hg.neg.max measurable_const
  have h1 := poisson_integrable_and_integral_nonneg h huPos (fun _ ↦ le_max_right _ _) hint.pos_part
  have h2 := poisson_integrable_and_integral_nonneg h huNeg (fun _ ↦ le_max_right _ _) hint.neg_part
  have hae : (fun ω ↦ ∫ x, g x ∂N ω) =ᵐ[P] fun ω ↦ (∫ x, uPos x ∂N ω) - ∫ x, uNeg x ∂N ω := by
    filter_upwards [poisson_ae_integrable h huPos hint.pos_part,
      poisson_ae_integrable h huNeg hint.neg_part] with ω hω1 hω2
    rw [← integral_sub hω1 hω2]
    congr 1 with x
    exact (max_zero_sub_max_neg_zero_eq_self (g x)).symm
  refine ⟨(h1.1.sub h2.1).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub h1.1 h2.1, h1.2, h2.2,
    ← integral_sub hint.pos_part hint.neg_part]
  congr 1 with x
  exact max_zero_sub_max_neg_zero_eq_self (g x)

/-! ### Section III-B, Theorem 1: Mean Co-Channel Interference -/

/-- **General Poisson Network Mean Co-Channel Interference**: for a Poisson point process $\psi$
on $X$ with intensity measure $\lambda(x)\,d\mu(x)$ where $\mu(\{0\}) = 0$, and any measurable
interference kernel $f$ supported on a measurable set $S$, the aggregate co-channel interference
$\mathcal{I} = \sum_{x \in \psi \setminus \{0\}} f(x)$ is integrable and has expectation
$\int_S \lambda(x) f(x)\,d\mu(x)$. -/
theorem theorem1_general {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Zero X]
    {P : Measure Ω} {ψ : Ω → Measure X} {μ : Measure X} [NullSingletonClass μ]
    {lam : X → ℝ} (hlam_meas : Measurable lam) (hlam_nonneg : ∀ x, 0 ≤ lam x)
    (hψ : IsPoissonRandomMeasure P ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (lam x))))
    {f : X → ℝ} (hf_meas : Measurable f)
    {S : Set X} (hS : MeasurableSet S) (hsupp : ∀ x ∉ S, f x = 0)
    (hint : IntegrableOn (fun x ↦ lam x * f x) S μ) :
    Integrable (fun ω ↦ cochannelInterference f (ψ ω)) P ∧
      ∫ ω, cochannelInterference f (ψ ω) ∂P = ∫ x in S, lam x * f x ∂μ := by
  let Λ : Measure X := μ.withDensity (fun x ↦ ENNReal.ofReal (lam x))
  have hψ_compl : IsPoissonRandomMeasure P (fun ω ↦ (ψ ω).restrict ({0}ᶜ)) Λ := by
    simpa only [Λ, restrict_compl_zero_withDensity μ lam] using
      hψ.restrict (measurableSet_singleton (0 : X)).compl
  have hind : S.indicator (fun x ↦ lam x * f x) = fun x ↦ lam x * f x := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hsupp x hx]
  have hint_univ : Integrable (fun x ↦ lam x * f x) μ := by
    rw [← hind]
    exact (integrable_indicator_iff hS).mpr hint
  have hfΛ : Integrable f Λ :=
    (integrable_withDensity_ofReal_iff hlam_meas hlam_nonneg f).mpr hint_univ
  simp_rw [cochannelInterference_def]
  have hcamp := poisson_integrable_and_integral_signed hψ_compl hf_meas hfΛ
  refine ⟨hcamp.1, ?_⟩
  rw [hcamp.2,
    integral_withDensity_ofReal_eq hlam_meas hlam_nonneg f, ← integral_indicator hS, hind]

/-- **1D LiBNet Mean Co-Channel Interference**: mean co-channel interference on `ℝ` with respect to
Lebesgue measure. -/
theorem theorem1_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → Measure ℝ}
    {lam : ℝ → ℝ} (hlam_meas : Measurable lam) (hlam_nonneg : ∀ x, 0 ≤ lam x)
    (hψ : IsPoissonRandomMeasure P ψ (volume.withDensity (fun x ↦ ENNReal.ofReal (lam x))))
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    {S : Set ℝ} (hS : MeasurableSet S) (hsupp : ∀ x ∉ S, f x = 0)
    (hint : IntegrableOn (fun x ↦ lam x * f x) S volume) :
    Integrable (fun ω ↦ cochannelInterference f (ψ ω)) P ∧
      ∫ ω, cochannelInterference f (ψ ω) ∂P = ∫ x in S, lam x * f x ∂volume :=
  theorem1_general hlam_meas hlam_nonneg hψ hf_meas hS hsupp hint

/-- **2D LiBNet Mean Co-Channel Interference**: mean co-channel interference on
`EuclideanSpace ℝ (Fin 2)` with respect to Lebesgue measure. -/
theorem theorem1_euclidean2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ x, 0 ≤ lam x)
    (hψ : IsPoissonRandomMeasure P ψ (volume.withDensity (fun x ↦ ENNReal.ofReal (lam x))))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) (hsupp : ∀ x ∉ S, f x = 0)
    (hint : IntegrableOn (fun x ↦ lam x * f x) S volume) :
    Integrable (fun ω ↦ cochannelInterference f (ψ ω)) P ∧
      ∫ ω, cochannelInterference f (ψ ω) ∂P = ∫ x in S, lam x * f x ∂volume :=
  theorem1_general hlam_meas hlam_nonneg hψ hf_meas hS hsupp hint

/-! ### Appendix A: Laplace Functional and First-Moment Differentiation -/

private lemma integrable_cochannelInterference_of_mul {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X] [Zero X]
    {P : Measure Ω} {ψ : Ω → Measure X} {μ : Measure X} [NullSingletonClass μ]
    {f : X → ℝ} (hf_meas : Measurable f)
    {lam : X → ℝ} (hlam_meas : Measurable lam) (hlam_nonneg : ∀ x, 0 ≤ lam x)
    (hint : Integrable (fun x ↦ f x * lam x) μ)
    (hψ : IsPoissonRandomMeasure P ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (lam x)))) :
    Integrable (fun ω ↦ cochannelInterference f (ψ ω)) P := by
  have hint' : IntegrableOn (fun x ↦ lam x * f x) Set.univ μ := by
    rw [integrableOn_univ]
    exact hint.congr (ae_of_all _ fun x ↦ mul_comm (f x) (lam x))
  exact (theorem1_general hlam_meas hlam_nonneg hψ hf_meas MeasurableSet.univ
    (fun _ hx ↦ False.elim (hx (Set.mem_univ _))) hint').1

private lemma exp_neg_mul_le_one {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Real.exp (-t * u) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hu)

private lemma mul_exp_neg_mul_le {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    u * Real.exp (-t * u) ≤ u :=
  mul_le_of_le_one_right hu (exp_neg_mul_le_one ht hu)

private lemma integrable_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Ω → ℝ} (hI_int : Integrable I P)
    (hI_nonneg : ∀ ω, 0 ≤ I ω) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (-s * I ω)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-s * u)).comp_aestronglyMeasurable
      hI_int.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact exp_neg_mul_le_one hs (hI_nonneg ω)

/-- **Laplace Functional of Co-Channel Interference**: for $s \ge 0$ and nonnegative $f$,
$\mathbb{E}[e^{-s \mathcal{I}}] =
\exp\!\left(-\int (1 - e^{-s f(x)}) \lambda(x)\,d\mu(x)\right)$. -/
theorem laplaceFunctional_cochannelInterference_real {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X] [Zero X]
    {P : Measure Ω} {ψ : Ω → Measure X} {μ : Measure X} [NullSingletonClass μ]
    {s : ℝ} (hs : 0 ≤ s)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam : X → ℝ} (hlam_meas : Measurable lam) (hlam_nonneg : ∀ x, 0 ≤ lam x)
    (hint : Integrable (fun x ↦ f x * lam x) μ)
    (hψ : IsPoissonRandomMeasure P ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (lam x)))) :
    ∫ ω, Real.exp (-s * cochannelInterference f (ψ ω)) ∂P =
      Real.exp (-∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ) := by
  let := hψ.isProbabilityMeasure
  let Λ : Measure X := μ.withDensity (fun x ↦ ENNReal.ofReal (lam x))
  let ψ' : Ω → Measure X := fun ω ↦ (ψ ω).restrict ({0}ᶜ)
  have hψ' : IsPoissonRandomMeasure P ψ' Λ := by
    simpa only [ψ', Λ, restrict_compl_zero_withDensity μ lam] using
      hψ.restrict (measurableSet_singleton (0 : X)).compl
  have hint_comm : Integrable (fun x ↦ lam x * f x) μ :=
    hint.congr (ae_of_all _ fun x ↦ mul_comm (f x) (lam x))
  have hfΛ : Integrable f Λ :=
    (integrable_withDensity_ofReal_iff hlam_meas hlam_nonneg f).mpr hint_comm
  have hI_int : Integrable (fun ω ↦ cochannelInterference f (ψ ω)) P :=
    integrable_cochannelInterference_of_mul hf_meas hlam_meas hlam_nonneg hint hψ
  have hexp_I_int : Integrable (fun ω ↦ Real.exp (-s * cochannelInterference f (ψ ω))) P :=
    integrable_exp_neg_mul hI_int (fun ω ↦ cochannelInterference_nonneg hf_nonneg (ψ ω)) hs
  have hexpNeg_ofReal : ∀ y : ℝ, 0 ≤ y →
      (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-y)) := by
    intro y hy
    rw [ENNReal.ofReal_eq_coe_nnreal hy, ENNReal.expNeg_coe,
      ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)]
    exact ENNReal.coe_inj.mpr (NNReal.eq (by simp [Real.exp_nonneg]))
  have h_ae : (fun ω ↦ ENNReal.ofReal (Real.exp (-s * cochannelInterference f (ψ ω)))) =ᵐ[P]
      fun ω ↦ (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (s * f x) ∂ψ' ω) : ℝ≥0∞) := by
    filter_upwards [poisson_ae_integrable hψ' hf_meas hfΛ] with ω hω
    have hlint : ∫⁻ x, ENNReal.ofReal (s * f x) ∂ψ' ω =
        ENNReal.ofReal (s * cochannelInterference f (ψ ω)) := by
      have hmul : (fun x ↦ ENNReal.ofReal (s * f x)) =
          fun x ↦ ENNReal.ofReal s * ENNReal.ofReal (f x) :=
        funext fun x ↦ ENNReal.ofReal_mul hs
      rw [hmul, lintegral_const_mul _ hf_meas.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hω (ae_of_all _ hf_nonneg),
        ← ENNReal.ofReal_mul hs, cochannelInterference_def]
    rw [neg_mul, hlint,
      hexpNeg_ofReal _ (mul_nonneg hs (cochannelInterference_nonneg hf_nonneg (ψ ω)))]
  have hlap := hψ'.laplaceFunctional_eq_expNeg (hf_meas.const_mul s).ennreal_ofReal
  rw [Measure.laplaceFunctional_def, ← lintegral_congr_ae h_ae,
    ← ofReal_integral_eq_lintegral_ofReal hexp_I_int
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)] at hlap
  have hg_meas : Measurable (fun x ↦ 1 - Real.exp (-s * f x)) := by fun_prop
  have hg_nonneg : ∀ x, 0 ≤ 1 - Real.exp (-s * f x) := fun x ↦ by
    simpa only [neg_mul] using (one_sub_exp_neg_le_self (mul_nonneg hs (hf_nonneg x))).1
  have hg_int_Λ : Integrable (fun x ↦ 1 - Real.exp (-s * f x)) Λ := by
    refine (hfΛ.const_mul s).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nonneg x)]
    simpa only [neg_mul] using (one_sub_exp_neg_le_self (mul_nonneg hs (hf_nonneg x))).2
  have h_exp_eq : ∫⁻ x, 1 - (ENNReal.expNeg (ENNReal.ofReal (s * f x)) : ℝ≥0∞) ∂Λ =
      ENNReal.ofReal (∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ) := by
    have hpt : (fun x ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (s * f x)) : ℝ≥0∞)) =
        fun x ↦ ENNReal.ofReal (1 - Real.exp (-s * f x)) := by
      ext x
      rw [hexpNeg_ofReal _ (mul_nonneg hs (hf_nonneg x)), neg_mul,
        ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hg_int_Λ (ae_of_all _ hg_nonneg),
      integral_withDensity_ofReal_eq hlam_meas hlam_nonneg]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hint_nonneg : 0 ≤ ∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (hg_nonneg x) (hlam_nonneg x)
  rw [h_exp_eq, hexpNeg_ofReal _ hint_nonneg] at hlap
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    (Real.exp_nonneg _)).mp hlap

/-- **Differentiated Laplace Functional Identity (`s > 0`)**: differentiating both sides of
the Laplace functional identity with respect to $s > 0$ under the integral sign yields
$\mathbb{E}[\mathcal{I} e^{-s \mathcal{I}}] =
\exp\!\left(-\int (1 - e^{-s f(x)}) \lambda(x)\,d\mu(x)\right)
\int f(x) e^{-s f(x)} \lambda(x)\,d\mu(x)$. -/
theorem hasDerivAt_laplaceFunctional_cochannelInterference {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X] [Zero X]
    {P : Measure Ω} {ψ : Ω → Measure X} {μ : Measure X} [NullSingletonClass μ]
    {s : ℝ} (hs : 0 < s)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam : X → ℝ} (hlam_meas : Measurable lam) (hlam_nonneg : ∀ x, 0 ≤ lam x)
    (hint : Integrable (fun x ↦ f x * lam x) μ)
    (hψ : IsPoissonRandomMeasure P ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (lam x)))) :
    ∫ ω, cochannelInterference f (ψ ω) * Real.exp (-s * cochannelInterference f (ψ ω)) ∂P =
      Real.exp (-∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ) *
        ∫ x, f x * Real.exp (-s * f x) * lam x ∂μ := by
  let := hψ.isProbabilityMeasure
  let I : Ω → ℝ := fun ω ↦ cochannelInterference f (ψ ω)
  have hI_nonneg : ∀ ω, 0 ≤ I ω := fun ω ↦ cochannelInterference_nonneg hf_nonneg (ψ ω)
  have hI_int : Integrable I P :=
    integrable_cochannelInterference_of_mul hf_meas hlam_meas hlam_nonneg hint hψ
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ ∫ ω, Real.exp (-t * I ω) ∂P)
      (∫ ω, -(I ω * Real.exp (-s * I ω)) ∂P) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioi.mem_nhds hs)
      (F' := fun t ω ↦ -(I ω * Real.exp (-t * I ω)))
      (Eventually.of_forall fun t ↦
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-t * u)).comp_aestronglyMeasurable
          hI_int.aestronglyMeasurable)
      (integrable_exp_neg_mul hI_int hI_nonneg hs.le) ?_ ?_ hI_int ?_).2
    · exact (by fun_prop : Continuous fun u : ℝ ↦ -(u * Real.exp (-s * u)))
        |>.comp_aestronglyMeasurable hI_int.aestronglyMeasurable
    · refine ae_of_all _ fun ω t (ht : 0 < t) ↦ ?_
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (hI_nonneg ω) (Real.exp_nonneg _))]
      exact mul_exp_neg_mul_le ht.le (hI_nonneg ω)
    · refine ae_of_all _ fun ω t _ ↦ ?_
      have hlin : HasDerivAt (fun u : ℝ ↦ -u * I ω) (-I ω) t := by
        simpa using ((hasDerivAt_id' t).neg.mul_const (I ω))
      refine ((Real.hasDerivAt_exp (-t * I ω)).comp t hlin).congr_deriv ?_
      ring
  have hd_inner : HasDerivAt (fun t : ℝ ↦ ∫ x, (1 - Real.exp (-t * f x)) * lam x ∂μ)
      (∫ x, f x * Real.exp (-s * f x) * lam x ∂μ) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioi.mem_nhds hs)
      (F' := fun t x ↦ f x * Real.exp (-t * f x) * lam x)
      (Eventually.of_forall fun t ↦
        (by fun_prop : Measurable fun x ↦ (1 - Real.exp (-t * f x)) * lam x).aestronglyMeasurable)
      ?_ ?_ ?_ hint ?_).2
    · refine (hint.const_mul s).mono'
        (by fun_prop : Measurable fun x ↦ (1 - Real.exp (-s * f x)) * lam x).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have h01 := one_sub_exp_neg_le_self (mul_nonneg hs.le (hf_nonneg x))
      rw [neg_mul, Real.norm_of_nonneg (mul_nonneg h01.1 (hlam_nonneg x))]
      calc (1 - Real.exp (-(s * f x))) * lam x
          ≤ (s * f x) * lam x := mul_le_mul_of_nonneg_right h01.2 (hlam_nonneg x)
        _ = s * (f x * lam x) := by ring
    · exact (by fun_prop : Measurable fun x ↦ f x * Real.exp (-s * f x) * lam x)
        |>.aestronglyMeasurable
    · refine ae_of_all _ fun x t (ht : 0 < t) ↦ ?_
      rw [Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (hf_nonneg x) (Real.exp_nonneg _)) (hlam_nonneg x))]
      calc f x * Real.exp (-t * f x) * lam x
          ≤ f x * 1 * lam x := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (exp_neg_mul_le_one ht.le (hf_nonneg x)) (hf_nonneg x))
            (hlam_nonneg x)
        _ = f x * lam x := by ring
    · refine ae_of_all _ fun x t _ ↦ ?_
      have hlin : HasDerivAt (fun u : ℝ ↦ -u * f x) (-f x) t := by
        simpa using ((hasDerivAt_id' t).neg.mul_const (f x))
      have hexp := ((Real.hasDerivAt_exp (-t * f x)).comp t hlin).const_sub (1 : ℝ)
      refine (hexp.mul_const (lam x)).congr_deriv ?_
      ring
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ Real.exp (-∫ x, (1 - Real.exp (-t * f x)) * lam x ∂μ))
      (Real.exp (-∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ) *
        (-∫ x, f x * Real.exp (-s * f x) * lam x ∂μ)) s :=
    (Real.hasDerivAt_exp _).comp s hd_inner.neg
  have hev : (fun t : ℝ ↦ ∫ ω, Real.exp (-t * I ω) ∂P) =ᶠ[𝓝 s]
      fun t : ℝ ↦ Real.exp (-∫ x, (1 - Real.exp (-t * f x)) * lam x ∂μ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun t (ht : 0 < t) ↦
      laplaceFunctional_cochannelInterference_real ht.le hf_meas hf_nonneg hlam_meas hlam_nonneg
        hint hψ
  have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  rw [integral_neg] at huniq
  linarith

/-- **Campbell First-Moment Identity via Laplace Functional Limit ($s \to 0^+$)**: taking the
right-hand limit $s \to 0^+$ of the differentiated Laplace functional identity via dominated
convergence recovers $\mathbb{E}[\mathcal{I}] = \int \lambda(x) f(x)\,d\mu(x)$. -/
theorem theorem1_via_laplace {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X] [Zero X]
    {P : Measure Ω} {ψ : Ω → Measure X} {μ : Measure X} [NullSingletonClass μ]
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam : X → ℝ} (hlam_meas : Measurable lam) (hlam_nonneg : ∀ x, 0 ≤ lam x)
    (hint : Integrable (fun x ↦ f x * lam x) μ)
    (hψ : IsPoissonRandomMeasure P ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (lam x)))) :
    ∫ ω, cochannelInterference f (ψ ω) ∂P = ∫ x, lam x * f x ∂μ := by
  let I : Ω → ℝ := fun ω ↦ cochannelInterference f (ψ ω)
  have hI_nonneg : ∀ ω, 0 ≤ I ω := fun ω ↦ cochannelInterference_nonneg hf_nonneg (ψ ω)
  have hI_int : Integrable I P :=
    integrable_cochannelInterference_of_mul hf_meas hlam_meas hlam_nonneg hint hψ
  have htend_lhs : Tendsto (fun s : ℝ ↦ ∫ ω, I ω * Real.exp (-s * I ω) ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, I ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence I
      (Eventually.of_forall fun s ↦
        (by fun_prop : Continuous fun u : ℝ ↦ u * Real.exp (-s * u)).comp_aestronglyMeasurable
          hI_int.aestronglyMeasurable)
      ?_ hI_int (ae_of_all _ fun ω ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hI_nonneg ω) (Real.exp_nonneg _))]
      exact mul_exp_neg_mul_le hs.le (hI_nonneg ω)
    · have hcont : Continuous fun s : ℝ ↦ I ω * Real.exp (-s * I ω) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htend_inner : Tendsto (fun s : ℝ ↦ ∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    suffices Tendsto (fun s : ℝ ↦ ∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, (0 : ℝ) ∂μ)) by
      simpa [integral_zero] using this
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ f x * lam x)
      (Eventually.of_forall fun s ↦
        (by fun_prop : Measurable fun x ↦ (1 - Real.exp (-s * f x)) * lam x).aestronglyMeasurable)
      ?_ hint (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s ⟨hs0, hs1⟩
      refine ae_of_all _ fun x ↦ ?_
      have h01 := one_sub_exp_neg_le_self (mul_nonneg hs0.le (hf_nonneg x))
      rw [neg_mul, Real.norm_of_nonneg (mul_nonneg h01.1 (hlam_nonneg x))]
      calc (1 - Real.exp (-(s * f x))) * lam x
          ≤ (s * f x) * lam x := mul_le_mul_of_nonneg_right h01.2 (hlam_nonneg x)
        _ ≤ (1 * f x) * lam x := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hs1.le (hf_nonneg x)) (hlam_nonneg x)
        _ = f x * lam x := by ring
    · have hcont : Continuous fun s : ℝ ↦ (1 - Real.exp (-s * f x)) * lam x := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htend_deriv : Tendsto (fun s : ℝ ↦ ∫ x, f x * Real.exp (-s * f x) * lam x ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f x * lam x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ f x * lam x)
      (Eventually.of_forall fun s ↦
        (by fun_prop : Measurable fun x ↦ f x * Real.exp (-s * f x) * lam x).aestronglyMeasurable)
      ?_ hint (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (hf_nonneg x) (Real.exp_nonneg _)) (hlam_nonneg x))]
      calc f x * Real.exp (-s * f x) * lam x
          ≤ f x * 1 * lam x := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (exp_neg_mul_le_one hs.le (hf_nonneg x)) (hf_nonneg x))
            (hlam_nonneg x)
        _ = f x * lam x := by ring
    · have hcont : Continuous fun s : ℝ ↦ f x * Real.exp (-s * f x) * lam x := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto
      (fun s : ℝ ↦ Real.exp (-∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ) *
        ∫ x, f x * Real.exp (-s * f x) * lam x ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f x * lam x ∂μ)) := by
    have hneg : Tendsto (fun s : ℝ ↦ -∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using htend_inner.neg
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
    simpa only [one_mul] using hexp.mul htend_deriv
  have hev : (fun s : ℝ ↦ ∫ ω, I ω * Real.exp (-s * I ω) ∂P) =ᶠ[𝓝[>] (0 : ℝ)]
      fun s : ℝ ↦ Real.exp (-∫ x, (1 - Real.exp (-s * f x)) * lam x ∂μ) *
        ∫ x, f x * Real.exp (-s * f x) * lam x ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact hasDerivAt_laplaceFunctional_cochannelInterference hs hf_meas hf_nonneg hlam_meas
      hlam_nonneg hint hψ
  rw [tendsto_nhds_unique (htend_lhs.congr' hev) htend_rhs]
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm (f x) (lam x))

end Papers.arxiv_1712_04687
