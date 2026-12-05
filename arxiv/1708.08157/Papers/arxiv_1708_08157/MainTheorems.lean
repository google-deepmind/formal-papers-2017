module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Szabó and Bharath K. Sriperumbudur,
   "Characteristic and Universal Tensor Product Kernels", Journal of Machine Learning Research
   18(233):1-29, 2018 (Submitted 8/17; Revised 6/18; Published 7/18; arXiv:1708.08157,
   https://arxiv.org/abs/1708.08157). Original paper copyright (c) 2018 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1708_08157.MeasureClasses

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.VectorMeasure.Operations
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Main Theorems: Characteristic and Universal Tensor Product Kernels

This module formalizes Section 4 and Sections 5.3, 5.5, and 5.6 of
Szab\'o and Sriperumbudur, *Characteristic and Universal Tensor Product Kernels*
(*Journal of Machine Learning Research* 18(233):1--29, 2018; `arXiv:1708.08157`, published
revision `17-492.tex`).

## Main declarations

* `Papers.arxiv_1708_08157.integral_kernel_eq_zero_of_kernelQuadForm_eq_zero`: polarity /
  Cauchy--Schwarz vanishing lemma for bounded measurable positive-semidefinite kernels.
* `Papers.arxiv_1708_08157.isICharacteristic_prod_two` and
  `Papers.arxiv_1708_08157.isICharacteristic_prod_of_isCharacteristic`: Theorem 3(i), proving
  that $k_1 \otimes k_2$ is $\mathcal{I}$-characteristic on second-countable Borel spaces
  whenever $k_1$ and $k_2$ are characteristic.
* `Papers.arxiv_1708_08157.isCharacteristic_of_isICharacteristic_tensorProductKernel`:
  Theorem 3(ii), proving that if $\bigotimes_{m \in \iota} k_m$ is $\mathcal{I}$-characteristic on
  nontrivial Hausdorff Borel spaces with `2 ≤ Fintype.card ι`, then every $k_m$ is
  characteristic.
* `Papers.arxiv_1708_08157.tfae_translationInvariant_tensorProductKernel` and
  `Papers.arxiv_1708_08157.tfae_translationInvariant_c0_tensorProductKernel`: Theorem 4 and
  Remark 6(ii), establishing equivalence of all characteristic and $c_0$-universal properties for
  continuous bounded translation-invariant kernels on nontrivial finite-dimensional real
  inner-product spaces.
* `Papers.arxiv_1708_08157.isC0Universal_tensorProductKernel_iff`: Theorem 5, proving that
  $\bigotimes_{m \in \iota} k_m$ is $c_0$-universal on nonempty locally compact Polish spaces
  iff each $k_m$ is $c_0$-universal.
* `Papers.arxiv_1708_08157.isC0Universal_of_isTensorCharacteristic` and
  `Papers.arxiv_1708_08157.tfae_c0_tensorProductKernel`: Remark 7.
-/

public section

namespace Papers.arxiv_1708_08157

open MeasureTheory Filter Topology
open scoped ENNReal ZeroAtInfty

/-! ### Shared measure, integral, and polarity helpers -/

private lemma kernel_symm_of_posSemidef {X : Type*} {k : X → X → ℝ}
    (hpd : Matrix.PosSemidef k) (x y : X) : k y x = k x y := by
  simpa only [star_trivial] using hpd.isHermitian.apply x y

private lemma kernel_diag_nonneg_of_posSemidef {X : Type*} {k : X → X → ℝ}
    (hpd : Matrix.PosSemidef k) (y : X) : 0 ≤ k y y := by
  have h := (TauCeti.posSemidef_iff_finite_sum.mp hpd).2 (fun _ : Fin 1 ↦ y) (fun _ ↦ 1)
  simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_trivial,
    one_mul, mul_one] using h

private lemma ofReal_sub_ofReal_neg (t : ℝ) :
    (ENNReal.ofReal t).toReal - (ENNReal.ofReal (-t)).toReal = t := by
  by_cases ht : 0 ≤ t
  · rw [ENNReal.toReal_ofReal ht, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr ht),
      ENNReal.toReal_zero, sub_zero]
  · push Not at ht
    rw [ENNReal.ofReal_of_nonpos ht.le, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr ht.le), zero_sub, neg_neg]

private lemma max_sub_max_neg (r : ℝ) : max r 0 - max (-r) 0 = r := by
  by_cases hr : 0 ≤ r
  · simp [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
  · push Not at hr
    simp [max_eq_right hr.le, max_eq_left (neg_nonneg.mpr hr.le)]

private lemma integrable_of_measurable_bdd {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {M : ℝ} (hbdd : ∀ ω, |f ω| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hbdd)

private lemma integral_kernel_right_of_bdd {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (μ : Measure X) [IsFiniteMeasure μ] (y : X) : Integrable (fun x ↦ k x y) μ :=
  integrable_of_measurable_bdd μ (hmeas.comp (measurable_id.prodMk measurable_const))
    fun x ↦ hbdd x y

private lemma integral_kernel_left_of_bdd {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (μ : Measure X) [IsFiniteMeasure μ] (x : X) : Integrable (fun y ↦ k x y) μ :=
  integrable_of_measurable_bdd μ (hmeas.comp (measurable_const.prodMk measurable_id))
    fun y ↦ hbdd x y

private lemma integral_kernel_outer_of_bdd {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    Integrable (fun x ↦ ∫ y, k x y ∂β) α :=
  (integrable_of_measurable_bdd (α.prod β) hmeas fun p ↦ hbdd p.1 p.2).integral_prod_left

private lemma toReal_add_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : Set Ω) :
    ((μ + ν) E).toReal = (μ E).toReal + (ν E).toReal := by
  rw [add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private lemma toReal_smul_measure {Ω : Type*} [MeasurableSpace Ω]
    (c : ℝ) (μ : Measure Ω) (E : Set Ω) :
    ((ENNReal.ofReal c • μ) E).toReal = (ENNReal.ofReal c).toReal * (μ E).toReal := by
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul]

private lemma toSignedMeasure_sub_apply {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set X} (hE : MeasurableSet E) :
    (μ.toSignedMeasure - ν.toSignedMeasure) E = (μ E).toReal - (ν E).toReal := by
  rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
    Measure.toSignedMeasure_apply_measurable hE, measureReal_def, measureReal_def]

private lemma toSignedMeasure_sub_eq_zero_iff {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.toSignedMeasure - ν.toSignedMeasure = 0 ↔ μ = ν := by
  constructor
  · intro h0
    ext E hE
    have h1 := congrArg (fun s : SignedMeasure X ↦ s E) h0
    rw [toSignedMeasure_sub_apply μ ν hE, zero_apply, sub_eq_zero] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1
  · rintro rfl; exact sub_self _

private lemma measure_add_eq_of_toSignedMeasure_sub_eq {X : Type*} [MeasurableSpace X]
    {α₁ α₂ β₁ β₂ : Measure X} [IsFiniteMeasure α₁] [IsFiniteMeasure α₂]
    [IsFiniteMeasure β₁] [IsFiniteMeasure β₂]
    (h : α₁.toSignedMeasure - α₂.toSignedMeasure = β₁.toSignedMeasure - β₂.toSignedMeasure) :
    α₁ + β₂ = β₁ + α₂ := by
  have hsm := sub_eq_sub_iff_add_eq_add.mp h
  ext E hE
  have h1 := congrArg (fun s : SignedMeasure X ↦ s E) hsm
  simp only [add_apply, Measure.toSignedMeasure_apply_measurable hE, measureReal_def] at h1
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mp ?_
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  linarith

private lemma integral_sub_of_toSignedMeasure_sub_eq {X : Type*} [MeasurableSpace X]
    {F : SignedMeasure X} {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hF : F = μ.toSignedMeasure - ν.toSignedMeasure)
    {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    (∫ x, f x ∂F.toJordanDecomposition.posPart) -
      (∫ x, f x ∂F.toJordanDecomposition.negPart) =
      (∫ x, f x ∂μ) - (∫ x, f x ∂ν) := by
  have hmeas := measure_add_eq_of_toSignedMeasure_sub_eq
    (F.toSignedMeasure_toJordanDecomposition.trans hF)
  rw [add_comm μ] at hmeas
  have hsum : (∫ x, f x ∂(F.toJordanDecomposition.posPart + ν)) =
      (∫ x, f x ∂(F.toJordanDecomposition.negPart + μ)) :=
    congrArg (fun γ : Measure X ↦ ∫ x, f x ∂γ) hmeas
  rw [integral_add_measure (integrable_of_measurable_bdd _ hf hM)
        (integrable_of_measurable_bdd _ hf hM),
      integral_add_measure (integrable_of_measurable_bdd _ hf hM)
        (integrable_of_measurable_bdd _ hf hM)] at hsum
  linarith

private lemma kernelQuadForm_map_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    {k : β → β → ℝ} (hk : IsBoundedMeasurableKernel k) (s : SignedMeasure α) :
    let j := s.toJordanDecomposition
    SignedMeasure.kernelQuadForm k ((j.posPart.map e).toSignedMeasure -
      (j.negPart.map e).toSignedMeasure) =
    SignedMeasure.kernelQuadForm (fun x y ↦ k (e x) (e y)) s := by
  intro j
  obtain ⟨C, hC⟩ := hk.bounded
  rw [SignedMeasure.kernelQuadForm_toSignedMeasure_sub hk.measurable hC,
    SignedMeasure.kernelQuadForm_def]
  have hterm (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      (∫ x, ∫ y, k x y ∂(ν.map e) ∂(μ.map e)) = ∫ x, ∫ y, k (e x) (e y) ∂ν ∂μ := by
    have hint_r (x : α) : Integrable (fun y : β ↦ k (e x) y) (ν.map e) :=
      integral_kernel_left_of_bdd hk.measurable hC _ (e x)
    have hint_l : Integrable (fun x : β ↦ ∫ y, k x y ∂(ν.map e)) (μ.map e) :=
      integral_kernel_outer_of_bdd hk.measurable hC _ _
    rw [integral_map e.measurable.aemeasurable hint_l.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    exact integral_map e.measurable.aemeasurable (hint_r x).aestronglyMeasurable
  rw [hterm j.posPart j.posPart, hterm j.negPart j.posPart,
    hterm j.posPart j.negPart, hterm j.negPart j.negPart]

private lemma jordan_posPart_eq_negPart_iff {X : Type*} [MeasurableSpace X] (s : SignedMeasure X) :
    s.toJordanDecomposition.posPart = s.toJordanDecomposition.negPart ↔ s = 0 := by
  rw [← toSignedMeasure_sub_eq_zero_iff]
  change s.toJordanDecomposition.toSignedMeasure = 0 ↔ s = 0
  rw [s.toSignedMeasure_toJordanDecomposition]

private lemma signedMeasure_eq_zero_of_map_measurableEquiv_eq_zero {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) {s : SignedMeasure α}
    (h0 : (s.toJordanDecomposition.posPart.map e).toSignedMeasure -
      (s.toJordanDecomposition.negPart.map e).toSignedMeasure = 0) :
    s = 0 := by
  rw [toSignedMeasure_sub_eq_zero_iff] at h0
  rw [← jordan_posPart_eq_negPart_iff]
  ext E hE
  have heE : MeasurableSet (e '' E) := e.measurableSet_image.mpr hE
  have h1 := congrArg (fun μ : Measure β ↦ μ (e '' E)) h0
  simpa only [Measure.map_apply e.measurable heE, Set.preimage_image_eq _ e.injective] using h1

private lemma isBoundedMeasurableKernel_prod {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    {k₁ : X₁ → X₁ → ℝ} {k₂ : X₂ → X₂ → ℝ}
    (hk₁ : IsBoundedMeasurableKernel k₁) (hk₂ : IsBoundedMeasurableKernel k₂) :
    IsBoundedMeasurableKernel (fun p q : X₁ × X₂ ↦ k₁ p.1 q.1 * k₂ p.2 q.2) := by
  obtain ⟨C₁, hC₁⟩ := hk₁.bounded
  obtain ⟨C₂, hC₂⟩ := hk₂.bounded
  refine ⟨?_, ?_, ⟨max C₁ 0 * max C₂ 0, fun p q ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hC₁ p.1 q.1).trans (le_max_left _ _))
      ((hC₂ p.2 q.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩⟩
  · let K : Fin 2 → (X₁ × X₂) → (X₁ × X₂) → ℝ := fun i ↦ match i with
      | 0 => fun p q ↦ k₁ p.1 q.1
      | 1 => fun p q ↦ k₂ p.2 q.2
    have hK : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Matrix.PosSemidef (K i) := fun i _ ↦ by
      fin_cases i
      · exact hk₁.posSemidef.submatrix Prod.fst
      · exact hk₂.posSemidef.submatrix Prod.snd
    simpa only [Fin.prod_univ_two, K] using TauCeti.posSemidef_schur_finset_prod hK
  · exact (hk₁.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
      (hk₂.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

private lemma signedMeasure_eq_of_univ_pi_eq {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (F G : SignedMeasure (∀ m, X m))
    (h : ∀ A : ∀ m, Set (X m), (∀ m, MeasurableSet (A m)) →
      F (Set.univ.pi A) = G (Set.univ.pi A)) : F = G := by
  set jF := F.toJordanDecomposition
  set jG := G.toJordanDecomposition
  have hjF := F.toSignedMeasure_toJordanDecomposition
  have hjG := G.toSignedMeasure_toJordanDecomposition
  have hmeas_eq : jF.posPart + jG.negPart = jG.posPart + jF.negPart := by
    refine Measure.ext_pi fun A hA ↦ ?_
    have hm : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
    have h1 := h A hA
    rw [← hjF, ← hjG] at h1
    change (jF.posPart.toSignedMeasure - jF.negPart.toSignedMeasure) (Set.univ.pi A) =
      (jG.posPart.toSignedMeasure - jG.negPart.toSignedMeasure) (Set.univ.pi A) at h1
    rw [toSignedMeasure_sub_apply _ _ hm, toSignedMeasure_sub_apply _ _ hm] at h1
    refine (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mp ?_
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    linarith
  ext E hE
  rw [← hjF, ← hjG]
  change (jF.posPart.toSignedMeasure - jF.negPart.toSignedMeasure) E =
    (jG.posPart.toSignedMeasure - jG.negPart.toSignedMeasure) E
  rw [toSignedMeasure_sub_apply _ _ hE, toSignedMeasure_sub_apply _ _ hE]
  have h2 := congrArg (fun μ : Measure (∀ m, X m) ↦ (μ E).toReal) hmeas_eq
  rw [toReal_add_measure, toReal_add_measure] at h2
  linarith

/-- Polarity / Cauchy--Schwarz helper for bounded measurable positive-semidefinite kernels: if
the kernel quadratic form $\iint k(x, x')\,\mathrm{d}s(x)\,\mathrm{d}s(x')$ vanishes on `s`,
then $\int k(x, y)\,\mathrm{d}s(x) = 0$ for every point `y : X`. -/
theorem integral_kernel_eq_zero_of_kernelQuadForm_eq_zero {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hk : IsBoundedMeasurableKernel k) (s : SignedMeasure X)
    (hq0 : SignedMeasure.kernelQuadForm k s = 0) (y : X) :
    (∫ x, k x y ∂s.toJordanDecomposition.posPart) -
      (∫ x, k x y ∂s.toJordanDecomposition.negPart) = 0 := by
  obtain ⟨C, hC⟩ := hk.bounded
  set j := s.toJordanDecomposition
  have hs_eq : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = s :=
    s.toSignedMeasure_toJordanDecomposition
  have hsymm : ∀ a b, k b a = k a b := kernel_symm_of_posSemidef hk.posSemidef
  set B : ℝ := (∫ x, k x y ∂j.posPart) - (∫ x, k x y ∂j.negPart)
  have hquad_dirac (t : ℝ) :
      SignedMeasure.kernelQuadForm k (s + t • (Measure.dirac y).toSignedMeasure) =
        SignedMeasure.kernelQuadForm k s + 2 * t * B + t ^ 2 * k y y := by
    have hfin (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac y) := ⟨by simp⟩
    have := hfin t; have := hfin (-t)
    let μ : Measure X := j.posPart + ENNReal.ofReal t • Measure.dirac y
    let ν : Measure X := j.negPart + ENNReal.ofReal (-t) • Measure.dirac y
    have hsm : s + t • (Measure.dirac y).toSignedMeasure =
        μ.toSignedMeasure - ν.toSignedMeasure := by
      ext E hE
      rw [add_apply, smul_apply, toSignedMeasure_sub_apply _ _ hE, ← hs_eq,
        toSignedMeasure_sub_apply _ _ hE,
        Measure.toSignedMeasure_apply_measurable hE, measureReal_def]
      dsimp only [μ, ν]
      rw [toReal_add_measure, toReal_add_measure, toReal_smul_measure, toReal_smul_measure]
      have hab := ofReal_sub_ofReal_neg t
      conv_lhs => rw [← hab]
      ring
    rw [hsm, SignedMeasure.kernelQuadForm_toSignedMeasure_sub hk.measurable hC μ ν]
    have hinner (γ : Measure X) [IsFiniteMeasure γ] (c : ℝ) (x : X) :
        (∫ x', k x x' ∂(γ + ENNReal.ofReal c • Measure.dirac y)) =
          (∫ x', k x x' ∂γ) + (ENNReal.ofReal c).toReal * k x y := by
      have := hfin c
      rw [integral_add_measure (integral_kernel_left_of_bdd hk.measurable hC γ x)
            (integral_kernel_left_of_bdd hk.measurable hC _ x), integral_smul_measure,
          integral_dirac' (fun x' ↦ k x x') y
            (hk.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable]
      simp [smul_eq_mul]
    have hdouble (γ₁ γ₂ : Measure X) [IsFiniteMeasure γ₁] [IsFiniteMeasure γ₂] (c₁ c₂ : ℝ) :
        (∫ x, ∫ x', k x x' ∂(γ₂ + ENNReal.ofReal c₂ • Measure.dirac y)
          ∂(γ₁ + ENNReal.ofReal c₁ • Measure.dirac y)) =
          (∫ x, ∫ x', k x x' ∂γ₂ ∂γ₁) + (ENNReal.ofReal c₂).toReal * (∫ x, k x y ∂γ₁) +
          (ENNReal.ofReal c₁).toReal * (∫ x', k y x' ∂γ₂) +
          (ENNReal.ofReal c₁).toReal * (ENNReal.ofReal c₂).toReal * k y y := by
      have := hfin c₁; have := hfin c₂
      simp_rw [hinner γ₂ c₂]
      have hint1 := integral_kernel_outer_of_bdd hk.measurable hC γ₁ γ₂
      have hint2 :=
        (integral_kernel_right_of_bdd hk.measurable hC γ₁ y).const_mul (ENNReal.ofReal c₂).toReal
      have hint1_d := integral_kernel_outer_of_bdd hk.measurable hC
        (ENNReal.ofReal c₁ • Measure.dirac y) γ₂
      have hint2_d := (integral_kernel_right_of_bdd hk.measurable hC
        (ENNReal.ofReal c₁ • Measure.dirac y) y).const_mul (ENNReal.ofReal c₂).toReal
      have hsum := integral_add_measure (hint1.add hint2) (hint1_d.add hint2_d)
      change (∫ x, ((fun x ↦ ∫ x', k x x' ∂γ₂) + fun x ↦ (ENNReal.ofReal c₂).toReal * k x y) x
        ∂(γ₁ + ENNReal.ofReal c₁ • Measure.dirac y)) = _
      rw [hsum]
      dsimp only [Pi.add_apply]
      have hsm_dirac : StronglyMeasurable
          (fun x ↦ (∫ x', k x x' ∂γ₂) + (ENNReal.ofReal c₂).toReal * k x y) :=
        hk.measurable.stronglyMeasurable.integral_prod_right'.add
          ((hk.measurable.comp (measurable_id.prodMk measurable_const)).const_mul
            _).stronglyMeasurable
      rw [integral_add hint1 hint2, integral_const_mul, integral_smul_measure,
        integral_dirac' _ y hsm_dirac]
      simp only [smul_eq_mul]; ring
    dsimp only [μ, ν]
    rw [hdouble j.posPart j.posPart t t, hdouble j.negPart j.posPart (-t) t,
      hdouble j.posPart j.negPart t (-t), hdouble j.negPart j.negPart (-t) (-t),
      SignedMeasure.kernelQuadForm_def]
    have hsym_pos : (∫ x', k y x' ∂j.posPart) = ∫ x, k x y ∂j.posPart := by
      have hfun : (fun x' ↦ k y x') = (fun x ↦ k x y) := funext fun x ↦ hsymm x y
      rw [hfun]
    have hsym_neg : (∫ x', k y x' ∂j.negPart) = ∫ x, k x y ∂j.negPart := by
      have hfun : (fun x' ↦ k y x') = (fun x ↦ k x y) := funext fun x ↦ hsymm x y
      rw [hfun]
    rw [hsym_pos, hsym_neg]
    dsimp only [B]
    have hab := ofReal_sub_ofReal_neg t
    calc _ = ((∫ x, ∫ x', k x x' ∂j.posPart ∂j.posPart) -
            (∫ x, ∫ x', k x x' ∂j.negPart ∂j.posPart) -
            (∫ x, ∫ x', k x x' ∂j.posPart ∂j.negPart) +
            (∫ x, ∫ x', k x x' ∂j.negPart ∂j.negPart)) +
          2 * ((ENNReal.ofReal t).toReal - (ENNReal.ofReal (-t)).toReal) *
            ((∫ x, k x y ∂j.posPart) - (∫ x, k x y ∂j.negPart)) +
          ((ENNReal.ofReal t).toReal - (ENNReal.ofReal (-t)).toReal) ^ 2 * k y y := by ring
      _ = _ := by rw [hab]
  by_contra hB_ne
  have hkyy : 0 ≤ k y y := kernel_diag_nonneg_of_posSemidef hk.posSemidef y
  let t : ℝ := -B / (k y y + 1)
  have hnonneg := hk.kernelQuadForm_nonneg (s + t • (Measure.dirac y).toSignedMeasure)
  rw [hquad_dirac t, hq0, zero_add] at hnonneg
  have hden : 0 < k y y + 1 := by linarith
  have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hB_ne
  have hneg : 2 * t * B + t ^ 2 * k y y < 0 := by
    have heq : 2 * t * B + t ^ 2 * k y y = -(B ^ 2 * (k y y + 2)) / (k y y + 1) ^ 2 := by
      dsimp only [t]; field_simp; ring
    rw [heq]
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hden)
  linarith

private lemma isFiniteMeasure_withDensity_ofReal_bdd {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → ℝ} {M : ℝ} (hbdd : ∀ ω, |g ω| ≤ M) :
    IsFiniteMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (g ω)) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  change (∫⁻ ω, ‖g ω‖₊ ∂μ) < ⊤
  have hle : ∀ ω : Ω, (‖g ω‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (max M 0) := fun ω ↦ by
    have h1 : (‖g ω‖₊ : ℝ≥0∞) = ENNReal.ofReal |g ω| := by
      rw [← Real.norm_eq_abs, ofReal_norm]; rfl
    rw [h1]
    exact ENNReal.ofReal_le_ofReal ((hbdd ω).trans (le_max_left _ _))
  calc (∫⁻ ω, (‖g ω‖₊ : ℝ≥0∞) ∂μ)
      ≤ ∫⁻ _ : Ω, ENNReal.ofReal (max M 0) ∂μ := lintegral_mono hle
    _ = ENNReal.ofReal (max M 0) * μ Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

private noncomputable def weightedMapSignedMeasure {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y]
    (π : Ω → Y) (g : Ω → ℝ) {M : ℝ} (hbdd : ∀ ω, |g ω| ≤ M)
    (F : SignedMeasure Ω) : SignedMeasure Y :=
  let j := F.toJordanDecomposition
  let α₁ := j.posPart.withDensity fun ω ↦ ENNReal.ofReal (g ω)
  let α₂ := j.posPart.withDensity fun ω ↦ ENNReal.ofReal (-g ω)
  let β₁ := j.negPart.withDensity fun ω ↦ ENNReal.ofReal (g ω)
  let β₂ := j.negPart.withDensity fun ω ↦ ENNReal.ofReal (-g ω)
  have : IsFiniteMeasure α₁ := isFiniteMeasure_withDensity_ofReal_bdd j.posPart hbdd
  have : IsFiniteMeasure α₂ :=
    isFiniteMeasure_withDensity_ofReal_bdd j.posPart fun ω ↦ by simpa [abs_neg] using hbdd ω
  have : IsFiniteMeasure β₁ := isFiniteMeasure_withDensity_ofReal_bdd j.negPart hbdd
  have : IsFiniteMeasure β₂ :=
    isFiniteMeasure_withDensity_ofReal_bdd j.negPart fun ω ↦ by simpa [abs_neg] using hbdd ω
  ((α₁ + β₂).map π).toSignedMeasure - ((α₂ + β₁).map π).toSignedMeasure

private lemma integral_weightedMapSignedMeasure_sub {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y]
    {π : Ω → Y} (hπ : Measurable π) {g : Ω → ℝ} (hg : Measurable g)
    {M : ℝ} (hbdd : ∀ ω, |g ω| ≤ M) (F : SignedMeasure Ω)
    {φ : Y → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
    (∫ y, φ y ∂(weightedMapSignedMeasure π g hbdd F).toJordanDecomposition.posPart) -
      (∫ y, φ y ∂(weightedMapSignedMeasure π g hbdd F).toJordanDecomposition.negPart) =
      (∫ ω, φ (π ω) * g ω ∂F.toJordanDecomposition.posPart) -
      (∫ ω, φ (π ω) * g ω ∂F.toJordanDecomposition.negPart) := by
  set j := F.toJordanDecomposition
  let α₁ := j.posPart.withDensity fun ω ↦ ENNReal.ofReal (g ω)
  let α₂ := j.posPart.withDensity fun ω ↦ ENNReal.ofReal (-g ω)
  let β₁ := j.negPart.withDensity fun ω ↦ ENNReal.ofReal (g ω)
  let β₂ := j.negPart.withDensity fun ω ↦ ENNReal.ofReal (-g ω)
  have : IsFiniteMeasure α₁ := isFiniteMeasure_withDensity_ofReal_bdd j.posPart hbdd
  have : IsFiniteMeasure α₂ :=
    isFiniteMeasure_withDensity_ofReal_bdd j.posPart fun ω ↦ by simpa [abs_neg] using hbdd ω
  have : IsFiniteMeasure β₁ := isFiniteMeasure_withDensity_ofReal_bdd j.negPart hbdd
  have : IsFiniteMeasure β₂ :=
    isFiniteMeasure_withDensity_ofReal_bdd j.negPart fun ω ↦ by simpa [abs_neg] using hbdd ω
  rw [integral_sub_of_toSignedMeasure_sub_eq
    (rfl : weightedMapSignedMeasure π g hbdd F =
      ((α₁ + β₂).map π).toSignedMeasure - ((α₂ + β₁).map π).toSignedMeasure) hφ hC]
  have hwd_int (γ : Measure Ω) [IsFiniteMeasure γ] {h : Ω → ℝ} (hh : Measurable h) :
      (∫ ω, φ (π ω) ∂(γ.withDensity fun ω ↦ ENNReal.ofReal (h ω))) =
        ∫ ω, φ (π ω) * max (h ω) 0 ∂γ := by
    have hm_nn : Measurable fun ω ↦ Real.toNNReal (h ω) := measurable_real_toNNReal.comp hh
    change (∫ ω, φ (π ω) ∂(γ.withDensity fun ω ↦ (Real.toNNReal (h ω) : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul hm_nn (fun ω ↦ φ (π ω))]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']; ring
  have hμ₁_int : (∫ y, φ y ∂((α₁ + β₂).map π)) =
      (∫ ω, φ (π ω) * max (g ω) 0 ∂j.posPart) +
      (∫ ω, φ (π ω) * max ((-g) ω) 0 ∂j.negPart) := by
    rw [integral_map hπ.aemeasurable hφ.aestronglyMeasurable,
      integral_add_measure (f := fun ω ↦ φ (π ω))
        (integrable_of_measurable_bdd _ (hφ.comp hπ) fun ω ↦ hC (π ω))
        (integrable_of_measurable_bdd _ (hφ.comp hπ) fun ω ↦ hC (π ω))]
    dsimp only [α₁, β₂]
    have h1 := hwd_int j.posPart hg
    have h2 := hwd_int j.negPart hg.neg
    dsimp only [Pi.neg_apply] at h2 ⊢
    rw [h1, h2]
  have hμ₂_int : (∫ y, φ y ∂((α₂ + β₁).map π)) =
      (∫ ω, φ (π ω) * max ((-g) ω) 0 ∂j.posPart) +
      (∫ ω, φ (π ω) * max (g ω) 0 ∂j.negPart) := by
    rw [integral_map hπ.aemeasurable hφ.aestronglyMeasurable,
      integral_add_measure (f := fun ω ↦ φ (π ω))
        (integrable_of_measurable_bdd _ (hφ.comp hπ) fun ω ↦ hC (π ω))
        (integrable_of_measurable_bdd _ (hφ.comp hπ) fun ω ↦ hC (π ω))]
    dsimp only [α₂, β₁]
    have h1 := hwd_int j.posPart hg.neg
    have h2 := hwd_int j.negPart hg
    dsimp only [Pi.neg_apply] at h1 ⊢
    rw [h1, h2]
  have hint_prod (γ : Measure Ω) [IsFiniteMeasure γ] {h : Ω → ℝ} (hh : Measurable h)
      {D : ℝ} (hDh : ∀ ω, |h ω| ≤ D) :
      Integrable (fun ω ↦ φ (π ω) * max (h ω) 0) γ := by
    refine integrable_of_measurable_bdd γ (M := max C 0 * max D 0)
      ((hφ.comp hπ).mul (hh.max measurable_const)) fun ω ↦ ?_
    rw [abs_mul, abs_of_nonneg (le_max_right (h ω) 0)]
    exact mul_le_mul ((hC (π ω)).trans (le_max_left _ _))
      (max_le_max_right 0 ((le_abs_self _).trans (hDh ω)))
      (le_max_right _ _) (le_max_right _ _)
  have hcomb (γ : Measure Ω) [IsFiniteMeasure γ] :
      (∫ ω, φ (π ω) * max (g ω) 0 ∂γ) - (∫ ω, φ (π ω) * max ((-g) ω) 0 ∂γ) =
      ∫ ω, φ (π ω) * g ω ∂γ := by
    rw [← integral_sub (hint_prod γ hg hbdd)
      (hint_prod γ hg.neg fun ω ↦ by simpa [abs_neg] using hbdd ω)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.neg_apply]
    rw [← mul_sub, max_sub_max_neg]
  have hp := hcomb j.posPart; have hn := hcomb j.negPart; linarith

private lemma weightedMapSignedMeasure_apply {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y]
    {π : Ω → Y} (hπ : Measurable π) {g : Ω → ℝ} (hg : Measurable g)
    {M : ℝ} (hbdd : ∀ ω, |g ω| ≤ M) (F : SignedMeasure Ω)
    {B : Set Y} (hB : MeasurableSet B) :
    weightedMapSignedMeasure π g hbdd F B =
      (∫ ω, (π ⁻¹' B).indicator (1 : Ω → ℝ) ω * g ω ∂F.toJordanDecomposition.posPart) -
      (∫ ω, (π ⁻¹' B).indicator (1 : Ω → ℝ) ω * g ω ∂F.toJordanDecomposition.negPart) := by
  let ν := weightedMapSignedMeasure π g hbdd F
  have h := integral_weightedMapSignedMeasure_sub hπ hg hbdd F
    (φ := B.indicator (1 : Y → ℝ)) (C := 1)
    (measurable_const.indicator hB) fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]
  have hL : (∫ y, B.indicator (1 : Y → ℝ) y ∂ν.toJordanDecomposition.posPart) -
      (∫ y, B.indicator (1 : Y → ℝ) y ∂ν.toJordanDecomposition.negPart) = ν B := by
    simp only [integral_indicator hB, Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def]
    rw [← toSignedMeasure_sub_apply _ _ hB]
    exact congrArg (fun s : SignedMeasure Y ↦ s B) ν.toSignedMeasure_toJordanDecomposition
  have hcomp : (fun ω ↦ B.indicator (1 : Y → ℝ) (π ω) * g ω) =
      fun ω ↦ (π ⁻¹' B).indicator (1 : Ω → ℝ) ω * g ω := by
    ext ω; by_cases hω : π ω ∈ B <;> simp [Set.mem_preimage, hω]
  rw [hL, hcomp] at h
  exact h

private lemma kernelQuadForm_eq_zero_of_integral_eq {Y : Type*} [MeasurableSpace Y]
    {k : Y → Y → ℝ} (hk : IsBoundedMeasurableKernel k) (ν : SignedMeasure Y)
    (h : ∀ y' : Y,
      (∫ y, k y y' ∂ν.toJordanDecomposition.posPart) -
      (∫ y, k y y' ∂ν.toJordanDecomposition.negPart) = 0) :
    SignedMeasure.kernelQuadForm k ν = 0 := by
  have hsymm : ∀ a b, k b a = k a b := kernel_symm_of_posSemidef hk.posSemidef
  have heq_inner (y' : Y) :
      (∫ y, k y' y ∂ν.toJordanDecomposition.posPart) =
      ∫ y, k y' y ∂ν.toJordanDecomposition.negPart := by
    have hfun : (fun y ↦ k y' y) = (fun y ↦ k y y') := funext fun y ↦ hsymm y y'
    rw [hfun]; exact sub_eq_zero.mp (h y')
  rw [SignedMeasure.kernelQuadForm_def]; dsimp only; simp_rw [heq_inner]; ring

/-! ### Theorem 3 (`\label{thm2:k_m:char<=>xk_m:I-char}`, Section 5.3) -/

/-- Theorem 3(i), binary product formulation: if bounded
measurable kernels `k₁` and `k₂` are characteristic, then for every probability measure `P` on the
product measurable space `X₁ × X₂`, vanishing of the kernel quadratic form of $k_1 \otimes k_2$ on
$P - P_1 \otimes P_2$ implies $P = P_1 \otimes P_2$. (In Section 5.3, second-countable Borel spaces
ensure that the Borel $\sigma$-algebra of $X_1 \times X_2$ agrees with the product
$\sigma$-algebra.) -/
theorem isICharacteristic_prod_two {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    {k₁ : X₁ → X₁ → ℝ} {k₂ : X₂ → X₂ → ℝ}
    (hk₁ : IsBoundedMeasurableKernel k₁) (hk₂ : IsBoundedMeasurableKernel k₂)
    (hchar₁ : SignedMeasure.IsCharacteristicKernel k₁)
    (hchar₂ : SignedMeasure.IsCharacteristicKernel k₂)
    (P : ProbabilityMeasure (X₁ × X₂)) :
    SignedMeasure.kernelQuadForm (fun p q : X₁ × X₂ ↦ k₁ p.1 q.1 * k₂ p.2 q.2)
      ((P : Measure (X₁ × X₂)).toSignedMeasure -
        (((P : Measure (X₁ × X₂)).map Prod.fst).prod
          ((P : Measure (X₁ × X₂)).map Prod.snd)).toSignedMeasure) = 0 →
      (P : Measure (X₁ × X₂)) =
        ((P : Measure (X₁ × X₂)).map Prod.fst).prod ((P : Measure (X₁ × X₂)).map Prod.snd) := by
  intro hq0
  obtain ⟨C₁, hC₁⟩ := hk₁.bounded
  obtain ⟨C₂, hC₂⟩ := hk₂.bounded
  let P₀ : Measure (X₁ × X₂) := P
  let P₁ : Measure X₁ := P₀.map Prod.fst
  let P₂ : Measure X₂ := P₀.map Prod.snd
  let F : SignedMeasure (X₁ × X₂) := P₀.toSignedMeasure - (P₁.prod P₂).toSignedMeasure
  have hpoint : ∀ y₁ y₂,
      (∫ p, k₁ p.1 y₁ * k₂ p.2 y₂ ∂F.toJordanDecomposition.posPart) -
      (∫ p, k₁ p.1 y₁ * k₂ p.2 y₂ ∂F.toJordanDecomposition.negPart) = 0 := fun y₁ y₂ ↦
    integral_kernel_eq_zero_of_kernelQuadForm_eq_zero
      (isBoundedMeasurableKernel_prod hk₁ hk₂) F hq0 (y₁, y₂)
  have hstep1 (y₂ : X₂) (B₁ : Set X₁) (hB₁ : MeasurableSet B₁) :
      (∫ p, (Prod.fst ⁻¹' B₁).indicator (1 : X₁ × X₂ → ℝ) p * k₂ p.2 y₂
        ∂F.toJordanDecomposition.posPart) -
      (∫ p, (Prod.fst ⁻¹' B₁).indicator (1 : X₁ × X₂ → ℝ) p * k₂ p.2 y₂
        ∂F.toJordanDecomposition.negPart) = 0 := by
    let g₂ : X₁ × X₂ → ℝ := fun p ↦ k₂ p.2 y₂
    have hg₂_meas : Measurable g₂ :=
      (hk₂.measurable.comp (measurable_id.prodMk measurable_const)).comp measurable_snd
    have hg₂_bdd : ∀ p, |g₂ p| ≤ C₂ := fun p ↦ hC₂ p.2 y₂
    let ν := weightedMapSignedMeasure Prod.fst g₂ hg₂_bdd F
    have hν_zm : SignedMeasure.isZeroMass ν := by
      rw [SignedMeasure.isZeroMass_iff]
      dsimp only [ν]
      rw [weightedMapSignedMeasure_apply measurable_fst hg₂_meas hg₂_bdd F MeasurableSet.univ]
      simp only [Set.preimage_univ, Set.indicator_univ, Pi.one_apply, one_mul]
      rw [integral_sub_of_toSignedMeasure_sub_eq rfl hg₂_meas hg₂_bdd]
      have hP₀_g₂ : (∫ p, g₂ p ∂P₀) = ∫ x₂, k₂ x₂ y₂ ∂P₂ :=
        (integral_map measurable_snd.aemeasurable
          (hk₂.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).symm
      have hprod_g₂ : (∫ p, g₂ p ∂(P₁.prod P₂)) = ∫ x₂, k₂ x₂ y₂ ∂P₂ := by
        rw [integral_prod _ (integrable_of_measurable_bdd _ hg₂_meas hg₂_bdd)]
        dsimp only [g₂]
        rw [integral_const, smul_eq_mul]
        have hP₁_univ : P₁.real Set.univ = 1 := by
          simp [P₁, measureReal_def, Measure.map_apply measurable_fst MeasurableSet.univ, P₀]
        rw [hP₁_univ, one_mul]
      rw [hP₀_g₂, hprod_g₂, sub_self]
    have hν_quad : SignedMeasure.kernelQuadForm k₁ ν = 0 := by
      refine kernelQuadForm_eq_zero_of_integral_eq hk₁ ν fun y₁ ↦ ?_
      dsimp only [ν]
      rw [integral_weightedMapSignedMeasure_sub measurable_fst hg₂_meas hg₂_bdd F
        (φ := fun x₁ ↦ k₁ x₁ y₁)
        (hk₁.measurable.comp (measurable_id.prodMk measurable_const)) fun x₁ ↦ hC₁ x₁ y₁]
      exact hpoint y₁ y₂
    have hν_zero : ν = 0 := by
      by_contra hne
      have hpos := ((SignedMeasure.isCharacteristicKernel_def k₁).mp hchar₁) ν hν_zm hne
      linarith
    have hνB₁ : ν B₁ = 0 := by rw [hν_zero, zero_apply]
    dsimp only [ν] at hνB₁
    rwa [weightedMapSignedMeasure_apply measurable_fst hg₂_meas hg₂_bdd F hB₁] at hνB₁
  have hstep2 (B₁ : Set X₁) (hB₁ : MeasurableSet B₁) (B₂ : Set X₂) (hB₂ : MeasurableSet B₂) :
      F (B₁ ×ˢ B₂) = 0 := by
    let g₁ : X₁ × X₂ → ℝ := fun p ↦ (Prod.fst ⁻¹' B₁).indicator (1 : X₁ × X₂ → ℝ) p
    have hg₁_meas : Measurable g₁ := measurable_const.indicator (measurable_fst hB₁)
    have hg₁_bdd : ∀ p, |g₁ p| ≤ 1 := fun p ↦ by
      dsimp only [g₁]; by_cases hp : p ∈ Prod.fst ⁻¹' B₁ <;> simp [hp]
    let θ := weightedMapSignedMeasure Prod.snd g₁ hg₁_bdd F
    have hθ_zm : SignedMeasure.isZeroMass θ := by
      rw [SignedMeasure.isZeroMass_iff]
      dsimp only [θ]
      rw [weightedMapSignedMeasure_apply measurable_snd hg₁_meas hg₁_bdd F MeasurableSet.univ]
      simp only [Set.preimage_univ, Set.indicator_univ, Pi.one_apply, one_mul]
      rw [integral_sub_of_toSignedMeasure_sub_eq rfl hg₁_meas hg₁_bdd]
      have hP₀_g₁ : (∫ p, g₁ p ∂P₀) = P₁.real B₁ := by
        simp [g₁, P₁, integral_indicator (measurable_fst hB₁), measureReal_def,
          Measure.map_apply measurable_fst hB₁]
      have hprod_g₁ : (∫ p, g₁ p ∂(P₁.prod P₂)) = P₁.real B₁ := by
        have hpre_eq : (Prod.fst ⁻¹' B₁ : Set (X₁ × X₂)) = B₁ ×ˢ Set.univ := by ext p; simp
        rw [show g₁ = (Prod.fst ⁻¹' B₁).indicator (1 : X₁ × X₂ → ℝ) from rfl,
          hpre_eq, integral_indicator (hB₁.prod MeasurableSet.univ)]
        simp only [Pi.one_apply, setIntegral_const, Measure.prod_prod, measure_univ, mul_one, P₂,
          Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, P₀,
          measureReal_def, smul_eq_mul]
      rw [hP₀_g₁, hprod_g₁, sub_self]
    have hθ_quad : SignedMeasure.kernelQuadForm k₂ θ = 0 := by
      refine kernelQuadForm_eq_zero_of_integral_eq hk₂ θ fun y₂ ↦ ?_
      dsimp only [θ]
      rw [integral_weightedMapSignedMeasure_sub measurable_snd hg₁_meas hg₁_bdd F
        (φ := fun x₂ ↦ k₂ x₂ y₂)
        (hk₂.measurable.comp (measurable_id.prodMk measurable_const)) fun x₂ ↦ hC₂ x₂ y₂]
      simp_rw [mul_comm (k₂ _ y₂) (g₁ _)]
      exact hstep1 y₂ B₁ hB₁
    have hθ_zero : θ = 0 := by
      by_contra hne
      have hpos := ((SignedMeasure.isCharacteristicKernel_def k₂).mp hchar₂) θ hθ_zm hne
      linarith
    have hθB₂ : θ B₂ = 0 := by rw [hθ_zero, zero_apply]
    dsimp only [θ] at hθB₂
    rw [weightedMapSignedMeasure_apply measurable_snd hg₁_meas hg₁_bdd F hB₂] at hθB₂
    have hrect_eq : (fun p : X₁ × X₂ ↦
        (Prod.snd ⁻¹' B₂).indicator (1 : X₁ × X₂ → ℝ) p * g₁ p) =
        (B₁ ×ˢ B₂).indicator (1 : X₁ × X₂ → ℝ) := by
      ext p; dsimp only [g₁]
      by_cases hp1 : p.1 ∈ B₁ <;> by_cases hp2 : p.2 ∈ B₂ <;> simp [hp1, hp2]
    have hsub_rect := integral_sub_of_toSignedMeasure_sub_eq
      (rfl : F = P₀.toSignedMeasure - (P₁.prod P₂).toSignedMeasure)
      (f := (B₁ ×ˢ B₂).indicator (1 : X₁ × X₂ → ℝ)) (M := 1)
      (measurable_const.indicator (hB₁.prod hB₂)) fun p ↦ by
        by_cases hp : p ∈ B₁ ×ˢ B₂ <;> simp [hp]
    rw [hrect_eq, hsub_rect] at hθB₂
    have hrect_meas : MeasurableSet (B₁ ×ˢ B₂) := hB₁.prod hB₂
    dsimp only [F]
    rw [toSignedMeasure_sub_apply _ _ hrect_meas]
    simpa [integral_indicator hrect_meas, measureReal_def] using hθB₂
  refine Measure.ext_prod fun {B₁ B₂} hB₁ hB₂ ↦ ?_
  have h0 := hstep2 B₁ hB₁ B₂ hB₂
  dsimp only [F] at h0
  rw [toSignedMeasure_sub_apply _ _ (hB₁.prod hB₂), sub_eq_zero] at h0
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h0

/-- Theorem 3(i): if bounded measurable kernels `k 0` and
`k 1` on measurable spaces `X 0` and `X 1` are characteristic, then `tensorProductKernel k` on the
product measurable space `∀ i : Fin 2, X i` is $\mathcal{I}$-characteristic. (In Section 5.3,
second-countable Borel spaces ensure that the Borel $\sigma$-algebra of the product coincides with
the product $\sigma$-algebra.) -/
theorem isICharacteristic_prod_of_isCharacteristic {X : Fin 2 → Type*}
    [∀ i, MeasurableSpace (X i)]
    {k : ∀ i : Fin 2, X i → X i → ℝ}
    (hk : ∀ i, IsBoundedMeasurableKernel (k i))
    (hchar : ∀ i, SignedMeasure.IsCharacteristicKernel (k i)) :
    IsICharacteristic k := by
  rw [isICharacteristic_iff_kernelQuadForm_eq_zero_iff_eq_pi hk]
  intro P
  let e : (∀ i : Fin 2, X i) ≃ᵐ X 0 × X 1 := MeasurableEquiv.piFinTwo X
  let P₀ : Measure (∀ i : Fin 2, X i) := P
  have hmap_prob : IsProbabilityMeasure (P₀.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let P_prod : ProbabilityMeasure (X 0 × X 1) := ⟨P₀.map e, hmap_prob⟩
  have hP_prod_coe : (P_prod : Measure (X 0 × X 1)) = P₀.map e := rfl
  have hpi_map : ((P_prod : Measure (X 0 × X 1)).map Prod.fst).prod
      ((P_prod : Measure (X 0 × X 1)).map Prod.snd) =
      (Measure.pi fun i : Fin 2 ↦ P₀.map (Function.eval i)).map e := by
    have hm0 : (P_prod : Measure (X 0 × X 1)).map Prod.fst = P₀.map (Function.eval 0) := by
      rw [hP_prod_coe, Measure.map_map measurable_fst e.measurable]; rfl
    have hm1 : (P_prod : Measure (X 0 × X 1)).map Prod.snd = P₀.map (Function.eval 1) := by
      rw [hP_prod_coe, Measure.map_map measurable_snd e.measurable]; rfl
    rw [hm0, hm1]
    refine (Measure.ext_prod fun {A B} hA hB ↦ ?_).symm
    rw [Measure.map_apply e.measurable (hA.prod hB), Measure.prod_prod]
    have hpre : e ⁻¹' (A ×ˢ B) =
        Set.univ.pi (fun i : Fin 2 ↦ match i with | 0 => A | 1 => B) := by
      ext x; simp [e, Fin.forall_fin_two]
    rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
  let F : SignedMeasure (∀ i : Fin 2, X i) :=
    P₀.toSignedMeasure - (Measure.pi fun i : Fin 2 ↦ P₀.map (Function.eval i)).toSignedMeasure
  let F_prod : SignedMeasure (X 0 × X 1) :=
    (P_prod : Measure (X 0 × X 1)).toSignedMeasure -
      (((P_prod : Measure (X 0 × X 1)).map Prod.fst).prod
        ((P_prod : Measure (X 0 × X 1)).map Prod.snd)).toSignedMeasure
  have hF_push : (F.toJordanDecomposition.posPart.map e).toSignedMeasure -
      (F.toJordanDecomposition.negPart.map e).toSignedMeasure = F_prod := by
    have hmeas := measure_add_eq_of_toSignedMeasure_sub_eq F.toSignedMeasure_toJordanDecomposition
    ext E hE
    have hm_eval := congrArg (fun μ : Measure (∀ i : Fin 2, X i) ↦ (μ (e ⁻¹' E)).toReal) hmeas
    rw [toReal_add_measure, toReal_add_measure] at hm_eval
    have hprod_eval := congrArg (fun μ : Measure (X 0 × X 1) ↦ (μ E).toReal) hpi_map
    dsimp only [F_prod]
    rw [toSignedMeasure_sub_apply _ _ hE, toSignedMeasure_sub_apply _ _ hE, hprod_eval,
      hP_prod_coe]
    simp only [Measure.map_apply e.measurable hE]
    linarith
  have hquad_eq :
      SignedMeasure.kernelQuadForm (tensorProductKernel k) F =
      SignedMeasure.kernelQuadForm (fun p q : X 0 × X 1 ↦ k 0 p.1 q.1 * k 1 p.2 q.2) F_prod := by
    rw [← hF_push, kernelQuadForm_map_measurableEquiv e
      (isBoundedMeasurableKernel_prod (hk 0) (hk 1)) F]
    congr 1; ext x y; rw [tensorProductKernel_apply, Fin.prod_univ_two]; rfl
  constructor
  · intro hq0
    change SignedMeasure.kernelQuadForm (tensorProductKernel k) F = 0 at hq0
    rw [hquad_eq] at hq0
    have hprod_eq := isICharacteristic_prod_two (hk 0) (hk 1) (hchar 0) (hchar 1) P_prod hq0
    rw [hpi_map, hP_prod_coe] at hprod_eq
    ext E hE
    have h1 := congrArg (fun μ : Measure (X 0 × X 1) ↦ μ (e '' E)) hprod_eq
    simpa only [Measure.map_apply e.measurable (e.measurableSet_image.mpr hE),
      Set.preimage_image_eq _ e.injective] using h1
  · intro hpi
    change P₀ = Measure.pi fun i : Fin 2 ↦ P₀.map (Function.eval i) at hpi
    change SignedMeasure.kernelQuadForm (tensorProductKernel k) F = 0
    rw [hquad_eq, show F_prod = 0 by
      dsimp only [F_prod]; rw [toSignedMeasure_sub_eq_zero_iff, hpi_map, hP_prod_coe]
      conv_lhs => rw [hpi],
      SignedMeasure.kernelQuadForm_zero]

/-- Theorem 3(ii): on nontrivial Hausdorff Borel spaces
`X m` with `2 ≤ Fintype.card ι`, if `tensorProductKernel k` is $\mathcal{I}$-characteristic, then
every factor kernel `k m` is characteristic. -/
theorem isCharacteristic_of_isICharacteristic_tensorProductKernel
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {X : ι → Type*} [∀ m, TopologicalSpace (X m)] [∀ m, T2Space (X m)]
    [∀ m, Nontrivial (X m)] [∀ m, MeasurableSpace (X m)] [∀ m, BorelSpace (X m)]
    {k : ∀ m, X m → X m → ℝ} (hk : ∀ m, IsBoundedMeasurableKernel (k m))
    (hI : IsICharacteristic k) :
    ∀ m, SignedMeasure.IsCharacteristicKernel (k m) := by
  classical
  rw [isICharacteristic_iff_kernelQuadForm_eq_zero_iff_eq_pi hk] at hI
  intro m₁
  rw [SignedMeasure.isCharacteristicKernel_def]
  intro s₁ hs₁_zm hs₁_ne
  refine lt_of_le_of_ne ((hk m₁).kernelQuadForm_nonneg s₁) ?_
  intro hq₁0
  obtain ⟨m₂, _, hm₂_ne⟩ : ∃ m₂ ∈ (Finset.univ : Finset ι), m₂ ≠ m₁ :=
    Finset.exists_mem_ne (by simpa using (lt_of_lt_of_le Nat.one_lt_two hcard)) m₁
  obtain ⟨z, z', hzz'⟩ := exists_pair_ne (X m₂)
  obtain ⟨U₂, V₂, hU₂_open, _, hzU₂, hz'V₂, hdisj₂⟩ := t2_separation hzz'
  have hB₂_meas : MeasurableSet U₂ := hU₂_open.measurableSet
  have hz'_not_U₂ : z' ∉ U₂ := fun hz'U₂ ↦ Set.disjoint_left.mp hdisj₂ hz'U₂ hz'V₂
  let x₀ : ∀ m, X m := fun m ↦ Classical.arbitrary (X m)
  set j₁ := s₁.toJordanDecomposition
  have hj₁_eq : j₁.posPart.toSignedMeasure - j₁.negPart.toSignedMeasure = s₁ :=
    s₁.toSignedMeasure_toJordanDecomposition
  have hmass_eq : j₁.posPart.real Set.univ = j₁.negPart.real Set.univ := by
    have h0 : s₁ Set.univ = 0 := (SignedMeasure.isZeroMass_iff s₁).mp hs₁_zm
    rw [← hj₁_eq, toSignedMeasure_sub_apply _ _ MeasurableSet.univ] at h0
    rw [measureReal_def, measureReal_def]
    linarith
  have hpos_ne_zero : j₁.posPart Set.univ ≠ 0 := by
    intro h0
    have hpos0 : j₁.posPart = 0 := Measure.measure_univ_eq_zero.mp h0
    have hneg_real0 : j₁.negPart.real Set.univ = 0 := by rw [← hmass_eq, hpos0]; simp
    have hneg0 : j₁.negPart = 0 :=
      Measure.measure_univ_eq_zero.mp
        ((ENNReal.toReal_eq_zero_iff _).mp hneg_real0 |>.resolve_right (measure_ne_top _ _))
    exact hs₁_ne ((jordan_posPart_eq_negPart_iff s₁).mp (hpos0.trans hneg0.symm))
  let c : ℝ := j₁.posPart.real Set.univ
  have hc_pos : 0 < c := ENNReal.toReal_pos hpos_ne_zero (measure_ne_top _ _)
  let P₁ : Measure (X m₁) := (j₁.posPart Set.univ)⁻¹ • j₁.posPart
  let P₁' : Measure (X m₁) := (j₁.negPart Set.univ)⁻¹ • j₁.negPart
  have hneg_univ : j₁.negPart Set.univ = j₁.posPart Set.univ :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hmass_eq.symm
  have hP₁_prob : IsProbabilityMeasure P₁ :=
    ⟨by simp [P₁, ENNReal.inv_mul_cancel hpos_ne_zero (measure_ne_top _ _)]⟩
  have hP₁'_prob : IsProbabilityMeasure P₁' :=
    ⟨by simp [P₁', hneg_univ, ENNReal.inv_mul_cancel hpos_ne_zero (measure_ne_top _ _)]⟩
  have hP₁_sub_P₁' : P₁.toSignedMeasure - P₁'.toSignedMeasure = c⁻¹ • s₁ := by
    ext E hE
    change (P₁.toSignedMeasure - P₁'.toSignedMeasure) E = c⁻¹ * s₁ E
    rw [toSignedMeasure_sub_apply P₁ P₁' hE, ← hj₁_eq,
      toSignedMeasure_sub_apply j₁.posPart j₁.negPart hE]
    dsimp only [P₁, P₁', c]
    rw [hneg_univ, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def]
    ring
  have hP₁_ne_P₁' : P₁ ≠ P₁' := fun heq ↦ by
    have h0 : c⁻¹ • s₁ = 0 := by
      rw [← hP₁_sub_P₁', (toSignedMeasure_sub_eq_zero_iff P₁ P₁').mpr heq]
    rw [smul_eq_zero] at h0
    exact (inv_ne_zero hc_pos.ne') (h0.resolve_right hs₁_ne)
  let μA : ∀ m, Measure (X m) := fun m ↦
    if h1 : m = m₁ then h1 ▸ P₁
    else if h2 : m = m₂ then h2 ▸ Measure.dirac z
    else Measure.dirac (x₀ m)
  let μB : ∀ m, Measure (X m) := fun m ↦
    if h1 : m = m₁ then h1 ▸ P₁'
    else if h2 : m = m₂ then h2 ▸ Measure.dirac z'
    else Measure.dirac (x₀ m)
  have hμA_prob : ∀ m, IsProbabilityMeasure (μA m) := fun m ↦ by
    dsimp only [μA]; split_ifs with h1 h2 <;> [subst h1; subst h2; skip] <;> infer_instance
  have hμB_prob : ∀ m, IsProbabilityMeasure (μB m) := fun m ↦ by
    dsimp only [μB]; split_ifs with h1 h2 <;> [subst h1; subst h2; skip] <;> infer_instance
  let P₀ : Measure (∀ m, X m) :=
    (1 / 2 : ℝ≥0∞) • Measure.pi μA + (1 / 2 : ℝ≥0∞) • Measure.pi μB
  have hP₀_univ : P₀ Set.univ = 1 := by
    simp only [P₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have : IsFiniteMeasure P₀ := ⟨by rw [hP₀_univ]; exact ENNReal.one_lt_top⟩
  let P : ProbabilityMeasure (∀ m, X m) := ⟨P₀, ⟨hP₀_univ⟩⟩
  let F : SignedMeasure (∀ m, X m) :=
    P₀.toSignedMeasure - (Measure.pi fun m ↦ P₀.map (Function.eval m)).toSignedMeasure
  let s : ∀ m, SignedMeasure (X m) := fun m ↦
    if h1 : m = m₁ then h1 ▸ ((1 / 4 : ℝ) • (P₁.toSignedMeasure - P₁'.toSignedMeasure))
    else if h2 : m = m₂ then
      h2 ▸ ((Measure.dirac z).toSignedMeasure - (Measure.dirac z').toSignedMeasure)
    else (Measure.dirac (x₀ m)).toSignedMeasure
  have hmarg_eval (m : ι) :
      P₀.map (Function.eval m) = (1 / 2 : ℝ≥0∞) • μA m + (1 / 2 : ℝ≥0∞) • μB m := by
    ext E hE
    rw [Measure.map_apply (measurable_pi_apply m) hE]
    simp only [P₀, add_apply, smul_apply, smul_eq_mul]
    rw [← Measure.map_apply (measurable_pi_apply m) hE,
      ← Measure.map_apply (measurable_pi_apply m) hE,
      (measurePreserving_eval μA m).map_eq, (measurePreserving_eval μB m).map_eq]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hmarg_apply (m : ι) (E : Set (X m)) :
      ((P₀.map (Function.eval m)) E).toReal =
        (1 / 2) * (μA m E).toReal + (1 / 2) * (μB m E).toReal := by
    rw [hmarg_eval m, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hhalf]
  have hF_eq_prod : F = signedMeasureProd s := by
    refine signedMeasure_eq_of_univ_pi_eq F (signedMeasureProd s) fun A hA ↦ ?_
    rw [signedMeasureProd_univ_pi s hA]; dsimp only [F, P₀]
    rw [toSignedMeasure_sub_apply _ _ (MeasurableSet.univ_pi hA), add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hhalf,
      Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
      ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod]
    have hsplit (f : ι → ℝ) :
        (∏ m, f m) = f m₁ * (f m₂ * ∏ m ∈ (Finset.univ.erase m₁).erase m₂, f m) := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ m₁),
        ← Finset.mul_prod_erase (Finset.univ.erase m₁) f
          (Finset.mem_erase.mpr ⟨hm₂_ne, Finset.mem_univ m₂⟩)]
    have hrest_eq (g : ι → ℝ) (hg : ∀ m, m ≠ m₁ → m ≠ m₂ → g m = (s m) (A m)) :
        (∏ m ∈ (Finset.univ.erase m₁).erase m₂, g m) =
          ∏ m ∈ (Finset.univ.erase m₁).erase m₂, (s m) (A m) :=
      Finset.prod_congr rfl fun m hm ↦ hg m
        (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Finset.mem_erase.mp hm).1
    have hrestA := hrest_eq (fun m ↦ (μA m (A m)).toReal) fun m h1 h2 ↦ by
      simp [μA, s, h1, h2, Measure.toSignedMeasure_apply_measurable (hA m), measureReal_def]
    have hrestB := hrest_eq (fun m ↦ (μB m (A m)).toReal) fun m h1 h2 ↦ by
      simp [μB, s, h1, h2, Measure.toSignedMeasure_apply_measurable (hA m), measureReal_def]
    have hrestM := hrest_eq (fun m ↦ ((P₀.map (Function.eval m)) (A m)).toReal) fun m h1 h2 ↦ by
      rw [hmarg_apply m]; simp only [μA, μB, s, h1, h2, ↓reduceDIte,
        Measure.toSignedMeasure_apply_measurable (hA m), measureReal_def]; ring
    rw [hsplit (fun m ↦ (μA m (A m)).toReal), hsplit (fun m ↦ (μB m (A m)).toReal),
      hsplit (fun m ↦ ((P₀.map (Function.eval m)) (A m)).toReal),
      hsplit (fun m ↦ (s m) (A m)), hrestA, hrestB, hrestM, hmarg_apply m₁, hmarg_apply m₂]
    simp [μA, μB, s, hm₂_ne, smul_apply, toSignedMeasure_sub_apply _ _ (hA m₁),
      toSignedMeasure_sub_apply _ _ (hA m₂)]
    ring
  have hex_B₁ : ∃ B₁ : Set (X m₁), MeasurableSet B₁ ∧ P₁ B₁ ≠ P₁' B₁ := by
    by_contra! hall; exact hP₁_ne_P₁' (Measure.ext fun B₁ hB₁ ↦ hall B₁ hB₁)
  obtain ⟨B₁, hB₁_meas, hP₁_B₁_ne⟩ := hex_B₁
  let R : ∀ m, Set (X m) := fun m ↦
    if h1 : m = m₁ then h1 ▸ B₁ else if h2 : m = m₂ then h2 ▸ U₂ else Set.univ
  have hR_meas : ∀ m, MeasurableSet (R m) := fun m ↦ by
    dsimp only [R]; split_ifs with h1 h2
    · subst h1; exact hB₁_meas
    · subst h2; exact hB₂_meas
    · exact MeasurableSet.univ
  have hF_ne : F ≠ 0 := fun hF0 ↦ by
    have hFR0 : F (Set.univ.pi R) = 0 := by rw [hF0, zero_apply]
    rw [hF_eq_prod, signedMeasureProd_univ_pi s hR_meas] at hFR0
    refine (Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_) hFR0
    by_cases hm1 : m = m₁
    · subst hm1; simp only [s, R, ↓reduceDIte, smul_apply, smul_eq_mul]
      rw [toSignedMeasure_sub_apply P₁ P₁' hB₁_meas]; intro h0
      exact hP₁_B₁_ne ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (measure_ne_top _ _)).mp (by linarith))
    · by_cases hm2 : m = m₂
      · subst hm2; simp only [s, R, hm₂_ne, ↓reduceDIte]
        rw [toSignedMeasure_sub_apply _ _ hB₂_meas, Measure.dirac_apply_of_mem hzU₂,
          Measure.dirac_apply' z' hB₂_meas, Set.indicator_of_notMem hz'_not_U₂]; norm_num
      · simp [s, R, hm1, hm2, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
          measureReal_def]
  have hF_quad0 : SignedMeasure.kernelQuadForm (tensorProductKernel k) F = 0 := by
    rw [hF_eq_prod, kernelQuadForm_tensorProductKernel_signedMeasureProd hk s]
    refine Finset.prod_eq_zero (Finset.mem_univ m₁) ?_
    simp only [s, ↓reduceDIte, hP₁_sub_P₁', smul_smul]
    set t : ℝ := (1 / 4 : ℝ) * c⁻¹
    have ht_pos : 0 ≤ t := mul_nonneg (by norm_num) (inv_nonneg.mpr hc_pos.le)
    have hfin_t (γ : Measure (X m₁)) [IsFiniteMeasure γ] :
        IsFiniteMeasure (ENNReal.ofReal t • γ) :=
      ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)]⟩
    have := hfin_t j₁.posPart; have := hfin_t j₁.negPart
    have hts_eq : t • s₁ =
        (ENNReal.ofReal t • j₁.posPart).toSignedMeasure -
        (ENNReal.ofReal t • j₁.negPart).toSignedMeasure := by
      ext E hE
      rw [smul_apply, toSignedMeasure_sub_apply _ _ hE, ← hj₁_eq,
        toSignedMeasure_sub_apply j₁.posPart j₁.negPart hE,
        toReal_smul_measure, toReal_smul_measure, ENNReal.toReal_ofReal ht_pos]; ring
    obtain ⟨C₁, hC₁⟩ := (hk m₁).bounded
    rw [hts_eq, SignedMeasure.kernelQuadForm_toSignedMeasure_sub (hk m₁).measurable hC₁]
    simp_rw [integral_smul_measure, smul_eq_mul, integral_const_mul, ENNReal.toReal_ofReal ht_pos]
    rw [SignedMeasure.kernelQuadForm_def] at hq₁0; dsimp only [j₁] at hq₁0 ⊢
    linear_combination -t ^ 2 * hq₁0
  dsimp only [F] at hF_quad0
  exact hF_ne ((toSignedMeasure_sub_eq_zero_iff _ _).mpr ((hI P).mp hF_quad0))

/-! ### Theorem 4 (`\label{thm4:contboundedshiftinv}`, Section 5.5) and Remark 6(ii) -/

private lemma isBoundedMeasurableKernel_of_translationInvariant {V : Type*}
    [NormedAddCommGroup V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {ψ : V → ℝ} (hcont : Continuous ψ)
    (hbdd : ∃ C : ℝ, ∀ z : V, |ψ z| ≤ C)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y)) :
    IsBoundedMeasurableKernel fun x y : V ↦ ψ (x - y) where
  posSemidef := hpd
  measurable := (hcont.comp (continuous_fst.sub continuous_snd)).measurable
  bounded := by obtain ⟨C, hC⟩ := hbdd; exact ⟨C, fun x y ↦ hC (x - y)⟩

private lemma isPositiveDefiniteSub_ofReal_of_posSemidef {W : Type*} [AddCommGroup W] {ψ : W → ℝ}
    (hpd : Matrix.PosSemidef fun x y : W ↦ ψ (x - y)) :
    TauCeti.IsPositiveDefiniteSub fun z : W ↦ (ψ z : ℂ) := by
  have hsymm : ∀ a b : W, ψ (b - a) = ψ (a - b) := kernel_symm_of_posSemidef hpd
  refine TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun n x v ↦ ?_
  let xr : Fin n → ℝ := fun i ↦ (x i).re
  let xi : Fin n → ℝ := fun i ↦ (x i).im
  have hsum_real (y : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, y i * ψ (v i - v j) * y j := by
    simpa only [dotProduct, Matrix.mulVec, Matrix.submatrix, Matrix.of_apply,
      Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc] using
      (hpd.submatrix v).dotProduct_mulVec_nonneg y
  have him_zero :
      (∑ i, ∑ j, (xr i * ψ (v i - v j) * xi j - xi i * ψ (v i - v j) * xr j)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm (f := fun i j ↦ xi i * ψ (v i - v j) * xr j)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm (v j) (v i)]; ring
  have heq : (∑ i, ∑ j, x i * starRingEnd ℂ (x j) * (ψ (v i - v j) : ℂ)) =
      (((∑ i, ∑ j, xr i * ψ (v i - v j) * xr j) +
        (∑ i, ∑ j, xi i * ψ (v i - v j) * xi j) : ℝ) : ℂ) := by
    have hpt : ∀ i j, x i * starRingEnd ℂ (x j) * (ψ (v i - v j) : ℂ) =
        ((xr i * ψ (v i - v j) * xr j + xi i * ψ (v i - v j) * xi j : ℝ) : ℂ) +
        Complex.I *
          ((xi i * ψ (v i - v j) * xr j - xr i * ψ (v i - v j) * xi j : ℝ) : ℂ) := by
      intro i j; apply Complex.ext <;> simp [xr, xi] <;> ring
    have him2 :
        (∑ i, ∑ j, (xi i * ψ (v i - v j) * xr j - xr i * ψ (v i - v j) * xi j)) = 0 := by
      have : ∀ i j, xi i * ψ (v i - v j) * xr j - xr i * ψ (v i - v j) * xi j =
          -(xr i * ψ (v i - v j) * xi j - xi i * ψ (v i - v j) * xr j) := fun i j ↦ by ring
      simp_rw [this, Finset.sum_neg_distrib, him_zero, neg_zero]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
      him2, Complex.ofReal_zero, mul_zero, add_zero]
    congr 1; simp_rw [Finset.sum_add_distrib]
  rw [heq, Complex.zero_le_real]
  exact add_nonneg (hsum_real xr) (hsum_real xi)

private lemma isC0UniversalKernel_of_isCharacteristicKernel_translationInvariant {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    {ψ : V → ℝ} (hcont : Continuous ψ)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hchar : SignedMeasure.IsCharacteristicKernel fun x y : V ↦ ψ (x - y)) :
    SignedMeasure.IsC0UniversalKernel fun x y : V ↦ ψ (x - y) := by
  have hsupp : Measure.support (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) = Set.univ :=
    (SignedMeasure.isCharacteristicKernel_translationInvariant_iff_support_eq_univ hcont hpd).mp
      hchar
  rw [SignedMeasure.isC0UniversalKernel_def]
  intro s hsne
  set Λ := TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)
  have hnonneg : 0 ≤ SignedMeasure.kernelQuadForm (fun x y : V ↦ ψ (x - y)) s := by
    rw [SignedMeasure.kernelQuadForm_translationInvariant_eq hcont hpd s]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  have hquad0 : ∫ q, ‖SignedMeasure.signedFourierTransform s q‖ ^ 2 ∂Λ = 0 := by
    rw [← SignedMeasure.kernelQuadForm_translationInvariant_eq hcont hpd s, ← heq]
  have hcont_atom : Continuous fun p : V × V ↦ TauCeti.fourierAtom p.1 p.2 :=
    (TauCeti.contDiff_uncurry_fourierAtom (n := 0)).continuous
  have hcont_ft : Continuous (SignedMeasure.signedFourierTransform s) := by
    have heq_ft : SignedMeasure.signedFourierTransform s = fun q : V ↦
        (∫ x, TauCeti.fourierAtom q x ∂s.toJordanDecomposition.posPart) -
        (∫ x, TauCeti.fourierAtom q x ∂s.toJordanDecomposition.negPart) := by
      ext q; exact SignedMeasure.signedFourierTransform_def s q
    rw [heq_ft]
    refine Continuous.sub ?_ ?_ <;>
      exact continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
        (fun q ↦ (TauCeti.continuous_fourierAtom q).aestronglyMeasurable)
        (fun q ↦ ae_of_all _ fun x ↦ by rw [TauCeti.norm_fourierAtom])
        (integrable_const _)
        (ae_of_all _ fun x ↦ hcont_atom.comp (continuous_id.prodMk continuous_const))
  have hint_sq : Integrable (fun q : V ↦ ‖SignedMeasure.signedFourierTransform s q‖ ^ 2) Λ := by
    set j := s.toJordanDecomposition
    refine Integrable.of_bound ((hcont_ft.norm.pow 2).aestronglyMeasurable)
      ((j.posPart.real Set.univ + j.negPart.real Set.univ) ^ 2) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), SignedMeasure.signedFourierTransform_def]
    dsimp only
    have hnorm_le : ‖(∫ x, TauCeti.fourierAtom q x ∂j.posPart) -
        (∫ x, TauCeti.fourierAtom q x ∂j.negPart)‖ ≤
        j.posPart.real Set.univ + j.negPart.real Set.univ := by
      calc ‖(∫ x, TauCeti.fourierAtom q x ∂j.posPart) -
            (∫ x, TauCeti.fourierAtom q x ∂j.negPart)‖
          ≤ ‖∫ x, TauCeti.fourierAtom q x ∂j.posPart‖ +
            ‖∫ x, TauCeti.fourierAtom q x ∂j.negPart‖ := norm_sub_le _ _
        _ ≤ (∫ x, ‖TauCeti.fourierAtom q x‖ ∂j.posPart) +
            (∫ x, ‖TauCeti.fourierAtom q x‖ ∂j.negPart) :=
            add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
        _ = j.posPart.real Set.univ + j.negPart.real Set.univ := by
            simp_rw [TauCeti.norm_fourierAtom]; simp
    have hnonneg_sum : 0 ≤ j.posPart.real Set.univ + j.negPart.real Set.univ :=
      add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    nlinarith [norm_nonneg ((∫ x, TauCeti.fourierAtom q x ∂j.posPart) -
      (∫ x, TauCeti.fourierAtom q x ∂j.negPart))]
  have hae : (fun q ↦ ‖SignedMeasure.signedFourierTransform s q‖ ^ 2) =ᵐ[Λ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hquad0
  have hall_zero : ∀ q : V, SignedMeasure.signedFourierTransform s q = 0 := fun q ↦ by
    by_contra hne
    have hq_mem : q ∈ Measure.support Λ := by rw [hsupp]; exact Set.mem_univ q
    rw [Measure.support_eq_forall_isOpen] at hq_mem
    have hu_pos : 0 < Λ {q' : V | SignedMeasure.signedFourierTransform s q' ≠ 0} :=
      hq_mem _ hne (isOpen_ne_fun hcont_ft continuous_const)
    exact hu_pos.ne' (measure_mono_null
      (fun q' (hq' : SignedMeasure.signedFourierTransform s q' ≠ 0) ↦ by
        simp [norm_eq_zero, hq']) (ae_iff.mp hae))
  exact hsne ((jordan_posPart_eq_negPart_iff s).mp
    (TauCeti.Measure.ext_of_forall_integral_fourierAtom_eq fun q ↦ by
      have hq := hall_zero q; rw [SignedMeasure.signedFourierTransform_def] at hq
      exact sub_eq_zero.mp hq))

/-- Theorem 4 (`\label{thm4:contboundedshiftinv}`, Section 5.5): for continuous bounded
translation-invariant positive-semidefinite kernels $k_m(x_m, y_m) = \psi_m(x_m - y_m)$ on
nontrivial finite-dimensional real inner-product spaces $V_m$ ($m \in \iota$, $|\iota| \ge 2$),
all five characteristic notions coincide. -/
theorem tfae_translationInvariant_tensorProductKernel
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {V : ι → Type*} [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℝ (V m)]
    [∀ m, FiniteDimensional ℝ (V m)] [∀ m, Nontrivial (V m)]
    [∀ m, MeasurableSpace (V m)] [∀ m, BorelSpace (V m)]
    {ψ : ∀ m, V m → ℝ}
    (hcont : ∀ m, Continuous (ψ m))
    (hbdd : ∀ m, ∃ C : ℝ, ∀ z : V m, |ψ m z| ≤ C)
    (hpd : ∀ m, Matrix.PosSemidef fun x y : V m ↦ ψ m (x - y)) :
    let k : ∀ m, V m → V m → ℝ := fun m x y ↦ ψ m (x - y)
    List.TFAE [
      ∀ m, SignedMeasure.IsCharacteristicKernel (k m),
      IsTensorZeroCharacteristic k,
      IsTensorCharacteristic k,
      IsICharacteristic k,
      SignedMeasure.IsCharacteristicKernel (tensorProductKernel k)
    ] := by
  classical
  intro k
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hk : ∀ m, IsBoundedMeasurableKernel (k m) := fun m ↦
    isBoundedMeasurableKernel_of_translationInvariant (hcont m) (hbdd m) (hpd m)
  tfae_have 1 ↔ 2 := (isTensorZeroCharacteristic_iff_forall_isCharacteristic hk).symm
  tfae_have 5 → 3 := isCharacteristic_implies_isTensorCharacteristic
  tfae_have 3 → 2 := isTensorCharacteristic_implies_isTensorZeroCharacteristic
  tfae_have 5 → 4 := isCharacteristic_implies_isICharacteristic
  tfae_have 4 → 1 := isCharacteristic_of_isICharacteristic_tensorProductKernel hcard hk
  tfae_have 1 → 5 := by
    intro hchar
    let W := PiLp 2 V
    let : MeasurableSpace W := borel W
    have : BorelSpace W := ⟨rfl⟩
    have : FiniteDimensional ℝ W :=
      (PiLp.continuousLinearEquiv 2 ℝ V).symm.toLinearEquiv.finiteDimensional
    let e : (∀ m, V m) ≃ₜ W := (PiLp.homeomorph 2 V).symm
    have : Inhabited ι := Classical.inhabited_of_nonempty ‹Nonempty ι›
    have : Nontrivial W := e.symm.toEquiv.nontrivial
    let em : (∀ m, V m) ≃ᵐ W := e.toMeasurableEquiv
    let Ψ : W → ℝ := fun w ↦ ∏ m, ψ m (w m)
    have hΨ_cont : Continuous Ψ :=
      continuous_finsetProd Finset.univ fun m _ ↦
        (hcont m).comp (PiLp.continuous_apply 2 V m)
    have hΨ_pd : Matrix.PosSemidef fun x y : W ↦ Ψ (x - y) := by
      have heq : (fun x y : W ↦ Ψ (x - y)) =
          fun x y : W ↦ tensorProductKernel k (WithLp.ofLp x) (WithLp.ofLp y) := by
        ext x y; dsimp only [Ψ]; rw [tensorProductKernel_apply]; rfl
      rw [heq]; exact (posSemidef_tensorProductKernel hpd).submatrix WithLp.ofLp
    have hΨ_bdd : ∃ C : ℝ, ∀ z : W, |Ψ z| ≤ C := by
      choose C hC using hbdd
      refine ⟨∏ m, max (C m) 0, fun z ↦ ?_⟩
      dsimp only [Ψ]; rw [Finset.abs_prod]
      gcongr with m; exact (hC m (z m)).trans (le_max_left _ _)
    let Λm : ∀ m, Measure (V m) := fun m ↦
      TauCeti.bochnerMeasure fun z : V m ↦ (ψ m z : ℂ)
    have hΛm_supp : ∀ m, Measure.support (Λm m) = Set.univ := fun m ↦
      (SignedMeasure.isCharacteristicKernel_translationInvariant_iff_support_eq_univ
        (hcont m) (hpd m)).mp (hchar m)
    let ΛW : Measure W := (Measure.pi Λm).map em
    have hatom_pi (z q : PiLp 2 V) :
        TauCeti.fourierAtom z q = ∏ m, TauCeti.fourierAtom (z m) (q m) := by
      simp only [TauCeti.fourierAtom_apply, PiLp.inner_apply, Complex.ofReal_sum,
        Finset.mul_sum, Complex.exp_sum]
    have hΛW_eq : ΛW = TauCeti.bochnerMeasure fun z : W ↦ (Ψ z : ℂ) := by
      refine TauCeti.eq_bochnerMeasure ΛW fun z ↦ ?_
      dsimp only [ΛW, Ψ]
      rw [integral_map em.measurable.aemeasurable
        (TauCeti.continuous_fourierAtom z).aestronglyMeasurable,
        show (fun q : ∀ m, V m ↦ TauCeti.fourierAtom z (em q)) =
          fun q ↦ ∏ m, TauCeti.fourierAtom (z m) (q m) from funext fun q ↦ hatom_pi z (em q),
        integral_fintype_prod_eq_prod fun m qm ↦ TauCeti.fourierAtom (z m) qm,
        Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun m _ ↦
        (TauCeti.integral_fourierAtom_bochnerMeasure
          (Complex.continuous_ofReal.comp (hcont m))
          (isPositiveDefiniteSub_ofReal_of_posSemidef (hpd m)) (z m)).symm
    have hΛW_supp : Measure.support (TauCeti.bochnerMeasure fun z : W ↦ (Ψ z : ℂ)) = Set.univ := by
      rw [← hΛW_eq, Set.eq_univ_iff_forall]
      intro w
      rw [Measure.support_eq_forall_isOpen]
      intro U hwU hU_open
      have hpre_open : IsOpen (e ⁻¹' U) := hU_open.preimage (PiLp.homeomorph 2 V).symm.continuous
      obtain ⟨I, u, hu_open, hsub⟩ := isOpen_pi_iff.mp hpre_open (e.symm w) (by simp [hwU])
      let U_pi : ∀ m, Set (V m) := fun m ↦ if m ∈ I then u m else Set.univ
      have hU_pi_open : ∀ m, IsOpen (U_pi m) := fun m ↦ by
        dsimp only [U_pi]; split_ifs with hm
        · exact (hu_open m hm).1
        · exact isOpen_univ
      have hU_pi_mem : ∀ m, (e.symm w) m ∈ U_pi m := fun m ↦ by
        dsimp only [U_pi]; split_ifs with hm
        · exact (hu_open m hm).2
        · exact Set.mem_univ _
      have hU_pi_sub : Set.univ.pi U_pi ⊆ e ⁻¹' U := fun q hq ↦
        hsub fun m hm ↦ by
          have := hq m (Set.mem_univ m)
          have hm' : m ∈ I := Finset.mem_coe.mp hm
          dsimp only [U_pi] at this; split_ifs at this; exact this
      have hpi_pos : 0 < Measure.pi Λm (Set.univ.pi U_pi) := by
        rw [Measure.pi_pi, pos_iff_ne_zero]
        refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ (ne_of_gt ?_)
        have hm_supp : (e.symm w) m ∈ Measure.support (Λm m) := by
          rw [hΛm_supp m]; exact Set.mem_univ _
        rw [Measure.support_eq_forall_isOpen] at hm_supp
        exact hm_supp (U_pi m) (hU_pi_mem m) (hU_pi_open m)
      dsimp only [ΛW]
      rw [Measure.map_apply em.measurable hU_open.measurableSet]
      exact lt_of_lt_of_le hpi_pos (measure_mono hU_pi_sub)
    have hW_char : SignedMeasure.IsCharacteristicKernel fun x y : W ↦ Ψ (x - y) :=
      (SignedMeasure.isCharacteristicKernel_translationInvariant_iff_support_eq_univ
        hΨ_cont hΨ_pd).mpr hΛW_supp
    have hkW : IsBoundedMeasurableKernel fun x y : W ↦ Ψ (x - y) :=
      isBoundedMeasurableKernel_of_translationInvariant hΨ_cont hΨ_bdd hΨ_pd
    rw [SignedMeasure.isCharacteristicKernel_def] at hW_char ⊢
    intro s hzm hsne
    let j := s.toJordanDecomposition
    let sW : SignedMeasure W :=
      (j.posPart.map em).toSignedMeasure - (j.negPart.map em).toSignedMeasure
    have hsW_zm : SignedMeasure.isZeroMass sW := by
      rw [SignedMeasure.isZeroMass_iff]
      dsimp only [sW]
      rw [toSignedMeasure_sub_apply _ _ MeasurableSet.univ,
        Measure.map_apply em.measurable MeasurableSet.univ,
        Measure.map_apply em.measurable MeasurableSet.univ, Set.preimage_univ]
      have h0 : s Set.univ = 0 := (SignedMeasure.isZeroMass_iff s).mp hzm
      rw [← s.toSignedMeasure_toJordanDecomposition] at h0
      change (j.posPart.toSignedMeasure - j.negPart.toSignedMeasure) Set.univ = 0 at h0
      rwa [toSignedMeasure_sub_apply _ _ MeasurableSet.univ] at h0
    have hsW_ne : sW ≠ 0 := fun h0 ↦
      hsne (signedMeasure_eq_zero_of_map_measurableEquiv_eq_zero em h0)
    have hposW := hW_char sW hsW_zm hsW_ne
    have hquadW_eq : SignedMeasure.kernelQuadForm (fun x y : W ↦ Ψ (x - y)) sW =
        SignedMeasure.kernelQuadForm (tensorProductKernel k) s := by
      rw [kernelQuadForm_map_measurableEquiv em hkW s]
      congr 1; ext x y; dsimp only [Ψ]; rw [tensorProductKernel_apply]; rfl
    rwa [hquadW_eq] at hposW
  tfae_finish

/-! ### Theorem 5 (`\label{thm4:prod-of-c0universal}`, Section 5.6) -/

private lemma dirac_toSignedMeasure_ne_zero {X : Type*} [MeasurableSpace X] (x : X) :
    (Measure.dirac x).toSignedMeasure ≠ 0 := by
  intro h0
  have happ := congrArg (fun ν : SignedMeasure X ↦ ν Set.univ) h0
  rw [zero_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
    measureReal_def, Measure.dirac_apply_of_mem (Set.mem_univ _)] at happ
  norm_num at happ

/-- Theorem 5 (`\label{thm4:prod-of-c0universal}`, Section 5.6): on nonempty topological measurable
spaces `X m` ($m \in \iota$) equipped with the product $\sigma$-algebra, the tensor product kernel
$\bigotimes_{m \in \iota} k_m$ of bounded measurable $c_0$-kernels is $c_0$-universal if and only
if each $k_m$ is $c_0$-universal. (Section 5.6 states this for locally compact Polish spaces so
the Borel $\sigma$-algebra of the product agrees with the product $\sigma$-algebra.) -/
theorem isC0Universal_tensorProductKernel_iff {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ m, TopologicalSpace (X m)] [∀ m, MeasurableSpace (X m)]
    [∀ m, Nonempty (X m)]
    {k : ∀ m, X m → X m → ℝ}
    (hk : ∀ m, IsBoundedMeasurableKernel (k m))
    (hc0 : ∀ m, IsC0Kernel (k m)) :
    SignedMeasure.IsC0UniversalKernel (tensorProductKernel k) ↔
      ∀ m, SignedMeasure.IsC0UniversalKernel (k m) := by
  classical
  have _ := isC0Kernel_tensorProductKernel_of_bounded hc0 hk
  have hktens := isBoundedMeasurableKernel_tensorProductKernel hk
  constructor
  · intro huniv m₀
    rw [SignedMeasure.isC0UniversalKernel_def] at huniv ⊢
    intro s₀ hs₀_ne
    refine lt_of_le_of_ne ((hk m₀).kernelQuadForm_nonneg s₀) ?_
    intro hq₀0
    let s : ∀ m, SignedMeasure (X m) := fun m ↦
      if h : m = m₀ then h ▸ s₀ else (Measure.dirac (Classical.arbitrary (X m))).toSignedMeasure
    have hs_ne : ∀ m, s m ≠ 0 := fun m ↦ by
      dsimp only [s]; split_ifs with h
      · subst h; exact hs₀_ne
      · exact dirac_toSignedMeasure_ne_zero _
    have hpos := huniv (signedMeasureProd s)
      (mt signedMeasureProd_eq_zero_iff.mp (not_exists.mpr hs_ne))
    rw [kernelQuadForm_tensorProductKernel_signedMeasureProd hk s] at hpos
    have hzero : (∏ m, SignedMeasure.kernelQuadForm (k m) (s m)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [s, hq₀0])
    linarith
  · intro huniv
    rw [SignedMeasure.isC0UniversalKernel_def]
    intro F hF_ne
    refine lt_of_le_of_ne (hktens.kernelQuadForm_nonneg F) ?_
    intro hq0
    let M : ℕ := Fintype.card ι
    let e : ι ≃ Fin M := Fintype.equivFin ι
    let Y : Fin M → Type _ := fun j ↦ X (e.symm j)
    let k' : ∀ j : Fin M, Y j → Y j → ℝ := fun j ↦ k (e.symm j)
    have hk' : ∀ j : Fin M, IsBoundedMeasurableKernel (k' j) := fun j ↦ hk (e.symm j)
    have huniv' : ∀ j : Fin M, SignedMeasure.IsC0UniversalKernel (k' j) := fun j ↦ huniv (e.symm j)
    let em : (∀ j : Fin M, Y j) ≃ᵐ (∀ m : ι, X m) := MeasurableEquiv.piCongrLeft X e.symm
    let F' : SignedMeasure (∀ j : Fin M, Y j) :=
      (F.toJordanDecomposition.posPart.map em.symm).toSignedMeasure -
      (F.toJordanDecomposition.negPart.map em.symm).toSignedMeasure
    have hk'tens := isBoundedMeasurableKernel_tensorProductKernel hk'
    have hq'0 : SignedMeasure.kernelQuadForm (tensorProductKernel k') F' = 0 := by
      rw [kernelQuadForm_map_measurableEquiv em.symm hk'tens F]
      have hkeq : (fun x y : ∀ m, X m ↦ tensorProductKernel k' (em.symm x) (em.symm y)) =
          tensorProductKernel k := by
        ext x y; rw [tensorProductKernel_apply, tensorProductKernel_apply]
        refine (Fintype.prod_equiv e _ _ fun m ↦ ?_).symm
        have hx := congrFun (em.apply_symm_apply x) (e.symm (e m))
        have hy := congrFun (em.apply_symm_apply y) (e.symm (e m))
        simp only [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] at hx hy
        dsimp only [k']; rw [hx, hy, e.symm_apply_apply]
      rw [hkeq, hq0]
    have hpoint := integral_kernel_eq_zero_of_kernelQuadForm_eq_zero hk'tens F' hq'0
    have hind : ∀ m : ℕ, m ≤ M →
        ∀ (B : ∀ j : Fin M, Set (Y j)) (_hB : ∀ j, MeasurableSet (B j))
          (y : ∀ j : Fin M, Y j),
        (∫ x, (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < m),
              (B j).indicator (1 : Y j → ℝ) (x j)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ m ≤ j.val), k' j (x j) (y j))
          ∂F'.toJordanDecomposition.posPart) -
        (∫ x, (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < m),
              (B j).indicator (1 : Y j → ℝ) (x j)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ m ≤ j.val), k' j (x j) (y j))
          ∂F'.toJordanDecomposition.negPart) = 0 := by
      intro m
      induction m with
      | zero =>
        intro _ B _ y
        have hlt0 : Finset.univ.filter (fun j : Fin M ↦ j.val < 0) = ∅ := by ext j; simp
        have hge0 : Finset.univ.filter (fun j : Fin M ↦ 0 ≤ j.val) = Finset.univ := by ext j; simp
        simp only [hlt0, hge0, Finset.prod_empty, one_mul, ← tensorProductKernel_apply]
        exact hpoint y
      | succ m ih =>
        intro hm_succ B hB y
        have hm_lt : m < M := Nat.lt_of_succ_le hm_succ
        let j₀ : Fin M := ⟨m, hm_lt⟩
        have hlt_succ : Finset.univ.filter (fun j : Fin M ↦ j.val < m + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin M ↦ j.val < m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]; omega
        have hj₀_not_lt : j₀ ∉ Finset.univ.filter (fun j : Fin M ↦ j.val < m) := by simp [j₀]
        have hge_m : Finset.univ.filter (fun j : Fin M ↦ m ≤ j.val) =
            insert j₀ (Finset.univ.filter (fun j : Fin M ↦ m + 1 ≤ j.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]; omega
        have hj₀_not_ge : j₀ ∉ Finset.univ.filter (fun j : Fin M ↦ m + 1 ≤ j.val) := by simp [j₀]
        let g : (∀ j : Fin M, Y j) → ℝ := fun x ↦
          (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < m),
            (B j).indicator (1 : Y j → ℝ) (x j)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ m + 1 ≤ j.val), k' j (x j) (y j))
        have hg_meas : Measurable g :=
          (Finset.measurable_prod _ fun j _ ↦
            (measurable_const.indicator (hB j)).comp (measurable_pi_apply j)).mul
            (Finset.measurable_prod _ fun j _ ↦
              ((hk' j).measurable.comp (measurable_id.prodMk measurable_const)).comp
                (measurable_pi_apply j))
        choose Ck hCk using fun j ↦ (hk' j).bounded
        let Mg : ℝ := ∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ m + 1 ≤ j.val), max (Ck j) 0
        have hg_bdd : ∀ x, |g x| ≤ Mg := fun x ↦ by
          dsimp only [g, Mg]; rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
          have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < m),
              |(B j).indicator (1 : Y j → ℝ) (x j)|) ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
              by_cases hx : x j ∈ B j <;> simp [hx]
          have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ m + 1 ≤ j.val),
              |k' j (x j) (y j)|) ≤ Mg := by
            dsimp only [Mg]; gcongr with j; exact (hCk j (x j) (y j)).trans (le_max_left _ _)
          exact (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        let ν := weightedMapSignedMeasure (Function.eval j₀) g hg_bdd F'
        have hν_quad : SignedMeasure.kernelQuadForm (k' j₀) ν = 0 := by
          refine kernelQuadForm_eq_zero_of_integral_eq (hk' j₀) ν fun y₀ ↦ ?_
          dsimp only [ν]
          rw [integral_weightedMapSignedMeasure_sub (measurable_pi_apply j₀) hg_meas hg_bdd F'
            (φ := fun z ↦ k' j₀ z y₀)
            ((hk' j₀).measurable.comp (measurable_id.prodMk measurable_const))
            fun z ↦ hCk j₀ z y₀]
          let y' : ∀ j : Fin M, Y j := Function.update y j₀ y₀
          have hpt_fn : (fun x : ∀ j : Fin M, Y j ↦ k' j₀ (x j₀) y₀ * g x) =
              fun x ↦ (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < m),
                (B j).indicator (1 : Y j → ℝ) (x j)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ m ≤ j.val), k' j (x j) (y' j)) := by
            ext x; dsimp only [g]; rw [hge_m, Finset.prod_insert hj₀_not_ge]
            have hrest : (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ m + 1 ≤ j.val),
                k' j (x j) (y' j)) =
                ∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ m + 1 ≤ j.val), k' j (x j) (y j) :=
              Finset.prod_congr rfl fun j hj ↦ by
                have hj_ne : j ≠ j₀ := fun heq ↦ hj₀_not_ge (heq ▸ hj)
                dsimp only [y']; rw [Function.update_of_ne hj_ne]
            simp only [y', Function.update_self]; rw [hrest]; ring
          rw [hpt_fn]; exact ih hm_lt.le B hB y'
        have hν_zero : ν = 0 := by
          by_contra hne
          linarith [((SignedMeasure.isC0UniversalKernel_def (k' j₀)).mp (huniv' j₀)) ν hne]
        have hνB : ν (B j₀) = 0 := by rw [hν_zero, zero_apply]
        dsimp only [ν] at hνB
        rw [weightedMapSignedMeasure_apply (measurable_pi_apply j₀) hg_meas hg_bdd F' (hB j₀)]
          at hνB
        have hsucc_eq : ∀ x : ∀ j : Fin M, Y j,
            (Function.eval j₀ ⁻¹' B j₀).indicator (1 : (∀ j : Fin M, Y j) → ℝ) x * g x =
              (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < m + 1),
                (B j).indicator (1 : Y j → ℝ) (x j)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ m + 1 ≤ j.val), k' j (x j) (y j)) := by
          intro x; dsimp only [g]; rw [hlt_succ, Finset.prod_insert hj₀_not_lt]
          have hind_eq : (Function.eval j₀ ⁻¹' B j₀).indicator (1 : (∀ j : Fin M, Y j) → ℝ) x =
              (B j₀).indicator (1 : Y j₀ → ℝ) (x j₀) := by
            by_cases hx : x j₀ ∈ B j₀ <;> simp [hx]
          rw [hind_eq, mul_assoc]
        simp_rw [hsucc_eq] at hνB; exact hνB
    set jF' := F'.toJordanDecomposition
    have hF'_rect (B : ∀ j : Fin M, Set (Y j)) (hB : ∀ j, MeasurableSet (B j)) :
        jF'.posPart (Set.univ.pi B) = jF'.negPart (Set.univ.pi B) := by
      have h0 := hind M le_rfl B hB fun j ↦ Classical.arbitrary (Y j)
      have hltM : Finset.univ.filter (fun j : Fin M ↦ j.val < M) = Finset.univ := by ext j; simp
      have hgeM : Finset.univ.filter (fun j : Fin M ↦ M ≤ j.val) = ∅ := by
        ext j; simp [Nat.not_le_of_lt j.isLt]
      simp only [hltM, hgeM, Finset.prod_empty, mul_one] at h0
      have hprod_ind : ∀ x : ∀ j : Fin M, Y j,
          (∏ j : Fin M, (B j).indicator (1 : Y j → ℝ) (x j)) =
            (Set.univ.pi B).indicator (1 : (∀ j : Fin M, Y j) → ℝ) x := fun x ↦ by
        by_cases hx : x ∈ Set.univ.pi B
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          exact Finset.prod_eq_one fun j _ ↦ by
            rw [Set.indicator_of_mem (hx j (Set.mem_univ j)), Pi.one_apply]
        · rw [Set.indicator_of_notMem hx]
          obtain ⟨j, hj⟩ := not_forall.mp (Set.mem_univ_pi.not.mp hx)
          exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj 1)
      simp_rw [hprod_ind] at h0
      simp only [integral_indicator (MeasurableSet.univ_pi hB), Pi.one_apply, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_def, sub_eq_zero] at h0
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h0
    have hF'_zero : F' = 0 := (jordan_posPart_eq_negPart_iff F').mp (Measure.ext_pi hF'_rect)
    exact hF_ne (signedMeasure_eq_zero_of_map_measurableEquiv_eq_zero em.symm hF'_zero)

/-- Remark 6(ii): when the continuous bounded translation-invariant
positive-semidefinite kernels $k_m(x_m, y_m) = \psi_m(x_m - y_m)$ are also $c_0$-kernels, all five
characteristic properties of Theorem 4 are further equivalent to $c_0$-universality of every
factor $k_m$ and of $\bigotimes_{m \in \iota} k_m$. -/
theorem tfae_translationInvariant_c0_tensorProductKernel
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {V : ι → Type*} [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℝ (V m)]
    [∀ m, FiniteDimensional ℝ (V m)] [∀ m, Nontrivial (V m)]
    [∀ m, MeasurableSpace (V m)] [∀ m, BorelSpace (V m)]
    {ψ : ∀ m, V m → ℝ}
    (hcont : ∀ m, Continuous (ψ m))
    (hbdd : ∀ m, ∃ C : ℝ, ∀ z : V m, |ψ m z| ≤ C)
    (hpd : ∀ m, Matrix.PosSemidef fun x y : V m ↦ ψ m (x - y))
    (hc0 : ∀ m, IsC0Kernel fun x y : V m ↦ ψ m (x - y)) :
    let k : ∀ m, V m → V m → ℝ := fun m x y ↦ ψ m (x - y)
    List.TFAE [
      ∀ m, SignedMeasure.IsCharacteristicKernel (k m),
      IsTensorZeroCharacteristic k,
      IsTensorCharacteristic k,
      IsICharacteristic k,
      SignedMeasure.IsCharacteristicKernel (tensorProductKernel k),
      ∀ m, SignedMeasure.IsC0UniversalKernel (k m),
      SignedMeasure.IsC0UniversalKernel (tensorProductKernel k)
    ] := by
  intro k
  have hk : ∀ m, IsBoundedMeasurableKernel (k m) := fun m ↦
    isBoundedMeasurableKernel_of_translationInvariant (hcont m) (hbdd m) (hpd m)
  have h5 := tfae_translationInvariant_tensorProductKernel hcard hcont hbdd hpd
  tfae_have 1 ↔ 2 := h5.out 1 2
  tfae_have 2 ↔ 3 := h5.out 2 3
  tfae_have 3 ↔ 4 := h5.out 3 4
  tfae_have 4 ↔ 5 := h5.out 4 5
  tfae_have 6 → 1 := fun h m ↦ (h m).isCharacteristicKernel
  tfae_have 1 → 6 := fun h m ↦
    isC0UniversalKernel_of_isCharacteristicKernel_translationInvariant (hcont m) (hpd m) (h m)
  tfae_have 7 → 5 := isC0Universal_implies_isCharacteristic
  tfae_have 6 → 7 := (isC0Universal_tensorProductKernel_iff hk hc0).mpr
  tfae_finish

/-! ### Remark 7 -/

/-- Remark 7: on nontrivial Hausdorff Borel spaces `X m` ($m \in \iota$,
$|\iota| \ge 2$), if `tensorProductKernel k` is $\otimes$-characteristic, then every factor
kernel `k m` is $c_0$-universal. -/
theorem isC0Universal_of_isTensorCharacteristic
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {X : ι → Type*} [∀ m, TopologicalSpace (X m)] [∀ m, T2Space (X m)]
    [∀ m, Nontrivial (X m)] [∀ m, MeasurableSpace (X m)] [∀ m, BorelSpace (X m)]
    {k : ∀ m, X m → X m → ℝ} (hk : ∀ m, IsBoundedMeasurableKernel (k m))
    (htens : IsTensorCharacteristic k) :
    ∀ m, SignedMeasure.IsC0UniversalKernel (k m) := by
  classical
  intro m₁
  rw [SignedMeasure.isC0UniversalKernel_def]
  intro s₁ hs₁_ne
  refine lt_of_le_of_ne ((hk m₁).kernelQuadForm_nonneg s₁) ?_
  intro hq₁0
  obtain ⟨m₂, _, hm₂_ne⟩ : ∃ m₂ ∈ (Finset.univ : Finset ι), m₂ ≠ m₁ :=
    Finset.exists_mem_ne (by simpa using (lt_of_lt_of_le Nat.one_lt_two hcard)) m₁
  obtain ⟨z, z', hzz'⟩ := exists_pair_ne (X m₂)
  let s₂ : SignedMeasure (X m₂) :=
    (Measure.dirac z).toSignedMeasure - (Measure.dirac z').toSignedMeasure
  have hs₂_zm : SignedMeasure.isZeroMass s₂ := by
    rw [SignedMeasure.isZeroMass_iff]
    simp [s₂, toSignedMeasure_sub_apply _ _ MeasurableSet.univ]
  have hs₂_ne : s₂ ≠ 0 := fun h0 ↦ by
    have happ := congrArg (fun ν : SignedMeasure (X m₂) ↦ ν {z}) h0
    simp [s₂, toSignedMeasure_sub_apply _ _ (measurableSet_singleton z), hzz'.symm] at happ
  let s : ∀ m, SignedMeasure (X m) := fun m ↦
    if h1 : m = m₁ then h1 ▸ s₁
    else if h2 : m = m₂ then h2 ▸ s₂
    else (Measure.dirac (Classical.arbitrary (X m))).toSignedMeasure
  have hs_ne : ∀ m, s m ≠ 0 := fun m ↦ by
    dsimp only [s]; split_ifs with h1 h2
    · subst h1; exact hs₁_ne
    · subst h2; exact hs₂_ne
    · exact dirac_toSignedMeasure_ne_zero _
  have hprod_zm : SignedMeasure.isZeroMass (signedMeasureProd s) := by
    rw [SignedMeasure.isZeroMass_iff, ← SignedMeasure.totalMass_def, totalMass_signedMeasureProd]
    exact Finset.prod_eq_zero (Finset.mem_univ m₂)
      (by simp [s, hm₂_ne, SignedMeasure.totalMass_def, ← SignedMeasure.isZeroMass_iff, hs₂_zm])
  have hpos := ((isTensorCharacteristic_iff_kernelQuadForm_pos k).mp htens) s hprod_zm
    (mt signedMeasureProd_eq_zero_iff.mp (not_exists.mpr hs_ne))
  rw [kernelQuadForm_tensorProductKernel_signedMeasureProd hk s] at hpos
  have hzero : (∏ m, SignedMeasure.kernelQuadForm (k m) (s m)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ m₁) (by simp [s, hq₁0])
  linarith

/-- Remark 7: on nontrivial Hausdorff Borel spaces `X m` ($m \in \iota$,
$|\iota| \ge 2$, in particular nontrivial locally compact Polish spaces), for bounded measurable
$c_0$-kernels `k m`, the properties of `tensorProductKernel k` being $\otimes$-characteristic,
characteristic, or $c_0$-universal, and all factors `k m` being $c_0$-universal, are equivalent. -/
theorem tfae_c0_tensorProductKernel
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {X : ι → Type*} [∀ m, TopologicalSpace (X m)] [∀ m, T2Space (X m)]
    [∀ m, Nontrivial (X m)] [∀ m, MeasurableSpace (X m)] [∀ m, BorelSpace (X m)]
    {k : ∀ m, X m → X m → ℝ}
    (hk : ∀ m, IsBoundedMeasurableKernel (k m))
    (hc0 : ∀ m, IsC0Kernel (k m)) :
    List.TFAE [
      IsTensorCharacteristic k,
      SignedMeasure.IsCharacteristicKernel (tensorProductKernel k),
      SignedMeasure.IsC0UniversalKernel (tensorProductKernel k),
      ∀ m, SignedMeasure.IsC0UniversalKernel (k m)
    ] := by
  tfae_have 1 → 4 := isC0Universal_of_isTensorCharacteristic hcard hk
  tfae_have 4 → 3 := (isC0Universal_tensorProductKernel_iff hk hc0).mpr
  tfae_have 3 → 2 := isC0Universal_implies_isCharacteristic
  tfae_have 2 → 1 := isCharacteristic_implies_isTensorCharacteristic
  tfae_finish

end Papers.arxiv_1708_08157
