module

public import Papers.arxiv_1711_05418.ConeTransform
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.Fourier.Uncertainty.Support

/-!
# Time-Frequency Limiting Operators, Multipliers, Localization, and Dispersion

Time-limiting, frequency-limiting, Fourier-like multiplier, localization, and weighted dispersion
definitions for Fourier-like integral transforms on $(\Omega, \mu)$, proved under standard Lean
axioms:
1. Time-limiting projections $E_S$, Fourier-like multipliers $F_\sigma$, and frequency-limiting
   projections $F_\Sigma$, together with self-adjointness, idempotence, and Pythagorean identities.
2. $\varepsilon$-concentration, $\varepsilon$-timelimiting, $\varepsilon$-bandlimiting,
   $\varepsilon$-localization, and localized sets $L^2(\varepsilon_1,\varepsilon_2,S,\Sigma)$
   and $L^1 \cap L^2(\varepsilon_1,\varepsilon_2,S,\Sigma)$.
3. Extended-real and real weighted $L^2$ and $L^1$ dispersion norms, dilation scaling, and
   strict positivity on nonzero $L^2$ functions.
4. Weakly annihilating pairs and the Euclidean bounded-set Paley–Wiener instance.

## Main declarations

* `Papers.arxiv_1711_05418.timeLimitingOp`, `FourierLikeTransform.fourierLikeMultiplier`,
  `FourierLikeTransform.freqLimitingOp`.
* `Papers.arxiv_1711_05418.IsEpsConcentrated`, `Papers.arxiv_1711_05418.IsEpsTimelimited`,
  `FourierLikeTransform.IsEpsBandlimited`, `Papers.arxiv_1711_05418.IsEpsLocalized`,
  `FourierLikeTransform.L2LocalizedSet`, `FourierLikeTransform.L1L2LocalizedSet`.
* `Papers.arxiv_1711_05418.weightedL2ENorm`, `Papers.arxiv_1711_05418.weightedL1ENorm`,
  `Papers.arxiv_1711_05418.weightedL2Norm`, `Papers.arxiv_1711_05418.weightedL1Norm`.
* `FourierLikeTransform.IsWeaklyAnnihilating`,
  `Papers.arxiv_1711_05418.isWeaklyAnnihilating_euclideanFourierTransform_of_isBounded`.

## Source correspondence

Formalized from S. Ghobber, *Fourier-like multipliers and applications for integral operators*
(`arXiv:1711.05418v1`), Sections 1, 2.3, and 3 (Definition 1.2 at `main.tex:335-345`,
Eq. `(2.8)` at `main.tex:612`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace ComplexInnerProductSpace FourierTransform

namespace Papers.arxiv_1711_05418

/-! ### 4. Time-Limiting, Frequency-Limiting, and Multiplier Operators -/

section LimitingOperators

variable {E : Type*} [MeasurableSpace E] (μ : Measure E)

/-- The indicator of a measurable set $S$ as an element of $L^\infty(\mu, \mathbb{C})$. -/
def indicatorLinfty (S : Set E) (hS : MeasurableSet S) : Lp ℂ ∞ μ :=
  (memLp_top_of_bound ((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : E ↦ (1 : ℂ))
      μ).indicator hS) 1
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])).toLp
    (S.indicator (fun _ : E ↦ (1 : ℂ)))

theorem coeFn_indicatorLinfty (S : Set E) (hS : MeasurableSet S) :
    (indicatorLinfty μ S hS : E → ℂ) =ᵐ[μ] S.indicator (fun _ : E ↦ (1 : ℂ)) :=
  MemLp.coeFn_toLp _

private theorem star_indicatorLinfty (S : Set E) (hS : MeasurableSet S) :
    star (indicatorLinfty μ S hS) = indicatorLinfty μ S hS := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (indicatorLinfty μ S hS), coeFn_indicatorLinfty μ S hS] with x h1 h2
  rw [h1, Pi.star_apply, h2]; by_cases hx : x ∈ S <;> simp [hx]

/-- The time-limiting projection operator $E_S f = \chi_S f$ on $L^2(\mu, \mathbb{C})$. -/
def timeLimitingOp (S : Set E) (hS : MeasurableSet S) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  Lp.multiplicationOperator (indicatorLinfty μ S hS)

theorem coeFn_timeLimitingOp (S : Set E) (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    (timeLimitingOp μ S hS f : E → ℂ) =ᵐ[μ] S.indicator (f : E → ℂ) := by
  filter_upwards [Lp.multiplicationOperator_ae (indicatorLinfty μ S hS) f,
    coeFn_indicatorLinfty μ S hS] with x h1 h2
  rw [timeLimitingOp, h1, h2]; by_cases hx : x ∈ S <;> simp [hx]

/-- The time-limiting operator $E_S$ is self-adjoint. -/
theorem isSelfAdjoint_timeLimitingOp (S : Set E) (hS : MeasurableSet S) :
    IsSelfAdjoint (timeLimitingOp μ S hS) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, timeLimitingOp,
    Lp.adjoint_multiplicationOperator, star_indicatorLinfty]

/-- The time-limiting operator $E_S$ is idempotent: $E_S \circ E_S = E_S$. -/
@[simp] theorem timeLimitingOp_comp_self (S : Set E) (hS : MeasurableSet S) :
    timeLimitingOp μ S hS ∘L timeLimitingOp μ S hS = timeLimitingOp μ S hS := by
  rw [timeLimitingOp, Lp.multiplicationOperator_comp_multiplicationOperator]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_mul (indicatorLinfty μ S hS) (indicatorLinfty μ S hS),
    coeFn_indicatorLinfty μ S hS] with x h1 h2
  rw [h1, Pi.mul_apply, h2]; by_cases hx : x ∈ S <;> simp [hx]

/-- Operator norm bound $\|E_S\| \le 1$. -/
theorem norm_timeLimitingOp_le (S : Set E) (hS : MeasurableSet S) :
    ‖timeLimitingOp μ S hS‖ ≤ 1 := by
  refine (Lp.norm_multiplicationOperator_le _).trans ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_indicatorLinfty μ S hS)]
  have hmeas : AEStronglyMeasurable (S.indicator (fun _ : E ↦ (1 : ℂ))) μ :=
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : E ↦ (1 : ℂ)) μ).indicator hS
  have hle : eLpNorm (S.indicator (fun _ : E ↦ (1 : ℂ))) ∞ μ ≤ 1 := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx])
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Complement decomposition $E_S + E_{S^c} = I$. -/
theorem timeLimitingOp_add_compl (S : Set E) (hS : MeasurableSet S) :
    timeLimitingOp μ S hS + timeLimitingOp μ Sᶜ hS.compl =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  rw [timeLimitingOp, timeLimitingOp, ← Lp.multiplicationOperator_add]
  have h1 : indicatorLinfty μ S hS + indicatorLinfty μ Sᶜ hS.compl =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_add (indicatorLinfty μ S hS) (indicatorLinfty μ Sᶜ hS.compl),
      coeFn_indicatorLinfty μ S hS, coeFn_indicatorLinfty μ Sᶜ hS.compl] with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2]; by_cases hx : x ∈ S <;> simp [hx]
  simpa using Lp.multiplicationOperator_of_ae_eq_const (E := ℂ) h1

/-- Complement identity $E_S f - f = - E_{S^c} f$. -/
theorem timeLimitingOp_sub_self (S : Set E) (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    timeLimitingOp μ S hS f - f = -(timeLimitingOp μ Sᶜ hS.compl f) := by
  have h := congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ L f) (timeLimitingOp_add_compl μ S hS)
  simp only [add_apply, ContinuousLinearMap.id_apply] at h
  exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, h, sub_self])

/-- Orthogonality of $E_S$ and $E_{S^c}$: $E_S \circ E_{S^c} = 0$. -/
theorem timeLimitingOp_comp_compl (S : Set E) (hS : MeasurableSet S) :
    timeLimitingOp μ S hS ∘L timeLimitingOp μ Sᶜ hS.compl = 0 := by
  ext f
  filter_upwards [coeFn_timeLimitingOp μ S hS (timeLimitingOp μ Sᶜ hS.compl f),
    coeFn_timeLimitingOp μ Sᶜ hS.compl f, Lp.coeFn_zero ℂ 2 μ] with x h1 h2 h0
  simp only [ContinuousLinearMap.comp_apply, zero_apply, h1, h0, Pi.zero_apply]
  by_cases hx : x ∈ S <;> simp [hx, h2]

/-- Inner product identity $\langle E_S f, f \rangle = \|E_S f\|^2$. -/
theorem inner_timeLimitingOp_self (S : Set E) (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    inner ℂ (timeLimitingOp μ S hS f) f = (‖timeLimitingOp μ S hS f‖ ^ 2 : ℂ) := by
  have hidem := congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ L f) (timeLimitingOp_comp_self μ S hS)
  simp only [ContinuousLinearMap.comp_apply] at hidem
  calc inner ℂ (timeLimitingOp μ S hS f) f
      = inner ℂ (timeLimitingOp μ S hS (timeLimitingOp μ S hS f)) f := by rw [hidem]
    _ = inner ℂ (timeLimitingOp μ S hS f)
          ((ContinuousLinearMap.adjoint (timeLimitingOp μ S hS)) f) :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = inner ℂ (timeLimitingOp μ S hS f) (timeLimitingOp μ S hS f) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_timeLimitingOp μ S hS).star_eq]
    _ = (‖timeLimitingOp μ S hS f‖ ^ 2 : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp

/-- Pythagorean decomposition $\|f\|^2 = \|E_S f\|^2 + \|E_{S^c} f\|^2$. -/
theorem norm_sq_eq_timeLimitingOp_add_compl (S : Set E) (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ‖timeLimitingOp μ S hS f‖ ^ 2 + ‖timeLimitingOp μ Sᶜ hS.compl f‖ ^ 2 := by
  have hsum : f = timeLimitingOp μ S hS f + timeLimitingOp μ Sᶜ hS.compl f := by
    simpa using (congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ L f)
      (timeLimitingOp_add_compl μ S hS)).symm
  have horth : inner ℂ (timeLimitingOp μ S hS f) (timeLimitingOp μ Sᶜ hS.compl f) = 0 := by
    calc inner ℂ (timeLimitingOp μ S hS f) (timeLimitingOp μ Sᶜ hS.compl f)
        = inner ℂ f ((ContinuousLinearMap.adjoint (timeLimitingOp μ S hS))
            (timeLimitingOp μ Sᶜ hS.compl f)) :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = inner ℂ f (timeLimitingOp μ S hS (timeLimitingOp μ Sᶜ hS.compl f)) := by
          rw [← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_timeLimitingOp μ S hS).star_eq]
      _ = 0 := by
          have h0 := congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ L f)
            (timeLimitingOp_comp_compl μ S hS)
          simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
          rw [h0, inner_zero_right]
  conv_lhs => rw [hsum]
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]

end LimitingOperators

namespace FourierLikeTransform

variable {d : ℕ} (T : FourierLikeTransform d)

/-- The Fourier-like multiplier $F_\sigma = \mathcal{T}^{-1} M_\sigma \mathcal{T}$ associated with
a symbol $\sigma \in L^\infty(\Omega, \mu)$. -/
def fourierLikeMultiplier (σ : Lp ℂ ∞ T.hcm.measure) :
    Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure :=
  T.transform.symm.toLinearIsometry.toContinuousLinearMap ∘L
    Lp.multiplicationOperator σ ∘L T.transform.toLinearIsometry.toContinuousLinearMap

theorem fourierLikeMultiplier_apply (σ : Lp ℂ ∞ T.hcm.measure) (f : Lp ℂ 2 T.hcm.measure) :
    T.fourierLikeMultiplier σ f =
      T.transform.symm (Lp.multiplicationOperator σ (T.transform f)) := by
  simp [fourierLikeMultiplier]

/-- Applying $\mathcal{T}$ intertwines $F_\sigma$ with multiplication by $\sigma$:
$\mathcal{T}(F_\sigma f) = \sigma \cdot \mathcal{T} f$. -/
@[simp] theorem transform_fourierLikeMultiplier (σ : Lp ℂ ∞ T.hcm.measure)
    (f : Lp ℂ 2 T.hcm.measure) :
    T.transform (T.fourierLikeMultiplier σ f) = Lp.multiplicationOperator σ (T.transform f) := by
  simp [fourierLikeMultiplier]

/-- Multiplier with symbol $1$ is the identity operator. -/
@[simp] theorem fourierLikeMultiplier_one :
    T.fourierLikeMultiplier (1 : Lp ℂ ∞ T.hcm.measure) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 T.hcm.measure) := by
  apply ContinuousLinearMap.ext; intro f
  have h := Lp.multiplicationOperator_of_ae_eq_const (E := ℂ)
    (Lp.coeFn_one (E := ℂ) (μ := T.hcm.measure))
  change Lp.multiplicationOperator (1 : Lp ℂ ∞ T.hcm.measure) =
    (1 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 T.hcm.measure) at h
  rw [one_smul] at h; simp [fourierLikeMultiplier_apply, h]

/-- Operator norm bound $\|F_\sigma\| \le \|\sigma\|_\infty$. -/
theorem norm_fourierLikeMultiplier_le (σ : Lp ℂ ∞ T.hcm.measure) :
    ‖T.fourierLikeMultiplier σ‖ ≤ ‖σ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg σ) fun f ↦ ?_
  rw [fourierLikeMultiplier_apply, T.transform.symm.norm_map]
  exact (Lp.norm_multiplicationOperator_apply_le σ (T.transform f)).trans_eq
    (by rw [T.transform.norm_map])

/-- Adjoint of a Fourier-like multiplier: $F_\sigma^* = F_{\overline{\sigma}}$. -/
@[simp] theorem adjoint_fourierLikeMultiplier (σ : Lp ℂ ∞ T.hcm.measure) :
    ContinuousLinearMap.adjoint (T.fourierLikeMultiplier σ) =
      T.fourierLikeMultiplier (star σ) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [fourierLikeMultiplier_apply, fourierLikeMultiplier_apply,
    ← T.transform.inner_map_map, T.transform.apply_symm_apply,
    ← T.transform.inner_map_map f, T.transform.apply_symm_apply,
    ← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_left]

/-- Composition of Fourier-like multipliers: $F_{\sigma_1} \circ F_{\sigma_2} =
F_{\sigma_1 \sigma_2}$. -/
theorem fourierLikeMultiplier_comp (σ₁ σ₂ : Lp ℂ ∞ T.hcm.measure) :
    T.fourierLikeMultiplier σ₁ ∘L T.fourierLikeMultiplier σ₂ =
      T.fourierLikeMultiplier (σ₁ * σ₂) := by
  apply ContinuousLinearMap.ext; intro f
  simp only [ContinuousLinearMap.comp_apply, fourierLikeMultiplier_apply,
    LinearIsometryEquiv.apply_symm_apply]
  simpa using congrArg (fun L : Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure ↦
    T.transform.symm (L (T.transform f)))
    (Lp.multiplicationOperator_comp_multiplicationOperator (E := ℂ) σ₁ σ₂)

/-- The frequency-limiting projection operator $F_\Sigma = \mathcal{T}^{-1} E_\Sigma \mathcal{T}$
on $L^2(\Omega, \mu)$. -/
def freqLimitingOp (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F) :
    Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure :=
  T.fourierLikeMultiplier (indicatorLinfty T.hcm.measure F hF)

theorem freqLimitingOp_apply (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F)
    (f : Lp ℂ 2 T.hcm.measure) :
    T.freqLimitingOp F hF f =
      T.transform.symm (timeLimitingOp T.hcm.measure F hF (T.transform f)) := by
  rw [freqLimitingOp, fourierLikeMultiplier_apply, timeLimitingOp]

/-- Applying $\mathcal{T}$ intertwines $F_\Sigma$ with $E_\Sigma$:
$\mathcal{T}(F_\Sigma f) = E_\Sigma (\mathcal{T} f)$. -/
@[simp] theorem transform_freqLimitingOp (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) :
    T.transform (T.freqLimitingOp F hF f) =
      timeLimitingOp T.hcm.measure F hF (T.transform f) := by
  simp [freqLimitingOp, timeLimitingOp]

/-- Norm identity $\|F_\Sigma f\| = \|E_\Sigma (\mathcal{T} f)\|$. -/
theorem norm_freqLimitingOp_apply (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F)
    (f : Lp ℂ 2 T.hcm.measure) :
    ‖T.freqLimitingOp F hF f‖ = ‖timeLimitingOp T.hcm.measure F hF (T.transform f)‖ := by
  rw [← T.transform.norm_map, T.transform_freqLimitingOp]

/-- The frequency-limiting operator $F_\Sigma$ is self-adjoint. -/
theorem isSelfAdjoint_freqLimitingOp (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F) :
    IsSelfAdjoint (T.freqLimitingOp F hF) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, freqLimitingOp,
    T.adjoint_fourierLikeMultiplier, star_indicatorLinfty]

/-- The frequency-limiting operator $F_\Sigma$ is idempotent:
$F_\Sigma \circ F_\Sigma = F_\Sigma$. -/
@[simp] theorem freqLimitingOp_comp_self (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : MeasurableSet F) :
    T.freqLimitingOp F hF ∘L T.freqLimitingOp F hF = T.freqLimitingOp F hF := by
  apply ContinuousLinearMap.ext; intro f; apply T.transform.injective
  simp only [ContinuousLinearMap.comp_apply, transform_freqLimitingOp]
  exact congrArg (fun L : Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure ↦ L (T.transform f))
    (timeLimitingOp_comp_self T.hcm.measure F hF)

/-- Operator norm bound $\|F_\Sigma\| \le 1$. -/
theorem norm_freqLimitingOp_le (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F) :
    ‖T.freqLimitingOp F hF‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [T.norm_freqLimitingOp_apply, one_mul]
  calc ‖timeLimitingOp T.hcm.measure F hF (T.transform f)‖
      ≤ ‖timeLimitingOp T.hcm.measure F hF‖ * ‖T.transform f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖T.transform f‖ :=
        mul_le_mul_of_nonneg_right (norm_timeLimitingOp_le T.hcm.measure F hF) (norm_nonneg _)
    _ = ‖f‖ := by rw [one_mul, T.transform.norm_map]

/-- Complement decomposition $F_\Sigma + F_{\Sigma^c} = I$. -/
theorem freqLimitingOp_add_compl (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F) :
    T.freqLimitingOp F hF + T.freqLimitingOp Fᶜ hF.compl =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 T.hcm.measure) := by
  apply ContinuousLinearMap.ext; intro f; apply T.transform.injective
  simp only [add_apply, map_add, transform_freqLimitingOp, ContinuousLinearMap.id_apply]
  simpa using congrArg
    (fun L : Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure ↦ L (T.transform f))
    (timeLimitingOp_add_compl T.hcm.measure F hF)

/-- Complement identity $F_\Sigma f - f = - F_{\Sigma^c} f$. -/
theorem freqLimitingOp_sub_self (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F)
    (f : Lp ℂ 2 T.hcm.measure) :
    T.freqLimitingOp F hF f - f = -(T.freqLimitingOp Fᶜ hF.compl f) := by
  have h := congrArg (fun L : Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure ↦ L f)
    (T.freqLimitingOp_add_compl F hF)
  simp only [add_apply, ContinuousLinearMap.id_apply] at h
  exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, h, sub_self])

/-- Pythagorean decomposition $\|f\|^2 = \|F_\Sigma f\|^2 + \|F_{\Sigma^c} f\|^2$. -/
theorem norm_sq_eq_freqLimitingOp_add_compl (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) :
    ‖f‖ ^ 2 = ‖T.freqLimitingOp F hF f‖ ^ 2 + ‖T.freqLimitingOp Fᶜ hF.compl f‖ ^ 2 := by
  rw [T.norm_freqLimitingOp_apply, T.norm_freqLimitingOp_apply, ← T.transform.norm_map f]
  exact norm_sq_eq_timeLimitingOp_add_compl T.hcm.measure F hF (T.transform f)

end FourierLikeTransform

/-! ### 5. Time-Frequency Localization Predicates and Dispersion Norms -/

section Localization

variable {E : Type*} [MeasurableSpace E]

/-- A nonzero function $f \in L^2(\mu)$ is $\varepsilon$-concentrated on $S$ if
$\|E_{S^c} f\|_2 \le \varepsilon \|f\|_2$. -/
def IsEpsConcentrated (μ : Measure E) (ε : ℝ) (S : Set E) (hS : MeasurableSet S)
    (f : Lp ℂ 2 μ) : Prop :=
  f ≠ 0 ∧ ‖timeLimitingOp μ Sᶜ hS.compl f‖ ≤ ε * ‖f‖

@[simp, grind =] theorem isEpsConcentrated_iff (μ : Measure E) (ε : ℝ) (S : Set E)
    (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    IsEpsConcentrated μ ε S hS f ↔ f ≠ 0 ∧ ‖timeLimitingOp μ Sᶜ hS.compl f‖ ≤ ε * ‖f‖ :=
  Iff.rfl

/-- A nonzero function $f \in L^1(\mu)$ is $\varepsilon$-timelimited on $S$ if
$\int_{S^c} |f|\,\mathrm{d}\mu \le \varepsilon \int |f|\,\mathrm{d}\mu$. -/
def IsEpsTimelimited (μ : Measure E) (ε : ℝ) (S : Set E) (f : E → ℂ) : Prop :=
  Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≠ 0 ∧ ∫ x in Sᶜ, ‖f x‖ ∂μ ≤ ε * ∫ x, ‖f x‖ ∂μ

@[simp, grind =] theorem isEpsTimelimited_iff (μ : Measure E) (ε : ℝ) (S : Set E) (f : E → ℂ) :
    IsEpsTimelimited μ ε S f ↔
      Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≠ 0 ∧ ∫ x in Sᶜ, ‖f x‖ ∂μ ≤ ε * ∫ x, ‖f x‖ ∂μ :=
  Iff.rfl

/-- A nonzero vector $f$ in a complex Hilbert space $H$ is $\varepsilon$-localized with respect to
a bounded linear operator $L : H \to H$ if $\|L f - f\| \le \varepsilon \|f\|$. -/
def IsEpsLocalized {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ε : ℝ) (L : H →L[ℂ] H) (f : H) : Prop :=
  f ≠ 0 ∧ ‖L f - f‖ ≤ ε * ‖f‖

@[simp, grind =] theorem isEpsLocalized_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ε : ℝ) (L : H →L[ℂ] H) (f : H) :
    IsEpsLocalized ε L f ↔ f ≠ 0 ∧ ‖L f - f‖ ≤ ε * ‖f‖ :=
  Iff.rfl

/-- A nonzero function $f \in L^2(\mu)$ is $\varepsilon$-concentrated on $S$ if and only if it is
$\varepsilon$-localized with respect to $E_S$. -/
theorem isEpsConcentrated_iff_isEpsLocalized (μ : Measure E) (ε : ℝ) (S : Set E)
    (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    IsEpsConcentrated μ ε S hS f ↔ IsEpsLocalized ε (timeLimitingOp μ S hS) f := by
  simp only [IsEpsConcentrated, IsEpsLocalized, timeLimitingOp_sub_self, norm_neg]

end Localization

namespace FourierLikeTransform

variable {d : ℕ} (T : FourierLikeTransform d)

/-- A nonzero function $f \in L^2(\Omega, \mu)$ is $\varepsilon$-bandlimited on $F$ if
$\|F_{F^c} f\|_{2,\mu} \le \varepsilon \|f\|_{2,\mu}$. -/
def IsEpsBandlimited (ε : ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F)
    (f : Lp ℂ 2 T.hcm.measure) : Prop :=
  f ≠ 0 ∧ ‖T.freqLimitingOp Fᶜ hF.compl f‖ ≤ ε * ‖f‖

@[simp, grind =] theorem isEpsBandlimited_iff (ε : ℝ) (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) :
    T.IsEpsBandlimited ε F hF f ↔ f ≠ 0 ∧ ‖T.freqLimitingOp Fᶜ hF.compl f‖ ≤ ε * ‖f‖ :=
  Iff.rfl

/-- $f$ is $\varepsilon$-bandlimited on $F$ if and only if $\mathcal{T} f$ is
$\varepsilon$-concentrated on $F$. -/
theorem isEpsBandlimited_iff_transform_isEpsConcentrated (ε : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) :
    T.IsEpsBandlimited ε F hF f ↔ IsEpsConcentrated T.hcm.measure ε F hF (T.transform f) := by
  simp only [IsEpsBandlimited, IsEpsConcentrated, T.norm_freqLimitingOp_apply, T.transform.norm_map,
    ne_eq, EmbeddingLike.map_eq_zero_iff]

/-- $f$ is $\varepsilon$-bandlimited on $F$ if and only if $f$ is $\varepsilon$-localized with
respect to $F_F$. -/
theorem isEpsBandlimited_iff_isEpsLocalized (ε : ℝ) (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) :
    T.IsEpsBandlimited ε F hF f ↔ IsEpsLocalized ε (T.freqLimitingOp F hF) f := by
  simp only [IsEpsBandlimited, IsEpsLocalized, T.freqLimitingOp_sub_self, norm_neg]

/-- The set $L^2(\varepsilon_1, \varepsilon_2, S, F)$ of functions in $L^2(\Omega, \mu)$ that
are $\varepsilon_1$-concentrated on $S$ and $\varepsilon_2$-bandlimited on $F$. -/
def L2LocalizedSet (ε₁ ε₂ : ℝ) (S F : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S) (hF : MeasurableSet F) : Set (Lp ℂ 2 T.hcm.measure) :=
  {f | IsEpsConcentrated T.hcm.measure ε₁ S hS f ∧ T.IsEpsBandlimited ε₂ F hF f}

/-- The set $L^1 \cap L^2(\varepsilon_1, \varepsilon_2, S, F)$ of functions in
$L^1(\Omega, \mu) \cap L^2(\Omega, \mu)$ that are $\varepsilon_1$-timelimited on $S$ and
$\varepsilon_2$-bandlimited on $F$. -/
def L1L2LocalizedSet (ε₁ ε₂ : ℝ) (S F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : MeasurableSet F) : Set (Lp ℂ 2 T.hcm.measure) :=
  {f | IsEpsTimelimited T.hcm.measure ε₁ S (f : EuclideanSpace ℝ (Fin d) → ℂ) ∧
    T.IsEpsBandlimited ε₂ F hF f}

@[simp, grind =] theorem mem_L2LocalizedSet_iff (ε₁ ε₂ : ℝ) (S F : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S) (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) :
    f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF ↔
      IsEpsConcentrated T.hcm.measure ε₁ S hS f ∧ T.IsEpsBandlimited ε₂ F hF f :=
  Iff.rfl

@[simp, grind =] theorem mem_L1L2LocalizedSet_iff (ε₁ ε₂ : ℝ) (S F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) :
    f ∈ T.L1L2LocalizedSet ε₁ ε₂ S F hF ↔
      IsEpsTimelimited T.hcm.measure ε₁ S (f : EuclideanSpace ℝ (Fin d) → ℂ) ∧
        T.IsEpsBandlimited ε₂ F hF f :=
  Iff.rfl

end FourierLikeTransform

section WeightedDispersion

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Extended-real weighted $L^2$ dispersion $\||x|^s f\|_{2,\mu} \in [0, \infty]$. -/
def weightedL2ENorm (μ : Measure E) (s : ℝ) (f : E → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ (‖x‖ ^ s : ℝ) • f x) 2 μ

/-- Extended-real weighted $L^1$ dispersion $\||x|^s f\|_{1,\mu} \in [0, \infty]$. -/
def weightedL1ENorm (μ : Measure E) (s : ℝ) (f : E → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ (‖x‖ ^ s : ℝ) • f x) 1 μ

/-- Real-valued weighted $L^2$ dispersion $(\||x|^s f\|_{2,\mu}).\mathrm{toReal}$. -/
def weightedL2Norm (μ : Measure E) (s : ℝ) (f : E → ℂ) : ℝ :=
  (weightedL2ENorm μ s f).toReal

/-- Real-valued weighted $L^1$ dispersion $(\||x|^s f\|_{1,\mu}).\mathrm{toReal}$. -/
def weightedL1Norm (μ : Measure E) (s : ℝ) (f : E → ℂ) : ℝ :=
  (weightedL1ENorm μ s f).toReal

theorem weightedL2ENorm_def (μ : Measure E) (s : ℝ) (f : E → ℂ) :
    weightedL2ENorm μ s f = eLpNorm (fun x ↦ (‖x‖ ^ s : ℝ) • f x) 2 μ := by rw [weightedL2ENorm]

theorem weightedL1ENorm_def (μ : Measure E) (s : ℝ) (f : E → ℂ) :
    weightedL1ENorm μ s f = eLpNorm (fun x ↦ (‖x‖ ^ s : ℝ) • f x) 1 μ := by rw [weightedL1ENorm]

theorem weightedL2Norm_def (μ : Measure E) (s : ℝ) (f : E → ℂ) :
    weightedL2Norm μ s f = (weightedL2ENorm μ s f).toReal := by rw [weightedL2Norm]

theorem weightedL1Norm_def (μ : Measure E) (s : ℝ) (f : E → ℂ) :
    weightedL1Norm μ s f = (weightedL1ENorm μ s f).toReal := by rw [weightedL1Norm]

theorem weightedL2Norm_nonneg (μ : Measure E) (s : ℝ) (f : E → ℂ) :
    0 ≤ weightedL2Norm μ s f := ENNReal.toReal_nonneg

theorem weightedL1Norm_nonneg (μ : Measure E) (s : ℝ) (f : E → ℂ) :
    0 ≤ weightedL1Norm μ s f := ENNReal.toReal_nonneg

theorem weightedL2ENorm_congr_ae {μ : Measure E} {s : ℝ} {f g : E → ℂ} (h : f =ᵐ[μ] g) :
    weightedL2ENorm μ s f = weightedL2ENorm μ s g :=
  eLpNorm_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

theorem weightedL1ENorm_congr_ae {μ : Measure E} {s : ℝ} {f g : E → ℂ} (h : f =ᵐ[μ] g) :
    weightedL1ENorm μ s f = weightedL1ENorm μ s g :=
  eLpNorm_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

end WeightedDispersion

/-! ### 6. Weakly Annihilating Pairs and Euclidean Paley–Wiener Example -/

namespace FourierLikeTransform

/-- A measurable pair $(S, F)$ is weakly annihilating for $\mathcal{T}$ if no nonzero
$f \in L^2(\Omega, \mu)$ satisfies both $E_S f = f$ and $F_F f = f$. -/
def IsWeaklyAnnihilating {d : ℕ} (T : FourierLikeTransform d)
    (S F : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) (hF : MeasurableSet F) : Prop :=
  ∀ f : Lp ℂ 2 T.hcm.measure,
    timeLimitingOp T.hcm.measure S hS f = f → T.freqLimitingOp F hF f = f → f = 0

@[simp, grind =] theorem isWeaklyAnnihilating_iff {d : ℕ} (T : FourierLikeTransform d)
    (S F : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) (hF : MeasurableSet F) :
    T.IsWeaklyAnnihilating S F hS hF ↔
      ∀ f : Lp ℂ 2 T.hcm.measure,
        timeLimitingOp T.hcm.measure S hS f = f → T.freqLimitingOp F hF f = f → f = 0 :=
  Iff.rfl

end FourierLikeTransform

/-- Every pair of bounded measurable subsets of $\mathbb{R}^d$ ($d \ge 1$) is weakly annihilating
for the Euclidean Fourier transform (via Paley–Wiener compact-support uniqueness). -/
theorem isWeaklyAnnihilating_euclideanFourierTransform_of_isBounded (d : ℕ) [NeZero d]
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_bdd : Bornology.IsBounded S) (hF_bdd : Bornology.IsBounded F) :
    (euclideanFourierTransform d).IsWeaklyAnnihilating S F hS hF := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  let T := euclideanFourierTransform d
  have hμ : T.hcm.measure = volume := euclideanConeMeasure_measure d
  intro f hEf hFf
  let f₀ : EuclideanSpace ℝ (Fin d) → ℂ := (f : EuclideanSpace ℝ (Fin d) → ℂ)
  let g : EuclideanSpace ℝ (Fin d) → ℂ := S.indicator f₀
  have hfg : f₀ =ᵐ[T.hcm.measure] g := by
    have h1 := coeFn_timeLimitingOp T.hcm.measure S hS f; rw [hEf] at h1; exact h1
  have hfg_vol : f₀ =ᵐ[volume] g := by rwa [← hμ]
  have : Fact (T.hcm.measure S < ∞) := ⟨by rw [hμ]; exact hS_bdd.measure_lt_top⟩
  have hg_int_vol : Integrable g volume := hμ ▸ (integrable_indicator_iff hS).mpr
    (memLp_one_iff_integrable.mp (((Lp.memLp f).restrict S).mono_exponent one_le_two))
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hS_bdd.isCompact_closure fun _ hx ↦
      subset_closure (by by_contra hxS; exact hx (Set.indicator_of_notMem hxS _))
  have hFg_eq (ξ : EuclideanSpace ℝ (Fin d)) : 𝓕 g ξ = T.integralOp f₀ ξ := by
    rw [Real.fourier_eq, FourierLikeTransform.integralOp_def, hμ]
    refine integral_congr_ae (hfg_vol.mono fun x hx ↦ ?_)
    dsimp only; rw [← hx]; simp [T, Circle.smul_def, mul_comm]
  have hTf_eq : (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕 g := by
    rw [← hμ]; exact (T.transform_eq_integral f (hg_int_vol.congr hfg_vol.symm)).mono
      fun ξ hξ ↦ by rw [hξ, hFg_eq, FourierLikeTransform.integralOp_def]
  have hFg_zero_compl : ∀ ξ ∈ (closure F)ᶜ, 𝓕 g ξ = 0 := by
    intro ξ hξ
    have hopen : IsOpen (closure F)ᶜ := isClosed_closure.isOpen_compl
    have hae_on : (𝓕 g) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (closure F)ᶜ]
        0 := by
      rw [EventuallyEq, ae_restrict_iff' hopen.measurableSet]
      have h1 := coeFn_timeLimitingOp T.hcm.measure F hF (T.transform f)
      rw [← T.transform_freqLimitingOp F hF f, hFf] at h1
      have h1v : (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
          F.indicator (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ) := by rwa [← hμ]
      filter_upwards [h1v, hTf_eq] with y hy1 hy2 hyc
      rw [← hy2, hy1, Set.indicator_of_notMem fun hyF ↦ hyc (subset_closure hyF)]; rfl
    exact Measure.eqOn_open_of_ae_eq hae_on hopen hg_int_vol.continuous_fourier.continuousOn
      continuousOn_const hξ
  have hFg_supp : HasCompactSupport (𝓕 g) :=
    HasCompactSupport.of_support_subset_isCompact hF_bdd.isCompact_closure fun ξ hξ ↦ by
      by_contra hnot; exact hξ (hFg_zero_compl ξ hnot)
  have hg_zero : g =ᵐ[T.hcm.measure] 0 :=
    hμ ▸ ae_eq_zero_of_hasCompactSupport_of_hasCompactSupport_fourier hg_int_vol hg_supp hFg_supp
  exact Lp.ext (hfg.trans (hg_zero.trans (Lp.coeFn_zero ℂ 2 T.hcm.measure).symm))

end Papers.arxiv_1711_05418
