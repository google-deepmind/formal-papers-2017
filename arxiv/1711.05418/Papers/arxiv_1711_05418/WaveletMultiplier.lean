module

public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Papers.arxiv_1711_05418.Defs
public import Papers.arxiv_1711_05418.SchattenInterpolation
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import Mathlib.Analysis.InnerProductSpace.Dual
import Papers.arxiv_1711_05418.SchattenCriteria

/-!
# Wavelet Multipliers, Schatten Class Bounds, and Operator Uncertainty

Wavelet Fourier-like multipliers $P_{\sigma,\phi,\psi}$ on $L^2(\Omega, \mu)$ for symbols
$\sigma \in L^p(\Omega, \mu)$ ($1 \le p \le \infty$) and bounded square-integrable windows
$\phi, \psi$, with Schatten–von Neumann bounds, trace formula, and $\varepsilon$-localization
uncertainty inequality, proved under standard Lean axioms.

## Source correspondence

Formalized from S. Ghobber, *Fourier-like multipliers and applications for integral operators*
(`arXiv:1711.05418v1`), Section 2.3 (Definition 2.3 and Proposition 2.4 at `main.tex:624-652`),
Section 4 (Propositions 4.1–4.2, Theorems 4.3–4.4, Corollary 4.5, Theorem 4.6, Corollary 4.7,
Theorem 4.8, and Corollary 4.9 at `main.tex:1025-1232`), and Theorem C (`main.tex:442-445`).

## Formalization Notes

In Equation `(4.5)` (Section 4.2, Theorem 4.4), the displayed identity and bound write
$\int_\Omega \sigma(\xi)\langle P_{\bar\sigma,\psi,\phi}\bar\psi,
\bar\phi|\mathcal{K}_\xi|^2\rangle_\mu\,\mathrm{d}\mu(\xi) \le \|\sigma\|_{L^1_\alpha}^2$,
whereas lines `1104` and `1110` of the proof establish $\|P_{\sigma,\phi,\psi}\|_{S_2}^2 =
\int_\Omega \sigma(\xi)\langle P_{\bar\sigma,\psi,\phi}(\overline{\psi\mathcal{K}_\xi}),
\overline{\phi\mathcal{K}_\xi}\rangle_\mu\,\mathrm{d}\mu(\xi) \le c_{\mathcal{K}}^4
\|\sigma\|_{1,\mu}^2$. Both discrepancies in the unedited display `(4.5)` are refuted by
`estim3n_unrepaired_integral_false` and `estim3n_unrepaired_bound_false`.
-/

public section
noncomputable section
open Complex ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace ComplexInnerProductSpace
namespace Papers.arxiv_1711_05418
/-! ### 1. Window Helpers and Conjugate Window Kernel Vectors -/
section WindowHelpers
variable {E : Type*} [MeasurableSpace E] (μ : Measure E)

/-- Any element of $L^\infty(\mu)$ with unit $L^2(\mu)$ seminorm belongs to $L^2(\mu)$. -/
theorem memLp_two_of_eLpNorm_eq_one {μ : Measure E} (φ : Lp ℂ ∞ μ)
    (hφ : eLpNorm φ 2 μ = 1) : MemLp φ 2 μ :=
  memLp_iff.mpr (hφ.trans_lt ENNReal.one_lt_top)

/-- The indicator of a finite-measure measurable set $S$ in $L^1(\mu, \mathbb{C})$. -/
def indicatorL1 (S : Set E) (hS : MeasurableSet S) (hS_fin : μ S ≠ ∞) : Lp ℂ 1 μ :=
  (memLp_indicator_const 1 hS.nullMeasurableSet (1 : ℂ) (Or.inr hS_fin)).toLp
    (S.indicator fun _ ↦ (1 : ℂ))

/-- Almost-everywhere evaluation of `indicatorL1`. -/
theorem coeFn_indicatorL1 (S : Set E) (hS : MeasurableSet S) (hS_fin : μ S ≠ ∞) :
    (indicatorL1 μ S hS hS_fin : E → ℂ) =ᵐ[μ] S.indicator fun _ ↦ (1 : ℂ) :=
  MemLp.coeFn_toLp _

/-- The $L^1(\mu)$ norm of `indicatorL1 μ S` equals $\mu.\mathrm{real}(S)$. -/
@[simp] theorem norm_indicatorL1 (S : Set E) (hS : MeasurableSet S) (hS_fin : μ S ≠ ∞) :
    ‖indicatorL1 μ S hS hS_fin‖ = μ.real S := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_indicatorL1 μ S hS hS_fin),
    eLpNorm_indicator_const hS.nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
  simp [Measure.real]

/-- Norm bound $\|\chi_S\|_\infty \le 1$ for `indicatorLinfty`. -/
theorem norm_indicatorLinfty_le (S : Set E) (hS : MeasurableSet S) :
    ‖indicatorLinfty μ S hS‖ ≤ 1 := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_indicatorLinfty μ S hS)]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, eLpNorm_exponent_top
    ((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : E ↦ (1 : ℂ)) μ).indicator hS)]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx])

/-- On a finite-measure measurable set $S$, `indicatorLinfty μ S` belongs to $L^2(\mu)$. -/
theorem memLp_two_indicatorLinfty (S : Set E) (hS : MeasurableSet S) (hS_fin : μ S ≠ ∞) :
    MemLp (indicatorLinfty μ S hS) 2 μ :=
  (memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr hS_fin)).ae_eq
    (coeFn_indicatorLinfty μ S hS).symm

/-- For $0 < \mu(S) < \infty$, $\mu(S)^{-1/2}\chi_S \in L^\infty(\mu)$ has unit $L^2(\mu)$ norm. -/
theorem eLpNorm_two_smul_indicatorLinfty_eq_one {S : Set E} (hS : MeasurableSet S)
    (hS_pos : 0 < μ S) (hS_fin : μ S ≠ ∞) :
    eLpNorm (((μ.real S)⁻¹.sqrt : ℂ) • indicatorLinfty μ S hS : Lp ℂ ∞ μ) 2 μ = 1 := by
  have hm_pos : 0 < μ.real S := ENNReal.toReal_pos hS_pos.ne' hS_fin
  have hae : ((((μ.real S)⁻¹.sqrt : ℂ) • indicatorLinfty μ S hS : Lp ℂ ∞ μ) : E → ℂ) =ᵐ[μ]
      S.indicator fun _ ↦ (((μ.real S)⁻¹.sqrt : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_smul ((μ.real S)⁻¹.sqrt : ℂ) (indicatorLinfty μ S hS),
      coeFn_indicatorLinfty μ S hS] with x h1 h2
    rw [h1, Pi.smul_apply, h2]; by_cases hx : x ∈ S <;> simp [hx]
  rw [eLpNorm_congr_ae hae,
    eLpNorm_indicator_const hS.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ofReal_measureReal hS_fin, ENNReal.ofReal_rpow_of_nonneg hm_pos.le (by positivity),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    Real.inv_rpow hm_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hm_pos _).ne',
    ENNReal.ofReal_one]

private theorem norm_L1_eq_integral_norm {μ : Measure E} (σ : Lp ℂ 1 μ) :
    ‖σ‖ = ∫ x, ‖(σ : E → ℂ) x‖ ∂μ := by
  have hint := memLp_one_iff_integrable.mp (Lp.memLp σ)
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

end WindowHelpers

namespace FourierLikeTransform

variable {d : ℕ} (T : FourierLikeTransform d)

private theorem memLp_conjWindowKernelFun (φ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ T.hcm.cone) :
    MemLp (fun x ↦ star (φ x * T.kernel x ξ)) 2 T.hcm.measure := by
  refine (hφ₂.norm.const_mul T.cK).mono' ?_ ?_
  · conv_rhs => rw [← T.hcm.measure_restrict_cone]
    have hk : ContinuousOn (fun x ↦ T.kernel x ξ) T.hcm.cone := T.kernel_continuous.comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, hξ⟩
    exact continuous_star.comp_aestronglyMeasurable
      (hφ₂.aestronglyMeasurable.restrict.mul (hk.aestronglyMeasurable T.hcm.cone_measurableSet))
  · filter_upwards [T.hcm.ae_mem_cone] with x hx
    rw [norm_star, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (T.kernel_bound x hx ξ hξ) (norm_nonneg _)

/-- The conjugate windowed kernel vector $\overline{\phi(\cdot)\mathcal{K}(\cdot,\xi)}$ in
$L^2(\Omega, \mu)$ (zero outside $\Omega$). -/
def conjWindowKernel (φ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure)
    (ξ : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 T.hcm.measure := by
  classical exact if hξ : ξ ∈ T.hcm.cone then
    (T.memLp_conjWindowKernelFun φ hφ₂ hξ).toLp fun x ↦ star (φ x * T.kernel x ξ) else 0

/-- Almost-everywhere evaluation of `conjWindowKernel` for $\xi \in \Omega$. -/
theorem coeFn_conjWindowKernel (φ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure)
    (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ξ ∈ T.hcm.cone) :
    (T.conjWindowKernel φ hφ₂ ξ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[T.hcm.measure]
      fun x ↦ star (φ x * T.kernel x ξ) := by
  simp only [conjWindowKernel, hξ, ↓reduceDIte]; exact MemLp.coeFn_toLp _

/-- Uniform $L^2(\Omega,\mu)$ norm bound $\|\overline{\phi\mathcal{K}_\xi}\|_{2,\mu} \le
c_{\mathcal{K}}\|\phi\|_{2,\mu}$. -/
theorem norm_conjWindowKernel_le (φ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖T.conjWindowKernel φ hφ₂ ξ‖ ≤ T.cK * (eLpNorm φ 2 T.hcm.measure).toReal := by
  by_cases hξ : ξ ∈ T.hcm.cone
  · rw [Lp.norm_def, eLpNorm_congr_ae (T.coeFn_conjWindowKernel φ hφ₂ ξ hξ)]
    have hle : eLpNorm (fun x ↦ star (φ x * T.kernel x ξ)) 2 T.hcm.measure ≤
        ENNReal.ofReal T.cK * eLpNorm φ 2 T.hcm.measure := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (T.memLp_conjWindowKernelFun φ hφ₂ hξ).aestronglyMeasurable ?_ 2
      filter_upwards [T.hcm.ae_mem_cone] with x hx
      rw [norm_star, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (T.kernel_bound x hx ξ hξ) (norm_nonneg _)
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ₂.eLpNorm_lt_top.ne)
      hle).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal T.hcK.le])
  · simp only [conjWindowKernel, hξ, ↓reduceDIte, norm_zero]
    exact mul_nonneg T.hcK.le ENNReal.toReal_nonneg

/-- Inner product representation $\langle \overline{\phi \mathcal{K}_\xi}, f \rangle_{\mathbb{C}}
= \mathcal{T}(\phi f)(\xi)$ for $\xi \in \Omega$. -/
theorem inner_conjWindowKernel_eq_integralOp (φ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (f : Lp ℂ 2 T.hcm.measure)
    (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ξ ∈ T.hcm.cone) :
    ⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ = T.integralOp (fun x ↦ φ x * f x) ξ := by
  rw [L2.inner_def, T.integralOp_def]
  exact integral_congr_ae ((T.coeFn_conjWindowKernel φ hφ₂ ξ hξ).mono fun x hx ↦ by
    dsimp only; rw [hx, RCLike.inner_apply, starRingEnd_apply, star_star]; ring)

/-- Almost-everywhere agreement of $\mathcal{T}(\phi f)$ with
$\xi \mapsto \langle \overline{\phi \mathcal{K}_\xi}, f \rangle_{\mathbb{C}}$. -/
theorem transform_multiplicationOperator_ae_eq_inner_conjWindowKernel
    (φ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (f : Lp ℂ 2 T.hcm.measure) :
    (T.transform (Lp.multiplicationOperator φ f) : EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[T.hcm.measure] fun ξ ↦ ⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ := by
  have hae : (Lp.multiplicationOperator φ f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[T.hcm.measure]
      fun x ↦ φ x * f x := by simpa only [smul_eq_mul] using Lp.multiplicationOperator_ae φ f
  filter_upwards [T.transform_eq_integral (Lp.multiplicationOperator φ f)
    ((hφ₂.integrable_mul (Lp.memLp f)).congr hae.symm), T.hcm.ae_mem_cone] with ξ hξ hξc
  rw [hξ, T.inner_conjWindowKernel_eq_integralOp φ hφ₂ f ξ hξc, T.integralOp_def]
  exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])

private theorem continuous_inner_conjWindowKernel (φ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (f : Lp ℂ 2 T.hcm.measure) :
    ContinuousOn (fun ξ ↦ ⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ) T.hcm.cone :=
  (T.continuous_integralOp (hφ₂.integrable_mul (Lp.memLp f))).congr fun ξ hξ ↦
    T.inner_conjWindowKernel_eq_integralOp φ hφ₂ f ξ hξ

private theorem continuous_inner_conjWindowKernel_right (ψ : Lp ℂ ∞ T.hcm.measure)
    (hψ₂ : MemLp ψ 2 T.hcm.measure) (g : Lp ℂ 2 T.hcm.measure) :
    ContinuousOn (fun ξ ↦ ⟪g, T.conjWindowKernel ψ hψ₂ ξ⟫_ℂ) T.hcm.cone := by
  simpa only [Function.comp_def, RCLike.star_def, inner_conj_symm] using
    continuous_star.comp_continuousOn (T.continuous_inner_conjWindowKernel ψ hψ₂ g)

/-! ### 2. Wavelet Multipliers on $L^\infty$, $L^1$, and $L^p$ -/

private def waveletLinftySesquilinear (σ φ ψ : Lp ℂ ∞ T.hcm.measure) :
    Lp ℂ 2 T.hcm.measure →L⋆[ℂ] Lp ℂ 2 T.hcm.measure →L[ℂ] ℂ :=
  let L₁ := Lp.multiplicationOperator σ ∘L
    T.transform.toLinearIsometry.toContinuousLinearMap ∘L Lp.multiplicationOperator φ
  let L₂ := T.transform.toLinearIsometry.toContinuousLinearMap ∘L Lp.multiplicationOperator ψ
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ ⟪L₁ f, L₂ g⟫_ℂ
          map_add' := fun _ _ ↦ by simp only [map_add, inner_add_right]
          map_smul' := fun _ _ ↦ by
            simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [inner_add_left]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [inner_smul_left] }
    (‖φ‖ * ‖ψ‖ * ‖σ‖) (fun f g ↦ by
      have h1 : ‖L₁ f‖ ≤ ‖σ‖ * (‖φ‖ * ‖f‖) := (Lp.norm_multiplicationOperator_apply_le σ _).trans
        (mul_le_mul_of_nonneg_left (by
          simpa [L₁] using Lp.norm_multiplicationOperator_apply_le φ f) (norm_nonneg σ))
      have h2 : ‖L₂ g‖ ≤ ‖ψ‖ * ‖g‖ := by
        simpa [L₂] using Lp.norm_multiplicationOperator_apply_le ψ g
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg
        (norm_nonneg σ) (mul_nonneg (norm_nonneg φ) (norm_nonneg f)))).trans_eq (by ring)))

/-- Definition 2.3 (`main.tex:624-629`, Eq. `(2.10)`): the wavelet Fourier-like multiplier
$P_{\sigma,\phi,\psi}$ on $L^2(\Omega, \mu)$ for $\sigma, \phi, \psi \in L^\infty(\Omega, \mu)$,
defined via $\langle P_{\sigma,\phi,\psi} f, g \rangle_\mu =
\langle \sigma \mathcal{T}(\phi f), \mathcal{T}(\psi g) \rangle_\mu$. -/
def waveletMultiplierLinfty (σ φ ψ : Lp ℂ ∞ T.hcm.measure) :
    Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure :=
  continuousLinearMapOfBilin (T.waveletLinftySesquilinear σ φ ψ)

/-- Sesquilinear characterization $\langle P_{\sigma,\phi,\psi} f, g \rangle_\mu =
\langle \sigma \mathcal{T}(\phi f), \mathcal{T}(\psi g) \rangle_\mu$ (Eq. `(2.10)`). -/
theorem inner_waveletMultiplierLinfty (σ φ ψ : Lp ℂ ∞ T.hcm.measure)
    (f g : Lp ℂ 2 T.hcm.measure) :
    ⟪g, T.waveletMultiplierLinfty σ φ ψ f⟫_ℂ =
      ⟪T.transform (Lp.multiplicationOperator ψ g),
        Lp.multiplicationOperator σ (T.transform (Lp.multiplicationOperator φ f))⟫_ℂ := by
  rw [← inner_conj_symm, ← RCLike.star_def, waveletMultiplierLinfty,
    continuousLinearMapOfBilin_apply]
  change star ⟪Lp.multiplicationOperator σ (T.transform (Lp.multiplicationOperator φ f)),
    T.transform (Lp.multiplicationOperator ψ g)⟫_ℂ = _
  rw [RCLike.star_def, inner_conj_symm]

/-- Proposition 2.4 (`main.tex:636-652`): for $\sigma \in L^\infty(\Omega, \mu)$,
$P_{\sigma,\phi,\psi}$ equals $\bar\psi F_\sigma \phi$ on inner products,
$\langle g, P_{\sigma,\phi,\psi} f \rangle_\mu =
\langle g, (\bar\psi F_\sigma \phi) f \rangle_\mu$. -/
theorem inner_waveletMultiplierLinfty_eq_conj_fourierLikeMultiplier
    (σ φ ψ : Lp ℂ ∞ T.hcm.measure) (f g : Lp ℂ 2 T.hcm.measure) :
    ⟪g, T.waveletMultiplierLinfty σ φ ψ f⟫_ℂ =
      ⟪g, (Lp.multiplicationOperator (star ψ) ∘L T.fourierLikeMultiplier σ ∘L
        Lp.multiplicationOperator φ) f⟫_ℂ := by
  rw [T.inner_waveletMultiplierLinfty,
    ← T.transform_fourierLikeMultiplier σ (Lp.multiplicationOperator φ f),
    T.transform.inner_map_map, comp_apply, comp_apply,
    ← Lp.adjoint_multiplicationOperator (E := ℂ) ψ, adjoint_inner_right]

/-- Operator composition identity $P_{\sigma,\phi,\psi} = M_{\bar\psi} F_\sigma M_\phi$ for
$\sigma, \phi, \psi \in L^\infty(\Omega, \mu)$ (Proposition 2.4). -/
theorem waveletMultiplierLinfty_def (σ φ ψ : Lp ℂ ∞ T.hcm.measure) :
    T.waveletMultiplierLinfty σ φ ψ =
      Lp.multiplicationOperator (star ψ) ∘L T.fourierLikeMultiplier σ ∘L
        Lp.multiplicationOperator φ :=
  ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦
    T.inner_waveletMultiplierLinfty_eq_conj_fourierLikeMultiplier σ φ ψ f g

/-- Adjoint of `waveletMultiplierLinfty`: $P_{\sigma,\phi,\psi}^* = P_{\bar\sigma,\psi,\phi}$. -/
@[simp] theorem adjoint_waveletMultiplierLinfty (σ φ ψ : Lp ℂ ∞ T.hcm.measure) :
    adjoint (T.waveletMultiplierLinfty σ φ ψ) = T.waveletMultiplierLinfty (star σ) ψ φ := by
  simp [waveletMultiplierLinfty_def, comp_assoc, Lp.adjoint_multiplicationOperator]

/-- Additivity of `waveletMultiplierLinfty` in $\sigma$. -/
theorem waveletMultiplierLinfty_add_left (σ₁ σ₂ φ ψ : Lp ℂ ∞ T.hcm.measure) :
    T.waveletMultiplierLinfty (σ₁ + σ₂) φ ψ =
      T.waveletMultiplierLinfty σ₁ φ ψ + T.waveletMultiplierLinfty σ₂ φ ψ := by
  ext f
  simp [waveletMultiplierLinfty_def, fourierLikeMultiplier_apply, Lp.multiplicationOperator_add]

/-- Scalar linearity of `waveletMultiplierLinfty` in $\sigma$. -/
@[simp] theorem waveletMultiplierLinfty_smul_left (c : ℂ) (σ φ ψ : Lp ℂ ∞ T.hcm.measure) :
    T.waveletMultiplierLinfty (c • σ) φ ψ = c • T.waveletMultiplierLinfty σ φ ψ := by
  ext f
  simp [waveletMultiplierLinfty_def, fourierLikeMultiplier_apply, Lp.multiplicationOperator_smul]

/-- Equal real-scalar window scaling $P_{\sigma, r\phi, r\psi} = r^2 P_{\sigma, \phi, \psi}$. -/
theorem waveletMultiplierLinfty_smul_real_window (r : ℝ) (σ φ ψ : Lp ℂ ∞ T.hcm.measure) :
    T.waveletMultiplierLinfty σ ((r : ℂ) • φ) ((r : ℂ) • ψ) =
      ((r ^ 2 : ℝ) : ℂ) • T.waveletMultiplierLinfty σ φ ψ := by
  have hs : star ((r : ℂ) • ψ) = (r : ℂ) • star ψ := by simp [star_smul]
  apply ContinuousLinearMap.ext; intro f
  simp only [waveletMultiplierLinfty_def, comp_apply, hs, Lp.multiplicationOperator_smul,
    smul_apply, map_smul, smul_smul]; congr 1; push_cast; ring

/-- Proposition 4.1 (Eq. `(4.1)`, `main.tex:1025-1043`): operator norm bound
$\|P_{\sigma,\phi,\psi}\| \le \|\phi\|_\infty \|\psi\|_\infty \|\sigma\|_\infty$. -/
theorem norm_waveletMultiplierLinfty_le (σ φ ψ : Lp ℂ ∞ T.hcm.measure) :
    ‖T.waveletMultiplierLinfty σ φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ * ‖σ‖ := by
  rw [waveletMultiplierLinfty_def]
  calc ‖Lp.multiplicationOperator (star ψ) ∘L
          (T.fourierLikeMultiplier σ ∘L Lp.multiplicationOperator φ)‖
      ≤ ‖Lp.multiplicationOperator (E := ℂ) (star ψ)‖ *
          ‖T.fourierLikeMultiplier σ ∘L Lp.multiplicationOperator φ‖ := opNorm_comp_le _ _
    _ ≤ ‖star ψ‖ * (‖T.fourierLikeMultiplier σ‖ * ‖Lp.multiplicationOperator (E := ℂ) φ‖) :=
        mul_le_mul (Lp.norm_multiplicationOperator_le _) (opNorm_comp_le _ _)
          (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖ψ‖ * (‖σ‖ * ‖φ‖) := by
        rw [norm_star]; exact mul_le_mul_of_nonneg_left (mul_le_mul
          (T.norm_fourierLikeMultiplier_le σ) (Lp.norm_multiplicationOperator_le φ)
          (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖φ‖ * ‖ψ‖ * ‖σ‖ := by ring

private theorem integrable_symbol_mul_inner (σ : Lp ℂ 1 T.hcm.measure)
    {u v : EuclideanSpace ℝ (Fin d) → Lp ℂ 2 T.hcm.measure}
    (hu : ∀ f, ContinuousOn (fun ξ ↦ ⟪u ξ, f⟫_ℂ) T.hcm.cone)
    (hv : ∀ g, ContinuousOn (fun ξ ↦ ⟪g, v ξ⟫_ℂ) T.hcm.cone)
    {Cu Cv : ℝ} (hu_bdd : ∀ ξ, ‖u ξ‖ ≤ Cu) (hv_bdd : ∀ ξ, ‖v ξ‖ ≤ Cv)
    (f g : Lp ℂ 2 T.hcm.measure) :
    Integrable (fun ξ ↦ σ ξ * ⟪u ξ, f⟫_ℂ * ⟪g, v ξ⟫_ℂ) T.hcm.measure := by
  have hCu : 0 ≤ Cu := (norm_nonneg (u 0)).trans (hu_bdd 0)
  have hmeas : AEStronglyMeasurable (fun ξ ↦ ⟪u ξ, f⟫_ℂ * ⟪g, v ξ⟫_ℂ) T.hcm.measure := by
    conv_rhs => rw [← T.hcm.measure_restrict_cone]
    exact ((hu f).mul (hv g)).aestronglyMeasurable T.hcm.cone_measurableSet
  refine ((memLp_one_iff_integrable.mp (Lp.memLp σ)).bdd_mul hmeas
    (c := Cu * ‖f‖ * (‖g‖ * Cv)) (Eventually.of_forall fun ξ ↦ ?_)).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [norm_mul]
  exact mul_le_mul ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hu_bdd ξ) (norm_nonneg f)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hv_bdd ξ) (norm_nonneg g)))
    (norm_nonneg _) (mul_nonneg hCu (norm_nonneg f))

private theorem integrable_conjWindowKernel (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (f g : Lp ℂ 2 T.hcm.measure) :
    Integrable (fun ξ ↦ σ ξ * ⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ *
      star ⟪T.conjWindowKernel ψ hψ₂ ξ, g⟫_ℂ) T.hcm.measure := by
  simpa only [RCLike.star_def, inner_conj_symm] using T.integrable_symbol_mul_inner σ
    (T.continuous_inner_conjWindowKernel φ hφ₂)
    (T.continuous_inner_conjWindowKernel_right ψ hψ₂)
    (T.norm_conjWindowKernel_le φ hφ₂) (T.norm_conjWindowKernel_le ψ hψ₂) f g

private theorem integrable_star_conjWindowKernel (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (f g : Lp ℂ 2 T.hcm.measure) :
    Integrable (fun ξ ↦ star (σ ξ) * ⟪f, T.conjWindowKernel φ hφ₂ ξ⟫_ℂ *
      ⟪T.conjWindowKernel ψ hψ₂ ξ, g⟫_ℂ) T.hcm.measure :=
  (T.integrable_conjWindowKernel (star σ) ψ φ hψ₂ hφ₂ g f).congr ((Lp.coeFn_star σ).mono
    fun _ hξ ↦ by dsimp only; rw [hξ, Pi.star_apply, RCLike.star_def, inner_conj_symm]; ring)

private def waveletL1PairInt (σ : Lp ℂ 1 T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (f g : Lp ℂ 2 T.hcm.measure) : ℂ :=
  ∫ ξ, star (σ ξ) * ⟪f, T.conjWindowKernel φ hφ₂ ξ⟫_ℂ *
    ⟪T.conjWindowKernel ψ hψ₂ ξ, g⟫_ℂ ∂T.hcm.measure

private def waveletL1Sesquilinear (σ : Lp ℂ 1 T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    Lp ℂ 2 T.hcm.measure →L⋆[ℂ] Lp ℂ 2 T.hcm.measure →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ T.waveletL1PairInt σ φ ψ hφ₂ hψ₂ f g
          map_add' := fun g₁ g₂ ↦ by
            dsimp only [waveletL1PairInt]
            rw [← integral_add (T.integrable_star_conjWindowKernel σ φ ψ hφ₂ hψ₂ f g₁)
              (T.integrable_star_conjWindowKernel σ φ ψ hφ₂ hψ₂ f g₂)]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
              dsimp only; rw [inner_add_right, mul_add])
          map_smul' := fun c g ↦ by
            dsimp only [waveletL1PairInt]
            simp only [RingHom.id_apply, inner_smul_right, smul_eq_mul, ← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring) }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by
        change T.waveletL1PairInt σ φ ψ hφ₂ hψ₂ (f₁ + f₂) g =
          T.waveletL1PairInt σ φ ψ hφ₂ hψ₂ f₁ g + T.waveletL1PairInt σ φ ψ hφ₂ hψ₂ f₂ g
        dsimp only [waveletL1PairInt]
        rw [← integral_add (T.integrable_star_conjWindowKernel σ φ ψ hφ₂ hψ₂ f₁ g)
          (T.integrable_star_conjWindowKernel σ φ ψ hφ₂ hψ₂ f₂ g)]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [inner_add_left]; ring)
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by
        change T.waveletL1PairInt σ φ ψ hφ₂ hψ₂ (c • f) g =
          starRingEnd ℂ c * T.waveletL1PairInt σ φ ψ hφ₂ hψ₂ f g
        dsimp only [waveletL1PairInt]; simp only [inner_smul_left]; rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring) }
    (T.cK ^ 2 * (eLpNorm φ 2 T.hcm.measure).toReal * (eLpNorm ψ 2 T.hcm.measure).toReal * ‖σ‖)
    (fun f g ↦ by
      set Cφ := (eLpNorm φ 2 T.hcm.measure).toReal; set Cψ := (eLpNorm ψ 2 T.hcm.measure).toReal
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((memLp_one_iff_integrable.mp (Lp.memLp σ)).norm.const_mul
          (T.cK ^ 2 * Cφ * Cψ * ‖f‖ * ‖g‖))
        (Eventually.of_forall fun ξ ↦ ?_)).trans_eq ?_)
      · dsimp only; rw [norm_mul, norm_mul, norm_star]
        have h1 := (norm_inner_le_norm (𝕜 := ℂ) f _).trans
          (mul_le_mul_of_nonneg_left (T.norm_conjWindowKernel_le φ hφ₂ ξ) (norm_nonneg f))
        have h2 := (norm_inner_le_norm (𝕜 := ℂ) _ g).trans
          (mul_le_mul_of_nonneg_right (T.norm_conjWindowKernel_le ψ hψ₂ ξ) (norm_nonneg g))
        exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg f)
            (mul_nonneg T.hcK.le ENNReal.toReal_nonneg)))).trans_eq (by ring)
      · rw [integral_const_mul, ← norm_L1_eq_integral_norm]; ring)

/-- The wavelet Fourier-like multiplier $P_{\sigma,\phi,\psi}$ on $L^2(\Omega, \mu)$ for
$\sigma \in L^1(\Omega, \mu)$ and $\phi, \psi \in L^\infty(\Omega, \mu) \cap L^2(\Omega, \mu)$. -/
def waveletMultiplierL1 (σ : Lp ℂ 1 T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure :=
  continuousLinearMapOfBilin (T.waveletL1Sesquilinear σ φ ψ hφ₂ hψ₂)

/-- Inner product representation of `waveletMultiplierL1` via `conjWindowKernel`. -/
theorem inner_waveletMultiplierL1_eq_integral_conjWindowKernel
    (σ : Lp ℂ 1 T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (f g : Lp ℂ 2 T.hcm.measure) :
    ⟪g, T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂ f⟫_ℂ =
      ∫ ξ, σ ξ * ⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ *
        star ⟪T.conjWindowKernel ψ hψ₂ ξ, g⟫_ℂ ∂T.hcm.measure := by
  rw [← inner_conj_symm, ← RCLike.star_def, waveletMultiplierL1, continuousLinearMapOfBilin_apply]
  change star (T.waveletL1PairInt σ φ ψ hφ₂ hψ₂ f g) = _
  dsimp only [waveletL1PairInt]; rw [RCLike.star_def, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [map_mul, ← RCLike.star_def, star_star, inner_conj_symm])

/-- Sesquilinear characterization $\langle P_{\sigma,\phi,\psi} f, g \rangle_\mu =
\int_\Omega \sigma(\xi) \mathcal{T}(\phi f)(\xi) \overline{\mathcal{T}(\psi g)(\xi)}\,
\mathrm{d}\mu(\xi)$. -/
theorem inner_waveletMultiplierL1 (σ : Lp ℂ 1 T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (f g : Lp ℂ 2 T.hcm.measure) :
    ⟪g, T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂ f⟫_ℂ =
      ∫ ξ, σ ξ * (T.transform (Lp.multiplicationOperator φ f)) ξ *
        star ((T.transform (Lp.multiplicationOperator ψ g)) ξ) ∂T.hcm.measure := by
  rw [T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel]; refine integral_congr_ae ?_
  filter_upwards [T.transform_multiplicationOperator_ae_eq_inner_conjWindowKernel φ hφ₂ f,
    T.transform_multiplicationOperator_ae_eq_inner_conjWindowKernel ψ hψ₂ g] with _ h1 h2
  rw [h1, h2]

/-- General operator norm bound $\|P_{\sigma,\phi,\psi}\| \le c_{\mathcal{K}}^2 \|\phi\|_{2,\mu}
\|\psi\|_{2,\mu} \|\sigma\|_{1,\mu}$. -/
theorem norm_waveletMultiplierL1_le_of_memLp (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    ‖T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂‖ ≤
      T.cK ^ 2 * (eLpNorm φ 2 T.hcm.measure).toReal *
        (eLpNorm ψ 2 T.hcm.measure).toReal * ‖σ‖ := by
  have hnn : 0 ≤ T.cK ^ 2 * (eLpNorm φ 2 T.hcm.measure).toReal *
      (eLpNorm ψ 2 T.hcm.measure).toReal * ‖σ‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg T.cK) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg) (norm_nonneg σ)
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun f ↦ ?_
  rw [waveletMultiplierL1, continuousLinearMapOfBilin]
  change ‖(toDual ℂ (Lp ℂ 2 T.hcm.measure)).symm (T.waveletL1Sesquilinear σ φ ψ hφ₂ hψ₂ f)‖ ≤ _
  rw [(toDual ℂ (Lp ℂ 2 T.hcm.measure)).symm.norm_map]
  exact ((T.waveletL1Sesquilinear σ φ ψ hφ₂ hψ₂).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous₂_norm_le _ hnn _) (norm_nonneg f))

/-- Proposition 4.2 (Eq. `(4.2)`, `main.tex:1047-1065`): operator norm bound
$\|P_{\sigma,\phi,\psi}\| \le c_{\mathcal{K}}^2 \|\sigma\|_{1,\mu}$ for unit $L^2$ windows. -/
theorem norm_waveletMultiplierL1_le (σ : Lp ℂ 1 T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1) :
    ‖T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂‖ ≤ T.cK ^ 2 * ‖σ‖ := by
  simpa [hφ₁, hψ₁] using T.norm_waveletMultiplierL1_le_of_memLp σ φ ψ hφ₂ hψ₂

/-- Adjoint of `waveletMultiplierL1`: $P_{\sigma,\phi,\psi}^* = P_{\bar\sigma,\psi,\phi}$. -/
@[simp] theorem adjoint_waveletMultiplierL1 (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    adjoint (T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂) =
      T.waveletMultiplierL1 (star σ) ψ φ hψ₂ hφ₂ := by
  refine ((eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [← inner_conj_symm (T.waveletMultiplierL1 (star σ) ψ φ hψ₂ hφ₂ f) g,
    T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel,
    T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel, ← integral_conj]
  exact integral_congr_ae ((Lp.coeFn_star σ).mono fun _ hξ ↦ by
    dsimp only; rw [hξ, Pi.star_apply, map_mul, map_mul, ← RCLike.star_def, star_star, star_star]
    ring)

/-- Agreement of `waveletMultiplierL1` and `waveletMultiplierLinfty` on a.e.-equal symbols. -/
theorem waveletMultiplierL1_eq_waveletMultiplierLinfty
    {σ₁ : Lp ℂ 1 T.hcm.measure} {σ_inf : Lp ℂ ∞ T.hcm.measure}
    (hσ : (σ₁ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[T.hcm.measure] σ_inf)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    T.waveletMultiplierL1 σ₁ φ ψ hφ₂ hψ₂ = T.waveletMultiplierLinfty σ_inf φ ψ := by
  apply ContinuousLinearMap.ext; intro f; refine ext_inner_left ℂ fun g ↦ ?_
  rw [T.inner_waveletMultiplierL1, T.inner_waveletMultiplierLinfty, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hσ,
    Lp.multiplicationOperator_ae σ_inf (T.transform (Lp.multiplicationOperator φ f))] with _ hξ hm
  rw [hξ, hm, smul_eq_mul, RCLike.inner_apply, ← RCLike.star_def]

/-- Additivity of `waveletMultiplierL1` in $\sigma$. -/
theorem waveletMultiplierL1_add_left (σ₁ σ₂ : Lp ℂ 1 T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    T.waveletMultiplierL1 (σ₁ + σ₂) φ ψ hφ₂ hψ₂ =
      T.waveletMultiplierL1 σ₁ φ ψ hφ₂ hψ₂ + T.waveletMultiplierL1 σ₂ φ ψ hφ₂ hψ₂ := by
  apply ContinuousLinearMap.ext; intro f; refine ext_inner_left ℂ fun g ↦ ?_
  rw [add_apply, inner_add_right, T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel,
    T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel,
    T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel,
    ← integral_add (T.integrable_conjWindowKernel σ₁ φ ψ hφ₂ hψ₂ f g)
      (T.integrable_conjWindowKernel σ₂ φ ψ hφ₂ hψ₂ f g)]
  exact integral_congr_ae ((Lp.coeFn_add σ₁ σ₂).mono fun _ hξ ↦ by
    dsimp only; rw [hξ, Pi.add_apply]; ring)

/-- Scalar linearity of `waveletMultiplierL1` in $\sigma$. -/
@[simp] theorem waveletMultiplierL1_smul_left (c : ℂ) (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    T.waveletMultiplierL1 (c • σ) φ ψ hφ₂ hψ₂ = c • T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂ := by
  apply ContinuousLinearMap.ext; intro f; refine ext_inner_left ℂ fun g ↦ ?_
  rw [smul_apply, inner_smul_right, T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel,
    T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel, ← integral_const_mul]
  exact integral_congr_ae ((Lp.coeFn_smul c σ).mono fun _ hξ ↦ by
    dsimp only; rw [hξ, Pi.smul_apply, smul_eq_mul]; ring)

/-- The `ℂ`-linear map sending an integrable simple symbol $s$ to $P_{s,\phi,\psi}$. -/
def waveletSimpleLinearMap (φ ψ : Lp ℂ ∞ T.hcm.measure) :
    integrableSimpleFuncs T.hcm.measure →ₗ[ℂ]
      (Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure) where
  toFun s := T.waveletMultiplierLinfty ((memLp_of_mem_integrableSimpleFuncs s.2 ∞).toLp s.1) φ ψ
  map_add' s t := by
    have hadd : (memLp_of_mem_integrableSimpleFuncs (s + t).2 ∞).toLp (s + t).1 =
        (memLp_of_mem_integrableSimpleFuncs s.2 ∞).toLp s.1 +
          (memLp_of_mem_integrableSimpleFuncs t.2 ∞).toLp t.1 :=
      (MemLp.toLp_add (memLp_of_mem_integrableSimpleFuncs s.2 ∞)
        (memLp_of_mem_integrableSimpleFuncs t.2 ∞)).symm
    change T.waveletMultiplierLinfty
      ((memLp_of_mem_integrableSimpleFuncs (s + t).2 ∞).toLp (s + t).1) φ ψ = _
    rw [hadd, T.waveletMultiplierLinfty_add_left]
  map_smul' c s := by
    have hsmul : (memLp_of_mem_integrableSimpleFuncs (c • s).2 ∞).toLp (c • s).1 =
        c • (memLp_of_mem_integrableSimpleFuncs s.2 ∞).toLp s.1 :=
      (MemLp.toLp_const_smul c (memLp_of_mem_integrableSimpleFuncs s.2 ∞)).symm
    change T.waveletMultiplierLinfty
      ((memLp_of_mem_integrableSimpleFuncs (c • s).2 ∞).toLp (c • s).1) φ ψ = _
    rw [hsmul, T.waveletMultiplierLinfty_smul_left]; rfl

private theorem waveletSimpleLinearMap_eq_L1 (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (s : integrableSimpleFuncs T.hcm.measure) :
    T.waveletSimpleLinearMap φ ψ s =
      T.waveletMultiplierL1 ((memLp_of_mem_integrableSimpleFuncs s.2 1).toLp s.1) φ ψ hφ₂ hψ₂ :=
  (T.waveletMultiplierL1_eq_waveletMultiplierLinfty
    ((memLp_of_mem_integrableSimpleFuncs s.2 1).coeFn_toLp.trans
      (memLp_of_mem_integrableSimpleFuncs s.2 ∞).coeFn_toLp.symm) φ ψ hφ₂ hψ₂).symm

private theorem enorm_waveletSimpleLinearMap_le_Linf (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (s : integrableSimpleFuncs T.hcm.measure) :
    ‖T.waveletSimpleLinearMap φ ψ s‖ₑ ≤
      ENNReal.ofReal (‖φ‖ * ‖ψ‖) * eLpNorm s.1 ∞ T.hcm.measure := by
  rw [← ofReal_norm,
    ← ENNReal.ofReal_toReal (memLp_of_mem_integrableSimpleFuncs s.2 ∞).eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg φ) (norm_nonneg ψ))]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [waveletSimpleLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp] using
      T.norm_waveletMultiplierLinfty_le ((memLp_of_mem_integrableSimpleFuncs s.2 ∞).toLp s.1) φ ψ)

private theorem enorm_waveletSimpleLinearMap_le_L1 (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1)
    (s : integrableSimpleFuncs T.hcm.measure) :
    ‖T.waveletSimpleLinearMap φ ψ s‖ₑ ≤
      ENNReal.ofReal (T.cK ^ 2) * eLpNorm s.1 1 T.hcm.measure := by
  rw [T.waveletSimpleLinearMap_eq_L1 φ ψ hφ₂ hψ₂ s, ← ofReal_norm,
    ← ENNReal.ofReal_toReal
      ((mem_integrableSimpleFuncs_iff T.hcm.measure).mp s.2).eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_mul (sq_nonneg T.cK)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [Lp.norm_toLp] using T.norm_waveletMultiplierL1_le
      ((memLp_of_mem_integrableSimpleFuncs s.2 1).toLp s.1) φ ψ hφ₂ hψ₂ hφ₁ hψ₁)

/-- The wavelet Fourier-like multiplier $P_{\sigma,\phi,\psi}$ for $\sigma \in L^p(\Omega, \mu)$
($1 \le p < \infty$). -/
def waveletMultiplierLp (p : ℝ) (hp : 1 ≤ p)
    (σ : Lp ℂ (ENNReal.ofReal p) T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure) :
    Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure :=
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
  extendToLp p hp (T.waveletSimpleLinearMap φ ψ) σ

/-- Definitional characterization of `waveletMultiplierLp`. -/
theorem waveletMultiplierLp_def (p : ℝ) (hp : 1 ≤ p)
    (σ : Lp ℂ (ENNReal.ofReal p) T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure) :
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
    T.waveletMultiplierLp p hp σ φ ψ = extendToLp p hp (T.waveletSimpleLinearMap φ ψ) σ := by
  rw [waveletMultiplierLp]

private theorem waveletMultiplierLp_simple_bound {p : ℝ} (hp : 1 < p)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1)
    (s : integrableSimpleFuncs T.hcm.measure) :
    ‖T.waveletSimpleLinearMap φ ψ s‖ₑ ≤
      ENNReal.ofReal (T.cK ^ (2 / p) * ‖φ‖ ^ (1 - 1 / p) * ‖ψ‖ ^ (1 - 1 / p)) *
        eLpNorm s.1 (ENNReal.ofReal p) T.hcm.measure := by
  refine (enorm_apply_le_of_L1_Linf_bounds (sq_nonneg T.cK)
    (mul_nonneg (norm_nonneg φ) (norm_nonneg ψ)) hp (T.waveletSimpleLinearMap φ ψ)
    (T.enorm_waveletSimpleLinearMap_le_L1 φ ψ hφ₂ hψ₂ hφ₁ hψ₁)
    (T.enorm_waveletSimpleLinearMap_le_Linf φ ψ) s).trans_eq ?_
  congr 2; rw [← Real.rpow_natCast T.cK 2, ← Real.rpow_mul T.hcK.le,
    Real.mul_rpow (norm_nonneg φ) (norm_nonneg ψ), ← mul_assoc]; congr 2; push_cast; ring

/-- Theorem 4.3 (Eq. `(4.3)`, `main.tex:1067-1073`): $\|P_{\sigma,\phi,\psi}\| \le$
$c_{\mathcal{K}}^{2/p} \|\phi\|_\infty^{1-1/p} \|\psi\|_\infty^{1-1/p} \|\sigma\|_{p,\mu}$. -/
theorem norm_waveletMultiplierLp_le {p : ℝ} (hp : 1 < p)
    (σ : Lp ℂ (ENNReal.ofReal p) T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1) :
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le⟩
    ‖T.waveletMultiplierLp p hp.le σ φ ψ‖ ≤
      T.cK ^ (2 / p) * ‖φ‖ ^ (1 - 1 / p) * ‖ψ‖ ^ (1 - 1 / p) * ‖σ‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le⟩
  have hC : 0 ≤ T.cK ^ (2 / p) * ‖φ‖ ^ (1 - 1 / p) * ‖ψ‖ ^ (1 - 1 / p) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg T.hcK.le _) (Real.rpow_nonneg (norm_nonneg φ) _))
      (Real.rpow_nonneg (norm_nonneg ψ) _)
  rw [T.waveletMultiplierLp_def]
  exact ((extendToLp p hp.le (T.waveletSimpleLinearMap φ ψ)).le_opNorm σ).trans
    (mul_le_mul_of_nonneg_right (opNorm_extendToLp_le hp.le hC (T.waveletSimpleLinearMap φ ψ)
      (T.waveletMultiplierLp_simple_bound hp φ ψ (memLp_two_of_eLpNorm_eq_one φ hφ₁)
        (memLp_two_of_eLpNorm_eq_one ψ hψ₁) hφ₁ hψ₁)) (norm_nonneg σ))

private def lpCast {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ≥0∞} (hpq : p = q)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] : Lp ℂ p μ →L[ℂ] Lp ℂ q μ := by
  subst hpq; exact ContinuousLinearMap.id ℂ (Lp ℂ p μ)

private theorem lpCast_apply {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ≥0∞}
    (hpq : p = q) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (f : Lp ℂ p μ) :
    lpCast hpq f = cast (congrArg (fun r ↦ (Lp ℂ r μ : Type _)) hpq) f := by subst hpq; rfl

private theorem toLp_cast_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ≥0∞}
    (hpq : p = q) {g : X → ℂ} (hp : MemLp g p μ) (hq : MemLp g q μ) :
    cast (congrArg (fun r ↦ (Lp ℂ r μ : Type _)) hpq) (hp.toLp g) = hq.toLp g := by subst hpq; rfl

/-- Agreement of `waveletMultiplierLp` at $p = 1$ with `waveletMultiplierL1`. -/
theorem waveletMultiplierLp_one_eq_waveletMultiplierL1
    (σ : Lp ℂ (ENNReal.ofReal 1) T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1) :
    T.waveletMultiplierLp 1 le_rfl σ φ ψ =
      T.waveletMultiplierL1
        (cast (congrArg (fun q ↦ (Lp ℂ q T.hcm.measure : Type _)) ENNReal.ofReal_one) σ)
        φ ψ (memLp_two_of_eLpNorm_eq_one φ hφ₁) (memLp_two_of_eLpNorm_eq_one ψ hψ₁) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 1) := ⟨by simp⟩
  have hφ₂ := memLp_two_of_eLpNorm_eq_one φ hφ₁; have hψ₂ := memLp_two_of_eLpNorm_eq_one ψ hψ₁
  let G : Lp ℂ 1 T.hcm.measure →L[ℂ] (Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure) :=
    LinearMap.mkContinuous
      { toFun := fun s ↦ T.waveletMultiplierL1 s φ ψ hφ₂ hψ₂
        map_add' := fun s₁ s₂ ↦ T.waveletMultiplierL1_add_left s₁ s₂ φ ψ hφ₂ hψ₂
        map_smul' := fun c s ↦ T.waveletMultiplierL1_smul_left c s φ ψ hφ₂ hψ₂ }
      (T.cK ^ 2) (fun s ↦ T.norm_waveletMultiplierL1_le s φ ψ hφ₂ hψ₂ hφ₁ hψ₁)
  have huniq : extendToLp 1 le_rfl (T.waveletSimpleLinearMap φ ψ) =
      G.comp (lpCast ENNReal.ofReal_one) := by
    refine extendToLp_unique le_rfl (sq_nonneg T.cK) (T.waveletSimpleLinearMap φ ψ)
      (fun s ↦ by simpa only [ENNReal.ofReal_one] using
        T.enorm_waveletSimpleLinearMap_le_L1 φ ψ hφ₂ hψ₂ hφ₁ hψ₁ s) _ fun s ↦ ?_
    rw [T.waveletSimpleLinearMap_eq_L1 φ ψ hφ₂ hψ₂ s, comp_apply, lpCast_apply,
      integrableSimpleFuncsToLp_def, toLp_cast_eq ENNReal.ofReal_one _
        (memLp_of_mem_integrableSimpleFuncs s.2 1)]; rfl
  rw [T.waveletMultiplierLp_def, huniq, comp_apply, lpCast_apply]; rfl

/-- Section 2.3 Proposition (`main.tex:636`, `L¹ ∩ L∞` case): when $\sigma \in L^1(\Omega,\mu)$
matches $\sigma_\infty \in L^\infty(\Omega,\mu)$ almost everywhere, $P_{\sigma,\phi,\psi}$ agrees
with $\bar\psi F_{\sigma_\infty} \phi$ on inner products. -/
theorem inner_waveletMultiplierL1_eq_conj_fourierLikeMultiplier
    {σ₁ : Lp ℂ 1 T.hcm.measure} {σ_inf : Lp ℂ ∞ T.hcm.measure}
    (hσ : (σ₁ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[T.hcm.measure] σ_inf)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure)
    (hψ₂ : MemLp ψ 2 T.hcm.measure) (f g : Lp ℂ 2 T.hcm.measure) :
    ⟪g, T.waveletMultiplierL1 σ₁ φ ψ hφ₂ hψ₂ f⟫_ℂ =
      ⟪g, (Lp.multiplicationOperator (star ψ) ∘L T.fourierLikeMultiplier σ_inf ∘L
        Lp.multiplicationOperator φ) f⟫_ℂ := by
  rw [T.waveletMultiplierL1_eq_waveletMultiplierLinfty hσ φ ψ hφ₂ hψ₂,
    T.inner_waveletMultiplierLinfty_eq_conj_fourierLikeMultiplier]

/-! ### 3. Trace Class, Trace Formula, Hilbert–Schmidt Identity, Compactness, and $S_p$ Bounds -/

private theorem sum_norm_inner_mul_le {ι : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) {e f : ι → H}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) (x y : H) :
    ∑ i ∈ s, ‖⟪x, e i⟫_ℂ‖ * ‖⟪f i, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  have hx : ∑ i ∈ s, ‖⟪x, e i⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [← inner_conj_symm (e _), norm_conj] using
      he.sum_inner_products_le (s := s) (x := x)
  calc ∑ i ∈ s, ‖⟪x, e i⟫_ℂ‖ * ‖⟪f i, y⟫_ℂ‖
      ≤ √(∑ i ∈ s, ‖⟪x, e i⟫_ℂ‖ ^ 2) * √(∑ i ∈ s, ‖⟪f i, y⟫_ℂ‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(‖x‖ ^ 2) * √(‖y‖ ^ 2) := mul_le_mul (Real.sqrt_le_sqrt hx)
        (Real.sqrt_le_sqrt (hf.sum_inner_products_le (s := s) (x := y)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ‖x‖ * ‖y‖ := by rw [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg y)]

/-- Ky Fan nuclear norm estimate $\|P_{\sigma,\phi,\psi}\|_{S_1} \le c_{\mathcal{K}}^2
\|\phi\|_{2,\mu} \|\psi\|_{2,\mu} \|\sigma\|_{1,\mu}$. -/
theorem nuclearENorm_waveletMultiplierL1_le_of_memLp (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    (T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂).nuclearENorm ≤
      ENNReal.ofReal (T.cK ^ 2 * (eLpNorm φ 2 T.hcm.measure).toReal *
        (eLpNorm ψ 2 T.hcm.measure).toReal * ‖σ‖) := by
  set Cφ := (eLpNorm φ 2 T.hcm.measure).toReal; set Cψ := (eLpNorm ψ 2 T.hcm.measure).toReal
  refine nuclearENorm_le_of_forall_orthonormal_sum_inner fun n u v hu hv ↦ ?_
  have hsum_eq : ∑ i : Fin n, ⟪u i, T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂ (v i)⟫_ℂ =
      ∫ ξ, σ ξ * ∑ i : Fin n, ⟪T.conjWindowKernel φ hφ₂ ξ, v i⟫_ℂ *
        star ⟪T.conjWindowKernel ψ hψ₂ ξ, u i⟫_ℂ ∂T.hcm.measure := by
    simp_rw [T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel]
    rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦
      T.integrable_conjWindowKernel σ φ ψ hφ₂ hψ₂ (v i) (u i)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp_rw [Finset.mul_sum, mul_assoc])
  rw [hsum_eq]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((memLp_one_iff_integrable.mp (Lp.memLp σ)).norm.const_mul (T.cK ^ 2 * Cφ * Cψ))
    (Eventually.of_forall fun ξ ↦ ?_)).trans_eq
    (by rw [integral_const_mul, ← norm_L1_eq_integral_norm]))
  dsimp only; rw [norm_mul, mul_comm (T.cK ^ 2 * Cφ * Cψ)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖∑ i : Fin n, ⟪T.conjWindowKernel φ hφ₂ ξ, v i⟫_ℂ *
          star ⟪T.conjWindowKernel ψ hψ₂ ξ, u i⟫_ℂ‖
      ≤ ∑ i : Fin n, ‖⟪T.conjWindowKernel φ hφ₂ ξ, v i⟫_ℂ‖ *
          ‖⟪u i, T.conjWindowKernel ψ hψ₂ ξ⟫_ℂ‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
          rw [norm_mul, RCLike.star_def, inner_conj_symm])
    _ ≤ ‖T.conjWindowKernel φ hφ₂ ξ‖ * ‖T.conjWindowKernel ψ hψ₂ ξ‖ :=
        sum_norm_inner_mul_le Finset.univ hv hu _ _
    _ ≤ (T.cK * Cφ) * (T.cK * Cψ) := mul_le_mul (T.norm_conjWindowKernel_le φ hφ₂ ξ)
        (T.norm_conjWindowKernel_le ψ hψ₂ ξ) (norm_nonneg _)
        (mul_nonneg T.hcK.le ENNReal.toReal_nonneg)
    _ = T.cK ^ 2 * Cφ * Cψ := by ring

/-- Theorem 4.6 (`main.tex:1130-1139`): trace-class membership of $P_{\sigma,\phi,\psi}$ for
$\sigma \in L^1(\Omega, \mu)$. -/
theorem mem_traceClass_waveletMultiplierL1 (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 T.hcm.measure) (Lp ℂ 2 T.hcm.measure)).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  exact (T.nuclearENorm_waveletMultiplierL1_le_of_memLp σ φ ψ hφ₂ hψ₂).trans_lt
    ENNReal.ofReal_lt_top

/-- Theorem 4.6 (Eq. `(4.7)`, `main.tex:1130-1134`): trace-class norm bound
$\|P_{\sigma,\phi,\psi}\|_{S_1} \le c_{\mathcal{K}}^2 \|\sigma\|_{1,\mu}$ for unit
$L^2(\Omega, \mu)$ windows. -/
theorem nuclearENorm_waveletMultiplierL1_le (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1) :
    (T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂).nuclearENorm ≤ ENNReal.ofReal (T.cK ^ 2 * ‖σ‖) := by
  simpa [hφ₁, hψ₁] using T.nuclearENorm_waveletMultiplierL1_le_of_memLp σ φ ψ hφ₂ hψ₂

private theorem countable_hilbertBasis_L2 {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 T.hcm.measure)) : Countable ι := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  refine (Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (b i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩))
  rw [dist_eq_norm]
  have hsq : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    simp; norm_num
  nlinarith [norm_nonneg (b i - b j)]

private theorem tsum_integral_inner_basis {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 T.hcm.measure)) (σ : Lp ℂ 1 T.hcm.measure)
    {u v : EuclideanSpace ℝ (Fin d) → Lp ℂ 2 T.hcm.measure}
    (hu : ∀ f, ContinuousOn (fun ξ ↦ ⟪u ξ, f⟫_ℂ) T.hcm.cone)
    (hv : ∀ g, ContinuousOn (fun ξ ↦ ⟪g, v ξ⟫_ℂ) T.hcm.cone)
    {Cu Cv : ℝ} (hu_bdd : ∀ ξ, ‖u ξ‖ ≤ Cu) (hv_bdd : ∀ ξ, ‖v ξ‖ ≤ Cv) :
    ∑' i : ι, ∫ ξ, σ ξ * ⟪u ξ, b i⟫_ℂ * ⟪b i, v ξ⟫_ℂ ∂T.hcm.measure =
      ∫ ξ, σ ξ * ⟪u ξ, v ξ⟫_ℂ ∂T.hcm.measure := by
  have hCu : 0 ≤ Cu := (norm_nonneg (u 0)).trans (hu_bdd 0)
  let F (i : ι) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ := σ ξ * ⟪u ξ, b i⟫_ℂ * ⟪b i, v ξ⟫_ℂ
  have hF_int (i : ι) : Integrable (F i) T.hcm.measure :=
    T.integrable_symbol_mul_inner σ hu hv hu_bdd hv_bdd (b i) (b i)
  have hF_sum : ∑' i : ι, ∫⁻ ξ, ‖F i ξ‖ₑ ∂T.hcm.measure ≠ ∞ := by
    rw [← lintegral_tsum fun i ↦ (hF_int i).aestronglyMeasurable.eNorm]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_)
      (show ∫⁻ ξ, ENNReal.ofReal (Cu * Cv) * ‖σ ξ‖ₑ ∂T.hcm.measure < ∞ by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (memLp_one_iff_integrable.mp (Lp.memLp σ)).2))
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    rw [show ∑ i ∈ s, ‖F i ξ‖ₑ = ENNReal.ofReal (∑ i ∈ s, ‖F i ξ‖) by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]; simp only [ofReal_norm],
      ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hCu ((norm_nonneg (v 0)).trans (hv_bdd 0)))]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [F]; simp_rw [norm_mul, mul_assoc, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      ((sum_norm_inner_mul_le s b.orthonormal b.orthonormal _ _).trans
        (mul_le_mul (hu_bdd ξ) (hv_bdd ξ) (norm_nonneg _) hCu))
      (norm_nonneg _)).trans_eq (by ring)
  rw [← integral_tsum (fun i ↦ (hF_int i).aestronglyMeasurable) hF_sum]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only [F]; simp_rw [mul_assoc, tsum_mul_left, b.tsum_inner_mul_inner])

/-- Theorem 4.6 (Eq. `(4.8)`, `main.tex:1135-1138`): trace formula
$\mathrm{tr}(P_{\sigma,\phi,\psi}) =
\int_\Omega \sigma(\xi) \langle \overline{\phi \mathcal{K}_\xi},
\overline{\psi \mathcal{K}_\xi} \rangle_{\mathbb{C}}\,\mathrm{d}\mu(\xi)$. -/
theorem operatorTrace_waveletMultiplierL1 (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    (T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂).operatorTrace =
      ∫ ξ, σ ξ * ⟪T.conjWindowKernel φ hφ₂ ξ, T.conjWindowKernel ψ hψ₂ ξ⟫_ℂ ∂T.hcm.measure := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 T.hcm.measure)
  have : Countable ι := T.countable_hilbertBasis_L2 b
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (T.mem_traceClass_waveletMultiplierL1 σ φ ψ hφ₂ hψ₂) b]
  simp_rw [T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel, RCLike.star_def,
    inner_conj_symm]
  exact T.tsum_integral_inner_basis b σ (T.continuous_inner_conjWindowKernel φ hφ₂)
    (T.continuous_inner_conjWindowKernel_right ψ hψ₂)
    (T.norm_conjWindowKernel_le φ hφ₂) (T.norm_conjWindowKernel_le ψ hψ₂)

/-- Theorem 4.6 (`main.tex:1135-1138`): double-integral trace formula
$\mathrm{tr}(P_{\sigma,\phi,\psi}) = \int_\Omega \sigma(\xi) \left(\int_\Omega \phi(x)
\overline{\psi(x)} |\mathcal{K}(x, \xi)|^2\,\mathrm{d}\mu(x)\right)\,\mathrm{d}\mu(\xi)$. -/
theorem operatorTrace_waveletMultiplierL1_eq_double_integral (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    (T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂).operatorTrace =
      ∫ ξ, σ ξ * (∫ x, φ x * star (ψ x) * ((‖T.kernel x ξ‖ ^ 2 : ℝ) : ℂ) ∂T.hcm.measure)
        ∂T.hcm.measure := by
  rw [T.operatorTrace_waveletMultiplierL1 σ φ ψ hφ₂ hψ₂]
  refine integral_congr_ae (T.hcm.ae_mem_cone.mono fun ξ hξ ↦ ?_); dsimp only; congr 1
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [T.coeFn_conjWindowKernel φ hφ₂ ξ hξ,
    T.coeFn_conjWindowKernel ψ hψ₂ ξ hξ] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, ← RCLike.star_def, star_star, star_mul]
  calc star (T.kernel x ξ) * star (ψ x) * (φ x * T.kernel x ξ)
      = φ x * star (ψ x) * (star (T.kernel x ξ) * T.kernel x ξ) := by ring
    _ = φ x * star (ψ x) * ((‖T.kernel x ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]

/-- Theorem 4.4 (`main.tex:1084-1113`): Hilbert–Schmidt membership of $P_{\sigma,\phi,\psi}$. -/
theorem isHilbertSchmidt_waveletMultiplierL1 (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    (T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂).IsHilbertSchmidt ∧
      T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂ ∈
        ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge
          (Lp ℂ 2 T.hcm.measure) (Lp ℂ 2 T.hcm.measure)).finiteSubmodule := by
  have htc := T.mem_traceClass_waveletMultiplierL1 σ φ ψ hφ₂ hψ₂
  rw [← TauCeti.OperatorIdealFamily.schatten_one (𝕜 := ℂ)] at htc
  have hs2 := (mem_schatten_of_le le_rfl one_le_two one_le_two htc).1
  refine ⟨?_, hs2⟩
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 T.hcm.measure)
  rw [TauCeti.OperatorIdealFamily.schatten_two,
    TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b] at hs2
  exact ((T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top
    b).mpr hs2

/-- Theorem 4.4 (Eq. `(4.5)` amended, `main.tex:1084-1104`): complex $S_2^2$ identity
$(\|P\|_{S_2}^2 : \mathbb{C}) = \int_\Omega \sigma(\xi) \langle \overline{\phi \mathcal{K}_\xi},$
$P_{\bar\sigma,\psi,\phi}(\overline{\psi \mathcal{K}_\xi}) \rangle_{\mathbb{C}}\,\mathrm{d}\mu$. -/
theorem sq_gauge_schatten_two_waveletMultiplierL1_eq_complex (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    (((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
        (T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂)).toReal ^ 2 : ℂ) =
      ∫ ξ, σ ξ * ⟪T.conjWindowKernel φ hφ₂ ξ,
        T.waveletMultiplierL1 (star σ) ψ φ hψ₂ hφ₂ (T.conjWindowKernel ψ hψ₂ ξ)⟫_ℂ
        ∂T.hcm.measure := by
  set P := T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂
  set P_adj := T.waveletMultiplierL1 (star σ) ψ φ hψ₂ hφ₂
  have hPadj : adjoint P = P_adj := T.adjoint_waveletMultiplierL1 σ φ ψ hφ₂ hψ₂
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 T.hcm.measure)
  have : Countable ι := T.countable_hilbertBasis_L2 b
  rw [← operatorTrace_adjoint_comp_eq_sq_toReal_gauge_schatten_two
      (T.isHilbertSchmidt_waveletMultiplierL1 σ φ ψ hφ₂ hψ₂).1,
    ← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (adjoint_comp_mem_traceClass_of_isHilbertSchmidt
        (T.isHilbertSchmidt_waveletMultiplierL1 σ φ ψ hφ₂ hψ₂).1).2 b]
  have hterm (i : ι) : ⟪b i, (adjoint P ∘L P) (b i)⟫_ℂ =
      ∫ ξ, σ ξ * ⟪T.conjWindowKernel φ hφ₂ ξ, b i⟫_ℂ *
        ⟪b i, P_adj (T.conjWindowKernel ψ hψ₂ ξ)⟫_ℂ ∂T.hcm.measure := by
    rw [comp_apply, adjoint_inner_right, T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.star_def, inner_conj_symm, ← adjoint_inner_right, hPadj])
  rw [funext hterm]
  exact T.tsum_integral_inner_basis b σ (T.continuous_inner_conjWindowKernel φ hφ₂)
    (fun g ↦ by
      have heq : (fun ξ ↦ ⟪g, P_adj (T.conjWindowKernel ψ hψ₂ ξ)⟫_ℂ) =
          fun ξ ↦ ⟪adjoint P_adj g, T.conjWindowKernel ψ hψ₂ ξ⟫_ℂ :=
        funext fun ξ ↦ (adjoint_inner_left P_adj (T.conjWindowKernel ψ hψ₂ ξ) g).symm
      rw [heq]; exact T.continuous_inner_conjWindowKernel_right ψ hψ₂ (adjoint P_adj g))
    (T.norm_conjWindowKernel_le φ hφ₂)
    (fun ξ ↦ (P_adj.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (T.norm_conjWindowKernel_le ψ hψ₂ ξ) (norm_nonneg P_adj)))

/-- Theorem 4.4 (Eq. `(4.5)` amended, `main.tex:1084-1113`): real $S_2^2$ identity and
$c_{\mathcal{K}}^4 \|\sigma\|_{1,\mu}^2$ bound for unit $L^2(\Omega, \mu)$ windows. -/
theorem sq_gauge_schatten_two_waveletMultiplierL1_eq (σ : Lp ℂ 1 T.hcm.measure)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
        (T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂)).toReal ^ 2 =
      RCLike.re (∫ ξ, σ ξ * ⟪T.conjWindowKernel φ hφ₂ ξ,
        T.waveletMultiplierL1 (star σ) ψ φ hψ₂ hφ₂ (T.conjWindowKernel ψ hψ₂ ξ)⟫_ℂ
        ∂T.hcm.measure) ∧
      ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
        (T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂)).toReal ^ 2 ≤ T.cK ^ 4 * ‖σ‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := congrArg RCLike.re
      (T.sq_gauge_schatten_two_waveletMultiplierL1_eq_complex σ φ ψ hφ₂ hψ₂)
    simpa [← Complex.ofReal_pow] using h
  · have h1 := TauCeti.OperatorIdealFamily.gauge_schatten_le_of_le (𝕜 := ℂ) le_rfl one_le_two
      one_le_two (T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂)
    rw [TauCeti.OperatorIdealFamily.schatten_one,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at h1
    have hreal := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sq_nonneg T.cK) (norm_nonneg σ))
      (h1.trans (T.nuclearENorm_waveletMultiplierL1_le σ φ ψ hφ₂ hψ₂ hφ₁ hψ₁))
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2).trans_eq (by ring)

/-- Corollary 4.7 (Eq. `(4.10)`, `main.tex:1175-1180`): $P_{\sigma,\phi,\psi} \in S_p$ and
$\|P_{\sigma,\phi,\psi}\|_{S_p} \le c_{\mathcal{K}}^{2/p} \|\phi\|_\infty^{1-1/p}
\|\psi\|_\infty^{1-1/p} \|\sigma\|_{p,\mu}$ ($1 < p < \infty$). -/
theorem mem_schatten_waveletMultiplierLp {p : ℝ} (hp : 1 < p)
    (σ : Lp ℂ (ENNReal.ofReal p) T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1) :
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le⟩
    T.waveletMultiplierLp p hp.le σ φ ψ ∈
        ((TauCeti.OperatorIdealFamily.schatten ℂ p hp.le).operatorGauge
          (Lp ℂ 2 T.hcm.measure) (Lp ℂ 2 T.hcm.measure)).finiteSubmodule ∧
      (TauCeti.OperatorIdealFamily.schatten ℂ p hp.le).gauge
        (T.waveletMultiplierLp p hp.le σ φ ψ) ≤
        ENNReal.ofReal (T.cK ^ (2 / p) * ‖φ‖ ^ (1 - 1 / p) * ‖ψ‖ ^ (1 - 1 / p) * ‖σ‖) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le⟩
  have hφ₂ := memLp_two_of_eLpNorm_eq_one φ hφ₁; have hψ₂ := memLp_two_of_eLpNorm_eq_one ψ hψ₁
  set C := T.cK ^ (2 / p) * ‖φ‖ ^ (1 - 1 / p) * ‖ψ‖ ^ (1 - 1 / p)
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg T.hcK.le _) (Real.rpow_nonneg (norm_nonneg φ) _))
      (Real.rpow_nonneg (norm_nonneg ψ) _)
  have hL1_nuc (s : integrableSimpleFuncs T.hcm.measure) :
      (T.waveletSimpleLinearMap φ ψ s).nuclearENorm ≤
        ENNReal.ofReal (T.cK ^ 2) * eLpNorm s.1 1 T.hcm.measure := by
    rw [T.waveletSimpleLinearMap_eq_L1 φ ψ hφ₂ hψ₂ s,
      ← ENNReal.ofReal_toReal
        ((mem_integrableSimpleFuncs_iff T.hcm.measure).mp s.2).eLpNorm_lt_top.ne,
      ← ENNReal.ofReal_mul (sq_nonneg T.cK)]
    simpa only [Lp.norm_toLp] using T.nuclearENorm_waveletMultiplierL1_le
      ((memLp_of_mem_integrableSimpleFuncs s.2 1).toLp s.1) φ ψ hφ₂ hψ₂ hφ₁ hψ₁
  have hLS (s : integrableSimpleFuncs T.hcm.measure) :
      (TauCeti.OperatorIdealFamily.schatten ℂ p hp.le).gauge (T.waveletSimpleLinearMap φ ψ s) ≤
        ENNReal.ofReal C * eLpNorm s.1 (ENNReal.ofReal p) T.hcm.measure := by
    refine (gauge_schatten_apply_le_of_L1_Linf_bounds (sq_nonneg T.cK)
      (mul_nonneg (norm_nonneg φ) (norm_nonneg ψ)) hp (T.waveletSimpleLinearMap φ ψ)
      hL1_nuc (T.enorm_waveletSimpleLinearMap_le_Linf φ ψ) s).trans_eq ?_
    congr 2; rw [← Real.rpow_natCast T.cK 2, ← Real.rpow_mul T.hcK.le,
      Real.mul_rpow (norm_nonneg φ) (norm_nonneg ψ), ← mul_assoc]; congr 2; push_cast; ring
  have hbound : (TauCeti.OperatorIdealFamily.schatten ℂ p hp.le).gauge
      (T.waveletMultiplierLp p hp.le σ φ ψ) ≤ ENNReal.ofReal (C * ‖σ‖) := by
    rw [T.waveletMultiplierLp_def, ENNReal.ofReal_mul hC, ofReal_norm]
    exact gauge_schatten_extendToLp_le hp.le hC (T.waveletSimpleLinearMap φ ψ)
      (T.waveletMultiplierLp_simple_bound hp φ ψ hφ₂ hψ₂ hφ₁ hψ₁) hLS σ
  refine ⟨?_, hbound⟩
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply]
  exact hbound.trans_lt ENNReal.ofReal_lt_top

/-- Corollary 4.5 (`main.tex:1115-1125`): compactness of $P_{\sigma,\phi,\psi}$ for
$\sigma \in L^p(\Omega, \mu)$ ($1 \le p < \infty$). -/
theorem isCompactOperator_waveletMultiplierLp {p : ℝ} (hp : 1 ≤ p)
    (σ : Lp ℂ (ENNReal.ofReal p) T.hcm.measure) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1) :
    IsCompactOperator (T.waveletMultiplierLp p hp σ φ ψ) := by
  rcases hp.eq_or_lt with rfl | hlt
  · rw [T.waveletMultiplierLp_one_eq_waveletMultiplierL1 σ φ ψ hφ₁ hψ₁]
    exact ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
      ((T.nuclearENorm_waveletMultiplierL1_le _ φ ψ _ _ hφ₁ hψ₁).trans_lt
        ENNReal.ofReal_lt_top).ne
  · have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
    have hφ₂ := memLp_two_of_eLpNorm_eq_one φ hφ₁; have hψ₂ := memLp_two_of_eLpNorm_eq_one ψ hψ₁
    have hC : 0 ≤ T.cK ^ (2 / p) * ‖φ‖ ^ (1 - 1 / p) * ‖ψ‖ ^ (1 - 1 / p) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg T.hcK.le _) (Real.rpow_nonneg (norm_nonneg φ) _))
        (Real.rpow_nonneg (norm_nonneg ψ) _)
    obtain ⟨u, hu_mem, hu_tend⟩ :=
      mem_closure_iff_seq_limit.1 (denseRange_integrableSimpleFuncsToLp hp σ)
    choose seq hseq using fun n ↦ hu_mem n
    have hseq_tend :
        Tendsto (fun n ↦ integrableSimpleFuncsToLp p (seq n)) atTop (𝓝 σ) := by
      simpa only [hseq] using hu_tend
    rw [T.waveletMultiplierLp_def]
    refine isCompactOperator_of_tendsto
      ((extendToLp p hp (T.waveletSimpleLinearMap φ ψ)).continuous.continuousAt.tendsto.comp
        hseq_tend) (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [extendToLp_apply_simpleFunc hp hC (T.waveletSimpleLinearMap φ ψ)
      (T.waveletMultiplierLp_simple_bound hlt φ ψ hφ₂ hψ₂ hφ₁ hψ₁) (seq n),
      T.waveletSimpleLinearMap_eq_L1 φ ψ hφ₂ hψ₂ (seq n)]
    exact ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
      ((T.nuclearENorm_waveletMultiplierL1_le _ φ ψ hφ₂ hψ₂ hφ₁ hψ₁).trans_lt
        ENNReal.ofReal_lt_top).ne

/-- Theorem C(1) (Eq. `(1.21)`, `main.tex:442-450`): $\|P_{\sigma,\phi,\psi}\|_{S_p} \le$
$c_{\mathcal{K}}^{2/p} \|\sigma\|_{p,\mu}$ when $\|\phi\|_\infty \|\psi\|_\infty = 1$. -/
theorem schatten_bound_of_mul_norm_eq_one (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1)
    (hprod : ‖φ‖ * ‖ψ‖ = 1) :
    (∀ σ : Lp ℂ 1 T.hcm.measure,
      (T.waveletMultiplierL1 σ φ ψ (memLp_two_of_eLpNorm_eq_one φ hφ₁)
        (memLp_two_of_eLpNorm_eq_one ψ hψ₁)).nuclearENorm ≤ ENNReal.ofReal (T.cK ^ 2 * ‖σ‖)) ∧
    (∀ {p : ℝ} (hp : 1 < p) (σ : Lp ℂ (ENNReal.ofReal p) T.hcm.measure),
      have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
        ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le⟩
      (TauCeti.OperatorIdealFamily.schatten ℂ p hp.le).gauge
        (T.waveletMultiplierLp p hp.le σ φ ψ) ≤ ENNReal.ofReal (T.cK ^ (2 / p) * ‖σ‖)) ∧
    (∀ σ : Lp ℂ ∞ T.hcm.measure, ‖T.waveletMultiplierLinfty σ φ ψ‖ ≤ ‖σ‖) := by
  refine ⟨fun σ ↦ T.nuclearENorm_waveletMultiplierL1_le σ φ ψ _ _ hφ₁ hψ₁,
    fun {p} hp σ ↦ ?_, fun σ ↦ by simpa [hprod] using T.norm_waveletMultiplierLinfty_le σ φ ψ⟩
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le⟩
  refine (T.mem_schatten_waveletMultiplierLp hp σ φ ψ hφ₁ hψ₁).2.trans_eq ?_; congr 1
  rw [mul_assoc (T.cK ^ (2 / p)), ← Real.mul_rpow (norm_nonneg φ) (norm_nonneg ψ), hprod,
    Real.one_rpow, mul_one]

/-! ### 4. Set Wavelet Multipliers and Localization Uncertainty Inequality -/

/-- The set wavelet multiplier $P_{S,\phi,\psi} = P_{\chi_S,\phi,\psi}$. -/
def waveletSetMultiplier (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) : Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure :=
  T.waveletMultiplierLinfty (indicatorLinfty T.hcm.measure S hS) φ ψ

/-- Definitional formula for `waveletSetMultiplier`. -/
theorem waveletSetMultiplier_def (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) :
    T.waveletSetMultiplier S hS φ ψ =
      T.waveletMultiplierLinfty (indicatorLinfty T.hcm.measure S hS) φ ψ := by
  rw [waveletSetMultiplier]

/-- Agreement of `waveletSetMultiplier` with `waveletMultiplierL1` on finite-measure sets. -/
theorem waveletSetMultiplier_eq_waveletMultiplierL1 (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S) (hS_fin : T.hcm.measure S ≠ ∞) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (hψ₂ : MemLp ψ 2 T.hcm.measure) :
    T.waveletSetMultiplier S hS φ ψ =
      T.waveletMultiplierL1 (indicatorL1 T.hcm.measure S hS hS_fin) φ ψ hφ₂ hψ₂ :=
  (T.waveletMultiplierL1_eq_waveletMultiplierLinfty
    ((coeFn_indicatorL1 T.hcm.measure S hS hS_fin).trans
      (coeFn_indicatorLinfty T.hcm.measure S hS).symm) φ ψ hφ₂ hψ₂).symm

/-- Operator norm bound $\|P_{S,\phi,\psi}\| \le \|\phi\|_\infty \|\psi\|_\infty$. -/
theorem norm_waveletSetMultiplier_le (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) :
    ‖T.waveletSetMultiplier S hS φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  rw [waveletSetMultiplier_def]
  exact (T.norm_waveletMultiplierLinfty_le _ φ ψ).trans
    ((mul_le_mul_of_nonneg_left (norm_indicatorLinfty_le T.hcm.measure S hS)
      (mul_nonneg (norm_nonneg φ) (norm_nonneg ψ))).trans_eq (mul_one _))

/-- Measure-controlled bound $\|P_{S,\phi,\psi}\| \le c_{\mathcal{K}}^2 \mu(S)$ for unit
$L^2(\Omega, \mu)$ windows. -/
theorem norm_waveletSetMultiplier_le_measureReal (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S) (hS_fin : T.hcm.measure S ≠ ∞) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1) :
    ‖T.waveletSetMultiplier S hS φ ψ‖ ≤ T.cK ^ 2 * T.hcm.measure.real S := by
  rw [T.waveletSetMultiplier_eq_waveletMultiplierL1 S hS hS_fin φ ψ
    (memLp_two_of_eLpNorm_eq_one φ hφ₁) (memLp_two_of_eLpNorm_eq_one ψ hψ₁)]
  simpa only [norm_indicatorL1] using T.norm_waveletMultiplierL1_le
    (indicatorL1 T.hcm.measure S hS hS_fin) φ ψ
    (memLp_two_of_eLpNorm_eq_one φ hφ₁) (memLp_two_of_eLpNorm_eq_one ψ hψ₁) hφ₁ hψ₁

/-- Theorem 4.8 / Theorem C(2) (Eq. `(1.22)`, `main.tex:451-455`, `main.tex:1190-1220`):
$\mu(S) \mu(F) \ge c_{\mathcal{K}}^{-4} (1 - \varepsilon_1 - \varepsilon_2)$ for vectors
$\varepsilon_1, \varepsilon_2$-localized for $P_{S,\phi,\psi}, P_{F,\phi,\psi}$. -/
theorem uncertainty_waveletSetMultiplier {S F : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hF : MeasurableSet F) (φ ψ : Lp ℂ ∞ T.hcm.measure)
    (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1)
    (hprod : ‖φ‖ * ‖ψ‖ ≤ 1) {ε₁ ε₂ : ℝ} (hsum : ε₁ + ε₂ < 1) {f : Lp ℂ 2 T.hcm.measure}
    (hf₁ : IsEpsLocalized ε₁ (T.waveletSetMultiplier S hS φ ψ) f)
    (hf₂ : IsEpsLocalized ε₂ (T.waveletSetMultiplier F hF φ ψ) f) :
    ENNReal.ofReal (T.cK⁻¹ ^ 4 * (1 - ε₁ - ε₂)) ≤ T.hcm.measure S * T.hcm.measure F := by
  let L₁ := T.waveletSetMultiplier S hS φ ψ; let L₂ := T.waveletSetMultiplier F hF φ ψ
  obtain ⟨hf_ne, hloc₁⟩ := (isEpsLocalized_iff ε₁ L₁ f).mp hf₁
  obtain ⟨-, hloc₂⟩ := (isEpsLocalized_iff ε₂ L₂ f).mp hf₂
  have hnf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hL₂_le1 : ‖L₂‖ ≤ 1 := (T.norm_waveletSetMultiplier_le F hF φ ψ).trans hprod
  have hdiff : ‖f - L₂ (L₁ f)‖ ≤ (ε₁ + ε₂) * ‖f‖ := by
    have hsplit : f - L₂ (L₁ f) = -(L₂ f - f) + L₂ (-(L₁ f - f)) := by
      simp only [map_neg, map_sub]; abel
    have h1 : ‖f - L₂ (L₁ f)‖ ≤ ‖L₂ f - f‖ + ‖L₂ (-(L₁ f - f))‖ := by
      rw [hsplit, ← norm_neg (L₂ f - f)]; exact norm_add_le _ _
    have h2 : ‖L₂ (-(L₁ f - f))‖ ≤ ‖L₂‖ * ‖L₁ f - f‖ := by
      simpa only [norm_neg] using L₂.le_opNorm (-(L₁ f - f))
    linarith [mul_le_mul hL₂_le1 hloc₁ (norm_nonneg _) zero_le_one]
  have hcomp_low : 1 - ε₁ - ε₂ ≤ ‖L₂ ∘L L₁‖ :=
    le_of_mul_le_mul_right ((by linarith [norm_sub_norm_le f (L₂ (L₁ f))] :
      (1 - ε₁ - ε₂) * ‖f‖ ≤ ‖L₂ (L₁ f)‖).trans ((L₂ ∘L L₁).le_opNorm f)) hnf_pos
  have hpos_meas {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
      (hLpos : 0 < ‖T.waveletSetMultiplier A hA φ ψ‖) : T.hcm.measure A ≠ 0 := fun h0 ↦ by
    have hle := T.norm_waveletSetMultiplier_le_measureReal A hA (by rw [h0]; simp) φ ψ hφ₁ hψ₁
    simp only [Measure.real, h0, ENNReal.toReal_zero, mul_zero] at hle; exact not_le_of_gt hLpos hle
  have hL₁_pos : 0 < ‖L₁‖ := by
    by_contra h0; push Not at h0
    have hle := (opNorm_comp_le L₂ L₁).trans_eq (by rw [le_antisymm h0 (norm_nonneg L₁), mul_zero])
    linarith
  have hL₂_pos : 0 < ‖L₂‖ := by
    by_contra h0; push Not at h0
    have hle := (opNorm_comp_le L₂ L₁).trans_eq (by rw [le_antisymm h0 (norm_nonneg L₂), zero_mul])
    linarith
  by_cases hS_fin : T.hcm.measure S = ∞
  · rw [hS_fin, ENNReal.top_mul (hpos_meas hF hL₂_pos)]; exact le_top
  by_cases hF_fin : T.hcm.measure F = ∞
  · rw [hF_fin, ENNReal.mul_top (hpos_meas hS hL₁_pos)]; exact le_top
  rw [← ofReal_measureReal hS_fin, ← ofReal_measureReal hF_fin,
    ← ENNReal.ofReal_mul MeasureTheory.measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod_le : 1 - ε₁ - ε₂ ≤ T.cK ^ 4 * (T.hcm.measure.real S * T.hcm.measure.real F) :=
    calc 1 - ε₁ - ε₂ ≤ ‖L₂‖ * ‖L₁‖ := hcomp_low.trans (opNorm_comp_le L₂ L₁)
      _ ≤ (T.cK ^ 2 * T.hcm.measure.real F) * (T.cK ^ 2 * T.hcm.measure.real S) :=
          mul_le_mul (T.norm_waveletSetMultiplier_le_measureReal F hF hF_fin φ ψ hφ₁ hψ₁)
            (T.norm_waveletSetMultiplier_le_measureReal S hS hS_fin φ ψ hφ₁ hψ₁)
            (norm_nonneg _) (mul_nonneg (sq_nonneg T.cK) MeasureTheory.measureReal_nonneg)
      _ = T.cK ^ 4 * (T.hcm.measure.real S * T.hcm.measure.real F) := by ring
  have hc4 : 0 < T.cK ^ 4 := pow_pos T.hcK 4
  have hmul := mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hc4.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc4.ne', one_mul, ← inv_pow] at hmul

/-- Corollary 4.9 (`main.tex:1226-1232`): $\mu(S) \mu(F) \ge c_{\mathcal{K}}^{-4}$. -/
theorem uncertainty_waveletSetMultiplier_of_eigenvalue_one
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (φ ψ : Lp ℂ ∞ T.hcm.measure) (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1)
    (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1) (hprod : ‖φ‖ * ‖ψ‖ ≤ 1)
    {f : Lp ℂ 2 T.hcm.measure} (hf : f ≠ 0)
    (hfS : T.waveletSetMultiplier S hS φ ψ f = f)
    (hfF : T.waveletSetMultiplier F hF φ ψ f = f) :
    ENNReal.ofReal (T.cK⁻¹ ^ 4) ≤ T.hcm.measure S * T.hcm.measure F := by
  simpa using T.uncertainty_waveletSetMultiplier hS hF φ ψ hφ₁ hψ₁ hprod
    (by norm_num : (0 : ℝ) + 0 < 1) ((isEpsLocalized_iff _ _ _).mpr ⟨hf, by simp [hfS]⟩)
    ((isEpsLocalized_iff _ _ _).mpr ⟨hf, by simp [hfF]⟩)

end FourierLikeTransform
/-! ### 5. Counterexamples for Equation (4.5) (Theorem 4.4) -/
section Estim3nErrata
private theorem re_inner_waveletMultiplierL1_indicatorL1_self {d : ℕ}
    (T : FourierLikeTransform d) {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (hF_fin : T.hcm.measure F ≠ ∞) (φ : Lp ℂ ∞ T.hcm.measure)
    (hφ₂ : MemLp φ 2 T.hcm.measure) (f : Lp ℂ 2 T.hcm.measure) :
    IntegrableOn (fun ξ ↦ ‖⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ‖ ^ 2) F T.hcm.measure ∧
      RCLike.re ⟪f, T.waveletMultiplierL1
          (indicatorL1 T.hcm.measure F hF hF_fin) φ φ hφ₂ hφ₂ f⟫_ℂ =
        ∫ ξ in F, ‖⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ‖ ^ 2 ∂T.hcm.measure := by
  set C := T.cK * (eLpNorm φ 2 T.hcm.measure).toReal * ‖f‖
  have hint_F : IntegrableOn (fun ξ ↦ ‖⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ‖ ^ 2) F
      T.hcm.measure := by
    refine (integrableOn_const (C := C ^ 2) hF_fin).mono' ?_ (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul_of_nonneg_right (T.norm_conjWindowKernel_le φ hφ₂ ξ) (norm_nonneg f))) 2)
    rw [show T.hcm.measure.restrict F = (T.hcm.measure.restrict T.hcm.cone).restrict F by
      rw [T.hcm.measure_restrict_cone]]
    exact (((continuous_norm.pow 2).comp_continuousOn
      (T.continuous_inner_conjWindowKernel φ hφ₂ f)).aestronglyMeasurable
      T.hcm.cone_measurableSet).restrict
  refine ⟨hint_F, ?_⟩
  rw [T.inner_waveletMultiplierL1_eq_integral_conjWindowKernel]
  have hae : (fun ξ ↦ indicatorL1 T.hcm.measure F hF hF_fin ξ *
        ⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ * star ⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ)
      =ᵐ[T.hcm.measure]
      F.indicator fun ξ ↦ RCLike.ofReal (‖⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ‖ ^ 2) := by
    filter_upwards [coeFn_indicatorL1 T.hcm.measure F hF hF_fin] with ξ hξ
    rw [hξ]; by_cases hx : ξ ∈ F
    · simp only [Set.indicator_of_mem hx, one_mul, RCLike.ofReal_eq_complex_ofReal]
      rw [RCLike.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · simp [hx]
  rw [integral_congr_ae hae, integral_indicator hF, integral_ofReal, RCLike.ofReal_re]

private theorem inner_conjWindowKernel_zero_eq {d : ℕ} (T : FourierLikeTransform d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (r : ℝ)
    (hφ₂ : MemLp ((r : ℂ) • indicatorLinfty T.hcm.measure S hS : Lp ℂ ∞ T.hcm.measure)
      2 T.hcm.measure)
    (hφ₁ : eLpNorm ((r : ℂ) • indicatorLinfty T.hcm.measure S hS : Lp ℂ ∞ T.hcm.measure)
      2 T.hcm.measure = 1) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T.hcm.cone)
    {c₀ : ℂ} (hc₀ : ∀ x ∈ T.hcm.cone, T.kernel x 0 = c₀) :
    ⟪T.conjWindowKernel _ hφ₂ 0, hφ₂.toLp _⟫_ℂ = c₀ := by
  let φ : Lp ℂ ∞ T.hcm.measure := (r : ℂ) • indicatorLinfty T.hcm.measure S hS
  let f : Lp ℂ 2 T.hcm.measure := hφ₂.toLp φ
  have hk0 : T.conjWindowKernel φ hφ₂ 0 = star c₀ • f := by
    apply Lp.ext; filter_upwards [T.coeFn_conjWindowKernel φ hφ₂ 0 h0, Lp.coeFn_smul (star c₀) f,
      hφ₂.coeFn_toLp, Lp.coeFn_smul (r : ℂ) (indicatorLinfty T.hcm.measure S hS),
      coeFn_indicatorLinfty T.hcm.measure S hS, T.hcm.ae_mem_cone] with x h1 h2 h3 h4 h5 hx
    rw [h1, hc₀ x hx, star_mul, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, h5]
    by_cases hxS : x ∈ S <;> simp [hxS, mul_comm]
  have hfn : ‖f‖ = 1 := by rw [Lp.norm_def, eLpNorm_congr_ae hφ₂.coeFn_toLp, hφ₁]; simp
  rw [hk0, inner_smul_left, inner_self_eq_norm_sq_to_K, hfn]; simp

private def scaledOneDimConeMeasure : HomogeneousConeMeasure 1 where
  cone := Set.univ; cone_convex := convex_univ; cone_smul _ _ _ := Set.mem_univ _
  cone_nonempty_interior := (by simp); cone_measurableSet := MeasurableSet.univ
  a := (1 : ℝ) / 2; ha := by norm_num
  measure := (1 / 4 : ℝ≥0) • (euclideanFourierTransform 1).hcm.measure
  measure_compl_cone := by simp
  measure_ac := by
    rw [euclideanFourierTransform_hcm, euclideanConeMeasure_measure, ENNReal.smul_def]
    exact Measure.AbsolutelyContinuous.smul_left .rfl _
  Q _ := 1 / 4; Q_nonneg _ := (by norm_num); Q_integrable := integrable_const (1 / 4 : ℝ)
  Q_int_pos := by
    rw [integral_const, smul_eq_mul, Measure.real]
    exact mul_pos (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr
      (Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))))
      (measure_ne_top _ _)) (by norm_num)
  Q_support _ h := absurd (Set.mem_univ _) h
  lintegral_polar {f} hf := by
    rw [ENNReal.smul_def, lintegral_smul_measure, smul_eq_mul,
      (euclideanFourierTransform 1).hcm.lintegral_polar hf,
      euclideanFourierTransform_hcm, euclideanConeMeasure_a]
    change (((1 / 4 : ℝ≥0) : ℝ≥0∞) * ∫⁻ ζ, ENNReal.ofReal (1 : ℝ) * _ ∂_) = _
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun ζ ↦ ?_
    rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_coe_nnreal]; congr 1; norm_num

private lemma memLp_vol_half_of_scaled (f : Lp ℂ 2 scaledOneDimConeMeasure.measure) :
    MemLp (((1 / 2 : ℝ) : ℂ) • (f : EuclideanSpace ℝ (Fin 1) → ℂ)) 2
      (euclideanFourierTransform 1).hcm.measure := by
  have h1 : (euclideanFourierTransform 1).hcm.measure =
      (4 : ℝ≥0) • scaledOneDimConeMeasure.measure := by
    change _ = (4 : ℝ≥0) • ((1 / 4 : ℝ≥0) • (euclideanFourierTransform 1).hcm.measure)
    rw [smul_smul]; norm_num
  rw [h1, ENNReal.smul_def]; exact ((Lp.memLp f).smul_measure ENNReal.coe_ne_top).const_smul _

private lemma memLp_scaled_two_of_vol (g : Lp ℂ 2 (euclideanFourierTransform 1).hcm.measure) :
    MemLp ((2 : ℂ) • (g : EuclideanSpace ℝ (Fin 1) → ℂ)) 2 scaledOneDimConeMeasure.measure := by
  change MemLp _ 2 ((1 / 4 : ℝ≥0) • _); rw [ENNReal.smul_def]
  exact ((Lp.memLp g).smul_measure ENNReal.coe_ne_top).const_smul _

private def scaledToVolEquiv :
    Lp ℂ 2 scaledOneDimConeMeasure.measure ≃ₗᵢ[ℂ]
      Lp ℂ 2 (euclideanFourierTransform 1).hcm.measure where
  toFun f := (memLp_vol_half_of_scaled f).toLp (((1 / 2 : ℝ) : ℂ) • (f : _ → ℂ))
  invFun g := (memLp_scaled_two_of_vol g).toLp ((2 : ℂ) • (g : _ → ℂ))
  map_add' f₁ f₂ := by
    rw [← MemLp.toLp_add (memLp_vol_half_of_scaled f₁) (memLp_vol_half_of_scaled f₂)]
    have hae : (f₁ + f₂ : _ → ℂ) =ᵐ[(1 / 4 : ℝ≥0) • (euclideanFourierTransform 1).hcm.measure]
        f₁ + f₂ := Lp.coeFn_add f₁ f₂
    exact MemLp.toLp_congr _ _ (((Measure.ae_smul_measure_iff
      (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)).mp hae).mono fun _ hx ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, hx, smul_add])
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_vol_half_of_scaled f)]
    have hae : (c • f : _ → ℂ) =ᵐ[(1 / 4 : ℝ≥0) • (euclideanFourierTransform 1).hcm.measure]
        c • (f : _ → ℂ) := Lp.coeFn_smul c f
    exact MemLp.toLp_congr _ _ (((Measure.ae_smul_measure_iff
      (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)).mp hae).mono fun _ hx ↦ by
        simp only [Pi.smul_apply, hx, smul_eq_mul]; ring)
  left_inv f := by
    apply Lp.ext; filter_upwards
      [(memLp_scaled_two_of_vol ((memLp_vol_half_of_scaled f).toLp _)).coeFn_toLp,
      Measure.ae_smul_measure (memLp_vol_half_of_scaled f).coeFn_toLp _] with x h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.smul_apply, smul_smul]; norm_num
  right_inv g := by
    apply Lp.ext; filter_upwards
      [(memLp_vol_half_of_scaled ((memLp_scaled_two_of_vol g).toLp _)).coeFn_toLp,
      (Measure.ae_smul_measure_iff (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)).mp
        (memLp_scaled_two_of_vol g).coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.smul_apply, smul_smul]; norm_num
  norm_map' f := by
    change ‖(memLp_vol_half_of_scaled f).toLp (((1 / 2 : ℝ) : ℂ) • (f : _ → ℂ))‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_vol_half_of_scaled f).coeFn_toLp,
      eLpNorm_const_smul]
    change _ = (eLpNorm (f : _ → ℂ) 2 (((1 / 4 : ℝ≥0) : ℝ≥0∞) • _)).toReal
    rw [eLpNorm_smul_measure_of_ne_zero (by norm_num)]; congr 1; simp only [smul_eq_mul]; congr 1
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity)]
    norm_num

private def scaledOneDimTransform : FourierLikeTransform 1 where
  hcm := scaledOneDimConeMeasure
  kernel x ξ := (4 : ℂ) * (euclideanFourierTransform 1).kernel x ξ
  kernel_continuous := continuousOn_const.mul (euclideanFourierTransform 1).kernel_continuous
  cK := 4
  hcK := by norm_num
  kernel_bound x _ ξ _ := by
    rw [norm_mul, Complex.norm_ofNat]
    simpa only [euclideanFourierTransform_cK, mul_one] using mul_le_mul_of_nonneg_left
      ((euclideanFourierTransform 1).kernel_bound x (Set.mem_univ _) ξ (Set.mem_univ _))
      (by positivity : (0 : ℝ) ≤ 4)
  kernel_homog {t} ht x _ ξ _ := congrArg ((4 : ℂ) * ·)
    ((euclideanFourierTransform 1).kernel_homog ht x (Set.mem_univ _) ξ (Set.mem_univ _))
  transform := scaledToVolEquiv.trans ((euclideanFourierTransform 1).transform.trans
    scaledToVolEquiv.symm)
  transform_eq_integral f hf := by
    have hf_vol : Integrable (f : _ → ℂ) (euclideanFourierTransform 1).hcm.measure :=
      (integrable_smul_measure (by norm_num : (((1 / 4 : ℝ≥0) : ℝ≥0∞)) ≠ 0)
        ENNReal.coe_ne_top).mp hf
    have hg_int : Integrable (scaledToVolEquiv f : _ → ℂ)
        (euclideanFourierTransform 1).hcm.measure :=
      (hf_vol.smul ((1 / 2 : ℝ) : ℂ)).congr (memLp_vol_half_of_scaled f).coeFn_toLp.symm
    filter_upwards [(memLp_scaled_two_of_vol
        ((euclideanFourierTransform 1).transform (scaledToVolEquiv f))).coeFn_toLp,
      Measure.ae_smul_measure ((euclideanFourierTransform 1).transform_eq_integral
        (scaledToVolEquiv f) hg_int) _] with ξ h1 h2
    dsimp only [LinearIsometryEquiv.trans_apply]
    change ((memLp_scaled_two_of_vol _).toLp _ : _ → ℂ) ξ =
      ∫ x, f x * ((4 : ℂ) * (euclideanFourierTransform 1).kernel x ξ)
        ∂((1 / 4 : ℝ≥0) • (euclideanFourierTransform 1).hcm.measure)
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ((memLp_vol_half_of_scaled f).coeFn_toLp.mono fun x hx ↦ ?_)
    have hfx : (scaledToVolEquiv f : _ → ℂ) x = (((1 / 2 : ℝ) : ℂ) • (f : _ → ℂ)) x := hx
    dsimp only; rw [hfx, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  symm_eq_integral g hg := by
    have hg_vol : Integrable (g : _ → ℂ) (euclideanFourierTransform 1).hcm.measure :=
      (integrable_smul_measure (by norm_num : (((1 / 4 : ℝ≥0) : ℝ≥0∞)) ≠ 0)
        ENNReal.coe_ne_top).mp hg
    have hg'_int : Integrable (scaledToVolEquiv g : _ → ℂ)
        (euclideanFourierTransform 1).hcm.measure :=
      (hg_vol.smul ((1 / 2 : ℝ) : ℂ)).congr (memLp_vol_half_of_scaled g).coeFn_toLp.symm
    filter_upwards [(memLp_scaled_two_of_vol
        ((euclideanFourierTransform 1).transform.symm (scaledToVolEquiv g))).coeFn_toLp,
      Measure.ae_smul_measure ((euclideanFourierTransform 1).symm_eq_integral
        (scaledToVolEquiv g) hg'_int) _] with x h1 h2
    change ((memLp_scaled_two_of_vol
        ((euclideanFourierTransform 1).transform.symm (scaledToVolEquiv g))).toLp _ : _ → ℂ) x =
      ∫ ξ, g ξ * star ((4 : ℂ) * (euclideanFourierTransform 1).kernel x ξ)
        ∂((1 / 4 : ℝ≥0) • (euclideanFourierTransform 1).hcm.measure)
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ((memLp_vol_half_of_scaled g).coeFn_toLp.mono fun ξ hξ ↦ ?_)
    have hgx : (scaledToVolEquiv g : _ → ℂ) ξ = (((1 / 2 : ℝ) : ℂ) • (g : _ → ℂ)) ξ := hξ
    dsimp only; rw [hgx, Pi.smul_apply, smul_eq_mul, star_mul, star_ofNat]; push_cast; ring

/-- Refutation of the unedited integrand in the Hilbert–Schmidt display: on the 1D Euclidean
Fourier transform ($c_{\mathcal{K}} = 1$, $|\mathcal{K}(x,\xi)| = 1$), there exist unit
$L^2$ windows $\phi = \psi$ and $\sigma \in L^1(\mathbb{R})$ for which the unedited integral
$\int_\mathbb{R} \sigma(\xi) \langle \bar\phi |\mathcal{K}_\xi|^2,
P_{\bar\sigma,\psi,\phi}\bar\psi\rangle\,\mathrm{d}\xi$ vanishes whereas
$\|P_{\sigma,\phi,\psi}\|_{S_2}^2 > 0$. -/
theorem estim3n_unrepaired_integral_false :
    ∃ (T : FourierLikeTransform 1) (φ ψ : Lp ℂ ∞ T.hcm.measure)
      (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1)
      (σ : Lp ℂ 1 T.hcm.measure),
      let hφ₂ := memLp_two_of_eLpNorm_eq_one φ hφ₁
      let hψ₂ := memLp_two_of_eLpNorm_eq_one ψ hψ₁
      let P := T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂
      let P_adj := T.waveletMultiplierL1 (star σ) ψ φ hψ₂ hφ₂
      let φ₂ : Lp ℂ 2 T.hcm.measure := hφ₂.toLp φ
      let ψ₂ : Lp ℂ 2 T.hcm.measure := hψ₂.toLp ψ
      (∀ x ξ, ‖T.kernel x ξ‖ = 1) ∧
      (∫ ξ, σ ξ * ⟪star φ₂, P_adj (star ψ₂)⟫_ℂ ∂T.hcm.measure) = 0 ∧
      0 < ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge P).toReal ^ 2 := by
  let T := euclideanFourierTransform 1
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  let φ : Lp ℂ ∞ T.hcm.measure := ((T.hcm.measure.real S)⁻¹.sqrt : ℂ) •
    indicatorLinfty T.hcm.measure S measurableSet_closedBall
  have hφ₁ : eLpNorm φ 2 T.hcm.measure = 1 :=
    eLpNorm_two_smul_indicatorLinfty_eq_one T.hcm.measure measurableSet_closedBall
      (T.hcm.measure_closedBall_zero_pos zero_lt_one)
      (T.hcm.measure_closedBall_zero_ne_top zero_lt_one)
  let hφ₂ := memLp_two_of_eLpNorm_eq_one φ hφ₁; let f : Lp ℂ 2 T.hcm.measure := hφ₂.toLp φ
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦ ‖⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ‖ ^ 2
  have hg0 : g 0 = 1 := by
    dsimp only [g]; rw [inner_conjWindowKernel_zero_eq T measurableSet_closedBall _ hφ₂ hφ₁
      (Set.mem_univ 0) (c₀ := 1) (fun x _ ↦ by simp [T]), norm_one, one_pow]
  have hg_cont : Continuous g := (continuous_norm.pow 2).comp
    (continuousOn_univ.mp (T.continuous_inner_conjWindowKernel φ hφ₂ f))
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp (hg_cont.continuousAt (x := 0)) (1 / 2)
    (by norm_num)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (δ / 2)
  have hA_fin := T.hcm.measure_closedBall_zero_ne_top hδ2
  have hA_pos : 0 < T.hcm.measure.real A :=
    ENNReal.toReal_pos (T.hcm.measure_closedBall_zero_pos hδ2).ne' hA_fin
  have hg_int : Integrable g T.hcm.measure :=
    ((Lp.memLp (T.transform (Lp.multiplicationOperator φ f))).integrable_norm_pow
      two_ne_zero).congr ((T.transform_multiplicationOperator_ae_eq_inner_conjWindowKernel
        φ hφ₂ f).mono fun _ h ↦ by dsimp only [g]; rw [h])
  set M := ∫ ξ, g ξ ∂T.hcm.measure; have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  let R : ℝ := max 1 ((4 * M + 1) / T.hcm.radialConst)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R
  have hB_fin := T.hcm.measure_closedBall_zero_ne_top hR
  have hB_gt : 4 * M < T.hcm.measure.real B := by
    have hmr := T.hcm.measureReal_closedBall_zero hR
    have ha : 2 * T.hcm.a = 1 := by
      have h1 := euclideanConeMeasure_a 1; rw [Nat.cast_one] at h1
      change 2 * (euclideanConeMeasure 1).a = 1; rw [h1]; norm_num
    rw [ha, div_one, Real.rpow_one] at hmr
    have hm := mul_le_mul_of_nonneg_left (le_max_right 1 ((4 * M + 1) / T.hcm.radialConst))
      T.hcm.radialConst_pos.le
    rw [mul_div_cancel₀ _ T.hcm.radialConst_pos.ne'] at hm; linarith
  let σA := indicatorL1 T.hcm.measure A measurableSet_closedBall hA_fin
  let σB := indicatorL1 T.hcm.measure B measurableSet_closedBall hB_fin
  let σ : Lp ℂ 1 T.hcm.measure :=
    ((T.hcm.measure.real B : ℝ) : ℂ) • σA + ((-(T.hcm.measure.real A) : ℝ) : ℂ) • σB
  refine ⟨T, φ, φ, hφ₁, hφ₁, σ, fun _ _ ↦ by simp [T], ?_, ?_⟩
  · rw [integral_mul_const]
    have hae : (σ : _ → ℂ) =ᵐ[T.hcm.measure] fun ξ ↦ ((T.hcm.measure.real B : ℝ) : ℂ) * σA ξ +
        ((-(T.hcm.measure.real A) : ℝ) : ℂ) * σB ξ := by
      filter_upwards [Lp.coeFn_add (((T.hcm.measure.real B : ℝ) : ℂ) • σA)
          (((-(T.hcm.measure.real A) : ℝ) : ℂ) • σB),
        Lp.coeFn_smul ((T.hcm.measure.real B : ℝ) : ℂ) σA,
        Lp.coeFn_smul ((-(T.hcm.measure.real A) : ℝ) : ℂ) σB] with ξ h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [integral_congr_ae hae,
      integral_add ((memLp_one_iff_integrable.mp (Lp.memLp σA)).const_mul _)
        ((memLp_one_iff_integrable.mp (Lp.memLp σB)).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_congr_ae (coeFn_indicatorL1 T.hcm.measure A measurableSet_closedBall hA_fin),
      integral_congr_ae (coeFn_indicatorL1 T.hcm.measure B measurableSet_closedBall hB_fin),
      integral_indicator_const _ measurableSet_closedBall,
      integral_indicator_const _ measurableSet_closedBall]
    have h0 : ((T.hcm.measure.real B : ℝ) : ℂ) * (T.hcm.measure.real A • (1 : ℂ)) +
        ((-(T.hcm.measure.real A) : ℝ) : ℂ) * (T.hcm.measure.real B • (1 : ℂ)) = 0 := by
      simp only [Complex.real_smul, mul_one]; push_cast; ring
    rw [h0, zero_mul]
  · set P := T.waveletMultiplierL1 σ φ φ hφ₂ hφ₂
    have hP_ne : P ≠ 0 := fun hP0 ↦ by
      have hre0 : RCLike.re ⟪f, P f⟫_ℂ = 0 := by rw [hP0, zero_apply, inner_zero_right, map_zero]
      have hP_eq : P = ((T.hcm.measure.real B : ℝ) : ℂ) • T.waveletMultiplierL1 σA φ φ hφ₂ hφ₂ +
          ((-(T.hcm.measure.real A) : ℝ) : ℂ) • T.waveletMultiplierL1 σB φ φ hφ₂ hφ₂ := by
        dsimp only [P, σ]; rw [T.waveletMultiplierL1_add_left,
          T.waveletMultiplierL1_smul_left, T.waveletMultiplierL1_smul_left]
      obtain ⟨hintA, hreA⟩ := re_inner_waveletMultiplierL1_indicatorL1_self T
        measurableSet_closedBall hA_fin φ hφ₂ f
      obtain ⟨-, hreB⟩ := re_inner_waveletMultiplierL1_indicatorL1_self T
        measurableSet_closedBall hB_fin φ hφ₂ f
      have hre_split : RCLike.re ⟪f, P f⟫_ℂ =
          T.hcm.measure.real B * (∫ ξ in A, g ξ ∂T.hcm.measure) -
            T.hcm.measure.real A * (∫ ξ in B, g ξ ∂T.hcm.measure) := by
        rw [hP_eq, add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right,
          inner_smul_right, map_add, ← hreA, ← hreB]
        simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]; ring
      have hlow : (1 / 2 : ℝ) * T.hcm.measure.real A ≤ ∫ ξ in A, g ξ ∂T.hcm.measure := by
        have hm := setIntegral_mono_on (integrableOn_const (C := 1 / 2) hA_fin) hintA
          measurableSet_closedBall fun ξ hξ ↦ by
            have hd : dist (g ξ) (g 0) < 1 / 2 := hδ_lt (lt_of_le_of_lt hξ (half_lt_self hδ))
            rw [hg0, Real.dist_eq] at hd
            have := (abs_lt.mp hd).1; dsimp only [g] at this ⊢; linarith
        rwa [setIntegral_const, smul_eq_mul, mul_comm] at hm
      have hup : ∫ ξ in B, g ξ ∂T.hcm.measure ≤ M :=
        setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [hre_split] at hre0; nlinarith
    have hm := (T.isHilbertSchmidt_waveletMultiplierL1 σ φ φ hφ₂ hφ₂).2
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply] at hm
    exact sq_pos_of_pos (ENNReal.toReal_pos
      ((eNorm_pos.mpr hP_ne).trans_le (enorm_le_gauge_schatten one_le_two P)).ne' hm.ne)

/-- Refutation of the omitted $c_{\mathcal{K}}^4$ factor in the Hilbert–Schmidt display: on the
scaled 1D Fourier-like transform with $\mu = \frac{1}{4}\mathrm{vol}$ and
$\mathcal{K}(x,\xi) = 4 e^{-2\pi i x \xi}$ ($c_{\mathcal{K}} = 4$), there exist unit
$L^2(\mu)$ windows $\phi = \psi$ and $\sigma \in L^1(\mu)$ with
$\|P_{\sigma,\phi,\psi}\|_{S_2}^2 > \|\sigma\|_{1,\mu}^2$. -/
theorem estim3n_unrepaired_bound_false :
    ∃ (T : FourierLikeTransform 1) (φ ψ : Lp ℂ ∞ T.hcm.measure)
      (hφ₁ : eLpNorm φ 2 T.hcm.measure = 1) (hψ₁ : eLpNorm ψ 2 T.hcm.measure = 1)
      (σ : Lp ℂ 1 T.hcm.measure),
      let hφ₂ := memLp_two_of_eLpNorm_eq_one φ hφ₁
      let hψ₂ := memLp_two_of_eLpNorm_eq_one ψ hψ₁
      let P := T.waveletMultiplierL1 σ φ ψ hφ₂ hψ₂
      ‖σ‖ ^ 2 < ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge P).toReal ^ 2 := by
  let T := scaledOneDimTransform
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  let φ : Lp ℂ ∞ T.hcm.measure := ((T.hcm.measure.real S)⁻¹.sqrt : ℂ) •
    indicatorLinfty T.hcm.measure S measurableSet_closedBall
  have hφ₁ : eLpNorm φ 2 T.hcm.measure = 1 :=
    eLpNorm_two_smul_indicatorLinfty_eq_one T.hcm.measure measurableSet_closedBall
      (T.hcm.measure_closedBall_zero_pos zero_lt_one)
      (T.hcm.measure_closedBall_zero_ne_top zero_lt_one)
  let hφ₂ := memLp_two_of_eLpNorm_eq_one φ hφ₁; let f : Lp ℂ 2 T.hcm.measure := hφ₂.toLp φ
  have hf_norm : ‖f‖ = 1 := by rw [Lp.norm_def, eLpNorm_congr_ae hφ₂.coeFn_toLp, hφ₁]; simp
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦ ‖⟪T.conjWindowKernel φ hφ₂ ξ, f⟫_ℂ‖ ^ 2
  have hg0 : g 0 = 16 := by
    dsimp only [g]; rw [inner_conjWindowKernel_zero_eq T measurableSet_closedBall _ hφ₂ hφ₁
      (Set.mem_univ 0) (c₀ := 4) (fun x _ ↦ by simp [T, scaledOneDimTransform])]; norm_num
  have hg_cont : Continuous g := (continuous_norm.pow 2).comp
    (continuousOn_univ.mp (T.continuous_inner_conjWindowKernel φ hφ₂ f))
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp (hg_cont.continuousAt (x := 0)) 2
    zero_lt_two
  have hδ2 : 0 < δ / 2 := half_pos hδ
  let F := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (δ / 2)
  have hF_fin := T.hcm.measure_closedBall_zero_ne_top hδ2
  let σ : Lp ℂ 1 T.hcm.measure := indicatorL1 T.hcm.measure F measurableSet_closedBall hF_fin
  refine ⟨T, φ, φ, hφ₁, hφ₁, σ, ?_⟩
  set P := T.waveletMultiplierL1 σ φ φ hφ₂ hφ₂
  obtain ⟨hintF, hreF⟩ := re_inner_waveletMultiplierL1_indicatorL1_self T
    measurableSet_closedBall hF_fin φ hφ₂ f
  have h2σ : 2 * ‖σ‖ ≤ RCLike.re ⟪f, P f⟫_ℂ := by
    rw [hreF, norm_indicatorL1, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (C := 2) hF_fin) hintF measurableSet_closedBall
      fun ξ hξ ↦ by
        have hd : dist (g ξ) (g 0) < 2 := hδ_lt (lt_of_le_of_lt hξ (half_lt_self hδ))
        rw [hg0, Real.dist_eq] at hd
        have := (abs_lt.mp hd).1; dsimp only [g] at this ⊢; linarith
  have hop_ge : 2 * ‖σ‖ ≤ ‖P‖ := h2σ.trans <| (RCLike.re_le_norm _).trans <|
    (norm_inner_le_norm (𝕜 := ℂ) f (P f)).trans <|
      (mul_le_mul_of_nonneg_left (P.le_opNorm f) (norm_nonneg f)).trans_eq (by rw [hf_norm]; ring)
  have hm := (T.isHilbertSchmidt_waveletMultiplierL1 σ φ φ hφ₂ hφ₂).2
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply] at hm
  have hgauge_ge : ‖P‖ ≤
      ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge P).toReal := by
    have hle := ENNReal.toReal_mono hm.ne (enorm_le_gauge_schatten one_le_two P)
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg P)] at hle
  have hσ_pos : 0 < ‖σ‖ := by
    rw [norm_indicatorL1]
    exact ENNReal.toReal_pos (T.hcm.measure_closedBall_zero_pos hδ2).ne' hF_fin
  exact pow_lt_pow_left₀ ((by linarith : ‖σ‖ < 2 * ‖σ‖).trans_le (hop_ge.trans hgauge_ge))
    (norm_nonneg σ) two_ne_zero
end Estim3nErrata
end Papers.arxiv_1711_05418
