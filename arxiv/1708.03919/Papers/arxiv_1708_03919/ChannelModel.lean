module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Mohammadali Mohammadi, Himal
   A. Suraweera, Zhiguo Ding, "Full-duplex Multi-Antenna Relay Assisted Cooperative
   Non-Orthogonal Multiple Access", arXiv:1708.03919 (v1), https://arxiv.org/abs/1708.03919.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_03919.SystemModel
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Rayleigh Fading Channel Gain Distributions and Erlang/Gamma CDF Bridges

This module derives the exact probability laws of the Rayleigh fading channel power gains in
Section II of `arXiv:1708.03919v1` from canonical circularly symmetric complex Gaussian laws
(`TauCeti.Probability.properComplexGaussianMeasure`), together with Erlang/Gamma and Exponential
cumulative distribution and survival bridges used in the outage derivations of Sections III–IV,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1708_03919.hasLaw_norm_sq_properComplexGaussian_one`:
  scalar Rayleigh fading $h_{1,i} \sim \mathcal{CN}(0, 1) \implies
  |h_{1,i}|^2 \sim \mathrm{Exp}(1)$.
* `Papers.arxiv_1708_03919.hasLaw_norm_sq_dotProduct_unit_properComplexGaussian`:
  residual inter-user interference gain $\mathbf{f}_{1,i} \sim \mathcal{CN}(0, q_r I_{N_T})$
  projected onto any unit beamformer $\mathbf{w}$ satisfies
  $|\mathbf{f}_{1,i}^T \mathbf{w}|^2 \sim \mathrm{Exp}(1 / q_r)$.
* `Papers.arxiv_1708_03919.hasLaw_norm_sq_properComplexGaussian_vec`,
  `Papers.arxiv_1708_03919.hasLaw_mrc_gain_properComplexGaussian`:
  source-to-relay MRC gain $\mathbf{h}_R \sim \mathcal{CN}(0, I_{N_R}) \implies
  |\langle \mathbf{w}_r^{\mathrm{MRC}}, \mathbf{h}_R \rangle|^2 = \|\mathbf{h}_R\|^2
  \sim \mathrm{Gamma}(N_R, 1)$.
* `Papers.arxiv_1708_03919.hasLaw_norm_sq_tzfProj_properComplexGaussian`,
  `Papers.arxiv_1708_03919.hasLaw_tzf_far_gain_properComplexGaussian`:
  relay-to-far-user TZF gain $\mathbf{f}_{2,i} \sim \mathcal{CN}(0, I_{N_T})$ ($N_T > 1$) satisfies
  $|\mathbf{f}_{2,i}^T \mathbf{w}_{t,i}^{\mathrm{ZF}}|^2 = \|\mathbf{B} \mathbf{f}_{2,i}^*\|^2
  \sim \mathrm{Gamma}(N_T - 1, 1)$.
* `Papers.arxiv_1708_03919.measureReal_Ioi_gammaMeasure_nat`,
  `Papers.arxiv_1708_03919.measureReal_Iio_gammaMeasure_nat`,
  `Papers.arxiv_1708_03919.measureReal_Iic_gammaMeasure_nat`,
  `Papers.arxiv_1708_03919.measureReal_Iio_gammaMeasure_nat_sum`,
  `Papers.arxiv_1708_03919.measureReal_Iic_gammaMeasure_nat_sum`,
  `Papers.arxiv_1708_03919.measureReal_Iic_expMeasure_eq`,
  `Papers.arxiv_1708_03919.measureReal_Iio_expMeasure_eq`,
  `Papers.arxiv_1708_03919.measureReal_Ioi_expMeasure_eq`:
  Erlang/Gamma and Exponential CDF and survival identities in terms of
  `Real.upperIncompleteGamma` and finite Poisson sums.

## Source correspondence

* Section II-A (lines 368–437): Rayleigh fading models $h_{1,i} \sim \mathcal{CN}(0, 1)$,
  $\mathbf{f}_{1,i} \sim \mathcal{CN}(0, q_r I_{N_T})$,
  $\mathbf{h}_R \sim \mathcal{CN}(0, I_{N_R})$, and
  $\mathbf{f}_{2,i} \sim \mathcal{CN}(0, I_{N_T})$.
* Section II-B (lines 444–462): MRC combining gain $\|\mathbf{h}_R\|^2 \sim \mathrm{Gamma}(N_R, 1)$
  and TZF projection gain $\|\mathbf{B} \mathbf{f}_{2,i}^*\|^2 \sim \mathrm{Gamma}(N_T - 1, 1)$
  for $N_T > 1$.
* Sections III–IV (Propositions 1–4): Exponential and Erlang/Gamma CDF and survival formulas.
-/

public section

namespace Papers.arxiv_1708_03919

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped Real InnerProductSpace ComplexConjugate ComplexOrder Matrix

/-! ### Section 1: Scalar Rayleigh and Inter-User Interference Channel Gains -/

/-- Scalar unit-variance Rayleigh fading: if $h \sim \mathcal{CN}(0, 1)$, then the squared channel
magnitude $|h|^2$ follows the unit-rate exponential distribution $\mathrm{Exp}(1)$. -/
theorem hasLaw_norm_sq_properComplexGaussian_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fin 1 → ℂ}
    (hh : HasLaw h
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P) :
    HasLaw (fun ω ↦ ‖h ω 0‖ ^ 2) (expMeasure 1) P := by
  have h1 := hh.norm_sq_sub_eval_properComplexGaussianMeasure Matrix.PosSemidef.one 0
  have hmap :
      (expMeasure 1).map (fun x : ℝ ↦ ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re * x) =
        expMeasure 1 := by
    simp only [Matrix.one_apply_eq, Complex.one_re, one_mul]
    exact Measure.map_id
  rw [hmap] at h1
  simpa only [Pi.zero_apply, sub_zero] using h1

/-- Complex-scalar multiple of the identity matrix is positive semidefinite for nonnegative real
scalars. -/
private theorem posSemidef_ofReal_smul_one {n : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    ((q : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  have hsmul : (q : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = q • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact Matrix.PosSemidef.one.smul hq

/-- Residual inter-user interference gain: if $\mathbf{f} \sim \mathcal{CN}(0, q_r I_{N_T})$ with
$q_r > 0$ and $\mathbf{w} \in \mathbb{C}^{N_T}$ is any unit-norm beamformer ($\|\mathbf{w}\| = 1$),
then $|\mathbf{f}^T \mathbf{w}|^2 \sim \mathrm{Exp}(1 / q_r)$. -/
theorem hasLaw_norm_sq_dotProduct_unit_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N_T : ℕ} {q_r : ℝ} (hq : 0 < q_r)
    (w : EuclideanSpace ℂ (Fin N_T)) (hw : ‖w‖ = 1) {f : Ω → Fin N_T → ℂ}
    (hf : HasLaw f
      (properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ))) P) :
    HasLaw (fun ω ↦ ‖f ω ⬝ᵥ w.ofLp‖ ^ 2) (expMeasure (1 / q_r)) P := by
  let L : Matrix (Fin 1) (Fin N_T) ℂ := Matrix.of fun (_ : Fin 1) j ↦ w.ofLp j
  have hC : ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ)).PosSemidef :=
    posSemidef_ofReal_smul_one (le_of_lt hq)
  have haff := hf.affine_properComplexGaussianMeasure hC L 0
  have hcov :
      L * ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) * Lᴴ =
        (q_r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, L, Matrix.of_apply]
    have hnorm : ∑ x : Fin N_T, w.ofLp x * star (w.ofLp x) = 1 := by
      have hsq : inner ℂ w w = (‖w‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K w
      rw [hw, Complex.ofReal_one, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at hsq
      simp only [dotProduct, Pi.star_apply] at hsq
      exact hsq
    rw [hnorm, mul_one]
  have hmean : L *ᵥ (0 : Fin N_T → ℂ) + (0 : Fin 1 → ℂ) = 0 := by simp
  rw [hmean, hcov] at haff
  have hmod := haff.norm_sq_sub_eval_properComplexGaussianMeasure
    (posSemidef_ofReal_smul_one (le_of_lt hq)) 0
  have hmap :
      (expMeasure 1).map
          (fun x : ℝ ↦ (((q_r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re * x) =
        expMeasure (1 / q_r) := by
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
    exact expMeasure_map_const_mul hq
  rw [hmap] at hmod
  have heq : (fun ω ↦ ‖(L *ᵥ f ω + (0 : Fin 1 → ℂ)) 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2) =
      fun ω ↦ ‖f ω ⬝ᵥ w.ofLp‖ ^ 2 := by
    funext ω
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, sub_zero, Matrix.mulVec, dotProduct, L,
      Matrix.of_apply]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (w.ofLp j) (f ω j)
  rwa [heq] at hmod

/-! ### Section 2: Multi-Antenna MRC Source-to-Relay Gain -/

/-- The realified covariance of the $N \times N$ complex identity matrix is $\frac{1}{2} I_{2N}$. -/
private theorem complexGaussianRealCovariance_one (n : ℕ) :
    complexGaussianRealCovariance (1 : Matrix (Fin n) (Fin n) ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  ext a b
  cases a <;> cases b <;>
    simp [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
      complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr,
      Matrix.one_apply, div_eq_inv_mul] <;>
    split_ifs <;> simp

/-- The real Euclidean embedding `complexToRealEuclidean` preserves squared Euclidean norm. -/
private theorem norm_sq_complexToRealEuclidean (n : ℕ) (z : Fin n → ℂ) :
    ‖complexToRealEuclidean (Fin n) z‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_complexToRealEuclidean, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Multi-antenna Rayleigh channel vector norm squared: if $\mathbf{h} \sim \mathcal{CN}(0,
I_{N_R})$ with $N_R > 0$, then $\|\mathbf{h}\|^2 \sim \mathrm{Gamma}(N_R, 1)$. -/
theorem hasLaw_norm_sq_properComplexGaussian_vec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_R : ℕ} (hNR : 0 < N_R) {h : Ω → Fin N_R → ℂ}
    (hh : HasLaw h
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P) :
    HasLaw (fun ω ↦ ‖WithLp.toLp 2 (h ω)‖ ^ 2) (gammaMeasure (N_R : ℝ) 1) P := by
  have hreal := hh.complexToRealEuclidean_properComplexGaussianMeasure
  rw [map_zero, complexGaussianRealCovariance_one] at hreal
  have hmeas_sq : Measurable (fun x : EuclideanSpace ℝ (Fin N_R ⊕ Fin N_R) ↦ ‖x‖ ^ 2) :=
    continuous_norm.measurable.pow_const 2
  have hlaw_eq :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N_R ⊕ Fin N_R))
          ((2⁻¹ : ℝ) • (1 : Matrix (Fin N_R ⊕ Fin N_R) (Fin N_R ⊕ Fin N_R) ℝ))).map
        (fun x ↦ ‖x‖ ^ 2) = gammaMeasure (N_R : ℝ) 1 := by
    have hscale :
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin N_R ⊕ Fin N_R))
            ((2⁻¹ : ℝ) • (1 : Matrix (Fin N_R ⊕ Fin N_R) (Fin N_R ⊕ Fin N_R) ℝ)) =
          (stdGaussian (EuclideanSpace ℝ (Fin N_R ⊕ Fin N_R))).map
            (fun z ↦ (0 : EuclideanSpace ℝ (Fin N_R ⊕ Fin N_R)) + Real.sqrt (2⁻¹ : ℝ) • z) := by
      have hm := map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin N_R ⊕ Fin N_R))
        (Matrix.PosSemidef.one (n := Fin N_R ⊕ Fin N_R) (R := ℝ))
        (0 : EuclideanSpace ℝ (Fin N_R ⊕ Fin N_R)) (Real.sqrt (2⁻¹ : ℝ))
      rw [multivariateGaussian_zero_one, smul_zero, add_zero,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hm
      exact hm.symm
    rw [hscale, Measure.map_map hmeas_sq (by fun_prop)]
    have hfun : (fun x : EuclideanSpace ℝ (Fin N_R ⊕ Fin N_R) ↦ ‖x‖ ^ 2) ∘
        (fun z ↦ (0 : EuclideanSpace ℝ (Fin N_R ⊕ Fin N_R)) + Real.sqrt (2⁻¹ : ℝ) • z) =
        (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) ∘ (fun z ↦ ‖z‖ ^ 2) := by
      funext z
      simp only [Function.comp_apply, zero_add, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    rw [hfun, ← Measure.map_map (measurable_const_mul _) hmeas_sq, stdGaussian_map_norm_sq]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N_R ⊕ Fin N_R)) = 2 * N_R := by
      rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
      ring
    rw [hdim, Nat.cast_mul, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < 2 * (N_R : ℝ) := by positivity
    rw [chiSquaredMeasure_eq_gammaMeasure hpos]
    have hhalf : 2 * (N_R : ℝ) / 2 = (N_R : ℝ) := by ring
    rw [hhalf, gammaMeasure_map_const_mul (by norm_num : (0 : ℝ) < 2⁻¹)]
    norm_num
  have hcomp : HasLaw (fun ω ↦ ‖complexToRealEuclidean (Fin N_R) (h ω)‖ ^ 2)
      (gammaMeasure (N_R : ℝ) 1) P :=
    HasLaw.comp ⟨hmeas_sq.aemeasurable, hlaw_eq⟩ hreal
  have hfn : (fun ω ↦ ‖complexToRealEuclidean (Fin N_R) (h ω)‖ ^ 2) =
      fun ω ↦ ‖WithLp.toLp 2 (h ω)‖ ^ 2 := by
    funext ω; exact norm_sq_complexToRealEuclidean N_R (h ω)
  rwa [hfn] at hcomp

/-- Direct MRC source-to-relay channel power gain distribution: if $\mathbf{h}_R \sim
\mathcal{CN}(0, I_{N_R})$ with $N_R > 0$, then the MRC effective gain
$|\langle \mathbf{w}_r^{\mathrm{MRC}}, \mathbf{h}_R \rangle|^2$ follows $\mathrm{Gamma}(N_R, 1)$.
-/
theorem hasLaw_mrc_gain_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_R : ℕ} (hNR : 0 < N_R) {h : Ω → Fin N_R → ℂ}
    (hh : HasLaw h
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P) :
    HasLaw (fun ω ↦ ‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h ω))) (WithLp.toLp 2 (h ω))‖ ^ 2)
      (gammaMeasure (N_R : ℝ) 1) P := by
  have hlaw := hasLaw_norm_sq_properComplexGaussian_vec hNR hh
  have heq :
      (fun ω ↦ ‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h ω))) (WithLp.toLp 2 (h ω))‖ ^ 2) =
        fun ω ↦ ‖WithLp.toLp 2 (h ω)‖ ^ 2 := by
    funext ω; exact norm_inner_mrcBeamformer_sq (WithLp.toLp 2 (h ω))
  rwa [heq]

/-! ### Section 3: Multi-Antenna TZF Relay-to-Far-User Gain -/

/-- Orthogonal projection `tzfProj v x` lies in the orthogonal complement of `span ℂ {v}`. -/
private theorem tzfProj_mem_orthogonal_span {N_T : ℕ} (v x : EuclideanSpace ℂ (Fin N_T)) :
    tzfProj v x ∈ (Submodule.span ℂ ({v} : Set (EuclideanSpace ℂ (Fin N_T))))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [Submodule.mem_span_singleton] at hu
  rcases hu with ⟨c, rfl⟩
  rw [inner_smul_left, inner_tzfProj_left, mul_zero]

/-- Dimension of the orthogonal complement of a nonzero vector in $\mathbb{C}^{N_T}$ is $N_T - 1$.
-/
private theorem finrank_orthogonal_span_singleton {N_T : ℕ} {v : EuclideanSpace ℂ (Fin N_T)}
    (hv : v ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ ({v} : Set (EuclideanSpace ℂ (Fin N_T))))ᗮ = N_T - 1 := by
  have hspan :
      Module.finrank ℂ (Submodule.span ℂ ({v} : Set (EuclideanSpace ℂ (Fin N_T)))) = 1 :=
    finrank_span_singleton hv
  have hsum :=
    Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℂ ({v} : Set (EuclideanSpace ℂ (Fin N_T))))
  rw [hspan, finrank_euclideanSpace_fin] at hsum
  omega

/-- TZF projection gain distribution: if $\mathbf{f} \sim \mathcal{CN}(0, I_{N_T})$ with $N_T > 1$
and $\mathbf{v} \in \mathbb{C}^{N_T}$ is any nonzero effective self-interference vector, then
$\|\mathbf{B} \mathbf{f}^*\|^2 \sim \mathrm{Gamma}(N_T - 1, 1)$. -/
theorem hasLaw_norm_sq_tzfProj_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N_T : ℕ} (hNT : 1 < N_T) {v : EuclideanSpace ℂ (Fin N_T)} (hv : v ≠ 0)
    {f : Ω → Fin N_T → ℂ}
    (hf : HasLaw f
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P) :
    HasLaw (fun ω ↦ ‖tzfProj v (WithLp.toLp 2 (star (f ω)))‖ ^ 2)
      (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) P := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin N_T)) := Submodule.span ℂ {v}
  have hdim : Module.finrank ℂ Sᗮ = N_T - 1 := finrank_orthogonal_span_singleton hv
  let b : OrthonormalBasis (Fin (N_T - 1)) ℂ Sᗮ :=
    (stdOrthonormalBasis ℂ Sᗮ).reindex (finCongr hdim)
  let e : Fin (N_T - 1) → EuclideanSpace ℂ (Fin N_T) := fun j ↦ (b j : EuclideanSpace ℂ (Fin N_T))
  let U : Matrix (Fin (N_T - 1)) (Fin N_T) ℂ := Matrix.of fun j k ↦ (e j).ofLp k
  have hU_unitary : U * (1 : Matrix (Fin N_T) (Fin N_T) ℂ) * Uᴴ = 1 := by
    rw [Matrix.mul_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply]
    have hinner : inner ℂ (e j) (e i) = if j = i then 1 else 0 := by
      have horth := b.orthonormal
      change inner ℂ (b j) (b i) = if j = i then 1 else 0
      rw [orthonormal_iff_ite.mp horth]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [dotProduct, Pi.star_apply] at hinner
    rw [hinner]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have haff := hf.affine_properComplexGaussianMeasure Matrix.PosSemidef.one U 0
  have hmean : U *ᵥ (0 : Fin N_T → ℂ) + (0 : Fin (N_T - 1) → ℂ) = 0 := by simp
  rw [hmean, hU_unitary] at haff
  have haff' : HasLaw (fun ω ↦ U *ᵥ f ω)
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin (N_T - 1)) (Fin (N_T - 1)) ℂ)) P := by
    simpa only [add_zero] using haff
  have hpos : 0 < N_T - 1 := Nat.sub_pos_of_lt hNT
  have hvec := hasLaw_norm_sq_properComplexGaussian_vec hpos haff'
  have hnorm_eq : ∀ z : Fin N_T → ℂ,
      ‖WithLp.toLp 2 (U *ᵥ z)‖ ^ 2 = ‖tzfProj v (WithLp.toLp 2 (star z))‖ ^ 2 := by
    intro z
    let x : EuclideanSpace ℂ (Fin N_T) := WithLp.toLp 2 (star z)
    let px : Sᗮ := ⟨tzfProj v x, tzfProj_mem_orthogonal_span v x⟩
    have hparseval : ∑ j : Fin (N_T - 1), ‖inner ℂ (b j) px‖ ^ 2 = ‖px‖ ^ 2 :=
      b.sum_sq_norm_inner_right px
    have hpx_norm : ‖px‖ ^ 2 = ‖tzfProj v x‖ ^ 2 := rfl
    rw [← hpx_norm, ← hparseval, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he_ortho : inner ℂ v (e j) = 0 :=
      (Submodule.mem_orthogonal S (e j)).mp (b j).property v
        (Submodule.subset_span (Set.mem_singleton v))
    have hinner_proj : inner ℂ (b j) px = inner ℂ (e j) x := by
      change inner ℂ (e j) (tzfProj v x) = inner ℂ (e j) x
      rw [← inner_tzfProj_symm, tzfProj_eq_self_of_ortho he_ortho]
    rw [hinner_proj]
    have hstar : inner ℂ (e j) x = star ((U *ᵥ z) j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, U, Matrix.of_apply, x,
        star_sum, star_mul']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact mul_comm _ _
    rw [hstar, norm_star]
  have hfn : (fun ω ↦ ‖WithLp.toLp 2 (U *ᵥ f ω)‖ ^ 2) =
      fun ω ↦ ‖tzfProj v (WithLp.toLp 2 (star (f ω)))‖ ^ 2 := by
    funext ω; exact hnorm_eq (f ω)
  rwa [hfn] at hvec

/-- Direct matrix-level TZF relay-to-far-user channel power gain distribution: if $\mathbf{f}_{2,i}
\sim \mathcal{CN}(0, I_{N_T})$ with $N_T > 1$ and effective self-interference channel
$\mathbf{v} = \mathbf{H}_{RR}^\dagger \mathbf{h}_R \ne 0$, then the TZF effective gain
$|\mathbf{f}_{2,i}^T \mathbf{w}_{t,i}^{\mathrm{ZF}}|^2$ follows $\mathrm{Gamma}(N_T - 1, 1)$. -/
theorem hasLaw_tzf_far_gain_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_R N_T : ℕ} (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (hv : effectiveSIChannel H_RR h_R ≠ 0) {f : Ω → Fin N_T → ℂ}
    (hf : HasLaw f
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P) :
    HasLaw
      (fun ω ↦ ‖f ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 (f ω))).ofLp‖ ^ 2)
      (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) P := by
  have hlaw := hasLaw_norm_sq_tzfProj_properComplexGaussian hNT hv hf
  have heq :
      (fun ω ↦ ‖f ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 (f ω))).ofLp‖ ^ 2) =
        fun ω ↦ ‖tzfProj (effectiveSIChannel H_RR h_R) (WithLp.toLp 2 (star (f ω)))‖ ^ 2 := by
    funext ω
    have hdot :
        f ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 (f ω))).ofLp =
          inner ℂ (WithLp.toLp 2 (star (f ω)))
            (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 (f ω))) :=
      dotProduct_eq_inner_star (WithLp.toLp 2 (f ω)) _
    rw [hdot, tzfBeamformerOfMatrix_def, norm_inner_tzfBeamformer_sq]
  rwa [heq]

/-! ### Section 4: Erlang/Gamma and Exponential CDF and Survival Bridges -/

/-- For any measure on $\mathbb{R}$ with zero point masses, `Iio x` and `Iic x` have equal real
measure. -/
private theorem measureReal_Iio_eq_Iic (μ : Measure ℝ) [NullSingletonClass μ] (x : ℝ) :
    μ.real (Set.Iio x) = μ.real (Set.Iic x) := by
  have h : μ (Set.Iic x) = μ (Set.Iio x) := by
    rw [← Set.Iio_union_right,
      measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl x)) (measurableSet_singleton x),
      measure_singleton, add_zero]
  rw [Measure.real, Measure.real, h]

/-- Upper tail (survival probability) of $\mathrm{Gamma}(n, 1)$ for $n \in \mathbb{N}_{>0}$ in terms
of the upper incomplete gamma function $\Gamma(n, x) / \Gamma(n)$. -/
theorem measureReal_Ioi_gammaMeasure_nat {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (gammaMeasure (n : ℝ) 1).real (Set.Ioi x) =
      (1 / Real.Gamma (n : ℝ)) * Real.upperIncompleteGamma (n : ℝ) x := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [measureReal_Ioi_gammaMeasure hn' zero_lt_one x, one_mul,
    ← Real.regularizedUpperGamma_eq_one_sub hn' x, Real.regularizedUpperGamma_of_pos_left hn' x,
    div_eq_inv_mul, ← one_div]

/-- Closed lower tail (CDF) of $\mathrm{Gamma}(n, 1)$ for $n \in \mathbb{N}_{>0}$ in terms of the
upper incomplete gamma function $1 - \Gamma(n, x) / \Gamma(n)$. -/
theorem measureReal_Iic_gammaMeasure_nat {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (gammaMeasure (n : ℝ) 1).real (Set.Iic x) =
      1 - (1 / Real.Gamma (n : ℝ)) * Real.upperIncompleteGamma (n : ℝ) x := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [measureReal_Iic_gammaMeasure hn' zero_lt_one x, one_mul]
  have hadd := Real.regularizedGamma_add_regularizedUpperGamma hn' x
  rw [Real.regularizedUpperGamma_of_pos_left hn' x, div_eq_inv_mul, ← one_div] at hadd
  linarith

/-- Strict lower tail of $\mathrm{Gamma}(n, 1)$ for $n \in \mathbb{N}_{>0}$ in terms of the upper
incomplete gamma function $1 - \Gamma(n, x) / \Gamma(n)$. -/
theorem measureReal_Iio_gammaMeasure_nat {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (gammaMeasure (n : ℝ) 1).real (Set.Iio x) =
      1 - (1 / Real.Gamma (n : ℝ)) * Real.upperIncompleteGamma (n : ℝ) x := by
  rw [measureReal_Iio_eq_Iic, measureReal_Iic_gammaMeasure_nat hn x]

/-- Strict lower tail of the Erlang distribution $\mathrm{Gamma}(n, 1)$ for $n \in \mathbb{N}_{>0}$
and $x \ge 0$ in finite Poisson sum form $1 - e^{-x} \sum_{k=0}^{n-1} x^k / k!$. -/
theorem measureReal_Iio_gammaMeasure_nat_sum {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    (gammaMeasure (n : ℝ) 1).real (Set.Iio x) =
      1 - Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [measureReal_Iio_gammaMeasure_nat hn x, one_div, ← div_eq_inv_mul,
    ← Real.regularizedUpperGamma_of_pos_left hn' x,
    Real.regularizedUpperGamma_natCast (Nat.ne_of_gt hn) hx]

/-- Closed lower tail of the Erlang distribution $\mathrm{Gamma}(n, 1)$ for $n \in \mathbb{N}_{>0}$
and $x \ge 0$ in finite Poisson sum form $1 - e^{-x} \sum_{k=0}^{n-1} x^k / k!$. -/
theorem measureReal_Iic_gammaMeasure_nat_sum {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    (gammaMeasure (n : ℝ) 1).real (Set.Iic x) =
      1 - Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) := by
  rw [← measureReal_Iio_eq_Iic, measureReal_Iio_gammaMeasure_nat_sum hn hx]

/-- Upper tail (survival probability) of $\mathrm{Exp}(r)$ for $r > 0$ and $x \ge 0$:
$\mathbb{P}(X > x) = e^{-r x}$. -/
theorem measureReal_Ioi_expMeasure_eq {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Set.Ioi x) = Real.exp (-(r * x)) := by
  rw [measureReal_Ioi_expMeasure hr x, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Closed lower tail (CDF) of $\mathrm{Exp}(r)$ for $r > 0$ and $x \ge 0$:
$\mathbb{P}(X \le x) = 1 - e^{-r x}$. -/
theorem measureReal_Iic_expMeasure_eq {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Set.Iic x) = 1 - Real.exp (-(r * x)) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hcompl := probReal_compl_eq_one_sub (μ := expMeasure r) (s := Set.Iic x) measurableSet_Iic
  rw [Set.compl_Iic, measureReal_Ioi_expMeasure_eq hr hx] at hcompl
  linarith

/-- Strict lower tail of $\mathrm{Exp}(r)$ for $r > 0$ and $x \ge 0$:
$\mathbb{P}(X < x) = 1 - e^{-r x}$. -/
theorem measureReal_Iio_expMeasure_eq {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Set.Iio x) = 1 - Real.exp (-(r * x)) := by
  rw [measureReal_Iio_eq_Iic, measureReal_Iic_expMeasure_eq hr hx]

/-! ### Section 5: Almost-Sure Non-Vanishing and Coupled Random-Beamformer Laws -/

/-- The TZF projection operator `(v, x) ↦ tzfProj v x` is Borel measurable on the product space. -/
private theorem measurable_tzfProj {N_T : ℕ} :
    Measurable (fun p : EuclideanSpace ℂ (Fin N_T) × EuclideanSpace ℂ (Fin N_T) ↦
      tzfProj p.1 p.2) := by
  simp_rw [tzfProj_def]
  have hinner : Measurable
      (fun p : EuclideanSpace ℂ (Fin N_T) × EuclideanSpace ℂ (Fin N_T) ↦ inner ℂ p.1 p.2) :=
    continuous_inner.measurable
  have hnorm : Measurable
      (fun p : EuclideanSpace ℂ (Fin N_T) × EuclideanSpace ℂ (Fin N_T) ↦ (‖p.1‖ : ℂ) ^ 2) :=
    ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).pow 2).measurable
  exact measurable_snd.sub ((hinner.div hnorm).smul measurable_fst)

/-- The coupled matrix TZF beamformer `(h_R, f₂) ↦ tzfBeamformerOfMatrix H_RR h_R f₂` is
measurable. -/
private theorem measurable_tzfBeamformerOfMatrix {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) :
    Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
      tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)) := by
  have heff : Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
      effectiveSIChannel H_RR (WithLp.toLp 2 p.1)) := by
    simp_rw [effectiveSIChannel_def]
    have hmul : Measurable (fun z : Fin N_R → ℂ ↦ H_RRᴴ *ᵥ z) := by
      refine Measurable.of_eval fun j ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_pi_apply i)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin N_T ↦ ℂ)).measurable.comp
      (hmul.comp measurable_fst)
  have hstar : Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
      (WithLp.toLp 2 (star p.2) : EuclideanSpace ℂ (Fin N_T))) := by
    have hcont : Continuous (fun z : Fin N_T → ℂ ↦ star z) :=
      continuous_pi fun i ↦ continuous_star.comp (continuous_apply i)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin N_T ↦ ℂ)).comp
      (hcont.comp continuous_snd)).measurable
  have hproj : Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
      tzfProj (effectiveSIChannel H_RR (WithLp.toLp 2 p.1)) (WithLp.toLp 2 (star p.2))) :=
    measurable_tzfProj.comp (heff.prodMk hstar)
  have hcoeff : Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
      ((‖tzfProj (effectiveSIChannel H_RR (WithLp.toLp 2 p.1))
        (WithLp.toLp 2 (star p.2))‖ : ℂ)⁻¹)) :=
    (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hproj)).inv
  have heq : (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
        tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)) =
      fun p ↦ ((‖tzfProj (effectiveSIChannel H_RR (WithLp.toLp 2 p.1))
          (WithLp.toLp 2 (star p.2))‖ : ℂ)⁻¹) •
        tzfProj (effectiveSIChannel H_RR (WithLp.toLp 2 p.1)) (WithLp.toLp 2 (star p.2)) := by
    funext p
    simp only [tzfBeamformerOfMatrix_def, tzfBeamformer_def]
  rw [heq]
  exact hcoeff.smul hproj

/-- The squared magnitude of the complex dot product `(f, w) ↦ ‖f ⬝ᵥ w‖^2` is measurable. -/
private theorem measurable_norm_sq_dotProduct {N_T : ℕ} :
    Measurable (fun p : (Fin N_T → ℂ) × EuclideanSpace ℂ (Fin N_T) ↦
      ‖p.1 ⬝ᵥ p.2.ofLp‖ ^ 2) := by
  have hdot : Measurable
      (fun p : (Fin N_T → ℂ) × EuclideanSpace ℂ (Fin N_T) ↦ p.1 ⬝ᵥ p.2.ofLp) := by
    simp_rw [dotProduct]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact ((measurable_pi_apply i).comp measurable_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin N_T ↦ ℂ) i).measurable.comp measurable_snd)
  exact (continuous_norm.measurable.comp hdot).pow_const 2

/-- For $N_T > 1$, nonzero effective self-interference vector $\mathbf{v} \ne 0$, and
$\mathbf{f} \sim \mathcal{CN}(0, I_{N_T})$, the TZF projection $\mathbf{B} \mathbf{f}^*$ is
almost surely nonzero. -/
theorem ae_tzfProj_ne_zero_of_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N_T : ℕ} (hNT : 1 < N_T) {v : EuclideanSpace ℂ (Fin N_T)} (hv : v ≠ 0)
    {f : Ω → Fin N_T → ℂ}
    (hf : HasLaw f
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P) :
    ∀ᵐ ω ∂P, tzfProj v (WithLp.toLp 2 (star (f ω))) ≠ 0 := by
  have hlaw := hasLaw_norm_sq_tzfProj_properComplexGaussian hNT hv hf
  have hpos : ∀ᵐ ω ∂P, 0 < ‖tzfProj v (WithLp.toLp 2 (star (f ω)))‖ ^ 2 := by
    rw [← ae_map_iff hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq]
    exact ae_pos_gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1
  filter_upwards [hpos] with ω hω hzero
  simp [hzero] at hω

/-- For $N_T > 1$, nonzero effective self-interference vector $\mathbf{v} \ne 0$, and
$\mathbf{f} \sim \mathcal{CN}(0, I_{N_T})$, the TZF beamformer $\mathbf{w}_t^{\mathrm{ZF}}$
almost surely has unit norm. -/
theorem ae_norm_tzfBeamformer_eq_one_of_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N_T : ℕ} (hNT : 1 < N_T) {v : EuclideanSpace ℂ (Fin N_T)} (hv : v ≠ 0)
    {f : Ω → Fin N_T → ℂ}
    (hf : HasLaw f
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P) :
    ∀ᵐ ω ∂P, ‖tzfBeamformer v (WithLp.toLp 2 (star (f ω)))‖ = 1 := by
  filter_upwards [ae_tzfProj_ne_zero_of_properComplexGaussian hNT hv hf] with ω hω
  exact norm_tzfBeamformer hω

/-- For a nonzero residual self-interference matrix $\mathbf{H}_{RR} \ne 0$ and
$\mathbf{h}_R \sim \mathcal{CN}(0, I_{N_R})$, the effective self-interference channel
$\mathbf{H}_{RR}^\dagger \mathbf{h}_R$ is almost surely nonzero. -/
theorem ae_effectiveSIChannel_ne_zero_of_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N_R N_T : ℕ} (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (hH : H_RR ≠ 0)
    {h_R : Ω → Fin N_R → ℂ}
    (hh : HasLaw h_R
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P) :
    ∀ᵐ ω ∂P, effectiveSIChannel H_RR (WithLp.toLp 2 (h_R ω)) ≠ 0 := by
  have hij : ∃ i₀ j₀, H_RR i₀ j₀ ≠ 0 := by
    by_contra! h
    exact hH (Matrix.ext h)
  obtain ⟨i₀, j₀, hij₀⟩ := hij
  let u : Fin N_R → ℂ := fun i ↦ star (H_RR i j₀)
  let L : Matrix (Fin 1) (Fin N_R) ℂ := Matrix.of fun (_ : Fin 1) i ↦ u i
  let c : ℝ := ∑ i : Fin N_R, ‖H_RR i j₀‖ ^ 2
  have hc : 0 < c := by
    have hle : ‖H_RR i₀ j₀‖ ^ 2 ≤ c :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖H_RR i j₀‖) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hij₀)) hle
  have haff := hh.affine_properComplexGaussianMeasure Matrix.PosSemidef.one L 0
  have hmean : L *ᵥ (0 : Fin N_R → ℂ) + (0 : Fin 1 → ℂ) = 0 := by simp
  have hcov : L * (1 : Matrix (Fin N_R) (Fin N_R) ℂ) * Lᴴ =
      (c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b
    fin_cases a; fin_cases b
    rw [Matrix.mul_one]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, L, Matrix.of_apply, u, star_star, c, Complex.ofReal_sum,
      Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mul_comm _ (H_RR i j₀) ▸ Complex.mul_conj' (H_RR i j₀)
  rw [hmean, hcov] at haff
  have hmod := haff.norm_sq_sub_eval_properComplexGaussianMeasure
    (posSemidef_ofReal_smul_one hc.le) 0
  have hmap :
      (expMeasure 1).map
          (fun x : ℝ ↦ (((c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re * x) =
        expMeasure (1 / c) := by
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
    exact expMeasure_map_const_mul hc
  rw [hmap] at hmod
  have heq : (fun ω ↦ ‖(L *ᵥ h_R ω + (0 : Fin 1 → ℂ)) 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2) =
      fun ω ↦ ‖(effectiveSIChannel H_RR (WithLp.toLp 2 (h_R ω))).ofLp j₀‖ ^ 2 := by
    funext ω
    rw [effectiveSIChannel_def]
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, sub_zero, Matrix.mulVec,
      dotProduct, L, Matrix.of_apply, u, Matrix.conjTranspose_apply]
  rw [heq] at hmod
  have hpos : ∀ᵐ ω ∂P,
      0 < ‖(effectiveSIChannel H_RR (WithLp.toLp 2 (h_R ω))).ofLp j₀‖ ^ 2 := by
    rw [← ae_map_iff hmod.aemeasurable measurableSet_Ioi, hmod.map_eq]
    exact ae_pos_expMeasure (1 / c)
  filter_upwards [hpos] with ω hω hzero
  simp [hzero] at hω

/-- Joint distribution with an almost-surely unit random beamformer: if $Z \sim \mu_Z$ and
$\mathbf{f} \sim \mathcal{CN}(0, q_r I_{N_T})$ ($q_r > 0$) are independent and jointly independent
of an almost-surely unit-norm beamformer $\mathbf{w}$, then
$(Z, |\mathbf{f}^T \mathbf{w}|^2) \sim \mu_Z \otimes \mathrm{Exp}(1 / q_r)$. -/
theorem hasLaw_prod_dotProduct_random_unit_properComplexGaussian {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {N_T : ℕ} {q_r : ℝ} (hq : 0 < q_r) {μZ : Measure β} [IsProbabilityMeasure μZ]
    {Z : Ω → β} (hZ : HasLaw Z μZ P) {f : Ω → Fin N_T → ℂ}
    (hf : HasLaw f
      (properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ))) P)
    {w : Ω → EuclideanSpace ℂ (Fin N_T)} (hw_meas : AEMeasurable w P)
    (hw_unit : ∀ᵐ ω ∂P, ‖w ω‖ = 1) (hind_Zf : IndepFun Z f P)
    (hind_Zfw : IndepFun (fun ω ↦ (Z ω, f ω)) w P) :
    HasLaw (fun ω ↦ (Z ω, ‖f ω ⬝ᵥ (w ω).ofLp‖ ^ 2)) (μZ.prod (expMeasure (1 / q_r))) P := by
  let μf : Measure (Fin N_T → ℂ) :=
    properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ))
  let μW : Measure (EuclideanSpace ℂ (Fin N_T)) := P.map w
  have : IsProbabilityMeasure μf := isProbabilityMeasure_properComplexGaussianMeasure _ _
  have : IsProbabilityMeasure μW :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hw_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure (μZ.prod μf) := Measure.prod.instIsProbabilityMeasure _ _
  let Φ : (β × (Fin N_T → ℂ)) × EuclideanSpace ℂ (Fin N_T) → β × ℝ := fun p ↦
    (p.1.1, ‖p.1.2 ⬝ᵥ p.2.ofLp‖ ^ 2)
  have hΦ_meas : Measurable Φ :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_norm_sq_dotProduct.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let T : Ω → (β × (Fin N_T → ℂ)) × EuclideanSpace ℂ (Fin N_T) := fun ω ↦ ((Z ω, f ω), w ω)
  have hT_aem : AEMeasurable T P := (hZ.aemeasurable.prodMk hf.aemeasurable).prodMk hw_meas
  refine ⟨hΦ_meas.comp_aemeasurable hT_aem, ?_⟩
  have hZf_map : P.map (fun ω ↦ (Z ω, f ω)) = μZ.prod μf := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hf.aemeasurable).mp hind_Zf,
      hZ.map_eq, hf.map_eq]
  have hT_map : P.map T = (μZ.prod μf).prod μW := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      (hZ.aemeasurable.prodMk hf.aemeasurable) hw_meas).mp hind_Zfw, hZf_map]
  have hcomp_map :
      P.map (fun ω ↦ (Z ω, ‖f ω ⬝ᵥ (w ω).ofLp‖ ^ 2)) = ((μZ.prod μf).prod μW).map Φ := by
    change P.map (Φ ∘ T) = ((μZ.prod μf).prod μW).map Φ
    rw [← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hT_aem, hT_map]
  rw [hcomp_map]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hΦ_meas hs, Measure.prod_apply_symm (hΦ_meas hs)]
  have hW_unit : ∀ᵐ u ∂μW, ‖u‖ = 1 := by
    rw [ae_map_iff hw_meas (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
    exact hw_unit
  have hslice : (fun u : EuclideanSpace ℂ (Fin N_T) ↦
        (μZ.prod μf) ((fun p ↦ (p, u)) ⁻¹' (Φ ⁻¹' s))) =ᵐ[μW]
      fun _ ↦ (μZ.prod (expMeasure (1 / q_r))) s := by
    filter_upwards [hW_unit] with u hu
    have hgu_meas : Measurable (fun v : Fin N_T → ℂ ↦ ‖v ⬝ᵥ u.ofLp‖ ^ 2) :=
      measurable_norm_sq_dotProduct.comp (measurable_id.prodMk measurable_const)
    have hgu_law : HasLaw (fun v : Fin N_T → ℂ ↦ ‖v ⬝ᵥ u.ofLp‖ ^ 2) (expMeasure (1 / q_r)) μf :=
      hasLaw_norm_sq_dotProduct_unit_properComplexGaussian hq u hu
        ⟨aemeasurable_id, Measure.map_id⟩
    have hpre : (fun p : β × (Fin N_T → ℂ) ↦ (p, u)) ⁻¹' (Φ ⁻¹' s) =
        (Prod.map (id : β → β) (fun v : Fin N_T → ℂ ↦ ‖v ⬝ᵥ u.ofLp‖ ^ 2)) ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply (measurable_id.prodMap hgu_meas) hs,
      ← Measure.map_prod_map μZ μf measurable_id hgu_meas, Measure.map_id, hgu_law.map_eq]
  rw [lintegral_congr_ae hslice, lintegral_const, measure_univ, mul_one]

/-- Almost-sure unit norm of the coupled matrix TZF beamformer: for $N_T > 1$, $\mathbf{H}_{RR}
\ne 0$, and independent $\mathbf{h}_R \sim \mathcal{CN}(0, I_{N_R})$,
$\mathbf{f}_2 \sim \mathcal{CN}(0, I_{N_T})$, we have
$\|\mathbf{w}_t^{\mathrm{ZF}}(\mathbf{H}_{RR}, \mathbf{h}_R, \mathbf{f}_2)\| = 1$ almost surely. -/
theorem ae_norm_tzfBeamformerOfMatrix_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_R N_T : ℕ} (hNT : 1 < N_T) (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (hH : H_RR ≠ 0)
    {h_R : Ω → Fin N_R → ℂ}
    (hh : HasLaw h_R
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P)
    {f₂ : Ω → Fin N_T → ℂ}
    (hf₂ : HasLaw f₂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hind_hf : IndepFun h_R f₂ P) :
    ∀ᵐ ω ∂P,
      ‖tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))‖ = 1 := by
  let μh : Measure (Fin N_R → ℂ) :=
    properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)
  let μf : Measure (Fin N_T → ℂ) :=
    properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)
  have hσh : SigmaFinite (P.map h_R) := by rw [hh.map_eq]; infer_instance
  have hσf : SigmaFinite (P.map f₂) := by rw [hf₂.map_eq]; infer_instance
  have hprod : P.map (fun ω ↦ (h_R ω, f₂ ω)) = μh.prod μf := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map' hh.aemeasurable hf₂.aemeasurable hσh hσf).mp
      hind_hf, hh.map_eq, hf₂.map_eq]
  let g : (Fin N_R → ℂ) × (Fin N_T → ℂ) → ℝ := fun p ↦
    ‖tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖
  have hg_meas : Measurable g :=
    continuous_norm.measurable.comp (measurable_tzfBeamformerOfMatrix H_RR)
  have hS_meas : MeasurableSet {p : (Fin N_R → ℂ) × (Fin N_T → ℂ) | g p = 1} :=
    measurableSet_eq_fun hg_meas measurable_const
  have hae_prod : ∀ᵐ p ∂(μh.prod μf), g p = 1 := by
    rw [ae_iff, show {a : (Fin N_R → ℂ) × (Fin N_T → ℂ) | ¬g a = 1} =
      {p : (Fin N_R → ℂ) × (Fin N_T → ℂ) | g p = 1}ᶜ from rfl,
      Measure.prod_apply hS_meas.compl]
    have hae_hr : ∀ᵐ hr ∂μh, effectiveSIChannel H_RR (WithLp.toLp 2 hr) ≠ 0 :=
      ae_effectiveSIChannel_ne_zero_of_properComplexGaussian H_RR hH
        ⟨aemeasurable_id, Measure.map_id⟩
    have hzero : (fun hr ↦ μf (Prod.mk hr ⁻¹' {p | g p = 1}ᶜ)) =ᵐ[μh] fun _ ↦ 0 := by
      filter_upwards [hae_hr] with hr hhr
      have hae_f : ∀ᵐ f ∂μf,
          ‖tzfBeamformer (effectiveSIChannel H_RR (WithLp.toLp 2 hr))
            (WithLp.toLp 2 (star f))‖ = 1 :=
        ae_norm_tzfBeamformer_eq_one_of_properComplexGaussian hNT hhr
          ⟨aemeasurable_id, Measure.map_id⟩
      have hset : Prod.mk hr ⁻¹' {p | g p = 1}ᶜ =
          {f | ¬ ‖tzfBeamformer (effectiveSIChannel H_RR (WithLp.toLp 2 hr))
            (WithLp.toLp 2 (star f))‖ = 1} := by
        ext f
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, g,
          tzfBeamformerOfMatrix_def]
      rw [hset, ← ae_iff]
      exact hae_f
    rw [lintegral_congr_ae hzero, lintegral_zero]
  have hae_map : ∀ᵐ p ∂(P.map (fun ω ↦ (h_R ω, f₂ ω))), g p = 1 := by
    rwa [hprod]
  rw [ae_map_iff (hh.aemeasurable.prodMk hf₂.aemeasurable) hS_meas] at hae_map
  exact hae_map

/-- Coupled joint law of $(\mathbf{h}_R, X, |\mathbf{f}_2^T \mathbf{w}_t^{\mathrm{ZF}}|^2)$
with the actual matrix TZF beamformer $\mathbf{w}_t^{\mathrm{ZF}}(\mathbf{H}_{RR}, \mathbf{h}_R,
\mathbf{f}_2)$: for $N_T > 1$, $\mathbf{H}_{RR} \ne 0$, and mutually independent
$\mathbf{h}_R \sim \mathcal{CN}(0, I_{N_R})$, $X \sim \mu_X$, and
$\mathbf{f}_2 \sim \mathcal{CN}(0, I_{N_T})$, the triple has product law
$\mathcal{CN}(0, I_{N_R}) \otimes (\mu_X \otimes \mathrm{Gamma}(N_T - 1, 1))$. -/
theorem hasLaw_coupled_tzf_far_gain {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {N_R N_T : ℕ} (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (hH : H_RR ≠ 0) {μX : Measure β}
    [IsProbabilityMeasure μX] {X : Ω → β} (hX : HasLaw X μX P) {h_R : Ω → Fin N_R → ℂ}
    (hh : HasLaw h_R
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P)
    {f₂ : Ω → Fin N_T → ℂ}
    (hf₂ : HasLaw f₂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hind_hXf : IndepFun h_R (fun ω ↦ (X ω, f₂ ω)) P) (hind_Xf : IndepFun X f₂ P) :
    HasLaw
      (fun ω ↦ (h_R ω, (X ω,
        ‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
          (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2)))
      ((properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)).prod
        (μX.prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1))) P := by
  let μh : Measure (Fin N_R → ℂ) :=
    properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)
  let μf : Measure (Fin N_T → ℂ) :=
    properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)
  let μG : Measure ℝ := gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1
  let gain : (Fin N_R → ℂ) × (Fin N_T → ℂ) → ℝ := fun p ↦
    ‖p.2 ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)).ofLp‖ ^ 2
  have hgain_meas : Measurable gain :=
    measurable_norm_sq_dotProduct.comp
      (measurable_snd.prodMk (measurable_tzfBeamformerOfMatrix H_RR))
  let Φ : (Fin N_R → ℂ) × (β × (Fin N_T → ℂ)) → (Fin N_R → ℂ) × (β × ℝ) := fun q ↦
    (q.1, (q.2.1, gain (q.1, q.2.2)))
  have hΦ_meas : Measurable Φ :=
    measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (hgain_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  let T : Ω → (Fin N_R → ℂ) × (β × (Fin N_T → ℂ)) := fun ω ↦ (h_R ω, (X ω, f₂ ω))
  have hT_aem : AEMeasurable T P :=
    hh.aemeasurable.prodMk (hX.aemeasurable.prodMk hf₂.aemeasurable)
  refine ⟨hΦ_meas.comp_aemeasurable hT_aem, ?_⟩
  have hXf_map : P.map (fun ω ↦ (X ω, f₂ ω)) = μX.prod μf := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hf₂.aemeasurable).mp hind_Xf,
      hX.map_eq, hf₂.map_eq]
  have hT_map : P.map T = μh.prod (μX.prod μf) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hh.aemeasurable
      (hX.aemeasurable.prodMk hf₂.aemeasurable)).mp hind_hXf, hh.map_eq, hXf_map]
  have hcomp_map :
      P.map (fun ω ↦ (h_R ω, (X ω,
        ‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
          (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2))) =
        (μh.prod (μX.prod μf)).map Φ := by
    change P.map (Φ ∘ T) = (μh.prod (μX.prod μf)).map Φ
    rw [← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hT_aem, hT_map]
  rw [hcomp_map]
  have : IsProbabilityMeasure μG :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hNT)) zero_lt_one
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hΦ_meas hs, Measure.prod_apply (hΦ_meas hs), Measure.prod_apply hs]
  refine lintegral_congr_ae ?_
  have hae_hr : ∀ᵐ hr ∂μh, effectiveSIChannel H_RR (WithLp.toLp 2 hr) ≠ 0 :=
    ae_effectiveSIChannel_ne_zero_of_properComplexGaussian H_RR hH
      ⟨aemeasurable_id, Measure.map_id⟩
  filter_upwards [hae_hr] with hr hhr
  have hphi_meas : Measurable (fun f : Fin N_T → ℂ ↦ gain (hr, f)) :=
    hgain_meas.comp (measurable_const.prodMk measurable_id)
  have hphi_law : HasLaw (fun f : Fin N_T → ℂ ↦ gain (hr, f)) μG μf :=
    hasLaw_tzf_far_gain_properComplexGaussian hNT H_RR (WithLp.toLp 2 hr) hhr
      ⟨aemeasurable_id, Measure.map_id⟩
  have hpre : Prod.mk hr ⁻¹' (Φ ⁻¹' s) =
      (Prod.map (id : β → β) (fun f : Fin N_T → ℂ ↦ gain (hr, f))) ⁻¹' (Prod.mk hr ⁻¹' s) := rfl
  rw [hpre, ← Measure.map_apply (measurable_id.prodMap hphi_meas)
    (hs.preimage measurable_prodMk_left),
    ← Measure.map_prod_map μX μf measurable_id hphi_meas, Measure.map_id, hphi_law.map_eq]

end Papers.arxiv_1708_03919
