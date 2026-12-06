module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. K. Panchal, Pravinkumar V. Dole, "Linear
   Canonical Transform On Boehmian Space", arXiv:1710.04864, https://arxiv.org/abs/1710.04864.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_1710_04864.BoehmianLCT

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Chirp-Covariant Derivatives, Convergence Preservation, and LCT Identities

Formalizes Boehmian differentiation (Sections 3–4, lines 118–125 and 172) of Panchal and Dole,
*"Linear Canonical Transform On Boehmian Space"* (`arXiv:1710.04864v1`):
- `covDeriv`, `smoothDeltaCovDeriv`, `covDeriv_lctConvFun_{left,right}`: chirp-covariant
  derivative $\mathcal{D}_A f(t) = f'(t) + i \frac{a}{b} t f(t)$ and $*^A$ commutation.
- `covDeltaDeriv`, `boehmianCovDeriv`, `boehmianCovDeriv_isCapDeltaConvergent` (Lemma 3.1),
  `boehmianCovDeriv_isDeltaConvergent`: Boehmian differentiation and convergence preservation.
- `lctBoehmianCont_covDeriv`, `lctBoehmianCont_covDeriv_two` (Theorem 3.3(d)),
  `lctFun_deriv_schwartz`, `lctFun_iteratedDeriv_two_schwartz`: operational LCT formulas.

Errata: for $a \neq 0$, ordinary derivatives fail quotient compatibility and Lemma 3.1;
$\mathcal{D}_A$ (plus delta re-indexing for $\Delta$-convergence) restores both and Theorem 3.3(d)
with $(iu/b)^2$, whereas ordinary Schwartz $\varphi''$ has extra $+ia/b$, $2au/b^2$, $-a^2/b^2$
terms.
-/

public section

noncomputable section

namespace Papers.arxiv_1710_04864

open MeasureTheory Complex Filter Set Topology ContinuousLinearMap HarmonicAnalysis
open scoped Real ENNReal FourierTransform Convolution Matrix.SpecialLinearGroup

/-! ### Chirp-covariant derivative and chirp conjugation -/

/-- Chirp-covariant derivative $\mathcal{D}_A f(t) = f'(t) + i \frac{a}{b} t f(t)$ associated with
$A \in \mathrm{SL}(2, \mathbb{R})$. -/
def covDeriv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv f t + (I * ((paramA A / paramB A : ℝ) : ℂ) * (t : ℂ)) * f t

theorem covDeriv_def (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : ℝ → ℂ) :
    covDeriv A f = fun t ↦ deriv f t + (I * ((paramA A / paramB A : ℝ) : ℂ) * (t : ℂ)) * f t :=
  by rfl

theorem covDeriv_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : ℝ → ℂ) (t : ℝ) :
    covDeriv A f t = deriv f t + (I * ((paramA A / paramB A : ℝ) : ℂ) * (t : ℂ)) * f t := by rfl

@[simp]
theorem covDeriv_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : covDeriv A 0 = 0 := by
  ext t; simp [covDeriv_apply]

/-- Additivity of `covDeriv` at a point of differentiability. -/
theorem covDeriv_add {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {f g : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    covDeriv A (f + g) t = covDeriv A f t + covDeriv A g t := by
  simp only [covDeriv_apply, Pi.add_apply, deriv_add hf hg]; ring

/-- Complex linearity of `covDeriv` under scalar multiplication at a point of differentiability. -/
theorem covDeriv_smul {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (c : ℂ) {f : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) : covDeriv A (c • f) t = c * covDeriv A f t := by
  rw [covDeriv_apply, covDeriv_apply]
  simp only [Pi.smul_apply, smul_eq_mul, deriv_const_smul c hf]; ring

/-- When $a = 0$, the covariant derivative reduces to the ordinary derivative. -/
theorem covDeriv_of_paramA_eq_zero_one {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (ha : paramA A = 0) (f : ℝ → ℂ) : covDeriv A f = deriv f := by
  ext t
  rw [covDeriv_apply, ha, zero_div, Complex.ofReal_zero, mul_zero, zero_mul, zero_mul, add_zero]

/-- When $a = 0$, iterated covariant derivatives coincide with iterated ordinary derivatives. -/
theorem covDeriv_of_paramA_eq_zero {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (ha : paramA A = 0) (k : ℕ) (f : ℝ → ℂ) : (covDeriv A)^[k] f = deriv^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      covDeriv_of_paramA_eq_zero_one ha, ih]

private theorem contDiff_lctChirp (α : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (lctChirp α) := by
  rw [show lctChirp α = fun t : ℝ ↦ Complex.exp ((I / 2) * (α : ℂ) * (t : ℂ) ^ 2) from
    funext (lctChirp_def α)]
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2))

/-- Derivative of the quadratic chirp $s \mapsto e^{\frac{i \alpha}{2} s^2}$. -/
theorem hasDerivAt_lctChirp (α t : ℝ) :
    HasDerivAt (lctChirp α) (I * (α : ℂ) * (t : ℂ) * lctChirp α t) t := by
  rw [show lctChirp α = fun s : ℝ ↦ Complex.exp ((I / 2) * (α : ℂ) * (s : ℂ) ^ 2) from
    funext (lctChirp_def α)]
  have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ) ^ 1 * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).pow 2
  convert (hsq.const_mul ((I / 2) * (α : ℂ))).cexp using 1; ring

/-- Product rule for differentiating the chirped function $s \mapsto e^{\frac{ia}{2b} s^2} f(s)$. -/
theorem hasDerivAt_lctChirp_mul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) {f : ℝ → ℂ} {f' : ℂ}
    {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ lctChirp (paramA A / paramB A) s * f s)
      (lctChirp (paramA A / paramB A) t *
        (f' + (I * ((paramA A / paramB A : ℝ) : ℂ) * (t : ℂ)) * f t)) t := by
  convert (hasDerivAt_lctChirp (paramA A / paramB A) t).mul hf using 1; ring

/-- Chirp conjugation formula:
$\frac{d}{dt}(e^{\frac{ia}{2b} t^2} f(t)) = e^{\frac{ia}{2b} t^2} \mathcal{D}_A f(t)$. -/
theorem deriv_lctChirp_mul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) {f : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    deriv (fun s ↦ lctChirp (paramA A / paramB A) s * f s) t =
      lctChirp (paramA A / paramB A) t * covDeriv A f t := by
  rw [(hasDerivAt_lctChirp_mul A hf.hasDerivAt).deriv]; rfl

/-- Expressing $\mathcal{D}_A f(t)$ as chirp conjugation of the ordinary derivative. -/
theorem covDeriv_eq_chirp_deriv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) {f : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    covDeriv A f t = lctChirp (-(paramA A / paramB A)) t *
      deriv (fun s ↦ lctChirp (paramA A / paramB A) s * f s) t := by
  rw [deriv_lctChirp_mul A hf, ← mul_assoc, lctChirp_neg_mul, one_mul]

/-- The covariant derivative preserves compact support. -/
theorem hasCompactSupport_covDeriv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) {φ : ℝ → ℂ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (covDeriv A φ) := by
  rw [covDeriv_def]; exact hφ.deriv.add hφ.mul_left

/-- Iterated covariant derivatives preserve compact support. -/
theorem hasCompactSupport_iterate_covDeriv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℕ)
    {φ : ℝ → ℂ} (hφ : HasCompactSupport φ) : HasCompactSupport ((covDeriv A)^[k] φ) := by
  induction k generalizing φ with
  | zero => exact hφ
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (hasCompactSupport_covDeriv A hφ)

/-- The covariant derivative preserves smoothness (`ContDiff ℝ ⊤`). -/
theorem contDiff_covDeriv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) (covDeriv A φ) := by
  rw [covDeriv_def]
  exact (contDiff_infty_iff_deriv.mp hφ).2.add
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul hφ)

/-- Iterated covariant derivatives preserve smoothness (`ContDiff ℝ ⊤`). -/
theorem contDiff_iterate_covDeriv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℕ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) ((covDeriv A)^[k] φ) := by
  induction k generalizing φ with
  | zero => exact hφ
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (contDiff_covDeriv A hφ)

/-- Iterated chirp conjugation formula: for smooth `f`,
$\frac{d^k}{dt^k}(e^{\frac{ia}{2b} t^2} f(t)) = e^{\frac{ia}{2b} t^2} \mathcal{D}_A^k f(t)$. -/
theorem iteratedDeriv_lctChirp_mul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℕ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    iteratedDeriv k (fun s ↦ lctChirp (paramA A / paramB A) s * f s) t =
      lctChirp (paramA A / paramB A) t * ((covDeriv A)^[k] f t) := by
  induction k generalizing f t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun s ↦ lctChirp (paramA A / paramB A) s * f s) =
      fun s ↦ lctChirp (paramA A / paramB A) s * covDeriv A f s from
        funext fun s ↦ deriv_lctChirp_mul A (hf.differentiable (by simp) s),
      ih (contDiff_covDeriv A hf) t, Function.iterate_succ_apply]

/-! ### Smooth compactly supported delta derivatives and convolution commutation -/

/-- The $n$-th smooth bump delta representative `smoothDeltaMap A n` has compact support. -/
theorem smoothDeltaMap_hasCompactSupport (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    HasCompactSupport (fun t ↦ smoothDeltaMap A n t) :=
  (smoothDeltaMap A n).hasCompactSupport

/-- The $k$-th covariant derivative $\mathcal{D}_A^k \delta_n$ in $L^{1,2}(\mathbb{R})$. -/
def smoothDeltaCovDeriv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k n : ℕ) : L12 :=
  let φ : ℝ → ℂ := (covDeriv A)^[k] (fun t ↦ smoothDeltaMap A n t)
  have hs := hasCompactSupport_iterate_covDeriv A k (smoothDeltaMap_hasCompactSupport A n)
  have hc := (contDiff_iterate_covDeriv A k (smoothDeltaMap_contDiff A n)).continuous
  L12.ofFun φ (hc.integrable_of_hasCompactSupport hs) (hc.memLp_of_hasCompactSupport hs)

theorem coeFn_smoothDeltaCovDeriv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k n : ℕ) :
    (smoothDeltaCovDeriv A k n : ℝ → ℂ) =ᵐ[volume]
      (covDeriv A)^[k] (fun t ↦ smoothDeltaMap A n t) := L12.coeFn_ofFun _ _ _

theorem smoothDeltaCovDeriv_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    smoothDeltaCovDeriv A 0 n = smoothDeltaSeq A n :=
  L12.ext_ae ((coeFn_smoothDeltaCovDeriv A 0 n).trans (coeFn_smoothDeltaSeq A n).symm)

/-- Chirp convolution preserves compact support. -/
theorem hasCompactSupport_lctConvFun (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {φ ψ : ℝ → ℂ} (hφ_supp : HasCompactSupport φ) (hψ_supp : HasCompactSupport ψ) :
    HasCompactSupport (lctConvFun A φ ψ) := by
  rw [show lctConvFun A φ ψ = fun t ↦ lctChirp (-(paramA A / paramB A)) t *
      (((fun x ↦ lctChirp (paramA A / paramB A) x * φ x) ⋆[mul ℂ ℂ, volume]
        (fun x ↦ lctChirp (paramA A / paramB A) x * ψ x)) t) from
      funext (lctConvFun_eq_chirp_convolution A φ ψ)]
  exact (hφ_supp.mul_left.convolution (mul ℂ ℂ) hψ_supp.mul_left).mul_left

/-- Chirp convolution of a $C_c^\infty$ function with a smooth function is smooth. -/
theorem contDiff_lctConvFun (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {φ ψ : ℝ → ℂ} (hφ_supp : HasCompactSupport φ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ) : ContDiff ℝ (⊤ : ℕ∞) (lctConvFun A φ ψ) := by
  let α := paramA A / paramB A
  let cφ := fun x ↦ lctChirp α x * φ x
  let cψ := fun x ↦ lctChirp α x * ψ x
  have hc : (cφ ⋆[mul ℂ ℂ, volume] cψ) = (cφ ⋆[mul ℝ ℂ, volume] cψ) := by
    ext t; simp [convolution_def]
  rw [show lctConvFun A φ ψ = fun t ↦ lctChirp (-α) t * (cφ ⋆[mul ℝ ℂ, volume] cψ) t from
    funext fun t ↦ by rw [← hc]; exact lctConvFun_eq_chirp_convolution A φ ψ t]
  exact (contDiff_lctChirp (-α)).mul
    (hφ_supp.mul_left.contDiff_convolution_left (mul ℝ ℂ) ((contDiff_lctChirp α).mul hφ_diff)
      ((contDiff_lctChirp α).mul hψ_diff).continuous.locallyIntegrable)

/-- Commutation of `covDeriv` with the left factor of $*^A$ on $C_c^\infty$ functions. -/
theorem covDeriv_lctConvFun_left (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {φ ψ : ℝ → ℂ} (hφ_supp : HasCompactSupport φ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    covDeriv A (lctConvFun A φ ψ) = lctConvFun A (covDeriv A φ) ψ := by
  let α := paramA A / paramB A
  let cφ := fun x ↦ lctChirp α x * φ x
  let cψ := fun x ↦ lctChirp α x * ψ x
  have hc : (cφ ⋆[mul ℂ ℂ, volume] cψ) = (cφ ⋆[mul ℝ ℂ, volume] cψ) := by
    ext t; simp [convolution_def]
  have hconv_diff := contDiff_lctConvFun A hφ_supp hφ_diff hψ_diff
  ext t
  have hder : HasDerivAt (cφ ⋆[mul ℝ ℂ, volume] cψ) ((deriv cφ ⋆[mul ℝ ℂ, volume] cψ) t) t :=
    hφ_supp.mul_left.hasDerivAt_convolution_left (mul ℝ ℂ)
      (((contDiff_lctChirp α).mul hφ_diff).of_le (by simp))
      ((contDiff_lctChirp α).mul hψ_diff).continuous.locallyIntegrable t
  refine mul_left_cancel₀ (lctChirp_ne_zero α t) ?_
  rw [← deriv_lctChirp_mul A (hconv_diff.differentiable (by simp) t),
    show (fun s ↦ lctChirp α s * lctConvFun A φ ψ s) = cφ ⋆[mul ℝ ℂ, volume] cψ from
      funext fun s ↦ by rw [← hc]; exact chirp_mul_lctConvFun A φ ψ s,
    hder.deriv, show deriv cφ = fun s ↦ lctChirp α s * covDeriv A φ s from
      funext fun s ↦ deriv_lctChirp_mul A (hφ_diff.differentiable (by simp) s),
    show ((fun s ↦ lctChirp α s * covDeriv A φ s) ⋆[mul ℝ ℂ, volume] cψ) t =
      ((fun s ↦ lctChirp α s * covDeriv A φ s) ⋆[mul ℂ ℂ, volume] cψ) t from by
        simp [convolution_def]]
  exact (chirp_mul_lctConvFun A (covDeriv A φ) ψ t).symm

/-- Commutation of `covDeriv` with the right factor of chirp convolution. -/
theorem covDeriv_lctConvFun_right (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {φ ψ : ℝ → ℂ} (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ_supp : HasCompactSupport ψ)
    (hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    covDeriv A (lctConvFun A φ ψ) = lctConvFun A φ (covDeriv A ψ) := by
  rw [lctConvFun_comm, covDeriv_lctConvFun_left A hψ_supp hψ_diff hφ_diff, lctConvFun_comm]

/-- Iterated commutation of `covDeriv` with the left factor of chirp convolution. -/
theorem iterate_covDeriv_lctConvFun_left (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℕ)
    {φ ψ : ℝ → ℂ} (hφ_supp : HasCompactSupport φ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    (covDeriv A)^[k] (lctConvFun A φ ψ) = lctConvFun A ((covDeriv A)^[k] φ) ψ := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      covDeriv_lctConvFun_left A hφ_supp hφ_diff hψ_diff]
    exact ih (hasCompactSupport_covDeriv A hφ_supp) (contDiff_covDeriv A hφ_diff)

/-- Iterated commutation of `covDeriv` with the right factor of chirp convolution. -/
theorem iterate_covDeriv_lctConvFun_right (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℕ)
    {φ ψ : ℝ → ℂ} (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ_supp : HasCompactSupport ψ)
    (hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    (covDeriv A)^[k] (lctConvFun A φ ψ) = lctConvFun A φ ((covDeriv A)^[k] ψ) := by
  rw [lctConvFun_comm, iterate_covDeriv_lctConvFun_left A k hψ_supp hψ_diff hφ_diff,
    lctConvFun_comm]

/-! ### Boehmian covariant derivative and convergence preservation -/

private theorem coeFn_lctConv_ae (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) {f g : L12}
    {φ ψ : ℝ → ℂ} (hf : (f : ℝ → ℂ) =ᵐ[volume] φ) (hg : (g : ℝ → ℂ) =ᵐ[volume] ψ) :
    (L12.lctConv A f g : ℝ → ℂ) =ᵐ[volume] lctConvFun A φ ψ := by
  rw [← lctConvFun_congr_ae A hf hg]; exact L12.coeFn_lctConv A f g

private theorem smoothDeltaCovDeriv_compat (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hb : paramB A ≠ 0) (k m n : ℕ) :
    (⟨smoothDeltaSeq A n⟩ : L12With A hb) • (⟨smoothDeltaCovDeriv A k m⟩ : L12With A hb) =
      (⟨smoothDeltaSeq A m⟩ : L12With A hb) • (⟨smoothDeltaCovDeriv A k n⟩ : L12With A hb) := by
  apply L12With.ext; apply L12.ext_ae
  have hpair : ∀ i j : ℕ, (L12.lctConv A (smoothDeltaSeq A i) (smoothDeltaCovDeriv A k j) :
      ℝ → ℂ) =ᵐ[volume]
      (covDeriv A)^[k] (lctConvFun A (smoothDeltaMap A i) (smoothDeltaMap A j)) :=
    fun i j ↦ (coeFn_lctConv_ae A (coeFn_smoothDeltaSeq A i)
      (coeFn_smoothDeltaCovDeriv A k j)).trans (.of_forall fun t ↦ by
        rw [iterate_covDeriv_lctConvFun_right A k (smoothDeltaMap_contDiff A i)
          (smoothDeltaMap_hasCompactSupport A j) (smoothDeltaMap_contDiff A j)])
  refine (hpair n m).trans ?_
  rw [lctConvFun_comm A (smoothDeltaMap A n) (smoothDeltaMap A m)]; exact (hpair m n).symm

private def covDeltaDerivPair (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (k : ℕ) : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb) where
  num n := ⟨smoothDeltaCovDeriv A k n⟩
  den n := ⟨smoothDeltaSeq A n⟩
  den_mem := mem_deltaSeqSetWith_iff.mpr (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A))
  compat := smoothDeltaCovDeriv_compat A hb k

/-- The $k$-th covariant derivative of the Dirac delta Boehmian
$\delta_A^{(k)} = [\mathcal{D}_A^k \delta_n / \delta_n] \in \mathcal{B}_{\mathcal{L}^{1,2}}$. -/
def covDeltaDeriv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) (k : ℕ) :
    BoehmianL12 A hb := Boehmian.mk (covDeltaDerivPair A hb k)

/-- The $k$-th covariant derivative $\mathcal{D}_A^k F = F *^A \delta_A^{(k)}$ of $F$. -/
def boehmianCovDeriv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) (k : ℕ)
    (F : BoehmianL12 A hb) : BoehmianL12 A hb := F * covDeltaDeriv A hb k

theorem boehmianCovDeriv_def (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (k : ℕ) (F : BoehmianL12 A hb) :
    boehmianCovDeriv A hb k F = F * covDeltaDeriv A hb k := by rfl

/-- Zero-order covariant differentiation is the identity on $\mathcal{B}_{\mathcal{L}^{1,2}}$. -/
theorem boehmianCovDeriv_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (F : BoehmianL12 A hb) : boehmianCovDeriv A hb 0 F = F := by
  induction F using Boehmian.ind with
  | h p =>
    rw [boehmianCovDeriv_def, covDeltaDeriv, Boehmian.mk_mul_mk]
    apply Boehmian.sound; intro m n; dsimp only [covDeltaDerivPair]
    simp only [smul_eq_mul, smoothDeltaCovDeriv_zero]
    rw [← mul_assoc, show p.den n * p.num m = p.den m * p.num n from p.compat m n,
      mul_right_comm]

/-- Additive composition law for covariant delta derivatives:
$\delta_A^{(j+k)} = \delta_A^{(j)} *^A \delta_A^{(k)}$. -/
theorem covDeltaDeriv_add_nat (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (j k : ℕ) : covDeltaDeriv A hb (j + k) = covDeltaDeriv A hb j * covDeltaDeriv A hb k := by
  rw [covDeltaDeriv, covDeltaDeriv, covDeltaDeriv, Boehmian.mk_mul_mk]
  apply Boehmian.sound; intro m n; apply L12With.ext; apply L12.ext_ae
  let fₙ : ℝ → ℂ := lctConvFun A (smoothDeltaMap A n) (smoothDeltaMap A n)
  have hdiff_nn := contDiff_lctConvFun A (smoothDeltaMap_hasCompactSupport A n)
    (smoothDeltaMap_contDiff A n) (smoothDeltaMap_contDiff A n)
  have hsupp_nn := hasCompactSupport_lctConvFun A (smoothDeltaMap_hasCompactSupport A n)
    (smoothDeltaMap_hasCompactSupport A n)
  have hLHS : (L12.lctConv A (L12.lctConv A (smoothDeltaSeq A n) (smoothDeltaSeq A n))
      (smoothDeltaCovDeriv A (j + k) m) : ℝ → ℂ) =ᵐ[volume]
      (covDeriv A)^[j + k] (lctConvFun A fₙ (smoothDeltaMap A m)) :=
    (coeFn_lctConv_ae A (coeFn_lctConv_ae A (coeFn_smoothDeltaSeq A n) (coeFn_smoothDeltaSeq A n))
      (coeFn_smoothDeltaCovDeriv A (j + k) m)).trans (.of_forall fun t ↦ by
        rw [iterate_covDeriv_lctConvFun_right A (j + k) hdiff_nn
          (smoothDeltaMap_hasCompactSupport A m) (smoothDeltaMap_contDiff A m)])
  have hjk : (L12.lctConv A (smoothDeltaCovDeriv A j n) (smoothDeltaCovDeriv A k n) : ℝ → ℂ) =ᵐ[
      volume] (covDeriv A)^[j + k] fₙ :=
    (coeFn_lctConv_ae A (coeFn_smoothDeltaCovDeriv A j n)
      (coeFn_smoothDeltaCovDeriv A k n)).trans (.of_forall fun s ↦ by
        rw [← iterate_covDeriv_lctConvFun_left A j (smoothDeltaMap_hasCompactSupport A n)
            (smoothDeltaMap_contDiff A n)
            (contDiff_iterate_covDeriv A k (smoothDeltaMap_contDiff A n)),
          ← iterate_covDeriv_lctConvFun_right A k (smoothDeltaMap_contDiff A n)
            (smoothDeltaMap_hasCompactSupport A n) (smoothDeltaMap_contDiff A n),
          ← Function.iterate_add_apply (covDeriv A) j k])
  have hRHS : (L12.lctConv A (smoothDeltaSeq A m)
      (L12.lctConv A (smoothDeltaCovDeriv A j n) (smoothDeltaCovDeriv A k n)) : ℝ → ℂ) =ᵐ[
      volume] (covDeriv A)^[j + k] (lctConvFun A fₙ (smoothDeltaMap A m)) :=
    (coeFn_lctConv_ae A (coeFn_smoothDeltaSeq A m) hjk).trans (.of_forall fun t ↦ by
      rw [← iterate_covDeriv_lctConvFun_right A (j + k) (smoothDeltaMap_contDiff A m)
        hsupp_nn hdiff_nn, lctConvFun_comm A (smoothDeltaMap A m)])
  exact hLHS.trans hRHS.symm

/-- Composition law $\mathcal{D}_A^{j+k} F = \mathcal{D}_A^j (\mathcal{D}_A^k F)$. -/
theorem boehmianCovDeriv_add_nat (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (j k : ℕ) (F : BoehmianL12 A hb) :
    boehmianCovDeriv A hb (j + k) F = boehmianCovDeriv A hb j (boehmianCovDeriv A hb k F) := by
  rw [boehmianCovDeriv_def, covDeltaDeriv_add_nat, boehmianCovDeriv_def, boehmianCovDeriv_def,
    mul_comm (covDeltaDeriv A hb j), ← mul_assoc]

/-- Additivity of covariant differentiation on $\mathcal{B}_{\mathcal{L}^{1,2}}$. -/
theorem boehmianCovDeriv_add (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (k : ℕ) (F G : BoehmianL12 A hb) :
    boehmianCovDeriv A hb k (F + G) = boehmianCovDeriv A hb k F + boehmianCovDeriv A hb k G := by
  rw [boehmianCovDeriv_def, boehmianCovDeriv_def, boehmianCovDeriv_def,
    NonUnitalNonAssocSemiring.right_distrib]

private theorem boehmianL12_smul_mul {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (c : ℂ) (F G : BoehmianL12 A hb) : (c • F) * G = c • (F * G) := by
  induction F using Boehmian.ind with
  | h p => induction G using Boehmian.ind with
    | h q =>
      simp only [Boehmian.scalar_smul_mk, Boehmian.mk_mul_mk]
      apply Boehmian.sound; intro m n; apply L12With.ext
      simp only [smul_eq_mul, L12With.toL12_mul, L12With.toL12_smul,
        L12.lctConv_smul_left, L12.lctConv_smul_right]
      exact congrArg (c • ·) (congrArg L12With.toL12 (Boehmian.mulPair_compat p q m n))

/-- Complex homogeneity of covariant differentiation on $\mathcal{B}_{\mathcal{L}^{1,2}}$. -/
theorem boehmianCovDeriv_smul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (k : ℕ) (c : ℂ) (F : BoehmianL12 A hb) :
    boehmianCovDeriv A hb k (c • F) = c • boehmianCovDeriv A hb k F :=
  boehmianL12_smul_mul c F (covDeltaDeriv A hb k)

/-- Covariant differentiation is $\mathbb{C}$-linear on $\mathcal{B}_{\mathcal{L}^{1,2}}$. -/
theorem boehmianCovDeriv_isLinear (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (k : ℕ) : IsLinearMap ℂ (boehmianCovDeriv A hb k) :=
  ⟨boehmianCovDeriv_add A hb k, boehmianCovDeriv_smul A hb k⟩

/-- Bundled $\mathbb{C}$-linear covariant differentiation operator. -/
def boehmianCovDerivLinearMap (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (k : ℕ) : BoehmianL12 A hb →ₗ[ℂ] BoehmianL12 A hb :=
  ⟨⟨boehmianCovDeriv A hb k, boehmianCovDeriv_add A hb k⟩, boehmianCovDeriv_smul A hb k⟩

@[simp] theorem boehmianCovDerivLinearMap_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hb : paramB A ≠ 0) (k : ℕ) (F : BoehmianL12 A hb) :
    boehmianCovDerivLinearMap A hb k F = boehmianCovDeriv A hb k F := by rfl

/-- Compatibility of `boehmianCovDeriv` with `embedL12` on $C_c^\infty$ representatives. -/
theorem boehmianCovDeriv_embed_cc_ae {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (k : ℕ) {φ : ℝ → ℂ} (hsupp : HasCompactSupport φ)
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) φ) {f g : L12}
    (hf : (f : ℝ → ℂ) =ᵐ[volume] φ) (hg : (g : ℝ → ℂ) =ᵐ[volume] (covDeriv A)^[k] φ) :
    boehmianCovDeriv A hb k (embedL12 A hb f) = embedL12 A hb g := by
  rw [boehmianCovDeriv_def, embedL12_apply, embedL12_apply, ← Boehmian.smul_eq_embed_mul,
    covDeltaDeriv, Boehmian.smul_mk,
    Boehmian.embed_eq_mk (L12With.ofL12 g) (covDeltaDerivPair A hb k).den_mem]
  apply Boehmian.sound; intro m n
  have hstep : (L12With.ofL12 f : L12With A hb) * ⟨smoothDeltaCovDeriv A k m⟩ =
      ⟨smoothDeltaSeq A m⟩ * L12With.ofL12 g := by
    apply L12With.ext; apply L12.ext_ae
    refine (coeFn_lctConv_ae A hf (coeFn_smoothDeltaCovDeriv A k m)).trans ?_
    refine .trans (.of_forall fun t ↦ ?_) (coeFn_lctConv_ae A (coeFn_smoothDeltaSeq A m) hg).symm
    rw [← iterate_covDeriv_lctConvFun_right A k hdiff (smoothDeltaMap_hasCompactSupport A m)
        (smoothDeltaMap_contDiff A m), lctConvFun_comm A (smoothDeltaMap A m),
      iterate_covDeriv_lctConvFun_left A k hsupp hdiff (smoothDeltaMap_contDiff A m)]
  change (⟨smoothDeltaSeq A n⟩ : L12With A hb) * (⟨f⟩ * ⟨smoothDeltaCovDeriv A k m⟩) =
    ⟨smoothDeltaSeq A m⟩ * (⟨smoothDeltaSeq A n⟩ * ⟨g⟩)
  rw [hstep, mul_left_comm]

/-- Compatibility of Boehmian covariant differentiation with the canonical embedding on
$C_c^\infty$ test functions. -/
theorem boehmianCovDeriv_embed_cc {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (k : ℕ) {φ : ℝ → ℂ} (hsupp : HasCompactSupport φ)
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) φ) :
    boehmianCovDeriv A hb k (embedL12 A hb (L12.ofFun φ
        (hdiff.continuous.integrable_of_hasCompactSupport hsupp)
        (hdiff.continuous.memLp_of_hasCompactSupport hsupp))) =
      embedL12 A hb (L12.ofFun ((covDeriv A)^[k] φ)
        ((contDiff_iterate_covDeriv A k hdiff).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_iterate_covDeriv A k hsupp))
        ((contDiff_iterate_covDeriv A k hdiff).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_iterate_covDeriv A k hsupp))) :=
  boehmianCovDeriv_embed_cc_ae hb k hsupp hdiff (L12.coeFn_ofFun _ _ _) (L12.coeFn_ofFun _ _ _)

/-- Re-indexing a delta sequence along an unbounded map $r : \mathbb{N} \to \mathbb{N}$ preserves
membership in $\bigtriangledown$. -/
theorem IsDeltaSeq.comp_tendsto {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {δ : ℕ → L12}
    (hδ : IsDeltaSeq A δ) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    IsDeltaSeq A (fun n ↦ δ (r n)) where
  continuous_compact n := hδ.continuous_compact (r n)
  integral_chirp_eq_one n := hδ.integral_chirp_eq_one (r n)
  l1_bounded := by obtain ⟨M, hM⟩ := hδ.l1_bounded; exact ⟨M, fun n ↦ hM (r n)⟩
  tail_tendsto_zero ε hε := (hδ.tail_tendsto_zero ε hε).comp hr

private theorem exists_reindexing_tendsto_mul_zero {x : ℕ → L12} (hx : Tendsto x atTop (𝓝 0))
    (C : ℕ → ℝ) (hC : ∀ j : ℕ, 0 ≤ C j) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ Tendsto (fun n ↦ C (r n) * ‖x n‖) atTop (𝓝 0) := by
  classical
  have hx_norm : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hx
  have hm_ex : ∀ j : ℕ, ∃ m : ℕ, ∀ n ≥ m, ‖x n‖ < (1 / ((j : ℝ) + 1)) / (C j + 1) := fun j ↦ by
    have hCj : 0 < C j + 1 := by linarith [hC j]
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hx_norm ((1 / ((j : ℝ) + 1)) / (C j + 1)) (by positivity))
    exact ⟨m, fun n hn ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hm n hn⟩
  let m₀ : ℕ → ℕ := fun j ↦ Classical.choose (hm_ex j)
  let N : ℕ → ℕ := Nat.rec 0 fun j prev ↦ max (prev + 1) (m₀ (j + 1))
  have hN_strictMono : StrictMono N := strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let r : ℕ → ℕ := Nat.rec 0 fun n prev ↦ if N (prev + 1) ≤ n + 1 then prev + 1 else prev
  have hr_le : ∀ n : ℕ, N (r n) ≤ n := fun n ↦ by
    induction n with
    | zero => simp [r, N]
    | succ n ih => dsimp only [r]; split_ifs with h; exacts [h, ih.trans (Nat.le_succ n)]
  have hr_lt : ∀ n : ℕ, n < N (r n + 1) := fun n ↦ by
    induction n with
    | zero => exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    | succ n ih =>
      dsimp only [r]; split_ifs with h
      · exact (Nat.succ_le_of_lt ih).trans_lt (hN_strictMono (Nat.lt_succ_self (r n + 1)))
      · exact not_le.mp h
  have hr_tendsto : Tendsto r atTop atTop := tendsto_atTop_atTop.mpr fun J ↦
    ⟨N J, fun n hn ↦ Nat.le_of_not_lt fun hlt ↦
      (hr_lt n).not_ge ((hN_strictMono.monotone hlt).trans hn)⟩
  have hcast : Tendsto (fun n : ℕ ↦ Nat.cast (R := ℝ) (r n) + 1) atTop atTop := by
    simpa only [Function.comp_def] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hr_tendsto).atTop_add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (Nat.cast (R := ℝ) (r n) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  refine ⟨r, hr_tendsto, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun n ↦ mul_nonneg (hC (r n)) (norm_nonneg _))
    (eventually_atTop.mpr ⟨N 1, fun n hn ↦ ?_⟩)⟩
  have hr1 : 1 ≤ r n := Nat.le_of_not_lt fun hlt ↦ by
    have hbad := hr_lt n; rw [Nat.lt_one_iff.mp hlt] at hbad; exact hbad.not_ge hn
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr1)
  have hm_le : m₀ (r n) ≤ n := by rw [hj]; exact (le_max_right _ _).trans (hj ▸ hr_le n)
  have hCj_pos : 0 < C (r n) + 1 := by linarith [hC (r n)]
  calc
    C (r n) * ‖x n‖ ≤ C (r n) * ((1 / (Nat.cast (R := ℝ) (r n) + 1)) / (C (r n) + 1)) :=
      mul_le_mul_of_nonneg_left (Classical.choose_spec (hm_ex (r n)) n hm_le).le (hC (r n))
    _ = (C (r n) / (C (r n) + 1)) * (1 / (Nat.cast (R := ℝ) (r n) + 1)) := by ring
    _ ≤ 1 * (1 / (Nat.cast (R := ℝ) (r n) + 1)) :=
      mul_le_mul_of_nonneg_right ((div_le_one hCj_pos).mpr (by linarith)) (by positivity)
    _ = 1 / (Nat.cast (R := ℝ) (r n) + 1) := one_mul _

private theorem action_mul_covDeltaDeriv {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} {k : ℕ} {φ : L12With A hb} {F : BoehmianL12 A hb} {x : L12With A hb}
    (j : ℕ) (hx : φ • F = Boehmian.embed x) :
    (φ * ⟨smoothDeltaSeq A j⟩) • (F * covDeltaDeriv A hb k) =
      Boehmian.embed (x * ⟨smoothDeltaCovDeriv A k j⟩) := by
  have hden : (⟨smoothDeltaSeq A j⟩ : L12With A hb) • covDeltaDeriv A hb k =
      Boehmian.embed ⟨smoothDeltaCovDeriv A k j⟩ :=
    Boehmian.den_smul_mk (covDeltaDerivPair A hb k) j
  rw [Boehmian.smul_eq_embed_mul, Boehmian.embed_mul, Boehmian.embed_mul, ← hx, ← hden,
    Boehmian.smul_eq_embed_mul, Boehmian.smul_eq_embed_mul, mul_assoc (Boehmian.embed φ),
    mul_left_comm (Boehmian.embed ⟨smoothDeltaSeq A j⟩) F, ← mul_assoc (Boehmian.embed φ) F]

/-- Repaired Lemma 3.1: covariant Boehmian differentiation preserves $\Delta$-convergence. -/
theorem boehmianCovDeriv_isCapDeltaConvergent {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (k : ℕ) {F : ℕ → BoehmianL12 A hb} {L : BoehmianL12 A hb}
    (hconv : Boehmian.IsCapDeltaConvergent F L) :
    Boehmian.IsCapDeltaConvergent (fun n ↦ boehmianCovDeriv A hb k (F n))
      (boehmianCovDeriv A hb k L) := by
  rw [Boehmian.isCapDeltaConvergent_iff] at hconv ⊢
  rcases hconv with ⟨φ, hφ, x, hx, hx_lim⟩
  obtain ⟨r, hr_top, hmul_lim⟩ := exists_reindexing_tendsto_mul_zero
    (L12With.tendsto_iff.mp hx_lim) (fun j ↦ ‖(smoothDeltaCovDeriv A k j).toLpOne‖)
    fun _ ↦ norm_nonneg _
  let δr : ℕ → L12With A hb := fun n ↦ ⟨smoothDeltaSeq A (r n)⟩
  have hδ_r : δr ∈ deltaSeqSetWith A hb := mem_deltaSeqSetWith_iff.mpr
    ((mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A)).comp_tendsto hr_top)
  refine ⟨fun n ↦ φ n * δr n, IsDeltaFamily.mul_mem (G := L12With A hb) (ψ := δr) hφ hδ_r,
    fun n ↦ x n * ⟨smoothDeltaCovDeriv A k (r n)⟩, fun n ↦ ?_, ?_⟩
  · change (φ n * δr n) • (F n * covDeltaDeriv A hb k - L * covDeltaDeriv A hb k) = _
    rw [← sub_mul]; exact action_mul_covDeltaDeriv (r n) (hx n)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmul_lim
    rw [L12With.norm_eq, L12With.toL12_mul, L12.lctConv_comm]
    exact L12.norm_lctConv_le A (smoothDeltaCovDeriv A k (r n)) (x n).toL12

/-- Covariant Boehmian differentiation preserves $\delta$-convergence. -/
theorem boehmianCovDeriv_isDeltaConvergent {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (k : ℕ) {F : ℕ → BoehmianL12 A hb} {L : BoehmianL12 A hb}
    (hconv : Boehmian.IsDeltaConvergent F L) :
    Boehmian.IsDeltaConvergent (fun n ↦ boehmianCovDeriv A hb k (F n))
      (boehmianCovDeriv A hb k L) := by
  rw [Boehmian.isDeltaConvergent_iff] at hconv ⊢
  rcases hconv with ⟨φ, hφ, x, y, hx, hy, ht⟩
  let δ : ℕ → L12With A hb := fun j ↦ ⟨smoothDeltaSeq A j⟩
  let δ' : ℕ → L12With A hb := fun j ↦ ⟨smoothDeltaCovDeriv A k j⟩
  refine ⟨fun j ↦ φ j * δ j,
    IsDeltaFamily.mul_mem (G := L12With A hb) hφ (covDeltaDerivPair A hb k).den_mem,
    fun n j ↦ x n j * δ' j, fun j ↦ y j * δ' j,
    fun n j ↦ action_mul_covDeltaDeriv j (hx n j),
    fun j ↦ action_mul_covDeltaDeriv j (hy j), fun j ↦ ?_⟩
  simp_rw [mul_comm _ (δ' j)]
  exact ((L12With.continuous_mul_right (δ' j)).continuousAt.tendsto).comp (ht j)

/-! ### Operational LCT formulas for `covDeriv`, Theorem 3.3(d), and Schwartz derivatives -/

/-- General integration-by-parts identity for the LCT of a covariant derivative:
$\mathcal{L}_A[\mathcal{D}_A f](u) = \frac{i u}{b} \mathcal{L}_A[f](u)$ for $b \neq 0$. -/
theorem lctFun_covDeriv_of_integrable {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) {f : ℝ → ℂ} (hf_diff : Differentiable ℝ f)
    (hf_int : Integrable f volume) (hf'_int : Integrable (deriv f) volume)
    (htf_int : Integrable (fun t : ℝ ↦ (t : ℂ) * f t) volume) (u : ℝ) :
    lctFun A (covDeriv A f) u = (I * (u : ℂ) / (paramB A : ℂ)) * lctFun A f u := by
  let c : ℂ := -(I / (paramB A : ℂ)) * (u : ℂ)
  let w : ℝ → ℂ := fun t ↦ Complex.exp (c * (t : ℂ))
  let w' : ℝ → ℂ := fun t ↦ w t * c
  let v : ℝ → ℂ := fun t ↦ lctChirp (paramA A / paramB A) t * f t
  let v' : ℝ → ℂ := fun t ↦ lctChirp (paramA A / paramB A) t * covDeriv A f t
  have hw_norm : ∀ t : ℝ, ‖w t‖ = 1 := fun t ↦ by
    rw [show w t = Complex.exp (((-((u * t) / paramB A) : ℝ) : ℂ) * I) by
      dsimp only [w, c]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hcov : Integrable (covDeriv A f) volume :=
    (hf'_int.fun_add ((htf_int.const_mul (I * ((paramA A / paramB A : ℝ) : ℂ))).congr
      (.of_forall fun _ ↦ (mul_assoc _ _ _).symm))).congr
      (.of_forall fun t ↦ (covDeriv_apply A f t).symm)
  have hv_int : Integrable v volume := integrable_chirp_mul _ hf_int
  have hv'_int : Integrable v' volume := integrable_chirp_mul _ hcov
  have hw_cont : Continuous w :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hmv : ∀ {g : ℝ → ℂ}, Integrable g volume → Integrable (w * g) volume := fun {g} hg ↦
    hg.mono (hw_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun t ↦ by rw [Pi.mul_apply, norm_mul, hw_norm t, one_mul])
  have hw'v_int : Integrable (w' * v) volume :=
    (hv_int.norm.const_mul ‖c‖).mono'
      ((hw_cont.mul continuous_const).aestronglyMeasurable.mul hv_int.aestronglyMeasurable)
      (.of_forall fun t ↦ by rw [Pi.mul_apply, norm_mul, norm_mul, hw_norm t, one_mul, mul_comm])
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ ↦ by simpa only [w, w', mul_one, Complex.ofRealCLM_apply, Complex.ofReal_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp)
    (fun t _ ↦ by simpa only [v, v', covDeriv_apply] using
      hasDerivAt_lctChirp_mul A (hf_diff t).hasDerivAt)
    (hmv hv'_int) hw'v_int (hmv hv_int)
  rw [lctFun_eq_factored_integral hb (covDeriv A f) u, lctFun_eq_factored_integral hb f u]
  change MeasureTheory.lctNormConst (paramB A) * lctChirp (paramD A / paramB A) u *
      (∫ t : ℝ, w t * v' t) = (I * (u : ℂ) / (paramB A : ℂ)) *
    (MeasureTheory.lctNormConst (paramB A) * lctChirp (paramD A / paramB A) u *
      (∫ t : ℝ, w t * v t))
  rw [hibp, show (fun t ↦ w' t * v t) = fun t ↦ c * (w t * v t) from
    funext fun t ↦ by dsimp only [w']; ring, integral_const_mul]
  dsimp only [c]; ring

/-- Iterated operational formula for $C_c^\infty$ test functions:
$\mathcal{L}_A[\mathcal{D}_A^k \varphi](u) = (i u / b)^k \mathcal{L}_A[\varphi](u)$. -/
theorem lctFun_iterate_covDeriv {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (k : ℕ) {φ : ℝ → ℂ} (hsupp : HasCompactSupport φ) (hdiff : ContDiff ℝ (⊤ : ℕ∞) φ)
    (u : ℝ) :
    lctFun A ((covDeriv A)^[k] φ) u = (I * (u : ℂ) / (paramB A : ℂ)) ^ k * lctFun A φ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs := hasCompactSupport_iterate_covDeriv A k hsupp
    have hd := contDiff_iterate_covDeriv A k hdiff
    rw [lctFun_covDeriv_of_integrable hb (hd.differentiable (by simp))
      (hd.continuous.integrable_of_hasCompactSupport hs)
      ((contDiff_infty_iff_deriv.mp hd).2.continuous.integrable_of_hasCompactSupport hs.deriv)
      ((Complex.continuous_ofReal.mul hd.continuous).integrable_of_hasCompactSupport hs.mul_left) u,
      ih, pow_succ']
    ring

/-- Repaired Theorem 3.3(d): for every Boehmian $F \in \mathcal{B}_{\mathcal{L}^{1,2}}$ and
$k \in \mathbb{N}$, $\mathcal{L}_A^{\mathrm{cont}}[\mathcal{D}_A^k F](u) =
(i u / b)^k \mathcal{L}_A^{\mathrm{cont}}[F](u)$. -/
theorem lctBoehmianCont_covDeriv {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (k : ℕ) (F : BoehmianL12 A hb) (u : ℝ) :
    lctBoehmianCont A hb (boehmianCovDeriv A hb k F) u =
      (I * (u : ℂ) / (paramB A : ℂ)) ^ k * lctBoehmianCont A hb F u := by
  induction F using Boehmian.ind with
  | h p =>
    rw [boehmianCovDeriv_def, covDeltaDeriv, Boehmian.mk_mul_mk]
    let q : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb) :=
      ⟨fun n ↦ p.num n * (covDeltaDerivPair A hb k).num n,
       fun n ↦ p.den n * (covDeltaDerivPair A hb k).den n,
       IsDeltaFamily.mul_mem (G := L12With A hb) p.den_mem (covDeltaDerivPair A hb k).den_mem,
       Boehmian.mulPair_compat p (covDeltaDerivPair A hb k)⟩
    have hev : ∀ {δ : ℕ → L12}, IsDeltaSeq A δ →
        ∀ᶠ j in atTop, lctChi A u * lctFun A (δ j) u ≠ 0 := fun hδ ↦ by
      filter_upwards [Metric.tendsto_nhds.mp (tendsto_lctChi_mul_lctFun_deltaSeq hb hδ u)
        (1 / 2) (by norm_num)] with j hj h0
      rw [h0, dist_zero_left, norm_one] at hj; linarith
    obtain ⟨j, hp_ne, hd_ne⟩ := ((hev (mem_deltaSeqSetWith_iff.mp p.den_mem)).and
      (hev (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A)))).exists
    have hq_eq := lctChi_mul_lctFun_mul_lctBoehmianCont q j u
    have hden_q : lctFun A (q.den j).toL12 u =
        lctChi A u * lctFun A (p.den j).toL12 u * lctFun A (smoothDeltaSeq A j) u := by
      change lctFun A (L12.lctConv A (p.den j).toL12 (smoothDeltaSeq A j)) u = _
      rw [lctFun_congr_ae hb (L12.coeFn_lctConv A _ _) u,
        lctFun_lctConvFun hb (p.den j).toL12.integrable (smoothDeltaSeq A j).integrable u]
    have hcov_j : lctFun A (smoothDeltaCovDeriv A k j) u =
        (I * (u : ℂ) / (paramB A : ℂ)) ^ k * lctFun A (smoothDeltaSeq A j) u := by
      rw [lctFun_congr_ae hb (coeFn_smoothDeltaCovDeriv A k j) u,
        lctFun_iterate_covDeriv hb k (smoothDeltaMap_hasCompactSupport A j)
          (smoothDeltaMap_contDiff A j) u, lctFun_congr_ae hb (coeFn_smoothDeltaSeq A j).symm u]
    have hnum_q : lctFun A (q.num j).toL12 u =
        (I * (u : ℂ) / (paramB A : ℂ)) ^ k *
          (lctChi A u * lctFun A (smoothDeltaSeq A j) u) * lctFun A (p.num j).toL12 u := by
      change lctFun A (L12.lctConv A (p.num j).toL12 (smoothDeltaCovDeriv A k j)) u = _
      rw [lctFun_congr_ae hb (L12.coeFn_lctConv A _ _) u,
        lctFun_lctConvFun hb (p.num j).toL12.integrable (smoothDeltaCovDeriv A k j).integrable u,
        hcov_j]; ring
    rw [hden_q, hnum_q, ← lctChi_mul_lctFun_mul_lctBoehmianCont p j u] at hq_eq
    exact mul_left_cancel₀ (mul_ne_zero hp_ne hd_ne) (by linear_combination hq_eq)

/-- Repaired Theorem 3.3(d) specialized at second order ($k = 2$). -/
theorem lctBoehmianCont_covDeriv_two {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (F : BoehmianL12 A hb) (u : ℝ) :
    lctBoehmianCont A hb (boehmianCovDeriv A hb 2 F) u =
      (I * (u : ℂ) / (paramB A : ℂ)) ^ 2 * lctBoehmianCont A hb F u :=
  lctBoehmianCont_covDeriv hb 2 F u

private theorem integrable_deriv_schwartz (φ : SchwartzMap ℝ ℂ) :
    Integrable (deriv (φ : ℝ → ℂ)) volume :=
  (SchwartzMap.derivCLM ℂ ℂ φ).integrable.congr
    (.of_forall fun t ↦ SchwartzMap.derivCLM_apply ℂ φ t)

private theorem integrable_ofReal_mul_schwartz (φ : SchwartzMap ℝ ℂ) :
    Integrable (fun t : ℝ ↦ (t : ℂ) * φ t) volume := by
  have htg : Function.HasTemperateGrowth (fun t : ℝ ↦ (t : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth
  exact (SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ)) φ).integrable.congr
    (.of_forall fun t ↦ by simp [htg])

/-- Operational LCT formula for `covDeriv` on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem lctFun_covDeriv_schwartz {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (φ : SchwartzMap ℝ ℂ) (u : ℝ) :
    lctFun A (covDeriv A φ) u = (I * (u : ℂ) / (paramB A : ℂ)) * lctFun A φ u :=
  lctFun_covDeriv_of_integrable hb (fun _ ↦ φ.differentiableAt) φ.integrable
    (integrable_deriv_schwartz φ) (integrable_ofReal_mul_schwartz φ) u

/-- Exact LCT identity for the ordinary first derivative of a Schwartz function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem lctFun_deriv_schwartz {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (φ : SchwartzMap ℝ ℂ) (u : ℝ) :
    lctFun A (deriv (φ : ℝ → ℂ)) u =
      (I * (u : ℂ) / (paramB A : ℂ)) * lctFun A φ u -
        (I * (paramA A : ℂ) / (paramB A : ℂ)) * lctFun A (fun t : ℝ ↦ (t : ℂ) * φ t) u := by
  let c : ℂ := I * ((paramA A / paramB A : ℝ) : ℂ)
  have hcov : Integrable (covDeriv A φ) volume :=
    ((integrable_deriv_schwartz φ).fun_add ((integrable_ofReal_mul_schwartz φ).const_mul c)).congr
      (.of_forall fun t ↦ by simp only [covDeriv_apply, c]; ring)
  have hsplit : deriv (φ : ℝ → ℂ) = covDeriv A φ - c • (fun t : ℝ ↦ (t : ℂ) * φ t) := by
    ext t; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, covDeriv_apply, c]; ring
  rw [hsplit, lctFun_sub hcov ((integrable_ofReal_mul_schwartz φ).smul c), lctFun_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lctFun_covDeriv_schwartz hb φ u]
  dsimp only [c]; push_cast; ring

/-- Exact LCT identity for the ordinary second derivative of a Schwartz function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem lctFun_iteratedDeriv_two_schwartz {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (φ : SchwartzMap ℝ ℂ) (u : ℝ) :
    lctFun A (iteratedDeriv 2 (φ : ℝ → ℂ)) u =
      ((I * (u : ℂ) / (paramB A : ℂ)) ^ 2 + I * (paramA A : ℂ) / (paramB A : ℂ)) *
          lctFun A φ u +
        (2 * (paramA A : ℂ) * (u : ℂ) / (paramB A : ℂ) ^ 2) *
          lctFun A (fun t : ℝ ↦ (t : ℂ) * φ t) u -
        ((paramA A : ℂ) ^ 2 / (paramB A : ℂ) ^ 2) *
          lctFun A (fun t : ℝ ↦ (t : ℂ) ^ 2 * φ t) u := by
  have htg : Function.HasTemperateGrowth (fun t : ℝ ↦ (t : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth
  let φ₁ : SchwartzMap ℝ ℂ := SchwartzMap.derivCLM ℂ ℂ φ
  let tφ : SchwartzMap ℝ ℂ := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ)) φ
  have hφ₁ : (φ₁ : ℝ → ℂ) = deriv (φ : ℝ → ℂ) := funext fun t ↦ SchwartzMap.derivCLM_apply ℂ φ t
  have htφ : (tφ : ℝ → ℂ) = fun t : ℝ ↦ (t : ℂ) * φ t := funext fun t ↦ by simp [tφ, htg]
  have hsub : (fun t : ℝ ↦ (t : ℂ) * φ₁ t) = deriv (tφ : ℝ → ℂ) - (φ : ℝ → ℂ) := funext fun t ↦ by
    have hd := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul (φ.hasDerivAt t)).deriv
    rw [show (tφ : ℝ → ℂ) = ⇑Complex.ofRealCLM * ⇑φ from htφ] at *
    simp only [Pi.sub_apply, hφ₁, hd, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]; ring
  have ht2φ : (fun t : ℝ ↦ (t : ℂ) * tφ t) = fun t : ℝ ↦ (t : ℂ) ^ 2 * φ t :=
    funext fun t ↦ by rw [htφ]; ring
  rw [show iteratedDeriv 2 (φ : ℝ → ℂ) = deriv (φ₁ : ℝ → ℂ) by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hφ₁],
    lctFun_deriv_schwartz hb φ₁ u, hsub, lctFun_sub (integrable_deriv_schwartz tφ) φ.integrable,
    Pi.sub_apply, hφ₁, lctFun_deriv_schwartz hb tφ u, lctFun_deriv_schwartz hb φ u, ht2φ, htφ]
  have hb' : (paramB A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  field_simp [hb']
  linear_combination (paramA A : ℂ) * (u : ℂ) * lctFun A (fun t ↦ (t : ℂ) * φ t) u * (-2 * hI2) +
    (paramA A : ℂ) ^ 2 * lctFun A (fun t ↦ (t : ℂ) ^ 2 * φ t) u * hI2

end Papers.arxiv_1710_04864

end
