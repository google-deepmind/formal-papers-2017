module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Cankaya, Olcay Arslan, "On
   the Robustness and Asymptotic Properties for Maximum Likelihood Estimators of Parameters in
   Exponential Power and its Scale Mixture Form Distributions", arXiv:1707.05857 (v1),
   https://arxiv.org/abs/1707.05857. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_05857.AsymptoticGeneral

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.StrongLaw

/-!
# Singular Fisher Information Counterexample and Active Gaussian Witness

This module provides the singular Fisher information counterexample
`counterexample_chanda_zero_det_fisher` (`det(I(τ₀)) = 0 < ∞`) and the active non-vacuity witness
`exists_chandaRegular_gaussian_location_mle_witness` for Section 4 of `arXiv:1707.05857v1`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1707_05857
section CounterexampleAndWitness

/-- Smooth identifiable univariate cubic-mean Gaussian density family
`f(x; τ) = gaussianPDFReal (τ 0 ^ 3) 1 x` on `ℝ`, used to demonstrate that finiteness
`det(I(τ₀)) < ∞` without positive definiteness `0 < det(I(τ₀))` fails at `τ₀ = 0`. -/
noncomputable def cubicGaussianDensity (τ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) : ℝ :=
  gaussianPDFReal (τ 0 ^ 3) 1 x

/-- Unfolding lemma for `cubicGaussianDensity`. -/
theorem cubicGaussianDensity_def (τ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    cubicGaussianDensity τ x = gaussianPDFReal (τ 0 ^ 3) 1 x :=
  rfl

@[simp, grind =]
theorem cubicGaussianDensity_apply (τ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    cubicGaussianDensity τ x = gaussianPDFReal (τ 0 ^ 3) 1 x :=
  rfl

private lemma partialDeriv_comp_proj_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) :
    let G : EuclideanSpace ℝ (Fin 1) → ℝ := fun τ ↦ g (τ 0)
    (∀ τ, partialDeriv₁ G 0 τ = deriv g (τ 0)) ∧
    (∀ τ, partialDeriv₂ G 0 0 τ = deriv (deriv g) (τ 0)) ∧
    (∀ τ, partialDeriv₃ G 0 0 0 τ = deriv (deriv (deriv g)) (τ 0)) := by
  intro G
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hproj_basis : proj₀ (coordBasis 0) = 1 := by simp [proj₀]
  have hp₁ (τ : EuclideanSpace ℝ (Fin 1)) : partialDeriv₁ G 0 τ = deriv g (τ 0) := by
    have hg1 := (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := proj₀ τ)
    have hd : HasFDerivAt (fun τ' ↦ g (proj₀ τ')) ((deriv g (τ 0)) • proj₀) τ := by
      have hc := hg1.comp_hasFDerivAt τ proj₀.hasFDerivAt
      change HasFDerivAt (fun τ' ↦ g (proj₀ τ')) (deriv g (proj₀ τ) • proj₀) τ at hc
      exact hc
    change fderiv ℝ (fun τ' ↦ g (proj₀ τ')) τ (coordBasis 0) = deriv g (τ 0)
    rw [hd.fderiv, smul_apply, hproj_basis, smul_eq_mul, mul_one]
  have hg' : ContDiff ℝ 2 (deriv g) := hg.deriv' (n := 2)
  have hp₂ (τ : EuclideanSpace ℝ (Fin 1)) : partialDeriv₂ G 0 0 τ = deriv (deriv g) (τ 0) := by
    have heq : partialDeriv₁ G 0 = fun τ' ↦ deriv g (proj₀ τ') := funext hp₁
    rw [partialDeriv₂_apply, heq]
    have hg2 := (hg'.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := proj₀ τ)
    have hd : HasFDerivAt (fun τ' ↦ deriv g (proj₀ τ'))
        ((deriv (deriv g) (τ 0)) • proj₀) τ := by
      have hc := hg2.comp_hasFDerivAt τ proj₀.hasFDerivAt
      change HasFDerivAt (fun τ' ↦ deriv g (proj₀ τ')) (deriv (deriv g) (proj₀ τ) • proj₀) τ at hc
      exact hc
    rw [hd.fderiv, smul_apply, hproj_basis, smul_eq_mul, mul_one]
  have hg'' : ContDiff ℝ 1 (deriv (deriv g)) := hg'.deriv' (n := 1)
  have hp₃ (τ : EuclideanSpace ℝ (Fin 1)) :
      partialDeriv₃ G 0 0 0 τ = deriv (deriv (deriv g)) (τ 0) := by
    have heq : partialDeriv₂ G 0 0 = fun τ' ↦ deriv (deriv g) (proj₀ τ') := funext hp₂
    rw [partialDeriv₃_apply, heq]
    have hg3 := (hg''.differentiable one_ne_zero).differentiableAt.hasDerivAt (x := proj₀ τ)
    have hd : HasFDerivAt (fun τ' ↦ deriv (deriv g) (proj₀ τ'))
        ((deriv (deriv (deriv g)) (τ 0)) • proj₀) τ := by
      have hc := hg3.comp_hasFDerivAt τ proj₀.hasFDerivAt
      change HasFDerivAt (fun τ' ↦ deriv (deriv g) (proj₀ τ'))
        (deriv (deriv (deriv g)) (proj₀ τ) • proj₀) τ at hc
      exact hc
    rw [hd.fderiv, smul_apply, hproj_basis, smul_eq_mul, mul_one]
  exact ⟨hp₁, hp₂, hp₃⟩

private lemma log_gaussianPDFReal_one (m x : ℝ) :
    Real.log (gaussianPDFReal m 1 x) = -Real.log (√(2 * Real.pi)) - (x - m) ^ 2 / 2 := by
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

/-- Odd real cube root `y ↦ sign(y) * |y|^(1/3)` satisfying `(realCbrt y) ^ 3 = y`. -/
private noncomputable def realCbrt (y : ℝ) : ℝ :=
  if 0 ≤ y then y ^ (1 / 3 : ℝ) else -((-y) ^ (1 / 3 : ℝ))

private lemma measurable_realCbrt : Measurable realCbrt := by
  unfold realCbrt
  exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

private lemma continuous_realCbrt : Continuous realCbrt := by
  unfold realCbrt
  refine continuous_if_le continuous_const continuous_id
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))
    (Continuous.continuousOn (by fun_prop)) ?_
  intro x hx
  have hx0 : x = 0 := hx.symm
  subst hx0
  simp

private lemma realCbrt_pow_three (y : ℝ) : realCbrt y ^ 3 = y := by
  unfold realCbrt
  split_ifs with hy
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  · push Not at hy
    have hneg : 0 ≤ -y := by linarith
    have hpow : (-((-y) ^ (1 / 3 : ℝ))) ^ 3 = -(((-y) ^ (1 / 3 : ℝ)) ^ 3) := by ring
    rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul hneg]
    norm_num

private lemma gaussian_centered_second_moment (m : ℝ) :
    ∫ x, (x - m) ^ 2 ∂gaussianReal m 1 = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := m) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    NNReal.coe_one] at hvar
  exact hvar

/-- **Counterexample to singular Fisher information (`det(I(τ₀)) = 0 < ∞`)**:
the smooth identifiable family `cubicGaussianDensity` (`f(x; τ) = gaussianPDFReal (τ 0 ^ 3) 1 x`)
on `Ω_param = univ` and `ω = ball 0 1` at `τ₀ = 0` satisfies all conditions `(i)`–`(vii)` of
`IsChandaRegularFamily` (with finite determinant `(fisherInfoMatrix ... 0).det = 0`), yet:
1. `fisherInfoMatrix cubicGaussianDensity volume 0 = 0` has no matrix inverse
   (`∀ B, fisherInfoMatrix cubicGaussianDensity volume 0 * B ≠ 1`), and
2. On an i.i.d. sample `X : ℕ → Ω_prob → ℝ` from `paramMeasure cubicGaussianDensity volume 0`, the
   unique global maximum likelihood estimator `τ_mle` (uniquely maximizing the sample
   log-likelihood everywhere, solving the exact score equation everywhere, and strongly consistent
   for `0`) diverges in probability at rate `√n` (`∀ M > 0, P.real {M ≤ ‖√(n+1) • τ_mle‖} → 1`)
   and admits no `√n`-asymptotic limiting distribution. -/
theorem counterexample_chanda_zero_det_fisher :
    ∃ (Ω_prob : Type) (_ : MeasurableSpace Ω_prob) (P : Measure Ω_prob)
      (_ : IsProbabilityMeasure P) (X : ℕ → Ω_prob → ℝ)
      (M : Fin 1 → Fin 1 → Fin 1 → ℝ → ℝ)
      (τ_mle : ℕ → Ω_prob → EuclideanSpace ℝ (Fin 1)),
      let τ₀ : EuclideanSpace ℝ (Fin 1) := 0
      IsChandaRegularFamily univ (ball τ₀ 1) univ cubicGaussianDensity volume τ₀ M ∧
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) (paramMeasure cubicGaussianDensity volume τ₀) P) ∧
      fisherInfoMatrix cubicGaussianDensity volume τ₀ = 0 ∧
      (fisherInfoMatrix cubicGaussianDensity volume τ₀).det = 0 ∧
      (∀ B : Matrix (Fin 1) (Fin 1) ℝ,
        fisherInfoMatrix cubicGaussianDensity volume τ₀ * B ≠ 1) ∧
      (∀ n, Measurable (τ_mle n)) ∧
      (∀ n ω_p τ,
        ∑ i ∈ Finset.range (n + 1), Real.log (cubicGaussianDensity τ (X i ω_p)) ≤
          ∑ i ∈ Finset.range (n + 1),
            Real.log (cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p))) ∧
      (∀ n ω_p τ,
        ∑ i ∈ Finset.range (n + 1), Real.log (cubicGaussianDensity τ (X i ω_p)) =
          ∑ i ∈ Finset.range (n + 1),
            Real.log (cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p)) →
          τ = τ_mle (n + 1) ω_p) ∧
      (∀ n ω_p,
        ∑ i ∈ Finset.range (n + 1),
          logLikScore cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p) = 0) ∧
      (∀ᵐ ω_p ∂P, Tendsto (fun n : ℕ ↦ τ_mle (n + 1) ω_p) atTop (𝓝 τ₀)) ∧
      (∀ M_rad > 0, Tendsto (fun n : ℕ ↦
        P.real {ω_p | M_rad ≤ ‖√((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀)‖}) atTop (𝓝 1)) ∧
      ¬ ∃ (μ_lim : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure μ_lim),
        TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀))
          atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ P) μ_lim := by
  let τ₀ : EuclideanSpace ℝ (Fin 1) := 0
  have hparam_eq (τ : EuclideanSpace ℝ (Fin 1)) :
      paramMeasure cubicGaussianDensity volume τ = gaussianReal (τ 0 ^ 3) 1 := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    rfl
  have hparam0_eq : paramMeasure cubicGaussianDensity volume τ₀ = gaussianReal 0 1 := by
    rw [hparam_eq]; simp [τ₀]
  -- Derivatives of `τ ↦ log (cubicGaussianDensity τ x)`
  have hderivs (x : ℝ) :
      (∀ τ, logLikScore cubicGaussianDensity τ x 0 = 3 * τ 0 ^ 2 * (x - τ 0 ^ 3)) ∧
      (∀ τ, logLikHessian cubicGaussianDensity τ x 0 0 =
        6 * τ 0 * (x - τ 0 ^ 3) - 9 * τ 0 ^ 4) ∧
      (∀ τ, partialDeriv₃ (fun τ' ↦ Real.log (cubicGaussianDensity τ' x)) 0 0 0 τ =
        6 * x - 60 * τ 0 ^ 3) := by
    let g : ℝ → ℝ := fun t ↦ -Real.log (√(2 * Real.pi)) - (x - t ^ 3) ^ 2 / 2
    have hfun : (fun τ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log (cubicGaussianDensity τ' x)) =
        fun τ' ↦ g (τ' 0) := funext fun τ' ↦ log_gaussianPDFReal_one (τ' 0 ^ 3) x
    have hg_cd : ContDiff ℝ 3 g := by dsimp [g]; fun_prop
    have hd1 : deriv g = fun t ↦ 3 * t ^ 2 * (x - t ^ 3) := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have h2 : HasDerivAt (fun s : ℝ ↦ x - s ^ 3) (-(3 * t ^ 2)) t := by
        have hsub := (hasDerivAt_const t x).sub h1
        change HasDerivAt (fun s : ℝ ↦ x - s ^ 3) (0 - 3 * t ^ 2) t at hsub
        simpa only [zero_sub] using hsub
      have h3 : HasDerivAt (fun s : ℝ ↦ (x - s ^ 3) ^ 2 / 2)
          ((2 * (x - t ^ 3) * -(3 * t ^ 2)) / 2) t := by
        simpa using (h2.pow 2).div_const 2
      have h4 : HasDerivAt g (0 - (2 * (x - t ^ 3) * -(3 * t ^ 2)) / 2) t :=
        (hasDerivAt_const t _).sub h3
      rw [h4.deriv]; ring
    have hd2 : deriv (deriv g) = fun t ↦ 6 * t * (x - t ^ 3) - 9 * t ^ 4 := by
      rw [hd1]; ext t
      have heq : (fun s : ℝ ↦ 3 * s ^ 2 * (x - s ^ 3)) = fun s ↦ 3 * x * s ^ 2 - 3 * s ^ 5 := by
        ext s; ring
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ ↦ 3 * x * s ^ 2 - 3 * s ^ 5)
          (3 * x * (2 * t ^ 1) - 3 * (5 * t ^ 4)) t :=
        ((hasDerivAt_pow 2 t).const_mul (3 * x)).sub ((hasDerivAt_pow 5 t).const_mul 3)
      rw [h1.deriv]; ring
    have hd3 : deriv (deriv (deriv g)) = fun t ↦ 6 * x - 60 * t ^ 3 := by
      rw [hd2]; ext t
      have heq : (fun s : ℝ ↦ 6 * s * (x - s ^ 3) - 9 * s ^ 4) =
          fun s ↦ 6 * x * s - 15 * s ^ 4 := by ext s; ring
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ ↦ 6 * x * s - 15 * s ^ 4)
          (6 * x * 1 - 15 * (4 * t ^ 3)) t :=
        ((hasDerivAt_id t).const_mul (6 * x)).sub ((hasDerivAt_pow 4 t).const_mul 15)
      rw [h1.deriv]; ring
    obtain ⟨hp1, hp2, hp3⟩ := partialDeriv_comp_proj_zero hg_cd
    refine ⟨fun τ ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
    · rw [logLikScore_apply, hfun, hp1 τ, hd1]
    · rw [logLikHessian_apply, hfun, hp2 τ, hd2]
    · rw [hfun, hp3 τ, hd3]
  let M : Fin 1 → Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ _ x ↦ 6 * |x| + 60
  have hChanda : IsChandaRegularFamily univ (ball τ₀ 1) univ cubicGaussianDensity volume τ₀ M := by
    refine
      { measurable_density := fun τ _ ↦ measurable_gaussianPDFReal (τ 0 ^ 3) 1
        integrable_density := fun τ _ ↦ integrable_gaussianPDFReal (τ 0 ^ 3) 1
        integral_density_eq_one := fun τ _ ↦ integral_gaussianPDFReal_eq_one (τ 0 ^ 3) one_ne_zero
        identifiable := fun τ _ τ' _ heq ↦ ?_
        measurableSet_support := MeasurableSet.univ
        pos_iff_mem_support := fun τ _ x ↦
          ⟨fun _ ↦ gaussianPDFReal_pos (τ 0 ^ 3) 1 x one_ne_zero, fun _ ↦ trivial⟩
        eq_zero_of_notMem_support := fun _ _ _ hx ↦ (hx trivial).elim
        subset_param := subset_univ _
        isOpen_nhd := isOpen_ball
        mem_nhd := mem_ball_self zero_lt_one
        contDiffOn_log := fun x _ ↦ ?_
        memLp_score_two := fun τ _ ↦ ?_
        integral_score_eq_zero := fun τ _ ↦ ?_
        integrable_hessian := fun τ _ j k ↦ ?_
        bartlett_identity := fun τ _ j k ↦ ?_
        measurable_bound := fun _ _ _ ↦ by dsimp [M]; fun_prop
        integrable_bound := fun _ _ _ ↦ ?_
        abs_partialDeriv₃_le := fun x _ τ hτ j k l ↦ ?_ }
    · have hval := congrFun heq (τ 0 ^ 3)
      have hlog := congrArg Real.log hval
      rw [cubicGaussianDensity_apply, cubicGaussianDensity_apply, log_gaussianPDFReal_one,
        log_gaussianPDFReal_one] at hlog
      have hsq : (τ 0 ^ 3 - τ' 0 ^ 3) ^ 2 = 0 := by linarith
      have hcube : τ 0 ^ 3 = τ' 0 ^ 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hinj : τ 0 = τ' 0 := (Odd.strictMono_pow (by decide : Odd 3)).injective hcube
      ext j; fin_cases j; exact hinj
    · have hfun : (fun τ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log (cubicGaussianDensity τ' x)) =
          fun τ' ↦ -Real.log (√(2 * Real.pi)) -
            (x - (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) τ') ^ 3) ^ 2 / 2 :=
        funext fun τ' ↦ log_gaussianPDFReal_one (τ' 0 ^ 3) x
      rw [hfun]; fun_prop
    · rw [hparam_eq]
      have hlin : logLikScore cubicGaussianDensity τ =
          fun x ↦ ((3 * τ 0 ^ 2) * (x - τ 0 ^ 3)) • coordBasis 0 := by
        ext x j; fin_cases j
        change (logLikScore cubicGaussianDensity τ x).ofLp 0 =
          (((3 * τ 0 ^ 2) * (x - τ 0 ^ 3)) • coordBasis 0).ofLp 0
        rw [(hderivs x).1 τ]; simp [coordBasis_apply]
      rw [hlin]
      have hid_lp : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal (τ 0 ^ 3) 1) := memLp_id_gaussianReal 2
      have hsub_lp : MemLp (fun x : ℝ ↦ (3 * τ 0 ^ 2) * (x - τ 0 ^ 3)) 2
          (gaussianReal (τ 0 ^ 3) 1) :=
        (hid_lp.sub (memLp_const (τ 0 ^ 3))).const_mul (3 * τ 0 ^ 2)
      exact hsub_lp.smul (memLp_const (coordBasis 0) :
        MemLp (fun _ : ℝ ↦ coordBasis (p := 1) 0) ⊤ (gaussianReal (τ 0 ^ 3) 1))
    · rw [hparam_eq]
      ext j; fin_cases j
      have hscore_int : Integrable (logLikScore cubicGaussianDensity τ)
          (gaussianReal (τ 0 ^ 3) 1) := by
        have hlin : logLikScore cubicGaussianDensity τ =
            fun x ↦ ((3 * τ 0 ^ 2) * (x - τ 0 ^ 3)) • coordBasis 0 := by
          ext x k; fin_cases k
          change (logLikScore cubicGaussianDensity τ x).ofLp 0 =
            (((3 * τ 0 ^ 2) * (x - τ 0 ^ 3)) • coordBasis 0).ofLp 0
          rw [(hderivs x).1 τ]; simp [coordBasis_apply]
        rw [hlin]
        exact (((memLp_id_gaussianReal 2).integrable one_le_two).sub
          (integrable_const _)).const_mul _ |>.smul_const _
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hscore_int
      change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          (∫ x, logLikScore cubicGaussianDensity τ x ∂gaussianReal (τ 0 ^ 3) 1) = 0
      rw [← hcomm]
      have hpt : (fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          (logLikScore cubicGaussianDensity τ x)) = fun x ↦ 3 * τ 0 ^ 2 * (x - τ 0 ^ 3) :=
        funext fun x ↦ (hderivs x).1 τ
      have hsub_int : (∫ a : ℝ, (a - τ 0 ^ 3) ∂gaussianReal (τ 0 ^ 3) 1) = 0 := by
        have hid_int : Integrable (fun a : ℝ ↦ a) (gaussianReal (τ 0 ^ 3) 1) :=
          (memLp_id_gaussianReal 2).integrable one_le_two
        rw [integral_sub hid_int (integrable_const (τ 0 ^ 3))]
        have hid_val : (∫ a : ℝ, a ∂gaussianReal (τ 0 ^ 3) 1) = τ 0 ^ 3 :=
          integral_id_gaussianReal
        rw [hid_val, integral_const]
        simp
      rw [hpt, integral_const_mul, hsub_int, mul_zero]
    · fin_cases j; fin_cases k
      rw [hparam_eq]
      change Integrable (fun x ↦ logLikHessian cubicGaussianDensity τ x 0 0)
        (gaussianReal (τ 0 ^ 3) 1)
      have hpt : (fun x ↦ logLikHessian cubicGaussianDensity τ x 0 0) =
          fun x ↦ 6 * τ 0 * (x - τ 0 ^ 3) - 9 * τ 0 ^ 4 := funext fun x ↦ (hderivs x).2.1 τ
      rw [hpt]
      exact ((((memLp_id_gaussianReal 2).integrable one_le_two).sub
        (integrable_const _)).const_mul _).sub (integrable_const _)
    · fin_cases j; fin_cases k
      rw [fisherInfoMatrix_apply, hparam_eq]
      change ∫ x, (logLikScore cubicGaussianDensity τ x).ofLp 0 *
          (logLikScore cubicGaussianDensity τ x).ofLp 0 ∂gaussianReal (τ 0 ^ 3) 1 =
          ∫ x, -logLikHessian cubicGaussianDensity τ x 0 0 ∂gaussianReal (τ 0 ^ 3) 1
      have hs_eq : (fun x ↦ (logLikScore cubicGaussianDensity τ x).ofLp 0 *
          (logLikScore cubicGaussianDensity τ x).ofLp 0) =
          fun x ↦ 9 * τ 0 ^ 4 * (x - τ 0 ^ 3) ^ 2 := by
        ext x; rw [(hderivs x).1 τ]; ring
      have hh_eq : (fun x ↦ -logLikHessian cubicGaussianDensity τ x 0 0) =
          fun x ↦ -(6 * τ 0) * (x - τ 0 ^ 3) + 9 * τ 0 ^ 4 := by
        ext x; rw [(hderivs x).2.1 τ]; ring
      have hlhs : (∫ x : ℝ, (logLikScore cubicGaussianDensity τ x).ofLp 0 *
          (logLikScore cubicGaussianDensity τ x).ofLp 0 ∂gaussianReal (τ 0 ^ 3) 1) =
          9 * τ 0 ^ 4 := by
        rw [hs_eq, integral_const_mul, gaussian_centered_second_moment, mul_one]
      have hrhs : (∫ x : ℝ, -logLikHessian cubicGaussianDensity τ x 0 0
          ∂gaussianReal (τ 0 ^ 3) 1) = 9 * τ 0 ^ 4 := by
        have hlin_int : Integrable (fun a : ℝ ↦ -(6 * τ 0) * (a - τ 0 ^ 3))
            (gaussianReal (τ 0 ^ 3) 1) :=
          (((memLp_id_gaussianReal 2).integrable one_le_two).sub
            (integrable_const _)).const_mul _
        have hsub_int : (∫ a : ℝ, (a - τ 0 ^ 3) ∂gaussianReal (τ 0 ^ 3) 1) = 0 := by
          have hid_int : Integrable (fun a : ℝ ↦ a) (gaussianReal (τ 0 ^ 3) 1) :=
            (memLp_id_gaussianReal 2).integrable one_le_two
          rw [integral_sub hid_int (integrable_const (τ 0 ^ 3))]
          have hid_val : (∫ a : ℝ, a ∂gaussianReal (τ 0 ^ 3) 1) = τ 0 ^ 3 :=
            integral_id_gaussianReal
          rw [hid_val, integral_const]
          simp
        rw [hh_eq, integral_add hlin_int (integrable_const (9 * τ 0 ^ 4)), integral_const_mul,
          hsub_int, mul_zero, zero_add, integral_const]
        simp
      exact hlhs.trans hrhs.symm
    · rw [hparam0_eq]
      exact (((memLp_id_gaussianReal 2).integrable one_le_two).abs.const_mul 6).add
        (integrable_const 60)
    · fin_cases j; fin_cases k; fin_cases l
      change |partialDeriv₃ (fun τ' ↦ Real.log (cubicGaussianDensity τ' x)) 0 0 0 τ| ≤ M 0 0 0 x
      rw [(hderivs x).2.2 τ]
      have ht_lt : |τ 0| < 1 := by
        have hb : ‖τ - τ₀‖ < 1 := by rwa [← dist_eq_norm, ← mem_ball]
        simpa [τ₀] using (PiLp.norm_apply_le (τ - τ₀) 0).trans_lt hb
      have ht3_le : |τ 0 ^ 3| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht_lt.le
      calc
        |6 * x - 60 * τ 0 ^ 3| ≤ |6 * x| + |60 * τ 0 ^ 3| := abs_sub _ _
        _ = 6 * |x| + 60 * |τ 0 ^ 3| := by rw [abs_mul, abs_mul]; norm_num
        _ ≤ 6 * |x| + 60 := by linarith
  have hI0_zero : fisherInfoMatrix cubicGaussianDensity volume τ₀ = 0 := by
    ext j k; fin_cases j; fin_cases k
    rw [fisherInfoMatrix_apply, hparam0_eq]
    have hh0 : (fun x ↦ -logLikHessian cubicGaussianDensity τ₀ x 0 0) = 0 := by
      ext x; rw [(hderivs x).2.1 τ₀]; simp [τ₀]
    change ∫ x, -logLikHessian cubicGaussianDensity τ₀ x 0 0 ∂gaussianReal 0 1 = 0
    rw [hh0]; simp
  have hdet0 : (fisherInfoMatrix cubicGaussianDensity volume τ₀).det = 0 := by
    rw [hI0_zero]; simp
  have hno_inv (B : Matrix (Fin 1) (Fin 1) ℝ) :
      fisherInfoMatrix cubicGaussianDensity volume τ₀ * B ≠ 1 := by
    rw [hI0_zero, Matrix.zero_mul]
    intro h01
    have h00 := congrFun (congrFun h01 0) 0
    norm_num at h00
  -- Construct i.i.d. `N(0, 1)` sample and exact global MLE `τ_mle`
  obtain ⟨Ω_prob, mΩ, P, X, hX_meas, hX_law_g, hX_indep, hP_prob⟩ :=
    exists_iid ℕ (gaussianReal 0 1)
  let _ := mΩ
  let _ := hP_prob
  have hX_law (i : ℕ) : HasLaw (X i) (paramMeasure cubicGaussianDensity volume τ₀) P := by
    rw [hparam0_eq]; exact hX_law_g i
  let Xbar : ℕ → Ω_prob → ℝ := fun n ω_p ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω_p
  let τ_mle : ℕ → Ω_prob → EuclideanSpace ℝ (Fin 1)
    | 0, _ => 0
    | n + 1, ω_p => toLp 2 fun _ ↦ realCbrt (Xbar (n + 1) ω_p)
  have hτ_mle_meas (n : ℕ) : Measurable (τ_mle n) := by
    cases n with
    | zero => exact measurable_const
    | succ n =>
      have hsum : Measurable (fun ω_p ↦ ∑ i ∈ Finset.range (n + 1), X i ω_p) :=
        Finset.measurable_sum _ fun i _ ↦ hX_meas i
      have hcbrt : Measurable (fun ω_p (_ : Fin 1) ↦ realCbrt (Xbar (n + 1) ω_p)) :=
        Measurable.of_eval fun _ ↦ measurable_realCbrt.comp (measurable_const.mul hsum)
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp hcbrt
  -- Exact sample log-likelihood identity around `τ_mle`
  have hll_diff (n : ℕ) (ω_p : Ω_prob) (τ : EuclideanSpace ℝ (Fin 1)) :
      ∑ i ∈ Finset.range (n + 1), Real.log (cubicGaussianDensity τ (X i ω_p)) =
        (∑ i ∈ Finset.range (n + 1),
          Real.log (cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p))) -
        (((n : ℝ) + 1) / 2) * (Xbar (n + 1) ω_p - τ 0 ^ 3) ^ 2 := by
    have hm_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hsum_X : ∑ i ∈ Finset.range (n + 1), X i ω_p = ((n : ℝ) + 1) * Xbar (n + 1) ω_p := by
      dsimp [Xbar]; rw [Nat.cast_add, Nat.cast_one, mul_inv_cancel_left₀ hm_ne]
    have hcbrt_eq : (τ_mle (n + 1) ω_p 0) ^ 3 = Xbar (n + 1) ω_p := realCbrt_pow_three _
    simp_rw [cubicGaussianDensity_apply, log_gaussianPDFReal_one]
    have hquad (t : ℝ) : ∑ i ∈ Finset.range (n + 1),
        (-Real.log (√(2 * Real.pi)) - (X i ω_p - t) ^ 2 / 2) =
        ∑ i ∈ Finset.range (n + 1), (-Real.log (√(2 * Real.pi)) - (X i ω_p) ^ 2 / 2) +
          t * (∑ i ∈ Finset.range (n + 1), X i ω_p) - (((n : ℝ) + 1) / 2) * t ^ 2 := by
      have hpt (i : ℕ) : -Real.log (√(2 * Real.pi)) - (X i ω_p - t) ^ 2 / 2 =
          (-Real.log (√(2 * Real.pi)) - (X i ω_p) ^ 2 / 2) + t * X i ω_p - t ^ 2 / 2 := by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hconst_mul : ((n : ℝ) + 1) * (-Real.log √(2 * Real.pi)) -
          ∑ x ∈ Finset.range (n + 1), X x ω_p ^ 2 / 2 =
          ∑ x ∈ Finset.range (n + 1), (-Real.log √(2 * Real.pi) - X x ω_p ^ 2 / 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
      linarith
    rw [hquad (τ 0 ^ 3), hquad (τ_mle (n + 1) ω_p 0 ^ 3), hcbrt_eq, hsum_X]
    ring
  have hmle_max (n : ℕ) (ω_p : Ω_prob) (τ : EuclideanSpace ℝ (Fin 1)) :
      ∑ i ∈ Finset.range (n + 1), Real.log (cubicGaussianDensity τ (X i ω_p)) ≤
        ∑ i ∈ Finset.range (n + 1),
          Real.log (cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p)) := by
    rw [hll_diff]
    have hnn : 0 ≤ (((n : ℝ) + 1) / 2) * (Xbar (n + 1) ω_p - τ 0 ^ 3) ^ 2 := by positivity
    linarith
  have hmle_uniq (n : ℕ) (ω_p : Ω_prob) (τ : EuclideanSpace ℝ (Fin 1))
      (heq : ∑ i ∈ Finset.range (n + 1), Real.log (cubicGaussianDensity τ (X i ω_p)) =
        ∑ i ∈ Finset.range (n + 1),
          Real.log (cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p))) :
      τ = τ_mle (n + 1) ω_p := by
    rw [hll_diff] at heq
    have hm_pos : 0 < ((n : ℝ) + 1) / 2 := by positivity
    have hsq_zero : (Xbar (n + 1) ω_p - τ 0 ^ 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Xbar (n + 1) ω_p - τ 0 ^ 3)]
    have hcube : τ 0 ^ 3 = (τ_mle (n + 1) ω_p 0) ^ 3 := by
      have h1 : Xbar (n + 1) ω_p = τ 0 ^ 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
      exact h1.symm.trans (realCbrt_pow_three _).symm
    have hinj : τ 0 = τ_mle (n + 1) ω_p 0 :=
      (Odd.strictMono_pow (by decide : Odd 3)).injective hcube
    ext j; fin_cases j; exact hinj
  have hmle_score (n : ℕ) (ω_p : Ω_prob) :
      ∑ i ∈ Finset.range (n + 1),
        logLikScore cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p) = 0 := by
    ext j; fin_cases j
    change (∑ i ∈ Finset.range (n + 1),
      logLikScore cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p)).ofLp 0 = 0
    have hsum_coord : (∑ i ∈ Finset.range (n + 1),
        logLikScore cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p)).ofLp 0 =
        ∑ i ∈ Finset.range (n + 1),
          (logLikScore cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p)).ofLp 0 := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum_coord]
    have hpt (i : ℕ) : (logLikScore cubicGaussianDensity (τ_mle (n + 1) ω_p) (X i ω_p)).ofLp 0 =
        3 * (τ_mle (n + 1) ω_p 0) ^ 2 * (X i ω_p - (τ_mle (n + 1) ω_p 0) ^ 3) :=
      (hderivs (X i ω_p)).1 (τ_mle (n + 1) ω_p)
    have hcbrt : (τ_mle (n + 1) ω_p 0) ^ 3 = Xbar (n + 1) ω_p := realCbrt_pow_three _
    simp_rw [hpt, hcbrt]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hsum_X : ∑ i ∈ Finset.range (n + 1), X i ω_p = ((n : ℝ) + 1) * Xbar (n + 1) ω_p := by
      dsimp [Xbar]; rw [Nat.cast_add, Nat.cast_one, mul_inv_cancel_left₀ hm_ne]
    rw [hsum_X, Nat.cast_add, Nat.cast_one, sub_self, mul_zero]
  have hmle_cons : ∀ᵐ ω_p ∂P, Tendsto (fun n ↦ τ_mle (n + 1) ω_p) atTop (𝓝 τ₀) := by
    have hX0_int : Integrable (X 0) P := by
      have hid_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable one_le_two
      rw [← (hX_law_g 0).map_eq] at hid_int
      exact (integrable_map_measure aestronglyMeasurable_id (hX_law_g 0).aemeasurable).mp hid_int
    have hX0_mean : ∫ ω_p, X 0 ω_p ∂P = 0 := by
      have hmap : ∫ y : ℝ, id y ∂(P.map (X 0)) = ∫ x, X 0 x ∂P :=
        integral_map (hX_law_g 0).aemeasurable aestronglyMeasurable_id
      rw [← hmap, (hX_law_g 0).map_eq]
      exact integral_id_gaussianReal
    have hsl := ProbabilityTheory.strong_law_ae_real X hX0_int
      (fun _ _ hij ↦ hX_indep.indepFun hij)
      (fun k ↦ ⟨(hX_law_g k).aemeasurable, (hX_law_g 0).aemeasurable,
        (hX_law_g k).map_eq.trans (hX_law_g 0).map_eq.symm⟩)
    filter_upwards [hsl] with ω_p hω
    have hXbar_zero : Tendsto (fun n ↦ Xbar (n + 1) ω_p) atTop (𝓝 0) := by
      have hcomp := hω.comp (tendsto_add_atTop_nat 1)
      simpa only [Xbar, Function.comp_def, div_eq_inv_mul, hX0_mean] using hcomp
    have hcbrt0 : realCbrt 0 = 0 := by simp [realCbrt]
    have hcbrt_tend : Tendsto (fun n ↦ realCbrt (Xbar (n + 1) ω_p)) atTop (𝓝 0) := by
      have hc := (continuous_realCbrt.tendsto 0).comp hXbar_zero
      simpa only [Function.comp_def, hcbrt0] using hc
    have hpi : Tendsto (fun n (_ : Fin 1) ↦ realCbrt (Xbar (n + 1) ω_p)) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun _ ↦ hcbrt_tend
    have htolp := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).tendsto 0 |>.comp hpi
    simpa [τ_mle, τ₀, Function.comp_def] using htolp
  -- Exact Gaussian law of `(√(n + 1))⁻¹ * ∑_{i < n + 1} X i` and `√n`-rate divergence of `τ_mle`
  have hsum_law (n : ℕ) :
      HasLaw (fun ω_p ↦ ∑ i ∈ Finset.range (n + 1), X i ω_p)
        (gaussianReal 0 ((n : ℝ≥0) + 1)) P := by
    induction n with
    | zero =>
      simpa [zero_add] using hX_law_g 0
    | succ m ih =>
      have hind_m : IndepFun (∑ i ∈ Finset.range (m + 1), X i) (X (m + 1)) P :=
        hX_indep.indepFun_sum_range_succ hX_meas (m + 1)
      have hsum_eq : (fun ω_p ↦ ∑ i ∈ Finset.range (m + 2), X i ω_p) =
          (∑ i ∈ Finset.range (m + 1), X i) + X (m + 1) := by
        ext ω_p; simp [Finset.sum_range_succ]
      have hmeas_m2 : Measurable (fun ω_p ↦ ∑ i ∈ Finset.range (m + 2), X i ω_p) :=
        Finset.measurable_sum _ fun i _ ↦ hX_meas i
      have ih' : HasLaw (∑ i ∈ Finset.range (m + 1), X i)
          (gaussianReal (0 : ℝ) ((m : ℝ≥0) + 1)) P := by
        convert ih using 1
        ext ω_p; simp [Finset.sum_apply]
      refine ⟨hmeas_m2.aemeasurable, ?_⟩
      rw [hsum_eq, gaussianReal_add_gaussianReal_of_indepFun hind_m ih' (hX_law_g (m + 1))]
      simp [Nat.cast_add, add_assoc]
  let Z_std : ℕ → Ω_prob → ℝ := fun n ω_p ↦
    (√((n : ℝ) + 1))⁻¹ * ∑ i ∈ Finset.range (n + 1), X i ω_p
  have hZ_law (n : ℕ) : HasLaw (Z_std n) (gaussianReal 0 1) P := by
    have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmap_mul := (hsum_law n).map_eq
    have hmeas_Z : Measurable (Z_std n) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hX_meas i)
    refine ⟨hmeas_Z.aemeasurable, ?_⟩
    have hcomp : Z_std n = ((√((n : ℝ) + 1))⁻¹ * ·) ∘
        (fun ω_p ↦ ∑ i ∈ Finset.range (n + 1), X i ω_p) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hsum_law n).aemeasurable,
      hmap_mul, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    rw [inv_pow, Real.sq_sqrt hm_pos.le, inv_mul_cancel₀ hm_pos.ne']
  have hmle_div (M_rad : ℝ) (hM_pos : 0 < M_rad) :
      Tendsto (fun n : ℕ ↦ P.real {ω_p |
        M_rad ≤ ‖√((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀)‖}) atTop (𝓝 1) := by
    have hset_eq (n : ℕ) :
        {ω_p | M_rad ≤ ‖√((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀)‖} =
          Z_std n ⁻¹' {z : ℝ | M_rad ^ 3 / ((n : ℝ) + 1) ≤ |z|} := by
      ext ω_p
      simp only [mem_ofPred_eq, mem_preimage, τ₀, sub_zero]
      have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsqrt_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr hm_pos
      have hnorm_eq : ‖√((n : ℝ) + 1) • τ_mle (n + 1) ω_p‖ =
          √((n : ℝ) + 1) * |realCbrt (Xbar (n + 1) ω_p)| := by
        rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
        have h1 : ‖τ_mle (n + 1) ω_p‖ = |realCbrt (Xbar (n + 1) ω_p)| := by
          rw [EuclideanSpace.norm_eq]
          simp [τ_mle, Real.sqrt_sq_eq_abs]
        rw [h1]
      rw [hnorm_eq]
      have hcbrt_abs : |realCbrt (Xbar (n + 1) ω_p)| ^ 3 = |Xbar (n + 1) ω_p| := by
        rw [← abs_pow, realCbrt_pow_three]
      have hZ_abs : √((n : ℝ) + 1) * |Xbar (n + 1) ω_p| = |Z_std n ω_p| := by
        dsimp [Xbar, Z_std]
        rw [Nat.cast_add, Nat.cast_one, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hm_pos),
          abs_of_pos (inv_pos.mpr hsqrt_pos), ← mul_assoc]
        congr 1
        have hsq : √((n : ℝ) + 1) * √((n : ℝ) + 1) = (n : ℝ) + 1 := Real.mul_self_sqrt hm_pos.le
        field_simp [hsqrt_pos.ne', hm_pos.ne']
        linarith
      have hpow_iff : M_rad ≤ √((n : ℝ) + 1) * |realCbrt (Xbar (n + 1) ω_p)| ↔
          M_rad ^ 3 ≤ (√((n : ℝ) + 1) * |realCbrt (Xbar (n + 1) ω_p)|) ^ 3 := by
        refine ⟨fun h ↦ pow_le_pow_left₀ hM_pos.le h 3, fun h ↦ ?_⟩
        by_contra! hlt
        exact not_lt_of_ge h (pow_lt_pow_left₀ hlt (by positivity) (by decide))
      have hpow_rhs : (√((n : ℝ) + 1) * |realCbrt (Xbar (n + 1) ω_p)|) ^ 3 =
          ((n : ℝ) + 1) * |Z_std n ω_p| := by
        have hcube : √((n : ℝ) + 1) ^ 3 = ((n : ℝ) + 1) * √((n : ℝ) + 1) := by
          rw [pow_succ', sq, Real.mul_self_sqrt hm_pos.le, mul_comm]
        rw [mul_pow, hcbrt_abs, hcube, mul_assoc, hZ_abs]
      rw [hpow_iff, hpow_rhs, div_le_iff₀ hm_pos, mul_comm]
    have hprob_eq (n : ℕ) :
        P.real {ω_p | M_rad ≤ ‖√((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀)‖} =
          (gaussianReal 0 1).real {z : ℝ | M_rad ^ 3 / ((n : ℝ) + 1) ≤ |z|} := by
      have hs_meas : MeasurableSet {z : ℝ | M_rad ^ 3 / ((n : ℝ) + 1) ≤ |z|} :=
        measurableSet_le measurable_const continuous_abs.measurable
      rw [hset_eq, Measure.real, Measure.real,
        ← Measure.map_apply_of_aemeasurable (hZ_law n).aemeasurable hs_meas, (hZ_law n).map_eq]
    simp_rw [hprob_eq]
    refine tendsto_measureReal_one_of_ae_eventually
      (fun n ↦ measurableSet_le measurable_const continuous_abs.measurable) ?_
    have hno_zero : ∀ᵐ z : ℝ ∂gaussianReal 0 1, z ≠ 0 := by
      have _ : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      exact ae_iff.mpr (by simp)
    filter_upwards [hno_zero] with z hz
    have hdiv_zero : Tendsto (fun n : ℕ ↦ M_rad ^ 3 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M_rad ^ 3)).congr fun n ↦ by ring
    exact (hdiv_zero.eventually (gt_mem_nhds (abs_pos.mpr hz))).mono fun _ hn ↦ hn.le
  have hno_dist :
      ¬ ∃ (μ_lim : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure μ_lim),
      TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀))
        atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ P) μ_lim := by
    rintro ⟨μ_lim, hμ_prob, hdist⟩
    -- Tightness of `μ_lim`: choose `R ≥ 1` with `μ_lim {x | R ≤ ‖x‖} < 1 / 4`
    let C_tail : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun k ↦ {x | ((k : ℝ) + 1) ≤ ‖x‖}
    have hC_closed (k : ℕ) : IsClosed (C_tail k) := isClosed_le continuous_const continuous_norm
    have hC_anti : Antitone C_tail := fun a b hab x hx ↦ by
      have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      have hbx : ((b : ℝ) + 1) ≤ ‖x‖ := hx
      change ((a : ℝ) + 1) ≤ ‖x‖; linarith
    have hC_inter : (⋂ k : ℕ, C_tail k) = ∅ := by
      ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, C_tail,
        mem_ofPred_eq, not_le]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact ⟨k, by linarith⟩
    have htend_tail : Tendsto (fun k : ℕ ↦ μ_lim (C_tail k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hC_inter, measure_empty] using
        tendsto_measure_iInter_atTop (fun k ↦ (hC_closed k).nullMeasurableSet) hC_anti
          ⟨0, measure_ne_top μ_lim _⟩
    obtain ⟨k₀, hk₀⟩ :=
      (htend_tail.eventually (gt_mem_nhds (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4))))
        |>.exists
    let R : ℝ := (k₀ : ℝ) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hprob_seq (n : ℕ) : IsProbabilityMeasure
        (P.map (fun ω_p ↦ √((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀))) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hdist.forall_aemeasurable n) MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    let pm_seq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) := fun n ↦
      ⟨P.map (fun ω_p ↦ √((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀)), hprob_seq n⟩
    let pm_lim : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) := ⟨μ_lim, hμ_prob⟩
    have hpm_eq : (⟨μ_lim.map id, inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) = pm_lim :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    have htend_lim : Tendsto pm_seq atTop (𝓝 pm_lim) := by
      rw [← hpm_eq]
      exact hdist.tendsto
    have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      htend_lim (hC_closed k₀)
    have hlt_half : (atTop.limsup fun n : ℕ ↦
        (P.map (fun ω_p ↦ √((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀))) (C_tail k₀)) <
        ENNReal.ofReal (1 / 2) :=
      hlimsup.trans_lt (hk₀.trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)))
    have hev_lt : ∀ᶠ n : ℕ in atTop,
        P.real {ω_p | R ≤ ‖√((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀)‖} < 1 / 2 := by
      filter_upwards [eventually_lt_of_limsup_lt hlt_half] with n hn
      rw [Measure.map_apply_of_aemeasurable (hdist.forall_aemeasurable n)
        (hC_closed k₀).measurableSet] at hn
      exact ENNReal.toReal_lt_of_lt_ofReal hn
    have hev_gt : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) < P.real {ω_p | R ≤ ‖√((n : ℝ) + 1) • (τ_mle (n + 1) ω_p - τ₀)‖} :=
      (hmle_div R hR_pos).eventually (lt_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := (hev_lt.and hev_gt).exists
    linarith
  exact ⟨Ω_prob, mΩ, P, hP_prob, X, M, τ_mle, hChanda, hX_indep, hX_law, hI0_zero, hdet0,
    hno_inv, hτ_mle_meas, hmle_max, hmle_uniq, hmle_score, hmle_cons, hmle_div, hno_dist⟩

/-- **Active non-vacuity witness on a non-degenerate Gaussian location family**:
for `f(x; τ) = gaussianPDFReal (τ 0) 1 x` around a nonzero true parameter `τ₀ ≠ 0`, all hypotheses
of `IsChandaRegularFamily` and `(fisherInfoMatrix f volume τ₀).PosDef` (`I(τ₀) = 1`) hold jointly
and `exists_consistent_normal_efficient_mle_of_chandaRegular` produces a consistent, asymptotically
normal, Cramér–Rao efficient root sequence of the log-likelihood equations. -/
theorem exists_chandaRegular_gaussian_location_mle_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun τ x ↦ gaussianPDFReal (τ 0) 1 x
    let τ₀ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ ↦ 2
    τ₀ ≠ 0 ∧
    fisherInfoMatrix f volume τ₀ = 1 ∧
    (fisherInfoMatrix f volume τ₀).PosDef ∧
    ∃ (Ω_prob : Type) (_ : MeasurableSpace Ω_prob) (P : Measure Ω_prob)
      (_ : IsProbabilityMeasure P) (X : ℕ → Ω_prob → ℝ)
      (M : Fin 1 → Fin 1 → Fin 1 → ℝ → ℝ)
      (τ_hat : ℕ → Ω_prob → EuclideanSpace ℝ (Fin 1)),
      IsChandaRegularFamily univ (ball τ₀ 1) univ f volume τ₀ M ∧
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) (paramMeasure f volume τ₀) P) ∧
      (∀ n, Measurable (τ_hat n)) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω_p | τ_hat (n + 1) ω_p ∈ ball τ₀ 1 ∧
        ∑ i ∈ Finset.range (n + 1), logLikScore f (τ_hat (n + 1) ω_p) (X i ω_p) = 0})
        atTop (𝓝 1) ∧
      TendstoInDistribution (fun (n : ℕ) ω_p ↦ √((n : ℝ) + 1) • (τ_hat (n + 1) ω_p - τ₀)) atTop
        (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ P)
        (multivariateGaussian 0 1) := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun τ x ↦ gaussianPDFReal (τ 0) 1 x
  let τ₀ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ ↦ 2
  have hτ₀_ne : τ₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [τ₀] at h0
  have hparam_eq (τ : EuclideanSpace ℝ (Fin 1)) :
      paramMeasure f volume τ = gaussianReal (τ 0) 1 := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]; rfl
  have hderivs (x : ℝ) :
      (∀ τ, logLikScore f τ x 0 = x - τ 0) ∧
      (∀ τ, logLikHessian f τ x 0 0 = -1) ∧
      (∀ τ, partialDeriv₃ (fun τ' ↦ Real.log (f τ' x)) 0 0 0 τ = 0) := by
    let g : ℝ → ℝ := fun t ↦ -Real.log (√(2 * Real.pi)) - (x - t) ^ 2 / 2
    have hfun : (fun τ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log (f τ' x)) =
        fun τ' ↦ g (τ' 0) := funext fun τ' ↦ log_gaussianPDFReal_one (τ' 0) x
    have hg_cd : ContDiff ℝ 3 g := by dsimp [g]; fun_prop
    have hd1 : deriv g = fun t ↦ x - t := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
        have hsub := (hasDerivAt_const t x).sub (hasDerivAt_id t)
        change HasDerivAt (fun s : ℝ ↦ x - s) (0 - 1) t at hsub
        simpa only [zero_sub] using hsub
      have h2 : HasDerivAt (fun s : ℝ ↦ (x - s) ^ 2 / 2) ((2 * (x - t) * (-1)) / 2) t := by
        simpa using (h1.pow 2).div_const 2
      have h3 : HasDerivAt g (0 - (2 * (x - t) * (-1)) / 2) t :=
        (hasDerivAt_const t _).sub h2
      rw [h3.deriv]; ring
    have hd2 : deriv (deriv g) = fun _ ↦ -1 := by
      rw [hd1]; ext t
      have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
        have hsub := (hasDerivAt_const t x).sub (hasDerivAt_id t)
        change HasDerivAt (fun s : ℝ ↦ x - s) (0 - 1) t at hsub
        simpa only [zero_sub] using hsub
      exact h1.deriv
    have hd3 : deriv (deriv (deriv g)) = fun _ ↦ 0 := by
      rw [hd2]; ext t; simp
    obtain ⟨hp1, hp2, hp3⟩ := partialDeriv_comp_proj_zero hg_cd
    refine ⟨fun τ ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
    · rw [logLikScore_apply, hfun, hp1 τ, hd1]
    · rw [logLikHessian_apply, hfun, hp2 τ, hd2]
    · rw [hfun, hp3 τ, hd3]
  have hI_eq_one (τ : EuclideanSpace ℝ (Fin 1)) : fisherInfoMatrix f volume τ = 1 := by
    ext j k; fin_cases j; fin_cases k
    rw [fisherInfoMatrix_apply, hparam_eq]
    have hh : (fun x ↦ -logLikHessian f τ x 0 0) = fun _ ↦ (1 : ℝ) := by
      ext x; rw [(hderivs x).2.1 τ]; norm_num
    change ∫ x, -logLikHessian f τ x 0 0 ∂gaussianReal (τ 0) 1 = 1
    rw [hh]; simp
  have hI0_pd : (fisherInfoMatrix f volume τ₀).PosDef := by
    rw [hI_eq_one]; exact Matrix.PosDef.one
  let M : Fin 1 → Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ _ _ ↦ 0
  have hChanda : IsChandaRegularFamily univ (ball τ₀ 1) univ f volume τ₀ M := by
    refine
      { measurable_density := fun τ _ ↦ measurable_gaussianPDFReal (τ 0) 1
        integrable_density := fun τ _ ↦ integrable_gaussianPDFReal (τ 0) 1
        integral_density_eq_one := fun τ _ ↦ integral_gaussianPDFReal_eq_one (τ 0) one_ne_zero
        identifiable := fun τ _ τ' _ heq ↦ ?_
        measurableSet_support := MeasurableSet.univ
        pos_iff_mem_support := fun τ _ x ↦
          ⟨fun _ ↦ gaussianPDFReal_pos (τ 0) 1 x one_ne_zero, fun _ ↦ trivial⟩
        eq_zero_of_notMem_support := fun _ _ _ hx ↦ (hx trivial).elim
        subset_param := subset_univ _
        isOpen_nhd := isOpen_ball
        mem_nhd := mem_ball_self zero_lt_one
        contDiffOn_log := fun x _ ↦ ?_
        memLp_score_two := fun τ _ ↦ ?_
        integral_score_eq_zero := fun τ _ ↦ ?_
        integrable_hessian := fun τ _ j k ↦ ?_
        bartlett_identity := fun τ _ j k ↦ ?_
        measurable_bound := fun _ _ _ ↦ measurable_const
        integrable_bound := fun _ _ _ ↦ integrable_zero _ _ _
        abs_partialDeriv₃_le := fun x _ τ _ j k l ↦ ?_ }
    · have hlog := congrArg Real.log (congrFun heq (τ 0))
      rw [log_gaussianPDFReal_one, log_gaussianPDFReal_one] at hlog
      have hsq : (τ 0 - τ' 0) ^ 2 = 0 := by linarith
      have hinj : τ 0 = τ' 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      ext j; fin_cases j; exact hinj
    · have hfun : (fun τ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log (f τ' x)) =
          fun τ' ↦ -Real.log (√(2 * Real.pi)) -
            (x - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) τ') ^ 2 / 2 :=
        funext fun τ' ↦ log_gaussianPDFReal_one (τ' 0) x
      rw [hfun]; fun_prop
    · rw [hparam_eq]
      have hlin : logLikScore f τ = fun x ↦ (x - τ 0) • coordBasis 0 := by
        ext x j; fin_cases j
        change (logLikScore f τ x).ofLp 0 = ((x - τ 0) • coordBasis 0).ofLp 0
        rw [(hderivs x).1 τ]; simp [coordBasis_apply]
      rw [hlin]
      have hsub_lp : MemLp (fun x : ℝ ↦ x - τ 0) 2 (gaussianReal (τ 0) 1) :=
        (memLp_id_gaussianReal 2).sub (memLp_const (τ 0))
      exact hsub_lp.smul (memLp_const (coordBasis 0) :
        MemLp (fun _ : ℝ ↦ coordBasis (p := 1) 0) ⊤ (gaussianReal (τ 0) 1))
    · rw [hparam_eq]
      ext j; fin_cases j
      have hscore_int : Integrable (logLikScore f τ) (gaussianReal (τ 0) 1) := by
        have hlin : logLikScore f τ = fun x ↦ (x - τ 0) • coordBasis 0 := by
          ext x k; fin_cases k
          change (logLikScore f τ x).ofLp 0 = ((x - τ 0) • coordBasis 0).ofLp 0
          rw [(hderivs x).1 τ]; simp [coordBasis_apply]
        rw [hlin]
        exact (((memLp_id_gaussianReal 2).integrable one_le_two).sub
          (integrable_const _)).smul_const _
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hscore_int
      change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          (∫ x, logLikScore f τ x ∂gaussianReal (τ 0) 1) = 0
      rw [← hcomm]
      have hpt : (fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (logLikScore f τ x)) =
          fun x ↦ x - τ 0 := funext fun x ↦ (hderivs x).1 τ
      have hsub_int : (∫ a : ℝ, (a - τ 0) ∂gaussianReal (τ 0) 1) = 0 := by
        have hid_int : Integrable (fun a : ℝ ↦ a) (gaussianReal (τ 0) 1) :=
          (memLp_id_gaussianReal 2).integrable one_le_two
        rw [integral_sub hid_int (integrable_const (τ 0))]
        have hid_val : (∫ a : ℝ, a ∂gaussianReal (τ 0) 1) = τ 0 := integral_id_gaussianReal
        rw [hid_val, integral_const]
        simp
      rw [hpt, hsub_int]
    · fin_cases j; fin_cases k
      rw [hparam_eq]
      change Integrable (fun x ↦ logLikHessian f τ x 0 0) (gaussianReal (τ 0) 1)
      have hpt : (fun x ↦ logLikHessian f τ x 0 0) = fun _ ↦ (-1 : ℝ) :=
        funext fun x ↦ (hderivs x).2.1 τ
      rw [hpt]; exact integrable_const (-1)
    · fin_cases j; fin_cases k
      rw [hI_eq_one, hparam_eq]
      change ∫ x, (logLikScore f τ x).ofLp 0 * (logLikScore f τ x).ofLp 0
          ∂gaussianReal (τ 0) 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      have hs : (fun x ↦ (logLikScore f τ x).ofLp 0 * (logLikScore f τ x).ofLp 0) =
          fun x ↦ (x - τ 0) ^ 2 := by
        ext x; rw [(hderivs x).1 τ, sq]
      rw [hs, gaussian_centered_second_moment]
      rfl
    · fin_cases j; fin_cases k; fin_cases l
      change |partialDeriv₃ (fun τ' ↦ Real.log (f τ' x)) 0 0 0 τ| ≤ M 0 0 0 x
      rw [(hderivs x).2.2 τ]; simp [M]
  obtain ⟨Ω_prob, mΩ, P, X, _, hX_law_g, hX_indep, hP_prob⟩ :=
    exists_iid ℕ (gaussianReal (τ₀ 0) 1)
  let _ := mΩ
  let _ := hP_prob
  have hX_law (i : ℕ) : HasLaw (X i) (paramMeasure f volume τ₀) P := by
    rw [hparam_eq]; exact hX_law_g i
  obtain ⟨τ_hat, hτ_meas, _, hroot_prob, _, _, _, _, hMV, _⟩ :=
    exists_consistent_normal_efficient_mle_of_chandaRegular hChanda hI0_pd hX_indep hX_law
  have hinv_one : (fisherInfoMatrix f volume τ₀)⁻¹ = 1 := by rw [hI_eq_one, inv_one]
  rw [hinv_one] at hMV
  exact ⟨hτ₀_ne, hI_eq_one τ₀, hI0_pd, Ω_prob, mΩ, P, hP_prob, X, M, τ_hat, hChanda, hX_indep,
    hX_law, hτ_meas, hroot_prob, hMV⟩

end CounterexampleAndWitness

end Papers.arxiv_1707_05857

