module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Zhang, "Quantitative unique
   continuation for the heat equation with Coulomb potentials", arXiv:1707.07744v1,
   https://arxiv.org/abs/1707.07744. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1707_07744.Defs
public import PaperLib.Analysis.PDE.DirichletHeatCutoff
public import PaperLib.Analysis.PDE.DirichletHeatGalerkin

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Continuity of Weighted Functionals and Lemma 1(i) for `C¹` Trajectories

Continuity of the backward-caloric weighted energy, Dirichlet energy, and frequency
(`continuousOn_weightedEnergy`, `continuousOn_weightedDirichlet_*`,
`continuousOn_weightedFrequency_*`), together with the logarithmic derivative identity of
Lemma 1(i) for `C¹((0, T]; W^{1,2}_0(Ω))` weak heat trajectories
(`hasDerivWithinAt_weightedEnergy`, `weightedFrequency_eq_neg_half_deriv_log`,
`half_log_weightedEnergy_div_eq_integral`).
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Backward Caloric Operators, Spatial Bounds, and Differentiation Helpers -/

section Helpers

/-- Spatial `C^∞` regularity of `x ↦ backwardCaloricAt n T lam x₀ x t`. -/
theorem contDiff_backwardCaloricAt (n : ℕ) (T lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ backwardCaloricAt n T lam x₀ x t) := by
  rw [show (fun x ↦ backwardCaloricAt n T lam x₀ x t) = fun x ↦ (T - t + lam) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam))) from
    funext fun x ↦ backwardCaloricAt_apply n T lam x₀ x t]
  exact contDiff_const.mul
    (((((contDiff_id : ContDiff ℝ ∞ _).sub contDiff_const).norm_sq ℝ).neg.div_const _).exp)

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Continuous linear gradient map `W^{1,2}_0(Ω) →L[ℝ] L²(Ω; ℝⁿ)`. -/
def w1p0GradL (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL

/-- Evaluation of `w1p0GradL`. -/
theorem w1p0GradL_apply (w : TauCeti.W1p0 volume Ω 2) :
    w1p0GradL Ω w = TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) := by
  simp [w1p0GradL]

private lemma hasDerivAt_clm_comp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {uV : ℝ → A} {w' : A} {t : ℝ}
    (h : HasDerivAt uV w' t) : HasDerivAt (fun τ ↦ L (uV τ)) (L w') t :=
  L.hasFDerivAt.comp_hasDerivAt t h

private lemma real_norm_sq_eq (a : ℝ) : ‖a‖ ^ 2 = a ^ 2 :=
  Real.norm_eq_abs a ▸ sq_abs a

private lemma real_inner_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  simp [RCLike.inner_apply, mul_comm]

/-- Strong measurability of `x ↦ ∂_t backwardCaloricAt n T lam x₀ x t` on `Ω`. -/
theorem aesm_deriv_backwardCaloricAt {T lam t : ℝ} (hs : 0 < T - t + lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun x ↦ deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [show (fun x ↦ deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t) = fun x ↦
      ((n : ℝ) / (2 * (T - t + lam)) - ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) *
        backwardCaloricAt n T lam x₀ x t from
    funext fun x ↦ (hasDerivAt_backwardCaloricAt hs x₀ x).deriv]
  exact ((continuous_const.sub (((continuous_id.sub continuous_const).norm.pow 2).div_const _)).mul
    (contDiff_backwardCaloricAt n T lam x₀ t).continuous).aestronglyMeasurable

/-- Uniform spatial `C²` bounds for `backwardCaloricAt n T lam x₀ · t` on bounded `Ω`. -/
theorem exists_backwardCaloricAt_spatial_bounds
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam t : ℝ}
    (hs : 0 < T - t + lam) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |backwardCaloricAt n T lam x₀ x t| ≤ M) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (fun y ↦ backwardCaloricAt n T lam x₀ y t) x‖ ≤ M) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |Δ (fun y ↦ backwardCaloricAt n T lam x₀ y t) x| ≤ M) := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall x₀
  let R := max R₀ 1; let s := T - t + lam; let B₀ := s ^ (-(n : ℝ) / 2)
  let B₁ := 1 / (2 * s) * B₀ * R; let B₂ := (R ^ 2 / (4 * s ^ 2) + (n : ℝ) / (2 * s)) * B₀
  have hΩR : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - x₀‖ ≤ R := fun x hx ↦
    (dist_eq_norm x x₀ ▸ mem_closedBall.mp (hR₀ hx)).trans (le_max_left R₀ 1)
  refine ⟨max B₀ (max B₁ B₂), le_max_of_le_left (by positivity), fun x _ ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [abs_of_pos (backwardCaloricAt_pos hs x₀ x)]
    exact (backwardCaloricAt_le hs x₀ x).trans (le_max_left _ _)
  · rw [(hasGradientAt_backwardCaloricAt hs x₀ x).gradient, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * s)),
      abs_of_pos (backwardCaloricAt_pos hs x₀ x)]
    have hG := backwardCaloricAt_le hs x₀ x; have hr := hΩR x hx
    exact (show 1 / (2 * s) * backwardCaloricAt n T lam x₀ x t * ‖x - x₀‖ ≤ B₁ by
      dsimp [B₁, B₀, s]; gcongr).trans (le_max_of_le_right (le_max_left _ _))
  · rw [laplacian_backwardCaloricAt hs x₀ x, abs_mul, abs_of_pos (backwardCaloricAt_pos hs x₀ x)]
    have hr := hΩR x hx
    have hc : |‖x - x₀‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)| ≤
        R ^ 2 / (4 * s ^ 2) + (n : ℝ) / (2 * s) :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; gcongr)
    exact (mul_le_mul hc (backwardCaloricAt_le hs x₀ x) (backwardCaloricAt_pos hs x₀ x).le
      (by positivity)).trans (le_max_of_le_right (le_max_right _ _))

/-- Multiplying an `L²(Ω)` function by a bounded measurable weight stays in `L²(Ω)`. -/
theorem memLp_mul_bounded {f ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ M) :
    MemLp (fun x ↦ f x * ψ x) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine (hf.const_mul M).mono (hf.aestronglyMeasurable.mul hψm)
    (ae_restrict_mem Ω.isOpen.measurableSet |>.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hψM x hx) (abs_nonneg _)

/-- Product of two `L²(Ω)` functions with a bounded measurable weight is integrable on `Ω`. -/
theorem integrable_mul_mul_bounded {a b ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha : MemLp a 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hb : MemLp b 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ M) :
    Integrable (fun x ↦ a x * b x * ψ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ((memLp_mul_bounded ha hψm hM hψM).integrable_mul hb).congr
    (.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)

/-- Norm-squared of an `L²(Ω)` function times a bounded measurable weight is integrable on `Ω`. -/
theorem integrable_norm_sq_mul_bounded {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin n) → F} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {M : ℝ} (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ M) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * ψ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf |>.const_mul M).mono'
    ((hf.aestronglyMeasurable.norm.pow 2).mul hψm)
    (ae_restrict_mem Ω.isOpen.measurableSet |>.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hψM x hx) (sq_nonneg _)

/-- Continuous family of bounded multiplication operators realizing `backwardCaloricAt` on
`L²(Ω; F)` across `[a, b]`. -/
theorem exists_continuous_backwardCaloricOp
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (T lam a b : ℝ) (hab : a ≤ b)
    (hb : 0 < T - b + lam) (x₀ : EuclideanSpace ℝ (Fin n))
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    ∃ (M : ℝ) (_ : 0 ≤ M)
      (G_op : ℝ → Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
        Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      Continuous G_op ∧ (∀ τ, ‖G_op τ‖ ≤ M) ∧
      (∀ τ ∈ Icc a b, ∀ u v : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        ⟪u, G_op τ v⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x τ * ⟪u x, v x⟫_ℝ) := by
  let δ := (T - b + lam) / 2; have hδ : 0 < δ := half_pos hb
  let a' := a - δ; let b' := b + δ
  have hab' : a' ≤ b' := by dsimp [a', b']; linarith
  obtain ⟨M, hM, hG, hdG, hTay⟩ := exists_uniform_taylor_backwardCaloricAt
    (T := T) (lam := lam) hΩ (a := a') (b := b') (by dsimp [b', δ]; linarith) x₀
  let cl : ℝ → ℝ := fun τ ↦ max a' (min τ b')
  have hcl_mem : ∀ τ, cl τ ∈ Icc a' b' := fun τ ↦ ⟨le_max_left _ _, max_le hab' (min_le_right _ _)⟩
  have hcl_eq : ∀ τ ∈ Icc a' b', cl τ = τ := fun τ hτ ↦ by
    dsimp only [cl]; rw [min_eq_left hτ.2, max_eq_right hτ.1]
  let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ backwardCaloricAt n T lam x₀ x (cl τ)
  have hwm : ∀ τ, AEStronglyMeasurable (w τ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun τ ↦
    (contDiff_backwardCaloricAt n T lam x₀ (cl τ)).continuous.aestronglyMeasurable
  have hwM : ∀ τ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |w τ x| ≤ M :=
    fun τ x hx ↦ hG (cl τ) (hcl_mem τ) x hx
  have hMfn : ∀ _ : ℝ, 0 ≤ M := fun _ ↦ hM
  have hop_cont : ContinuousOn (fun τ ↦ lpMulL (F := F) Ω (w τ) (hwm τ) (hMfn τ) (hwM τ))
      (Icc a b) := fun t₀ ht₀ ↦ by
    have ht₀' : t₀ ∈ Icc a' b' := ⟨by dsimp [a']; linarith [ht₀.1], by dsimp [b']; linarith [ht₀.2]⟩
    have hC : ∀ᶠ τ in 𝓝 t₀, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |w τ x - w t₀ x - (τ - t₀) * deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t₀| ≤
          M * (τ - t₀) ^ 2 :=
      Filter.mem_of_superset ((isOpen_Ioo (a := a') (b := b')).mem_nhds
          ⟨by dsimp [a']; linarith [ht₀.1], by dsimp [b']; linarith [ht₀.2]⟩)
        fun τ hτ x hx ↦ by
          have hτ' : τ ∈ Icc a' b' := Ioo_subset_Icc_self hτ
          dsimp only [w]
          rw [hcl_eq τ hτ', hcl_eq t₀ ht₀']
          exact hTay t₀ ht₀' τ hτ' x hx
    exact (hasDerivAt_lpMulL (F := F) Ω w
      (fun x ↦ deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t₀) hwm
      (aesm_deriv_backwardCaloricAt (by linarith [ht₀.2]) x₀)
      (fun _ ↦ M) hMfn hwM hM (fun x hx ↦ hdG t₀ ht₀' x hx) hC).continuousAt.continuousWithinAt
  let cl_ab : ℝ → ℝ := fun τ ↦ max a (min τ b)
  refine ⟨M, hM, fun τ ↦ lpMulL (F := F) Ω (w (cl_ab τ)) (hwm (cl_ab τ)) (hMfn (cl_ab τ))
      (hwM (cl_ab τ)),
    hop_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (fun τ ↦ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩),
    fun τ ↦ norm_lpMulL_le Ω (w (cl_ab τ)) (hwm (cl_ab τ)) (hMfn (cl_ab τ)) (hwM (cl_ab τ)),
    fun τ hτ u v ↦ ?_⟩
  have hcl_ab : cl_ab τ = τ := by dsimp only [cl_ab]; rw [min_eq_left hτ.2, max_eq_right hτ.1]
  have hcl_tau : cl (cl_ab τ) = τ := by
    rw [hcl_ab]
    exact hcl_eq τ ⟨by dsimp [a']; linarith [hτ.1], by dsimp [b']; linarith [hτ.2]⟩
  rw [inner_lpMulL_eq_integral]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [w]; rw [hcl_tau])

/-- Time derivative of `τ ↦ ∫_Ω backwardCaloricAt(τ) ‖g(τ)‖²` for differentiable `g : ℝ → L²`. -/
theorem hasDerivAt_integral_backwardCaloric
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (T lam t : ℝ) (hs : 0 < T - t + lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : ℝ → Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {g' : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hg : HasDerivAt g g' t) :
    HasDerivAt
      (fun τ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x τ * ‖g τ x‖ ^ 2)
      (2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x t * ⟪g' x, g t x⟫_ℝ) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t * ‖g t x‖ ^ 2) t := by
  let δ := (T - t + lam) / 2; have hδ : 0 < δ := half_pos hs
  let a' := t - δ; let b' := t + δ
  have hab' : a' ≤ b' := by dsimp [a', b']; linarith
  obtain ⟨M, hM, hG, hdG, hTay⟩ := exists_uniform_taylor_backwardCaloricAt
    (T := T) (lam := lam) hΩ (a := a') (b := b') (by dsimp [b', δ]; linarith) x₀
  let cl : ℝ → ℝ := fun τ ↦ max a' (min τ b')
  have hcl_mem : ∀ τ, cl τ ∈ Icc a' b' := fun τ ↦ ⟨le_max_left _ _, max_le hab' (min_le_right _ _)⟩
  have hcl_eq : ∀ τ ∈ Icc a' b', cl τ = τ := fun τ hτ ↦ by
    dsimp only [cl]; rw [min_eq_left hτ.2, max_eq_right hτ.1]
  have ht_ab : t ∈ Icc a' b' := ⟨by dsimp [a']; linarith, by dsimp [b']; linarith⟩
  let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ backwardCaloricAt n T lam x₀ x (cl τ)
  have hnhd : Ioo a' b' ∈ 𝓝 t :=
    (isOpen_Ioo (a := a') (b := b')).mem_nhds ⟨by dsimp [a']; linarith, by dsimp [b']; linarith⟩
  have hC : ∀ᶠ τ in 𝓝 t, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |w τ x - w t x - (τ - t) * deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t| ≤
        M * (τ - t) ^ 2 :=
    Filter.mem_of_superset hnhd fun τ hτ x hx ↦ by
      have hτ' : τ ∈ Icc a' b' := Ioo_subset_Icc_self hτ
      dsimp only [w]
      rw [hcl_eq τ hτ', hcl_eq t ht_ab]
      exact hTay t ht_ab τ hτ' x hx
  have hraw := hasDerivAt_integral_inner_weight Ω g g' w
    (fun x ↦ deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t) hg
    (fun τ ↦ (contDiff_backwardCaloricAt n T lam x₀ (cl τ)).continuous.aestronglyMeasurable)
    (aesm_deriv_backwardCaloricAt hs x₀) (fun _ ↦ M) (fun _ ↦ hM)
    (fun τ x hx ↦ hG (cl τ) (hcl_mem τ) x hx) hM (fun x hx ↦ hdG t ht_ab x hx) hC
  rw [show (fun x ↦ w t x * ⟪g' x, g t x⟫_ℝ) =
      fun x ↦ backwardCaloricAt n T lam x₀ x t * ⟪g' x, g t x⟫_ℝ from
    funext fun x ↦ by dsimp only [w]; rw [hcl_eq t ht_ab]] at hraw
  refine hraw.congr_of_eventuallyEq (Filter.mem_of_superset hnhd fun τ hτ ↦ ?_)
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only [w]; rw [hcl_eq τ (Ioo_subset_Icc_self hτ)])

private lemma continuousOn_inner_backwardCaloricAt
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v : ℝ → Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {s : Set ℝ} (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (hs : ∀ t ∈ s, 0 < T - t + lam) :
    ContinuousOn (fun t ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      backwardCaloricAt n T lam x₀ x t * ⟪u t x, v t x⟫_ℝ) s := by
  intro t₀ ht₀
  let δ := (T - t₀ + lam) / 2; have hδ : 0 < δ := half_pos (hs t₀ ht₀)
  obtain ⟨_, _, G_op, hG_cont, _, hG_in⟩ := exists_continuous_backwardCaloricOp hΩ T lam
    (t₀ - δ) (t₀ + δ) (by linarith) (by dsimp [δ]; linarith [hs t₀ ht₀]) x₀ F
  have hIcc : Icc (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ := Filter.mem_of_superset
    ((isOpen_Ioo (a := t₀ - δ) (b := t₀ + δ)).mem_nhds ⟨by linarith, by linarith⟩)
    Ioo_subset_Icc_self
  refine ((hu t₀ ht₀).inner ((hG_cont.continuousAt.continuousWithinAt).clm_apply
    (hv t₀ ht₀))).congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
      (Filter.mem_of_superset hIcc fun τ hτ ↦ (hG_in τ hτ (u τ) (v τ)).symm))
    (hG_in t₀ ⟨by linarith, by linarith⟩ (u t₀) (v t₀)).symm

/-- Express `weightedDirichlet` via any `W^{1,2}_0(Ω)` lift `w` with `valueL w = u t`. -/
theorem weightedDirichlet_eq_integral_of_valueL_eq {T lam : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} {t : ℝ}
    {w : TauCeti.W1p0 volume Ω 2} (hw : TauCeti.W1p0.valueL w = u t) :
    weightedDirichlet Ω T lam x₀ u t =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x t := by
  have hg : TauCeti.W1p.gradient (dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) := by
    rw [dirichletHeatLift_eq_of_valueL_eq Ω hw]
  rw [weightedDirichlet_def]
  exact (show ∀ g₁ g₂ : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))), g₁ = g₂ →
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖g₁ x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖g₂ x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t by
    rintro _ _ rfl; rfl) _ _ hg

end Helpers

/-! ### Continuity of Weighted Functionals -/

section Continuity

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Continuity of `weightedEnergy` along any `L²(Ω)`-continuous curve where `0 < T - t + lam`. -/
theorem continuousOn_weightedEnergy (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {T lam : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {s : Set ℝ} (hu : ContinuousOn u s) (hs : ∀ t ∈ s, 0 < T - t + lam) :
    ContinuousOn (weightedEnergy Ω T lam x₀ u) s := by
  refine (continuousOn_inner_backwardCaloricAt hΩ x₀ hu hu hs).congr fun t _ ↦ ?_
  rw [weightedEnergy_def]
  exact integral_congr_ae (.of_forall fun x ↦
    ((congrArg (backwardCaloricAt n T lam x₀ x t * ·)
      ((real_inner_self_eq_norm_sq _).trans (real_norm_sq_eq _))).trans (mul_comm _ _)).symm)

/-- Continuity of `weightedDirichlet` when `u` admits a continuous `W^{1,2}_0(Ω)` lift `uV`. -/
theorem continuousOn_weightedDirichlet_of_lift
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {uV : ℝ → TauCeti.W1p0 volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {s : Set ℝ} (huV : ContinuousOn uV s)
    (hval : ∀ t ∈ s, TauCeti.W1p0.valueL (uV t) = u t) (hs : ∀ t ∈ s, 0 < T - t + lam) :
    ContinuousOn (weightedDirichlet Ω T lam x₀ u) s := by
  have hg := (w1p0GradL Ω).continuous.comp_continuousOn huV
  refine (continuousOn_inner_backwardCaloricAt hΩ x₀ hg hg hs).congr fun t ht ↦ ?_
  rw [weightedDirichlet_eq_integral_of_valueL_eq x₀ (hval t ht)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only [Function.comp_def]; rw [w1p0GradL_apply, real_inner_self_eq_norm_sq, mul_comm])

/-- Continuity of `weightedDirichlet` on `(0, T]` for any weak solution of (2.1). -/
theorem continuousOn_weightedDirichlet_of_isInhomogeneousHeatSolution
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsInhomogeneousHeatSolution Ω T f u) :
    ContinuousOn (weightedDirichlet Ω T lam x₀ u) (Ioc 0 T) :=
  let hw := (isInhomogeneousHeatSolution_iff Ω T f u).1 hu
  continuousOn_weightedDirichlet_of_lift hΩ x₀ (continuousOn_dirichletHeatLift_Ioc hΩ hw)
    (valueL_dirichletHeatLift_eq_on_Ioc hΩ hw) fun t ht ↦ by linarith [ht.2]

/-- Continuity of `weightedFrequency` along a nonvanishing `W^{1,2}_0(Ω)` lift. -/
theorem continuousOn_weightedFrequency_of_lift
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {uV : ℝ → TauCeti.W1p0 volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {s : Set ℝ} (huV : ContinuousOn uV s)
    (hval : ∀ t ∈ s, TauCeti.W1p0.valueL (uV t) = u t) (hne : ∀ t ∈ s, u t ≠ 0)
    (hs : ∀ t ∈ s, 0 < T - t + lam) :
    ContinuousOn (weightedFrequency Ω T lam x₀ u) s := by
  have hu_cont : ContinuousOn u s :=
    (TauCeti.W1p0.valueL.continuous.comp_continuousOn huV).congr fun t ht ↦ (hval t ht).symm
  refine ((continuousOn_weightedDirichlet_of_lift hΩ x₀ huV hval hs).div
    (continuousOn_weightedEnergy hΩ x₀ hu_cont hs) fun t ht ↦
      (weightedEnergy_pos_of_ne_zero Ω (hs t ht) x₀ (hne t ht)).ne').congr fun t _ ↦ ?_
  dsimp only [Pi.div_apply]; exact weightedFrequency_def Ω T lam x₀ u t

/-- Continuity of `weightedFrequency` on any nonvanishing subset `s ⊆ (0, T]` for any weak
solution of (2.1). -/
theorem continuousOn_weightedFrequency_of_isInhomogeneousHeatSolution
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsInhomogeneousHeatSolution Ω T f u) {s : Set ℝ} (hs : s ⊆ Ioc 0 T)
    (hne : ∀ t ∈ s, u t ≠ 0) :
    ContinuousOn (weightedFrequency Ω T lam x₀ u) s :=
  let hw := (isInhomogeneousHeatSolution_iff Ω T f u).1 hu
  continuousOn_weightedFrequency_of_lift hΩ x₀ ((continuousOn_dirichletHeatLift_Ioc hΩ hw).mono hs)
    (fun t ht ↦ valueL_dirichletHeatLift_eq_on_Ioc hΩ hw t (hs ht)) hne
    fun t ht ↦ by linarith [(hs ht).2]

/-- Continuity of `t ↦ ∫ x in Ω, (u t x) * (f t x) * backwardCaloricAt n T lam x₀ x t`. -/
theorem continuousOn_integral_mul_backwardCaloricAt
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    {u f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {s : Set ℝ} (hu : ContinuousOn u s) (hf : ContinuousOn f s)
    (hs : ∀ t ∈ s, 0 < T - t + lam) :
    ContinuousOn (fun t ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (u t x) * (f t x) * backwardCaloricAt n T lam x₀ x t) s := by
  refine (continuousOn_inner_backwardCaloricAt hΩ x₀ hu hf hs).congr fun t _ ↦ ?_
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; simp only [RCLike.inner_apply, conj_trivial]; ring)

/-- Continuity of `t ↦ ∫ x in Ω, (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t`. -/
theorem continuousOn_integral_sq_backwardCaloricAt
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {s : Set ℝ} (hf : ContinuousOn f s) (hs : ∀ t ∈ s, 0 < T - t + lam) :
    ContinuousOn (fun t ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) s := by
  simpa only [sq] using continuousOn_integral_mul_backwardCaloricAt hΩ x₀ hf hf hs

end Continuity

/-! ### `C¹` Lemma 1(i): Logarithmic Derivative of `H_λ` -/

section Lemma1PartI

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Linear extension of a function differentiable within `(0, T]` at `t ∈ (0, T]` to a function
differentiable at `t` agreeing on `(0, T]`. -/
theorem hasDerivAt_extension_of_hasDerivWithinAt_Ioc {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {T t : ℝ} {φ : ℝ → F} {v : F}
    (ht : t ∈ Ioc 0 T) (hderiv : HasDerivWithinAt φ v (Ioc 0 T) t) :
    ∃ φtilde : ℝ → F, (∀ τ ∈ Ioc 0 T, φtilde τ = φ τ) ∧ HasDerivAt φtilde v t := by
  by_cases hlt : t < T
  · exact ⟨φ, fun _ _ ↦ rfl, hderiv.hasFDerivWithinAt.hasFDerivAt
      (Filter.mem_of_superset ((isOpen_Ioo (a := (0 : ℝ)) (b := T)).mem_nhds ⟨ht.1, hlt⟩)
        Ioo_subset_Ioc_self)⟩
  · have htT : t = T := le_antisymm ht.2 (not_lt.mp hlt); subst htT
    let φtilde : ℝ → F := fun τ ↦ if τ ≤ t then φ τ else φ t + (τ - t) • v
    have hIic : HasDerivWithinAt φtilde v (Iic t) t := by
      have hsub : Ioc 0 t ∈ 𝓝[≤] t := by
        rw [show Ioc 0 t = Iic t ∩ Ioi 0 from by ext x; simp [and_comm]]
        exact inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds ht.1)
      refine HasFDerivWithinAt.of_isLittleOTVS ?_
      exact (hderiv.hasFDerivWithinAt.mono_of_mem_nhdsWithin hsub).isLittleOTVS.congr'
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ by
          simp [φtilde, mem_Iic.mp hτ]) .rfl
    have hIci : HasDerivWithinAt φtilde v (Ici t) t := by
      refine HasFDerivWithinAt.of_isLittleOTVS ?_
      refine (Asymptotics.IsLittleOTVS.zero (fun τ : ℝ ↦ τ - t) (𝓝[≥] t)).congr'
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_) .rfl
      rcases eq_or_lt_of_le (mem_Ici.mp hτ) with rfl | hgt
      · simp [φtilde]
      · dsimp only [φtilde]
        rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le_of_gt hgt)),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
          ContinuousLinearMap.toSpanSingleton_apply, Pi.zero_apply]
        abel_nf
    refine ⟨φtilde, fun τ hτ ↦ by simp [φtilde, hτ.2], ?_⟩
    change HasFDerivAt φtilde (ContinuousLinearMap.toSpanSingleton ℝ v) t
    rw [← hasFDerivWithinAt_univ, ← Iic_union_Ici]
    exact hIic.hasFDerivWithinAt.union hIci.hasFDerivWithinAt

/-- `L²` inner product against `valueL (w1p0ContDiffSMulL ... w)`. -/
theorem inner_valueL_w1p0ContDiffSMulL {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ≤ M)
    (a : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (w : TauCeti.W1p0 volume Ω 2) :
    ⟪a, TauCeti.W1p0.valueL (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM w)⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ψ x * (a x * TauCeti.W1p0.valueL w x) := by
  rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [value_w1p0ContDiffSMulL_ae Ω 2 ψ hψ hM hψM hgradM w] with x hv
  simp only [TauCeti.W1p0.valueL_apply, hv, RCLike.inner_apply, conj_trivial]; ring

private lemma scalar_energy_deriv {a b c d e : ℝ}
    (h1 : a + (b - (1 / 2 : ℝ) * c) = d) (h2 : e = -c) : 2 * d - 2 * b = 2 * a + e := by
  linarith

private lemma inner_grad_w1p0ContDiffSMulL_sq {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ≤ M)
    (hΔM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |Δ ψ x| ≤ M)
    (w : TauCeti.W1p0 volume Ω 2) :
    ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2),
      TauCeti.W1p.gradient (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM w :
        TauCeti.W1p volume Ω 2)⟫_ℝ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 * ψ x) -
        (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p0.valueL w x) ^ 2 * Δ ψ x := by
  have hibp := integral_ibp_w1p0_sq w (hψ.of_le (by simp)) hM hgradM hΔM
  have hi1 := integrable_norm_sq_mul_bounded
    (Lp.memLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)))
    hψ.continuous.aestronglyMeasurable hψM
  have hvec : MemLp (fun x ↦ TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x • ∇ ψ x)
      2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine MemLp.of_le ((Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2))).const_smul M)
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2))).smul
        ((hψ.of_le (by simp) : ContDiff ℝ 1 ψ).continuous_gradient
          one_ne_zero).aestronglyMeasurable)
      (ae_restrict_mem Ω.isOpen.measurableSet |>.mono fun x hx ↦ ?_)
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left (hgradM x hx) (abs_nonneg _) |>.trans_eq (mul_comm _ _)
  have hi2 : Integrable (fun x ↦ TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
      ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine (MeasureTheory.L2.integrable_inner
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))
      (hvec.toLp (fun x ↦ TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x • ∇ ψ x))).congr ?_
    filter_upwards [hvec.coeFn_toLp] with x hx
    rw [hx, real_inner_smul_right, real_inner_comm]
  have hae : (fun x ↦ ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM w :
          TauCeti.W1p volume Ω 2) x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 * ψ x +
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
          ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ := by
    filter_upwards [gradient_w1p0ContDiffSMulL_ae Ω 2 ψ hψ hM hψM hgradM w] with x hg
    simp only [hg, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have lhs_eq :
      ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM w :
          TauCeti.W1p volume Ω 2)⟫_ℝ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 * ψ x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
            ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ :=
    (MeasureTheory.L2.inner_def _ _).trans ((integral_congr_ae hae).trans (integral_add hi1 hi2))
  have hval : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x ^ 2 * Δ ψ x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (TauCeti.W1p0.valueL w x) ^ 2 * Δ ψ x :=
    integral_congr_ae (.of_forall fun x ↦ by simp only [TauCeti.W1p0.valueL_apply])
  linarith [lhs_eq, hibp, hval]

private lemma hasDerivAt_weightedEnergy_aux
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (T lam t : ℝ) (hs : 0 < T - t + lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {uV : ℝ → TauCeti.W1p0 volume Ω 2}
    {w' : TauCeti.W1p0 volume Ω 2}
    {ft : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hderiv : HasDerivAt uV w' t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL w', TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪ft, TauCeti.W1p0.valueL v⟫_ℝ) :
    HasDerivAt
      (fun τ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (TauCeti.W1p0.valueL (uV τ) x) ^ 2 * backwardCaloricAt n T lam x₀ x τ)
      (2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p0.valueL (uV t) x) * (ft x) * backwardCaloricAt n T lam x₀ x t) -
        2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            backwardCaloricAt n T lam x₀ x t) t := by
  have hdv : HasDerivAt
      (fun τ ↦ TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) (uV τ))
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) w') t :=
    hasDerivAt_clm_comp (A := TauCeti.W1p0 volume Ω 2)
      (B := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) hderiv
  have hraw := hasDerivAt_integral_backwardCaloric hΩ T lam t hs x₀ hdv
  have hraw' : HasDerivAt
      (fun τ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (TauCeti.W1p0.valueL (uV τ) x) ^ 2 * backwardCaloricAt n T lam x₀ x τ)
      (2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x t *
            ⟪TauCeti.W1p0.valueL w' x, TauCeti.W1p0.valueL (uV t) x⟫_ℝ) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t *
            ‖TauCeti.W1p0.valueL (uV t) x‖ ^ 2) t :=
    hraw.congr_of_eventuallyEq (.of_forall fun τ ↦
      integral_congr_ae (.of_forall fun x ↦
        (congrArg (· * backwardCaloricAt n T lam x₀ x τ)
          (real_norm_sq_eq _).symm).trans (mul_comm _ _)))
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ backwardCaloricAt n T lam x₀ x t
  have hψ : ContDiff ℝ ∞ ψ := contDiff_backwardCaloricAt n T lam x₀ t
  obtain ⟨M, hM, hψM, hgradM, hΔM⟩ := exists_backwardCaloricAt_spatial_bounds hΩ hs x₀
  have hpde_v := hpde (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM (uV t))
  have hv1 := inner_valueL_w1p0ContDiffSMulL hψ hM hψM hgradM (TauCeti.W1p0.valueL w') (uV t)
  have hv3 := inner_valueL_w1p0ContDiffSMulL hψ hM hψM hgradM ft (uV t)
  have hv2 := inner_grad_w1p0ContDiffSMulL_sq hψ hM hψM hgradM hΔM (uV t)
  have hzero_heat : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t * ‖TauCeti.W1p0.valueL (uV t) x‖ ^ 2 =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (TauCeti.W1p0.valueL (uV t) x) ^ 2 * Δ ψ x :=
    (integral_congr_ae (.of_forall fun x ↦
      (congrArg₂ (· * ·)
        (eq_neg_of_add_eq_zero_left (hasDerivAt_add_laplacian_backwardCaloricAt_eq_zero hs x₀ x))
        (real_norm_sq_eq _)).trans
        ((neg_mul _ _).trans (congrArg Neg.neg (mul_comm _ _))))).trans
      (integral_neg _)
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), backwardCaloricAt n T lam x₀ x t *
      ⟪TauCeti.W1p0.valueL w' x, TauCeti.W1p0.valueL (uV t) x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ψ x * (TauCeti.W1p0.valueL w' x * TauCeti.W1p0.valueL (uV t) x) :=
    integral_congr_ae (.of_forall fun x ↦
      congrArg (ψ x * ·) (real_inner_mul _ _))
  have h3 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ψ x * (ft x * TauCeti.W1p0.valueL (uV t) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (TauCeti.W1p0.valueL (uV t) x) * (ft x) * backwardCaloricAt n T lam x₀ x t :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only [ψ]; ring)
  have hv2' : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x t) -
      (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (TauCeti.W1p0.valueL (uV t) x) ^ 2 * Δ ψ x =
      ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM (uV t) :
          TauCeti.W1p volume Ω 2)⟫_ℝ := hv2.symm
  have hsum : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x t *
          ⟪TauCeti.W1p0.valueL w' x, TauCeti.W1p0.valueL (uV t) x⟫_ℝ) +
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            backwardCaloricAt n T lam x₀ x t) -
        (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p0.valueL (uV t) x) ^ 2 * Δ ψ x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (TauCeti.W1p0.valueL (uV t) x) * (ft x) * backwardCaloricAt n T lam x₀ x t :=
    (congrArg₂ (· + ·) (h1.trans hv1.symm) hv2').trans (hpde_v.trans (hv3.trans h3))
  exact hraw'.congr_deriv (scalar_energy_deriv hsum hzero_heat).symm

/-- **Lemma 1(i), `HasDerivWithinAt` of `H_λ` on `(0, T]`** including the right endpoint `t = T`. -/
theorem hasDerivWithinAt_weightedEnergy (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {T lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hderiv : HasDerivWithinAt uV (uV' t) (Ioc 0 T) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    HasDerivWithinAt (weightedEnergy Ω T lam x₀ u)
      (2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (u t x) * (f t x) * backwardCaloricAt n T lam x₀ x t) -
        2 * weightedDirichlet Ω T lam x₀ u t) (Ioc 0 T) t := by
  obtain ⟨uVtilde, heq, htilde⟩ := hasDerivAt_extension_of_hasDerivWithinAt_Ioc ht hderiv
  have htu : uVtilde t = uV t := heq t ht
  have hgrad : TauCeti.W1p.gradient (uVtilde t : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) :=
    congrArg (fun z : TauCeti.W1p0 volume Ω 2 ↦
      TauCeti.W1p.gradient (z : TauCeti.W1p volume Ω 2)) htu
  have hpde_tilde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uVtilde t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ := fun v ↦
    (congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪g, TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ) hgrad).trans (hpde v)
  have hraw := hasDerivAt_weightedEnergy_aux hΩ T lam t (by linarith [ht.2]) x₀ htilde hpde_tilde
  have hfn : (fun τ ↦ weightedEnergy Ω T lam x₀ u τ) =ᶠ[𝓝[Ioc 0 T] t]
      fun τ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (TauCeti.W1p0.valueL (uVtilde τ) x) ^ 2 * backwardCaloricAt n T lam x₀ x τ :=
    eventually_nhdsWithin_of_forall fun τ hτ ↦ by
      dsimp only
      have htuτ : TauCeti.W1p0.valueL (uVtilde τ) = u τ :=
        (congrArg TauCeti.W1p0.valueL (heq τ hτ)).trans (hval τ hτ)
      rw [htuτ]
      exact weightedEnergy_def Ω T lam x₀ u τ
  have hvt : TauCeti.W1p0.valueL (uVtilde t) = u t :=
    (congrArg TauCeti.W1p0.valueL htu).trans (hval t ht)
  have hDt : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient (uVtilde t : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x t =
      weightedDirichlet Ω T lam x₀ u t :=
    (congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖g x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t) hgrad).trans
      (weightedDirichlet_eq_integral_of_valueL_eq x₀ (hval t ht)).symm
  have hder :
      2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p0.valueL (uVtilde t) x) * (f t x) * backwardCaloricAt n T lam x₀ x t) -
        2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (uVtilde t : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            backwardCaloricAt n T lam x₀ x t) =
      2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (u t x) * (f t x) * backwardCaloricAt n T lam x₀ x t) -
        2 * weightedDirichlet Ω T lam x₀ u t := by
    rw [hvt, hDt]
  exact (hraw.hasDerivWithinAt.congr_of_eventuallyEq hfn (hfn.self_of_nhdsWithin ht)).congr_deriv
    hder

/-- **Lemma 1(i), `HasDerivAt` of `H_λ` on `(0, T)`** for a `C¹` trajectory `uV` solving the weak
inhomogeneous Dirichlet heat equation. -/
theorem hasDerivAt_weightedEnergy (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {T lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hderiv : HasDerivAt uV (uV' t) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    HasDerivAt (weightedEnergy Ω T lam x₀ u)
      (2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (u t x) * (f t x) * backwardCaloricAt n T lam x₀ x t) -
        2 * weightedDirichlet Ω T lam x₀ u t) t :=
  (hasDerivWithinAt_weightedEnergy hΩ hlam x₀ hval (Ioo_subset_Ioc_self ht)
    hderiv.hasFDerivAt.hasFDerivWithinAt hpde).hasDerivAt
    (Filter.mem_of_superset ((isOpen_Ioo (a := (0 : ℝ)) (b := T)).mem_nhds ht)
      Ioo_subset_Ioc_self)

/-- **`HasDerivWithinAt` of `log (H_λ)` on `(0, T]`** when `u t ≠ 0`. -/
theorem hasDerivWithinAt_log_weightedEnergy (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {T lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hut : u t ≠ 0) (hderiv : HasDerivWithinAt uV (uV' t) (Ioc 0 T) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    HasDerivWithinAt (fun τ ↦ Real.log (weightedEnergy Ω T lam x₀ u τ))
      (2 * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (u t x) * (f t x) * backwardCaloricAt n T lam x₀ x t) /
          weightedEnergy Ω T lam x₀ u t - weightedFrequency Ω T lam x₀ u t)) (Ioc 0 T) t := by
  have hHpos : 0 < weightedEnergy Ω T lam x₀ u t :=
    weightedEnergy_pos_of_ne_zero Ω (by linarith [ht.2]) x₀ hut
  refine ((hasDerivWithinAt_weightedEnergy hΩ hlam x₀ hval ht hderiv hpde).log
    hHpos.ne').congr_deriv (by rw [weightedFrequency_def]; ring)

/-- **`HasDerivAt` of `log (H_λ)` on `(0, T)`** when `u t ≠ 0`. -/
theorem hasDerivAt_log_weightedEnergy (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {T lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hut : u t ≠ 0) (hderiv : HasDerivAt uV (uV' t) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    HasDerivAt (fun τ ↦ Real.log (weightedEnergy Ω T lam x₀ u τ))
      (2 * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (u t x) * (f t x) * backwardCaloricAt n T lam x₀ x t) /
          weightedEnergy Ω T lam x₀ u t - weightedFrequency Ω T lam x₀ u t)) t :=
  (hasDerivWithinAt_log_weightedEnergy hΩ hlam x₀ hval (Ioo_subset_Ioc_self ht) hut
    hderiv.hasFDerivAt.hasFDerivWithinAt hpde).hasDerivAt
    (Filter.mem_of_superset ((isOpen_Ioo (a := (0 : ℝ)) (b := T)).mem_nhds ht) Ioo_subset_Ioc_self)

/-- **Lemma 1(i):** pointwise identity
`N_λ(t) = -(1/2) (d/dt) log H_λ(t) + (∫_Ω u f G_{λ, x₀}) / H_λ(t)` for `t ∈ (0, T)`. -/
theorem weightedFrequency_eq_neg_half_deriv_log
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hut : u t ≠ 0) (hderiv : HasDerivAt uV (uV' t) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    weightedFrequency Ω T lam x₀ u t =
      -(1 / 2 : ℝ) * deriv (fun τ ↦ Real.log (weightedEnergy Ω T lam x₀ u τ)) t +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (u t x) * (f t x) * backwardCaloricAt n T lam x₀ x t) /
          weightedEnergy Ω T lam x₀ u t := by
  rw [(hasDerivAt_log_weightedEnergy hΩ hlam x₀ hval ht hut hderiv hpde).deriv]; ring

/-- **Integrated Lemma 1(i) for `C¹` trajectories** on `[a, b] ⊆ (0, T]`. -/
theorem half_log_weightedEnergy_div_eq_integral
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (x₀ : EuclideanSpace ℝ (Fin n))
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ)
    (huV_cont : ContinuousOn uV (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hderiv : ∀ τ ∈ Ioo a b, HasDerivAt uV (uV' τ) τ)
    (hpde : ∀ τ ∈ Ioo a b, ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f τ, TauCeti.W1p0.valueL v⟫_ℝ)
    (hne : ∀ τ ∈ Icc a b, u τ ≠ 0) :
    (1 / 2 : ℝ) * Real.log (weightedEnergy Ω T lam x₀ u a / weightedEnergy Ω T lam x₀ u b) =
      ∫ τ in a..b, (weightedFrequency Ω T lam x₀ u τ -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ) := by
  have hsub_Ioc : Icc a b ⊆ Ioc 0 T := fun τ hτ ↦ ⟨lt_of_lt_of_le ha hτ.1, hτ.2.trans hb⟩
  have hsub_Ioo : Ioo a b ⊆ Ioo 0 T := fun τ hτ ↦ ⟨lt_trans ha hτ.1, hτ.2.trans_le hb⟩
  have hs : ∀ τ ∈ Icc a b, 0 < T - τ + lam := fun τ hτ ↦ by linarith [(hsub_Ioc hτ).2]
  have hu_cont : ContinuousOn u (Icc a b) :=
    (TauCeti.W1p0.valueL.continuous.comp_continuousOn huV_cont).congr
      fun τ hτ ↦ (hval τ (hsub_Ioc hτ)).symm
  have hH_cont := continuousOn_weightedEnergy hΩ x₀ hu_cont hs
  have hH_pos : ∀ τ ∈ Icc a b, 0 < weightedEnergy Ω T lam x₀ u τ := fun τ hτ ↦
    weightedEnergy_pos_of_ne_zero Ω (hs τ hτ) x₀ (hne τ hτ)
  have hN_cont := continuousOn_weightedFrequency_of_lift hΩ x₀ huV_cont
    (fun τ hτ ↦ hval τ (hsub_Ioc hτ)) hne hs
  have hint_cont : ContinuousOn (fun τ ↦ weightedFrequency Ω T lam x₀ u τ -
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ) (Icc a b) :=
    hN_cont.sub ((continuousOn_integral_mul_backwardCaloricAt hΩ x₀ hu_cont hf_cont hs).div
      hH_cont fun τ hτ ↦ (hH_pos τ hτ).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun τ hτ ↦ (hH_cont τ hτ).log (hH_pos τ hτ).ne')
    (fun τ hτ ↦ (hasDerivAt_log_weightedEnergy hΩ hlam x₀ hval (hsub_Ioo hτ)
      (hne τ (Ioo_subset_Icc_self hτ)) (hderiv τ hτ) (hpde τ hτ)).congr_deriv (by ring))
    ((hint_cont.const_mul (-2)).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [Real.log_div (hH_pos a ⟨le_rfl, hab⟩).ne' (hH_pos b ⟨hab, le_rfl⟩).ne']
  linarith

end Lemma1PartI

end Papers.arxiv_1707_07744

end
