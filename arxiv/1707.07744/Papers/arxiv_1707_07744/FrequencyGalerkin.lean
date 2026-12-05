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

public import Papers.arxiv_1707_07744.FrequencyEnergy

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Galerkin Weighted Convergence Helpers for Weak Heat Solutions

Weighted `L²` convergence and uniform approximation lemmas for `weightedEnergy`,
`weightedDirichlet`, and `weightedFrequency` along smooth finite-eigenmode Galerkin sequences of
weak solutions to (2.1), supporting the weak-solution passage in `FrequencyMonotonicity.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Weighted Galerkin Convergence Helpers -/

section GalerkinHelpers

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma real_norm_sq_eq (a : ℝ) : ‖a‖ ^ 2 = a ^ 2 :=
  Real.norm_eq_abs a ▸ sq_abs a

/-- A continuous curve `ℝ → F` belongs to `L²(Ioo a b)`. -/
theorem memLp_two_of_continuous_Ioo {F : Type*} [NormedAddCommGroup F] {a b : ℝ}
    {g : ℝ → F} (hg : Continuous g) : MemLp g 2 (volume.restrict (Ioo a b)) :=
  (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
    ((hg.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- Restriction of `L²((0, T))` convergence of continuous approximations to `(a, b) ⊆ (0, T)`. -/
theorem tendsto_l2_Ioo_subset {F : Type*} [NormedAddCommGroup F] {a b T : ℝ}
    (ha : 0 < a) (hb : b ≤ T) {fSeq : ℕ → ℝ → F} {f : ℝ → F}
    (hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T))) (hfSeq_cont : ∀ k, Continuous (fSeq k))
    (hf_L2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ t in Ioo a b, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf_L2
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun k ↦ setIntegral_mono_set ?_
    (.of_forall fun _ ↦ sq_nonneg _) (Ioo_subset_Ioo ha.le hb).eventuallySubset
  have hdiff := (memLp_two_of_continuous_Ioo (hfSeq_cont k)).sub hf_mem
  exact (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff

/-- `L²(Ioo a b)` Cauchy–Schwarz convergence `∫ |h_k| |g_k| → 0` when `‖h_k‖₂` is eventually bounded
and `‖g_k‖₂ → 0`. -/
theorem tendsto_Ioo_abs_mul_of_l2 {a b B : ℝ} {hSeq gSeq : ℕ → ℝ → ℝ}
    (hh_mem : ∀ k, MemLp (hSeq k) 2 (volume.restrict (Ioo a b)))
    (hg_mem : ∀ k, MemLp (gSeq k) 2 (volume.restrict (Ioo a b)))
    (hh_bd : ∀ᶠ k in atTop, ∫ t in Ioo a b, (hSeq k t) ^ 2 ≤ B)
    (hg_lim : Tendsto (fun k ↦ ∫ t in Ioo a b, (gSeq k t) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ t in Ioo a b, |hSeq k t| * |gSeq k t|) atTop (𝓝 0) := by
  let I : ℕ → ℝ := fun k ↦ ∫ t in Ioo a b, |hSeq k t| * |gSeq k t|
  have hI_sq : Tendsto (fun k ↦ (I k) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hg_lim.const_mul B)
      (.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hh_bd] with k hk
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (hh_mem k).norm (hg_mem k).norm
    simp only [Real.norm_eq_abs, sq_abs] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hk (integral_nonneg fun _ ↦ sq_nonneg _))
  have hI_sqrt : Tendsto (fun k ↦ Real.sqrt (I k ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hI_sq.sqrt
  refine hI_sqrt.congr' ?_
  filter_upwards with k
  dsimp only [I]
  exact Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Uniform convergence on `[a, b]` of backward-caloric weighted quadratic functionals
`∫_Ω G(t) ‖g_k(t)‖²` from uniform `L²(Ω)` convergence `g_k → g`. -/
theorem tendstoUniformlyOn_weighted_sq {T lam : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b M : ℝ} (hab : a ≤ b)
    (hM : 0 ≤ M)
    (G_op : ℝ → Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hG_bd : ∀ τ, ‖G_op τ‖ ≤ M)
    (hG_in : ∀ τ ∈ Icc a b, ∀ u v : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ⟪u, G_op τ v⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x τ * ⟪u x, v x⟫_ℝ)
    {gSeq : ℕ → ℝ → Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {g : ℝ → Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_unif : TendstoUniformlyOn gSeq g atTop (Icc a b)) :
    TendstoUniformlyOn
      (fun k t ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x t * ‖gSeq k t x‖ ^ 2)
      (fun t ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x t * ‖g t x‖ ^ 2)
      atTop (Icc a b) := by
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩ hg_cont.norm
  let U_bd := max ‖g tM‖ 1
  have hU_bd : ∀ t ∈ Icc a b, ‖g t‖ ≤ U_bd := fun t ht ↦ (htM ht).trans (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let K := M * (2 * U_bd + 1) + 1; have hK : 0 < K := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg_unif (min 1 (ε / K))
    (lt_min one_pos (div_pos hε hK))] with k hk t ht
  have hd : ‖g t - gSeq k t‖ < min 1 (ε / K) := by rw [← dist_eq_norm]; exact hk t ht
  have hgk_bd : ‖gSeq k t‖ ≤ U_bd + 1 :=
    calc ‖gSeq k t‖ = ‖g t - (g t - gSeq k t)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖g t‖ + ‖g t - gSeq k t‖ := norm_sub_le _ _
      _ ≤ U_bd + 1 := add_le_add (hU_bd t ht) (hd.le.trans (min_le_left _ _))
  have he1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x t * ‖g t x‖ ^ 2 = ⟪g t, G_op t (g t)⟫_ℝ := by
    rw [hG_in t ht]; exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq])
  have he2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x t * ‖gSeq k t x‖ ^ 2 = ⟪gSeq k t, G_op t (gSeq k t)⟫_ℝ := by
    rw [hG_in t ht]; exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq])
  have hsym : ⟪gSeq k t, G_op t (g t)⟫_ℝ = ⟪g t, G_op t (gSeq k t)⟫_ℝ := by
    rw [hG_in t ht, hG_in t ht]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [real_inner_comm])
  have hdiff : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x t * ‖g t x‖ ^ 2) -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x t * ‖gSeq k t x‖ ^ 2 =
      ⟪g t - gSeq k t, G_op t (g t)⟫_ℝ + ⟪gSeq k t, G_op t (g t - gSeq k t)⟫_ℝ := by
    rw [he1, he2, inner_sub_left, map_sub, inner_sub_right]; linarith [hsym]
  have h1 : |⟪g t - gSeq k t, G_op t (g t)⟫_ℝ| ≤ M * ‖g t‖ * ‖g t - gSeq k t‖ :=
    (abs_real_inner_le_norm _ _).trans (by
      calc ‖g t - gSeq k t‖ * ‖G_op t (g t)‖ ≤ ‖g t - gSeq k t‖ * (M * ‖g t‖) :=
            mul_le_mul_of_nonneg_left (((G_op t).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hG_bd t) (norm_nonneg _))) (norm_nonneg _)
        _ = M * ‖g t‖ * ‖g t - gSeq k t‖ := by ring)
  have h2 : |⟪gSeq k t, G_op t (g t - gSeq k t)⟫_ℝ| ≤ M * ‖gSeq k t‖ * ‖g t - gSeq k t‖ :=
    (abs_real_inner_le_norm _ _).trans (by
      calc ‖gSeq k t‖ * ‖G_op t (g t - gSeq k t)‖ ≤ ‖gSeq k t‖ * (M * ‖g t - gSeq k t‖) :=
            mul_le_mul_of_nonneg_left (((G_op t).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hG_bd t) (norm_nonneg _))) (norm_nonneg _)
        _ = M * ‖gSeq k t‖ * ‖g t - gSeq k t‖ := by ring)
  have hU1 : 0 ≤ 2 * U_bd + 1 := by dsimp [U_bd]; linarith [le_max_right ‖g tM‖ 1]
  rw [Real.dist_eq, hdiff]
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ M * (‖g t‖ + ‖gSeq k t‖) * ‖g t - gSeq k t‖ := by linarith [h1, h2]
    _ ≤ M * (2 * U_bd + 1) * ‖g t - gSeq k t‖ := by
        have hsum : ‖g t‖ + ‖gSeq k t‖ ≤ 2 * U_bd + 1 := by linarith [hU_bd t ht, hgk_bd]
        gcongr
    _ ≤ M * (2 * U_bd + 1) * (ε / K) :=
        mul_le_mul_of_nonneg_left (hd.le.trans (min_le_right 1 (ε / K))) (mul_nonneg hM hU1)
    _ < K * (ε / K) := mul_lt_mul_of_pos_right (by dsimp [K]; linarith) (div_pos hε hK)
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Uniform quotient convergence `I_k / H_k → I / H` on `s` given positive lower bounds on `H`
and `H_k`. -/
theorem tendstoUniformlyOn_div_of_lb {s : Set ℝ} {ISeq HSeq : ℕ → ℝ → ℝ} {I H : ℝ → ℝ}
    {I_bd c₀ : ℝ} (hc₀ : 0 < c₀) (hI_bd : ∀ t ∈ s, |I t| ≤ I_bd) (hH_lb : ∀ t ∈ s, c₀ ≤ H t)
    (hI_unif : TendstoUniformlyOn ISeq I atTop s) (hH_unif : TendstoUniformlyOn HSeq H atTop s)
    (hHk_lb : ∀ᶠ k in atTop, ∀ t ∈ s, c₀ / 2 ≤ HSeq k t) :
    TendstoUniformlyOn (fun k t ↦ ISeq k t / HSeq k t) (fun t ↦ I t / H t) atTop s := by
  by_cases hs : s.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hs
    have hI_nonneg : 0 ≤ I_bd := (abs_nonneg _).trans (hI_bd t₀ ht₀)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    let K := 2 / c₀ + 2 * I_bd / c₀ ^ 2 + 1; have hK : 0 < K := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hI_unif (ε / K) (div_pos hε hK),
      Metric.tendstoUniformlyOn_iff.mp hH_unif (ε / K) (div_pos hε hK), hHk_lb] with
      k hkI hkH hkHlb t ht
    have hHk_pos : 0 < HSeq k t := by linarith [hkHlb t ht, hc₀]
    have hH_pos : 0 < H t := by linarith [hH_lb t ht, hc₀]
    have h1 : |(I t - ISeq k t) / HSeq k t| ≤ (2 / c₀) * |I t - ISeq k t| := by
      rw [abs_div, abs_of_pos hHk_pos, div_eq_inv_mul]; gcongr
      rw [inv_le_iff_one_le_mul₀ hHk_pos]
      calc (1 : ℝ) = (2 / c₀) * (c₀ / 2) := by field_simp [hc₀.ne']
        _ ≤ (2 / c₀) * HSeq k t := mul_le_mul_of_nonneg_left (hkHlb t ht) (by positivity)
    have h2 : |I t * (HSeq k t - H t) / (H t * HSeq k t)| ≤
        (2 * I_bd / c₀ ^ 2) * |H t - HSeq k t| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hH_pos hHk_pos), abs_sub_comm]
      calc |I t| * |H t - HSeq k t| / (H t * HSeq k t)
          ≤ I_bd * |H t - HSeq k t| / (c₀ * (c₀ / 2)) := by
            gcongr; exacts [hI_bd t ht, hH_lb t ht, hkHlb t ht]
        _ = (2 * I_bd / c₀ ^ 2) * |H t - HSeq k t| := by field_simp [hc₀.ne']
    have hdI : |I t - ISeq k t| ≤ ε / K := (Real.dist_eq _ _ ▸ hkI t ht).le
    have hdH : |H t - HSeq k t| ≤ ε / K := (Real.dist_eq _ _ ▸ hkH t ht).le
    rw [Real.dist_eq, show I t / H t - ISeq k t / HSeq k t =
        (I t - ISeq k t) / HSeq k t + I t * (HSeq k t - H t) / (H t * HSeq k t) by
      field_simp [hH_pos.ne', hHk_pos.ne']; ring]
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ (2 / c₀) * |I t - ISeq k t| + (2 * I_bd / c₀ ^ 2) * |H t - HSeq k t| := add_le_add h1 h2
      _ ≤ (2 / c₀) * (ε / K) + (2 * I_bd / c₀ ^ 2) * (ε / K) := by gcongr
      _ < K * (ε / K) := by have hεK : 0 < ε / K := div_pos hε hK; dsimp [K]; linarith
      _ = ε := mul_div_cancel₀ ε hK.ne'
  · rw [not_nonempty_iff_eq_empty] at hs; subst hs
    rw [Metric.tendstoUniformlyOn_iff]; intro _ _; exact .of_forall fun _ _ h ↦ h.elim

/-- Packaged smooth finite-mode Galerkin approximation data and uniform weighted-functional
convergence on `[a, b] ⊆ (0, T]` for any nonvanishing weak solution of (2.1). -/
theorem galerkin_weighted_data
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (x₀ : EuclideanSpace ℝ (Fin n))
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsInhomogeneousHeatSolution Ω T f u) (hne : ∀ t ∈ Icc a b, u t ≠ 0) :
    ∃ (uVSeq uVDerivSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2)
      (fSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (M c₀ : ℝ)
      (G_op : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      0 ≤ M ∧ 0 < c₀ ∧ Continuous G_op ∧ (∀ τ, ‖G_op τ‖ ≤ M) ∧
      (∀ τ ∈ Icc a b, ∀ u₁ u₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        ⟪u₁, G_op τ u₂⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x τ * ⟪u₁ x, u₂ x⟫_ℝ) ∧
      (∀ k, Continuous (fSeq k)) ∧ (∀ k t, HasDerivAt (uVSeq k) (uVDerivSeq k t) t) ∧
      (∀ k t (v : TauCeti.W1p0 volume Ω 2),
        ⟪TauCeti.W1p0.valueL (uVDerivSeq k t), TauCeti.W1p0.valueL v⟫_ℝ +
          ⟪TauCeti.W1p.gradient (uVSeq k t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          ⟪fSeq k t, TauCeti.W1p0.valueL v⟫_ℝ) ∧
      MemLp f 2 (volume.restrict (Ioo a b)) ∧
      Tendsto (fun k ↦ ∫ t in Ioo a b, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun k t ↦ TauCeti.W1p0.valueL (uVSeq k t)) u atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, c₀ ≤ weightedEnergy Ω T lam x₀ u t) ∧
      (∀ᶠ k in atTop, ∀ t ∈ Icc a b, c₀ / 2 ≤ weightedEnergy Ω T lam x₀
        (fun t ↦ TauCeti.W1p0.valueL (uVSeq k t)) t) ∧
      (∀ᶠ k in atTop, ∀ t ∈ Icc a b, TauCeti.W1p0.valueL (uVSeq k t) ≠ 0) ∧
      TendstoUniformlyOn (fun k ↦ weightedEnergy Ω T lam x₀
        (fun t ↦ TauCeti.W1p0.valueL (uVSeq k t))) (weightedEnergy Ω T lam x₀ u) atTop (Icc a b) ∧
      TendstoUniformlyOn (fun k ↦ weightedFrequency Ω T lam x₀
        (fun t ↦ TauCeti.W1p0.valueL (uVSeq k t)))
        (weightedFrequency Ω T lam x₀ u) atTop (Icc a b) := by
  have hw := (isInhomogeneousHeatSolution_iff Ω T f u).1 hu
  have hw' := hw
  rw [isWeakDirichletHeatEvolution_iff] at hw'
  have hT := hw'.1
  have hu_cont := hw'.2.1
  have hf_mem := hw'.2.2.1
  have hsm := exists_smoothMode_approx_of_isWeakDirichletHeatEvolution hΩ hw
  let uVSeq := hsm.choose
  let hsm₁ := hsm.choose_spec
  let uVDerivSeq := hsm₁.choose
  let hsm₂ := hsm₁.choose_spec
  let fSeq := hsm₂.choose
  have hsm_props := hsm₂.choose_spec
  have hf_cont := hsm_props.1
  have huV_deriv := hsm_props.2.2.1
  have hpde_k := hsm_props.2.2.2.1
  have hf_L2 := hsm_props.2.2.2.2.1
  have hu_unif := hsm_props.2.2.2.2.2.1
  have huV_unif := hsm_props.2.2.2.2.2.2.1
  let uSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun k t ↦ TauCeti.W1p0.valueL (uVSeq k t)
  have hsub_Ioc : Icc a b ⊆ Ioc 0 T := fun τ hτ ↦ ⟨lt_of_lt_of_le ha hτ.1, hτ.2.trans hb⟩
  have hsub_Icc : Icc a b ⊆ Icc 0 T := hsub_Ioc.trans Ioc_subset_Icc_self
  have hs : ∀ τ ∈ Icc a b, 0 < T - τ + lam := fun τ hτ ↦ by linarith [(hsub_Ioc hτ).2]
  have hG_ex := exists_continuous_backwardCaloricOp hΩ T lam a b hab (by linarith) x₀ ℝ
  let M : ℝ := hG_ex.choose
  have hM : 0 ≤ M := hG_ex.choose_spec.1
  let G_op := hG_ex.choose_spec.2.choose
  have hG_sp := hG_ex.choose_spec.2.choose_spec
  have hG_cont := hG_sp.1
  have hG_bd := hG_sp.2.1
  have hG_in := hG_sp.2.2
  have hGV_ex := exists_continuous_backwardCaloricOp hΩ T lam a b hab (by linarith) x₀
    (EuclideanSpace ℝ (Fin n))
  let M' : ℝ := hGV_ex.choose
  have hM' : 0 ≤ M' := hGV_ex.choose_spec.1
  let G_opV := hGV_ex.choose_spec.2.choose
  have hGV_sp := hGV_ex.choose_spec.2.choose_spec
  have hGV_bd := hGV_sp.2.1
  have hGV_in := hGV_sp.2.2
  have hmin_ex := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab⟩⟩
    (continuousOn_weightedEnergy hΩ x₀ (hu_cont.mono hsub_Icc) hs)
  let t_min := hmin_ex.choose
  have ht_min : t_min ∈ Icc a b := hmin_ex.choose_spec.1
  have hmin := hmin_ex.choose_spec.2
  let c₀ := weightedEnergy Ω T lam x₀ u t_min
  have hc₀ : 0 < c₀ := weightedEnergy_pos_of_ne_zero Ω (hs t_min ht_min) x₀ (hne t_min ht_min)
  have hu_unif_ab : TendstoUniformlyOn uSeq u atTop (Icc a b) := hu_unif.mono hsub_Icc
  have hH_unif : TendstoUniformlyOn (fun k ↦ weightedEnergy Ω T lam x₀ (uSeq k))
      (weightedEnergy Ω T lam x₀ u) atTop (Icc a b) :=
    ((tendstoUniformlyOn_weighted_sq (T := T) (lam := lam) x₀ hab hM G_op hG_bd hG_in
      (hu_cont.mono hsub_Icc) hu_unif_ab).congr
      (.of_forall fun k t _ ↦ by
        rw [weightedEnergy_def]
        exact integral_congr_ae (.of_forall fun x ↦
          (mul_comm _ _).trans
            (congrArg (· * backwardCaloricAt n T lam x₀ x t) (real_norm_sq_eq _))))).congr_right
      (fun t _ ↦ by
        rw [weightedEnergy_def]
        exact integral_congr_ae (.of_forall fun x ↦
          (mul_comm _ _).trans
            (congrArg (· * backwardCaloricAt n T lam x₀ x t) (real_norm_sq_eq _))))
  have hH_k_lb : ∀ᶠ k in atTop, ∀ t ∈ Icc a b, c₀ / 2 ≤ weightedEnergy Ω T lam x₀ (uSeq k) t := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hH_unif (c₀ / 2) (half_pos hc₀)] with k hk t ht
    have hle : c₀ ≤ weightedEnergy Ω T lam x₀ u t := hmin ht
    have hd := hk t ht
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hne_k : ∀ᶠ k in atTop, ∀ t ∈ Icc a b, uSeq k t ≠ 0 :=
    hH_k_lb.mono fun k hk t ht h0 ↦ by
      have hpos : 0 < weightedEnergy Ω T lam x₀ (uSeq k) t := by linarith [hk t ht, hc₀]
      have hzero : weightedEnergy Ω T lam x₀ (uSeq k) t = 0 := by
        rw [weightedEnergy_def]
        exact (congrArg (fun g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (g x) ^ 2 * backwardCaloricAt n T lam x₀ x t) h0).trans
          (integral_eq_zero_of_ae (by
            filter_upwards [Lp.coeFn_zero ℝ 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
            rw [hx, Pi.zero_apply, zero_pow two_ne_zero, zero_mul]))
      linarith
  have hg_unif : TendstoUniformlyOn (fun k t ↦ w1p0GradL Ω (uVSeq k t))
      (fun t ↦ w1p0GradL Ω (dirichletHeatLift Ω u t)) atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    let Cg := max ‖w1p0GradL Ω‖ 1
    have hCg : 0 < Cg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have huV_ab : TendstoUniformlyOn uVSeq (dirichletHeatLift Ω u) atTop (Icc a b) :=
      (huV_unif a ⟨ha, hab.trans hb⟩).mono (Icc_subset_Icc_right hb)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huV_ab (ε / Cg) (div_pos hε hCg)] with
      k hk t ht
    have hdist : ‖dirichletHeatLift Ω u t - uVSeq k t‖ < ε / Cg := by
      have h1 := hk t ht
      rwa [dist_eq_norm] at h1
    rw [dist_eq_norm, ← map_sub]
    exact ((w1p0GradL Ω).le_opNorm _).trans_lt (calc
      ‖w1p0GradL Ω‖ * ‖dirichletHeatLift Ω u t - uVSeq k t‖ ≤
          Cg * ‖dirichletHeatLift Ω u t - uVSeq k t‖ := mul_le_mul_of_nonneg_right
            (le_max_left _ 1) (norm_nonneg _)
      _ < Cg * (ε / Cg) := mul_lt_mul_of_pos_left hdist hCg
      _ = ε := mul_div_cancel₀ ε hCg.ne')
  have hI_unif : TendstoUniformlyOn (fun k ↦ weightedDirichlet Ω T lam x₀ (uSeq k))
      (weightedDirichlet Ω T lam x₀ u) atTop (Icc a b) :=
    ((tendstoUniformlyOn_weighted_sq (T := T) (lam := lam) x₀ hab hM' G_opV hGV_bd hGV_in
      ((w1p0GradL Ω).continuous.comp_continuousOn ((continuousOn_dirichletHeatLift_Ioc hΩ
        ((isInhomogeneousHeatSolution_iff Ω T f u).1 hu)).mono hsub_Ioc)) hg_unif).congr
      (.of_forall fun k t _ ↦ by
        rw [weightedDirichlet_eq_integral_of_valueL_eq (T := T) (lam := lam)
          (u := uSeq k) x₀ rfl]
        exact integral_congr_ae (.of_forall fun x ↦
          (mul_comm _ _).trans (congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
            ‖g x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t)
            (w1p0GradL_apply (uVSeq k t)))))).congr_right
      (fun t _ ↦ by
        rw [weightedDirichlet_def]
        exact integral_congr_ae (.of_forall fun x ↦
          (mul_comm _ _).trans (congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
            ‖g x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t)
            (w1p0GradL_apply (dirichletHeatLift Ω u t)))))
  have htI_ex := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩
    ((continuousOn_weightedDirichlet_of_isInhomogeneousHeatSolution hΩ hlam x₀ hu).mono hsub_Ioc)
  have htI := htI_ex.choose_spec.2
  have hN_unif := ((tendstoUniformlyOn_div_of_lb hc₀ (fun t ht ↦ by
      rw [abs_of_nonneg (weightedDirichlet_nonneg Ω (hs t ht) x₀ u)]; exact htI ht)
    (fun t ht ↦ hmin ht) hI_unif hH_unif hH_k_lb).congr
    (.of_forall fun k t _ ↦ (weightedFrequency_def Ω T lam x₀ (uSeq k) t).symm)).congr_right
    (fun t _ ↦ (weightedFrequency_def Ω T lam x₀ u t).symm)
  refine ⟨uVSeq, uVDerivSeq, fSeq, M, c₀, G_op, ?_⟩
  exact ⟨hM, hc₀, hG_cont, hG_bd, hG_in, hf_cont, huV_deriv, hpde_k,
    hf_mem.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha.le hb) le_rfl),
    tendsto_l2_Ioo_subset ha hb hf_mem hf_cont hf_L2, hu_unif_ab, fun t ht ↦ hmin ht, hH_k_lb,
    hne_k, hH_unif, hN_unif⟩

/-- Integrability of `τ ↦ ⟪f τ, v τ⟫` on `(a, b)` for `f ∈ L²(a, b)` and bounded measurable `v`. -/
theorem integrable_Ioo_f_inner_v {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a b B : ℝ} {f v : ℝ → F} (hf_ab : MemLp f 2 (volume.restrict (Ioo a b)))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hv_bd : ∀ τ ∈ Ioo a b, ‖v τ‖ ≤ B) :
    Integrable (fun τ ↦ ⟪f τ, v τ⟫_ℝ) (volume.restrict (Ioo a b)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  refine ((hf_ab.integrable one_le_two).norm.const_mul B).mono'
    (hf_ab.aestronglyMeasurable.inner hv_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hv_bd τ hτ)
    (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- Integrability on `(a, b)` of `τ ↦ c τ * ∫_Ω (g τ x)² G(τ)` for continuous bounded `c` and
`g ∈ L²(a, b; L²(Ω))`. -/
theorem intervalIntegrable_weighted_sq_div {T lam a b c₀ M : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hc₀ : 0 < c₀)
    {G_op : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hG_cont : Continuous G_op) (hG_bd : ∀ τ, ‖G_op τ‖ ≤ M)
    (hG_in : ∀ τ ∈ Icc a b, ∀ u₁ u₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ⟪u₁, G_op τ u₂⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x τ * ⟪u₁ x, u₂ x⟫_ℝ)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Icc a b)) (hc_bd : ∀ τ ∈ Icc a b, |c τ| ≤ c₀)
    {g : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hg_ab : MemLp g 2 (volume.restrict (Ioo a b))) :
    Integrable (fun τ ↦ c τ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (g τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) (volume.restrict (Ioo a b)) := by
  have hGg_meas : AEStronglyMeasurable (fun τ ↦ G_op τ (g τ)) (volume.restrict (Ioo a b)) :=
    ((hG_cont.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk hg_ab.aestronglyMeasurable)
  have hg2 := (memLp_two_iff_integrable_sq_norm hg_ab.aestronglyMeasurable).mp hg_ab
  refine ((hg2.const_mul (c₀ * M)).mono'
    ((hc_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set
      Ioo_subset_Icc_self).mul (hg_ab.aestronglyMeasurable.inner hGg_meas))
    (ae_restrict_mem measurableSet_Ioo |>.mono fun τ hτ ↦ ?_)).congr
    (ae_restrict_mem measurableSet_Ioo |>.mono fun τ hτ ↦ ?_)
  · simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    have hcs := (abs_real_inner_le_norm (g τ) (G_op τ (g τ))).trans
      (mul_le_mul_of_nonneg_left (((G_op τ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hG_bd τ) (norm_nonneg _))) (norm_nonneg _))
    calc |c τ| * |⟪g τ, G_op τ (g τ)⟫_ℝ| ≤ c₀ * (M * ‖g τ‖ ^ 2) :=
          mul_le_mul (hc_bd τ (Ioo_subset_Icc_self hτ)) (hcs.trans_eq (by ring)) (abs_nonneg _)
            hc₀.le
      _ = c₀ * M * ‖g τ‖ ^ 2 := by ring
  · dsimp only [Pi.mul_apply]; rw [hG_in τ (Ioo_subset_Icc_self hτ)]; congr 1
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring)

end GalerkinHelpers

end Papers.arxiv_1707_07744

end
