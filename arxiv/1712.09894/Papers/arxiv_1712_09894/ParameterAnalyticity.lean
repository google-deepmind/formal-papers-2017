module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Dehghan, Angelo B. Mingarelli,
   "Fractional Sturm-Liouville eigenvalue problems, II", arXiv:1712.09894 (v2),
   https://arxiv.org/abs/1712.09894, DOI: https://doi.org/10.3390/fractalfract6090487. Original
   paper copyright (c) 2017–2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1712_09894.VolterraExistence

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Analyticity of Solutions with Respect to the Spectral Parameter $\lambda$

Formalizes Section 5 (`Analyticity of solutions with respect to the parameter \lambda`) of
Dehghan and Mingarelli, *Fractional Sturm-Liouville eigenvalue problems, II* (`arXiv:1712.09894v2`):

- exact Volterra difference identity (`Equation (5.1)`) and uniform Lipschitz dependence on
  $\lambda$ over $[0, 1]$ (`Lemma 5.1`, `Equation (5.2)`);
- polynomial expansion of Neumann terms and entire dependence of $\lambda \mapsto y(t, \lambda)$
  on $\mathbb{C}$ (`Theorem 5.1`);
- complex differentiability in $\lambda$ and the Volterra integral equation for
  $\partial_\lambda y(t, \lambda_0)$ (`Lemma 5.2`, `Equation (5.3)`).

## Main declarations

- `Papers.arxiv_1712_09894.volterraSol_sub_eq`,
  `Papers.arxiv_1712_09894.exists_lipschitz_volterraSol`,
  `Papers.arxiv_1712_09894.continuous_volterraSol_param`
- `Papers.arxiv_1712_09894.differentiable_volterraSol_Ioc`,
  `Papers.arxiv_1712_09894.differentiable_volterraSol`
- `Papers.arxiv_1712_09894.differentiableAt_volterraSol`,
  `Papers.arxiv_1712_09894.deriv_volterraSol_eq`

## Source correspondence

- `main.tex` (`arXiv:1712.09894v2`):
  - Lemma 5.1 (Equations (5.1)–(5.2)): `volterraSol_sub_eq`, `exists_lipschitz_volterraSol`,
    `continuous_volterraSol_param`
  - Lemma 5.2 (Equation (5.3)): `differentiableAt_volterraSol`, `deriv_volterraSol_eq`
  - Theorem 5.1: `differentiable_volterraSol`, `differentiable_volterraSol_Ioc`
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1712_09894

/-! ### Continuity and Entire Dependence on $\lambda \in \mathbb{C}$ (Section 5) -/

/-- Exact Volterra difference equation (Section 5, Equation (5.1)):
for $c_1 = 0$, $t \in [0, 1]$, and $\lambda, \lambda_0 \in \mathbb{C}$,
$$y(t, \lambda) - y(t, \lambda_0) =
  -(\lambda - \lambda_0)\,\mathcal{I}_{0^+}^{2\alpha}(y(\cdot, \lambda))(t) +
  \mathcal{I}_{0^+}^{2\alpha}\bigl((q - \lambda_0)
    (y(\cdot, \lambda) - y(\cdot, \lambda_0))\bigr)(t).$$ -/
theorem volterraSol_sub_eq {α Q : ℝ} {lam lam₀ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    volterraSol α lam 0 c₂ q t - volterraSol α lam₀ 0 c₂ q t =
      -(lam - lam₀) * leftRLIntegral (2 * α) 0 (volterraSol α lam 0 c₂ q) t +
        leftRLIntegral (2 * α) 0
          (fun s ↦ (q s - lam₀) *
            (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s)) t := by
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [volterraSol_zero_c1_zero (by linarith : 0 < α),
      volterraSol_zero_c1_zero (by linarith : 0 < α), sub_self]
    simp [leftRLIntegral_def]
  · have hy1 := isPrimaryVolterraSol_iff.mp
      (isPrimaryVolterraSol_volterraSol (lam := lam) (c₁ := 0) (c₂ := c₂)
        hα_lo hα_hi hQ hq_meas hq_bdd) t ⟨ht_pos, ht.2⟩
    have hy2 := isPrimaryVolterraSol_iff.mp
      (isPrimaryVolterraSol_volterraSol (lam := lam₀) (c₁ := 0) (c₂ := c₂)
        hα_lo hα_hi hQ hq_meas hq_bdd) t ⟨ht_pos, ht.2⟩
    have hint_y1 : IntegrableOn (volterraSol α lam 0 c₂ q) (Ioo 0 1) :=
      integrableOn_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd
    have hint_y2 : IntegrableOn (volterraSol α lam₀ 0 c₂ q) (Ioo 0 1) :=
      integrableOn_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd
    have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
    have hrl_mul : ∀ (w : ℂ) (f : ℝ → ℂ), IntegrableOn f (Ioo 0 1) →
        RiemannLiouvilleIntegrable (2 * α) 0 (fun s ↦ (q s - w) * f s) t := fun w f hf ↦ by
      rw [riemannLiouvilleIntegrable_iff]
      refine ((hf.mono_set hsub).norm.const_mul ((Q + ‖w‖) / Real.Gamma (2 * α))).mono'
        ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ ↦ Or.inr h2α1.le).div_const _).aestronglyMeasurable measurableSet_Ioo).smul
          (((hq_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
            aestronglyMeasurable_const).mul
            (hf.1.mono_measure (Measure.restrict_mono hsub le_rfl)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
      have hq_s : ‖q s - w‖ ≤ Q + ‖w‖ :=
        (norm_sub_le _ _).trans (add_le_add (hq_bdd s (hsub hs)) le_rfl)
      rw [norm_smul, Real.norm_of_nonneg (by
        have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), norm_mul]
      calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * (‖q s - w‖ * ‖f s‖)
          ≤ 1 / Real.Gamma (2 * α) * ((Q + ‖w‖) * ‖f s‖) :=
            mul_le_mul (div_le_div_of_nonneg_right hpow_le hG2α.le)
              (mul_le_mul_of_nonneg_right hq_s (norm_nonneg _)) (by positivity) (by positivity)
        _ = (Q + ‖w‖) / Real.Gamma (2 * α) * ‖f s‖ := by ring
    have hrl_y1 : RiemannLiouvilleIntegrable (2 * α) 0
        (fun s ↦ -(lam - lam₀) * volterraSol α lam 0 c₂ q s) t := by
      rw [riemannLiouvilleIntegrable_iff]
      refine ((hint_y1.mono_set hsub).norm.const_mul (‖-(lam - lam₀)‖ / Real.Gamma (2 * α))).mono'
        ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ ↦ Or.inr h2α1.le).div_const _).aestronglyMeasurable measurableSet_Ioo).smul
          (aestronglyMeasurable_const.mul
            (hint_y1.1.mono_measure (Measure.restrict_mono hsub le_rfl)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
      rw [norm_smul, Real.norm_of_nonneg (by
        have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), norm_mul]
      calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
            (‖-(lam - lam₀)‖ * ‖volterraSol α lam 0 c₂ q s‖)
          ≤ 1 / Real.Gamma (2 * α) * (‖-(lam - lam₀)‖ * ‖volterraSol α lam 0 c₂ q s‖) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hG2α.le) (by positivity)
        _ = ‖-(lam - lam₀)‖ / Real.Gamma (2 * α) * ‖volterraSol α lam 0 c₂ q s‖ := by ring
    rw [hy1, hy2, primaryVolterraRHS_def, primaryVolterraRHS_def]
    have hsplit : leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * volterraSol α lam 0 c₂ q s) t -
        leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam₀) * volterraSol α lam₀ 0 c₂ q s) t =
        -(lam - lam₀) * leftRLIntegral (2 * α) 0 (volterraSol α lam 0 c₂ q) t +
          leftRLIntegral (2 * α) 0
            (fun s ↦ (q s - lam₀) *
              (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s)) t := by
      rw [leftRLIntegral_def, leftRLIntegral_def, leftRLIntegral_def, leftRLIntegral_def,
        ← riemannLiouvilleIntegral_sub (hrl_mul lam _ hint_y1) (hrl_mul lam₀ _ hint_y2)]
      have hcongr : riemannLiouvilleIntegral (2 * α) 0
            ((fun s ↦ (q s - lam) * volterraSol α lam 0 c₂ q s) -
              fun s ↦ (q s - lam₀) * volterraSol α lam₀ 0 c₂ q s) t =
          riemannLiouvilleIntegral (2 * α) 0
            ((fun s ↦ -(lam - lam₀) * volterraSol α lam 0 c₂ q s) +
              fun s ↦ (q s - lam₀) *
                (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s)) t :=
        riemannLiouvilleIntegral_congr fun s _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [hcongr, riemannLiouvilleIntegral_add hrl_y1
        (hrl_mul lam₀ (fun s ↦ volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s)
          (hint_y1.sub hint_y2))]
      congr 1
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [Complex.real_smul, Complex.real_smul]; ring
    linear_combination hsplit

/-- `Lemma 5.1` (uniform Lipschitz estimate on $[0, 1]$, Equation (5.2)): for $1/2 < \alpha < 1$,
$c_1 = 0$, $q \in L^\infty(0, 1)$, and any radius $\Lambda \ge 0$, there exists $C > 0$ such that
for all $\lambda, \lambda_0 \in \overline{B}(0, \Lambda)$ and all $t \in [0, 1]$,
$$\|y(t, \lambda) - y(t, \lambda_0)\| \le C \|\lambda - \lambda_0\|.$$ -/
theorem exists_lipschitz_volterraSol {α Q Λ : ℝ} {c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q) (hΛ : 0 ≤ Λ)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ∃ C > 0, ∀ lam lam₀ : ℂ, ‖lam‖ ≤ Λ → ‖lam₀‖ ≤ Λ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖volterraSol α lam 0 c₂ q t - volterraSol α lam₀ 0 c₂ q t‖ ≤ C * ‖lam - lam₀‖ := by
  have h2α : 0 < 2 * α := by linarith
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos h2α
  have hG2α1 : 0 < Real.Gamma (2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let M₀ : ℝ := ‖c₂‖ * Real.mittagLeffler (2 * α) (α + 1) (Q + Λ)
  have hM₀_nn : 0 ≤ M₀ := by
    dsimp [M₀]; refine mul_nonneg (norm_nonneg _) ?_
    rw [← (Real.hasSum_mittagLeffler h2α (α + 1) (Q + Λ)).tsum_eq]
    exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (by positivity) n)
      (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
  let b : ℝ := (Q + Λ) / Real.Gamma (2 * α)
  let C : ℝ := (M₀ / Real.Gamma (2 * α + 1) + 1) * Real.exp b
  refine ⟨C, by dsimp [C]; positivity, fun lam lam₀ hlam hlam₀ ↦ ?_⟩
  let u : ℝ → ℝ := fun t ↦ ‖volterraSol α lam 0 c₂ q t - volterraSol α lam₀ 0 c₂ q t‖
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    (((continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl).sub
      ((continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl)).norm
  have hu_bdd : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ 2 * M₀ := fun t ht ↦ by
    dsimp only [u]
    calc ‖volterraSol α lam 0 c₂ q t - volterraSol α lam₀ 0 c₂ q t‖
        ≤ ‖volterraSol α lam 0 c₂ q t‖ + ‖volterraSol α lam₀ 0 c₂ q t‖ := norm_sub_le _ _
      _ ≤ M₀ + M₀ := add_le_add
            (norm_volterraSol_zero_le_apriori hα_lo hα_hi hQ hq_meas hq_bdd hlam ht)
            (norm_volterraSol_zero_le_apriori hα_lo hα_hi hQ hq_meas hq_bdd hlam₀ ht)
      _ = 2 * M₀ := by ring
  let a : ℝ := (M₀ / Real.Gamma (2 * α + 1)) * ‖lam - lam₀‖
  have hu_ineq : ∀ t ∈ Icc (0 : ℝ) 1,
      u t ≤ a + b * ∫ s in Ioo 0 t, (t - s) ^ (-(0 : ℝ)) * u s := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · dsimp only [u, a]
      rw [volterraSol_zero_c1_zero (by linarith : 0 < α),
        volterraSol_zero_c1_zero (by linarith : 0 < α)]
      simp only [sub_self, norm_zero, Ioo_self, Measure.restrict_empty, integral_zero_measure,
        mul_zero, add_zero]
      positivity
    · dsimp only [u]
      rw [volterraSol_sub_eq hα_lo hα_hi hQ hq_meas hq_bdd ht]
      have hterm1 :
          ‖-(lam - lam₀) * leftRLIntegral (2 * α) 0 (volterraSol α lam 0 c₂ q) t‖ ≤ a := by
        rw [norm_mul, norm_neg, leftRLIntegral_def]
        have hrl_bd := norm_riemannLiouvilleIntegral_le h2α ht.1
          (f := volterraSol α lam 0 c₂ q) (M := M₀) fun s hs ↦
            norm_volterraSol_zero_le_apriori hα_lo hα_hi hQ hq_meas hq_bdd hlam
              ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [sub_zero] at hrl_bd
        have ht2α : t ^ (2 * α) ≤ 1 := Real.rpow_le_one ht_pos.le ht.2 h2α.le
        have h1 : M₀ * t ^ (2 * α) / Real.Gamma (2 * α + 1) ≤ M₀ / Real.Gamma (2 * α + 1) :=
          div_le_div_of_nonneg_right (mul_le_of_le_one_right hM₀_nn ht2α) hG2α1.le
        dsimp only [a]
        calc ‖lam - lam₀‖ * ‖riemannLiouvilleIntegral (2 * α) 0 (volterraSol α lam 0 c₂ q) t‖
            ≤ ‖lam - lam₀‖ * (M₀ / Real.Gamma (2 * α + 1)) :=
              mul_le_mul_of_nonneg_left (hrl_bd.trans h1) (norm_nonneg _)
          _ = M₀ / Real.Gamma (2 * α + 1) * ‖lam - lam₀‖ := mul_comm _ _
      have hterm2 : ‖leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam₀) *
            (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s)) t‖ ≤
          b * ∫ s in Ioo 0 t, (t - s) ^ (-(0 : ℝ)) * u s := by
        simp only [neg_zero, Real.rpow_zero, one_mul]
        rw [leftRLIntegral_def, riemannLiouvilleIntegral_def]
        have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
        have hdom : IntegrableOn (fun s ↦ b * u s) (Ioo 0 t) :=
          ((hu_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self).const_mul b
        have h1 : ‖∫ s in Ioo 0 t, ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) •
              ((q s - lam₀) * (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s))‖ ≤
            ∫ s in Ioo 0 t, b * u s := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
            Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
          have hq_s : ‖q s - lam₀‖ ≤ Q + Λ :=
            (norm_sub_le _ _).trans (add_le_add (hq_bdd s (hsub hs)) hlam₀)
          rw [norm_smul, Real.norm_of_nonneg (by
            have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), norm_mul]
          dsimp only [b, u]
          calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
                (‖q s - lam₀‖ * ‖volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s‖)
              ≤ 1 / Real.Gamma (2 * α) * ((Q + Λ) *
                  ‖volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s‖) :=
                mul_le_mul (div_le_div_of_nonneg_right hpow_le hG2α.le)
                  (mul_le_mul_of_nonneg_right hq_s (norm_nonneg _)) (by positivity) (by positivity)
            _ = (Q + Λ) / Real.Gamma (2 * α) *
                  ‖volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s‖ := by ring
        rwa [integral_const_mul] at h1
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hgron := ODE.le_mul_mittagLefflerOne_of_le_add_singularIntegral (σ := 0) (a := a) (b := b)
    (T := 1) (M := 2 * M₀) zero_lt_one (by dsimp [b]; positivity)
    (hu_cont.aestronglyMeasurable measurableSet_Icc) (fun _ _ ↦ norm_nonneg _) hu_bdd hu_ineq
  intro t ht
  have h1 := hgron t ht
  simp only [sub_zero, Real.Gamma_one, mul_one, Real.rpow_one, Real.mittagLefflerOne_one] at h1
  have hexp_le : Real.exp (b * t) ≤ Real.exp b :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (by dsimp [b]; positivity) ht.2)
  have ha_le : a ≤ (M₀ / Real.Gamma (2 * α + 1) + 1) * ‖lam - lam₀‖ := by
    dsimp only [a]; nlinarith [norm_nonneg (lam - lam₀)]
  calc u t ≤ a * Real.exp (b * t) := h1
    _ ≤ ((M₀ / Real.Gamma (2 * α + 1) + 1) * ‖lam - lam₀‖) * Real.exp b :=
        mul_le_mul ha_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = C * ‖lam - lam₀‖ := by dsimp only [C]; ring

/-- `Lemma 5.1`: for each fixed $t \in [0, 1]$, $\lambda \mapsto y(t, \lambda)$ (with $c_1 = 0$)
is continuous on $\mathbb{C}$. -/
theorem continuous_volterraSol_param {α Q : ℝ} {c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Continuous fun lam : ℂ ↦ volterraSol α lam 0 c₂ q t := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  obtain ⟨C, hC, hLip⟩ := exists_lipschitz_volterraSol (c₂ := c₂) (Λ := ‖lam₀‖ + 1)
    hα_lo hα_hi hQ (by positivity) hq_meas hq_bdd
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC), fun lam hlam ↦ ?_⟩
  rw [dist_eq_norm] at hlam ⊢
  have h1 : ‖lam - lam₀‖ < 1 := lt_of_lt_of_le hlam (min_le_left _ _)
  have h2 : ‖lam - lam₀‖ < ε / C := lt_of_lt_of_le hlam (min_le_right _ _)
  have hlam_bd : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
    calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by ring_nf
      _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
      _ ≤ ‖lam₀‖ + 1 := by linarith
  have hbd := hLip lam lam₀ hlam_bd (by linarith) t ht
  exact lt_of_le_of_lt hbd ((lt_div_iff₀' hC).mp h2)

/-- Polynomial coefficients $a_{n, k}(t)$ of the $n$-th Neumann term
$u_n(t, \lambda) = \sum_{k=0}^n a_{n, k}(t) \lambda^k$. -/
private noncomputable def picardCoeff (α : ℝ) (c₁ c₂ : ℂ) (q : ℝ → ℂ) : ℕ → ℕ → ℝ → ℂ
  | 0, 0 => picardY0 α c₁ c₂
  | 0, _ + 1 => 0
  | n + 1, 0 => fun t ↦ leftRLIntegral (2 * α) 0 (fun s ↦ q s * picardCoeff α c₁ c₂ q n 0 s) t
  | n + 1, k + 1 => fun t ↦
      leftRLIntegral (2 * α) 0 (fun s ↦ q s * picardCoeff α c₁ c₂ q n (k + 1) s) t -
        leftRLIntegral (2 * α) 0 (picardCoeff α c₁ c₂ q n k) t

private lemma integrableOn_and_picardTerm_eq_sum_picardCoeff {α Q : ℝ} {c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ∀ n : ℕ,
      (∀ k : ℕ, IntegrableOn (picardCoeff α c₁ c₂ q n k) (Ioo 0 1)) ∧
      (∀ lam : ℂ, ∀ t ∈ Ioc (0 : ℝ) 1,
        picardTerm α lam c₁ c₂ q n t =
          ∑ k ∈ Finset.range (n + 1), picardCoeff α c₁ c₂ q n k t * lam ^ k) := by
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hrl_q : ∀ (f : ℝ → ℂ), IntegrableOn f (Ioo 0 1) →
      IntegrableOn (fun s ↦ q s * f s) (Ioo 0 1) := fun f hf ↦ by
    refine (hf.norm.const_mul Q).mono' (hq_meas.mul hf.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hq_bdd s hs) (norm_nonneg _)
  have hrl_int : ∀ (f : ℝ → ℂ), IntegrableOn f (Ioo 0 1) → ∀ t ∈ Ioc (0 : ℝ) 1,
      RiemannLiouvilleIntegrable (2 * α) 0 f t := fun f hf t ht ↦ by
    have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
    rw [riemannLiouvilleIntegrable_iff]
    refine ((hf.mono_set hsub).norm.const_mul (Real.Gamma (2 * α))⁻¹).mono'
      ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ _ ↦ Or.inr h2α1.le).div_const _).aestronglyMeasurable measurableSet_Ioo).smul
        (hf.1.mono_measure (Measure.restrict_mono hsub le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
    rw [norm_smul, Real.norm_of_nonneg (by
      have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (inv_nonneg.mpr hG2α.le) hpow_le) (norm_nonneg _)
  have hcmul : ∀ (c : ℂ) (f : ℝ → ℂ) (t : ℝ),
      leftRLIntegral (2 * α) 0 (fun s ↦ f s * c) t = leftRLIntegral (2 * α) 0 f t * c := by
    intro c f t
    rw [leftRLIntegral_def, leftRLIntegral_def, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [Complex.real_smul, Complex.real_smul]; ring
  have hzero_above : ∀ n k : ℕ, n < k → picardCoeff α c₁ c₂ q n k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k => rfl
    | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        ext t
        have h1 : n < k + 1 := by omega
        have h2 : n < k := by omega
        simp [picardCoeff, ih (k + 1) h1, ih k h2, leftRLIntegral_def, riemannLiouvilleIntegral_def]
  intro n
  induction n with
  | zero =>
    refine ⟨fun k ↦ ?_, fun lam t _ ↦ by simp [picardTerm_zero, picardCoeff]⟩
    cases k with
    | zero =>
      simpa only [picardCoeff, ← picardTerm_zero α 0 c₁ c₂ q] using
        integrableOn_picardTerm (lam := 0) (c₁ := c₁) (c₂ := c₂)
          hα_lo hα_hi hQ hq_meas hq_bdd 0
    | succ k =>
      exact integrableOn_zero
  | succ n ih =>
    rcases ih with ⟨hint_n, heq_n⟩
    refine ⟨fun k ↦ ?_, fun lam t ht ↦ ?_⟩
    · cases k with
      | zero =>
        exact (continuousOn_leftRLIntegral_two_alpha_of_integrableOn hα_lo
          (hrl_q _ (hint_n 0))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      | succ k =>
        exact ((continuousOn_leftRLIntegral_two_alpha_of_integrableOn hα_lo
          (hrl_q _ (hint_n (k + 1)))).integrableOn_Icc.mono_set Ioo_subset_Icc_self).sub
          ((continuousOn_leftRLIntegral_two_alpha_of_integrableOn hα_lo
            (hint_n k)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    · rw [picardTerm_succ, leftRLIntegral_def]
      have hcongr : riemannLiouvilleIntegral (2 * α) 0
            (fun s ↦ (q s - lam) * picardTerm α lam c₁ c₂ q n s) t =
          riemannLiouvilleIntegral (2 * α) 0
            ((fun s ↦ ∑ k ∈ Finset.range (n + 1), (q s * picardCoeff α c₁ c₂ q n k s) * lam ^ k) -
              fun s ↦ ∑ k ∈ Finset.range (n + 1), picardCoeff α c₁ c₂ q n k s * lam ^ (k + 1)) t :=
        riemannLiouvilleIntegral_congr fun s hs ↦ by
          rw [heq_n lam s ⟨hs.1, hs.2.le.trans ht.2⟩, Pi.sub_apply, sub_mul, Finset.mul_sum,
            Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
          · refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      have hrl_sum : ∀ (g : ℕ → ℝ → ℂ) (m : ℕ),
          (∀ k < m, RiemannLiouvilleIntegrable (2 * α) 0 (g k) t) →
          RiemannLiouvilleIntegrable (2 * α) 0 (fun s ↦ ∑ k ∈ Finset.range m, g k s) t ∧
          riemannLiouvilleIntegral (2 * α) 0 (fun s ↦ ∑ k ∈ Finset.range m, g k s) t =
            ∑ k ∈ Finset.range m, riemannLiouvilleIntegral (2 * α) 0 (g k) t := by
        intro g m
        induction m with
        | zero => intro _; simp [riemannLiouvilleIntegrable_iff, riemannLiouvilleIntegral_def]
        | succ m ihm =>
          intro hgm
          obtain ⟨hint_m, heq_m⟩ := ihm fun k hk ↦ hgm k (Nat.lt_succ_of_lt hk)
          have hstep : (fun s ↦ ∑ k ∈ Finset.range (m + 1), g k s) =
              (fun s ↦ ∑ k ∈ Finset.range m, g k s) + g m := by
            ext s; simp [Finset.sum_range_succ]
          have hlast := hgm m (Nat.lt_succ_self m)
          refine ⟨?_, ?_⟩
          · rw [hstep]
            exact hint_m.add hlast
          · rw [hstep, riemannLiouvilleIntegral_add hint_m hlast, heq_m, Finset.sum_range_succ]
      have hA := hrl_sum (fun k s ↦ (q s * picardCoeff α c₁ c₂ q n k s) * lam ^ k) (n + 1)
        fun k _ ↦ hrl_int _ ((hrl_q _ (hint_n k)).mul_const (lam ^ k)) t ht
      have hB := hrl_sum (fun k s ↦ picardCoeff α c₁ c₂ q n k s * lam ^ (k + 1)) (n + 1)
        fun k _ ↦ hrl_int _ ((hint_n k).mul_const (lam ^ (k + 1))) t ht
      rw [hcongr, riemannLiouvilleIntegral_sub hA.1 hB.1]
      have hsumA : riemannLiouvilleIntegral (2 * α) 0
            (fun s ↦ ∑ k ∈ Finset.range (n + 1), (q s * picardCoeff α c₁ c₂ q n k s) * lam ^ k) t =
          ∑ k ∈ Finset.range (n + 1),
            leftRLIntegral (2 * α) 0 (fun s ↦ q s * picardCoeff α c₁ c₂ q n k s) t * lam ^ k := by
        rw [hA.2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simpa [leftRLIntegral_def] using
          hcmul (lam ^ k) (fun s ↦ q s * picardCoeff α c₁ c₂ q n k s) t
      have hsumB : riemannLiouvilleIntegral (2 * α) 0
            (fun s ↦ ∑ k ∈ Finset.range (n + 1), picardCoeff α c₁ c₂ q n k s * lam ^ (k + 1)) t =
          ∑ k ∈ Finset.range (n + 1),
            leftRLIntegral (2 * α) 0 (picardCoeff α c₁ c₂ q n k) t * lam ^ (k + 1) := by
        rw [hB.2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simpa [leftRLIntegral_def] using hcmul (lam ^ (k + 1)) (picardCoeff α c₁ c₂ q n k) t
      rw [hsumA, hsumB,
        Finset.sum_range_succ' (fun k ↦ picardCoeff α c₁ c₂ q (n + 1) k t * lam ^ k),
        Finset.sum_range_succ' (fun k ↦
          leftRLIntegral (2 * α) 0 (fun s ↦ q s * picardCoeff α c₁ c₂ q n k s) t * lam ^ k)]
      have htop : leftRLIntegral (2 * α) 0
          (fun s ↦ q s * picardCoeff α c₁ c₂ q n (n + 1) s) t = 0 := by
        rw [hzero_above n (n + 1) (Nat.lt_succ_self n)]
        simp [leftRLIntegral_def, riemannLiouvilleIntegral_def]
      have htail : (∑ k ∈ Finset.range (n + 1),
            picardCoeff α c₁ c₂ q (n + 1) (k + 1) t * lam ^ (k + 1)) =
          (∑ k ∈ Finset.range n,
            leftRLIntegral (2 * α) 0 (fun s ↦ q s * picardCoeff α c₁ c₂ q n (k + 1) s) t *
              lam ^ (k + 1)) -
          ∑ k ∈ Finset.range (n + 1),
            leftRLIntegral (2 * α) 0 (picardCoeff α c₁ c₂ q n k) t * lam ^ (k + 1) := by
        simp_rw [picardCoeff, sub_mul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_range_succ, htop, zero_mul, add_zero]
      rw [htail]
      simp only [picardCoeff]
      ring

/-- `Theorem 5.1` (general $c_1, c_2 \in \mathbb{C}$, $t \in (0, 1]$): for each $t \in (0, 1]$,
$\lambda \mapsto y(t, \lambda)$ is an entire function on $\mathbb{C}$. -/
theorem differentiable_volterraSol_Ioc {α Q : ℝ} {c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Differentiable ℂ fun lam : ℂ ↦ volterraSol α lam c₁ c₂ q t := by
  intro lam₀
  let R : ℝ := ‖lam₀‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let u : ℕ → ℝ := fun n ↦ (Q + R) ^ n *
    (‖c₁‖ * t ^ (2 * (n : ℝ) * α + α - 1) / Real.Gamma (2 * (n : ℝ) * α + α) +
      ‖c₂‖ * t ^ (2 * (n : ℝ) * α + α) / Real.Gamma (2 * (n : ℝ) * α + α + 1))
  have hu : Summable u := summable_picardMajorant hα_lo (by positivity) c₁ c₂ ht.1
  have hdiff_n : ∀ n : ℕ,
      DifferentiableOn ℂ (fun lam : ℂ ↦ picardTerm α lam c₁ c₂ q n t) (Metric.ball 0 R) := by
    intro n
    have hpoly := (integrableOn_and_picardTerm_eq_sum_picardCoeff (c₁ := c₁) (c₂ := c₂)
      hα_lo hα_hi hQ hq_meas hq_bdd n).2
    have hd : Differentiable ℂ fun lam : ℂ ↦
        ∑ k ∈ Finset.range (n + 1), picardCoeff α c₁ c₂ q n k t * lam ^ k := by fun_prop
    refine hd.differentiableOn.congr fun lam _ ↦ hpoly lam t ht
  have hbd : ∀ (n : ℕ) (lam : ℂ), lam ∈ Metric.ball (0 : ℂ) R →
      ‖picardTerm α lam c₁ c₂ q n t‖ ≤ u n := fun n lam hlam ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hlam
    refine (norm_picardTerm_le hα_lo hα_hi hQ hq_meas hq_bdd n ht).trans ?_
    dsimp only [u]
    have hG1 : 0 < Real.Gamma (2 * (n : ℝ) * α + α) :=
      Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hG2 : 0 < Real.Gamma (2 * (n : ℝ) * α + α + 1) :=
      Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hsum_nn : 0 ≤ ‖c₁‖ * t ^ (2 * (n : ℝ) * α + α - 1) / Real.Gamma (2 * (n : ℝ) * α + α) +
        ‖c₂‖ * t ^ (2 * (n : ℝ) * α + α) / Real.Gamma (2 * (n : ℝ) * α + α + 1) := by
      have hp1 : 0 ≤ t ^ (2 * (n : ℝ) * α + α - 1) := Real.rpow_nonneg ht.1.le _
      have hp2 : 0 ≤ t ^ (2 * (n : ℝ) * α + α) := Real.rpow_nonneg ht.1.le _
      positivity
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) n) hsum_nn
  have hdiff_on :
      DifferentiableOn ℂ (fun lam : ℂ ↦ volterraSol α lam c₁ c₂ q t) (Metric.ball 0 R) := by
    simpa only [← volterraSol_def] using
      Complex.differentiableOn_tsum_of_summable_norm hu hdiff_n Metric.isOpen_ball hbd
  have hmem : lam₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  exact hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)

/-- `Theorem 5.1` (`\label{entire}`): for each $t \in [0, 1]$, the continuous solution
$y(t, \lambda)$ (with $c_1 = 0$) is an entire function of $\lambda \in \mathbb{C}$. -/
theorem differentiable_volterraSol {α Q : ℝ} {c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Differentiable ℂ fun lam : ℂ ↦ volterraSol α lam 0 c₂ q t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hconst : (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q 0) = fun _ ↦ 0 :=
      funext fun lam ↦ volterraSol_zero_c1_zero (by linarith) lam c₂ q
    rw [hconst]
    exact differentiable_const 0
  · exact differentiable_volterraSol_Ioc hα_lo hα_hi hQ hq_meas hq_bdd ⟨ht_pos, ht.2⟩

/-- `Lemma 5.2` (pointwise differentiability in $\lambda$): for each $t \in [0, 1]$ and
$\lambda_0 \in \mathbb{C}$, $\lambda \mapsto y(t, \lambda)$ is complex-differentiable at
$\lambda_0$. -/
theorem differentiableAt_volterraSol {α Q : ℝ} {c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (lam₀ : ℂ) :
    DifferentiableAt ℂ (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q t) lam₀ :=
  differentiable_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd ht lam₀

/-- `Lemma 5.2` (Equation (5.3), Volterra equation for $\partial_\lambda y$):
the derivative $h(t, \lambda_0) := \partial_\lambda y(t, \lambda)\big|_{\lambda = \lambda_0}$
satisfies
$$h(t, \lambda_0) = -\mathcal{I}_{0^+}^{2\alpha}(y(\cdot, \lambda_0))(t) +
  \mathcal{I}_{0^+}^{2\alpha}\bigl((q - \lambda_0)\,h(\cdot, \lambda_0)\bigr)(t)$$
for all $t \in [0, 1]$ and $\lambda_0 \in \mathbb{C}$. -/
theorem deriv_volterraSol_eq {α Q : ℝ} {c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) (lam₀ : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q t) lam₀ =
      -leftRLIntegral (2 * α) 0 (volterraSol α lam₀ 0 c₂ q) t +
        leftRLIntegral (2 * α) 0
          (fun s ↦ (q s - lam₀) * deriv (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q s) lam₀) t := by
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hconst : (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q 0) = fun _ ↦ 0 :=
      funext fun lam ↦ volterraSol_zero_c1_zero (by linarith) lam c₂ q
    rw [hconst, deriv_const, leftRLIntegral_def, leftRLIntegral_def, riemannLiouvilleIntegral_same,
      riemannLiouvilleIntegral_same, neg_zero, add_zero]
  · obtain ⟨C, hC, hLip⟩ := exists_lipschitz_volterraSol (c₂ := c₂) (Λ := ‖lam₀‖ + 1)
      hα_lo hα_hi hQ (by positivity) hq_meas hq_bdd
    have hdiff_s : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q s)
          (deriv (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q s) lam₀) lam₀ := fun s hs ↦
      (differentiableAt_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd hs lam₀).hasDerivAt
    have hslope_tend : ∀ s ∈ Ioo (0 : ℝ) t,
        Tendsto (fun lam : ℂ ↦ (lam - lam₀)⁻¹ *
          (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s))
          (𝓝[≠] lam₀) (𝓝 (deriv (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q s) lam₀)) := fun s hs ↦ by
      have hd := (hasDerivAt_iff_tendsto_slope.mp (hdiff_s s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
      refine hd.congr fun lam ↦ ?_
      simp [slope_def_field, div_eq_inv_mul]
    have hLHS : Tendsto (fun lam : ℂ ↦ (lam - lam₀)⁻¹ *
          (volterraSol α lam 0 c₂ q t - volterraSol α lam₀ 0 c₂ q t))
        (𝓝[≠] lam₀) (𝓝 (deriv (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q t) lam₀)) := by
      have hd := hasDerivAt_iff_tendsto_slope.mp (hdiff_s t ht)
      refine hd.congr fun lam ↦ ?_
      simp [slope_def_field, div_eq_inv_mul]
    let B : ℝ :=
      (Real.Gamma (2 * α))⁻¹ * (‖c₂‖ * Real.mittagLeffler (2 * α) (α + 1) (Q + (‖lam₀‖ + 1)))
    have hterm1_tend : Tendsto (fun lam : ℂ ↦
          -leftRLIntegral (2 * α) 0 (volterraSol α lam 0 c₂ q) t)
        (𝓝[≠] lam₀) (𝓝 (-leftRLIntegral (2 * α) 0 (volterraSol α lam₀ 0 c₂ q) t)) := by
      refine Tendsto.neg ?_
      simp_rw [leftRLIntegral_def, riemannLiouvilleIntegral_def]
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ : ℝ ↦ B) ?_ ?_
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
      · refine Eventually.of_forall fun lam ↦ ?_
        have hcont_s : ContinuousOn (volterraSol α lam 0 c₂ q) (Ioo 0 t) :=
          ((continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl).mono
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
        exact (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ ↦ Or.inr h2α1.le).div_const _).smul hcont_s).aestronglyMeasurable
          measurableSet_Ioo
      · refine eventually_nhdsWithin_of_eventually_nhds ?_
        filter_upwards [Metric.ball_mem_nhds lam₀ zero_lt_one] with lam hlam
        rw [Metric.mem_ball, dist_eq_norm] at hlam
        have hlam_bd : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
          calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by ring_nf
            _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
            _ ≤ ‖lam₀‖ + 1 := by linarith
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
        rw [norm_smul, Real.norm_of_nonneg (by
          have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), div_eq_mul_inv]
        have hys := norm_volterraSol_zero_le_apriori (c₂ := c₂) hα_lo hα_hi hQ hq_meas hq_bdd
          hlam_bd ⟨hs.1.le, hs.2.le.trans ht.2⟩
        dsimp only [B]
        exact mul_le_mul (mul_le_of_le_one_left (inv_nonneg.mpr hG2α.le) hpow_le) hys
          (norm_nonneg _) (inv_nonneg.mpr hG2α.le)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hcs : Tendsto (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q s) (𝓝[≠] lam₀)
            (𝓝 (volterraSol α lam₀ 0 c₂ q s)) :=
          (continuous_volterraSol_param (c₂ := c₂) hα_lo hα_hi hQ hq_meas hq_bdd
            ⟨hs.1.le, hs.2.le.trans ht.2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_const_nhds.smul hcs
    let B₂ : ℝ := (Q + ‖lam₀‖) / Real.Gamma (2 * α) * C
    have hterm2_tend : Tendsto (fun lam : ℂ ↦
          leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam₀) *
            ((lam - lam₀)⁻¹ * (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s))) t)
        (𝓝[≠] lam₀)
        (𝓝 (leftRLIntegral (2 * α) 0
          (fun s ↦ (q s - lam₀) * deriv (fun lam : ℂ ↦ volterraSol α lam 0 c₂ q s) lam₀) t)) := by
      simp_rw [leftRLIntegral_def, riemannLiouvilleIntegral_def]
      have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ : ℝ ↦ B₂) ?_ ?_
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
      · refine Eventually.of_forall fun lam ↦ ?_
        have hcont_s : ContinuousOn (fun s ↦ (lam - lam₀)⁻¹ *
            (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s)) (Ioo 0 t) :=
          continuousOn_const.mul
            ((((continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl).sub
              ((continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl)).mono
              (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
        exact (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ ↦ Or.inr h2α1.le).div_const _).aestronglyMeasurable measurableSet_Ioo).smul
          (((hq_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
            aestronglyMeasurable_const).mul (hcont_s.aestronglyMeasurable measurableSet_Ioo))
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds lam₀ zero_lt_one),
          self_mem_nhdsWithin] with lam hlam hne
        rw [Metric.mem_ball, dist_eq_norm] at hlam
        have hlam_bd : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
          calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by ring_nf
            _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
            _ ≤ ‖lam₀‖ + 1 := by linarith
        have hdiff_ne : ‖lam - lam₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
        have hq_s : ‖q s - lam₀‖ ≤ Q + ‖lam₀‖ :=
          (norm_sub_le _ _).trans (add_le_add (hq_bdd s (hsub hs)) le_rfl)
        have hsl_le : ‖(lam - lam₀)⁻¹ *
            (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s)‖ ≤ C := by
          rw [norm_mul, norm_inv]
          calc ‖lam - lam₀‖⁻¹ * ‖volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s‖
              ≤ ‖lam - lam₀‖⁻¹ * (C * ‖lam - lam₀‖) :=
                mul_le_mul_of_nonneg_left
                  (hLip lam lam₀ hlam_bd (by linarith) s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
                  (inv_nonneg.mpr (norm_nonneg _))
            _ = C := by field_simp [hdiff_ne]
        rw [norm_smul, Real.norm_of_nonneg (by
          have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), norm_mul]
        dsimp only [B₂]
        calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
              (‖q s - lam₀‖ * ‖(lam - lam₀)⁻¹ *
                (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s)‖)
            ≤ 1 / Real.Gamma (2 * α) * ((Q + ‖lam₀‖) * C) :=
              mul_le_mul (div_le_div_of_nonneg_right hpow_le hG2α.le)
                (mul_le_mul hq_s hsl_le (norm_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = (Q + ‖lam₀‖) / Real.Gamma (2 * α) * C := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact tendsto_const_nhds.smul (tendsto_const_nhds.mul (hslope_tend s hs))
    have hRHS_eq : ∀ᶠ lam in 𝓝[≠] lam₀,
        (lam - lam₀)⁻¹ * (volterraSol α lam 0 c₂ q t - volterraSol α lam₀ 0 c₂ q t) =
          -leftRLIntegral (2 * α) 0 (volterraSol α lam 0 c₂ q) t +
            leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam₀) *
              ((lam - lam₀)⁻¹ * (volterraSol α lam 0 c₂ q s - volterraSol α lam₀ 0 c₂ q s))) t := by
      filter_upwards [self_mem_nhdsWithin] with lam hne
      have hne' : lam - lam₀ ≠ 0 := sub_ne_zero.mpr hne
      rw [volterraSol_sub_eq hα_lo hα_hi hQ hq_meas hq_bdd ht, mul_add, ← mul_assoc, mul_neg,
        inv_mul_cancel₀ hne', neg_one_mul]
      congr 1
      rw [leftRLIntegral_def, leftRLIntegral_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [Complex.real_smul, Complex.real_smul]; ring
    exact tendsto_nhds_unique (hLHS.congr' hRHS_eq) (hterm1_tend.add hterm2_tend)

end Papers.arxiv_1712_09894
