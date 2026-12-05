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

public import Papers.arxiv_1712_09894.Preliminaries
public import PaperLib.Analysis.ODE.SingularGronwall


/-!
# Existence and Uniqueness for the Primary Volterra Equation

Formalizes Section 3 (`Existence and uniqueness of the solution of SLPs`) of Dehghan and Mingarelli,
*Fractional Sturm-Liouville eigenvalue problems, II* (`arXiv:1712.09894v2`):

- formal-to-rigorous reduction of the fractional Sturm-Liouville differential equation to the
  primary Volterra integral equation (Equation (3.1)):
  $$y(t, \lambda) = c_1 \frac{t^{\alpha - 1}}{\Gamma(\alpha)} +
    c_2 \frac{t^\alpha}{\Gamma(\alpha + 1)} +
    \frac{1}{\Gamma(2\alpha)} \int_0^t (t - s)^{2\alpha - 1} (q(s) - \lambda) y(s, \lambda)\,ds;$$
- Picard successive approximations and telescoping Neumann series (Equations (3.2)–(3.7)), uniform
  convergence on compact subsets of $(0, 1]$ (and on all of $[0, 1]$ iff $c_1 = 0$), global
  existence of `volterraSol`, the *a priori* Mittag-Leffler estimate (Equation (3.8)), and
  Gronwall uniqueness for all $q \in L^\infty(0, 1)$ and $c_1, c_2, \lambda \in \mathbb{C}$.

## Main declarations

- `Papers.arxiv_1712_09894.primaryVolterraRHS`, `Papers.arxiv_1712_09894.IsPrimaryVolterraSol`,
  `Papers.arxiv_1712_09894.isPrimaryVolterraSol_of_fractionalSL_ae`
- `Papers.arxiv_1712_09894.picardY0`, `Papers.arxiv_1712_09894.picardTerm`,
  `Papers.arxiv_1712_09894.picardIter`, `Papers.arxiv_1712_09894.volterraSol`
- `Papers.arxiv_1712_09894.picardIter_eq_sum_picardTerm`,
  `Papers.arxiv_1712_09894.norm_picardTerm_le`, `Papers.arxiv_1712_09894.norm_volterraSol_le`,
  `Papers.arxiv_1712_09894.norm_volterraSol_zero_le_apriori`,
  `Papers.arxiv_1712_09894.isPrimaryVolterraSol_volterraSol`,
  `Papers.arxiv_1712_09894.continuousOn_volterraSol_Ioc`,
  `Papers.arxiv_1712_09894.continuousOn_volterraSol_Icc_iff`,
  `Papers.arxiv_1712_09894.eqOn_of_isPrimaryVolterraSol`

## Source correspondence

- `main.tex` (`arXiv:1712.09894v2`):
  - Section 3 (Equation (3.1)): `primaryVolterraRHS`, `IsPrimaryVolterraSol`,
    `isPrimaryVolterraSol_of_fractionalSL_ae`
  - Section 3 (Equations (3.2)–(3.7)): `picardY0`, `picardTerm`, `picardIter`,
    `picardIter_eq_sum_picardTerm`, `norm_picardTerm_le`, `volterraSol`, `norm_volterraSol_le`,
    `isPrimaryVolterraSol_volterraSol`, `continuousOn_volterraSol_Ioc`,
    `continuousOn_volterraSol_Icc_iff`
  - Section 3 (Equation (3.8) and uniqueness): `norm_volterraSol_zero_le_apriori`,
    `eqOn_of_isPrimaryVolterraSol`
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1712_09894

/-! ### Primary Volterra Equation (Section 3, Equation (3.1)) -/

/-- Right-hand side of the primary Volterra integral equation (Equation (3.1)):
$$c_1 \frac{t^{\alpha - 1}}{\Gamma(\alpha)} + c_2 \frac{t^\alpha}{\Gamma(\alpha + 1)} +
\frac{1}{\Gamma(2\alpha)} \int_0^t (t - s)^{2\alpha - 1} (q(s) - \lambda) y(s)\,ds.$$ -/
noncomputable def primaryVolterraRHS (α : ℝ) (lam c₁ c₂ : ℂ) (q y : ℝ → ℂ) (t : ℝ) : ℂ :=
  c₁ * ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) +
    c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) +
    leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * y s) t

/-- Definitional unfolding of `primaryVolterraRHS`. -/
lemma primaryVolterraRHS_def (α : ℝ) (lam c₁ c₂ : ℂ) (q y : ℝ → ℂ) (t : ℝ) :
    primaryVolterraRHS α lam c₁ c₂ q y t =
      c₁ * ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) +
        c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) +
        leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * y s) t := by rw [primaryVolterraRHS]

/-- Predicate stating that `y` solves the primary Volterra integral equation (Equation (3.1))
pointwise on $(0, 1]$. -/
def IsPrimaryVolterraSol (α : ℝ) (lam c₁ c₂ : ℂ) (q y : ℝ → ℂ) : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) 1, y t = primaryVolterraRHS α lam c₁ c₂ q y t

/-- Definitional unfolding of `IsPrimaryVolterraSol`. -/
lemma isPrimaryVolterraSol_iff {α : ℝ} {lam c₁ c₂ : ℂ} {q y : ℝ → ℂ} :
    IsPrimaryVolterraSol α lam c₁ c₂ q y ↔
      ∀ t ∈ Ioc (0 : ℝ) 1, y t = primaryVolterraRHS α lam c₁ c₂ q y t := by
  rw [IsPrimaryVolterraSol]

/-- Section 3 forward reduction (Equation (3.1)): any $y \in L^1(0, 1)$ whose Riemann-Liouville
integral $\mathcal{I}_{0^+}^{1 - \alpha} y$ and derivative $\mathcal{D}_{0^+}^\alpha y$ have
absolutely continuous representatives on $[0, 1]$ with initial values $c_1, c_2 \in \mathbb{C}$,
and which satisfies ${}^c\mathcal{D}_{0^+}^\alpha(\mathcal{D}_{0^+}^\alpha y) = (q - \lambda) y$
on $(0, 1)$, satisfies Equation (3.1) almost everywhere on $(0, 1)$. -/
theorem isPrimaryVolterraSol_of_fractionalSL_ae {α Q : ℝ} {lam c₁ c₂ : ℂ} {q y g₁ g₂ : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q)
    (hy_int : IntegrableOn y (Ioo 0 1))
    (hg₁_ac : AbsolutelyContinuousOnInterval g₁ 0 1)
    (hg₁_eq : EqOn (leftRLIntegral (1 - α) 0 y) g₁ (Ioc 0 1))
    (hg₁_0 : g₁ 0 = c₁)
    (hg₂_ac : AbsolutelyContinuousOnInterval g₂ 0 1)
    (hg₂_eq : EqOn (leftRLDeriv 1 α 0 y) g₂ (Ioo 0 1))
    (hg₂_0 : g₂ 0 = c₂)
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1, leftCaputoDeriv 1 α 0 g₂ t = (q t - lam) * y t) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), y t = primaryVolterraRHS α lam c₁ c₂ q y t := by
  have hα0 : 0 < α := by linarith
  have hqy_int : IntegrableOn (fun s ↦ (q s - lam) * y s) (Ioo 0 1) := by
    refine (hy_int.norm.const_mul (Q + ‖lam‖)).mono'
      ((hq_meas.sub aestronglyMeasurable_const).mul hy_int.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hq_bdd s hs) le_rfl))
      (norm_nonneg _)
  have hg₂_vol : ∀ t ∈ Ioo (0 : ℝ) 1,
      g₂ t = c₂ + riemannLiouvilleIntegral α 0 (fun s ↦ (q s - lam) * y s) t := fun t ht ↦ by
    have hinv := leftRLIntegral_leftCaputoDeriv_of_ac hα0 hα_hi hg₂_ac (Ioo_subset_Icc_self ht)
    rw [hg₂_0, leftRLIntegral_def] at hinv
    have hcongr : riemannLiouvilleIntegral α 0 (leftCaputoDeriv 1 α 0 g₂) t =
        riemannLiouvilleIntegral α 0 (fun s ↦ (q s - lam) * y s) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ hode s ⟨hs.1, hs.2.trans ht.2⟩
    rw [hcongr] at hinv
    exact eq_add_of_sub_eq' hinv.symm
  have hae := leftRLIntegral_leftRLDeriv_ae hα0 hα_hi zero_lt_one hy_int hg₁_ac hg₁_eq
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [hg₁_0] at ht
  have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hmem.2.le
  have hrl_lhs : leftRLIntegral α 0 (leftRLDeriv 1 α 0 y) t =
      c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) +
        leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * y s) t := by
    have hcongr : leftRLIntegral α 0 (leftRLDeriv 1 α 0 y) t =
        riemannLiouvilleIntegral α 0
          ((fun _ : ℝ ↦ c₂) + riemannLiouvilleIntegral α 0 (fun r ↦ (q r - lam) * y r)) t := by
      rw [leftRLIntegral_def]
      exact riemannLiouvilleIntegral_congr fun s hs ↦
        (hg₂_eq ⟨hs.1, hs.2.trans hmem.2⟩).trans (hg₂_vol s ⟨hs.1, hs.2.trans hmem.2⟩)
    have hInt1 : RiemannLiouvilleIntegrable α 0 (fun _ : ℝ ↦ c₂) t :=
      continuousOn_const.riemannLiouvilleIntegrable hα0
    have hInt2 : RiemannLiouvilleIntegrable α 0
        (riemannLiouvilleIntegral α 0 (fun r ↦ (q r - lam) * y r)) t := by
      have hg₂_cont : ContinuousOn g₂ (Icc 0 t) := by
        simpa [uIcc_of_le zero_le_one] using
          hg₂_ac.continuousOn.mono
            (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hmem.2.le)
      have h1 := (hg₂_cont.sub (continuousOn_const (c := c₂))).riemannLiouvilleIntegrable hα0
      rw [riemannLiouvilleIntegrable_iff] at h1 ⊢
      refine h1.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      have hvol := hg₂_vol s ⟨hs.1, hs.2.trans hmem.2⟩
      simp [hvol]
    rw [hcongr, riemannLiouvilleIntegral_add hInt1 hInt2,
      riemannLiouvilleIntegral_const hα0 hmem.1.le c₂,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα0 hα0 (by linarith)
        hmem.1.le (hqy_int.mono_set hsub),
      show α + α = 2 * α by ring, sub_zero, Complex.real_smul, mul_comm, leftRLIntegral_def]
  rw [hrl_lhs] at ht
  rw [primaryVolterraRHS_def]
  rw [Complex.real_smul, sub_zero, mul_comm _ c₁] at ht
  linear_combination -ht

/-! ### Picard Successive Approximations and Global Existence (Equations (3.2)–(3.8)) -/

/-- Base term $y_0(t) = c_1 \frac{t^{\alpha - 1}}{\Gamma(\alpha)} +
c_2 \frac{t^\alpha}{\Gamma(\alpha + 1)}$ of the Picard iteration (Equation (3.3)). -/
noncomputable def picardY0 (α : ℝ) (c₁ c₂ : ℂ) (t : ℝ) : ℂ :=
  c₁ * ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) + c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ)

/-- Definitional unfolding of `picardY0`. -/
lemma picardY0_def (α : ℝ) (c₁ c₂ : ℂ) (t : ℝ) :
    picardY0 α c₁ c₂ t =
      c₁ * ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) +
        c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) := by
  rw [picardY0]

/-- Telescoping Neumann-series term $u_n(t, \lambda) = y_n(t, \lambda) - y_{n-1}(t, \lambda)$
($n \ge 1$) with $u_0 = y_0$ (Equations (3.4)–(3.7)). -/
noncomputable def picardTerm (α : ℝ) (lam c₁ c₂ : ℂ) (q : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => picardY0 α c₁ c₂
  | n + 1 => fun t ↦ leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * picardTerm α lam c₁ c₂ q n s) t

/-- Base case of `picardTerm`. -/
lemma picardTerm_zero (α : ℝ) (lam c₁ c₂ : ℂ) (q : ℝ → ℂ) :
    picardTerm α lam c₁ c₂ q 0 = picardY0 α c₁ c₂ := by
  rw [picardTerm]

/-- Inductive step of `picardTerm`. -/
lemma picardTerm_succ (α : ℝ) (lam c₁ c₂ : ℂ) (q : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    picardTerm α lam c₁ c₂ q (n + 1) t =
      leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * picardTerm α lam c₁ c₂ q n s) t := by
  rw [picardTerm]

/-- Picard iterate $y_n(t, \lambda)$ defined by Equation (3.2). -/
noncomputable def picardIter (α : ℝ) (lam c₁ c₂ : ℂ) (q : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => picardY0 α c₁ c₂
  | n + 1 => fun t ↦ picardY0 α c₁ c₂ t +
      leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * picardIter α lam c₁ c₂ q n s) t

/-- Global solution $y(t, \lambda) = \sum_{n=0}^\infty u_n(t, \lambda)$ of the primary Volterra
equation (Equation (3.6)). -/
noncomputable def volterraSol (α : ℝ) (lam c₁ c₂ : ℂ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, picardTerm α lam c₁ c₂ q n t

/-- Definitional unfolding of `volterraSol`. -/
lemma volterraSol_def (α : ℝ) (lam c₁ c₂ : ℂ) (q : ℝ → ℂ) (t : ℝ) :
    volterraSol α lam c₁ c₂ q t = ∑' n : ℕ, picardTerm α lam c₁ c₂ q n t := by rw [volterraSol]

/-- Continuity on $[0, 1]$ of the smoothing integral $\mathcal{I}_{0^+}^{2\alpha} f$
for $1/2 < \alpha$ and any $f \in L^1(0, 1)$. -/
theorem continuousOn_leftRLIntegral_two_alpha_of_integrableOn {α : ℝ} {f : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hf : IntegrableOn f (Ioo 0 1)) :
    ContinuousOn (leftRLIntegral (2 * α) 0 f) (Icc 0 1) := by
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  intro t₀ ht₀
  let K : ℝ → ℝ → ℂ := fun t s ↦
    (Ioo 0 t).indicator (fun s ↦ ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) • f s) s
  have hEq : ∀ t ∈ Icc (0 : ℝ) 1,
      leftRLIntegral (2 * α) 0 f t = ∫ s in Ioo (0 : ℝ) 1, K t s := fun t ht ↦ by
    rw [leftRLIntegral_def, riemannLiouvilleIntegral_def,
      ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2),
      ← integral_indicator measurableSet_Ioo]
  have hlim : Tendsto (fun t : ℝ ↦ ∫ s in Ioo (0 : ℝ) 1, K t s) (𝓝[Icc 0 1] t₀)
      (𝓝 (∫ s in Ioo (0 : ℝ) 1, K t₀ s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun s : ℝ ↦ (Real.Gamma (2 * α))⁻¹ * ‖f s‖) ?_ ?_
      (hf.norm.const_mul _) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
      exact (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ _ ↦ Or.inr h2α1.le).div_const _).aestronglyMeasurable measurableSet_Ioo).smul hf.1
    · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [K]
      by_cases hst : s ∈ Ioo 0 t
      · rw [indicator_of_mem hst, norm_smul, Real.norm_of_nonneg (by
          have : 0 ≤ t - s := sub_nonneg.mpr hst.2.le; positivity)]
        have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr hst.2.le) (by linarith [ht.2, hs.1]) h2α1.le
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (inv_nonneg.mpr hG2α.le) hpow_le) (norm_nonneg _)
      · rw [indicator_of_notMem hst, norm_zero]
        positivity
    · have hne_ae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), s ≠ t₀ := by
        rw [ae_iff]
        have hsub : {s : ℝ | ¬ s ≠ t₀} ⊆ {t₀} := fun s hs ↦ not_not.mp hs
        exact measure_mono_null hsub (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_ae] with s hs hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝[Icc 0 1] t₀,
            K t s = ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) • f s := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t ht
          exact indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs.1, mem_Ioi.mp ht⟩) _
        have hcont : ContinuousAt (fun t : ℝ ↦
            ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) • f s) t₀ :=
          (((continuousAt_id.sub continuousAt_const).rpow_const (Or.inr h2α1.le)).div_const _).smul
            continuousAt_const
        have hlim' : Tendsto (fun t ↦ K t s) (𝓝[Icc 0 1] t₀)
            (𝓝 (((t₀ - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) • f s)) :=
          (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
        simpa only [K, indicator_of_mem (show s ∈ Ioo 0 t₀ from ⟨hs.1, hlt⟩)] using hlim'
      · have hev : ∀ᶠ t in 𝓝[Icc 0 1] t₀, K t s = 0 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t ht
          exact indicator_of_notMem
            (show s ∉ Ioo 0 t from fun hmem ↦ (not_lt.mpr (mem_Iio.mp ht).le) hmem.2) _
        have hlim' : Tendsto (fun t ↦ K t s) (𝓝[Icc 0 1] t₀) (𝓝 0) :=
          tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        simpa only [K, indicator_of_notMem (show s ∉ Ioo 0 t₀ from fun h ↦ hgt.not_gt h.2)]
          using hlim'
  rw [ContinuousWithinAt, hEq t₀ ht₀]
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hEq t ht).symm)

private lemma integrableOn_picardTerm_aux {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ∀ n : ℕ,
      AEStronglyMeasurable (picardTerm α lam c₁ c₂ q n) (volume.restrict (Ioo 0 1)) ∧
      IntegrableOn (picardTerm α lam c₁ c₂ q n) (Ioo 0 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ‖picardTerm α lam c₁ c₂ q n t‖ ≤
        (Q + ‖lam‖) ^ n *
          (‖c₁‖ * t ^ (2 * (n : ℝ) * α + α - 1) / Real.Gamma (2 * (n : ℝ) * α + α) +
            ‖c₂‖ * t ^ (2 * (n : ℝ) * α + α) / Real.Gamma (2 * (n : ℝ) * α + α + 1))) := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos h2α
  intro n
  induction n with
  | zero =>
    have hcont : ContinuousOn (picardY0 α c₁ c₂) (Ioo 0 1) := by
      have hp : ∀ r : ℝ, ContinuousOn (fun s : ℝ ↦ s ^ r) (Ioo 0 1) := fun r ↦
        ContinuousOn.rpow_const continuousOn_id fun s (hs : s ∈ Ioo 0 1) ↦ Or.inl hs.1.ne'
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((hp (α - 1)).div_const _))).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((hp α).div_const _)))
    have hbd : ∀ t ∈ Ioc (0 : ℝ) 1, ‖picardTerm α lam c₁ c₂ q 0 t‖ ≤
        (Q + ‖lam‖) ^ 0 *
          (‖c₁‖ * t ^ (2 * (0 : ℕ) * α + α - 1) / Real.Gamma (2 * (0 : ℕ) * α + α) +
            ‖c₂‖ * t ^ (2 * (0 : ℕ) * α + α) / Real.Gamma (2 * (0 : ℕ) * α + α + 1)) := by
      intro t ht
      simp only [picardTerm, picardY0, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul,
        zero_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (Real.rpow_nonneg ht.1.le _) hGα.le), mul_div_assoc]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (Real.rpow_nonneg ht.1.le _) hGα1.le), mul_div_assoc]
    have hint1 : IntegrableOn (fun s : ℝ ↦ ‖c₁‖ * s ^ (α - 1) / Real.Gamma α) (Ioo 0 1) := by
      have hr : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      exact (hr.const_mul ‖c₁‖).div_const (Real.Gamma α)
    have hint2 : IntegrableOn (fun s : ℝ ↦ ‖c₂‖ * s ^ α / Real.Gamma (α + 1)) (Ioo 0 1) := by
      have hr : IntegrableOn (fun s : ℝ ↦ s ^ α) (Ioo 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      exact (hr.const_mul ‖c₂‖).div_const (Real.Gamma (α + 1))
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_, hbd⟩
    refine (hint1.add hint2).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h := hbd s ⟨hs.1, hs.2.le⟩
    simpa only [Pi.add_apply, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      using h
  | succ n ih =>
    rcases ih with ⟨hmeas_n, hint_n, hbd_n⟩
    have hqn_int : IntegrableOn (fun s ↦ (q s - lam) * picardTerm α lam c₁ c₂ q n s) (Ioo 0 1) := by
      refine (hint_n.norm.const_mul (Q + ‖lam‖)).mono'
        ((hq_meas.sub aestronglyMeasurable_const).mul hmeas_n) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hq_bdd s hs) le_rfl))
        (norm_nonneg _)
    have hcont_succ : ContinuousOn (picardTerm α lam c₁ c₂ q (n + 1)) (Icc 0 1) :=
      continuousOn_leftRLIntegral_two_alpha_of_integrableOn hα_lo hqn_int
    refine ⟨(hcont_succ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo,
      hcont_succ.integrableOn_Icc.mono_set Ioo_subset_Icc_self, fun t ht ↦ ?_⟩
    have hbd_rhs : ‖leftRLIntegral (2 * α) 0
          (fun s ↦ (q s - lam) * picardTerm α lam c₁ c₂ q n s) t‖ ≤
        (Q + ‖lam‖) ^ (n + 1) *
          (‖c₁‖ * t ^ (2 * ((n + 1 : ℕ) : ℝ) * α + α - 1) /
              Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α) +
            ‖c₂‖ * t ^ (2 * ((n + 1 : ℕ) : ℝ) * α + α) /
              Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α + 1)) := by
      let A₁ : ℝ := ‖c₁‖ / Real.Gamma (2 * (n : ℝ) * α + α)
      let A₂ : ℝ := ‖c₂‖ / Real.Gamma (2 * (n : ℝ) * α + α + 1)
      let p₁ : ℝ := 2 * (n : ℝ) * α + α - 1
      let p₂ : ℝ := 2 * (n : ℝ) * α + α
      have hp₁ : -1 < p₁ := by dsimp [p₁]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hp₂ : -1 < p₂ := by dsimp [p₂]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hG₁_pos : 0 < Real.Gamma (2 * (n : ℝ) * α + α) :=
        Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hG₂_pos : 0 < Real.Gamma (2 * (n : ℝ) * α + α + 1) :=
        Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hint_p₁ : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
          s ^ p₁) (Ioo 0 t) := by
        simpa [smul_eq_mul, sub_zero] using
          riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_sub_rpow h2α hp₁ 0 t)
      have hint_p₂ : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
          s ^ p₂) (Ioo 0 t) := by
        simpa [smul_eq_mul, sub_zero] using
          riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_sub_rpow h2α hp₂ 0 t)
      let maj : ℝ → ℝ := fun s ↦ (Q + ‖lam‖) ^ (n + 1) *
        (A₁ * ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * s ^ p₁) +
          A₂ * ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * s ^ p₂))
      have hmaj_int : IntegrableOn maj (Ioo 0 t) :=
        ((hint_p₁.const_mul A₁).add (hint_p₂.const_mul A₂)).const_mul _
      rw [leftRLIntegral_def, riemannLiouvilleIntegral_def]
      have hnorm_le : ‖∫ s in Ioo 0 t, ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) •
            ((q s - lam) * picardTerm α lam c₁ c₂ q n s)‖ ≤ ∫ s in Ioo 0 t, maj s := by
        refine norm_integral_le_of_norm_le hmaj_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts_nn : 0 ≤ (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) :=
          div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG2α.le
        have hmem_s : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans ht.2⟩
        have hq_s : ‖q s - lam‖ ≤ Q + ‖lam‖ :=
          (norm_sub_le _ _).trans (add_le_add (hq_bdd s ⟨hs.1, hs.2.trans_le ht.2⟩) le_rfl)
        rw [norm_smul, Real.norm_of_nonneg hts_nn, norm_mul]
        have hmul := mul_le_mul hq_s (hbd_n s hmem_s) (norm_nonneg _) (by positivity)
        have hstep := mul_le_mul_of_nonneg_left hmul hts_nn
        dsimp only [maj, A₁, A₂, p₁, p₂]
        calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
              (‖q s - lam‖ * ‖picardTerm α lam c₁ c₂ q n s‖)
            ≤ (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
                ((Q + ‖lam‖) * ((Q + ‖lam‖) ^ n *
                  (‖c₁‖ * s ^ (2 * (n : ℝ) * α + α - 1) / Real.Gamma (2 * (n : ℝ) * α + α) +
                    ‖c₂‖ * s ^ (2 * (n : ℝ) * α + α) /
                      Real.Gamma (2 * (n : ℝ) * α + α + 1)))) := hstep
          _ = _ := by rw [pow_succ']; ring
      have heval : ∫ s in Ioo 0 t, maj s =
          (Q + ‖lam‖) ^ (n + 1) *
            (‖c₁‖ * t ^ (2 * ((n + 1 : ℕ) : ℝ) * α + α - 1) /
                Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α) +
              ‖c₂‖ * t ^ (2 * ((n + 1 : ℕ) : ℝ) * α + α) /
                Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α + 1)) := by
        dsimp only [maj]
        rw [integral_const_mul, integral_add (hint_p₁.const_mul A₁) (hint_p₂.const_mul A₂),
          integral_const_mul, integral_const_mul]
        have hI₁ : (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * s ^ p₁) =
            Real.Gamma (p₁ + 1) / Real.Gamma (2 * α + p₁ + 1) * t ^ (2 * α + p₁) := by
          have h := leftRLIntegral_rpow h2α hp₁ ht.1
          rw [leftRLIntegral_def, riemannLiouvilleIntegral_def] at h
          simpa [smul_eq_mul] using h
        have hI₂ : (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * s ^ p₂) =
            Real.Gamma (p₂ + 1) / Real.Gamma (2 * α + p₂ + 1) * t ^ (2 * α + p₂) := by
          have h := leftRLIntegral_rpow h2α hp₂ ht.1
          rw [leftRLIntegral_def, riemannLiouvilleIntegral_def] at h
          simpa [smul_eq_mul] using h
        rw [hI₁, hI₂]
        dsimp only [A₁, A₂, p₁, p₂]
        have h1 : 2 * (n : ℝ) * α + α - 1 + 1 = 2 * (n : ℝ) * α + α := by ring
        have h2 : 2 * α + (2 * (n : ℝ) * α + α - 1) + 1 = 2 * ((n + 1 : ℕ) : ℝ) * α + α := by
          push_cast; ring
        have h3 : 2 * α + (2 * (n : ℝ) * α + α - 1) = 2 * ((n + 1 : ℕ) : ℝ) * α + α - 1 := by
          push_cast; ring
        have h4 : 2 * α + (2 * (n : ℝ) * α + α) + 1 = 2 * ((n + 1 : ℕ) : ℝ) * α + α + 1 := by
          push_cast; ring
        have h5 : 2 * α + (2 * (n : ℝ) * α + α) = 2 * ((n + 1 : ℕ) : ℝ) * α + α := by
          push_cast; ring
        rw [h1, h2, h3, h4, h5]
        congr 1
        field_simp [hG₁_pos.ne', hG₂_pos.ne']
      exact hnorm_le.trans_eq heval
    exact hbd_rhs

/-- Norm bound on the $n$-th Neumann-series term (Equations (3.4)–(3.7)). -/
theorem norm_picardTerm_le {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) (n : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖picardTerm α lam c₁ c₂ q n t‖ ≤
      (Q + ‖lam‖) ^ n *
        (‖c₁‖ * t ^ (2 * (n : ℝ) * α + α - 1) / Real.Gamma (2 * (n : ℝ) * α + α) +
          ‖c₂‖ * t ^ (2 * (n : ℝ) * α + α) / Real.Gamma (2 * (n : ℝ) * α + α + 1)) :=
  (integrableOn_picardTerm_aux hα_lo hα_hi hQ hq_meas hq_bdd n).2.2 t ht

/-- Integrability on $(0, 1)$ of each Neumann-series term `picardTerm`. -/
lemma integrableOn_picardTerm {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) (n : ℕ) :
    IntegrableOn (picardTerm α lam c₁ c₂ q n) (Ioo 0 1) :=
  (integrableOn_picardTerm_aux hα_lo hα_hi hQ hq_meas hq_bdd n).2.1

/-- At $t = 0$, every higher Neumann term $u_{n+1}(0, \lambda)$ vanishes, and for $c_1 = 0$
every term $u_n(0, \lambda)$ vanishes. -/
lemma picardTerm_succ_zero (α : ℝ) (lam c₁ c₂ : ℂ) (q : ℝ → ℂ) (n : ℕ) :
    picardTerm α lam c₁ c₂ q (n + 1) 0 = 0 := by
  simp [picardTerm, leftRLIntegral_def]

lemma picardTerm_zero_c1_zero {α : ℝ} (hα : 0 < α) (lam c₂ : ℂ) (q : ℝ → ℂ) (n : ℕ) :
    picardTerm α lam 0 c₂ q n 0 = 0 := by
  cases n with
  | zero => simp [picardTerm, picardY0, Real.zero_rpow hα.ne']
  | succ n => exact picardTerm_succ_zero α lam 0 c₂ q n

/-- Continuity of each Neumann-series term $u_n$: continuous on $[0, 1]$ for all $n \ge 1$
(and for all $n \ge 0$ when $c_1 = 0$), and continuous on $(0, 1]$ for all $n \ge 0$. -/
theorem continuousOn_picardTerm_succ {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) (n : ℕ) :
    ContinuousOn (picardTerm α lam c₁ c₂ q (n + 1)) (Icc 0 1) := by
  have haux := integrableOn_picardTerm_aux (lam := lam) (c₁ := c₁) (c₂ := c₂) hα_lo hα_hi hQ
    hq_meas hq_bdd n
  have hqn_int : IntegrableOn (fun s ↦ (q s - lam) * picardTerm α lam c₁ c₂ q n s) (Ioo 0 1) := by
    refine (haux.2.1.norm.const_mul (Q + ‖lam‖)).mono'
      ((hq_meas.sub aestronglyMeasurable_const).mul haux.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hq_bdd s hs) le_rfl))
      (norm_nonneg _)
  exact continuousOn_leftRLIntegral_two_alpha_of_integrableOn hα_lo hqn_int

/-- Exact telescoping identity $y_n(t, \lambda) = \sum_{k=0}^n u_k(t, \lambda)$ connecting the
Picard iterates (Equation (3.2)) to the Neumann series (Equation (3.6)). -/
theorem picardIter_eq_sum_picardTerm {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    picardIter α lam c₁ c₂ q n t = ∑ k ∈ Finset.range (n + 1), picardTerm α lam c₁ c₂ q k t := by
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hint_k : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, RiemannLiouvilleIntegrable (2 * α) 0
      (fun s ↦ (q s - lam) * picardTerm α lam c₁ c₂ q k s) t := fun t ht k ↦ by
    have haux := integrableOn_picardTerm_aux (lam := lam) (c₁ := c₁) (c₂ := c₂) hα_lo hα_hi hQ
      hq_meas hq_bdd k
    have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
    rw [riemannLiouvilleIntegrable_iff]
    refine ((haux.2.1.mono_set hsub).norm.const_mul ((Q + ‖lam‖) / Real.Gamma (2 * α))).mono'
      ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ _ ↦ Or.inr h2α1.le).div_const _).aestronglyMeasurable measurableSet_Ioo).smul
        (((hq_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
          aestronglyMeasurable_const).mul
          (haux.1.mono_measure (Measure.restrict_mono hsub le_rfl)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
      Real.rpow_le_one hts_nn (by linarith [ht.2, hs.1]) h2α1.le
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul]
    have hq_s : ‖q s - lam‖ ≤ Q + ‖lam‖ :=
      (norm_sub_le _ _).trans (add_le_add (hq_bdd s (hsub hs)) le_rfl)
    calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * (‖q s - lam‖ * ‖picardTerm α lam c₁ c₂ q k s‖)
        ≤ 1 / Real.Gamma (2 * α) * ((Q + ‖lam‖) * ‖picardTerm α lam c₁ c₂ q k s‖) :=
          mul_le_mul (div_le_div_of_nonneg_right hpow_le hG2α.le)
            (mul_le_mul_of_nonneg_right hq_s (norm_nonneg _)) (by positivity) (by positivity)
      _ = (Q + ‖lam‖) / Real.Gamma (2 * α) * ‖picardTerm α lam c₁ c₂ q k s‖ := by ring
  induction n generalizing t with
  | zero => simp [picardIter, picardTerm]
  | succ n ih =>
    rw [picardIter, Finset.sum_range_succ']
    dsimp only
    have hcongr : leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * picardIter α lam c₁ c₂ q n s) t =
        riemannLiouvilleIntegral (2 * α) 0
          (fun s ↦ ∑ k ∈ Finset.range (n + 1), (q s - lam) * picardTerm α lam c₁ c₂ q k s) t := by
      rw [leftRLIntegral_def]
      exact riemannLiouvilleIntegral_congr fun s hs ↦ by
        rw [ih ⟨hs.1.le, hs.2.le.trans ht.2⟩, Finset.mul_sum]
    rw [hcongr]
    have hsum_int : ∀ m : ℕ,
        riemannLiouvilleIntegral (2 * α) 0
          (fun s ↦ ∑ k ∈ Finset.range m, (q s - lam) * picardTerm α lam c₁ c₂ q k s) t =
        ∑ k ∈ Finset.range m,
          riemannLiouvilleIntegral (2 * α) 0
            (fun s ↦ (q s - lam) * picardTerm α lam c₁ c₂ q k s) t := by
      intro m
      induction m with
      | zero => simp [riemannLiouvilleIntegral_def]
      | succ m ihm =>
        have hInt_m : RiemannLiouvilleIntegrable (2 * α) 0
            (fun s ↦ ∑ k ∈ Finset.range m, (q s - lam) * picardTerm α lam c₁ c₂ q k s) t := by
          clear ihm
          induction m with
          | zero => simp [riemannLiouvilleIntegrable_iff]
          | succ j ihj =>
            rw [riemannLiouvilleIntegrable_iff] at ihj ⊢
            have heq : (fun s ↦ ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) •
                  ∑ k ∈ Finset.range (j + 1), (q s - lam) * picardTerm α lam c₁ c₂ q k s) =
                (fun s ↦ ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) •
                  ∑ k ∈ Finset.range j, (q s - lam) * picardTerm α lam c₁ c₂ q k s) +
                fun s ↦ ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) •
                  ((q s - lam) * picardTerm α lam c₁ c₂ q j s) := by
              ext s; simp [Finset.sum_range_succ, smul_add]
            rw [heq]
            exact ihj.add (hint_k t ht j)
        have hstep : (fun s ↦ ∑ k ∈ Finset.range (m + 1),
              (q s - lam) * picardTerm α lam c₁ c₂ q k s) =
            (fun s ↦ ∑ k ∈ Finset.range m, (q s - lam) * picardTerm α lam c₁ c₂ q k s) +
              fun s ↦ (q s - lam) * picardTerm α lam c₁ c₂ q m s := by
          ext s; simp [Finset.sum_range_succ]
        rw [hstep, riemannLiouvilleIntegral_add hInt_m (hint_k t ht m), ihm, Finset.sum_range_succ]
    rw [hsum_int (n + 1), add_comm]
    simp only [picardTerm, leftRLIntegral_def]

/-- Summability of the Mittag-Leffler majorant series for the Picard terms. -/
lemma summable_picardMajorant {α K : ℝ} (hα_lo : 1 / 2 < α) (_hK : 0 ≤ K)
    (c₁ c₂ : ℂ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ K ^ n *
      (‖c₁‖ * t ^ (2 * (n : ℝ) * α + α - 1) / Real.Gamma (2 * (n : ℝ) * α + α) +
        ‖c₂‖ * t ^ (2 * (n : ℝ) * α + α) / Real.Gamma (2 * (n : ℝ) * α + α + 1))) := by
  have h2α : 0 < 2 * α := by linarith
  have h1 := (Real.hasSum_mittagLeffler h2α α (K * t ^ (2 * α))).summable.mul_left
    (‖c₁‖ * t ^ (α - 1))
  have h2 := (Real.hasSum_mittagLeffler h2α (α + 1) (K * t ^ (2 * α))).summable.mul_left
    (‖c₂‖ * t ^ α)
  refine (h1.add h2).congr fun n ↦ ?_
  have hpow : (K * t ^ (2 * α)) ^ n = K ^ n * t ^ (2 * (n : ℝ) * α) := by
    rw [mul_pow, ← Real.rpow_natCast (t ^ (2 * α)), ← Real.rpow_mul ht.le]
    congr 2; ring
  have h1' : t ^ (α - 1) * t ^ (2 * (n : ℝ) * α) = t ^ (2 * (n : ℝ) * α + α - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have h2' : t ^ α * t ^ (2 * (n : ℝ) * α) = t ^ (2 * (n : ℝ) * α + α) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hg1 : 2 * α * (n : ℝ) + α = 2 * (n : ℝ) * α + α := by ring
  have hg2 : 2 * α * (n : ℝ) + (α + 1) = 2 * (n : ℝ) * α + α + 1 := by ring
  rw [hpow, hg1, hg2]
  linear_combination
    ‖c₁‖ * K ^ n / Real.Gamma (2 * (n : ℝ) * α + α) * h1' +
    ‖c₂‖ * K ^ n / Real.Gamma (2 * (n : ℝ) * α + α + 1) * h2'

/-- Summability of `‖picardTerm n t‖` for all $t \in (0, 1]$. -/
theorem summable_norm_picardTerm {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Summable fun n : ℕ ↦ ‖picardTerm α lam c₁ c₂ q n t‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_picardTerm_le hα_lo hα_hi hQ hq_meas hq_bdd n ht)
    (summable_picardMajorant hα_lo (by positivity) c₁ c₂ ht.1)

/-- Exact Mittag-Leffler norm bound on `volterraSol` (Section 3, Equations (3.6)–(3.7)):
$$\|y(t, \lambda)\| \le \|c_1\| t^{\alpha - 1} E_{2\alpha, \alpha}((Q + \|\lambda\|) t^{2\alpha}) +
  \|c_2\| t^\alpha E_{2\alpha, \alpha + 1}((Q + \|\lambda\|) t^{2\alpha}).$$ -/
theorem norm_volterraSol_le {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖volterraSol α lam c₁ c₂ q t‖ ≤
      ‖c₁‖ * t ^ (α - 1) * Real.mittagLeffler (2 * α) α ((Q + ‖lam‖) * t ^ (2 * α)) +
        ‖c₂‖ * t ^ α * Real.mittagLeffler (2 * α) (α + 1) ((Q + ‖lam‖) * t ^ (2 * α)) := by
  have h2α : 0 < 2 * α := by linarith
  have hs_n := summable_norm_picardTerm (lam := lam) (c₁ := c₁) (c₂ := c₂) hα_lo hα_hi hQ hq_meas
    hq_bdd ht
  have hs_maj := summable_picardMajorant hα_lo (by positivity : 0 ≤ Q + ‖lam‖) c₁ c₂ ht.1
  have h1 := (Real.hasSum_mittagLeffler h2α α ((Q + ‖lam‖) * t ^ (2 * α))).mul_left
    (‖c₁‖ * t ^ (α - 1))
  have h2 := (Real.hasSum_mittagLeffler h2α (α + 1) ((Q + ‖lam‖) * t ^ (2 * α))).mul_left
    (‖c₂‖ * t ^ α)
  have hsum_eq : (∑' n : ℕ, (Q + ‖lam‖) ^ n *
        (‖c₁‖ * t ^ (2 * (n : ℝ) * α + α - 1) / Real.Gamma (2 * (n : ℝ) * α + α) +
          ‖c₂‖ * t ^ (2 * (n : ℝ) * α + α) / Real.Gamma (2 * (n : ℝ) * α + α + 1))) =
      ‖c₁‖ * t ^ (α - 1) * Real.mittagLeffler (2 * α) α ((Q + ‖lam‖) * t ^ (2 * α)) +
        ‖c₂‖ * t ^ α * Real.mittagLeffler (2 * α) (α + 1) ((Q + ‖lam‖) * t ^ (2 * α)) := by
    refine (HasSum.tsum_eq ?_)
    refine (h1.add h2).congr_fun fun n ↦ ?_
    have hpow : ((Q + ‖lam‖) * t ^ (2 * α)) ^ n = (Q + ‖lam‖) ^ n * t ^ (2 * (n : ℝ) * α) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (2 * α)), ← Real.rpow_mul ht.1.le]
      congr 2; ring
    have h1' : t ^ (α - 1) * t ^ (2 * (n : ℝ) * α) = t ^ (2 * (n : ℝ) * α + α - 1) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    have h2' : t ^ α * t ^ (2 * (n : ℝ) * α) = t ^ (2 * (n : ℝ) * α + α) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    have hg1 : 2 * α * (n : ℝ) + α = 2 * (n : ℝ) * α + α := by ring
    have hg2 : 2 * α * (n : ℝ) + (α + 1) = 2 * (n : ℝ) * α + α + 1 := by ring
    rw [hpow, hg1, hg2]
    linear_combination
      -(‖c₁‖ * (Q + ‖lam‖) ^ n / Real.Gamma (2 * (n : ℝ) * α + α) * h1' +
        ‖c₂‖ * (Q + ‖lam‖) ^ n / Real.Gamma (2 * (n : ℝ) * α + α + 1) * h2')
  rw [volterraSol_def]
  exact (norm_tsum_le_tsum_norm hs_n).trans
    ((hs_n.tsum_le_tsum (fun n ↦
        norm_picardTerm_le hα_lo hα_hi hQ hq_meas hq_bdd n ht) hs_maj).trans_eq
      hsum_eq)

/-- At $t = 0$ with $c_1 = 0$, `volterraSol α lam 0 c₂ q 0 = 0`. -/
@[simp] theorem volterraSol_zero_c1_zero {α : ℝ} (hα : 0 < α) (lam c₂ : ℂ) (q : ℝ → ℂ) :
    volterraSol α lam 0 c₂ q 0 = 0 := by
  simp [volterraSol_def, picardTerm_zero_c1_zero hα]

/-- Section 3 *a priori* estimate (Equation (3.8)): for $c_1 = 0$, $t \in [0, 1]$, and
$\|\lambda\| \le \Lambda$,
$$\|y(t, \lambda)\| \le \|c_2\| \, E_{2\alpha, \alpha + 1}(Q + \Lambda).$$ -/
theorem norm_volterraSol_zero_le_apriori {α Q Λ : ℝ} {lam c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q)
    (hlam : ‖lam‖ ≤ Λ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖volterraSol α lam 0 c₂ q t‖ ≤ ‖c₂‖ * Real.mittagLeffler (2 * α) (α + 1) (Q + Λ) := by
  have h2α : 0 < 2 * α := by linarith
  have hΛ : 0 ≤ Λ := (norm_nonneg lam).trans hlam
  have hml_nonneg : 0 ≤ Real.mittagLeffler (2 * α) (α + 1) (Q + Λ) := by
    rw [← (Real.hasSum_mittagLeffler h2α (α + 1) (Q + Λ)).tsum_eq]
    exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (by positivity) n)
      (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [volterraSol_zero_c1_zero (by linarith), norm_zero]
    exact mul_nonneg (norm_nonneg _) hml_nonneg
  · have hbd := norm_volterraSol_le (lam := lam) (c₁ := 0) (c₂ := c₂) hα_lo hα_hi hQ hq_meas
      hq_bdd ⟨ht_pos, ht.2⟩
    simp only [norm_zero, zero_mul, zero_add] at hbd
    have htα : t ^ α ≤ 1 := Real.rpow_le_one ht_pos.le ht.2 (by linarith)
    have hml_le : Real.mittagLeffler (2 * α) (α + 1) ((Q + ‖lam‖) * t ^ (2 * α)) ≤
        Real.mittagLeffler (2 * α) (α + 1) (Q + Λ) := by
      have harg : (Q + ‖lam‖) * t ^ (2 * α) ≤ Q + Λ := by
        have ht2α : t ^ (2 * α) ≤ 1 := Real.rpow_le_one ht_pos.le ht.2 h2α.le
        calc (Q + ‖lam‖) * t ^ (2 * α) ≤ (Q + ‖lam‖) * 1 :=
              mul_le_mul_of_nonneg_left ht2α (by positivity)
          _ = Q + ‖lam‖ := mul_one _
          _ ≤ Q + Λ := by linarith
      rw [← (Real.hasSum_mittagLeffler h2α (α + 1) _).tsum_eq,
        ← (Real.hasSum_mittagLeffler h2α (α + 1) (Q + Λ)).tsum_eq]
      refine (Real.hasSum_mittagLeffler h2α (α + 1) _).summable.tsum_le_tsum (fun n ↦ ?_)
        (Real.hasSum_mittagLeffler h2α (α + 1) _).summable
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) harg n)
        (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
    calc ‖volterraSol α lam 0 c₂ q t‖
        ≤ ‖c₂‖ * t ^ α * Real.mittagLeffler (2 * α) (α + 1) ((Q + ‖lam‖) * t ^ (2 * α)) := hbd
      _ ≤ ‖c₂‖ * 1 * Real.mittagLeffler (2 * α) (α + 1) (Q + Λ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left htα (norm_nonneg _)) hml_le ?_
            (by positivity)
          rw [← (Real.hasSum_mittagLeffler h2α (α + 1) _).tsum_eq]
          exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (by positivity) n)
            (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
      _ = ‖c₂‖ * Real.mittagLeffler (2 * α) (α + 1) (Q + Λ) := by ring

/-- Global existence (Section 3, Equation (3.1)): `volterraSol α lam c₁ c₂ q` satisfies the
primary Volterra integral equation (Equation (3.1)) pointwise for every $t \in (0, 1]$. -/
theorem isPrimaryVolterraSol_volterraSol {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    IsPrimaryVolterraSol α lam c₁ c₂ q (volterraSol α lam c₁ c₂ q) := by
  intro t ht
  have h2α : 0 < 2 * α := by linarith
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos h2α
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let F : ℕ → ℝ → ℂ := fun n s ↦
    ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) •
      ((q s - lam) * picardTerm α lam c₁ c₂ q n s)
  have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    have haux := integrableOn_picardTerm_aux (lam := lam) (c₁ := c₁) (c₂ := c₂) hα_lo hα_hi hQ
      hq_meas hq_bdd n
    refine ((haux.2.1.mono_set hsub).norm.const_mul ((Q + ‖lam‖) / Real.Gamma (2 * α))).mono'
      ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ _ ↦ Or.inr h2α1.le).div_const _).aestronglyMeasurable measurableSet_Ioo).smul
        (((hq_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
          aestronglyMeasurable_const).mul
          (haux.1.mono_measure (Measure.restrict_mono hsub le_rfl)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
    have hq_s : ‖q s - lam‖ ≤ Q + ‖lam‖ :=
      (norm_sub_le _ _).trans (add_le_add (hq_bdd s (hsub hs)) le_rfl)
    dsimp only [F]
    rw [norm_smul, Real.norm_of_nonneg (by
      have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), norm_mul]
    calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * (‖q s - lam‖ * ‖picardTerm α lam c₁ c₂ q n s‖)
        ≤ 1 / Real.Gamma (2 * α) * ((Q + ‖lam‖) * ‖picardTerm α lam c₁ c₂ q n s‖) :=
          mul_le_mul (div_le_div_of_nonneg_right hpow_le hG2α.le)
            (mul_le_mul_of_nonneg_right hq_s (norm_nonneg _)) (by positivity) (by positivity)
      _ = (Q + ‖lam‖) / Real.Gamma (2 * α) * ‖picardTerm α lam c₁ c₂ q n s‖ := by ring
  have hF_norm_le : ∀ n : ℕ, ∫ s, ‖F n s‖ ∂μ ≤
      (Q + ‖lam‖) ^ (n + 1) *
        (‖c₁‖ * t ^ (2 * ((n + 1 : ℕ) : ℝ) * α + α - 1) /
            Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α) +
          ‖c₂‖ * t ^ (2 * ((n + 1 : ℕ) : ℝ) * α + α) /
            Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α + 1)) := fun n ↦ by
    let A₁ : ℝ := ‖c₁‖ / Real.Gamma (2 * (n : ℝ) * α + α)
    let A₂ : ℝ := ‖c₂‖ / Real.Gamma (2 * (n : ℝ) * α + α + 1)
    let p₁ : ℝ := 2 * (n : ℝ) * α + α - 1
    let p₂ : ℝ := 2 * (n : ℝ) * α + α
    have hp₁ : -1 < p₁ := by dsimp [p₁]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hp₂ : -1 < p₂ := by dsimp [p₂]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hG₁_pos : 0 < Real.Gamma (2 * (n : ℝ) * α + α) :=
      Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hG₂_pos : 0 < Real.Gamma (2 * (n : ℝ) * α + α + 1) :=
      Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hint_p₁ : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
        s ^ p₁) (Ioo 0 t) := by
      simpa [smul_eq_mul, sub_zero] using
        riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_sub_rpow h2α hp₁ 0 t)
    have hint_p₂ : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
        s ^ p₂) (Ioo 0 t) := by
      simpa [smul_eq_mul, sub_zero] using
        riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_sub_rpow h2α hp₂ 0 t)
    let maj : ℝ → ℝ := fun s ↦ (Q + ‖lam‖) ^ (n + 1) *
      (A₁ * ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * s ^ p₁) +
        A₂ * ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * s ^ p₂))
    have hmaj_int : IntegrableOn maj (Ioo 0 t) :=
      ((hint_p₁.const_mul A₁).add (hint_p₂.const_mul A₂)).const_mul _
    have hle : ∫ s, ‖F n s‖ ∂μ ≤ ∫ s in Ioo 0 t, maj s := by
      refine setIntegral_mono_on (hF_int n).norm hmaj_int measurableSet_Ioo fun s hs ↦ ?_
      have hts_nn : 0 ≤ (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG2α.le
      have hq_s : ‖q s - lam‖ ≤ Q + ‖lam‖ :=
        (norm_sub_le _ _).trans (add_le_add (hq_bdd s (hsub hs)) le_rfl)
      have hbd_n := norm_picardTerm_le (lam := lam) (c₁ := c₁) (c₂ := c₂) hα_lo hα_hi hQ hq_meas
        hq_bdd n ⟨hs.1, hs.2.le.trans ht.2⟩
      dsimp only [F, maj, A₁, A₂, p₁, p₂]
      rw [norm_smul, Real.norm_of_nonneg hts_nn, norm_mul]
      calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
            (‖q s - lam‖ * ‖picardTerm α lam c₁ c₂ q n s‖)
          ≤ (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) *
              ((Q + ‖lam‖) * ((Q + ‖lam‖) ^ n *
                (‖c₁‖ * s ^ (2 * (n : ℝ) * α + α - 1) / Real.Gamma (2 * (n : ℝ) * α + α) +
                  ‖c₂‖ * s ^ (2 * (n : ℝ) * α + α) /
                    Real.Gamma (2 * (n : ℝ) * α + α + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hq_s hbd_n (norm_nonneg _) (by positivity)) hts_nn
        _ = _ := by rw [pow_succ']; ring
    refine hle.trans_eq ?_
    dsimp only [maj]
    rw [integral_const_mul, integral_add (hint_p₁.const_mul A₁) (hint_p₂.const_mul A₂),
      integral_const_mul, integral_const_mul]
    have hI₁ : (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * s ^ p₁) =
        Real.Gamma (p₁ + 1) / Real.Gamma (2 * α + p₁ + 1) * t ^ (2 * α + p₁) := by
      have h := leftRLIntegral_rpow h2α hp₁ ht.1
      rw [leftRLIntegral_def, riemannLiouvilleIntegral_def] at h
      simpa [smul_eq_mul] using h
    have hI₂ : (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * s ^ p₂) =
        Real.Gamma (p₂ + 1) / Real.Gamma (2 * α + p₂ + 1) * t ^ (2 * α + p₂) := by
      have h := leftRLIntegral_rpow h2α hp₂ ht.1
      rw [leftRLIntegral_def, riemannLiouvilleIntegral_def] at h
      simpa [smul_eq_mul] using h
    rw [hI₁, hI₂]
    dsimp only [A₁, A₂, p₁, p₂]
    have h1 : 2 * (n : ℝ) * α + α - 1 + 1 = 2 * (n : ℝ) * α + α := by ring
    have h2 : 2 * α + (2 * (n : ℝ) * α + α - 1) + 1 = 2 * ((n + 1 : ℕ) : ℝ) * α + α := by
      push_cast; ring
    have h3 : 2 * α + (2 * (n : ℝ) * α + α - 1) = 2 * ((n + 1 : ℕ) : ℝ) * α + α - 1 := by
      push_cast; ring
    have h4 : 2 * α + (2 * (n : ℝ) * α + α) + 1 = 2 * ((n + 1 : ℕ) : ℝ) * α + α + 1 := by
      push_cast; ring
    have h5 : 2 * α + (2 * (n : ℝ) * α + α) = 2 * ((n + 1 : ℕ) : ℝ) * α + α := by
      push_cast; ring
    rw [h1, h2, h3, h4, h5]
    congr 1
    field_simp [hG₁_pos.ne', hG₂_pos.ne']
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s, ‖F n s‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
      ((summable_nat_add_iff 1).mpr
        (summable_picardMajorant hα_lo (by positivity : 0 ≤ Q + ‖lam‖) c₁ c₂ ht.1))
  have hswap := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hrl_eq : leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * volterraSol α lam c₁ c₂ q s) t =
      ∫ s, (∑' n : ℕ, F n s) ∂μ := by
    rw [leftRLIntegral_def, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    dsimp only [F]
    rw [volterraSol_def, ← tsum_mul_left, ← tsum_const_smul'']
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (summable_norm_picardTerm (lam := lam) (c₁ := c₁) (c₂ := c₂) hα_lo hα_hi hQ hq_meas hq_bdd ht
      |>.of_norm.hasSum)
  rw [Finset.sum_range_one] at hshift
  have htail_eq : (fun n : ℕ ↦ ∫ s, F n s ∂μ) = fun n ↦ picardTerm α lam c₁ c₂ q (n + 1) t :=
    funext fun n ↦ by simp [F, picardTerm, leftRLIntegral_def, riemannLiouvilleIntegral_def, μ]
  rw [htail_eq] at hswap
  have heq_sub : ∫ s, (∑' n : ℕ, F n s) ∂μ =
      volterraSol α lam c₁ c₂ q t - picardY0 α c₁ c₂ t :=
    hswap.unique hshift
  rw [primaryVolterraRHS_def, hrl_eq, heq_sub]
  dsimp only [picardY0]
  ring

/-- Continuity of the tail $\sum_{n=1}^\infty u_n(t, \lambda)$ on $[0, 1]$ with value $0$ at
$t = 0$. -/
private lemma continuousOn_volterraSol_tail {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ContinuousOn (fun t ↦ ∑' n : ℕ, picardTerm α lam c₁ c₂ q (n + 1) t) (Icc 0 1) := by
  let u : ℕ → ℝ := fun n ↦ (Q + ‖lam‖) ^ (n + 1) *
    (‖c₁‖ / Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α) +
      ‖c₂‖ / Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α + 1))
  have hu : Summable u := by
    have h := (summable_nat_add_iff 1).mpr
      (summable_picardMajorant hα_lo (by positivity : 0 ≤ Q + ‖lam‖) c₁ c₂ one_pos)
    exact h.congr fun n ↦ by simp [u]
  refine continuousOn_tsum (fun n ↦ continuousOn_picardTerm_succ hα_lo hα_hi hQ hq_meas hq_bdd n)
    hu fun n t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [picardTerm_succ_zero, norm_zero]
    dsimp only [u]
    have hG1 : 0 < Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α) :=
      Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hG2 : 0 < Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α + 1) :=
      Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  · refine (norm_picardTerm_le hα_lo hα_hi hQ hq_meas hq_bdd (n + 1) ⟨ht_pos, ht.2⟩).trans ?_
    dsimp only [u]
    have hG1 : 0 < Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α) :=
      Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hG2 : 0 < Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) * α + α + 1) :=
      Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hp1 : t ^ (2 * ((n + 1 : ℕ) : ℝ) * α + α - 1) ≤ 1 :=
      Real.rpow_le_one ht_pos.le ht.2 (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hp2 : t ^ (2 * ((n + 1 : ℕ) : ℝ) * α + α) ≤ 1 :=
      Real.rpow_le_one ht_pos.le ht.2 (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hp1) hG1.le
    · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hp2) hG2.le

/-- Continuity of `volterraSol` on $(0, 1]$ for all $c_1, c_2, \lambda \in \mathbb{C}$
(Section 3). -/
theorem continuousOn_volterraSol_Ioc {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ContinuousOn (volterraSol α lam c₁ c₂ q) (Ioc 0 1) := by
  have hcont_y0 : ContinuousOn (picardY0 α c₁ c₂) (Ioc 0 1) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((ContinuousOn.rpow_const continuousOn_id
        fun s (hs : s ∈ Ioc 0 1) ↦ Or.inl hs.1.ne').div_const _))).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((ContinuousOn.rpow_const continuousOn_id
          fun s (hs : s ∈ Ioc 0 1) ↦ Or.inl hs.1.ne').div_const _)))
  have hcont_tail := (continuousOn_volterraSol_tail (lam := lam) (c₁ := c₁) (c₂ := c₂)
    hα_lo hα_hi hQ hq_meas hq_bdd).mono Ioc_subset_Icc_self
  refine (hcont_y0.add hcont_tail).congr fun t ht ↦ ?_
  rw [volterraSol_def,
    (summable_norm_picardTerm hα_lo hα_hi hQ hq_meas hq_bdd ht).of_norm.tsum_eq_zero_add]
  rfl

/-- Continuity criterion on $[0, 1]$ (Section 3, line 389): `volterraSol α lam c₁ c₂ q` is
continuous on $[0, 1]$ if and only if $c_1 = 0$. -/
theorem continuousOn_volterraSol_Icc_iff {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ContinuousOn (volterraSol α lam c₁ c₂ q) (Icc 0 1) ↔ c₁ = 0 := by
  have hα0 : 0 < α := by linarith
  have hcont_tail := continuousOn_volterraSol_tail (lam := lam) (c₁ := c₁) (c₂ := c₂)
    hα_lo hα_hi hQ hq_meas hq_bdd
  constructor
  · intro hcont
    by_contra hc₁
    have hnorm_c₁ : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    obtain ⟨M_t, hM_t⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_tail
    let M₂ : ℝ := ‖c₂‖ / Real.Gamma (α + 1)
    have htend : Tendsto (fun t : ℝ ↦ ‖c₁‖ / Real.Gamma α * t ^ (α - 1)) (𝓝[>] 0) atTop := by
      have hneg : Tendsto (fun t : ℝ ↦ t ^ (α - 1)) (𝓝[>] 0) atTop := by
        have h1 := tendsto_rpow_atTop (sub_pos.mpr hα_hi)
        have h2 : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
        refine (h1.comp h2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Function.comp_apply, Real.inv_rpow (mem_Ioi.mp ht).le,
          ← Real.rpow_neg (mem_Ioi.mp ht).le, neg_sub]
      exact hneg.const_mul_atTop (div_pos hnorm_c₁ hGα)
    obtain ⟨t, ht_big, ht_pos, ht_le⟩ :=
      ((htend.eventually_gt_atTop (max M 0 + max M_t 0 + M₂)).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le.le⟩
    have hsplit : volterraSol α lam c₁ c₂ q t =
        picardY0 α c₁ c₂ t + ∑' n : ℕ, picardTerm α lam c₁ c₂ q (n + 1) t :=
      (summable_norm_picardTerm hα_lo hα_hi hQ hq_meas hq_bdd
        ⟨ht_pos, ht_le.le⟩).of_norm.tsum_eq_zero_add
    have hterm1 : ‖c₁ * ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)‖ =
        ‖c₁‖ / Real.Gamma α * t ^ (α - 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
        have : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht_pos.le _; positivity)]
      ring
    have hterm2 : ‖c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ)‖ ≤ M₂ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
        have : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
        have : 0 ≤ t ^ α := Real.rpow_nonneg ht_pos.le _; positivity)]
      dsimp only [M₂]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one ht_pos.le ht_le.le hα0.le))
        (Real.Gamma_pos_of_pos (by linarith)).le
    have htri : ‖c₁ * ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)‖ ≤
        ‖volterraSol α lam c₁ c₂ q t‖ + ‖c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ)‖ +
          ‖∑' n : ℕ, picardTerm α lam c₁ c₂ q (n + 1) t‖ := by
      have hre : c₁ * ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) =
          volterraSol α lam c₁ c₂ q t - c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) -
            ∑' n : ℕ, picardTerm α lam c₁ c₂ q (n + 1) t := by
        rw [hsplit, picardY0]; ring
      rw [hre]
      calc ‖volterraSol α lam c₁ c₂ q t - c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) -
              ∑' n : ℕ, picardTerm α lam c₁ c₂ q (n + 1) t‖
          ≤ ‖volterraSol α lam c₁ c₂ q t - c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ)‖ +
              ‖∑' n : ℕ, picardTerm α lam c₁ c₂ q (n + 1) t‖ := norm_sub_le _ _
        _ ≤ (‖volterraSol α lam c₁ c₂ q t‖ + ‖c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ)‖) +
              ‖∑' n : ℕ, picardTerm α lam c₁ c₂ q (n + 1) t‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
    have h1 := (hM t ht_Icc).trans (le_max_left M 0)
    have h2 := (hM_t t ht_Icc).trans (le_max_left M_t 0)
    linarith
  · rintro rfl
    have hcont_y0 : ContinuousOn (picardY0 α 0 c₂) (Icc 0 1) := by
      have heq : picardY0 α 0 c₂ = fun t : ℝ ↦ c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) := by
        ext t; simp [picardY0]
      rw [heq]
      exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le).div_const _))
    refine (hcont_y0.add hcont_tail).congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [volterraSol_zero_c1_zero hα0, picardY0, Real.zero_rpow hα0.ne', picardTerm_succ_zero]
    · rw [volterraSol_def,
        (summable_norm_picardTerm hα_lo hα_hi hQ hq_meas hq_bdd
          ⟨ht_pos, ht.2⟩).of_norm.tsum_eq_zero_add]
      rfl

/-- Integrability of `volterraSol` on $(0, 1)$ for all $c_1, c_2, \lambda \in \mathbb{C}$. -/
theorem integrableOn_volterraSol {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    IntegrableOn (volterraSol α lam c₁ c₂ q) (Ioo 0 1) := by
  have h2α : 0 < 2 * α := by linarith
  have hcont := (continuousOn_volterraSol_Ioc (lam := lam) (c₁ := c₁) (c₂ := c₂)
    hα_lo hα_hi hQ hq_meas hq_bdd).mono Ioo_subset_Ioc_self
  have hM₁ : 0 ≤ Real.mittagLeffler (2 * α) α (Q + ‖lam‖) := by
    rw [← (Real.hasSum_mittagLeffler h2α α (Q + ‖lam‖)).tsum_eq]
    exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (by positivity) n)
      (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
  have hM₂ : 0 ≤ Real.mittagLeffler (2 * α) (α + 1) (Q + ‖lam‖) := by
    rw [← (Real.hasSum_mittagLeffler h2α (α + 1) (Q + ‖lam‖)).tsum_eq]
    exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (by positivity) n)
      (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
  have hint1 : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hint2 : IntegrableOn (fun s : ℝ ↦ s ^ α) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine ((hint1.const_mul (‖c₁‖ * Real.mittagLeffler (2 * α) α (Q + ‖lam‖))).add
    (hint2.const_mul (‖c₂‖ * Real.mittagLeffler (2 * α) (α + 1) (Q + ‖lam‖)))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hbd := norm_volterraSol_le (lam := lam) (c₁ := c₁) (c₂ := c₂) hα_lo hα_hi hQ hq_meas hq_bdd
    ⟨hs.1, hs.2.le⟩
  have harg : (Q + ‖lam‖) * s ^ (2 * α) ≤ Q + ‖lam‖ := by
    have hs2α : s ^ (2 * α) ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le h2α.le
    calc (Q + ‖lam‖) * s ^ (2 * α)
        ≤ (Q + ‖lam‖) * 1 := mul_le_mul_of_nonneg_left hs2α (by positivity)
      _ = Q + ‖lam‖ := mul_one _
  have hml1 : Real.mittagLeffler (2 * α) α ((Q + ‖lam‖) * s ^ (2 * α)) ≤
      Real.mittagLeffler (2 * α) α (Q + ‖lam‖) := by
    rw [← (Real.hasSum_mittagLeffler h2α α _).tsum_eq,
      ← (Real.hasSum_mittagLeffler h2α α (Q + ‖lam‖)).tsum_eq]
    refine (Real.hasSum_mittagLeffler h2α α _).summable.tsum_le_tsum (fun n ↦ ?_)
      (Real.hasSum_mittagLeffler h2α α _).summable
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.rpow_nonneg hs.1.le _)) harg n)
      (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
  have hml2 : Real.mittagLeffler (2 * α) (α + 1) ((Q + ‖lam‖) * s ^ (2 * α)) ≤
      Real.mittagLeffler (2 * α) (α + 1) (Q + ‖lam‖) := by
    rw [← (Real.hasSum_mittagLeffler h2α (α + 1) _).tsum_eq,
      ← (Real.hasSum_mittagLeffler h2α (α + 1) (Q + ‖lam‖)).tsum_eq]
    refine (Real.hasSum_mittagLeffler h2α (α + 1) _).summable.tsum_le_tsum (fun n ↦ ?_)
      (Real.hasSum_mittagLeffler h2α (α + 1) _).summable
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.rpow_nonneg hs.1.le _)) harg n)
      (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
  refine hbd.trans ?_
  have hs1 : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.1.le _
  have hs2 : 0 ≤ s ^ α := Real.rpow_nonneg hs.1.le _
  have h1 := mul_le_mul_of_nonneg_left hml1 (mul_nonneg (norm_nonneg c₁) hs1)
  have h2 := mul_le_mul_of_nonneg_left hml2 (mul_nonneg (norm_nonneg c₂) hs2)
  dsimp only [Pi.add_apply]
  linarith

/-- Section 3 uniqueness (Gronwall inequality): any two $L^1(0, 1)$ solutions of Equation (3.1)
on $(0, 1]$ coincide pointwise on $(0, 1]$. -/
theorem eqOn_of_isPrimaryVolterraSol {α Q : ℝ} {lam c₁ c₂ : ℂ} {q y z : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (_hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q)
    (hy_int : IntegrableOn y (Ioo 0 1))
    (hz_int : IntegrableOn z (Ioo 0 1))
    (hy : IsPrimaryVolterraSol α lam c₁ c₂ q y)
    (hz : IsPrimaryVolterraSol α lam c₁ c₂ q z) :
    EqOn y z (Ioc 0 1) := by
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hrl_int : ∀ (f : ℝ → ℂ), IntegrableOn f (Ioo 0 1) → ∀ t ∈ Ioc (0 : ℝ) 1,
      RiemannLiouvilleIntegrable (2 * α) 0 (fun s ↦ (q s - lam) * f s) t := fun f hf t ht ↦ by
    have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
    rw [riemannLiouvilleIntegrable_iff]
    refine ((hf.mono_set hsub).norm.const_mul ((Q + ‖lam‖) / Real.Gamma (2 * α))).mono'
      ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ _ ↦ Or.inr h2α1.le).div_const _).aestronglyMeasurable measurableSet_Ioo).smul
        (((hq_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
          aestronglyMeasurable_const).mul
          (hf.1.mono_measure (Measure.restrict_mono hsub le_rfl)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
    have hq_s : ‖q s - lam‖ ≤ Q + ‖lam‖ :=
      (norm_sub_le _ _).trans (add_le_add (hq_bdd s (hsub hs)) le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (by
      have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), norm_mul]
    calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * (‖q s - lam‖ * ‖f s‖)
        ≤ 1 / Real.Gamma (2 * α) * ((Q + ‖lam‖) * ‖f s‖) :=
          mul_le_mul (div_le_div_of_nonneg_right hpow_le hG2α.le)
            (mul_le_mul_of_nonneg_right hq_s (norm_nonneg _)) (by positivity) (by positivity)
      _ = (Q + ‖lam‖) / Real.Gamma (2 * α) * ‖f s‖ := by ring
  let u : ℝ → ℝ := fun t ↦ if t = 0 then 0 else ‖y t - z t‖
  have hdiff : ∀ t ∈ Ioc (0 : ℝ) 1,
      y t - z t = leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * (y s - z s)) t := fun t ht ↦ by
    rw [hy t ht, hz t ht, primaryVolterraRHS_def, primaryVolterraRHS_def]
    have hsub : leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * y s) t -
        leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * z s) t =
        leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * (y s - z s)) t := by
      rw [leftRLIntegral_def, leftRLIntegral_def, leftRLIntegral_def,
        ← riemannLiouvilleIntegral_sub (hrl_int y hy_int t ht) (hrl_int z hz_int t ht)]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ by simp [mul_sub]
    linear_combination hsub
  let b : ℝ := (Q + ‖lam‖) / Real.Gamma (2 * α)
  let M : ℝ := b * ∫ s in Ioo (0 : ℝ) 1, ‖y s - z s‖
  have hu_bdd : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ M := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [u, ↓reduceIte]
      dsimp only [M, b]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
    · simp only [u, ht_pos.ne', ↓reduceIte]
      rw [hdiff t ⟨ht_pos, ht.2⟩, leftRLIntegral_def, riemannLiouvilleIntegral_def]
      have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
      have hdom : IntegrableOn (fun s ↦ b * ‖y s - z s‖) (Ioo 0 t) :=
        ((hy_int.sub hz_int).mono_set hsub).norm.const_mul b
      have h1 : ‖∫ s in Ioo 0 t, ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) •
            ((q s - lam) * (y s - z s))‖ ≤ ∫ s in Ioo 0 t, b * ‖y s - z s‖ := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
        have hq_s : ‖q s - lam‖ ≤ Q + ‖lam‖ :=
          (norm_sub_le _ _).trans (add_le_add (hq_bdd s (hsub hs)) le_rfl)
        rw [norm_smul, Real.norm_of_nonneg (by
          have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), norm_mul]
        dsimp only [b]
        calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * (‖q s - lam‖ * ‖y s - z s‖)
            ≤ 1 / Real.Gamma (2 * α) * ((Q + ‖lam‖) * ‖y s - z s‖) :=
              mul_le_mul (div_le_div_of_nonneg_right hpow_le hG2α.le)
                (mul_le_mul_of_nonneg_right hq_s (norm_nonneg _)) (by positivity) (by positivity)
          _ = (Q + ‖lam‖) / Real.Gamma (2 * α) * ‖y s - z s‖ := by ring
      rw [integral_const_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp [b]; positivity))
      exact setIntegral_mono_set (hy_int.sub hz_int).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ hs ↦ hsub hs)
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 1)) := by
    have hae : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Icc 0 1 := Ioo_ae_eq_Icc
    rw [Measure.restrict_congr_set hae.symm]
    refine (hy_int.sub hz_int).norm.1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp [u, hs.1.ne']
  have hu_ineq : ∀ t ∈ Icc (0 : ℝ) 1,
      u t ≤ b * ∫ s in Ioo 0 t, (t - s) ^ (-(0 : ℝ)) * u s := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [u]
    · simp only [u, ht_pos.ne', ↓reduceIte, neg_zero, Real.rpow_zero, one_mul]
      rw [hdiff t ⟨ht_pos, ht.2⟩, leftRLIntegral_def, riemannLiouvilleIntegral_def]
      have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
      have hdom : IntegrableOn (fun s ↦ b * u s) (Ioo 0 t) := by
        refine IntegrableOn.congr_fun (((hy_int.sub hz_int).mono_set hsub).norm.const_mul b)
          (fun s hs ↦ by simp [u, hs.1.ne']) measurableSet_Ioo
      have h1 : ‖∫ s in Ioo 0 t, ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) •
            ((q s - lam) * (y s - z s))‖ ≤ ∫ s in Ioo 0 t, b * u s := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpow_le : (t - s) ^ (2 * α - 1) ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
        have hq_s : ‖q s - lam‖ ≤ Q + ‖lam‖ :=
          (norm_sub_le _ _).trans (add_le_add (hq_bdd s (hsub hs)) le_rfl)
        rw [norm_smul, Real.norm_of_nonneg (by
          have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), norm_mul]
        simp only [u, hs.1.ne', ↓reduceIte, b]
        calc (t - s) ^ (2 * α - 1) / Real.Gamma (2 * α) * (‖q s - lam‖ * ‖y s - z s‖)
            ≤ 1 / Real.Gamma (2 * α) * ((Q + ‖lam‖) * ‖y s - z s‖) :=
              mul_le_mul (div_le_div_of_nonneg_right hpow_le hG2α.le)
                (mul_le_mul_of_nonneg_right hq_s (norm_nonneg _)) (by positivity) (by positivity)
          _ = (Q + ‖lam‖) / Real.Gamma (2 * α) * ‖y s - z s‖ := by ring
      rwa [integral_const_mul] at h1
  have hzero := ODE.eq_zero_of_le_singularIntegral (σ := 0) (b := b) (T := 1) (M := M)
    zero_lt_one (by dsimp [b]; positivity) hu_meas
    (fun t _ ↦ by dsimp [u]; split_ifs <;> [exact le_rfl; exact norm_nonneg _]) hu_bdd hu_ineq
  intro t ht
  have h0 := hzero t ⟨ht.1.le, ht.2⟩
  simp only [u, ht.1.ne', ↓reduceIte, norm_eq_zero, sub_eq_zero] at h0
  exact h0

end Papers.arxiv_1712_09894
