module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.Analysis.Fourier.LpSpace

/-!
# Polar-Homogeneous Cone Measures and Fourier-Like Integral Transforms

Foundational carriers and basic properties for Fourier-like integral transforms on a convex cone
$\Omega \subseteq \mathbb{R}^d$ with polar-homogeneous Borel measure
$\mathrm{d}\mu(r\zeta) = r^{2a-1}\,\mathrm{d}r\,Q(\zeta)\,\mathrm{d}\sigma(\zeta)$, proved
under standard Lean axioms:
1. Polar-homogeneous cone measures (`HomogeneousConeMeasure`): ball measures, local finiteness,
   $\sigma$-finiteness, separability, dilation scaling, and radial power integrals.
2. Fourier-like transforms (`FourierLikeTransform`): bounded continuous homogeneous kernels,
   unitary $L^2(\Omega,\mu)$ operators agreeing with the integral operator on $L^1 \cap L^2$,
   the $L^1 \to C_b$ bound, dilations $D_t$ with $\mathcal{T} D_t = D_{1/t}\mathcal{T}$,
   time-frequency duality (`dual`), and the Euclidean instance (`euclideanFourierTransform`).

## Main declarations

* `Papers.arxiv_1711_05418.HomogeneousConeMeasure`, `measure_closedBall_zero`,
  `lintegral_comp_inv_smul`, `integral_comp_inv_smul`, `measure_smul`,
  `setLIntegral_norm_rpow_closedBall`, `setLIntegral_norm_rpow_compl_closedBall`.
* `Papers.arxiv_1711_05418.FourierLikeTransform`, `integralOp`, `norm_integralOp_le`,
  `continuous_integralOp`, `eLpNorm_top_transform_le`, `dilationOp`, `transform_dilationOp`,
  `dual`, `Papers.arxiv_1711_05418.euclideanFourierTransform`.

## Source correspondence

Formalized from S. Ghobber, *Fourier-like multipliers and applications for integral operators*
(`arXiv:1711.05418v1`), Section 1 (`main.tex:199-275`, Equations `(1.1)`–`(1.8)`) and Section 2.1
(`main.tex:529-541`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace ComplexInnerProductSpace FourierTransform

namespace Papers.arxiv_1711_05418

/-! ### 1. Polar-Homogeneous Cone Measures -/

/-- A convex cone $\Omega \subseteq \mathbb{R}^d$ with non-empty interior and Borel measure $\mu$
supported on $\Omega$, absolutely continuous w.r.t. Lebesgue measure, with polar decomposition
$\mathrm{d}\mu(r\zeta) = r^{2a-1}\,\mathrm{d}r\,Q(\zeta)\,\mathrm{d}\sigma(\zeta)$ ($a > 0$,
$Q \ge 0$ integrable on the sphere, $\int Q\,\mathrm{d}\sigma > 0$). -/
@[ext]
structure HomogeneousConeMeasure (d : ℕ) where
  /-- The underlying convex cone $\Omega \subseteq \mathbb{R}^d$. -/
  cone : Set (EuclideanSpace ℝ (Fin d))
  /-- Convexity of $\Omega$. -/
  cone_convex : Convex ℝ cone
  /-- Positive homogeneity of $\Omega$. -/
  cone_smul : ∀ {t : ℝ}, 0 < t → ∀ x ∈ cone, t • x ∈ cone
  /-- Non-emptiness of $\mathrm{int}(\Omega)$. -/
  cone_nonempty_interior : (interior cone).Nonempty
  /-- Measurability of $\Omega$. -/
  cone_measurableSet : MeasurableSet cone
  /-- Half-homogeneity exponent $a > 0$ ($\mu$ is homogeneous of degree $2a$). -/
  a : ℝ
  /-- Strict positivity of $a$. -/
  ha : 0 < a
  /-- The Borel measure $\mu$ on $\mathbb{R}^d$. -/
  measure : Measure (EuclideanSpace ℝ (Fin d))
  /-- Vanishing of $\mu$ outside $\Omega$. -/
  measure_compl_cone : measure coneᶜ = 0
  /-- Absolute continuity $\mu \ll \mathrm{vol}$. -/
  measure_ac : measure ≪ volume
  /-- Non-negative angular weight $Q$ on $\mathbb{S}^{d-1}$. -/
  Q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ
  /-- Non-negativity of $Q$. -/
  Q_nonneg : ∀ ζ, 0 ≤ Q ζ
  /-- Spherical integrability of $Q$. -/
  Q_integrable : Integrable Q (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  /-- Strict positivity of $\int_{\mathbb{S}^{d-1}} Q\,\mathrm{d}\sigma$. -/
  Q_int_pos : 0 < ∫ ζ, Q ζ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  /-- Vanishing of $Q$ outside $\Omega \cap \mathbb{S}^{d-1}$. -/
  Q_support : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    (ζ : EuclideanSpace ℝ (Fin d)) ∉ cone → Q ζ = 0
  /-- Polar-coordinate decomposition of $\int^- f\,\mathrm{d}\mu$. -/
  lintegral_polar : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}, Measurable f →
    ∫⁻ x, f x ∂measure = ∫⁻ ζ, ENNReal.ofReal (Q ζ) * ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (2 * a - 1)) * f (r • (ζ : EuclideanSpace ℝ (Fin d))) ∂volume
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

namespace HomogeneousConeMeasure

variable {d : ℕ} (hcm : HomogeneousConeMeasure d)

/-- The total angular weight $\int_{\mathbb{S}^{d-1}} Q(\zeta)\,\mathrm{d}\sigma(\zeta)$. -/
def radialConst : ℝ := ∫ ζ, hcm.Q ζ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

theorem radialConst_def :
    hcm.radialConst = ∫ ζ, hcm.Q ζ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  rw [radialConst]

/-- Positivity of the total angular weight. -/
theorem radialConst_pos : 0 < hcm.radialConst := hcm.Q_int_pos

/-- Radial Lebesgue integral formula with respect to $\mu$. -/
theorem lintegral_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g ‖x‖ ∂hcm.measure = ENNReal.ofReal hcm.radialConst *
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * hcm.a - 1)) * g r ∂volume := by
  rw [hcm.lintegral_polar (f := fun x ↦ g ‖x‖) (hg.comp continuous_norm.measurable)]
  have hcongr (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (2 * hcm.a - 1)) * g ‖r • (ζ : EuclideanSpace ℝ (Fin d))‖ ∂volume =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * hcm.a - 1)) * g r ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Set.mem_Ioi.mp hr).le,
        mem_sphere_zero_iff_norm.mp ζ.2, mul_one]
  simp_rw [hcongr]
  rw [lintegral_mul_const'' _ hcm.Q_integrable.aemeasurable.ennreal_ofReal, radialConst,
    ofReal_integral_eq_lintegral_ofReal hcm.Q_integrable (Eventually.of_forall hcm.Q_nonneg)]

private theorem lintegral_radial_null_of_singleton {r : ℝ} :
    hcm.measure ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ⁻¹' {r}) = 0 := by
  let ind : ℝ → ℝ≥0∞ := ({r} : Set ℝ).indicator (fun _ ↦ 1)
  have hmeas : Measurable ind := measurable_const.indicator (measurableSet_singleton r)
  rw [show hcm.measure ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ⁻¹' {r}) =
      ∫⁻ x, ind ‖x‖ ∂hcm.measure from
      (lintegral_indicator_one ((measurableSet_singleton r).preimage
        continuous_norm.measurable)).symm, hcm.lintegral_radial hmeas]
  have hzero : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * hcm.a - 1)) * ind t ∂volume =
      0 := by
    refine (lintegral_eq_zero_iff' (((ENNReal.continuous_ofReal.measurable.comp
      (measurable_id.pow_const _)).mul hmeas).aemeasurable)).mpr ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := r)))]
      with t ht
    change ENNReal.ofReal (t ^ (2 * hcm.a - 1)) * ({r} : Set ℝ).indicator (fun _ ↦ 1) t = 0
    rw [Set.indicator_of_notMem ht, mul_zero]
  rw [hzero, mul_zero]

/-- The origin has $\mu$-measure zero. -/
@[simp] theorem measure_singleton_zero : hcm.measure {(0 : EuclideanSpace ℝ (Fin d))} = 0 := by
  rw [show {(0 : EuclideanSpace ℝ (Fin d))} =
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ⁻¹' {0} from by ext x; simp]
  exact hcm.lintegral_radial_null_of_singleton

private theorem setLIntegral_norm_rpow_radial {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {I : Set ℝ} (hI : MeasurableSet I)
    (hmem : ∀ x, x ∈ S ↔ ‖x‖ ∈ I) (s : ℝ) :
    ∫⁻ x in S, ENNReal.ofReal (‖x‖ ^ (-(2 * s))) ∂hcm.measure =
      ENNReal.ofReal hcm.radialConst *
        ∫⁻ t in Set.Ioi (0 : ℝ) ∩ I, ENNReal.ofReal (t ^ (2 * (hcm.a - s) - 1)) ∂volume := by
  let g : ℝ → ℝ≥0∞ := I.indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(2 * s))))
  have hg_meas : Measurable g :=
    (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const _)).indicator hI
  have hind : ∫⁻ x in S, ENNReal.ofReal (‖x‖ ^ (-(2 * s))) ∂hcm.measure =
      ∫⁻ x, g ‖x‖ ∂hcm.measure := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp [g, hx, (hmem x).mp hx]
    · simp [g, hx, mt (hmem x).mpr hx]
  rw [hind, hcm.lintegral_radial hg_meas]; congr 1
  have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * hcm.a - 1)) * g t =
      I.indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * (hcm.a - s) - 1))) t := by
    intro t ht; by_cases htI : t ∈ I
    · simp only [g, Set.indicator_of_mem htI]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _),
        ← Real.rpow_add (Set.mem_Ioi.mp ht)]
      congr 2; ring
    · simp [g, Set.indicator_of_notMem htI]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator hI,
    Measure.restrict_restrict hI, Set.inter_comm]

/-- Exact radial power integral on $B_r$: for $r > 0$ and $s < a$,
$\int_{B_r} |x|^{-2s}\,\mathrm{d}\mu(x) = \frac{C_Q}{2(a - s)} r^{2(a - s)}$. -/
theorem setLIntegral_norm_rpow_closedBall {r s : ℝ} (hr : 0 < r) (hs : s < hcm.a) :
    ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
      ENNReal.ofReal (‖x‖ ^ (-(2 * s))) ∂hcm.measure =
      ENNReal.ofReal (hcm.radialConst / (2 * (hcm.a - s)) * r ^ (2 * (hcm.a - s))) := by
  have hp : -1 < 2 * (hcm.a - s) - 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (2 * (hcm.a - s) - 1)) (Set.Ioc 0 r) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  rw [hcm.setLIntegral_norm_rpow_radial measurableSet_closedBall (I := Set.Iic r)
    measurableSet_Iic (fun x ↦ by simp [Metric.mem_closedBall, dist_zero_right]) s,
    show Set.Ioi (0 : ℝ) ∩ Set.Iic r = Set.Ioc (0 : ℝ) r from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ Real.rpow_nonneg hx.1.le _),
    ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith), sub_zero, ← ENNReal.ofReal_mul hcm.radialConst_pos.le]
  congr 1; rw [show 2 * (hcm.a - s) - 1 + 1 = 2 * (hcm.a - s) by ring]; ring

/-- Exact radial power integral on $B_r^c$: for $r > 0$ and $s > a$,
$\int_{B_r^c} |x|^{-2s}\,\mathrm{d}\mu(x) = \frac{C_Q}{2(s - a)} r^{-2(s - a)}$. -/
theorem setLIntegral_norm_rpow_compl_closedBall {r s : ℝ} (hr : 0 < r) (hs : hcm.a < s) :
    ∫⁻ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
      ENNReal.ofReal (‖x‖ ^ (-(2 * s))) ∂hcm.measure =
      ENNReal.ofReal (hcm.radialConst / (2 * (s - hcm.a)) * r ^ (-(2 * (s - hcm.a)))) := by
  have hp : 2 * (hcm.a - s) - 1 < -1 := by linarith
  rw [hcm.setLIntegral_norm_rpow_radial measurableSet_closedBall.compl (I := Set.Ioi r)
    measurableSet_Ioi (fun x ↦ by simp [Metric.mem_closedBall, dist_zero_right]) s,
    Set.Ioi_inter_Ioi, max_eq_right hr.le,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp hr)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ Real.rpow_nonneg (hr.trans hx).le _),
    integral_Ioi_rpow_of_lt hp hr, ← ENNReal.ofReal_mul hcm.radialConst_pos.le]
  congr 1; have hne : 2 * (s - hcm.a) ≠ 0 := by linarith
  rw [show 2 * (hcm.a - s) - 1 + 1 = -(2 * (s - hcm.a)) by ring]; field_simp [hne]

/-- Exact $\mu$-measure of the closed ball $B_r = \overline{B}(0, r)$ for $r > 0$. -/
theorem measure_closedBall_zero {r : ℝ} (hr : 0 < r) :
    hcm.measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
      ENNReal.ofReal (hcm.radialConst / (2 * hcm.a) * r ^ (2 * hcm.a)) := by
  simpa using hcm.setLIntegral_norm_rpow_closedBall hr hcm.ha

/-- The open ball and closed ball around $0$ of radius $r$ have the same $\mu$-measure. -/
theorem measure_ball_zero_eq_closedBall (r : ℝ) :
    hcm.measure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      hcm.measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have hsphere : hcm.measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r) = 0 := by
    rw [show Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ⁻¹' {r} from by ext x; simp]
    exact hcm.lintegral_radial_null_of_singleton
  refine le_antisymm (measure_mono Metric.ball_subset_closedBall) ?_
  rw [Metric.ball_union_sphere.symm]
  exact (measure_union_le _ _).trans (by rw [hsphere, add_zero])

/-- The closed ball $B_r$ has finite $\mu$-measure for $r > 0$. -/
theorem measure_closedBall_zero_ne_top {r : ℝ} (hr : 0 < r) :
    hcm.measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≠ ∞ := by
  rw [hcm.measure_closedBall_zero hr]; exact ENNReal.ofReal_ne_top

/-- The closed ball $B_r$ has strictly positive $\mu$-measure for $r > 0$. -/
theorem measure_closedBall_zero_pos {r : ℝ} (hr : 0 < r) :
    0 < hcm.measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
  rw [hcm.measure_closedBall_zero hr, ENNReal.ofReal_pos]
  have hC := hcm.radialConst_pos; have ha := hcm.ha; positivity

/-- Real-valued $\mu$-measure of the closed ball $B_r$ for $r > 0$. -/
theorem measureReal_closedBall_zero {r : ℝ} (hr : 0 < r) :
    hcm.measure.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
      hcm.radialConst / (2 * hcm.a) * r ^ (2 * hcm.a) := by
  rw [Measure.real, hcm.measure_closedBall_zero hr, ENNReal.toReal_ofReal]
  have hC := hcm.radialConst_pos.le; have ha := hcm.ha.le; positivity

/-- A polar-homogeneous cone measure is locally finite. -/
instance instIsLocallyFiniteMeasure : IsLocallyFiniteMeasure hcm.measure where
  finiteAtNhds x := by
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
    have hsub : Metric.ball x 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖x‖ + 1) := by
      intro y hy; rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hy
      linarith [sub_add_cancel y x ▸ norm_add_le (y - x) x]
    exact (measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr
      (hcm.measure_closedBall_zero_ne_top (by positivity)))

/-- A polar-homogeneous cone measure is $\sigma$-finite. -/
instance instSigmaFinite : SigmaFinite hcm.measure := inferInstance

/-- A polar-homogeneous cone measure is separable. -/
instance instIsSeparable : MeasureTheory.IsSeparable hcm.measure := inferInstance

private theorem setLIntegral_Ioi_comp_inv_mul {t : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * hcm.a - 1)) * g (t⁻¹ * r) ∂volume =
      ENNReal.ofReal (t ^ (2 * hcm.a)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (2 * hcm.a - 1)) * g s ∂volume := by
  have hmap : Measure.map (fun s : ℝ ↦ t * s) (volume : Measure ℝ) =
      ENNReal.ofReal (|t|⁻¹) • (volume : Measure ℝ) := by
    simpa [smul_eq_mul, Module.finrank_self, pow_one] using
      Measure.map_addHaar_smul (volume : Measure ℝ) ht.ne'
  let φ : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator
    (fun r ↦ ENNReal.ofReal (r ^ (2 * hcm.a - 1)) * g (t⁻¹ * r))
  have hφ_meas : Measurable φ :=
    ((ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const _)).mul
      (hg.comp (measurable_const_mul t⁻¹))).indicator measurableSet_Ioi
  have h1 : ∫⁻ s, φ (t * s) ∂volume = ENNReal.ofReal (|t|⁻¹) * ∫⁻ r, φ r ∂volume := by
    rw [← lintegral_map hφ_meas (measurable_const_mul t), hmap, lintegral_smul_measure, smul_eq_mul]
  have h2 : ∫⁻ s, φ (t * s) ∂volume = ENNReal.ofReal (t ^ (2 * hcm.a - 1)) * ∫⁻ s,
      (Set.Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (s ^ (2 * hcm.a - 1)) * g s) s
        ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s ↦ ?_; dsimp only [φ]
    by_cases hs : s ∈ Set.Ioi (0 : ℝ)
    · have hts : t * s ∈ Set.Ioi (0 : ℝ) := mul_pos ht hs
      simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hts, inv_mul_cancel_left₀ ht.ne']
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ← Real.mul_rpow ht.le (Set.mem_Ioi.mp hs).le]
    · have hts : t * s ∉ Set.Ioi (0 : ℝ) := fun hmem ↦ hs ((mul_pos_iff_of_pos_left ht).mp hmem)
      simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hts]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  calc ∫⁻ r, φ r ∂volume
      = ENNReal.ofReal t * (ENNReal.ofReal (|t|⁻¹) * ∫⁻ r, φ r ∂volume) := by
        rw [← mul_assoc, abs_of_pos ht, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne',
          ENNReal.ofReal_one, one_mul]
    _ = (ENNReal.ofReal t * ENNReal.ofReal (t ^ (2 * hcm.a - 1))) * ∫⁻ s,
          (Set.Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (s ^ (2 * hcm.a - 1)) * g s) s
            ∂volume := by rw [← h1, h2, mul_assoc]
    _ = _ := by
        rw [← ENNReal.ofReal_mul ht.le]; congr 3
        rw [← Real.rpow_one_add' ht.le (by linarith [hcm.ha]),
          show (1 : ℝ) + (2 * hcm.a - 1) = 2 * hcm.a by ring]

/-- Dilation homogeneity of $\mu$ for Lebesgue integrals:
$\int f(t^{-1} x)\,\mathrm{d}\mu(x) = t^{2a} \int f(x)\,\mathrm{d}\mu(x)$ for $t > 0$. -/
theorem lintegral_comp_inv_smul {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (t⁻¹ • x) ∂hcm.measure = ENNReal.ofReal (t ^ (2 * hcm.a)) * ∫⁻ x, f x ∂hcm.measure := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) := by fun_prop
  rw [hcm.lintegral_polar (f := fun x ↦ f (t⁻¹ • x)) (hf.comp hm),
    hcm.lintegral_polar hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ζ ↦ ?_
  have hray : Measurable (fun r : ℝ ↦ r • (ζ : EuclideanSpace ℝ (Fin d))) := by fun_prop
  have hinner : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * hcm.a - 1)) *
        f (t⁻¹ • (r • (ζ : EuclideanSpace ℝ (Fin d)))) ∂volume =
      ENNReal.ofReal (t ^ (2 * hcm.a)) * ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (2 * hcm.a - 1)) * f (r • (ζ : EuclideanSpace ℝ (Fin d))) ∂volume := by
    simp_rw [smul_smul]; exact hcm.setLIntegral_Ioi_comp_inv_mul ht (hf.comp hray)
  rw [hinner, mul_left_comm]

/-- Pushforward of $\mu$ under dilation $x \mapsto t \cdot x$ ($t > 0$):
$(t \cdot \_)_* \mu = t^{-2a} \mu$. -/
theorem map_smul_eq {t : ℝ} (ht : 0 < t) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) hcm.measure =
      ENNReal.ofReal (t ^ (-(2 * hcm.a))) • hcm.measure := by
  ext s hs
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) := by fun_prop
  rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one (hs.preimage hm), ← lintegral_indicator_one hs]
  have h2 := hcm.lintegral_comp_inv_smul (inv_pos.mpr ht)
    (measurable_const.indicator hs : Measurable (s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)))
  simp only [inv_inv, Real.inv_rpow ht.le] at h2
  rw [show ((fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) ⁻¹' s).indicator
    (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) = fun x ↦ s.indicator 1 (t • x) from rfl,
    Real.rpow_neg ht.le]
  exact h2

/-- Dilation scaling of $\mu$ on measurable sets: $\mu(t S) = t^{2a} \mu(S)$ for $t > 0$. -/
theorem measure_smul {t : ℝ} (ht : 0 < t) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    hcm.measure (t • S) = ENNReal.ofReal (t ^ (2 * hcm.a)) * hcm.measure S := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) := by fun_prop
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) ⁻¹' S = t • S := by
    ext x; simp only [Set.mem_preimage, Set.mem_smul_set]
    exact ⟨fun hx ↦ ⟨t⁻¹ • x, hx, by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩,
      fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using hy⟩
  rw [← hpre, ← lintegral_indicator_one (hS.preimage hm), ← lintegral_indicator_one hS]
  exact hcm.lintegral_comp_inv_smul ht (measurable_const.indicator hS)

/-- Dilation homogeneity of $\mu$ for Bochner integrals:
$\int f(t^{-1} x)\,\mathrm{d}\mu(x) = t^{2a} \int f(x)\,\mathrm{d}\mu(x)$ for $t > 0$. -/
theorem integral_comp_inv_smul {t : ℝ} (ht : 0 < t) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    ∫ x, f (t⁻¹ • x) ∂hcm.measure = (t ^ (2 * hcm.a) : ℝ) • ∫ x, f x ∂hcm.measure := by
  let φ := Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin d)) t⁻¹ (inv_ne_zero ht.ne')
  have h := φ.measurableEmbedding.integral_map (μ := hcm.measure) (g := f)
  change ∫ y, f y ∂Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) hcm.measure = _ at h
  rw [hcm.map_smul_eq (inv_pos.mpr ht), integral_smul_measure, Real.inv_rpow ht.le,
    Real.rpow_neg ht.le, inv_inv, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)] at h
  exact h.symm

/-- Almost-everywhere membership in the cone $\Omega$. -/
theorem ae_mem_cone : ∀ᵐ x ∂hcm.measure, x ∈ hcm.cone :=
  ae_iff.mpr hcm.measure_compl_cone

/-- Restricting $\mu$ to $\Omega$ leaves $\mu$ unchanged. -/
theorem measure_restrict_cone : hcm.measure.restrict hcm.cone = hcm.measure :=
  Measure.restrict_eq_self_of_ae_mem hcm.ae_mem_cone

end HomogeneousConeMeasure

/-! ### 2. Fourier-Like Integral Transforms and Dilation Operators -/

/-- A Fourier-like integral transform $\mathcal{T}$ on $(\Omega, \mu)$ (`main.tex:217-273`): a
unitary $L^2$ transform associated with a continuous, uniformly bounded, homogeneous kernel
$\mathcal{K} : \Omega \times \Omega \to \mathbb{C}$ agreeing with the integral operator against
$\mathcal{K}$ and $\overline{\mathcal{K}}$ on $L^1 \cap L^2$. -/
structure FourierLikeTransform (d : ℕ) where
  /-- The underlying polar-homogeneous cone measure space $(\Omega, \mu)$. -/
  hcm : HomogeneousConeMeasure d
  /-- The integral kernel $\mathcal{K}(x, \xi)$. -/
  kernel : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ
  /-- Joint continuity of $\mathcal{K}$ on $\Omega \times \Omega$. -/
  kernel_continuous : ContinuousOn (Function.uncurry kernel) (hcm.cone ×ˢ hcm.cone)
  /-- Uniform bound constant $c_{\mathcal{K}} > 0$. -/
  cK : ℝ
  /-- Strict positivity of $c_{\mathcal{K}}$. -/
  hcK : 0 < cK
  /-- Uniform bound $|\mathcal{K}(x, \xi)| \le c_{\mathcal{K}}$ on $\Omega \times \Omega$. -/
  kernel_bound : ∀ x ∈ hcm.cone, ∀ ξ ∈ hcm.cone, ‖kernel x ξ‖ ≤ cK
  /-- Homogeneity $\mathcal{K}(t x, \xi) = \mathcal{K}(x, t \xi)$ for $t > 0$ on
  $\Omega \times \Omega$. -/
  kernel_homog : ∀ {t : ℝ}, 0 < t → ∀ x ∈ hcm.cone, ∀ ξ ∈ hcm.cone,
    kernel (t • x) ξ = kernel x (t • ξ)
  /-- The unitary $L^2(\Omega, \mu)$ transform $\mathcal{T}$. -/
  transform : Lp ℂ 2 hcm.measure ≃ₗᵢ[ℂ] Lp ℂ 2 hcm.measure
  /-- Agreement of $\mathcal{T}$ with the integral operator on $L^1 \cap L^2$. -/
  transform_eq_integral :
    ∀ (f : Lp ℂ 2 hcm.measure), Integrable (f : EuclideanSpace ℝ (Fin d) → ℂ) hcm.measure →
      ∀ᵐ ξ ∂hcm.measure, (transform f : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
        ∫ x, f x * kernel x ξ ∂hcm.measure
  /-- Agreement of $\mathcal{T}^{-1}$ with the conjugate-kernel integral on $L^1 \cap L^2$. -/
  symm_eq_integral :
    ∀ (g : Lp ℂ 2 hcm.measure), Integrable (g : EuclideanSpace ℝ (Fin d) → ℂ) hcm.measure →
      ∀ᵐ x ∂hcm.measure, (transform.symm g : EuclideanSpace ℝ (Fin d) → ℂ) x =
        ∫ ξ, g ξ * star (kernel x ξ) ∂hcm.measure

namespace FourierLikeTransform

variable {d : ℕ} (T : FourierLikeTransform d)

/-- The pointwise integral operator $\mathcal{T} f(\xi) = \int_\Omega f(x) \mathcal{K}(x,\xi)\,
\mathrm{d}\mu(x)$ (Eq. `(1.2)`, `main.tex:219-221`). -/
def integralOp (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x, f x * T.kernel x ξ ∂T.hcm.measure

theorem integralOp_def (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    T.integralOp f ξ = ∫ x, f x * T.kernel x ξ ∂T.hcm.measure := by rw [integralOp]

/-- Pointwise $L^1 \to L^\infty$ bound $\|\mathcal{T} f(\xi)\| \le c_{\mathcal{K}} \|f\|_{1,\mu}$
for $\xi \in \Omega$ (Eq. `(1.3)`, `main.tex:229-231`). -/
theorem norm_integralOp_le {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f T.hcm.measure) (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ξ ∈ T.hcm.cone) :
    ‖T.integralOp f ξ‖ ≤ T.cK * ∫ x, ‖f x‖ ∂T.hcm.measure := by
  calc ‖T.integralOp f ξ‖
      ≤ ∫ x, ‖f x * T.kernel x ξ‖ ∂T.hcm.measure := norm_integral_le_integral_norm _
    _ ≤ ∫ x, T.cK * ‖f x‖ ∂T.hcm.measure := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hf.norm.const_mul T.cK) ?_
        filter_upwards [T.hcm.ae_mem_cone] with x hx
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (T.kernel_bound x hx ξ hξ) (norm_nonneg _)
    _ = T.cK * ∫ x, ‖f x‖ ∂T.hcm.measure := integral_const_mul _ _

/-- Continuity of the integral operator $\mathcal{T} f$ on $\Omega$ for $f \in L^1(\Omega, \mu)$
(`main.tex:228`). -/
theorem continuous_integralOp {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f T.hcm.measure) : ContinuousOn (T.integralOp f) T.hcm.cone := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated (bound := fun x ↦ T.cK * ‖f x‖) ?_ ?_ (hf.norm.const_mul T.cK) ?_
  · intro ξ
    rw [← T.hcm.measure_restrict_cone]
    have hker : ContinuousOn (fun x ↦ T.kernel x ξ.1) T.hcm.cone :=
      T.kernel_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx ↦ ⟨hx, ξ.2⟩
    exact (hf.aestronglyMeasurable.restrict).mul
      (hker.aestronglyMeasurable T.hcm.cone_measurableSet)
  · intro ξ
    filter_upwards [T.hcm.ae_mem_cone] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (T.kernel_bound x hx ξ.1 ξ.2) (norm_nonneg _)
  · filter_upwards [T.hcm.ae_mem_cone] with x hx
    have hker : Continuous fun ξ : T.hcm.cone ↦ T.kernel x ξ.1 :=
      continuousOn_iff_continuous_domRestrict.mp
        (T.kernel_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hξ ↦ ⟨hx, hξ⟩)
    exact continuous_const.mul hker

/-- Essential supremum estimate on $L^1 \cap L^2$:
$\|\mathcal{T} f\|_\infty \le c_{\mathcal{K}} \|f\|_{1,\mu}$
(Eq. `(1.3)`, `main.tex:229-231`). -/
theorem eLpNorm_top_transform_le (f : Lp ℂ 2 T.hcm.measure)
    (hf : Integrable (f : EuclideanSpace ℝ (Fin d) → ℂ) T.hcm.measure) :
    eLpNorm (T.transform f : EuclideanSpace ℝ (Fin d) → ℂ) ∞ T.hcm.measure ≤
      ENNReal.ofReal T.cK * eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) 1 T.hcm.measure := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [T.transform_eq_integral f hf, T.hcm.ae_mem_cone] with ξ hξ hξ_cone
  rw [hξ, ← T.integralOp_def]
  calc ‖T.integralOp f ξ‖ₑ = ENNReal.ofReal ‖T.integralOp f ξ‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (T.cK * ∫ x, ‖f x‖ ∂T.hcm.measure) :=
        ENNReal.ofReal_le_ofReal (T.norm_integralOp_le hf ξ hξ_cone)
    _ = ENNReal.ofReal T.cK * ∫⁻ x, ‖f x‖ₑ ∂T.hcm.measure := by
        rw [ENNReal.ofReal_mul T.hcK.le, ofReal_integral_norm_eq_lintegral_eNorm hf]

private def dilationFun {t : ℝ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ := ((t ^ (-T.hcm.a) : ℝ) : ℂ) * f (t⁻¹ • x)

private theorem quasiMeasurePreserving_smul {t : ℝ} (ht : 0 < t) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x)
      T.hcm.measure T.hcm.measure := by
  refine ⟨(Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding.measurable.aemeasurable, ?_⟩
  rw [T.hcm.map_smul_eq ht]; exact Measure.AbsolutelyContinuous.smul_left .rfl _

private theorem eLpNorm_dilationFun {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : AEStronglyMeasurable f T.hcm.measure) :
    eLpNorm (T.dilationFun (t := t) f) 2 T.hcm.measure = eLpNorm f 2 T.hcm.measure := by
  let φ := Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin d)) t⁻¹ (inv_ne_zero ht.ne')
  have hdil_meas : AEStronglyMeasurable (T.dilationFun (t := t) f) T.hcm.measure :=
    aestronglyMeasurable_const.mul
      (hf.comp_quasiMeasurePreserving (T.quasiMeasurePreserving_smul (inv_pos.mpr ht)))
  have hsq : ∫⁻ x, ‖T.dilationFun (t := t) f x‖ₑ ^ (2 : ℝ) ∂T.hcm.measure =
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂T.hcm.measure := by
    have hpt (x : EuclideanSpace ℝ (Fin d)) : ‖T.dilationFun (t := t) f x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (t ^ (-(2 * T.hcm.a))) * ‖f (t⁻¹ • x)‖ₑ ^ (2 : ℝ) := by
      simp only [dilationFun, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.le _) (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul ht.le]; congr 2; ring
    have h1 := φ.measurableEmbedding.lintegral_map (μ := T.hcm.measure)
      (f := fun x ↦ ‖f x‖ₑ ^ (2 : ℝ))
    change ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ)
        ∂Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) T.hcm.measure =
      ∫⁻ a, ‖f (t⁻¹ • a)‖ₑ ^ (2 : ℝ) ∂T.hcm.measure at h1
    rw [T.hcm.map_smul_eq (inv_pos.mpr ht), lintegral_smul_measure, smul_eq_mul,
      Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv] at h1
    simp_rw [hpt]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h1, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hdil_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]; rw [hsq]

private theorem memLp_dilationFun {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 T.hcm.measure) :
    MemLp (T.dilationFun (t := t) f) 2 T.hcm.measure :=
  memLp_iff.mpr ((T.eLpNorm_dilationFun ht hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top)

private theorem dilation_comp_inv {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 T.hcm.measure) :
    (T.memLp_dilationFun ht (Lp.memLp
      ((T.memLp_dilationFun (inv_pos.mpr ht) (Lp.memLp f)).toLp _))).toLp _ = f := by
  apply Lp.ext
  have hae := (T.quasiMeasurePreserving_smul (inv_pos.mpr ht)).ae
    (T.memLp_dilationFun (inv_pos.mpr ht) (Lp.memLp f)).coeFn_toLp
  filter_upwards [(T.memLp_dilationFun ht (Lp.memLp
    ((T.memLp_dilationFun (inv_pos.mpr ht) (Lp.memLp f)).toLp _))).coeFn_toLp, hae] with x h1 h2
  rw [h1, dilationFun, show ((T.memLp_dilationFun (inv_pos.mpr ht) (Lp.memLp f)).toLp _ :
      Lp ℂ 2 T.hcm.measure) (t⁻¹ • x) = T.dilationFun (t := t⁻¹) f (t⁻¹ • x) from h2,
    dilationFun, inv_inv, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← mul_assoc,
    ← Complex.ofReal_mul, Real.inv_rpow ht.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne',
    Complex.ofReal_one, one_mul]

private def dilationLinearEquiv {t : ℝ} (ht : 0 < t) :
    Lp ℂ 2 T.hcm.measure ≃ₗ[ℂ] Lp ℂ 2 T.hcm.measure where
  toFun f := (T.memLp_dilationFun ht (Lp.memLp f)).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(T.memLp_dilationFun ht (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((T.memLp_dilationFun ht (Lp.memLp f)).toLp _)
        ((T.memLp_dilationFun ht (Lp.memLp g)).toLp _),
      (T.memLp_dilationFun ht (Lp.memLp f)).coeFn_toLp,
      (T.memLp_dilationFun ht (Lp.memLp g)).coeFn_toLp,
      (T.quasiMeasurePreserving_smul (inv_pos.mpr ht)).ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    simp only [h1, h2, Pi.add_apply, h3, h4, dilationFun]
    rw [show (f + g : Lp ℂ 2 T.hcm.measure) (t⁻¹ • x) = f (t⁻¹ • x) + g (t⁻¹ • x) from h5, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(T.memLp_dilationFun ht (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((T.memLp_dilationFun ht (Lp.memLp f)).toLp _),
      (T.memLp_dilationFun ht (Lp.memLp f)).coeFn_toLp,
      (T.quasiMeasurePreserving_smul (inv_pos.mpr ht)).ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, dilationFun]
    rw [show (c • f : Lp ℂ 2 T.hcm.measure) (t⁻¹ • x) = c * f (t⁻¹ • x) from h4]; ring
  invFun f := (T.memLp_dilationFun (inv_pos.mpr ht) (Lp.memLp f)).toLp _
  left_inv f := by simpa only [inv_inv] using T.dilation_comp_inv (inv_pos.mpr ht) f
  right_inv f := T.dilation_comp_inv ht f

private theorem norm_toLp_dilationFun_le {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 T.hcm.measure) :
    ‖(T.memLp_dilationFun ht (Lp.memLp f)).toLp _‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (T.memLp_dilationFun ht (Lp.memLp f)).coeFn_toLp,
    T.eLpNorm_dilationFun ht (Lp.aestronglyMeasurable f)]

/-- The unitary dilation operator $D_t f(x) = t^{-a} f(t^{-1} x)$ on $L^2(\Omega, \mu)$ for
$t > 0$. -/
def dilationOp {t : ℝ} (ht : 0 < t) : Lp ℂ 2 T.hcm.measure ≃ₗᵢ[ℂ] Lp ℂ 2 T.hcm.measure :=
  LinearIsometryEquiv.ofBounds (T.dilationLinearEquiv ht)
    (T.norm_toLp_dilationFun_le ht) (T.norm_toLp_dilationFun_le (inv_pos.mpr ht))

/-- Almost-everywhere formula for the dilation operator $D_t f(x) = t^{-a} f(t^{-1} x)$. -/
theorem coeFn_dilationOp {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 T.hcm.measure) :
    (T.dilationOp ht f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[T.hcm.measure]
      fun x ↦ ((t ^ (-T.hcm.a) : ℝ) : ℂ) * f (t⁻¹ • x) :=
  (T.memLp_dilationFun ht (Lp.memLp f)).coeFn_toLp

private theorem transform_dilationOp_of_integrable {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 T.hcm.measure)
    (hf : Integrable (f : EuclideanSpace ℝ (Fin d) → ℂ) T.hcm.measure) :
    T.transform (T.dilationOp ht f) = T.dilationOp (inv_pos.mpr ht) (T.transform f) := by
  let φ := Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin d)) t⁻¹ (inv_ne_zero ht.ne')
  have hdf_int : Integrable (T.dilationOp ht f : EuclideanSpace ℝ (Fin d) → ℂ) T.hcm.measure := by
    refine Integrable.congr (Integrable.const_mul ?_ _) (T.coeFn_dilationOp ht f).symm
    change Integrable ((f : EuclideanSpace ℝ (Fin d) → ℂ) ∘ φ) T.hcm.measure
    rw [← φ.measurableEmbedding.integrable_map_iff]
    change Integrable (f : EuclideanSpace ℝ (Fin d) → ℂ)
      (Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) T.hcm.measure)
    rw [T.hcm.map_smul_eq (inv_pos.mpr ht)]; exact hf.smul_measure ENNReal.ofReal_ne_top
  apply Lp.ext
  filter_upwards [T.transform_eq_integral (T.dilationOp ht f) hdf_int,
    T.coeFn_dilationOp (inv_pos.mpr ht) (T.transform f),
    (T.quasiMeasurePreserving_smul ht).ae (T.transform_eq_integral f hf),
    T.hcm.ae_mem_cone] with ξ h1 h2 h3 hξ_cone
  rw [h1, h2, inv_inv, h3]
  have hcongr : ∫ x, (T.dilationOp ht f : EuclideanSpace ℝ (Fin d) → ℂ) x *
        T.kernel x ξ ∂T.hcm.measure =
      ∫ x, ((t ^ (-T.hcm.a) : ℝ) : ℂ) * (f (t⁻¹ • x) * T.kernel x ξ) ∂T.hcm.measure :=
    integral_congr_ae ((T.coeFn_dilationOp ht f).mono fun x hx ↦ by dsimp only; rw [hx, mul_assoc])
  have hker : (fun x : EuclideanSpace ℝ (Fin d) ↦ f (t⁻¹ • x) * T.kernel x ξ) =ᵐ[T.hcm.measure]
      fun x ↦ f (t⁻¹ • x) * T.kernel (t⁻¹ • x) (t • ξ) := by
    filter_upwards [T.hcm.ae_mem_cone] with x hx_cone
    congr 1
    rw [← T.kernel_homog ht (t⁻¹ • x) (T.hcm.cone_smul (inv_pos.mpr ht) x hx_cone) ξ hξ_cone,
      smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [hcongr, integral_const_mul, integral_congr_ae hker,
    T.hcm.integral_comp_inv_smul ht (fun x ↦ f x * T.kernel x (t • ξ)),
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ht]
  congr 2; rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]; congr 1; ring

/-- Intertwining relation $\mathcal{T} D_t = D_{t^{-1}} \mathcal{T}$ on all of $L^2(\Omega, \mu)$
for $t > 0$ (Eq. `(1.4)`, `main.tex:237-239`). -/
theorem transform_dilationOp {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 T.hcm.measure) :
    T.transform (T.dilationOp ht f) = T.dilationOp (inv_pos.mpr ht) (T.transform f) := by
  have hclosed : IsClosed {g : Lp ℂ 2 T.hcm.measure |
      T.transform (T.dilationOp ht g) = T.dilationOp (inv_pos.mpr ht) (T.transform g)} :=
    isClosed_eq (T.transform.continuous.comp (T.dilationOp ht).continuous)
      ((T.dilationOp (inv_pos.mpr ht)).continuous.comp T.transform.continuous)
  refine DenseRange.induction_on
    (Lp.simpleFunc.denseRange (E := ℂ) (p := 2) (μ := T.hcm.measure) ENNReal.ofNat_ne_top)
    f hclosed fun s ↦ T.transform_dilationOp_of_integrable ht s ?_
  exact ((SimpleFunc.memLp_iff_integrable two_ne_zero ENNReal.ofNat_ne_top).mp
    (Lp.simpleFunc.memLp s)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun s)

/-- The inverse transform $\mathcal{T}^{-1}$ packaged as a `FourierLikeTransform d` with kernel
$(y, z) \mapsto \overline{\mathcal{K}(z, y)}$, enabling direct time-frequency duality. -/
@[expose] def dual : FourierLikeTransform d where
  hcm := T.hcm
  kernel y z := star (T.kernel z y)
  kernel_continuous := continuous_star.comp_continuousOn
    (T.kernel_continuous.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)
  cK := T.cK
  hcK := T.hcK
  kernel_bound y hy z hz := by rw [norm_star]; exact T.kernel_bound z hz y hy
  kernel_homog {t} ht y hy z hz := by rw [← T.kernel_homog ht z hz y hy]
  transform := T.transform.symm
  transform_eq_integral g hg := T.symm_eq_integral g hg
  symm_eq_integral f hf := by
    simpa only [LinearIsometryEquiv.symm_symm, star_star] using T.transform_eq_integral f hf

@[simp] theorem dual_hcm : T.dual.hcm = T.hcm := rfl

@[simp] theorem dual_cK : T.dual.cK = T.cK := rfl

@[simp] theorem dual_transform : T.dual.transform = T.transform.symm := rfl

end FourierLikeTransform

/-! ### 3. Concrete Instance: Euclidean Fourier Transform -/

/-- Polar-coordinate decomposition of Lebesgue measure on $\mathbb{R}^d$ ($d \ge 1$) with cone
$\Omega = \mathbb{R}^d$, exponent $a = d/2$, and angular weight $Q \equiv 1$. -/
@[expose] def euclideanConeMeasure (d : ℕ) [NeZero d] : HomogeneousConeMeasure d where
  cone := Set.univ
  cone_convex := convex_univ
  cone_smul _ _ _ := Set.mem_univ _
  cone_nonempty_interior := by simp
  cone_measurableSet := MeasurableSet.univ
  a := (d : ℝ) / 2
  ha := by have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d); positivity
  measure := volume
  measure_compl_cone := by simp
  measure_ac := .rfl
  Q := fun _ ↦ 1
  Q_nonneg _ := zero_le_one
  Q_integrable := integrable_const (1 : ℝ)
  Q_int_pos := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
    rw [integral_const, smul_eq_mul, mul_one, Measure.real]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr
      (Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))))
      (measure_ne_top _ _)
  Q_support _ h := absurd (Set.mem_univ _) h
  lintegral_polar := by
    intro f hf
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin d), f x ∂volume =
        ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _), f x.1
          ∂(volume.comap Subtype.val) := by
      rw [← lintegral_add_compl f (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))),
        setLIntegral_measure_zero _ _ (measure_singleton 0), zero_add,
        lintegral_subtype_comap (measurableSet_singleton 0).compl]
    let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
      fun p ↦ f (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin d)))
    have hΦ : Measurable Φ := hf.comp ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).measurable
    have hcomp (x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _)) :
        f x.1 = Φ (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) x) := by
      dsimp only [Φ]; congr 1
      have hval := congrArg Subtype.val
        ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm_apply_apply x)
      rw [homeomorphUnitSphereProd_symm_apply_coe] at hval; exact hval.symm
    rw [h1]; simp_rw [hcomp]
    rw [hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _), lintegral_prod _ hΦ.aemeasurable]
    refine lintegral_congr fun ζ ↦ ?_
    have hwd : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ (d - 1))) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_subtype_val.measurable.pow_const _)
    have hΦζ : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ Φ (ζ, r)) :=
      hΦ.comp (measurable_const.prodMk measurable_id)
    rw [ENNReal.ofReal_one, one_mul, finrank_euclideanSpace_fin, Measure.volumeIoiPow,
      lintegral_withDensity_eq_lintegral_mul _ hwd hΦζ]
    change ∫⁻ y : Set.Ioi (0 : ℝ), ENNReal.ofReal (y.1 ^ (d - 1)) *
        f (y.1 • (ζ : EuclideanSpace ℝ (Fin d))) ∂(volume.comap Subtype.val) = _
    rw [lintegral_subtype_comap (μ := volume) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (d - 1)) * f (t • (ζ : EuclideanSpace ℝ (Fin d))))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [show 2 * ((d : ℝ) / 2) - 1 = ((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hd_pos, Nat.cast_one]; ring, Real.rpow_natCast]

/-- The standard Euclidean Fourier transform on $\mathbb{R}^d$ ($d \ge 1$) as an instance of
`FourierLikeTransform d`. -/
@[expose] def euclideanFourierTransform (d : ℕ) [NeZero d] : FourierLikeTransform d where
  hcm := euclideanConeMeasure d
  kernel := fun x ξ ↦ (Real.fourierChar (-inner ℝ x ξ) : ℂ)
  kernel_continuous := by
    refine Continuous.continuousOn ?_
    change Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((Real.fourierChar (-inner ℝ p.1 p.2) : Circle) : ℂ))
    fun_prop
  cK := 1
  hcK := zero_lt_one
  kernel_bound _ _ _ _ := by simp
  kernel_homog _ _ _ _ _ := by simp [inner_smul_left, inner_smul_right]
  transform := MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  transform_eq_integral f hf := by
    let fv : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := f
    have hfv_int : Integrable (fv : EuclideanSpace ℝ (Fin d) → ℂ) volume := hf
    have hmem : MemLp (fv : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := Lp.memLp fv
    have h := hfv_int.coeFn_fourier_toLp hmem
    rw [Lp.toLp_coeFn fv hmem] at h
    filter_upwards [h] with ξ hξ
    change ((𝓕 fv : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) ξ = _
    rw [hξ, Real.fourier_eq]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Circle.smul_def, mul_comm]; rfl)
  symm_eq_integral g hg := by
    let gv : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := g
    have hgv_int : Integrable (gv : EuclideanSpace ℝ (Fin d) → ℂ) volume := hg
    have hinv : ((𝓕⁻ gv : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕⁻ (gv : EuclideanSpace ℝ (Fin d) → ℂ) := by
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
        hgv_int.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
      rw [← Lp.fourierInv_toTemperedDistribution_eq]
      exact Lp.fourierInv_toTemperedDistribution_apply gv hgv_int EventuallyEq.rfl φ
    filter_upwards [hinv] with x hx
    change ((𝓕⁻ gv : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) x = _
    rw [hx, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hstar : star ((Real.fourierChar (-inner ℝ x ξ) : Circle) : ℂ) =
        ((Real.fourierChar (inner ℝ ξ x) : Circle) : ℂ) := by
      simp only [Complex.star_def, Real.fourierChar_apply, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, real_inner_comm]
      congr 1; push_cast; ring
    simp only [Circle.smul_def, hstar, mul_comm]; rfl

@[simp] theorem euclideanConeMeasure_measure (d : ℕ) [NeZero d] :
    (euclideanConeMeasure d).measure = volume := rfl

@[simp] theorem euclideanConeMeasure_a (d : ℕ) [NeZero d] :
    (euclideanConeMeasure d).a = (d : ℝ) / 2 := rfl

@[simp] theorem euclideanFourierTransform_hcm (d : ℕ) [NeZero d] :
    (euclideanFourierTransform d).hcm = euclideanConeMeasure d := rfl

@[simp] theorem euclideanFourierTransform_cK (d : ℕ) [NeZero d] :
    (euclideanFourierTransform d).cK = 1 := rfl

@[simp] theorem euclideanFourierTransform_kernel (d : ℕ) [NeZero d]
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    (euclideanFourierTransform d).kernel x ξ = (Real.fourierChar (-inner ℝ x ξ) : ℂ) := rfl

end Papers.arxiv_1711_05418
