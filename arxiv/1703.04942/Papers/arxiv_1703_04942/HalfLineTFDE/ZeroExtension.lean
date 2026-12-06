module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Chen, Jie Shen, Li-Lian Wang,
   "Laguerre Functions and Their Applications to Tempered Fractional Differential Equations on
   Infinite Intervals", arXiv:1703.04942 (v1), https://arxiv.org/abs/1703.04942. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_04942.GeneralizedLaguerre.HilbertBasis

import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Half-Line Zero Extension, Basis Functions, and Remark 4.1 (`arXiv:1703.04942`, §4.1)

Formalizes the zero-extension isometry and Remark 4.1 equivalence (`\label{temperFDEhalf}`,
Section 4.1 `L3271–L3302`) of Chen–Shen–Wang (`arXiv:1703.04942v1`):

* Unweighted half-line Lebesgue measure equivalence `laguerreWeight_zero_eq_restrict_Ioi` and
  isometric linear embedding `halfLineZeroExtLp : Lp ℝ 2 (laguerreWeight 0) →ₗᵢ[ℝ] Lp ℂ 2 volume`.
* Pointwise agreement of `temperedIntegralLeftInf` and `riemannLiouvilleDerivLeftInfOrder` on
  $\mathbb{R}^+$ under zero extension.
* Half-line GLF basis `halfLineBasis` / `halfLineBasisLp`, $W_\lambda^{\mu, 2}(\mathbb{R})$
  membership `memTemperedSobolev_genLaguerreFunHalfZeroExtLp`, a.e. coincidence of
  `temperedDerivLeftInfLp` with `temperedDerivLeft`, and the Fourier multiplier identity
  `angularFourier_temperedDerivLeft_genLaguerreFun` when $\max(0, \mu - 1/2) < \nu$.

## Main declarations

* `laguerreWeight_zero_eq_restrict_Ioi`, `memLp_laguerreWeight_zero_of_restrict`,
  `halfLineZeroExt`, `memLp_halfLineZeroExt`, `halfLineZeroExtLp`, `inner_halfLineZeroExtLp`,
  `halfLineZeroExtLp_smul_real_eq`.
* `temperedDerivLeftInfLp_zero_fun`, `temperedDerivLeftInfLp_add`, `temperedDerivLeftInfLp_smul`,
  `temperedDerivLeft_ofReal`.
* `temperedIntegralLeftInf_halfLineZeroExt_of_pos`,
  `temperedDerivLeft_eq_riemannLiouvilleDerivLeftInf_halfLineZeroExt`.
* `halfLineBasis`, `memLp_halfLineBasis`, `halfLineBasisLp`, `genLaguerreFunHalfZeroExtLp`,
  `memTemperedSobolev_genLaguerreFunHalfZeroExtLp`,
  `coeFn_temperedDerivLeftInfLp_genLaguerreFunHalfZeroExtLp`,
  `angularFourier_temperedDerivLeft_genLaguerreFun`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* §4.1 (`L3271–L3302`, `\label{temperFDEhalf}`, Remark 4.1): `halfLineZeroExt`, `halfLineZeroExtLp`,
  `temperedIntegralLeftInf_halfLineZeroExt_of_pos`,
  `temperedDerivLeft_eq_riemannLiouvilleDerivLeftInf_halfLineZeroExt`,
  `memTemperedSobolev_genLaguerreFunHalfZeroExtLp`,
  `coeFn_temperedDerivLeftInfLp_genLaguerreFunHalfZeroExtLp`,
  `angularFourier_temperedDerivLeft_genLaguerreFun`.

## Formalization notes

* For half-line GLF basis functions $\mathcal{L}_n^{(-\nu, \lambda)}$, Remark 4.1's
  $W_\lambda^{\mu, 2}(\mathbb{R})$ zero-extension property requires the sharp boundary-decay
  threshold $\max(0, \mu - 1/2) < \nu$ (matching Section 4.2, `L3339`) so that the derivative
  ${}_0\mathrm{D}_x^{\mu, \lambda} \mathcal{L}_n^{(-\nu, \lambda)}$ is square-integrable near $0^+$.
-/

public section

noncomputable section

open Complex Filter Finset FourierTransform MeasureTheory Polynomial Set
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_1703_04942

section ZeroExtensionAndRemark

/-- Unweighted half-line Lebesgue measure `laguerreWeight 0` equals `volume.restrict (Ioi 0)`. -/
theorem laguerreWeight_zero_eq_restrict_Ioi : laguerreWeight 0 = volume.restrict (Ioi (0 : ℝ)) := by
  ext s hs; rw [laguerreWeight_apply hs, Measure.restrict_apply hs]
  rw [show (fun x : ℝ ↦ ENNReal.ofReal (laguerreWeightDensity 0 x)) =
      (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) from funext fun x ↦ by
        by_cases hx : 0 < x <;> simp [laguerreWeightDensity_apply, hx],
    setLIntegral_indicator measurableSet_Ioi]; simp [inter_comm]

/-- Membership in $L^2(\mathbb{R}^+, \mathrm{d}x)$ transfers to $L^2(\mathrm{laguerreWeight}\;0)$.
-/
theorem memLp_laguerreWeight_zero_of_restrict {f : ℝ → ℝ}
    (hres : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) : MemLp f 2 (laguerreWeight 0) := by
  let u' := TauCeti.castLpₗᵢ (𝕜 := ℝ) laguerreWeight_zero_eq_restrict_Ioi.symm (hres.toLp f)
  refine (Lp.memLp u').ae_eq ?_; change ∀ᵐ x ∂laguerreWeight 0, (u' : ℝ → ℝ) x = f x
  rw [ae_laguerreWeight_iff_pos]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hres.coeFn_toLp] with x hx hxp
  rw [TauCeti.coeFn_castLpₗᵢ, hx hxp]

/-- Zero extension of a real function on $\mathbb{R}^+$ to $\mathbb{R} \to \mathbb{C}$. -/
def halfLineZeroExt (u : ℝ → ℝ) (x : ℝ) : ℂ := if 0 < x then (u x : ℂ) else 0

/-- Unapplied definitional expansion of `halfLineZeroExt`. -/
theorem halfLineZeroExt_def (u : ℝ → ℝ) :
    halfLineZeroExt u = fun x ↦ if 0 < x then (u x : ℂ) else 0 := by rfl

/-- Pointwise evaluation of `halfLineZeroExt`. -/
@[simp]
theorem halfLineZeroExt_apply (u : ℝ → ℝ) (x : ℝ) :
    halfLineZeroExt u x = if 0 < x then (u x : ℂ) else 0 := by rfl

/-- Value of `halfLineZeroExt u` on $(0, \infty)$. -/
theorem halfLineZeroExt_of_pos (u : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    halfLineZeroExt u x = (u x : ℂ) := by simp [hx]

/-- Value of `halfLineZeroExt u` on $(-\infty, 0]$. -/
theorem halfLineZeroExt_of_nonpos (u : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    halfLineZeroExt u x = 0 := by simp [not_lt.mpr hx]

/-- Zero-extension of any $u \in L^2(\mathbb{R}^+)$ belongs to $L^2(\mathbb{R}, \mathbb{C})$ with
exact preservation of $L^2$ seminorm. -/
theorem memLp_halfLineZeroExt (u : Lp ℝ 2 (laguerreWeight 0)) :
    MemLp (halfLineZeroExt u) 2 volume ∧
      eLpNorm (halfLineZeroExt u) 2 volume = eLpNorm u 2 (laguerreWeight 0) := by
  let e := TauCeti.castLpₗᵢ (E := ℝ) (p := 2) (𝕜 := ℝ) laguerreWeight_zero_eq_restrict_Ioi
  have hua' : ∀ x : ℝ, (e u : ℝ → ℝ) x = (u : ℝ → ℝ) x :=
    TauCeti.coeFn_castLpₗᵢ laguerreWeight_zero_eq_restrict_Ioi u
  have heq : eLpNorm (halfLineZeroExt u) 2 volume = eLpNorm u 2 (laguerreWeight 0) := by
    have hn : eLpNorm (e u : ℝ → ℝ) 2 (volume.restrict (Ioi (0 : ℝ))) =
        eLpNorm (u : ℝ → ℝ) 2 (laguerreWeight 0) := by
      have hnm := e.norm_map u; change ‖e u‖ = ‖u‖ at hnm; rw [Lp.norm_def, Lp.norm_def] at hnm
      exact (ENNReal.toReal_eq_toReal_iff' (Lp.memLp (e u)).eLpNorm_lt_top.ne
        (Lp.memLp u).eLpNorm_lt_top.ne).mp hnm
    rw [show halfLineZeroExt u = (Ioi (0 : ℝ)).indicator (fun x ↦ (u x : ℂ)) from
        funext fun x ↦ by simp [halfLineZeroExt_apply, Set.indicator],
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet, ← hn]
    exact eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (by rw [show (u : ℝ → ℝ) = e u from funext fun x ↦ (hua' x).symm]
            exact Lp.aestronglyMeasurable (e u)))
      (Lp.aestronglyMeasurable (e u))
      (.of_forall fun x ↦ by simp [hua' x, Complex.norm_real])
  exact ⟨memLp_iff.mpr (heq ▸ (Lp.memLp u).eLpNorm_lt_top), heq⟩

/-- Isometric linear embedding $u \mapsto \tilde{u}$ from $L^2(\mathbb{R}^+)$ into
$L^2(\mathbb{R}, \mathbb{C})$. -/
def halfLineZeroExtLp : Lp ℝ 2 (laguerreWeight 0) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun u := (memLp_halfLineZeroExt u).1.toLp (halfLineZeroExt u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_halfLineZeroExt (u + v)).1.coeFn_toLp,
      Lp.coeFn_add ((memLp_halfLineZeroExt u).1.toLp _)
        ((memLp_halfLineZeroExt v).1.toLp _),
      (memLp_halfLineZeroExt u).1.coeFn_toLp, (memLp_halfLineZeroExt v).1.coeFn_toLp,
      (ae_laguerreWeight_iff_pos 0).mp (Lp.coeFn_add u v)] with x h1 h2 h3 h4 h5
    change (⇑((memLp_halfLineZeroExt u).1.toLp _ +
      (memLp_halfLineZeroExt v).1.toLp _) : ℝ → ℂ) x = _ at h2
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : 0 < x
    · rw [halfLineZeroExt_of_pos _ hx, halfLineZeroExt_of_pos _ hx,
        halfLineZeroExt_of_pos _ hx, h5 hx, Pi.add_apply, Complex.ofReal_add]
    · simp [halfLineZeroExt_apply, hx]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_halfLineZeroExt (c • u)).1.coeFn_toLp,
      Lp.coeFn_smul c ((memLp_halfLineZeroExt u).1.toLp _),
      (memLp_halfLineZeroExt u).1.coeFn_toLp,
      (ae_laguerreWeight_iff_pos 0).mp (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
    change (⇑(c • (memLp_halfLineZeroExt u).1.toLp _) : ℝ → ℂ) x = _ at h2
    dsimp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, h3]
    by_cases hx : 0 < x
    · rw [halfLineZeroExt_of_pos _ hx, halfLineZeroExt_of_pos _ hx, h4 hx, Pi.smul_apply,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    · simp [halfLineZeroExt_apply, hx]
  norm_map' u := by
    change ‖(memLp_halfLineZeroExt u).1.toLp (halfLineZeroExt u)‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (memLp_halfLineZeroExt u).1.coeFn_toLp, (memLp_halfLineZeroExt u).2]

/-- Unapplied definitional expansion of `halfLineZeroExtLp`. -/
theorem halfLineZeroExtLp_def :
    (halfLineZeroExtLp : Lp ℝ 2 (laguerreWeight 0) → Lp ℂ 2 (volume : Measure ℝ)) =
      fun u ↦ (memLp_halfLineZeroExt u).1.toLp (halfLineZeroExt u) := by rfl

/-- Almost-everywhere evaluation of `halfLineZeroExtLp u` on $\mathbb{R}$. -/
theorem coeFn_halfLineZeroExtLp (u : Lp ℝ 2 (laguerreWeight 0)) :
    (halfLineZeroExtLp u : ℝ → ℂ) =ᵐ[volume] halfLineZeroExt u :=
  (memLp_halfLineZeroExt u).1.coeFn_toLp

/-- Inner-product preservation for `halfLineZeroExtLp`:
`⟪halfLineZeroExtLp u, halfLineZeroExtLp v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ)`. -/
theorem inner_halfLineZeroExtLp (u v : Lp ℝ 2 (laguerreWeight 0)) :
    ⟪halfLineZeroExtLp u, halfLineZeroExtLp v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  refine Complex.ext ?_ ?_
  · have hp2 : ‖halfLineZeroExtLp u + halfLineZeroExtLp v‖ ^ 2 = ‖u + v‖ ^ 2 := by
      rw [← map_add, halfLineZeroExtLp.norm_map]
    rw [norm_add_sq_real, norm_add_sq_real, halfLineZeroExtLp.norm_map,
      halfLineZeroExtLp.norm_map] at hp2
    have hre : ⟪halfLineZeroExtLp u, halfLineZeroExtLp v⟫_ℝ =
        (⟪halfLineZeroExtLp u, halfLineZeroExtLp v⟫_ℂ).re := by
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner _ _)]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp [RCLike.inner_apply, Complex.mul_re, mul_comm])
    rw [Complex.ofReal_re, ← hre]; linarith
  · rw [MeasureTheory.L2.inner_def, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_halfLineZeroExtLp u, coeFn_halfLineZeroExtLp v] with x hx1 hx2
    simp only [Complex.imCLM_apply, hx1, hx2, RCLike.inner_apply]
    by_cases hx : 0 < x <;> simp [hx, ← Complex.ofReal_mul]

/-- Compatibility of real scalar multiplication with complex scalar multiplication on
`halfLineZeroExtLp`. -/
theorem halfLineZeroExtLp_smul_real_eq (c : ℝ) (u : Lp ℝ 2 (laguerreWeight 0)) :
    halfLineZeroExtLp (c • u) = (c : ℂ) • halfLineZeroExtLp u := by
  rw [map_smul]; apply Lp.ext
  filter_upwards [Lp.coeFn_smul c (halfLineZeroExtLp u),
    Lp.coeFn_smul (c : ℂ) (halfLineZeroExtLp u)] with x hx1 hx2
  change (⇑(c • halfLineZeroExtLp u) : ℝ → ℂ) x = _ at hx1
  change (⇑((c : ℂ) • halfLineZeroExtLp u) : ℝ → ℂ) x = _ at hx2
  rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- Vanishing of `temperedDerivLeftInfLp` at `0`. -/
theorem temperedDerivLeftInfLp_zero_fun (μ lam : ℝ) : temperedDerivLeftInfLp μ lam 0 = 0 := by
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp
      (temperedSobolevSubmodule μ lam).zero_mem,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ξ h1 h2
  rw [map_zero] at h1 ⊢
  rw [h1, show (⇑(0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ = 0 from h2, mul_zero]

/-- Additivity of `temperedDerivLeftInfLp` on $W_\lambda^{\mu, 2}(\mathbb{R})$. -/
theorem temperedDerivLeftInfLp_add {μ lam : ℝ} {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev μ lam u) (hv : MemTemperedSobolev μ lam v) :
    temperedDerivLeftInfLp μ lam (u + v) =
      temperedDerivLeftInfLp μ lam u + temperedDerivLeftInfLp μ lam v := by
  apply angularFourierLp.injective; apply Lp.ext; rw [map_add]
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp
      ((temperedSobolevSubmodule μ lam).add_mem hu hv),
    Lp.coeFn_add (angularFourierLp (temperedDerivLeftInfLp μ lam u))
      (angularFourierLp (temperedDerivLeftInfLp μ lam v)),
    coeFn_angularFourierLp_temperedDerivLeftInfLp hu,
    coeFn_angularFourierLp_temperedDerivLeftInfLp hv,
    Lp.coeFn_add (angularFourierLp u) (angularFourierLp v)] with ξ h1 h2 h3 h4 h5
  change (⇑(angularFourierLp (temperedDerivLeftInfLp μ lam u) +
    angularFourierLp (temperedDerivLeftInfLp μ lam v)) : ℝ → ℂ) ξ = _ at h2
  change (⇑(angularFourierLp u + angularFourierLp v) : ℝ → ℂ) ξ = _ at h5
  rw [h1, h2, Pi.add_apply, h3, h4, map_add, h5, Pi.add_apply, mul_add]

/-- Complex scalar homogeneity of `temperedDerivLeftInfLp` on $W_\lambda^{\mu, 2}(\mathbb{R})$.
-/
theorem temperedDerivLeftInfLp_smul {μ lam : ℝ} (c : ℂ)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    temperedDerivLeftInfLp μ lam (c • u) = c • temperedDerivLeftInfLp μ lam u := by
  apply angularFourierLp.injective; apply Lp.ext; rw [map_smul]
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp
      ((temperedSobolevSubmodule μ lam).smul_mem c hu),
    Lp.coeFn_smul c (angularFourierLp (temperedDerivLeftInfLp μ lam u)),
    coeFn_angularFourierLp_temperedDerivLeftInfLp hu,
    Lp.coeFn_smul c (angularFourierLp u)] with ξ h1 h2 h3 h4
  change (⇑(c • angularFourierLp (temperedDerivLeftInfLp μ lam u)) : ℝ → ℂ) ξ = _ at h2
  change (⇑(c • angularFourierLp u) : ℝ → ℂ) ξ = _ at h4
  rw [h1, h2, Pi.smul_apply, h3, map_smul, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Whole-line left tempered fractional integral of `halfLineZeroExt u` vanishes for $x \le 0$. -/
theorem temperedIntegralLeftInf_halfLineZeroExt_of_nonpos (ρ lam : ℝ) (u : ℝ → ℝ) {x : ℝ}
    (hx : x ≤ 0) : temperedIntegralLeftInf ρ lam (halfLineZeroExt u) x = 0 := by
  rw [temperedIntegralLeftInf_def]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t < x) ↦ by
    rw [halfLineZeroExt_of_nonpos u (ht.le.trans hx), smul_zero]

/-- Pointwise equivalence on $\mathbb{R}^+$: for $x > 0$, `temperedIntegralLeftInf` of
`halfLineZeroExt u` equals the half-line left tempered fractional integral of `u`. -/
theorem temperedIntegralLeftInf_halfLineZeroExt_of_pos (ρ lam : ℝ) (u : ℝ → ℝ) {x : ℝ}
    (_hx : 0 < x) :
    temperedIntegralLeftInf ρ lam (halfLineZeroExt u) x =
      temperedIntegralLeft ρ lam 0 (fun t : ℝ ↦ (u t : ℂ)) x := by
  rw [temperedIntegralLeftInf_def, temperedIntegralLeft_eq_integral,
    ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
  congr 1; ext t
  by_cases ht1 : 0 < t <;> by_cases ht2 : t < x
  · simp only [Set.indicator_of_mem (show t ∈ Iio x from ht2),
      Set.indicator_of_mem (show t ∈ Ioo (0 : ℝ) x from ⟨ht1, ht2⟩),
      halfLineZeroExt_of_pos u ht1, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  · rw [Set.indicator_of_notMem (show t ∉ Iio x from ht2),
      Set.indicator_of_notMem fun h : t ∈ Ioo 0 x ↦ ht2 h.2]
  · rw [Set.indicator_of_mem (show t ∈ Iio x from ht2),
      Set.indicator_of_notMem fun h : t ∈ Ioo 0 x ↦ ht1 h.1,
      halfLineZeroExt_of_nonpos u (not_lt.mp ht1), smul_zero]
  · rw [Set.indicator_of_notMem (show t ∉ Iio x from ht2),
      Set.indicator_of_notMem fun h : t ∈ Ioo 0 x ↦ ht1 h.1]

/-- Pointwise equivalence on $\mathbb{R}^+$: for $x > 0$,
${}_0\mathrm{D}_x^{k, \mu, \lambda} u(x) =
e^{-\lambda x} {}_{-\infty}\mathrm{D}_x^{k, \mu} \{e^{\lambda \cdot} \tilde{u}\}(x)$. -/
theorem temperedDerivLeft_eq_riemannLiouvilleDerivLeftInf_halfLineZeroExt (k : ℕ) (μ lam : ℝ)
    (u : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    temperedDerivLeft k μ lam 0 (fun t : ℝ ↦ (u t : ℂ)) x =
      Complex.exp (-(lam : ℂ) * (x : ℂ)) *
        riemannLiouvilleDerivLeftInfOrder k μ
          (fun t : ℝ ↦ Complex.exp ((lam : ℂ) * (t : ℂ)) * halfLineZeroExt u t) x := by
  rw [temperedDerivLeft_def, riemannLiouvilleDerivLeftInfOrder_def, riemannLiouvilleDerivOrder_def,
    Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]
  have hev : (fun y : ℝ ↦ riemannLiouvilleIntegralLeftInf ((k : ℝ) - μ)
        (fun t : ℝ ↦ Complex.exp ((lam : ℂ) * (t : ℂ)) * halfLineZeroExt u t) y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ riemannLiouvilleIntegral ((k : ℝ) - μ) 0
        (fun t : ℝ ↦ Real.exp (lam * t) • (u t : ℂ)) y := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    have h1 := temperedIntegralLeftInf_eq_exp_neg_mul_riemannLiouville ((k : ℝ) - μ) lam
      (halfLineZeroExt u) y
    have h2 := temperedIntegralLeftInf_halfLineZeroExt_of_pos ((k : ℝ) - μ) lam u hy
    rw [temperedIntegralLeft_def, Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_mul] at h2
    have hexp : (fun t : ℝ ↦ Real.exp (lam * t) • halfLineZeroExt u t) =
        fun t : ℝ ↦ Complex.exp ((lam : ℂ) * (t : ℂ)) * halfLineZeroExt u t :=
      funext fun t ↦ by rw [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_mul]
    rw [h1, hexp, Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_mul] at h2
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h2
  rw [hev.iteratedDeriv_eq k]

/-- Half-line generalized Laguerre basis function
$\varphi_n(x) = \mathcal{L}_n^{(-\nu, \lambda)}(x)$. -/
def halfLineBasis (ν lam : ℝ) (n : ℕ) (x : ℝ) : ℝ := genLaguerreFun (-ν) lam n x

/-- Unapplied definitional expansion of `halfLineBasis`. -/
theorem halfLineBasis_def (ν lam : ℝ) (n : ℕ) :
    halfLineBasis ν lam n = genLaguerreFun (-ν) lam n := by rfl

/-- Pointwise evaluation of `halfLineBasis`. -/
@[simp] theorem halfLineBasis_apply (ν lam : ℝ) (n : ℕ) (x : ℝ) :
    halfLineBasis ν lam n x = genLaguerreFun (-ν) lam n x := by rfl

private lemma integrableOn_rpow_mul_exp_neg_mul_poly_Ioi {a c : ℝ} (ha : -1 < a) (hc : 0 < c)
    (p : ℝ[X]) : IntegrableOn (fun x : ℝ ↦ x ^ a * Real.exp (-c * x) * p.eval x) (Ioi 0) := by
  have hs : IntegrableOn (∑ j ∈ Finset.range (p.natDegree + 1),
      fun x : ℝ ↦ p.coeff j * (x ^ (a + (j : ℝ)) * Real.exp (-c * x))) (Ioi 0) := by
    refine Finset.sum_induction (p := fun f : ℝ → ℝ ↦ IntegrableOn f (Ioi 0)) _
      (fun _ _ hf hg ↦ hf.add hg) integrableOn_zero fun j _ ↦ ?_
    have hbase : IntegrableOn (fun x : ℝ ↦ x ^ (a + (j : ℝ) + 1 - 1) * Real.exp (-(c * x)))
        (Ioi 0) :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
        (a := a + (j : ℝ) + 1) (r := c) (by linarith [Nat.cast_nonneg (α := ℝ) j]) hc
    exact IntegrableOn.congr_fun (hbase.const_mul (p.coeff j))
      (fun x _ ↦ by rw [add_sub_cancel_right, neg_mul]) measurableSet_Ioi
  refine hs.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [Finset.sum_apply, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_add hx, Real.rpow_natCast]; ring

private lemma integrable_indicator_rpow_mul_exp_neg_poly {a c : ℝ} (ha : -1 < a) (hc : 0 < c)
    (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ if 0 < x then
      ((x ^ a * Real.exp (-c * x) * p.eval x : ℝ) : ℂ) else 0) volume := by
  refine (Complex.ofRealCLM.integrable_comp ((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_rpow_mul_exp_neg_mul_poly_Ioi ha hc p))).congr (.of_forall fun x ↦ ?_)
  by_cases hx : 0 < x <;> simp [Set.indicator, hx]

private lemma memLp_two_indicator_rpow_mul_exp_neg_poly {a c : ℝ} (ha : -(1 / 2 : ℝ) < a)
    (hc : 0 < c) (p : ℝ[X]) :
    MemLp (fun x : ℝ ↦ if 0 < x then ((x ^ a * Real.exp (-c * x) * p.eval x : ℝ) : ℂ) else 0)
      2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (Measurable.ite measurableSet_Ioi
    (Complex.continuous_ofReal.measurable.comp (((measurable_id.pow_const a).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
        p.continuous.measurable)) measurable_const).aestronglyMeasurable).mpr ?_
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_rpow_mul_exp_neg_mul_poly_Ioi (a := 2 * a) (c := 2 * c)
      (by linarith) (by linarith) (p ^ 2))).congr (.of_forall fun x ↦ ?_)
  by_cases hx : 0 < x
  · have hpow : x ^ (2 * a) = (x ^ a) ^ 2 := by
      rw [show (2 : ℝ) * a = a + a by ring, Real.rpow_add hx, sq]
    have hexp : Real.exp (-(2 * c) * x) = (Real.exp (-c * x)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Polynomial.eval_pow, hpow, hexp]; ring
  · simp [Set.indicator, hx]

/-- Every generalized Laguerre function $\mathcal{L}_n^{(-\nu, \lambda)}$ belongs to
unweighted $L^2(\mathbb{R}^+)$ for $\nu > -1/2$ and $\lambda > 0$. -/
theorem memLp_halfLineBasis {ν lam : ℝ} (hν : -(1 / 2 : ℝ) < ν) (hlam : 0 < lam) (n : ℕ) :
    MemLp (halfLineBasis ν lam n) 2 (laguerreWeight 0) := by
  let p : ℝ[X] := (Polynomial.genLaguerre ℝ |(-ν)| n).comp (Polynomial.C (2 * lam) * Polynomial.X)
  have hpoly : MemLp (fun x : ℝ ↦ if 0 < x then
      (((if -ν < 0 then x ^ ν else 1) * Real.exp (-lam * x) * p.eval x : ℝ) : ℂ) else 0)
      2 volume := by
    by_cases hν0 : -ν < 0
    · simpa [hν0] using memLp_two_indicator_rpow_mul_exp_neg_poly hν hlam p
    · simpa [hν0] using memLp_two_indicator_rpow_mul_exp_neg_poly (a := 0) (by norm_num) hlam p
  have hreal : MemLp (fun x : ℝ ↦
      (if 0 < x then (halfLineBasis ν lam n x : ℂ) else 0).re) 2 volume := by
    refine (Complex.reCLM.comp_memLp' hpoly).ae_eq (.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · simp only [Function.comp_apply, hx, ↓reduceIte, Complex.reCLM_apply, Complex.ofReal_re,
        halfLineBasis_apply, genLaguerreFun_apply, p, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, neg_neg]
      by_cases hν0 : -ν < 0
      · simp [hν0, abs_of_pos (by linarith : 0 < ν)]
      · simp [hν0, abs_of_nonpos (by linarith : ν ≤ 0)]
    · simp [hx]
  exact memLp_laguerreWeight_zero_of_restrict <| (hreal.restrict (Ioi 0)).ae_eq
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by simp [show 0 < x from hx])

/-- `Lp ℝ 2 (laguerreWeight 0)` representative of $\varphi_n = \mathcal{L}_n^{(-\nu, \lambda)}$. -/
def halfLineBasisLp {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (n : ℕ) :
    Lp ℝ 2 (laguerreWeight 0) :=
  (memLp_halfLineBasis (by linarith) hlam n).toLp (halfLineBasis ν lam n)

/-- Unapplied definitional expansion of `halfLineBasisLp`. -/
theorem halfLineBasisLp_def {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    halfLineBasisLp hν hlam = fun n ↦
      (memLp_halfLineBasis (by linarith) hlam n).toLp (halfLineBasis ν lam n) := by rfl

/-- Almost-everywhere evaluation of `halfLineBasisLp` under `laguerreWeight 0`. -/
theorem coeFn_halfLineBasisLp {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (n : ℕ) :
    (halfLineBasisLp hν hlam n : ℝ → ℝ) =ᵐ[laguerreWeight 0] halfLineBasis ν lam n :=
  (memLp_halfLineBasis (by linarith) hlam n).coeFn_toLp

/-- Zero extension of `halfLineBasisLp` in `Lp ℂ 2 volume`. -/
def genLaguerreFunHalfZeroExtLp {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (n : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  halfLineZeroExtLp (halfLineBasisLp hν hlam n)

/-- Unapplied definitional expansion of `genLaguerreFunHalfZeroExtLp`. -/
theorem genLaguerreFunHalfZeroExtLp_def {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    genLaguerreFunHalfZeroExtLp hν hlam = fun n ↦
      halfLineZeroExtLp (halfLineBasisLp hν hlam n) := by rfl

/-- Pointwise evaluation of `genLaguerreFunHalfZeroExtLp`. -/
@[simp] theorem genLaguerreFunHalfZeroExtLp_apply {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (n : ℕ) :
    genLaguerreFunHalfZeroExtLp hν hlam n = halfLineZeroExtLp (halfLineBasisLp hν hlam n) := by rfl

/-- Almost-everywhere evaluation of `genLaguerreFunHalfZeroExtLp` on $\mathbb{R}$. -/
theorem coeFn_genLaguerreFunHalfZeroExtLp {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (n : ℕ) :
    (genLaguerreFunHalfZeroExtLp hν hlam n : ℝ → ℂ) =ᵐ[volume]
      halfLineZeroExt (halfLineBasis ν lam n) := by
  filter_upwards [coeFn_halfLineZeroExtLp (halfLineBasisLp hν hlam n),
    (ae_laguerreWeight_iff_pos 0).mp (coeFn_halfLineBasisLp hν hlam n)] with x hx1 hx2
  rw [genLaguerreFunHalfZeroExtLp_apply, hx1]; by_cases hx : 0 < x <;> simp [hx, hx2]

private noncomputable def halfLineBasisDerivPoly (ν μ lam : ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.C (hnab ν μ n) *
    (Polynomial.genLaguerre ℝ (ν - μ) n).comp (Polynomial.C (2 * lam) * Polynomial.X)

private lemma temperedIntegralLeftInf_genLaguerre_target {μ ν lam : ℝ} (hμ : 0 < μ)
    (hν : 0 ≤ ν) (hνμ : -1 < ν - μ) (hlam : 0 < lam) (n : ℕ) (x : ℝ) :
    temperedIntegralLeftInf μ lam (fun t : ℝ ↦ if 0 < t then ((t ^ (ν - μ) * Real.exp (-lam * t) *
        (halfLineBasisDerivPoly ν μ lam n).eval t : ℝ) : ℂ) else 0) x =
      halfLineZeroExt (halfLineBasis ν lam n) x := by
  let g : ℝ → ℝ := fun t ↦ hnab ν μ n * t ^ (ν - μ) * Real.exp (-lam * t) *
    (Polynomial.genLaguerre ℝ (ν - μ) n).eval (2 * lam * t)
  rw [show (fun t : ℝ ↦ if 0 < t then ((t ^ (ν - μ) * Real.exp (-lam * t) *
      (halfLineBasisDerivPoly ν μ lam n).eval t : ℝ) : ℂ) else 0) = halfLineZeroExt g from
    funext fun t ↦ by by_cases ht : 0 < t <;> simp [g, halfLineZeroExt_apply,
      halfLineBasisDerivPoly, ht]; ring]
  by_cases hx : 0 < x
  · rw [halfLineZeroExt_of_pos _ hx, temperedIntegralLeftInf_halfLineZeroExt_of_pos μ lam g hx,
      temperedIntegralLeft_def, Complex.real_smul]
    have h2lam : 0 < 2 * lam := by positivity
    have hrl : riemannLiouvilleIntegral μ 0 (fun t : ℝ ↦ Real.exp (lam * t) • (g t : ℂ)) x =
        ((hnab ν μ n * (2 * lam) ^ (-(ν - μ)) : ℝ) : ℂ) *
          Complex.ofRealCLM (riemannLiouvilleIntegral μ 0 (fun t : ℝ ↦
            (fun s : ℝ ↦ s ^ (ν - μ) * (Polynomial.genLaguerre ℝ (ν - μ) n).eval s)
              (2 * lam * t)) x) := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
        ← Complex.ofRealCLM.integral_comp_comm' Complex.isometry_ofReal.antilipschitzWith,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hpow : t ^ (ν - μ) = (2 * lam) ^ (-(ν - μ)) * (2 * lam * t) ^ (ν - μ) := by
        rw [Real.mul_rpow h2lam.le ht.1.le, ← mul_assoc, ← Real.rpow_add h2lam, neg_add_cancel,
          Real.rpow_zero, one_mul]
      have hexp1 : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
        rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
      dsimp only [g]
      rw [smul_eq_mul, Complex.real_smul, Complex.real_smul, Complex.ofRealCLM_apply,
        hpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      calc (x - t) ^ (μ - 1) / Real.Gamma μ * (Real.exp (lam * t) *
              (hnab ν μ n * ((2 * lam) ^ (-(ν - μ)) * (2 * lam * t) ^ (ν - μ)) *
                Real.exp (-lam * t) * (Polynomial.genLaguerre ℝ (ν - μ) n).eval (2 * lam * t)))
          = hnab ν μ n * (2 * lam) ^ (-(ν - μ)) * ((Real.exp (lam * t) * Real.exp (-lam * t)) *
              ((x - t) ^ (μ - 1) / Real.Gamma μ * ((2 * lam * t) ^ (ν - μ) *
                (Polynomial.genLaguerre ℝ (ν - μ) n).eval (2 * lam * t)))) := by ring
        _ = _ := by rw [hexp1, one_mul]
    rw [hrl, Complex.ofRealCLM_apply, riemannLiouvilleIntegral_comp_mul (E := ℝ) h2lam
        (fun s : ℝ ↦ s ^ (ν - μ) * (Polynomial.genLaguerre ℝ (ν - μ) n).eval s), mul_zero,
      smul_eq_mul, riemannLiouvilleIntegral_rpow_mul_genLaguerre_hnab hμ hνμ n (mul_pos h2lam hx),
      halfLineBasis_apply, genLaguerreFun_neg_eq_rpow_mul hν, genLaguerreFun_of_nonneg hν]
    have hG1 : Real.Gamma ((n : ℝ) + 1 + ν - μ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    have hG2 : Real.Gamma ((n : ℝ) + 1 + ν) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    have hh : hnab ν μ n * hnab (ν - μ) (-μ) n = 1 := by
      rw [hnab_def, hnab_def, show (n : ℝ) + 1 + (ν - μ) = (n : ℝ) + 1 + ν - μ by ring,
        show (n : ℝ) + 1 + ν - μ - -μ = (n : ℝ) + 1 + ν by ring]; field_simp [hG1, hG2]
    have hxpow : (2 * lam) ^ (-(ν - μ)) * (2 * lam) ^ (-μ) * (2 * lam * x) ^ ((ν - μ) + μ) =
        x ^ ν := by
      rw [sub_add_cancel, Real.mul_rpow h2lam.le hx.le,
        show (2 * lam) ^ (-(ν - μ)) * (2 * lam) ^ (-μ) * ((2 * lam) ^ ν * x ^ ν) =
          ((2 * lam) ^ (-(ν - μ) + (-μ + ν))) * x ^ ν by
            rw [Real.rpow_add h2lam, Real.rpow_add h2lam]; ring,
        show -(ν - μ) + (-μ + ν) = 0 by ring, Real.rpow_zero, one_mul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    calc Real.exp (-(lam * x)) * (hnab ν μ n * (2 * lam) ^ (-(ν - μ)) *
            ((2 * lam) ^ (-μ) * (hnab (ν - μ) (-μ) n * (2 * lam * x) ^ (ν - μ + μ) *
              (Polynomial.genLaguerre ℝ (ν - μ + μ) n).eval (2 * lam * x))))
        = (hnab ν μ n * hnab (ν - μ) (-μ) n) * ((2 * lam) ^ (-(ν - μ)) * (2 * lam) ^ (-μ) *
            (2 * lam * x) ^ ((ν - μ) + μ)) * Real.exp (-lam * x) *
            (Polynomial.genLaguerre ℝ ((ν - μ) + μ) n).eval (2 * lam * x) := by rw [neg_mul]; ring
      _ = _ := by rw [hh, hxpow, sub_add_cancel, one_mul]; ring
  · rw [halfLineZeroExt_of_nonpos _ (not_lt.mp hx),
      temperedIntegralLeftInf_halfLineZeroExt_of_nonpos μ lam g (not_lt.mp hx)]

private lemma iteratedDeriv_ofRealCLM_comp (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv m (fun y : ℝ ↦ Complex.ofRealCLM (f y)) x =
      Complex.ofRealCLM (iteratedDeriv m f x) := by
  induction m generalizing f x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv m (fun y : ℝ ↦ Complex.ofRealCLM (f y)) =
        fun y : ℝ ↦ Complex.ofRealCLM (iteratedDeriv m f y) from funext fun y ↦ ih f y]
    by_cases hf : DifferentiableAt ℝ (iteratedDeriv m f) x
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
    · have hnot : ¬DifferentiableAt ℝ (fun y : ℝ ↦ Complex.ofRealCLM (iteratedDeriv m f y)) x :=
        fun hc ↦ hf <| by
          have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc.hasDerivAt).differentiableAt
          rwa [show Complex.reCLM ∘ (fun y : ℝ ↦ Complex.ofRealCLM (iteratedDeriv m f y)) =
            iteratedDeriv m f by ext; simp] at hre
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, map_zero]

/-- Commutation of `temperedDerivLeft` with real-to-complex coercion `x ↦ (f x : ℂ)`. -/
theorem temperedDerivLeft_ofReal (k : ℕ) (μ lam a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    temperedDerivLeft k μ lam a (fun t : ℝ ↦ (f t : ℂ)) x =
      ((temperedDerivLeft k μ lam a f x : ℝ) : ℂ) := by
  change temperedDerivLeft k μ lam a (fun t : ℝ ↦ Complex.ofRealCLM (f t)) x = _
  rw [temperedDerivLeft_def, temperedDerivLeft_def, riemannLiouvilleDerivOrder_def,
    riemannLiouvilleDerivOrder_def,
    show (fun t : ℝ ↦ Real.exp (lam * t) • Complex.ofRealCLM (f t)) =
      fun t : ℝ ↦ Complex.ofRealCLM (Real.exp (lam * t) • f t) by ext; rw [map_smul],
    show riemannLiouvilleIntegral ((k : ℝ) - μ) a
        (fun t : ℝ ↦ Complex.ofRealCLM (Real.exp (lam * t) • f t)) =
      fun y : ℝ ↦ Complex.ofRealCLM (riemannLiouvilleIntegral ((k : ℝ) - μ) a
        (fun t : ℝ ↦ Real.exp (lam * t) • f t) y) from funext fun y ↦ by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
        ← Complex.ofRealCLM.integral_comp_comm' Complex.isometry_ofReal.antilipschitzWith]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        simp [Complex.real_smul, Complex.ofReal_mul],
    iteratedDeriv_ofRealCLM_comp, ← map_smul]; rfl

private lemma temperedDerivLeft_genLaguerreFun_rpow_ofReal (k : ℕ) {μ ν lam : ℝ}
    (hμk : μ < (k : ℝ)) (hν0 : 0 ≤ ν) (hνμ : μ - 1 < ν) (hlam : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : 0 < x) :
    temperedDerivLeft k μ lam 0 (fun t : ℝ ↦ (genLaguerreFun (-ν) lam n t : ℂ)) x =
      ((x ^ (ν - μ) * Real.exp (-lam * x) *
        (halfLineBasisDerivPoly ν μ lam n).eval x : ℝ) : ℂ) := by
  rw [temperedDerivLeft_ofReal,
    temperedDerivLeft_genLaguerreFun_rpow k hμk hν0 hνμ hlam n hx]
  simp only [halfLineBasisDerivPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_X]; congr 1; ring

private lemma halfLineBasis_deriv_indicator_eq {μ ν lam : ℝ} (hμ1 : μ < 1) (hν0 : 0 ≤ ν)
    (hνμ : μ - 1 < ν) (hlam : 0 < lam) (n : ℕ) :
    (fun x : ℝ ↦ if 0 < x then (temperedDerivLeft 1 μ lam 0
        (fun t : ℝ ↦ (halfLineBasis ν lam n t : ℂ)) x) else 0) =
      fun x : ℝ ↦ if 0 < x then ((x ^ (ν - μ) * Real.exp (-lam * x) *
        (halfLineBasisDerivPoly ν μ lam n).eval x : ℝ) : ℂ) else 0 :=
  funext fun x ↦ by
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, halfLineBasis_def]
      exact temperedDerivLeft_genLaguerreFun_rpow_ofReal 1 (by exact_mod_cast hμ1) hν0 hνμ hlam n hx
    · simp [hx]

/-- **Remark 4.1**: for $0 < \mu < 1$, $\lambda > 0$, and $\max(0, \mu - 1/2) < \nu$, the
zero-extended GLF $\tilde{\mathcal{L}}_n^{(-\nu, \lambda)}$ belongs to
$W_\lambda^{\mu, 2}(\mathbb{R})$, and its `Lp` tempered derivative agrees a.e. with
$\mathbf{1}_{(0, \infty)} \, {}_0\mathrm{D}_x^{1, \mu, \lambda} \mathcal{L}_n^{(-\nu, \lambda)}$.
-/
theorem memTemperedSobolev_and_coeFn_temperedDerivLeftInfLp_genLaguerreFun {μ ν lam : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (n : ℕ) :
    MemTemperedSobolev μ lam
        (genLaguerreFunHalfZeroExtLp (lt_of_le_of_lt (le_max_left 0 _) hν) hlam n) ∧
      (⇑(temperedDerivLeftInfLp μ lam
          (genLaguerreFunHalfZeroExtLp (lt_of_le_of_lt (le_max_left 0 _) hν) hlam n)) :
          ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦ if 0 < x then
          (temperedDerivLeft 1 μ lam 0 (fun t : ℝ ↦ (halfLineBasis ν lam n t : ℂ)) x) else 0 := by
  have hν0 : 0 < ν := lt_of_le_of_lt (le_max_left 0 _) hν
  have hνμ_half : -(1 / 2 : ℝ) < ν - μ := by linarith [le_max_right (0 : ℝ) (μ - 1 / 2)]
  have hνμ_one : μ - 1 < ν := by linarith [le_max_right (0 : ℝ) (μ - 1 / 2)]
  let g : ℝ → ℂ := fun x ↦ if 0 < x then ((x ^ (ν - μ) * Real.exp (-lam * x) *
    (halfLineBasisDerivPoly ν μ lam n).eval x : ℝ) : ℂ) else 0
  have hg_mem := memLp_two_indicator_rpow_mul_exp_neg_poly hνμ_half hlam
    (halfLineBasisDerivPoly ν μ lam n)
  let gLp : Lp ℂ 2 (volume : Measure ℝ) := hg_mem.toLp g
  have hint_eq : temperedIntegralLeftInfLp μ lam gLp = genLaguerreFunHalfZeroExtLp hν0 hlam n := by
    apply Lp.ext
    filter_upwards [coeFn_temperedIntegralLeftInfLp hμ0 hlam gLp,
      coeFn_genLaguerreFunHalfZeroExtLp hν0 hlam n] with x hx1 hx2
    rw [hx1, hx2, show temperedIntegralLeftInf μ lam (gLp : ℝ → ℂ) x =
        temperedIntegralLeftInf μ lam g x by
      rw [temperedIntegralLeftInf_eq_conv_kernel, temperedIntegralLeftInf_eq_conv_kernel]
      refine integral_congr_ae ?_
      filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp
        hg_mem.coeFn_toLp] with t ht
      rw [show (gLp : ℝ → ℂ) (x - t) = g (x - t) from ht]]
    exact temperedIntegralLeftInf_genLaguerre_target hμ0 hν0.le (by linarith) hlam n x
  refine ⟨hint_eq ▸ memTemperedSobolev_temperedIntegralLeftInfLp hμ0.le hlam gLp, ?_⟩
  rw [← hint_eq, temperedDerivLeftInfLp_temperedIntegralLeftInfLp hμ0.le hlam gLp,
    halfLineBasis_deriv_indicator_eq hμ1 hν0.le hνμ_one hlam n]
  exact hg_mem.coeFn_toLp

/-- Separate projection: $W_\lambda^{\mu, 2}(\mathbb{R})$ membership of zero-extended GLFs. -/
theorem memTemperedSobolev_genLaguerreFunHalfZeroExtLp {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (n : ℕ) :
    MemTemperedSobolev μ lam
      (genLaguerreFunHalfZeroExtLp (lt_of_le_of_lt (le_max_left 0 _) hν) hlam n) :=
  (memTemperedSobolev_and_coeFn_temperedDerivLeftInfLp_genLaguerreFun hμ0 hμ1 hlam hν n).1

/-- Separate projection: a.e. coincidence of `temperedDerivLeftInfLp` and `temperedDerivLeft`
for zero-extended GLFs. -/
theorem coeFn_temperedDerivLeftInfLp_genLaguerreFunHalfZeroExtLp {μ ν lam : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (n : ℕ) :
    (⇑(temperedDerivLeftInfLp μ lam
        (genLaguerreFunHalfZeroExtLp (lt_of_le_of_lt (le_max_left 0 _) hν) hlam n)) :
        ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if 0 < x then
        (temperedDerivLeft 1 μ lam 0 (fun t : ℝ ↦ (halfLineBasis ν lam n t : ℂ)) x) else 0 :=
  (memTemperedSobolev_and_coeFn_temperedDerivLeftInfLp_genLaguerreFun hμ0 hμ1 hlam hν n).2

/-- Fourier identity for GLFs:
$\mathscr{F}[\mathbf{1}_{(0, \infty)} \, {}_0\mathrm{D}_x^{1, \mu, \lambda}
\mathcal{L}_n^{(-\nu, \lambda)}](\omega) =
(\lambda + i\omega)^\mu \mathscr{F}[\tilde{\mathcal{L}}_n^{(-\nu, \lambda)}](\omega)$ a.e. -/
theorem angularFourier_temperedDerivLeft_genLaguerreFun {μ ν lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hν : max 0 (μ - 1 / 2) < ν) (n : ℕ) :
    (fun ξ : ℝ ↦ angularFourier (fun x : ℝ ↦
        if 0 < x then (temperedDerivLeft 1 μ lam 0
          (fun t : ℝ ↦ (halfLineBasis ν lam n t : ℂ)) x) else 0) ξ) =ᵐ[volume]
      fun ξ : ℝ ↦ ((lam : ℂ) + Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        angularFourier (halfLineZeroExt (halfLineBasis ν lam n)) ξ := by
  have hν0 : 0 < ν := lt_of_le_of_lt (le_max_left 0 _) hν
  have hνμ_half : -(1 / 2 : ℝ) < ν - μ := by linarith [le_max_right (0 : ℝ) (μ - 1 / 2)]
  have hνμ_one : μ - 1 < ν := by linarith [le_max_right (0 : ℝ) (μ - 1 / 2)]
  have hd_eq := halfLineBasis_deriv_indicator_eq hμ1 hν0.le hνμ_one hlam n (μ := μ)
  let q : ℝ[X] := (Polynomial.genLaguerre ℝ ν n).comp (Polynomial.C (2 * lam) * Polynomial.X)
  have hu_eq : halfLineZeroExt (halfLineBasis ν lam n) = fun x ↦
      if 0 < x then ((x ^ ν * Real.exp (-lam * x) * q.eval x : ℝ) : ℂ) else 0 := by
    ext x; by_cases hx : 0 < x
    · simp only [halfLineZeroExt_of_pos _ hx, halfLineBasis_apply,
        genLaguerreFun_neg_eq_rpow_mul hν0.le, genLaguerreFun_of_nonneg hν0.le, q,
        Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hx,
        ↓reduceIte]; push_cast; ring
    · simp only [halfLineZeroExt_of_nonpos _ (not_lt.mp hx), hx, ↓reduceIte]
  have hd_L1 := integrable_indicator_rpow_mul_exp_neg_poly (by linarith : -1 < ν - μ) hlam
    (halfLineBasisDerivPoly ν μ lam n)
  have hd_L2 := memLp_two_indicator_rpow_mul_exp_neg_poly hνμ_half hlam
    (halfLineBasisDerivPoly ν μ lam n)
  have hu_L1 := hu_eq ▸ integrable_indicator_rpow_mul_exp_neg_poly (by linarith : -1 < ν) hlam q
  have hu_L2 := hu_eq ▸ memLp_two_indicator_rpow_mul_exp_neg_poly (by linarith : -(1 / 2 : ℝ) < ν)
    hlam q
  have hF3 := coeFn_angularFourierLp_temperedDerivLeftInfLp
    (memTemperedSobolev_genLaguerreFunHalfZeroExtLp hμ0 hμ1 hlam hν n)
  rw [Lp.ext ((coeFn_temperedDerivLeftInfLp_genLaguerreFunHalfZeroExtLp hμ0 hμ1 hlam hν n).trans
      (by rw [hd_eq]; exact hd_L2.coeFn_toLp.symm)),
    Lp.ext ((coeFn_genLaguerreFunHalfZeroExtLp hν0 hlam n).trans hu_L2.coeFn_toLp.symm)] at hF3
  filter_upwards [coeFn_angularFourierLp_toLp hd_L1 hd_L2,
    coeFn_angularFourierLp_toLp hu_L1 hu_L2, hF3] with ξ hξ1 hξ2 hξ3
  rw [hd_eq, ← hξ1, hξ3, hξ2]

end ZeroExtensionAndRemark

end Papers.arxiv_1703_04942
