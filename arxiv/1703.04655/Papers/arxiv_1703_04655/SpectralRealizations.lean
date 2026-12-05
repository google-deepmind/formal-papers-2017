module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Svitlana Konareva,
   "Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space
   (in Russian)", arXiv:1703.04655v1, https://arxiv.org/abs/1703.04655. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Fourier.IdempotentMeasure.BohrCompactification
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.RepresentationTheory.Compact.Haar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Concrete Spectral Realizations

This module formalizes Section 7 of Babenko and Konareva (`arXiv:1703.04655v1`), constructing the
three concrete Hilbert-space resolutions of the identity (`TauCeti.ProjValMeasure ℝ H`) to which
the abstract Jackson–Stechkin inequalities apply:

1. **Periodic functions `L²(𝕋)`**: `periodicPVM` on
   `MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)`, defined as
   the eigenbasis spectral measure of `fourierBasis` with frequencies `k : ℤ ↦ (k : ℝ)`.
2. **Real-line functions `L²(ℝ)`**: `realLinePVM` on
   `MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)`, obtained by unitary
   conjugation of multiplication by `id` via `MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ`. We
   prove its full-support property on closed intervals, identify its `(-σ, σ)` spectral range with
   `MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ`, and derive the Dirichlet-kernel integral formula
   for spectral projections onto `[s, t]` (noting that conjugation by `bochnerPlancherelEquivReal`
   corresponds to `-i d/du`, whose kernel has phase `u - z` and agrees with `i d/du` on every
   symmetric interval `(-σ, σ)`).
3. **Bohr almost periodic functions `Π` and Besicovitch completion `Π̃`**: `BohrAlmostPeriodic`,
   the Bohr mean `bohrMean`, its identification with normalized Haar integration on the Bohr
   compactification `BohrReal`, the pre-Hilbert carrier `BohrPreHilbert`, its Hilbert completion
   `BesicovitchSpace`, the orthonormal basis `bohrBasis`, Fourier–Bohr coefficients `bohrCoeff`,
   countable spectrum `bohrSpectrum`, spectral measure `besicovitchPVM`, range characterization,
   and Parseval identity for tail projections.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1703_04655

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

/-! ### 1. Periodic Functions `L²(𝕋)` -/

section PeriodicL2

/-- Spectral resolution of the identity on `L²(𝕋)` (`T = 2π`), projecting onto the Fourier
harmonics `k ∈ ℤ` whose real frequency `(k : ℝ)` lies in a Borel set `β ⊆ ℝ`. -/
noncomputable def periodicPVM :
    TauCeti.ProjValMeasure ℝ
      (MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :=
  TauCeti.ProjValMeasure.eigenbasisPVM (@fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩)
    (fun k : ℤ ↦ (k : ℝ))

/-- Definitional unfolding of `periodicPVM`. -/
theorem periodicPVM_def :
    periodicPVM =
      TauCeti.ProjValMeasure.eigenbasisPVM (@fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩)
        (fun k : ℤ ↦ (k : ℝ)) := by rfl

/-- The `k`-th Fourier coefficient of `periodicPVM.proj β hβ x` retains `fourierCoeff x k` when
`(k : ℝ) ∈ β` and vanishes otherwise. -/
theorem periodicPVM_proj_fourierCoeff (β : Set ℝ) (hβ : MeasurableSet β)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩))
    (k : ℤ) :
    @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ (periodicPVM.proj β hβ x) k =
      by classical exact
        if (k : ℝ) ∈ β then @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ x k else 0 := by
  classical
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [← @fourierBasis_repr (2 * Real.pi) hT, HilbertBasis.repr_apply_apply, periodicPVM_def,
    TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj,
    ← HilbertBasis.repr_apply_apply, @fourierBasis_repr (2 * Real.pi) hT]

/-- `L²`-Fourier series expansion of the spectral projection `periodicPVM.proj β hβ x`. -/
theorem hasSum_periodicPVM_proj (β : Set ℝ) (hβ : MeasurableSet β)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    HasSum
      (fun k : ℤ ↦ by
        classical
        exact if (k : ℝ) ∈ β then
          @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ x k •
            @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k
        else 0)
      (periodicPVM.proj β hβ x) := by
  classical
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  refine ((@fourierBasis (2 * Real.pi) hT).hasSum_repr (periodicPVM.proj β hβ x)).congr_fun
    fun k ↦ ?_
  rw [@fourierBasis_repr (2 * Real.pi) hT, periodicPVM_proj_fourierCoeff,
    @coe_fourierBasis (2 * Real.pi) hT]
  split_ifs <;> simp

/-- Range characterization of `periodicPVM.proj β hβ`: an element `x ∈ L²(𝕋)` lies in the range
if and only if its Fourier coefficients vanish outside `β`. -/
theorem mem_range_periodicPVM_proj_iff (β : Set ℝ) (hβ : MeasurableSet β)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    x ∈ (periodicPVM.proj β hβ).range ↔
      ∀ k : ℤ, (k : ℝ) ∉ β →
        @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ x k = 0 := by
  classical
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hrange : x ∈ (periodicPVM.proj β hβ).range ↔ periodicPVM.proj β hβ x = x :=
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ periodicPVM.proj_apply_proj β hβ y, fun hx ↦ ⟨x, hx⟩⟩
  rw [hrange, ← (@fourierBasis (2 * Real.pi) hT).repr.injective.eq_iff, lp.ext_iff, funext_iff]
  constructor
  · intro h k hk
    have hk' := h k
    change (@fourierBasis (2 * Real.pi) hT).repr (periodicPVM.proj β hβ x) k =
      (@fourierBasis (2 * Real.pi) hT).repr x k at hk'
    rw [@fourierBasis_repr (2 * Real.pi) hT, @fourierBasis_repr (2 * Real.pi) hT,
      periodicPVM_proj_fourierCoeff, ite_eq_right_iff.mpr (fun hmem ↦ (hk hmem).elim)] at hk'
    exact hk'.symm
  · intro h k
    change (@fourierBasis (2 * Real.pi) hT).repr (periodicPVM.proj β hβ x) k =
      (@fourierBasis (2 * Real.pi) hT).repr x k
    rw [@fourierBasis_repr (2 * Real.pi) hT, @fourierBasis_repr (2 * Real.pi) hT,
      periodicPVM_proj_fourierCoeff]
    split_ifs with hk
    · rfl
    · exact (h k hk).symm

/-- Parseval identity for the high-frequency tail projection `periodicPVM.proj (-σ, σ)ᶜ`. -/
theorem periodicPVM_proj_compl_norm_sq (σ : ℝ)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    ‖periodicPVM.proj (Set.Ioo (-σ) σ)ᶜ measurableSet_Ioo.compl x‖ ^ 2 =
      ∑' k : ℤ, if σ ≤ |(k : ℝ)| then
        ‖@fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ x k‖ ^ 2 else 0 := by
  classical
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [← HilbertBasis.tsum_norm_sq_inner (@fourierBasis (2 * Real.pi) hT)]
  refine tsum_congr fun k ↦ ?_
  rw [← HilbertBasis.repr_apply_apply, @fourierBasis_repr (2 * Real.pi) hT,
    periodicPVM_proj_fourierCoeff]
  have hmem : ((k : ℝ) ∈ (Set.Ioo (-σ) σ)ᶜ) ↔ σ ≤ |(k : ℝ)| := by
    rw [Set.mem_compl_iff, Set.mem_Ioo, ← abs_lt, not_lt]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hmem.mp h1) h2
  · exact absurd (hmem.mpr h2) h1
  · simp

end PeriodicL2

/-! ### 2. Real-Line Functions `L²(ℝ)` -/

section RealLineL2

/-- Spectral resolution of the identity on `L²(ℝ)` obtained by conjugating frequency-space
multiplication by `id` via the unitary Bochner–Plancherel Fourier transform. -/
noncomputable def realLinePVM :
    TauCeti.ProjValMeasure ℝ
      (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
  (MeasureTheory.mulRealLpPVM (MeasureTheory.volume : MeasureTheory.Measure ℝ) id measurable_id)
    |>.unitaryConj (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm

/-- Definitional unfolding of `realLinePVM`. -/
theorem realLinePVM_def :
    realLinePVM =
      (MeasureTheory.mulRealLpPVM (MeasureTheory.volume : MeasureTheory.Measure ℝ) id
        measurable_id).unitaryConj (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm := by rfl

/-- Explicit action of `realLinePVM.proj B hB` via the Bochner–Plancherel transform. -/
theorem realLinePVM_proj_apply (B : Set ℝ) (hB : MeasurableSet B)
    (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    realLinePVM.proj B hB x =
      (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm
        ((MeasureTheory.mulRealLpPVM MeasureTheory.volume id measurable_id).proj B hB
          (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ x)) := by
  rw [realLinePVM_def, TauCeti.ProjValMeasure.unitaryConj_proj]; rfl

/-- Full-support property: `realLinePVM` assigns a nonzero projection to every nondegenerate closed
interval `[t, t + ε]` with `ε > 0`. -/
theorem realLinePVM_proj_Icc_ne_zero (t ε : ℝ) (hε : 0 < ε) :
    realLinePVM.proj (Set.Icc t (t + ε)) measurableSet_Icc ≠ 0 := by
  intro hzero
  rw [realLinePVM_def, TauCeti.ProjValMeasure.unitaryConj_proj_eq_zero_iff] at hzero
  set s : Set ℝ := Set.Icc t (t + ε)
  have hs_meas : MeasurableSet s := measurableSet_Icc
  have hs_fin : (volume : Measure ℝ) s ≠ ⊤ := by simp [s, Real.volume_Icc]
  have hmem : MemLp (s.indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) :=
    memLp_indicator_const 2 hs_meas.nullMeasurableSet (1 : ℂ) (Or.inr hs_fin)
  let g : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp (s.indicator (fun _ : ℝ ↦ (1 : ℂ)))
  have hfix : (MeasureTheory.mulRealLpPVM (volume : Measure ℝ) id measurable_id).proj s hs_meas g =
      g := by
    apply Lp.ext
    filter_upwards [MeasureTheory.mulRealLpPVM_proj_apply_ae (volume : Measure ℝ) id measurable_id
      hs_meas g, hmem.coeFn_toLp] with ξ hξ hg
    rw [hξ, Set.preimage_id]
    by_cases hmemξ : ξ ∈ s
    · exact Set.indicator_of_mem hmemξ _
    · rw [Set.indicator_of_notMem hmemξ, hg, Set.indicator_of_notMem hmemξ]
  have hg_zero : g = 0 := by rw [← hfix, hzero, zero_apply]
  have hnorm_zero : eLpNorm (s.indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) = 0 := by
    have h1 : eLpNorm (g : ℝ → ℂ) 2 (volume : Measure ℝ) = 0 := by
      rw [hg_zero]
      exact (eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))).trans eLpNorm_zero
    exact (eLpNorm_congr_ae hmem.coeFn_toLp.symm).trans h1
  have hnorm_eq :
      eLpNorm (s.indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) =
        ‖(1 : ℂ)‖ₑ * (volume s) ^ (1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_indicator_const hs_meas.nullMeasurableSet (by norm_num) (by norm_num)
  rw [hnorm_eq, eNorm_one, one_mul] at hnorm_zero
  have hvol_pos : (0 : ℝ≥0∞) < volume s := by
    rw [Real.volume_Icc, add_sub_cancel_left]; exact ENNReal.ofReal_pos.mpr hε
  exact (ENNReal.rpow_pos_of_nonneg hvol_pos (by norm_num)).ne' hnorm_zero

/-- The range of the spectral projection `realLinePVM.proj (-σ, σ)` coincides with the
band-limited subspace `MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ`. -/
theorem range_realLinePVM_proj_Ioo_eq_bandLimitedSubspace (σ : ℝ) :
    (realLinePVM.proj (Set.Ioo (-σ) σ) measurableSet_Ioo).range =
      MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ := by
  ext f
  have hrange :
      f ∈ (realLinePVM.proj (Set.Ioo (-σ) σ) measurableSet_Ioo).range ↔
        realLinePVM.proj (Set.Ioo (-σ) σ) measurableSet_Ioo f = f :=
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ realLinePVM.proj_apply_proj (Set.Ioo (-σ) σ) measurableSet_Ioo y,
      fun hf ↦ ⟨f, hf⟩⟩
  rw [hrange, MeasureTheory.Lp.mem_bandLimitedSubspace, MeasureTheory.Lp.isBandLimited_iff,
    realLinePVM_proj_apply, (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm_apply_eq,
    MeasureTheory.Lp.bochnerPlancherelEquivReal_def]
  set fHat := MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ f
  have hae_eq :
      (MeasureTheory.mulRealLpPVM (volume : Measure ℝ) id measurable_id).proj (Set.Ioo (-σ) σ)
          measurableSet_Ioo fHat = fHat ↔
        ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ Set.Ioo (-σ) σ → fHat ξ = 0 := by
    rw [MeasureTheory.Lp.ext_iff]
    have hproj := MeasureTheory.mulRealLpPVM_proj_apply_ae (volume : Measure ℝ) id measurable_id
      (B := Set.Ioo (-σ) σ) measurableSet_Ioo fHat
    constructor
    · intro h
      filter_upwards [h, hproj] with ξ hξ1 hξ2 hnot
      rw [← hξ1, hξ2, Set.preimage_id, Set.indicator_of_notMem hnot]
    · intro h
      filter_upwards [h, hproj] with ξ hξ1 hξ2
      rw [hξ2, Set.preimage_id]
      by_cases hmem : ξ ∈ Set.Ioo (-σ) σ
      · exact Set.indicator_of_mem hmem _
      · rw [Set.indicator_of_notMem hmem, hξ1 hmem]
  rw [hae_eq]
  have hnull : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ σ ∧ ξ ≠ -σ :=
    (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  constructor
  · intro h
    filter_upwards [h] with ξ hξ hlt
    apply hξ
    rw [Set.mem_Ioo, ← abs_lt, ← Real.norm_eq_abs]
    exact not_lt.mpr hlt.le
  · intro h
    filter_upwards [h, hnull] with ξ hξ ⟨hne1, hne2⟩ hnot
    apply hξ
    rw [Set.mem_Ioo, ← abs_lt, not_lt, ← Real.norm_eq_abs] at hnot
    refine lt_of_le_of_ne hnot fun hEq ↦ ?_
    rw [Real.norm_eq_abs] at hEq
    rcases eq_or_eq_neg_of_abs_eq hEq.symm with rfl | rfl
    · exact hne1 rfl
    · exact hne2 rfl

/-- Elementary exponential integral over `[s, t]` yielding the Dirichlet kernel. -/
private theorem setIntegral_Icc_exp_mul_sub {s t : ℝ} (hst : s < t) (u z : ℝ) :
    ∫ ξ in Set.Icc s t, Complex.exp (Complex.I * (ξ : ℂ) * ((u - z : ℝ) : ℂ)) =
      if z = u then ((t - s : ℝ) : ℂ)
      else (Complex.exp (Complex.I * (t : ℂ) * ((u - z : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (s : ℂ) * ((u - z : ℝ) : ℂ))) /
          (Complex.I * ((u - z : ℝ) : ℂ)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst.le]
  split_ifs with hzu
  · subst hzu; simp
  · have hc : Complex.I * ((u - z : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hzu)))
    have hcongr :
        (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * ((u - z : ℝ) : ℂ))) =
          (fun ξ : ℝ ↦ Complex.exp ((Complex.I * ((u - z : ℝ) : ℂ)) * (ξ : ℂ))) := by
      funext ξ; congr 1; ring
    rw [hcongr, integral_exp_mul_complex hc]
    congr 1; congr 1 <;> congr 1 <;> ring

/-- Dirichlet-kernel integral representation of `realLinePVM.proj [s, t]` for `x ∈ L¹(ℝ) ∩ L²(ℝ)`.
Because `realLinePVM` is conjugated by `bochnerPlancherelEquivReal`, the kernel has phase `u - z`
(corresponding to `-i d/du`; for symmetric intervals `[-σ, σ]` this agrees identically with the
`z - u` kernel of `i d/du`). -/
theorem realLinePVM_proj_Icc_eq_dirichlet_integral {s t : ℝ} (hst : s < t) {x : ℝ → ℂ}
    (hx1 : MeasureTheory.Integrable x MeasureTheory.volume)
    (hx2 : MeasureTheory.MemLp x 2 MeasureTheory.volume) :
    ⇑(realLinePVM.proj (Set.Icc s t) measurableSet_Icc (hx2.toLp x)) =ᵐ[MeasureTheory.volume]
      fun u : ℝ ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ z : ℝ,
            (if z = u then ((t - s : ℝ) : ℂ)
            else
              (Complex.exp (Complex.I * (t : ℂ) * ((u - z : ℝ) : ℂ)) -
                Complex.exp (Complex.I * (s : ℂ) * ((u - z : ℝ) : ℂ))) /
                (Complex.I * ((u - z : ℝ) : ℂ))) * x z := by
  let fHat : Lp ℂ 2 (volume : Measure ℝ) :=
    (MeasureTheory.mulRealLpPVM (volume : Measure ℝ) id measurable_id).proj (Set.Icc s t)
      measurableSet_Icc (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ (hx2.toLp x))
  have hfHat_ae :
      (fHat : ℝ → ℂ) =ᵐ[volume] (Set.Icc s t).indicator (MeasureTheory.bochnerFourier x) := by
    have h1 := MeasureTheory.mulRealLpPVM_proj_apply_ae (volume : Measure ℝ) id measurable_id
      (B := Set.Icc s t) measurableSet_Icc
      (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ (hx2.toLp x))
    have h2 :
        (⇑(MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ (hx2.toLp x)) : ℝ → ℂ) =ᵐ[volume]
          MeasureTheory.bochnerFourier x := by
      rw [MeasureTheory.Lp.bochnerPlancherelEquivReal_def]
      exact hx1.coeFn_bochnerPlancherelEquiv_toLp hx2
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    rw [hξ1, Set.preimage_id]
    by_cases hmem : ξ ∈ Set.Icc s t <;> simp [hmem, hξ2]
  have hfHat_vanish : ∀ᵐ ξ ∂(volume : Measure ℝ), max |s| |t| < ‖ξ‖ → fHat ξ = 0 := by
    filter_upwards [hfHat_ae] with ξ hξ hlt
    rw [hξ, Set.indicator_of_notMem]
    intro ⟨hsξ, hξt⟩
    rw [Real.norm_eq_abs] at hlt
    have habs : |ξ| ≤ max |s| |t| :=
      abs_le.mpr ⟨by linarith [neg_abs_le s, le_max_left |s| |t|],
        by linarith [le_abs_self t, le_max_right |s| |t|]⟩
    exact not_lt_of_ge habs hlt
  have hinv_ae :
      ⇑(realLinePVM.proj (Set.Icc s t) measurableSet_Icc (hx2.toLp x)) =ᵐ[volume]
        MeasureTheory.bochnerFourierInv (fHat : ℝ → ℂ) := by
    rw [realLinePVM_proj_apply, MeasureTheory.Lp.bochnerPlancherelEquivReal_def]
    exact MeasureTheory.Lp.coeFn_bochnerPlancherelEquiv_symm_ae_eq_bochnerFourierInv fHat
      hfHat_vanish
  refine hinv_ae.trans (Filter.Eventually.of_forall fun u ↦ ?_)
  have hstep1 :
      MeasureTheory.bochnerFourierInv (fHat : ℝ → ℂ) u =
        MeasureTheory.bochnerFourierInv
          ((Set.Icc s t).indicator (MeasureTheory.bochnerFourier x)) u := by
    rw [MeasureTheory.bochnerFourierInv_apply, MeasureTheory.bochnerFourierInv_apply]
    congr 1
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hfHat_ae] with ξ hξ; rw [hξ]
  rw [hstep1, MeasureTheory.bochnerFourierInv_apply]
  simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
    smul_eq_mul, Complex.real_smul]
  have hind :
      (∫ ξ : ℝ,
        Complex.exp (((u * ξ : ℝ) : ℂ) * Complex.I) *
          (Set.Icc s t).indicator (MeasureTheory.bochnerFourier x) ξ) =
        ∫ ξ in Set.Icc s t,
          Complex.exp (((u * ξ : ℝ) : ℂ) * Complex.I) * MeasureTheory.bochnerFourier x ξ := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1; funext ξ; by_cases hmem : ξ ∈ Set.Icc s t <;> simp [hmem]
  rw [hind]
  have hrpow :
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos]
    norm_num [Real.rpow_neg_one]
  have hinner :
      (∫ ξ in Set.Icc s t,
        Complex.exp (((u * ξ : ℝ) : ℂ) * Complex.I) * MeasureTheory.bochnerFourier x ξ) =
        (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ ξ in Set.Icc s t,
            ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * ((u - z : ℝ) : ℂ)) * x z := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext ξ
    rw [MeasureTheory.bochnerFourier_apply]
    simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, Complex.real_smul]
    rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, ← MeasureTheory.integral_const_mul]
    congr 1; congr 1; funext z
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hinner, ← mul_assoc, hrpow]
  congr 1
  have hprod_int :
      MeasureTheory.Integrable
        (Function.uncurry
          (fun ξ z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * ((u - z : ℝ) : ℂ)) * x z))
        ((volume.restrict (Set.Icc s t)).prod volume) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc s t)) := ⟨by simp [Real.volume_Icc]⟩
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (p.1 : ℂ) * ((u - p.2 : ℝ) : ℂ))) := by fun_prop
    have haesm :
        AEStronglyMeasurable
          (Function.uncurry
            (fun ξ z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * ((u - z : ℝ) : ℂ)) * x z))
          ((volume.restrict (Set.Icc s t)).prod volume) :=
      hcont.aestronglyMeasurable.mul hx1.aestronglyMeasurable.comp_snd
    rw [MeasureTheory.integrable_prod_iff haesm]
    have hnorm_pt : ∀ ξ z : ℝ,
        ‖Complex.exp (Complex.I * (ξ : ℂ) * ((u - z : ℝ) : ℂ)) * x z‖ = ‖x z‖ := fun ξ z ↦ by
      have hexp :
          Complex.I * (ξ : ℂ) * ((u - z : ℝ) : ℂ) = (((ξ * (u - z) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine ⟨Filter.Eventually.of_forall fun ξ ↦ ?_, ?_⟩
    · refine hx1.norm.mono'
        ((hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
          hx1.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      change ‖Complex.exp (Complex.I * (ξ : ℂ) * ((u - z : ℝ) : ℂ)) * x z‖ ≤ ‖x z‖
      exact (hnorm_pt ξ z).le
    · have hconst :
          (fun ξ : ℝ ↦
            ∫ z : ℝ,
              ‖Function.uncurry
                (fun ξ z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * ((u - z : ℝ) : ℂ)) * x z)
                (ξ, z)‖) =
            fun _ : ℝ ↦ ∫ z : ℝ, ‖x z‖ := by
        funext ξ; congr 1; funext z
        exact hnorm_pt ξ z
      rw [hconst]
      exact integrable_const _
  rw [MeasureTheory.integral_integral_swap hprod_int]
  congr 1; funext z
  rw [MeasureTheory.integral_mul_const, setIntegral_Icc_exp_mul_sub hst u z]

end RealLineL2

/-! ### 3. Bohr Almost Periodic Functions `Π` and Besicovitch Completion `Π̃` -/

section BohrBesicovitch

/-- The unit-modulus exponential character `t ↦ exp (i λ t)` as a bounded continuous function
on `ℝ`. -/
noncomputable def bohrChar (lam : ℝ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
    (by fun_prop) 1
    (fun t ↦ by
      have hexp : Complex.I * (lam : ℂ) * (t : ℂ) = (((lam * t : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I])

/-- Definitional unfolding of `bohrChar`. -/
theorem bohrChar_def (lam : ℝ) :
    bohrChar lam =
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
        (by fun_prop) 1
        (fun t ↦ by
          have hexp : Complex.I * (lam : ℂ) * (t : ℂ) = (((lam * t : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [hexp, Complex.norm_exp_ofReal_mul_I]) := by rfl

/-- Pointwise evaluation of `bohrChar`. -/
@[simp]
theorem bohrChar_apply (lam t : ℝ) :
    bohrChar lam t = Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) := by rfl

/-- `bohrChar 0` is the constant function `1`. -/
@[simp]
theorem bohrChar_zero : bohrChar 0 = 1 := by ext t; simp

/-- Multiplication law for exponential characters `bohrChar`. -/
theorem bohrChar_add (lam μ : ℝ) : bohrChar (lam + μ) = bohrChar lam * bohrChar μ := by
  ext t
  simp only [FunLike.coe_mul, Pi.mul_apply, bohrChar_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Complex conjugation negates the frequency of `bohrChar`. -/
theorem bohrChar_neg (lam : ℝ) : bohrChar (-lam) = star (bohrChar lam) := by
  ext t
  simp only [BoundedContinuousFunction.star_apply, RCLike.star_def, bohrChar_apply,
    ← Complex.exp_conj]
  congr 1; simp

/-- Every exponential character `bohrChar lam` has supremum norm `1`. -/
@[simp]
theorem norm_bohrChar (lam : ℝ) : ‖bohrChar lam‖ = 1 := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ ?_) ?_
  · have hexp : Complex.I * (lam : ℂ) * (t : ℂ) = (((lam * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [bohrChar_apply, hexp, Complex.norm_exp_ofReal_mul_I]
  · calc (1 : ℝ) = ‖bohrChar lam 0‖ := by simp
      _ ≤ ‖bohrChar lam‖ := BoundedContinuousFunction.norm_coe_le_norm (bohrChar lam) 0

/-- The `ℂ`-linear subspace of generalized trigonometric polynomials on `ℝ`. -/
noncomputable def bohrTrigPoly : Submodule ℂ (BoundedContinuousFunction ℝ ℂ) :=
  Submodule.span ℂ (Set.range bohrChar)

/-- Definitional unfolding of `bohrTrigPoly`. -/
theorem bohrTrigPoly_def : bohrTrigPoly = Submodule.span ℂ (Set.range bohrChar) := by rfl

/-- The `ℂ`-linear subspace `Π` of Bohr almost periodic functions on `ℝ`, defined as the uniform
closure of `bohrTrigPoly` in `BoundedContinuousFunction ℝ ℂ`. -/
noncomputable def BohrAlmostPeriodic : Submodule ℂ (BoundedContinuousFunction ℝ ℂ) :=
  bohrTrigPoly.topologicalClosure

/-- Definitional unfolding of `BohrAlmostPeriodic`. -/
theorem bohrAlmostPeriodic_def : BohrAlmostPeriodic = bohrTrigPoly.topologicalClosure := by rfl

/-- Every exponential character `bohrChar lam` belongs to `BohrAlmostPeriodic`. -/
theorem mem_bohrAlmostPeriodic_bohrChar (lam : ℝ) : bohrChar lam ∈ BohrAlmostPeriodic :=
  Submodule.le_topologicalClosure bohrTrigPoly (Submodule.subset_span ⟨lam, rfl⟩)

/-- The Bohr mean value `M[f] = lim_{T → ∞} (2T)⁻¹ ∫_{-T}^T f(t) dt`. -/
noncomputable def bohrMean (f : ℝ → ℂ) : ℂ :=
  limUnder Filter.atTop (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f t)

/-- Definitional unfolding of `bohrMean`. -/
theorem bohrMean_def (f : ℝ → ℂ) :
    bohrMean f = limUnder Filter.atTop (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f t) := by
  rfl

/-- Convergence of the symmetric averages of `bohrChar lam` to `1` (if `lam = 0`) or `0`
(if `lam ≠ 0`). -/
theorem hasBohrMean_bohrChar (lam : ℝ) :
    Filter.Tendsto
      (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, (bohrChar lam : ℝ → ℂ) t)
      Filter.atTop (nhds (if lam = 0 then (1 : ℂ) else 0)) := by
  split_ifs with hlam
  · subst hlam
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have h2T : ((2 * T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [bohrChar_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add]
    have hsum : ((T + T : ℝ) : ℂ) = ((2 * T : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.real_smul, mul_one, hsum, inv_mul_cancel₀ h2T]
  · have hc : Complex.I * (lam : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam)
    have hbound :
        ∀ᶠ T : ℝ in Filter.atTop,
          ‖((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, (bohrChar lam : ℝ → ℂ) t‖ ≤
            (|lam| * T)⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      have hint :
          ∫ t in (-T)..T, (bohrChar lam : ℝ → ℂ) t =
            (Complex.exp ((Complex.I * (lam : ℂ)) * (T : ℂ)) -
              Complex.exp ((Complex.I * (lam : ℂ)) * ((-T : ℝ) : ℂ))) /
              (Complex.I * (lam : ℂ)) := integral_exp_mul_complex hc
      rw [hint, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp_norm : ∀ s : ℝ, ‖Complex.exp ((Complex.I * (lam : ℂ)) * (s : ℂ))‖ = 1 := fun s ↦ by
        have hexp : (Complex.I * (lam : ℂ)) * (s : ℂ) = (((lam * s : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hexp, Complex.norm_exp_ofReal_mul_I]
      have hnum :
          ‖Complex.exp ((Complex.I * (lam : ℂ)) * (T : ℂ)) -
              Complex.exp ((Complex.I * (lam : ℂ)) * ((-T : ℝ) : ℂ))‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [hexp_norm T, hexp_norm (-T)]; norm_num)
      have hpos_lam : 0 < |lam| := abs_pos.mpr hlam
      calc (2 * T)⁻¹ * (‖Complex.exp ((Complex.I * (lam : ℂ)) * (T : ℂ)) -
              Complex.exp ((Complex.I * (lam : ℂ)) * ((-T : ℝ) : ℂ))‖ / |lam|)
          ≤ (2 * T)⁻¹ * (2 / |lam|) := by gcongr
        _ = (|lam| * T)⁻¹ := by field_simp [hpos_lam.ne', hT.ne']
    exact squeeze_zero_norm' hbound
      (tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (abs_pos.mpr hlam) tendsto_id))

/-- Bohr mean of an exponential character `bohrChar lam`. -/
@[simp]
theorem bohrMean_bohrChar (lam : ℝ) :
    bohrMean (bohrChar lam) = if lam = 0 then (1 : ℂ) else 0 :=
  (hasBohrMean_bohrChar lam).limUnder_eq

/-- Isometric pullback `C(BohrReal, ℂ) →ₗᵢ[ℂ] BoundedContinuousFunction ℝ ℂ` along
`BohrReal.realToBohr`. -/
private noncomputable def bohrPullback : C(BohrReal, ℂ) →ₗᵢ[ℂ] BoundedContinuousFunction ℝ ℂ where
  toLinearMap :=
    { toFun := fun g ↦
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun t : ℝ ↦ g (BohrReal.realToBohr t))
          (g.continuous.comp BohrReal.continuous_realToBohr) ‖g‖
          (fun t ↦ ContinuousMap.norm_coe_le_norm g (BohrReal.realToBohr t))
      map_add' := fun _ _ ↦ by ext t; rfl
      map_smul' := fun _ _ ↦ by ext t; rfl }
  norm_map' := fun g ↦ by
    let fg : BoundedContinuousFunction ℝ ℂ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : ℝ ↦ g (BohrReal.realToBohr t))
        (g.continuous.comp BohrReal.continuous_realToBohr) ‖g‖
        (fun t ↦ ContinuousMap.norm_coe_le_norm g (BohrReal.realToBohr t))
    change ‖fg‖ = ‖g‖
    refine le_antisymm
      ((BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr
        (fun t ↦ ContinuousMap.norm_coe_le_norm g (BohrReal.realToBohr t))) ?_
    rw [BohrReal.norm_eq_iSup_realToBohr g]
    exact ciSup_le fun t ↦ BoundedContinuousFunction.norm_coe_le_norm fg t

private theorem bohrPullback_apply (g : C(BohrReal, ℂ)) (t : ℝ) :
    bohrPullback g t = g (BohrReal.realToBohr t) := rfl

private theorem bohrPullback_evalChar (r : ℝ) :
    bohrPullback (PontryaginDual.toContinuousMapℂ (BohrReal.bohrEvalChar r)) =
      bohrChar (2 * Real.pi * r) := by
  ext t
  rw [bohrPullback_apply, PontryaginDual.toContinuousMapℂ_apply, BohrReal.bohrEvalChar_apply,
    BohrReal.realToBohr_apply, Real.fourierChar_apply, bohrChar_apply]
  congr 1; push_cast; ring

private theorem range_bohrPullback_eq_bohrAlmostPeriodic :
    LinearMap.range bohrPullback.toLinearMap = BohrAlmostPeriodic := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    have hg_mem :
        g ∈ ((PontryaginDual.charSpan BohrReal.bohrEvalCharHom.range).topologicalClosure :
          Set C(BohrReal, ℂ)) := by
      rw [BohrReal.charSpan_bohrEvalChar_topologicalClosure_eq_top]; trivial
    have himg :
        bohrPullback '' (PontryaginDual.charSpan BohrReal.bohrEvalCharHom.range :
          Set C(BohrReal, ℂ)) ⊆ (bohrTrigPoly : Set (BoundedContinuousFunction ℝ ℂ)) := by
      rintro _ ⟨h, hh, rfl⟩
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hh
      rintro _ ⟨⟨γ, r, hr⟩, rfl⟩
      change bohrPullback (PontryaginDual.toContinuousMapℂ γ) ∈ bohrTrigPoly
      rw [← hr, BohrReal.bohrEvalCharHom_apply, bohrPullback_evalChar]
      exact Submodule.subset_span ⟨2 * Real.pi * r.toAdd, rfl⟩
    exact (closure_mono himg)
      (image_closure_subset_closure_image bohrPullback.continuous ⟨g, hg_mem, rfl⟩)
  · have hclosed : IsClosed (LinearMap.range bohrPullback.toLinearMap :
        Set (BoundedContinuousFunction ℝ ℂ)) :=
      bohrPullback.isometry.isClosedEmbedding.isClosed_range
    refine Submodule.topologicalClosure_minimal bohrTrigPoly ?_ hclosed
    rw [bohrTrigPoly_def, Submodule.span_le]
    rintro _ ⟨lam, rfl⟩
    refine ⟨PontryaginDual.toContinuousMapℂ (BohrReal.bohrEvalChar (lam / (2 * Real.pi))), ?_⟩
    change bohrPullback _ = bohrChar lam
    rw [bohrPullback_evalChar]
    congr 1; field_simp [Real.two_pi_pos.ne']

/-- Isometric linear equivalence `BohrAlmostPeriodic ≃ₗᵢ[ℂ] C(BohrReal, ℂ)` extending every Bohr
almost periodic function continuously to the Bohr compactification `BohrReal`. -/
noncomputable def bohrCompactifyEquiv : BohrAlmostPeriodic ≃ₗᵢ[ℂ] C(BohrReal, ℂ) :=
  (LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        bohrPullback.toLinearMap.codRestrict BohrAlmostPeriodic fun g ↦ by
          rw [← range_bohrPullback_eq_bohrAlmostPeriodic]; exact ⟨g, rfl⟩
      norm_map' := fun g ↦ bohrPullback.norm_map g }
    (fun f ↦ by
      have hf : f.1 ∈ LinearMap.range bohrPullback.toLinearMap := by
        rw [range_bohrPullback_eq_bohrAlmostPeriodic]; exact f.2
      obtain ⟨g, hg⟩ := hf
      exact ⟨g, Subtype.ext hg⟩)).symm

/-- Isometric extension `bohrCompactify : BohrAlmostPeriodic →ₗᵢ[ℂ] C(BohrReal, ℂ)` of Bohr almost
periodic functions to continuous functions on the Bohr compactification `BohrReal`. -/
noncomputable def bohrCompactify : BohrAlmostPeriodic →ₗᵢ[ℂ] C(BohrReal, ℂ) :=
  bohrCompactifyEquiv.toLinearIsometry

/-- Definitional unfolding of `bohrCompactify`. -/
theorem bohrCompactify_def : bohrCompactify = bohrCompactifyEquiv.toLinearIsometry := by rfl

/-- `bohrCompactify f` extends `f` along the canonical embedding
`BohrReal.realToBohr : ℝ → BohrReal`. -/
@[simp]
theorem bohrCompactify_apply_realToBohr (f : BohrAlmostPeriodic) (t : ℝ) :
    bohrCompactify f (BohrReal.realToBohr t) = f.1 t := by
  have h : bohrPullback (bohrCompactify f) = f.1 :=
    congrArg Subtype.val (bohrCompactifyEquiv.symm_apply_apply f)
  rw [← bohrPullback_apply, h]

/-- `bohrCompactify` identifies `bohrChar lam` with the evaluation character at `lam / (2π)`. -/
theorem bohrCompactify_bohrChar (lam : ℝ) :
    bohrCompactify ⟨bohrChar lam, mem_bohrAlmostPeriodic_bohrChar lam⟩ =
      PontryaginDual.toContinuousMapℂ (BohrReal.bohrEvalChar (lam / (2 * Real.pi))) := by
  refine ContinuousMap.ext fun χ ↦ congrFun ?_ χ
  refine BohrReal.denseRange_realToBohr.equalizer (ContinuousMap.continuous _)
    (ContinuousMap.continuous _) (funext fun t ↦ ?_)
  simp only [Function.comp_apply, bohrCompactify_apply_realToBohr,
    PontryaginDual.toContinuousMapℂ_apply, BohrReal.bohrEvalChar_apply,
    BohrReal.realToBohr_apply, Real.fourierChar_apply, bohrChar_apply]
  congr 1
  have hcancel : 2 * Real.pi * (t * (lam / (2 * Real.pi))) = lam * t := by
    field_simp [Real.two_pi_pos.ne']
  rw [hcancel]; push_cast; ring

/-- `BohrAlmostPeriodic` is closed under pointwise multiplication. -/
theorem mul_mem_bohrAlmostPeriodic {f g : BoundedContinuousFunction ℝ ℂ}
    (hf : f ∈ BohrAlmostPeriodic) (hg : g ∈ BohrAlmostPeriodic) :
    f * g ∈ BohrAlmostPeriodic := by
  rw [← range_bohrPullback_eq_bohrAlmostPeriodic]
  refine ⟨bohrCompactify ⟨f, hf⟩ * bohrCompactify ⟨g, hg⟩, ?_⟩
  ext t
  change bohrCompactify ⟨f, hf⟩ (BohrReal.realToBohr t) *
      bohrCompactify ⟨g, hg⟩ (BohrReal.realToBohr t) = f t * g t
  rw [bohrCompactify_apply_realToBohr, bohrCompactify_apply_realToBohr]

/-- `BohrAlmostPeriodic` is closed under pointwise complex conjugation. -/
theorem star_mem_bohrAlmostPeriodic {f : BoundedContinuousFunction ℝ ℂ}
    (hf : f ∈ BohrAlmostPeriodic) : star f ∈ BohrAlmostPeriodic := by
  rw [← range_bohrPullback_eq_bohrAlmostPeriodic]
  refine ⟨star (bohrCompactify ⟨f, hf⟩), ?_⟩
  ext t
  change star (bohrCompactify ⟨f, hf⟩ (BohrReal.realToBohr t)) = star (f t)
  rw [bohrCompactify_apply_realToBohr]

/-- `bohrCompactify` preserves pointwise multiplication. -/
theorem bohrCompactify_mul (f g : BohrAlmostPeriodic) :
    bohrCompactify ⟨f.1 * g.1, mul_mem_bohrAlmostPeriodic f.2 g.2⟩ =
      bohrCompactify f * bohrCompactify g :=
  ContinuousMap.ext fun χ ↦ congrFun
    (BohrReal.denseRange_realToBohr.equalizer (ContinuousMap.continuous _)
      (ContinuousMap.continuous _) (funext fun t ↦ by
        simp [Function.comp_apply, bohrCompactify_apply_realToBohr])) χ

/-- `bohrCompactify` preserves pointwise complex conjugation. -/
theorem bohrCompactify_star (f : BohrAlmostPeriodic) :
    bohrCompactify ⟨star f.1, star_mem_bohrAlmostPeriodic f.2⟩ = star (bohrCompactify f) :=
  ContinuousMap.ext fun χ ↦ congrFun
    (BohrReal.denseRange_realToBohr.equalizer (ContinuousMap.continuous _)
      (ContinuousMap.continuous _) (funext fun t ↦ by
        simp [Function.comp_apply, bohrCompactify_apply_realToBohr])) χ

/-- Bound on symmetric interval averages of a bounded continuous function. -/
private theorem norm_bohrAvg_le (f : BoundedContinuousFunction ℝ ℂ) {T : ℝ} (hT : 0 < T) :
    ‖((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f t‖ ≤ ‖f‖ := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint : ‖∫ t in (-T)..T, f t‖ ≤ ‖f‖ * |T - (-T)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
      BoundedContinuousFunction.norm_coe_le_norm f t
  have hlen : |T - (-T)| = 2 * T := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
  rw [hlen] at hint
  calc (2 * T)⁻¹ * ‖∫ t in (-T)..T, f t‖
      ≤ (2 * T)⁻¹ * (‖f‖ * (2 * T)) := by gcongr
    _ = ‖f‖ := by field_simp [hT.ne']

private theorem integrable_bohrCompactify (f : BohrAlmostPeriodic) :
    Integrable (fun χ : BohrReal ↦ bohrCompactify f χ) (TauCeti.haarProb BohrReal) :=
  (ContinuousMap.continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Symmetric averages of any `f ∈ BohrAlmostPeriodic` converge to the normalized Haar integral of
`bohrCompactify f` over `BohrReal`. -/
private theorem tendsto_bohrAvg_haarIntegral (f : BohrAlmostPeriodic) :
    Filter.Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f.1 t) Filter.atTop
      (nhds (∫ χ : BohrReal, bohrCompactify f χ ∂(TauCeti.haarProb BohrReal))) := by
  classical
  have htrig :
      ∀ p : BoundedContinuousFunction ℝ ℂ, (hp : p ∈ bohrTrigPoly) →
        Filter.Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, p t) Filter.atTop
          (nhds (∫ χ : BohrReal,
            bohrCompactify ⟨p, Submodule.le_topologicalClosure bohrTrigPoly hp⟩ χ
              ∂(TauCeti.haarProb BohrReal))) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨lam, rfl⟩ := hx
      have hhaar :
          ∫ χ : BohrReal,
            bohrCompactify ⟨bohrChar lam, mem_bohrAlmostPeriodic_bohrChar lam⟩ χ
              ∂(TauCeti.haarProb BohrReal) =
            if lam = 0 then (1 : ℂ) else 0 := by
        rw [bohrCompactify_bohrChar]
        simp_rw [PontryaginDual.toContinuousMapℂ_apply]
        rw [PontryaginDual.integral_haarProb_eq_ite]
        have hiff : BohrReal.bohrEvalChar (lam / (2 * Real.pi)) = 1 ↔ lam = 0 := by
          rw [← BohrReal.bohrEvalChar_zero, BohrReal.bohrEvalChar_injective.eq_iff,
            div_eq_zero_iff]
          exact ⟨fun h ↦ h.resolve_right Real.two_pi_pos.ne', Or.inl⟩
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rfl
      rw [hhaar]; exact hasBohrMean_bohrChar lam
    | zero =>
      simp only [FunLike.coe_zero, Pi.zero_apply, intervalIntegral.integral_zero, mul_zero]
      have hzero :
          (⟨0, Submodule.le_topologicalClosure bohrTrigPoly (Submodule.zero_mem _)⟩ :
            BohrAlmostPeriodic) = 0 := rfl
      rw [hzero, map_zero]; simp
    | add p₁ p₂ hp₁ hp₂ ih₁ ih₂ =>
      let q₁ : BohrAlmostPeriodic := ⟨p₁, Submodule.le_topologicalClosure bohrTrigPoly hp₁⟩
      let q₂ : BohrAlmostPeriodic := ⟨p₂, Submodule.le_topologicalClosure bohrTrigPoly hp₂⟩
      have hsub : (⟨p₁ + p₂, Submodule.le_topologicalClosure bohrTrigPoly
          (Submodule.add_mem _ hp₁ hp₂)⟩ : BohrAlmostPeriodic) = q₁ + q₂ := rfl
      rw [hsub, map_add]
      have hsum := ih₁.add ih₂
      rw [← MeasureTheory.integral_add (integrable_bohrCompactify q₁)
        (integrable_bohrCompactify q₂)] at hsum
      refine hsum.congr' (Filter.Eventually.of_forall fun T ↦ ?_)
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [intervalIntegral.integral_add
        (p₁.continuous.intervalIntegrable _ _) (p₂.continuous.intervalIntegrable _ _), mul_add]
    | smul c p₁ hp₁ ih₁ =>
      have hsub :
          (⟨c • p₁, Submodule.le_topologicalClosure bohrTrigPoly
            (Submodule.smul_mem _ c hp₁)⟩ : BohrAlmostPeriodic) =
            c • ⟨p₁, Submodule.le_topologicalClosure bohrTrigPoly hp₁⟩ := rfl
      rw [hsub, map_smul]
      have hsm := ih₁.const_mul c
      rw [← MeasureTheory.integral_const_mul] at hsm
      refine hsm.congr' (Filter.Eventually.of_forall fun T ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp, hdist⟩ := (Metric.mem_closure_iff.mp f.2) (ε / 3) (by positivity)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp (htrig p hp)) (ε / 3) (by positivity)
  refine ⟨max 1 T₀, fun T hT ↦ ?_⟩
  have hT1 : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one ((le_max_left 1 T₀).trans hT)
  have hT_ge : T₀ ≤ T := (le_max_right 1 T₀).trans hT
  let pf : BohrAlmostPeriodic := ⟨p, Submodule.le_topologicalClosure bohrTrigPoly hp⟩
  let Af : ℂ := ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f.1 t
  let Ap : ℂ := ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, p t
  let If : ℂ := ∫ χ : BohrReal, bohrCompactify f χ ∂(TauCeti.haarProb BohrReal)
  let Ip : ℂ := ∫ χ : BohrReal, bohrCompactify pf χ ∂(TauCeti.haarProb BohrReal)
  have h1 : dist Af Ap ≤ dist f.1 p := by
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : Af - Ap = ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, (f.1 - p) t := by
      simp only [Af, Ap, FunLike.coe_sub, Pi.sub_apply]
      rw [intervalIntegral.integral_sub
        (f.1.continuous.intervalIntegrable _ _) (p.continuous.intervalIntegrable _ _), mul_sub]
    rw [hdiff]; exact norm_bohrAvg_le (f.1 - p) hT1
  have h2 : dist Ap Ip < ε / 3 := hT₀ T hT_ge
  have h3 : dist Ip If ≤ dist f.1 p := by
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : Ip - If =
        ∫ χ : BohrReal, (bohrCompactify pf χ - bohrCompactify f χ)
          ∂(TauCeti.haarProb BohrReal) :=
      (MeasureTheory.integral_sub (integrable_bohrCompactify pf)
        (integrable_bohrCompactify f)).symm
    rw [hdiff]
    have hnorm_sub : ‖bohrCompactify (pf - f)‖ = ‖f.1 - p‖ :=
      (bohrCompactify.norm_map (pf - f)).trans (norm_sub_rev p f.1)
    calc ‖∫ χ : BohrReal, (bohrCompactify pf χ - bohrCompactify f χ) ∂(TauCeti.haarProb BohrReal)‖
        ≤ ∫ χ : BohrReal, ‖bohrCompactify pf χ - bohrCompactify f χ‖
            ∂(TauCeti.haarProb BohrReal) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : BohrReal, ‖f.1 - p‖ ∂(TauCeti.haarProb BohrReal) := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun χ ↦ ?_)
          change ‖bohrCompactify pf χ - bohrCompactify f χ‖ ≤ ‖f.1 - p‖
          rw [← hnorm_sub]
          have hsub_val : bohrCompactify pf χ - bohrCompactify f χ =
              bohrCompactify (pf - f) χ := by rw [map_sub]; rfl
          rw [hsub_val]; exact ContinuousMap.norm_coe_le_norm (bohrCompactify (pf - f)) χ
      _ = ‖f.1 - p‖ := by simp
  calc dist Af If ≤ dist Af Ip + dist Ip If := dist_triangle Af Ip If
    _ ≤ (dist Af Ap + dist Ap Ip) + dist Ip If := by gcongr; exact dist_triangle Af Ap Ip
    _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
    _ = ε := by ring

/-- The Bohr mean of any `f ∈ BohrAlmostPeriodic` equals the normalized Haar integral of
`bohrCompactify f` over the Bohr compactification `BohrReal`. -/
theorem bohrMean_eq_haarIntegral (f : BohrAlmostPeriodic) :
    bohrMean f.1 = ∫ χ : BohrReal, bohrCompactify f χ ∂(TauCeti.haarProb BohrReal) :=
  (tendsto_bohrAvg_haarIntegral f).limUnder_eq

/-- Existence of the Bohr mean for every Bohr almost periodic function `f ∈ BohrAlmostPeriodic`. -/
theorem hasBohrMean_of_mem_bohrAlmostPeriodic {f : BoundedContinuousFunction ℝ ℂ}
    (hf : f ∈ BohrAlmostPeriodic) :
    Filter.Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f t) Filter.atTop
      (nhds (bohrMean f)) := by
  rw [bohrMean_eq_haarIntegral ⟨f, hf⟩]
  exact tendsto_bohrAvg_haarIntegral ⟨f, hf⟩

/-- The Bohr mean of the zero function vanishes. -/
@[simp]
theorem bohrMean_zero : bohrMean (0 : ℝ → ℂ) = 0 := by
  simpa using bohrMean_eq_haarIntegral (0 : BohrAlmostPeriodic)

/-- Additivity of the Bohr mean on `BohrAlmostPeriodic`. -/
theorem bohrMean_add {f g : BoundedContinuousFunction ℝ ℂ}
    (hf : f ∈ BohrAlmostPeriodic) (hg : g ∈ BohrAlmostPeriodic) :
    bohrMean (fun t ↦ f t + g t) = bohrMean f + bohrMean g := by
  have hfg : (fun t ↦ f t + g t) = (((⟨f, hf⟩ + ⟨g, hg⟩ : BohrAlmostPeriodic) :
      BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) := rfl
  rw [hfg, bohrMean_eq_haarIntegral (⟨f, hf⟩ + ⟨g, hg⟩),
    bohrMean_eq_haarIntegral ⟨f, hf⟩, bohrMean_eq_haarIntegral ⟨g, hg⟩, map_add]
  exact MeasureTheory.integral_add (integrable_bohrCompactify ⟨f, hf⟩)
    (integrable_bohrCompactify ⟨g, hg⟩)

/-- `ℂ`-homogeneity of the Bohr mean on `BohrAlmostPeriodic`. -/
theorem bohrMean_smul (c : ℂ) {f : BoundedContinuousFunction ℝ ℂ}
    (hf : f ∈ BohrAlmostPeriodic) :
    bohrMean (fun t ↦ c * f t) = c * bohrMean f := by
  have hcf : (fun t ↦ c * f t) = (((c • ⟨f, hf⟩ : BohrAlmostPeriodic) :
      BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) := rfl
  rw [hcf, bohrMean_eq_haarIntegral (c • ⟨f, hf⟩),
    bohrMean_eq_haarIntegral ⟨f, hf⟩, map_smul]
  exact MeasureTheory.integral_const_mul c _

/-- The Bohr mean is a contraction with respect to the supremum norm on `BohrAlmostPeriodic`. -/
theorem norm_bohrMean_le {f : BoundedContinuousFunction ℝ ℂ} (hf : f ∈ BohrAlmostPeriodic) :
    ‖bohrMean f‖ ≤ ‖f‖ := by
  rw [bohrMean_eq_haarIntegral ⟨f, hf⟩]
  calc ‖∫ χ : BohrReal, bohrCompactify ⟨f, hf⟩ χ ∂(TauCeti.haarProb BohrReal)‖
      ≤ ∫ χ : BohrReal, ‖bohrCompactify ⟨f, hf⟩ χ‖ ∂(TauCeti.haarProb BohrReal) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : BohrReal, ‖f‖ ∂(TauCeti.haarProb BohrReal) := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun χ ↦ ?_)
        have hle := ContinuousMap.norm_coe_le_norm (bohrCompactify ⟨f, hf⟩) χ
        rwa [bohrCompactify.norm_map] at hle
    _ = ‖f‖ := by simp

/-- Expresses `M[f̄ g]` as a Haar `L²` inner product on `BohrReal`. -/
private theorem bohrMean_star_mul_eq_haarIntegral (f g : BohrAlmostPeriodic) :
    bohrMean (fun t ↦ star (f.1 t) * g.1 t) =
      ∫ χ : BohrReal, star (bohrCompactify f χ) * bohrCompactify g χ
        ∂(TauCeti.haarProb BohrReal) := by
  have hmem := mul_mem_bohrAlmostPeriodic (star_mem_bohrAlmostPeriodic f.2) g.2
  have h := bohrMean_eq_haarIntegral ⟨star f.1 * g.1, hmem⟩
  rwa [bohrCompactify_mul ⟨star f.1, star_mem_bohrAlmostPeriodic f.2⟩ g, bohrCompactify_star] at h

/-- Pre-Hilbert space wrapper around `BohrAlmostPeriodic`, equipping `Π` with the `L²`-mean
inner product `⟪f, g⟫ = M[f̄ g]` and norm `‖f‖ = M[|f|²]^{1/2}` (distinct from the uniform
supremum norm on `BohrAlmostPeriodic`). -/
structure BohrPreHilbert where
  /-- The underlying Bohr almost periodic function. -/
  val : BohrAlmostPeriodic

/-- Extensionality for `BohrPreHilbert`. -/
@[ext]
theorem BohrPreHilbert.ext {x y : BohrPreHilbert} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance : AddCommGroup BohrPreHilbert where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := BohrPreHilbert.ext (add_assoc _ _ _)
  zero_add _ := BohrPreHilbert.ext (zero_add _)
  add_zero _ := BohrPreHilbert.ext (add_zero _)
  nsmul_zero _ := BohrPreHilbert.ext (zero_nsmul _)
  nsmul_succ _ _ := BohrPreHilbert.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := BohrPreHilbert.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := BohrPreHilbert.ext (zero_zsmul _)
  zsmul_succ' _ _ := BohrPreHilbert.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := BohrPreHilbert.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := BohrPreHilbert.ext (neg_add_cancel _)
  add_comm _ _ := BohrPreHilbert.ext (add_comm _ _)

noncomputable instance : Module ℂ BohrPreHilbert where
  smul c x := ⟨c • x.val⟩
  one_smul _ := BohrPreHilbert.ext (one_smul _ _)
  mul_smul _ _ _ := BohrPreHilbert.ext (mul_smul _ _ _)
  smul_zero _ := BohrPreHilbert.ext (smul_zero _)
  smul_add _ _ _ := BohrPreHilbert.ext (smul_add _ _ _)
  add_smul _ _ _ := BohrPreHilbert.ext (add_smul _ _ _)
  zero_smul _ := BohrPreHilbert.ext (zero_smul _ _)

@[simp] theorem BohrPreHilbert.val_zero : (0 : BohrPreHilbert).val = 0 := rfl
@[simp] theorem BohrPreHilbert.val_add (x y : BohrPreHilbert) : (x + y).val = x.val + y.val := rfl
@[simp] theorem BohrPreHilbert.val_sub (x y : BohrPreHilbert) : (x - y).val = x.val - y.val := rfl
@[simp] theorem BohrPreHilbert.val_neg (x : BohrPreHilbert) : (-x).val = -x.val := rfl
@[simp] theorem BohrPreHilbert.val_smul (c : ℂ) (x : BohrPreHilbert) :
    (c • x).val = c • x.val := rfl

private theorem star_mul_self_bohrCompactify (f : BohrAlmostPeriodic) :
    (fun χ : BohrReal ↦ star (bohrCompactify f χ) * bohrCompactify f χ) =
      fun χ : BohrReal ↦ ((‖bohrCompactify f χ‖ ^ 2 : ℝ) : ℂ) := by
  funext χ; rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Inner product core on `BohrPreHilbert` defined by `⟪x, y⟫ = M[x̄ y]`. -/
@[instance_reducible]
noncomputable def bohrPreHilbertCore : InnerProductSpace.Core ℂ BohrPreHilbert where
  inner x y := bohrMean (fun t ↦ star (x.val.1 t) * y.val.1 t)
  conj_inner_symm x y := by
    change conj (bohrMean (fun t ↦ star (y.val.1 t) * x.val.1 t)) =
      bohrMean (fun t ↦ star (x.val.1 t) * y.val.1 t)
    rw [bohrMean_star_mul_eq_haarIntegral, bohrMean_star_mul_eq_haarIntegral, ← integral_conj]
    congr 1; funext χ; simp [mul_comm]
  re_inner_nonneg x := by
    rw [bohrMean_star_mul_eq_haarIntegral, star_mul_self_bohrCompactify, integral_complex_ofReal,
      RCLike.re_eq_complex_re, Complex.ofReal_re]
    exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  definite x hx := by
    change bohrMean (fun t ↦ star (x.val.1 t) * x.val.1 t) = 0 at hx
    rw [bohrMean_star_mul_eq_haarIntegral, star_mul_self_bohrCompactify, integral_complex_ofReal,
      Complex.ofReal_eq_zero] at hx
    have hcont : Continuous (fun χ : BohrReal ↦ ‖bohrCompactify x.val χ‖ ^ 2) := by fun_prop
    have hint : Integrable (fun χ : BohrReal ↦ ‖bohrCompactify x.val χ‖ ^ 2)
        (TauCeti.haarProb BohrReal) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hx
    have hall := (hcont.ae_eq_iff_eq (μ := TauCeti.haarProb BohrReal) continuous_const).mp hae
    have hcomp_zero : bohrCompactify x.val = 0 :=
      ContinuousMap.ext fun χ ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hall χ))
    exact BohrPreHilbert.ext (bohrCompactify.injective (hcomp_zero.trans (map_zero _).symm))
  add_left x y z := by
    have hx := mul_mem_bohrAlmostPeriodic (star_mem_bohrAlmostPeriodic x.val.2) z.val.2
    have hy := mul_mem_bohrAlmostPeriodic (star_mem_bohrAlmostPeriodic y.val.2) z.val.2
    have hfn :
        (fun t ↦ star ((x + y).val.1 t) * z.val.1 t) =
          fun t ↦ (star x.val.1 * z.val.1) t + (star y.val.1 * z.val.1) t := by
      funext t; simp [add_mul]
    exact (congrArg bohrMean hfn).trans (bohrMean_add hx hy)
  smul_left x y c := by
    have hxy := mul_mem_bohrAlmostPeriodic (star_mem_bohrAlmostPeriodic x.val.2) y.val.2
    have hfn :
        (fun t ↦ star ((c • x).val.1 t) * y.val.1 t) =
          fun t ↦ conj c * (star x.val.1 * y.val.1) t := by
      funext t; simp [mul_assoc]
    exact (congrArg bohrMean hfn).trans (bohrMean_smul (conj c) hxy)

noncomputable instance : NormedAddCommGroup BohrPreHilbert :=
  bohrPreHilbertCore.toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℂ BohrPreHilbert :=
  InnerProductSpace.ofCore bohrPreHilbertCore.toCore

/-- Formula for the inner product on `BohrPreHilbert`. -/
@[simp]
theorem BohrPreHilbert.inner_eq (x y : BohrPreHilbert) :
    ⟪x, y⟫_ℂ = bohrMean (fun t ↦ star (x.val.1 t) * y.val.1 t) := by rfl

/-- The `L²`-mean norm on `BohrPreHilbert` is dominated by the uniform supremum norm. -/
theorem norm_bohrPreHilbert_le (x : BohrPreHilbert) : ‖x‖ ≤ ‖x.val.1‖ := by
  have hsq : ‖x‖ ^ 2 ≤ ‖x.val.1‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) x, BohrPreHilbert.inner_eq, bohrMean_star_mul_eq_haarIntegral,
      star_mul_self_bohrCompactify, integral_complex_ofReal, RCLike.re_eq_complex_re,
      Complex.ofReal_re]
    calc ∫ χ : BohrReal, ‖bohrCompactify x.val χ‖ ^ 2 ∂(TauCeti.haarProb BohrReal)
        ≤ ∫ _ : BohrReal, ‖x.val.1‖ ^ 2 ∂(TauCeti.haarProb BohrReal) := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun χ ↦ ?_)
          have hle := ContinuousMap.norm_coe_le_norm (bohrCompactify x.val) χ
          rw [bohrCompactify.norm_map] at hle
          exact sq_le_sq' (by linarith [norm_nonneg (bohrCompactify x.val χ), norm_nonneg x.val.1])
            hle
      _ = ‖x.val.1‖ ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg x) (norm_nonneg x.val.1)).mp hsq

/-- The Besicovitch completion `Π̃` of the pre-Hilbert space of Bohr almost periodic functions. -/
abbrev BesicovitchSpace := UniformSpace.Completion BohrPreHilbert

/-- The exponential character `e^{i λ t}` viewed as an element of `BesicovitchSpace`. -/
noncomputable def bohrBasisVec (lam : ℝ) : BesicovitchSpace :=
  ((⟨⟨bohrChar lam, mem_bohrAlmostPeriodic_bohrChar lam⟩⟩ : BohrPreHilbert) : BesicovitchSpace)

/-- Definitional unfolding of `bohrBasisVec`. -/
theorem bohrBasisVec_def (lam : ℝ) :
    bohrBasisVec lam =
      ((⟨⟨bohrChar lam, mem_bohrAlmostPeriodic_bohrChar lam⟩⟩ : BohrPreHilbert) :
        BesicovitchSpace) := by rfl

/-- Orthonormality of the exponential characters `{e^{i λ t}}_{λ ∈ ℝ}` in `BesicovitchSpace`. -/
theorem orthonormal_bohrBasisVec : Orthonormal ℂ bohrBasisVec := by
  rw [orthonormal_iff_ite]
  intro lam μ
  rw [bohrBasisVec_def, bohrBasisVec_def, UniformSpace.Completion.inner_coe,
    BohrPreHilbert.inner_eq]
  have hfn :
      (fun t : ℝ ↦ star (bohrChar lam t) * bohrChar μ t) = (bohrChar (μ - lam) : ℝ → ℂ) := by
    funext t; rw [sub_eq_add_neg, bohrChar_add, bohrChar_neg]; simp [mul_comm]
  rw [hfn, bohrMean_bohrChar]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (sub_eq_zero.mp h1).symm h2
  · exact absurd (sub_eq_zero.mpr h2.symm) h1
  · rfl

/-- Density of the `ℂ`-linear span of `{bohrBasisVec lam}` in `BesicovitchSpace`. -/
theorem span_bohrBasisVec_topologicalClosure_eq_top :
    (Submodule.span ℂ (Set.range bohrBasisVec)).topologicalClosure = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  refine UniformSpace.Completion.induction_on z (Submodule.isClosed_topologicalClosure _) fun x ↦ ?_
  change (x : BesicovitchSpace) ∈ closure (Submodule.span ℂ (Set.range bohrBasisVec) :
    Set BesicovitchSpace)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp, hdist⟩ := (Metric.mem_closure_iff.mp x.val.2) ε hε
  let px : BohrPreHilbert := ⟨⟨p, Submodule.le_topologicalClosure bohrTrigPoly hp⟩⟩
  have hpx_span : (px : BesicovitchSpace) ∈ Submodule.span ℂ (Set.range bohrBasisVec) := by
    have hrec :
        ∀ q : BoundedContinuousFunction ℝ ℂ, (hq : q ∈ bohrTrigPoly) →
          ((⟨⟨q, Submodule.le_topologicalClosure bohrTrigPoly hq⟩⟩ : BohrPreHilbert) :
            BesicovitchSpace) ∈ Submodule.span ℂ (Set.range bohrBasisVec) := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨lam, rfl⟩ := hmem; exact Submodule.subset_span ⟨lam, rfl⟩
      | zero =>
        change ((0 : BohrPreHilbert) : BesicovitchSpace) ∈ _
        rw [UniformSpace.Completion.coe_zero]; exact Submodule.zero_mem _
      | add q₁ q₂ hq₁ hq₂ ih₁ ih₂ =>
        have hadd :
            (⟨⟨q₁ + q₂, Submodule.le_topologicalClosure bohrTrigPoly
              (Submodule.add_mem _ hq₁ hq₂)⟩⟩ : BohrPreHilbert) =
              ⟨⟨q₁, Submodule.le_topologicalClosure bohrTrigPoly hq₁⟩⟩ +
              ⟨⟨q₂, Submodule.le_topologicalClosure bohrTrigPoly hq₂⟩⟩ := rfl
        rw [hadd, UniformSpace.Completion.coe_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c q₁ hq₁ ih₁ =>
        have hsmul :
            (⟨⟨c • q₁, Submodule.le_topologicalClosure bohrTrigPoly
              (Submodule.smul_mem _ c hq₁)⟩⟩ : BohrPreHilbert) =
              c • ⟨⟨q₁, Submodule.le_topologicalClosure bohrTrigPoly hq₁⟩⟩ := rfl
        rw [hsmul, UniformSpace.Completion.coe_smul]; exact Submodule.smul_mem _ c ih₁
    exact hrec p hp
  refine ⟨(px : BesicovitchSpace), hpx_span, ?_⟩
  rw [dist_eq_norm, ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
  calc ‖x - px‖ ≤ ‖(x - px).val.1‖ := norm_bohrPreHilbert_le (x - px)
    _ = dist x.val.1 p := by rw [dist_eq_norm]; rfl
    _ < ε := hdist

/-- The uncountable orthonormal Hilbert basis `{e^{i λ t}}_{λ ∈ ℝ}` of `BesicovitchSpace`. -/
noncomputable def bohrBasis : HilbertBasis ℝ ℂ BesicovitchSpace :=
  HilbertBasis.mk orthonormal_bohrBasisVec span_bohrBasisVec_topologicalClosure_eq_top.ge

/-- Definitional unfolding of `bohrBasis`. -/
theorem bohrBasis_def :
    bohrBasis =
      HilbertBasis.mk orthonormal_bohrBasisVec span_bohrBasisVec_topologicalClosure_eq_top.ge := by
  rfl

/-- Coercion of `bohrBasis` to a function `ℝ → BesicovitchSpace`. -/
@[simp]
theorem coe_bohrBasis : ⇑bohrBasis = bohrBasisVec :=
  HilbertBasis.coe_mk orthonormal_bohrBasisVec span_bohrBasisVec_topologicalClosure_eq_top.ge

/-- Value of `bohrBasis` at a frequency `lam : ℝ`. -/
@[simp]
theorem bohrBasis_apply (lam : ℝ) : bohrBasis lam = bohrBasisVec lam := by rw [coe_bohrBasis]

/-- Fourier–Bohr coefficient `a(x, λ) = ⟪e^{i λ ·}, x⟫` of `x ∈ BesicovitchSpace`. -/
noncomputable def bohrCoeff (x : BesicovitchSpace) (lam : ℝ) : ℂ := ⟪bohrBasis lam, x⟫_ℂ

/-- Definitional unfolding of `bohrCoeff`. -/
theorem bohrCoeff_def (x : BesicovitchSpace) (lam : ℝ) :
    bohrCoeff x lam = ⟪bohrBasis lam, x⟫_ℂ := by rfl

/-- On Bohr almost periodic elements `f : BohrPreHilbert`, `bohrCoeff` agrees with the classical
Bohr mean formula `a(f, λ) = M[f(t) e^{-i λ t}]`. -/
theorem bohrCoeff_coe (f : BohrPreHilbert) (lam : ℝ) :
    bohrCoeff (f : BesicovitchSpace) lam =
      bohrMean (fun t : ℝ ↦ f.val.1 t * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))) := by
  rw [bohrCoeff_def, bohrBasis_apply, bohrBasisVec_def, UniformSpace.Completion.inner_coe,
    BohrPreHilbert.inner_eq]
  congr 1; funext t
  rw [bohrChar_apply, RCLike.star_def, ← Complex.exp_conj, mul_comm]
  congr 2; simp

/-- The Fourier–Bohr spectrum `Sp(x) = {λ ∈ ℝ | a(x, λ) ≠ 0}` of `x ∈ BesicovitchSpace`. -/
def bohrSpectrum (x : BesicovitchSpace) : Set ℝ := {lam : ℝ | bohrCoeff x lam ≠ 0}

/-- Definitional unfolding of `bohrSpectrum`. -/
theorem bohrSpectrum_def (x : BesicovitchSpace) :
    bohrSpectrum x = {lam : ℝ | bohrCoeff x lam ≠ 0} := by rfl

/-- Membership characterization for `bohrSpectrum`. -/
@[simp]
theorem mem_bohrSpectrum_iff (x : BesicovitchSpace) (lam : ℝ) :
    lam ∈ bohrSpectrum x ↔ bohrCoeff x lam ≠ 0 := Iff.rfl

/-- The Fourier–Bohr spectrum `Sp(x)` of every element `x ∈ BesicovitchSpace` is countable. -/
theorem countable_bohrSpectrum (x : BesicovitchSpace) : (bohrSpectrum x).Countable := by
  have hsum : Summable (fun lam : ℝ ↦ ‖bohrCoeff x lam‖ ^ 2) := by
    simpa [bohrCoeff_def] using HilbertBasis.summable_norm_sq_inner bohrBasis x
  have hnn : Summable (fun lam : ℝ ↦ ‖bohrCoeff x lam‖₊ ^ 2) :=
    NNReal.summable_coe.mp (by simpa using hsum)
  have hsupp : Function.support (fun lam : ℝ ↦ ‖bohrCoeff x lam‖₊ ^ 2) = bohrSpectrum x := by
    ext lam; simp [Function.mem_support, mem_bohrSpectrum_iff]
  rw [← hsupp]; exact hnn.countable_support_nnreal

/-- Spectral resolution of the identity on `BesicovitchSpace`, projecting onto frequencies
`λ ∈ β`. -/
noncomputable def besicovitchPVM : TauCeti.ProjValMeasure ℝ BesicovitchSpace :=
  TauCeti.ProjValMeasure.eigenbasisPVM bohrBasis id

/-- Definitional unfolding of `besicovitchPVM`. -/
theorem besicovitchPVM_def :
    besicovitchPVM = TauCeti.ProjValMeasure.eigenbasisPVM bohrBasis id := by rfl

/-- Action of `besicovitchPVM.proj β hβ` on Fourier–Bohr coefficients. -/
theorem besicovitchPVM_proj_bohrCoeff (β : Set ℝ) (hβ : MeasurableSet β)
    (x : BesicovitchSpace) (lam : ℝ) :
    bohrCoeff (besicovitchPVM.proj β hβ x) lam =
      by classical exact if lam ∈ β then bohrCoeff x lam else 0 := by
  classical
  rw [bohrCoeff_def, besicovitchPVM_def,
    TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj, id_eq]
  split_ifs
  · exact (bohrCoeff_def x lam).symm
  · rfl

/-- Unconditional Fourier–Bohr expansion of the spectral projection `besicovitchPVM.proj β hβ x`. -/
theorem hasSum_besicovitchPVM_proj (β : Set ℝ) (hβ : MeasurableSet β) (x : BesicovitchSpace) :
    HasSum
      (fun lam : ℝ ↦ by
        classical
        exact if lam ∈ β then bohrCoeff x lam • bohrBasis lam else 0)
      (besicovitchPVM.proj β hβ x) := by
  classical
  refine (bohrBasis.hasSum_repr (besicovitchPVM.proj β hβ x)).congr_fun fun lam ↦ ?_
  rw [bohrBasis.repr_apply_apply, ← bohrCoeff_def, besicovitchPVM_proj_bohrCoeff]
  split_ifs <;> simp

/-- Range characterization of `besicovitchPVM.proj β hβ`: an element `x ∈ BesicovitchSpace` lies
in the range if and only if its Fourier–Bohr spectrum is contained in `β`. -/
theorem mem_range_besicovitchPVM_proj_iff (β : Set ℝ) (hβ : MeasurableSet β)
    (x : BesicovitchSpace) :
    x ∈ (besicovitchPVM.proj β hβ).range ↔ bohrSpectrum x ⊆ β := by
  classical
  have hrange : x ∈ (besicovitchPVM.proj β hβ).range ↔ besicovitchPVM.proj β hβ x = x :=
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ besicovitchPVM.proj_apply_proj β hβ y, fun hx ↦ ⟨x, hx⟩⟩
  rw [hrange, ← bohrBasis.repr.injective.eq_iff, lp.ext_iff, funext_iff]
  constructor
  · intro h lam hlam
    have hlam' := h lam
    change bohrBasis.repr (besicovitchPVM.proj β hβ x) lam = bohrBasis.repr x lam at hlam'
    rw [bohrBasis.repr_apply_apply, bohrBasis.repr_apply_apply, ← bohrCoeff_def, ← bohrCoeff_def,
      besicovitchPVM_proj_bohrCoeff] at hlam'
    by_contra hnot
    rw [ite_eq_right_iff.mpr (fun hmem ↦ (hnot hmem).elim)] at hlam'
    exact hlam hlam'.symm
  · intro h lam
    change bohrBasis.repr (besicovitchPVM.proj β hβ x) lam = bohrBasis.repr x lam
    rw [bohrBasis.repr_apply_apply, bohrBasis.repr_apply_apply, ← bohrCoeff_def, ← bohrCoeff_def,
      besicovitchPVM_proj_bohrCoeff]
    split_ifs with hmem
    · rfl
    · by_contra hne; exact hmem (h (Ne.symm hne))

/-- Parseval identity for the spectral tail projection `besicovitchPVM.proj (-σ, σ)ᶜ`. -/
theorem besicovitchPVM_proj_compl_norm_sq (σ : ℝ) (x : BesicovitchSpace) :
    ‖besicovitchPVM.proj (Set.Ioo (-σ) σ)ᶜ measurableSet_Ioo.compl x‖ ^ 2 =
      ∑' lam : ℝ, if σ ≤ |lam| then ‖bohrCoeff x lam‖ ^ 2 else 0 := by
  classical
  rw [← HilbertBasis.tsum_norm_sq_inner bohrBasis]
  refine tsum_congr fun lam ↦ ?_
  rw [← bohrCoeff_def, besicovitchPVM_proj_bohrCoeff]
  have hmem : (lam ∈ (Set.Ioo (-σ) σ)ᶜ) ↔ σ ≤ |lam| := by
    rw [Set.mem_compl_iff, Set.mem_Ioo, ← abs_lt, not_lt]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hmem.mp h1) h2
  · exact absurd (hmem.mpr h2) h1
  · simp

/-- Full-support property: `besicovitchPVM` assigns a nonzero projection to every nondegenerate
closed interval `[t, t + ε]` with `ε > 0`. -/
theorem besicovitchPVM_proj_Icc_ne_zero (t ε : ℝ) (hε : 0 < ε) :
    besicovitchPVM.proj (Set.Icc t (t + ε)) measurableSet_Icc ≠ 0 := by
  intro hzero
  have happ : besicovitchPVM.proj (Set.Icc t (t + ε)) measurableSet_Icc (bohrBasis t) =
      bohrBasis t := by
    rw [besicovitchPVM_def, TauCeti.ProjValMeasure.eigenbasisPVM_proj_basis]
    have ht : t ∈ Set.Icc t (t + ε) := ⟨le_rfl, by linarith⟩
    simp [ht]
  rw [hzero, zero_apply] at happ
  have hnorm : ‖bohrBasis t‖ = 1 := bohrBasis.orthonormal.1 t
  rw [← happ, norm_zero] at hnorm
  exact zero_ne_one hnorm

end BohrBesicovitch

end Papers.arxiv_1703_04655
