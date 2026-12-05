module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Léka, "Rearrangements and
   Leibniz-type rules of mean oscillations", arXiv:1708.09263 (v1),
   https://arxiv.org/abs/1708.09263. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.RearrangementInvariant
public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.RearrangementInvariantProb
public import Papers.arxiv_1708_09263.DifferentialCalculus
import Mathlib.MeasureTheory.Function.Holder
import Papers.arxiv_1708_09263.RearrangementInequality

/-!
# Section 4: Leibniz-Type Rules for Mean Oscillations and Banach Function Spaces

This module formalizes the applications in Section 4 (`Theorem 4.1`, `Theorem 4.3(a)–(b)`, and
`Remark 4.5`) of Zoltán Léka, *Rearrangements and Leibniz-type rules of mean oscillations*
(`arXiv:1708.09263v1`), under standard Lean axioms:

1. **`L^r` Leibniz-type rule for mean oscillations (`Theorem 4.1`)**: over a probability space
   `(Ω, μ)`, for `f, g ∈ L^∞(Ω, μ)` and exponents `1 ≤ r, p₁, q₁, p₂, q₂ ≤ ∞` satisfying
   `r⁻¹ = p₁⁻¹ + q₁⁻¹ = p₂⁻¹ + q₂⁻¹`,
   `‖fg - (fg)_Ω‖_r ≤ ‖f‖_{p₁} ‖g - g_Ω‖_{q₁} + ‖g‖_{p₂} ‖f - f_Ω‖_{q₂}`
   (`eLpNorm_meanOsc_mul_le`, together with the `Lp ℝ ∞ μ` form `eLpNorm_meanOsc_lpTopMul_le`).
2. **Leibniz-type rules in rearrangement-invariant Banach function spaces (`Theorem 4.3`)**:
   over a probability space `(Ω, μ)` that is either atomless or purely atomic with equal-mass atoms
   (`IsAtomless μ ∨ IsEqualMassAtomic μ`), for any rearrangement-invariant Banach function space
   `X` with the isometric Fatou property:
   - Part (a) (`norm_meanOscInBFS_prodInBFS_le`): for bounded `f, g : X`,
     `‖fg - (fg)_Ω‖_X ≤ ‖f‖_∞ ‖g - g_Ω‖_X + ‖g‖_∞ ‖f - f_Ω‖_X`.
   - Part (b) (`integral_abs_meanOsc_mul_associate_le`, `eLpNorm_meanOsc_mul_associate_le`): for
     `f : X` and `g : AssociateSpace μ X`,
     `‖fg - (fg)_Ω‖_1 ≤ ‖f‖_X ‖g - g_Ω‖_{X'} + ‖g‖_{X'} ‖f - f_Ω‖_X`.
3. **`p`-convexification of rearrangement-invariant norms (`Remark 4.5`)**: power equimeasurability
   `decreasingRearrangement_ofReal_abs_rpow` and rearrangement invariance of the `p`-convexified
   functional `pConvexNorm μ X p f` (`pConvexNorm_eq_of_equimeasurableENorm`).

## Main declarations

* `Papers.arxiv_1708_09263.eLpNorm_meanOsc_mul_le`,
  `Papers.arxiv_1708_09263.eLpNorm_meanOsc_lpTopMul_le`: `L^r` Leibniz-type inequality for mean
  oscillations (`Theorem 4.1`).
* `Papers.arxiv_1708_09263.meanOscInBFS`, `Papers.arxiv_1708_09263.prodInBFS`,
  `Papers.arxiv_1708_09263.meanOscInAssociate`: mean oscillation and bounded pointwise product in
  a Banach function space and its Köthe associate space.
* `Papers.arxiv_1708_09263.norm_meanOscInBFS_prodInBFS_le`: bounded Leibniz-type inequality in
  rearrangement-invariant Banach function spaces (`Theorem 4.3(a)`).
* `Papers.arxiv_1708_09263.integral_abs_meanOsc_mul_associate_le`,
  `Papers.arxiv_1708_09263.eLpNorm_meanOsc_mul_associate_le`: duality Leibniz-type inequality
  pairing `X` and `AssociateSpace μ X` (`Theorem 4.3(b)`).
* `Papers.arxiv_1708_09263.decreasingRearrangement_ofReal_abs_rpow`,
  `Papers.arxiv_1708_09263.equimeasurableENorm_abs_rpow`,
  `Papers.arxiv_1708_09263.pConvexNorm`,
  `Papers.arxiv_1708_09263.pConvexNorm_eq_of_equimeasurableENorm`: `p`-convexification of
  rearrangement-invariant spaces (`Remark 4.5`).

## Source correspondence

Corresponds to Section 4 (`\section{Applications}`) of `main.tex` (`arXiv:1708.09263v1`):

* Theorem 4.1 (lines 412–438): `eLpNorm_meanOsc_mul_le`, `eLpNorm_meanOsc_lpTopMul_le`.
* Theorem 4.3(a) (lines 465–470, 475–490): `meanOscInBFS`, `prodInBFS`,
  `norm_meanOscInBFS_prodInBFS_le`.
* Theorem 4.3(b) (lines 471–473, 491): `meanOscInAssociate`,
  `integral_abs_meanOsc_mul_associate_le`, `eLpNorm_meanOsc_mul_associate_le`.
* Remark 4.5 (lines 500–504): `decreasingRearrangement_ofReal_abs_rpow`,
  `equimeasurableENorm_abs_rpow`, `absRpowAEEqFun`, `pConvexNorm`,
  `pConvexNorm_eq_of_equimeasurableENorm`.

## Formalization notes

None (the sign in the intermediate iterated-integral identity used in the proofs of Theorems 4.1
and 4.3 is recorded in `Papers/arxiv_1708_09263/DifferentialCalculus.lean`).
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_1708_09263

/-! ### 1. `L^r` Leibniz-type rule for mean oscillations (Theorem 4.1) -/

section LpLeibniz

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma eLpNorm_decreasingRearrangement_toReal {μ : Measure Ω} [IsFiniteMeasure μ]
    {u : Ω → ℝ} (hu : AEStronglyMeasurable u μ) (p : ℝ≥0∞) :
    eLpNorm (fun t ↦ (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u x|) t).toReal) p
      (volume.restrict (Ioi (0 : ℝ))) = eLpNorm u p μ := by
  let u' : Ω → ℝ := hu.mk u
  have hu'_meas : Measurable u' := hu.stronglyMeasurable_mk.measurable
  have hu_ae : (fun x ↦ ENNReal.ofReal |u x|) =ᵐ[μ] fun x ↦ ‖u' x‖ₑ :=
    hu.ae_eq_mk.mono fun x hx ↦ by
      change ENNReal.ofReal |u x| = ‖hu.mk u x‖ₑ
      rw [hx, Real.eNorm_eq_ofReal_abs]
  rw [μ.decreasingRearrangement_congr_ae hu_ae]
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖(μ.decreasingRearrangement (fun x ↦ ‖u' x‖ₑ) t).toReal‖ₑ =
        μ.decreasingRearrangement (fun x ↦ ‖u' x‖ₑ) t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have hlt : μ.decreasingRearrangement (fun x ↦ ‖u' x‖ₑ) t < ∞ :=
      μ.decreasingRearrangement_lt_top_of_pos hu'_meas.eNorm
        (fun x ↦ by simp [Real.eNorm_eq_ofReal_abs]) ht
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hlt.ne]
  calc eLpNorm (fun t ↦ (μ.decreasingRearrangement (fun x ↦ ‖u' x‖ₑ) t).toReal) p
        (volume.restrict (Ioi (0 : ℝ)))
      = eLpNorm (fun t ↦ ‖(μ.decreasingRearrangement (fun x ↦ ‖u' x‖ₑ) t).toReal‖ₑ) p
          (volume.restrict (Ioi (0 : ℝ))) :=
        (eLpNorm_eNorm _
          ((μ.measurable_decreasingRearrangement _).ennreal_toReal.aestronglyMeasurable)).symm
    _ = eLpNorm (μ.decreasingRearrangement (fun x ↦ ‖u' x‖ₑ)) p
          (volume.restrict (Ioi (0 : ℝ))) := eLpNorm_congr_ae hae
    _ = eLpNorm (fun x ↦ ‖u' x‖ₑ) p μ :=
        μ.eLpNorm_decreasingRearrangement hu'_meas.eNorm.aemeasurable p
    _ = eLpNorm u' p μ := eLpNorm_eNorm u' hu'_meas.aestronglyMeasurable
    _ = eLpNorm u p μ := eLpNorm_congr_ae hu.ae_eq_mk.symm

private lemma eLpNorm_mul_le_of_inv_add_inv {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    {p q r : ℝ≥0∞} (hpqr : r⁻¹ = p⁻¹ + q⁻¹) :
    eLpNorm (fun t ↦ f t * g t) r ν ≤ eLpNorm f p ν * eLpNorm g q ν := by
  let _ : ENNReal.HolderTriple p q r := ⟨hpqr.symm⟩
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  calc eLpNorm (fun t ↦ ContinuousLinearMap.mul ℝ ℝ (f t) (g t)) r ν
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm f p ν * eLpNorm g q ν :=
        eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℝ) hf hg
    _ ≤ 1 * eLpNorm f p ν * eLpNorm g q ν := by gcongr
    _ = eLpNorm f p ν * eLpNorm g q ν := by rw [one_mul]

private lemma integral_decreasingRearrangement_mul_three_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F G H : Ω → ℝ}
    (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ) (hH : Integrable H μ)
    {r p q r' : ℝ≥0∞} (hH_top : eLpNorm H r' μ ≠ ∞)
    (hrpq : r⁻¹ = p⁻¹ + q⁻¹) (hrr' : 1 = r⁻¹ + r'⁻¹) :
    (∫ t in Ioi (0 : ℝ),
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |F x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |G x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |H x|) t).toReal) ≤
      (eLpNorm F p μ).toReal * (eLpNorm G q μ).toReal * (eLpNorm H r' μ).toReal := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let fS : ℝ → ℝ := fun t ↦ (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |F x|) t).toReal
  let gS : ℝ → ℝ := fun t ↦ (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |G x|) t).toReal
  let hS : ℝ → ℝ := fun t ↦ (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |H x|) t).toReal
  have hfS_meas : Measurable fS := (μ.measurable_decreasingRearrangement _).ennreal_toReal
  have hgS_meas : Measurable gS := (μ.measurable_decreasingRearrangement _).ennreal_toReal
  have hhS_meas : Measurable hS := (μ.measurable_decreasingRearrangement _).ennreal_toReal
  have hint : Integrable (fun t ↦ fS t * gS t * hS t) ν :=
    integrable_decreasingRearrangement_mul_of_memLp_top hF hG hH
  have hnn : 0 ≤ᵐ[ν] fun t ↦ fS t * gS t * hS t :=
    Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  have h1 : (1 : ℝ≥0∞)⁻¹ = r⁻¹ + r'⁻¹ := by simpa using hrr'
  have heLp_triple : eLpNorm (fun t ↦ fS t * gS t * hS t) 1 ν ≤
      eLpNorm F p μ * eLpNorm G q μ * eLpNorm H r' μ := by
    calc eLpNorm (fun t ↦ (fS t * gS t) * hS t) 1 ν
        ≤ eLpNorm (fun t ↦ fS t * gS t) r ν * eLpNorm hS r' ν :=
          eLpNorm_mul_le_of_inv_add_inv (hfS_meas.mul hgS_meas).aestronglyMeasurable
            hhS_meas.aestronglyMeasurable h1
      _ ≤ (eLpNorm fS p ν * eLpNorm gS q ν) * eLpNorm hS r' ν :=
          mul_le_mul_of_nonneg_right
            (eLpNorm_mul_le_of_inv_add_inv hfS_meas.aestronglyMeasurable
              hgS_meas.aestronglyMeasurable hrpq)
            zero_le
      _ = eLpNorm F p μ * eLpNorm G q μ * eLpNorm H r' μ := by
          rw [eLpNorm_decreasingRearrangement_toReal hF.aestronglyMeasurable p,
            eLpNorm_decreasingRearrangement_toReal hG.aestronglyMeasurable q,
            eLpNorm_decreasingRearrangement_toReal hH.aestronglyMeasurable r']
  have h_eq_eLp : ENNReal.ofReal (∫ t, fS t * gS t * hS t ∂ν) =
      eLpNorm (fun t ↦ fS t * gS t * hS t) 1 ν := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn,
      eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg)]
  have h_ofReal : ENNReal.ofReal (∫ t, fS t * gS t * hS t ∂ν) ≤
      ENNReal.ofReal ((eLpNorm F p μ).toReal * (eLpNorm G q μ).toReal *
        (eLpNorm H r' μ).toReal) := by
    rw [h_eq_eLp, ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hF.mono_exponent le_top).eLpNorm_ne_top,
      ENNReal.ofReal_toReal (hG.mono_exponent le_top).eLpNorm_ne_top,
      ENNReal.ofReal_toReal hH_top]
    exact heLp_triple
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)).mp h_ofReal

private lemma abs_integral_meanOsc_mul_le_of_memLp_top {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g h : Ω → ℝ} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (hh : Integrable h μ)
    {r p₁ q₁ p₂ q₂ r' : ℝ≥0∞} (hh_top : eLpNorm h r' μ ≠ ∞)
    (hr₁ : r⁻¹ = p₁⁻¹ + q₁⁻¹) (hr₂ : r⁻¹ = p₂⁻¹ + q₂⁻¹) (hrr' : 1 = r⁻¹ + r'⁻¹) :
    |∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ| ≤
      ((eLpNorm f p₁ μ).toReal * (eLpNorm (meanOsc μ g) q₁ μ).toReal +
        (eLpNorm g p₂ μ).toReal * (eLpNorm (meanOsc μ f) q₂ μ).toReal) *
        (eLpNorm h r' μ).toReal := by
  let ψ : Ω → ℝ :=
    if 0 ≤ ∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ then h else fun y ↦ -h y
  have hψ_int : Integrable ψ μ := by
    dsimp only [ψ]; split_ifs
    · exact hh
    · exact hh.neg
  have hψ_eLp : eLpNorm ψ r' μ = eLpNorm h r' μ := by
    dsimp only [ψ]; split_ifs
    · rfl
    · exact eLpNorm_neg h r' μ
  have hψ_top : eLpNorm ψ r' μ ≠ ∞ := hψ_eLp ▸ hh_top
  have habs_eq : |∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ| =
      ∫ y, meanOsc μ (fun x ↦ f x * g x) y * ψ y ∂μ := by
    dsimp only [ψ]; split_ifs with hnn
    · exact abs_of_nonneg hnn
    · simp only [mul_neg, integral_neg]
      exact abs_of_neg (not_le.mp hnn)
  rw [habs_eq, integral_meanOsc_mul_eq_half_iterated_neg_of_memLp_top hf hg hψ_int]
  have hosc₁ :
      (∫ y, ∫ x, (f x + f y) * (meanOsc μ g x - meanOsc μ g y) * (-ψ y) ∂μ ∂μ) ≤
        2 * ∫ t in Ioi (0 : ℝ),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ g x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |ψ x|) t).toReal := by
    have h1 := oscIntegral_univ_le_two_mul_decreasingRearrangement hf (MemLp.meanOsc hg) hψ_int.neg
      (integral_meanOsc_eq_zero (hg.integrable le_top))
    simp only [oscIntegral_def, Measure.restrict_univ, Pi.neg_apply, abs_neg] at h1
    exact h1
  have hosc₂ :
      (∫ y, ∫ x, (g x + g y) * (meanOsc μ f x - meanOsc μ f y) * (-ψ y) ∂μ ∂μ) ≤
        2 * ∫ t in Ioi (0 : ℝ),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ f x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |ψ x|) t).toReal := by
    have h2 := oscIntegral_univ_le_two_mul_decreasingRearrangement hg (MemLp.meanOsc hf) hψ_int.neg
      (integral_meanOsc_eq_zero (hf.integrable le_top))
    simp only [oscIntegral_def, Measure.restrict_univ, Pi.neg_apply, abs_neg] at h2
    exact h2
  have htr₁ :=
    integral_decreasingRearrangement_mul_three_le hf (MemLp.meanOsc hg) hψ_int hψ_top hr₁ hrr'
  have htr₂ :=
    integral_decreasingRearrangement_mul_three_le hg (MemLp.meanOsc hf) hψ_int hψ_top hr₂ hrr'
  rw [hψ_eLp] at htr₁ htr₂
  linarith

private lemma eLpNorm_toReal_le_of_dual_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → ℝ} (hu : MemLp u ∞ μ) {r : ℝ≥0∞} (hr : 1 ≤ r) {C : ℝ}
    (hdual : ∀ ψ : Ω → ℝ, Integrable ψ μ → eLpNorm ψ ((1 - r⁻¹)⁻¹) μ ≤ 1 →
      |∫ y, u y * ψ y ∂μ| ≤ C) :
    (eLpNorm u r μ).toReal ≤ C := by
  have _ : Fact (1 ≤ r) := ⟨hr⟩
  let r' : ℝ≥0∞ := (1 - r⁻¹)⁻¹
  have hr_inv_le : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr
  have hr'_inv : r'⁻¹ = 1 - r⁻¹ := inv_inv (1 - r⁻¹)
  have hrr' : 1 = r⁻¹ + r'⁻¹ := by
    rw [hr'_inv, add_tsub_cancel_of_le hr_inv_le]
  have hr' : 1 ≤ r' := by
    rw [← inv_inv r', ← inv_one]
    exact ENNReal.inv_le_inv.mpr (hr'_inv ▸ tsub_le_self)
  have _ : Fact (1 ≤ r') := ⟨hr'⟩
  let U : Lp ℝ r μ := (hu.mono_exponent le_top).toLp u
  have hU_norm : ‖U‖ = (eLpNorm u r μ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hu.mono_exponent le_top))]
  rw [← hU_norm, AssociateSpace.norm_eq_iSup_abs_integral_mul_associate (μ := μ) (X := Lp ℝ r μ) U]
  let h₀ : {h : AssociateSpace μ (Lp ℝ r μ) // ‖h‖ ≤ 1} := ⟨0, by simp⟩
  have : Nonempty {h : AssociateSpace μ (Lp ℝ r μ) // ‖h‖ ≤ 1} := ⟨h₀⟩
  by_cases hr_top : r = ∞
  · subst hr_top
    have hr'1 : (1 - (∞ : ℝ≥0∞)⁻¹)⁻¹ = 1 := by simp
    refine ciSup_le fun h ↦ ?_
    let φ : Lp ℝ 1 μ := AssociateSpace.lpTopEquivLpOne μ h.1
    have hφ_norm : ‖φ‖ ≤ 1 := by simpa [φ] using h.2
    have h_int_eq : (∫ ω, h.1.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) U ω ∂μ) =
        ∫ ω, u ω * (φ : Ω → ℝ) ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [AEEqFun.ext_iff.mp (AssociateSpace.coe_lpTopEquivLpOne μ h.1),
        MemLp.coeFn_toLp (hu.mono_exponent le_top)] with ω hφω hUω
      rw [KoetheFunctionSpace.toAEEqFun_lp, ← hφω, hUω, mul_comm]
    have hφ_eLp : eLpNorm (φ : Ω → ℝ) 1 μ ≤ 1 := calc
      eLpNorm (φ : Ω → ℝ) 1 μ = ENNReal.ofReal ‖φ‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top φ)]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hφ_norm
      _ = 1 := ENNReal.ofReal_one
    rw [h_int_eq]
    exact hdual (φ : Ω → ℝ) ((Lp.memLp φ).integrable le_rfl) (hr'1.symm ▸ hφ_eLp)
  · refine ciSup_le fun h ↦ ?_
    let φ : Lp ℝ r' μ := AssociateSpace.lpEquivLp hr_top hrr' h.1
    have hφ_norm : ‖φ‖ ≤ 1 := by simpa [φ] using h.2
    have h_int_eq : (∫ ω, h.1.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) U ω ∂μ) =
        ∫ ω, u ω * (φ : Ω → ℝ) ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [AEEqFun.ext_iff.mp (AssociateSpace.coe_lpEquivLp hr_top hrr' h.1),
        MemLp.coeFn_toLp (hu.mono_exponent le_top)] with ω hφω hUω
      rw [KoetheFunctionSpace.toAEEqFun_lp, ← hφω, hUω, mul_comm]
    have hφ_eLp : eLpNorm (φ : Ω → ℝ) r' μ ≤ 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top φ), ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal hφ_norm
    rw [h_int_eq]
    exact hdual (φ : Ω → ℝ) ((Lp.memLp φ).integrable hr') hφ_eLp

/-- **Theorem 4.1 (`L^r` Leibniz-type rule for mean oscillations)**: over a probability space
`(Ω, μ)`, for `f, g ∈ L^∞(Ω, μ)` and exponents `1 ≤ r, p₁, q₁, p₂, q₂ ≤ ∞` satisfying
`r⁻¹ = p₁⁻¹ + q₁⁻¹ = p₂⁻¹ + q₂⁻¹`,
`‖fg - (fg)_Ω‖_r ≤ ‖f‖_{p₁} ‖g - g_Ω‖_{q₁} + ‖g‖_{p₂} ‖f - f_Ω‖_{q₂}`. -/
theorem eLpNorm_meanOsc_mul_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ)
    {r p₁ q₁ p₂ q₂ : ℝ≥0∞} (hr : 1 ≤ r) (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    (hp₂ : 1 ≤ p₂) (hq₂ : 1 ≤ q₂)
    (hr₁ : r⁻¹ = p₁⁻¹ + q₁⁻¹) (hr₂ : r⁻¹ = p₂⁻¹ + q₂⁻¹) :
    eLpNorm (meanOsc μ (fun x ↦ f x * g x)) r μ ≤
      eLpNorm f p₁ μ * eLpNorm (meanOsc μ g) q₁ μ +
        eLpNorm g p₂ μ * eLpNorm (meanOsc μ f) q₂ μ := by
  have _ := hp₁; have _ := hq₁; have _ := hp₂; have _ := hq₂
  let r' : ℝ≥0∞ := (1 - r⁻¹)⁻¹
  have hrr' : 1 = r⁻¹ + r'⁻¹ := by
    dsimp only [r']; rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hr)]
  let C : ℝ :=
    (eLpNorm f p₁ μ).toReal * (eLpNorm (meanOsc μ g) q₁ μ).toReal +
      (eLpNorm g p₂ μ).toReal * (eLpNorm (meanOsc μ f) q₂ μ).toReal
  have hC : 0 ≤ C := by positivity
  have htoReal : (eLpNorm (meanOsc μ (fun x ↦ f x * g x)) r μ).toReal ≤ C := by
    refine eLpNorm_toReal_le_of_dual_bound (MemLp.meanOsc (hf.mul hg)) hr
      fun ψ hψ_int hψ_eLp ↦ ?_
    have hψ_top : eLpNorm ψ r' μ ≠ ∞ := (hψ_eLp.trans_lt ENNReal.one_lt_top).ne
    have h1 := abs_integral_meanOsc_mul_le_of_memLp_top hf hg hψ_int hψ_top hr₁ hr₂ hrr'
    have hψ_toReal : (eLpNorm ψ r' μ).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top hψ_eLp).trans_eq ENNReal.toReal_one
    exact h1.trans ((mul_le_mul_of_nonneg_left hψ_toReal hC).trans_eq (mul_one C))
  calc eLpNorm (meanOsc μ (fun x ↦ f x * g x)) r μ
      = ENNReal.ofReal (eLpNorm (meanOsc μ (fun x ↦ f x * g x)) r μ).toReal :=
        (ENNReal.ofReal_toReal
          ((MemLp.meanOsc (hf.mul hg)).mono_exponent le_top).eLpNorm_ne_top).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal htoReal
    _ = eLpNorm f p₁ μ * eLpNorm (meanOsc μ g) q₁ μ +
          eLpNorm g p₂ μ * eLpNorm (meanOsc μ f) q₂ μ := by
        dsimp only [C]
        rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hf.mono_exponent le_top).eLpNorm_ne_top,
          ENNReal.ofReal_toReal ((MemLp.meanOsc hg).mono_exponent le_top).eLpNorm_ne_top,
          ENNReal.ofReal_toReal (hg.mono_exponent le_top).eLpNorm_ne_top,
          ENNReal.ofReal_toReal ((MemLp.meanOsc hf).mono_exponent le_top).eLpNorm_ne_top]

/-- `Lp ℝ ∞ μ` element form of Theorem 4.1 for `lpTopMul f g`. -/
theorem eLpNorm_meanOsc_lpTopMul_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f g : Lp ℝ ∞ μ) {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    (hr : 1 ≤ r) (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁) (hp₂ : 1 ≤ p₂) (hq₂ : 1 ≤ q₂)
    (hr₁ : r⁻¹ = p₁⁻¹ + q₁⁻¹) (hr₂ : r⁻¹ = p₂⁻¹ + q₂⁻¹) :
    eLpNorm (meanOsc μ (lpTopMul f g)) r μ ≤
      eLpNorm f p₁ μ * eLpNorm (meanOsc μ g) q₁ μ +
        eLpNorm g p₂ μ * eLpNorm (meanOsc μ f) q₂ μ := by
  rw [eLpNorm_congr_ae (meanOsc_congr_ae (coeFn_lpTopMul f g))]
  exact eLpNorm_meanOsc_mul_le (Lp.memLp f) (Lp.memLp g) hr hp₁ hq₁ hp₂ hq₂ hr₁ hr₂

end LpLeibniz

/-! ### 2. Leibniz-type rules in rearrangement-invariant Banach function spaces (Theorem 4.3) -/

section BanachFunctionSpaceLeibniz

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean oscillation `f - f_Ω` realized inside a Banach function space `X` over `(Ω, μ)`. -/
@[expose] def meanOscInBFS (μ : Measure Ω) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] (f : X) : X :=
  f - meanVal μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f) • KoetheFunctionSpace.constOne μ X

/-- Definitional unfolding of `meanOscInBFS`. -/
theorem meanOscInBFS_def (μ : Measure Ω) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] (f : X) :
    meanOscInBFS μ f =
      f - meanVal μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f) • KoetheFunctionSpace.constOne μ X :=
  rfl

/-- Almost-everywhere representative of `meanOscInBFS μ f`. -/
theorem coeFn_toAEEqFun_meanOscInBFS (μ : Measure Ω) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] (f : X) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (meanOscInBFS μ f) : Ω → ℝ) =ᵐ[μ]
      meanOsc μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f) := by
  rw [meanOscInBFS_def, map_sub, map_smul, KoetheFunctionSpace.toAEEqFun_constOne]
  filter_upwards [
    AEEqFun.coeFn_sub (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
      (meanVal μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f) • AEEqFun.const Ω (1 : ℝ)),
    AEEqFun.coeFn_smul (meanVal μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f))
      (AEEqFun.const Ω (1 : ℝ)),
    AEEqFun.coeFn_const Ω (1 : ℝ)] with ω hsub hsm h1
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, h1, Function.const_apply, smul_eq_mul, mul_one,
    meanOsc_apply]

/-- Pointwise product `fg` realized inside a Banach function space `X` over `(Ω, μ)` for bounded
elements `f, g : X`. -/
@[expose] def prodInBFS (μ : Measure Ω) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] {f g : X}
    (hf : MemLp (KoetheFunctionSpace.toAEEqFun (μ := μ) f) ∞ μ)
    (hg : MemLp (KoetheFunctionSpace.toAEEqFun (μ := μ) g) ∞ μ) : X :=
  KoetheFunctionSpace.ofLpTop μ X
    ((hf.mul hg).toLp
      (fun ω ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) f ω *
        KoetheFunctionSpace.toAEEqFun (μ := μ) g ω))

/-- Definitional unfolding of `prodInBFS`. -/
theorem prodInBFS_def (μ : Measure Ω) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] {f g : X}
    (hf : MemLp (KoetheFunctionSpace.toAEEqFun (μ := μ) f) ∞ μ)
    (hg : MemLp (KoetheFunctionSpace.toAEEqFun (μ := μ) g) ∞ μ) :
    prodInBFS μ hf hg =
      KoetheFunctionSpace.ofLpTop μ X
        ((hf.mul hg).toLp
          (fun ω ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) f ω *
            KoetheFunctionSpace.toAEEqFun (μ := μ) g ω)) :=
  rfl

/-- Almost-everywhere representative of `prodInBFS μ hf hg`. -/
theorem coeFn_toAEEqFun_prodInBFS (μ : Measure Ω) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] {f g : X}
    (hf : MemLp (KoetheFunctionSpace.toAEEqFun (μ := μ) f) ∞ μ)
    (hg : MemLp (KoetheFunctionSpace.toAEEqFun (μ := μ) g) ∞ μ) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (prodInBFS μ hf hg) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) f ω *
        KoetheFunctionSpace.toAEEqFun (μ := μ) g ω := by
  rw [prodInBFS_def, KoetheFunctionSpace.toAEEqFun_ofLpTop]
  exact MemLp.coeFn_toLp (hf.mul hg)

/-- Mean oscillation `g - g_Ω` realized inside the Köthe associate space `AssociateSpace μ X`
over a resonant probability space (`IsAtomless μ ∨ IsEqualMassAtomic μ`). -/
@[expose] def meanOscInAssociate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] [IsRearrangementInvariant μ X]
    (g : AssociateSpace μ X) : AssociateSpace μ X :=
  let _ : IsBanachFunctionSpace μ (AssociateSpace μ X) := isBanachFunctionSpace_associateSpace hμ
  meanOscInBFS μ g

/-- Definitional unfolding of `meanOscInAssociate`. -/
theorem meanOscInAssociate_def (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] [IsRearrangementInvariant μ X]
    (g : AssociateSpace μ X) :
    meanOscInAssociate μ hμ g =
      let _ : IsBanachFunctionSpace μ (AssociateSpace μ X) :=
        isBanachFunctionSpace_associateSpace hμ
      meanOscInBFS μ g :=
  rfl

/-- Almost-everywhere representative of `(meanOscInAssociate μ hμ g).val`. -/
theorem coeFn_val_meanOscInAssociate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] [IsRearrangementInvariant μ X]
    (g : AssociateSpace μ X) :
    ((meanOscInAssociate μ hμ g).val : Ω → ℝ) =ᵐ[μ] meanOsc μ g.val := by
  let _ : IsBanachFunctionSpace μ (AssociateSpace μ X) := isBanachFunctionSpace_associateSpace hμ
  exact coeFn_toAEEqFun_meanOscInBFS μ g

private lemma integrable_associate_val {μ : Measure Ω} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] (h : AssociateSpace μ X) :
    Integrable (h.val : Ω → ℝ) μ := by
  refine (AssociateSpace.integrable_mul h (KoetheFunctionSpace.constOne μ X)).congr ?_
  filter_upwards [AEEqFun.coeFn_const Ω (1 : ℝ)] with ω h1
  rw [KoetheFunctionSpace.toAEEqFun_constOne, h1, Function.const_apply, mul_one]

private lemma decreasingRearrangement_toReal_le_eLpNorm_top {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f ∞ μ) (t : ℝ) :
    (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t).toReal ≤
      (eLpNorm f ∞ μ).toReal := by
  refine ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    ((μ.decreasingRearrangement_le_essSup _ t).trans_eq ?_)
  simp_rw [← Real.eNorm_eq_ofReal_abs]
  rw [← eLpNormEssSup_eq_essSup_eNorm, eLpNorm_exponent_top hf.aestronglyMeasurable]

private lemma abs_integral_meanOsc_mul_associate_le_of_memLp_top {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] [IsRearrangementInvariant μ X]
    (h : AssociateSpace μ X) (hh_norm : ‖h‖ ≤ 1)
    {f₀ g₀ : Ω → ℝ} (hf₀ : MemLp f₀ ∞ μ) (hg₀ : MemLp g₀ ∞ μ)
    (fOsc gOsc : X)
    (hfOsc : (KoetheFunctionSpace.toAEEqFun (μ := μ) fOsc : Ω → ℝ) =ᵐ[μ] meanOsc μ f₀)
    (hgOsc : (KoetheFunctionSpace.toAEEqFun (μ := μ) gOsc : Ω → ℝ) =ᵐ[μ] meanOsc μ g₀) :
    |∫ ω, meanOsc μ (fun x ↦ f₀ x * g₀ x) ω * h.val ω ∂μ| ≤
      (eLpNorm f₀ ∞ μ).toReal * ‖gOsc‖ + (eLpNorm g₀ ∞ μ).toReal * ‖fOsc‖ := by
  let ψ : Ω → ℝ :=
    if 0 ≤ ∫ ω, meanOsc μ (fun x ↦ f₀ x * g₀ x) ω * h.val ω ∂μ then (h.val : Ω → ℝ)
    else fun ω ↦ -(h.val : Ω → ℝ) ω
  have hψ_int : Integrable ψ μ := by
    dsimp only [ψ]; split_ifs
    · exact integrable_associate_val h
    · exact (integrable_associate_val h).neg
  have hψ_rearr : ∀ t : ℝ,
      μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-ψ x|) t =
        μ.decreasingRearrangement (fun x ↦ ‖h.val x‖ₑ) t := fun t ↦ by
    refine congrFun (μ.decreasingRearrangement_congr_ae (Eventually.of_forall fun x ↦ ?_)) t
    dsimp only [ψ]; split_ifs <;> simp [Real.eNorm_eq_ofReal_abs]
  have habs_eq : |∫ ω, meanOsc μ (fun x ↦ f₀ x * g₀ x) ω * h.val ω ∂μ| =
      ∫ ω, meanOsc μ (fun x ↦ f₀ x * g₀ x) ω * ψ ω ∂μ := by
    dsimp only [ψ]; split_ifs with hnn
    · exact abs_of_nonneg hnn
    · simp only [mul_neg, integral_neg]
      exact abs_of_neg (not_le.mp hnn)
  rw [habs_eq, integral_meanOsc_mul_eq_half_iterated_neg_of_memLp_top hf₀ hg₀ hψ_int]
  have hosc₁ :
      (∫ y, ∫ x, (f₀ x + f₀ y) * (meanOsc μ g₀ x - meanOsc μ g₀ y) * (-ψ y) ∂μ ∂μ) ≤
        2 * ∫ t in Ioi (0 : ℝ),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f₀ x|) t).toReal *
          (μ.decreasingRearrangement
            (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) gOsc x‖ₑ) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ‖h.val x‖ₑ) t).toReal := by
    have h1 := oscIntegral_univ_le_two_mul_decreasingRearrangement hf₀ (MemLp.meanOsc hg₀)
      hψ_int.neg (integral_meanOsc_eq_zero (hg₀.integrable le_top))
    simp only [oscIntegral_def, Measure.restrict_univ, Pi.neg_apply] at h1
    simp_rw [hψ_rearr] at h1
    have hcongr : μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ g₀ x|) =
        μ.decreasingRearrangement (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) gOsc x‖ₑ) :=
      μ.decreasingRearrangement_congr_ae (hgOsc.symm.mono fun x hx ↦ by
        dsimp only; rw [hx, Real.eNorm_eq_ofReal_abs])
    rwa [hcongr] at h1
  have hosc₂ :
      (∫ y, ∫ x, (g₀ x + g₀ y) * (meanOsc μ f₀ x - meanOsc μ f₀ y) * (-ψ y) ∂μ ∂μ) ≤
        2 * ∫ t in Ioi (0 : ℝ),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g₀ x|) t).toReal *
          (μ.decreasingRearrangement
            (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) fOsc x‖ₑ) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ‖h.val x‖ₑ) t).toReal := by
    have h2 := oscIntegral_univ_le_two_mul_decreasingRearrangement hg₀ (MemLp.meanOsc hf₀)
      hψ_int.neg (integral_meanOsc_eq_zero (hf₀.integrable le_top))
    simp only [oscIntegral_def, Measure.restrict_univ, Pi.neg_apply] at h2
    simp_rw [hψ_rearr] at h2
    have hcongr : μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ f₀ x|) =
        μ.decreasingRearrangement (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) fOsc x‖ₑ) :=
      μ.decreasingRearrangement_congr_ae (hfOsc.symm.mono fun x hx ↦ by
        dsimp only; rw [hx, Real.eNorm_eq_ofReal_abs])
    rwa [hcongr] at h2
  have hbound_term : ∀ (u₀ : Ω → ℝ) (hu₀ : MemLp u₀ ∞ μ) (v : X),
      (∫ t in Ioi (0 : ℝ),
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u₀ x|) t).toReal *
        (μ.decreasingRearrangement
          (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) v x‖ₑ) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ‖h.val x‖ₑ) t).toReal) ≤
        (eLpNorm u₀ ∞ μ).toReal * ‖v‖ := fun u₀ hu₀ v ↦ by
    have hpair_ofReal : IntegrableOn (fun t ↦
        (μ.decreasingRearrangement
          (fun x ↦ ENNReal.ofReal |KoetheFunctionSpace.toAEEqFun (μ := μ) v x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h.val x|) t).toReal)
        (Ioi 0) volume := by
      simpa only [Real.eNorm_eq_ofReal_abs] using
        integrableOn_decreasingRearrangement_mul hμ h v
    have hint_lhs : IntegrableOn (fun t ↦
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u₀ x|) t).toReal *
        (μ.decreasingRearrangement
          (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) v x‖ₑ) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ‖h.val x‖ₑ) t).toReal) (Ioi 0) volume := by
      have h1 : IntegrableOn (fun t ↦
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u₀ x|) t).toReal *
          (μ.decreasingRearrangement
            (fun x ↦ ENNReal.ofReal |KoetheFunctionSpace.toAEEqFun (μ := μ) v x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h.val x|) t).toReal)
          (Ioi 0) volume :=
        (integrable_decreasingRearrangement_mul_of_integrableOn_mul hpair_ofReal hu₀).congr_fun
          (g := fun t ↦
            (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u₀ x|) t).toReal *
            (μ.decreasingRearrangement
              (fun x ↦ ENNReal.ofReal |KoetheFunctionSpace.toAEEqFun (μ := μ) v x|) t).toReal *
            (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |h.val x|) t).toReal)
          (fun t _ ↦ by ring) measurableSet_Ioi
      simpa only [← Real.eNorm_eq_ofReal_abs] using h1
    have hint_rhs : IntegrableOn (fun t ↦
        (eLpNorm u₀ ∞ μ).toReal *
        ((μ.decreasingRearrangement
          (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) v x‖ₑ) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ‖h.val x‖ₑ) t).toReal)) (Ioi 0) volume :=
      (integrableOn_decreasingRearrangement_mul hμ h v).const_mul _
    calc (∫ t in Ioi (0 : ℝ),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u₀ x|) t).toReal *
          (μ.decreasingRearrangement
            (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) v x‖ₑ) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ‖h.val x‖ₑ) t).toReal)
        ≤ ∫ t in Ioi (0 : ℝ),
            (eLpNorm u₀ ∞ μ).toReal *
            ((μ.decreasingRearrangement
              (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) v x‖ₑ) t).toReal *
            (μ.decreasingRearrangement (fun x ↦ ‖h.val x‖ₑ) t).toReal) := by
          refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun t _ ↦ ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (decreasingRearrangement_toReal_le_eLpNorm_top hu₀ t)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = (eLpNorm u₀ ∞ μ).toReal * ∫ t in Ioi (0 : ℝ),
            (μ.decreasingRearrangement
              (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) v x‖ₑ) t).toReal *
            (μ.decreasingRearrangement (fun x ↦ ‖h.val x‖ₑ) t).toReal :=
          integral_const_mul _ _
      _ ≤ (eLpNorm u₀ ∞ μ).toReal * (‖h‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (integral_decreasingRearrangement_mul_le hμ h v)
            ENNReal.toReal_nonneg
      _ ≤ (eLpNorm u₀ ∞ μ).toReal * (1 * ‖v‖) := by gcongr
      _ = (eLpNorm u₀ ∞ μ).toReal * ‖v‖ := by rw [one_mul]
  have hb₁ := hbound_term f₀ hf₀ gOsc
  have hb₂ := hbound_term g₀ hg₀ fOsc
  linarith

/-- **Theorem 4.3(a) (Bounded Leibniz-type rule in rearrangement-invariant Banach function
spaces)**: over a probability space `(Ω, μ)` that is atomless or purely atomic with equal-mass
atoms, if `X` is a rearrangement-invariant Banach function space with the isometric Fatou property
and `f, g : X` are bounded, then
`‖fg - (fg)_Ω‖_X ≤ ‖f‖_∞ ‖g - g_Ω‖_X + ‖g‖_∞ ‖f - f_Ω‖_X`. -/
theorem norm_meanOscInBFS_prodInBFS_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]
    [HasIsometricFatouProperty μ X] [IsRearrangementInvariant μ X]
    {f g : X}
    (hf : MemLp (KoetheFunctionSpace.toAEEqFun (μ := μ) f) ∞ μ)
    (hg : MemLp (KoetheFunctionSpace.toAEEqFun (μ := μ) g) ∞ μ) :
    ‖meanOscInBFS μ (prodInBFS μ hf hg)‖ ≤
      (eLpNorm (KoetheFunctionSpace.toAEEqFun (μ := μ) f) ∞ μ).toReal *
        ‖meanOscInBFS μ g‖ +
        (eLpNorm (KoetheFunctionSpace.toAEEqFun (μ := μ) g) ∞ μ).toReal *
          ‖meanOscInBFS μ f‖ := by
  rw [AssociateSpace.norm_eq_iSup_abs_integral_mul_associate
    (μ := μ) (X := X) (meanOscInBFS μ (prodInBFS μ hf hg))]
  let h₀ : {h : AssociateSpace μ X // ‖h‖ ≤ 1} := ⟨0, by simp⟩
  have : Nonempty {h : AssociateSpace μ X // ‖h‖ ≤ 1} := ⟨h₀⟩
  refine ciSup_le fun h ↦ ?_
  have hae_u : (KoetheFunctionSpace.toAEEqFun (μ := μ)
      (meanOscInBFS μ (prodInBFS μ hf hg)) : Ω → ℝ) =ᵐ[μ]
      meanOsc μ (fun x ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) f x *
        KoetheFunctionSpace.toAEEqFun (μ := μ) g x) :=
    (coeFn_toAEEqFun_meanOscInBFS μ (prodInBFS μ hf hg)).trans
      (meanOsc_congr_ae (coeFn_toAEEqFun_prodInBFS μ hf hg))
  have hint_eq : (∫ ω, h.1.val ω *
      KoetheFunctionSpace.toAEEqFun (μ := μ) (meanOscInBFS μ (prodInBFS μ hf hg)) ω ∂μ) =
      ∫ ω, meanOsc μ (fun x ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) f x *
        KoetheFunctionSpace.toAEEqFun (μ := μ) g x) ω * h.1.val ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_u] with ω hω
    rw [hω, mul_comm]
  rw [hint_eq]
  exact abs_integral_meanOsc_mul_associate_le_of_memLp_top hμ h.1 h.2 hf hg
    (meanOscInBFS μ f) (meanOscInBFS μ g)
    (coeFn_toAEEqFun_meanOscInBFS μ f) (coeFn_toAEEqFun_meanOscInBFS μ g)

/-- **Theorem 4.3(b) (Duality Leibniz-type rule, Bochner integral form)**: over a probability space
`(Ω, μ)` that is atomless or purely atomic with equal-mass atoms, if `X` is a
rearrangement-invariant Banach function space, `f : X`, and `g : AssociateSpace μ X`, then
`∫ ω, |(fg - (fg)_Ω)(ω)| dμ ≤ ‖f‖_X ‖g - g_Ω‖_{X'} + ‖g‖_{X'} ‖f - f_Ω‖_X`. -/
theorem integral_abs_meanOsc_mul_associate_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] [IsRearrangementInvariant μ X]
    (f : X) (g : AssociateSpace μ X) :
    ∫ ω, |meanOsc μ (fun x ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) f x * g.val x) ω| ∂μ ≤
      ‖f‖ * ‖meanOscInAssociate μ hμ g‖ + ‖g‖ * ‖meanOscInBFS μ f‖ := by
  let f₀ : Ω → ℝ := KoetheFunctionSpace.toAEEqFun (μ := μ) f
  let g₀ : Ω → ℝ := g.val
  let fgOsc : Ω → ℝ := meanOsc μ (fun x ↦ f₀ x * g₀ x)
  have hf₀_int : Integrable f₀ μ := integrable_toAEEqFun hμ f
  have hg₀_int : Integrable g₀ μ := integrable_associate_val g
  have hfg_int : Integrable (fun x ↦ f₀ x * g₀ x) μ :=
    (AssociateSpace.integrable_mul g f).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hf_osc_mul : Integrable (fun x ↦ f₀ x * meanOsc μ g₀ x) μ := by
    have heq : (fun x ↦ f₀ x * meanOsc μ g₀ x) =
        fun x ↦ f₀ x * g₀ x - meanVal μ g₀ * f₀ x := by
      ext x; rw [meanOsc_apply]; ring
    rw [heq]
    exact hfg_int.sub (hf₀_int.const_mul _)
  have hg_osc_mul : Integrable (fun x ↦ g₀ x * meanOsc μ f₀ x) μ := by
    have heq : (fun x ↦ g₀ x * meanOsc μ f₀ x) =
        fun x ↦ g₀ x * f₀ x - meanVal μ f₀ * g₀ x := by
      ext x; rw [meanOsc_apply]; ring
    rw [heq]
    exact (AssociateSpace.integrable_mul g f).sub (hg₀_int.const_mul _)
  let sgn : Ω → ℝ := fun y ↦ if 0 ≤ fgOsc y then 1 else -1
  have hsgn_meas : Measurable sgn := by
    have hosc_meas : Measurable fgOsc := by
      dsimp only [fgOsc, f₀, g₀]
      rw [meanOsc_def]
      exact ((KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable.mul g.val.measurable).sub
        measurable_const
    exact Measurable.ite (measurableSet_le measurable_const hosc_meas)
      measurable_const measurable_const
  have hsgn_bd : ∀ y, |sgn y| ≤ 1 := fun y ↦ by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_top : MemLp sgn ∞ μ :=
    memLp_top_of_bound hsgn_meas.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hsgn_bd y)
  have habs_eq : ∫ y, |fgOsc y| ∂μ = ∫ y, fgOsc y * sgn y ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [sgn]; split_ifs with hnn
    · rw [mul_one, abs_of_nonneg hnn]
    · rw [mul_neg_one, abs_of_neg (not_le.mp hnn)]
  have hneg_sgn_bd : ∀ y, |-sgn y| ≤ 1 := fun y ↦ by rw [abs_neg]; exact hsgn_bd y
  have hneg_sgn_rearr : ∀ t : ℝ,
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-sgn x|) t).toReal ≤ 1 := fun t ↦ by
    have hle :
        μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-sgn x|) t ≤ ENNReal.ofReal 1 := by
      rw [μ.decreasingRearrangement_le_iff]
      have hemp : {y | ENNReal.ofReal 1 < ENNReal.ofReal |-sgn y|} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact ENNReal.ofReal_le_ofReal (hneg_sgn_bd y)
      rw [hemp]; simp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal zero_le_one)
  have hpair₁_int : IntegrableOn (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f₀ x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ g₀ x|) t).toReal)
      (Ioi 0) volume := by
    refine (integrableOn_decreasingRearrangement_mul hμ (meanOscInAssociate μ hμ g) f).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    have hcongr : μ.decreasingRearrangement (fun x ↦ ‖meanOsc μ g₀ x‖ₑ) =
        μ.decreasingRearrangement (fun x ↦ ‖(meanOscInAssociate μ hμ g).val x‖ₑ) := by
      refine μ.decreasingRearrangement_congr_ae ?_
      filter_upwards [coeFn_val_meanOscInAssociate μ hμ g] with x hx
      rw [hx]
    simp_rw [← Real.eNorm_eq_ofReal_abs]
    rw [hcongr]
  have hpair₂_int : IntegrableOn (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g₀ x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ f₀ x|) t).toReal)
      (Ioi 0) volume := by
    refine (integrableOn_decreasingRearrangement_mul hμ g (meanOscInBFS μ f)).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    have hcongr : μ.decreasingRearrangement (fun x ↦ ‖meanOsc μ f₀ x‖ₑ) =
        μ.decreasingRearrangement
          (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) (meanOscInBFS μ f) x‖ₑ) := by
      refine μ.decreasingRearrangement_congr_ae ?_
      filter_upwards [coeFn_toAEEqFun_meanOscInBFS μ f] with x hx
      rw [hx]
    simp_rw [← Real.eNorm_eq_ofReal_abs]
    rw [hcongr, mul_comm]
  have htriple₁_int : IntegrableOn (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f₀ x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ g₀ x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-sgn x|) t).toReal)
      (Ioi 0) volume :=
    integrable_decreasingRearrangement_mul_of_integrableOn_mul hpair₁_int hsgn_top.neg
  have htriple₂_int : IntegrableOn (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g₀ x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ f₀ x|) t).toReal *
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-sgn x|) t).toReal)
      (Ioi 0) volume :=
    integrable_decreasingRearrangement_mul_of_integrableOn_mul hpair₂_int hsgn_top.neg
  rw [habs_eq, integral_meanOsc_mul_eq_half_iterated_neg_of_integrable_mul hf₀_int hg₀_int hfg_int
    hsgn_top]
  have hosc₁ :
      (∫ y, ∫ x, (f₀ x + f₀ y) * (meanOsc μ g₀ x - meanOsc μ g₀ y) * (-sgn y) ∂μ ∂μ) ≤
        2 * ∫ t in Ioi (0 : ℝ),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f₀ x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ g₀ x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-sgn x|) t).toReal := by
    have h1 := oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable_mul
      hf₀_int (Integrable.meanOsc hg₀_int) hf_osc_mul hsgn_top.neg
      (integral_meanOsc_eq_zero hg₀_int) htriple₁_int
    simp only [oscIntegral_def, Measure.restrict_univ] at h1
    exact h1
  have hosc₂ :
      (∫ y, ∫ x, (g₀ x + g₀ y) * (meanOsc μ f₀ x - meanOsc μ f₀ y) * (-sgn y) ∂μ ∂μ) ≤
        2 * ∫ t in Ioi (0 : ℝ),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g₀ x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ f₀ x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-sgn x|) t).toReal := by
    have h2 := oscIntegral_univ_le_two_mul_decreasingRearrangement_of_integrable_mul
      hg₀_int (Integrable.meanOsc hf₀_int) hg_osc_mul hsgn_top.neg
      (integral_meanOsc_eq_zero hf₀_int) htriple₂_int
    simp only [oscIntegral_def, Measure.restrict_univ] at h2
    exact h2
  have hb₁ :
      (∫ t in Ioi (0 : ℝ),
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f₀ x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ g₀ x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-sgn x|) t).toReal) ≤
        ‖f‖ * ‖meanOscInAssociate μ hμ g‖ := by
    calc (∫ t in Ioi (0 : ℝ),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f₀ x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ g₀ x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-sgn x|) t).toReal)
        ≤ ∫ t in Ioi (0 : ℝ),
            (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f₀ x|) t).toReal *
            (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ g₀ x|) t).toReal := by
          refine setIntegral_mono_on htriple₁_int hpair₁_int measurableSet_Ioi fun t _ ↦ ?_
          exact (mul_le_mul_of_nonneg_left (hneg_sgn_rearr t)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans_eq (mul_one _)
      _ = ∫ t in Ioi (0 : ℝ),
            (μ.decreasingRearrangement
              (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) f x‖ₑ) t).toReal *
            (μ.decreasingRearrangement
              (fun x ↦ ‖(meanOscInAssociate μ hμ g).val x‖ₑ) t).toReal := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          have hcongr : μ.decreasingRearrangement (fun x ↦ ‖meanOsc μ g₀ x‖ₑ) =
              μ.decreasingRearrangement (fun x ↦ ‖(meanOscInAssociate μ hμ g).val x‖ₑ) := by
            refine μ.decreasingRearrangement_congr_ae ?_
            filter_upwards [coeFn_val_meanOscInAssociate μ hμ g] with x hx
            rw [hx]
          simp_rw [← Real.eNorm_eq_ofReal_abs]
          rw [hcongr]
      _ ≤ ‖meanOscInAssociate μ hμ g‖ * ‖f‖ :=
          integral_decreasingRearrangement_mul_le hμ (meanOscInAssociate μ hμ g) f
      _ = ‖f‖ * ‖meanOscInAssociate μ hμ g‖ := mul_comm _ _
  have hb₂ :
      (∫ t in Ioi (0 : ℝ),
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g₀ x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ f₀ x|) t).toReal *
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-sgn x|) t).toReal) ≤
        ‖g‖ * ‖meanOscInBFS μ f‖ := by
    calc (∫ t in Ioi (0 : ℝ),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g₀ x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ f₀ x|) t).toReal *
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |-sgn x|) t).toReal)
        ≤ ∫ t in Ioi (0 : ℝ),
            (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g₀ x|) t).toReal *
            (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |meanOsc μ f₀ x|) t).toReal := by
          refine setIntegral_mono_on htriple₂_int hpair₂_int measurableSet_Ioi fun t _ ↦ ?_
          exact (mul_le_mul_of_nonneg_left (hneg_sgn_rearr t)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans_eq (mul_one _)
      _ = ∫ t in Ioi (0 : ℝ),
            (μ.decreasingRearrangement
              (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) (meanOscInBFS μ f) x‖ₑ) t).toReal *
            (μ.decreasingRearrangement (fun x ↦ ‖g.val x‖ₑ) t).toReal := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          have hcongr : μ.decreasingRearrangement (fun x ↦ ‖meanOsc μ f₀ x‖ₑ) =
              μ.decreasingRearrangement
                (fun x ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) (meanOscInBFS μ f) x‖ₑ) := by
            refine μ.decreasingRearrangement_congr_ae ?_
            filter_upwards [coeFn_toAEEqFun_meanOscInBFS μ f] with x hx
            rw [hx]
          simp_rw [← Real.eNorm_eq_ofReal_abs]
          rw [hcongr, mul_comm]
      _ ≤ ‖g‖ * ‖meanOscInBFS μ f‖ :=
          integral_decreasingRearrangement_mul_le hμ g (meanOscInBFS μ f)
  linarith

/-- **Theorem 4.3(b) (Duality Leibniz-type rule, `L¹(μ)` seminorm form)**: over a probability space
`(Ω, μ)` that is atomless or purely atomic with equal-mass atoms, if `X` is a
rearrangement-invariant Banach function space, `f : X`, and `g : AssociateSpace μ X`, then
`eLpNorm (fg - (fg)_Ω) 1 μ ≤ ENNReal.ofReal (‖f‖_X ‖g - g_Ω‖_{X'} + ‖g‖_{X'} ‖f - f_Ω‖_X)`. -/
theorem eLpNorm_meanOsc_mul_associate_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] [IsRearrangementInvariant μ X]
    (f : X) (g : AssociateSpace μ X) :
    eLpNorm (meanOsc μ (fun x ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) f x * g.val x)) 1 μ ≤
      ENNReal.ofReal (‖f‖ * ‖meanOscInAssociate μ hμ g‖ + ‖g‖ * ‖meanOscInBFS μ f‖) := by
  have hfg_int :
      Integrable (fun x ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) f x * g.val x) μ :=
    (AssociateSpace.integrable_mul g f).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hosc_int := Integrable.meanOsc hfg_int
  have hl_eq :
      (∫⁻ ω, ‖meanOsc μ (fun x ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) f x * g.val x) ω‖ₑ ∂μ) =
        ENNReal.ofReal (∫ ω,
          |meanOsc μ (fun x ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) f x * g.val x) ω| ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hosc_int.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    exact Real.eNorm_eq_ofReal_abs _
  rw [eLpNorm_one_eq_lintegral_eNorm hosc_int.aestronglyMeasurable, hl_eq]
  exact ENNReal.ofReal_le_ofReal (integral_abs_meanOsc_mul_associate_le hμ f g)

end BanachFunctionSpaceLeibniz

/-! ### 3. `p`-convexification of rearrangement-invariant norms (Remark 4.5) -/

section PConvexification

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Remark 4.5 (Power commutation for decreasing rearrangements)**: for `0 < p` and any real
function `f : Ω → ℝ`, `(|f|^p)^*(s) = (|f|^*(s))^p`. -/
theorem decreasingRearrangement_ofReal_abs_rpow (μ : Measure Ω) (f : Ω → ℝ)
    {p : ℝ} (hp : 0 < p) (s : ℝ) :
    μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (|f x| ^ p)) s =
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) s) ^ p := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [μ.lt_decreasingRearrangement_iff]
  have hpow_iff : ∀ a b : ℝ≥0∞, a < b ^ p ↔ a ^ (1 / p) < b := fun a b ↦ by
    conv_lhs =>
      rw [show a = (a ^ (1 / p)) ^ p by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]]
    exact ENNReal.rpow_lt_rpow_iff hp
  rw [hpow_iff, μ.lt_decreasingRearrangement_iff]
  have hset : {y | c ^ (1 / p) < ENNReal.ofReal |f y|} =
      {y | c < ENNReal.ofReal (|f y| ^ p)} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f y)) hp.le]
    exact (hpow_iff c (ENNReal.ofReal |f y|)).symm
  rw [hset]

/-- Norm-equimeasurable real functions have norm-equimeasurable `p`-th powers for `0 < p`. -/
theorem equimeasurableENorm_abs_rpow {μ : Measure Ω} {f g : Ω → ℝ}
    (h : EquimeasurableENorm f μ g μ) {p : ℝ} (hp : 0 < p) :
    EquimeasurableENorm (fun x ↦ |f x| ^ p) μ (fun x ↦ |g x| ^ p) μ := by
  rw [equimeasurableENorm_iff_decreasingRearrangement_enorm_eq] at h ⊢
  ext s
  have h1 : ∀ u : Ω → ℝ, (fun x ↦ ‖|u x| ^ p‖ₑ) = fun x ↦ ENNReal.ofReal (|u x| ^ p) := fun u ↦ by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have h2 : ∀ u : Ω → ℝ, (fun x ↦ ‖u x‖ₑ) = fun x ↦ ENNReal.ofReal |u x| := fun u ↦ by
    ext x; exact Real.eNorm_eq_ofReal_abs (u x)
  rw [h1 f, h1 g, decreasingRearrangement_ofReal_abs_rpow μ f hp s,
    decreasingRearrangement_ofReal_abs_rpow μ g hp s]
  have hf_eq : μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) s =
      μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |g x|) s := by
    rw [← h2 f, ← h2 g]; exact congrFun h s
  rw [hf_eq]

/-- The `L⁰(μ)` class `|f|^p` for `f : Ω →ₘ[μ] ℝ` and `p : ℝ`. -/
@[expose] def absRpowAEEqFun (μ : Measure Ω) (p : ℝ) (f : Ω →ₘ[μ] ℝ) : Ω →ₘ[μ] ℝ :=
  AEEqFun.mk (fun ω ↦ |f ω| ^ p)
    (((continuous_abs.measurable.pow_const p).comp f.measurable).aestronglyMeasurable)

/-- Definitional unfolding of `absRpowAEEqFun`. -/
theorem absRpowAEEqFun_def (μ : Measure Ω) (p : ℝ) (f : Ω →ₘ[μ] ℝ) :
    absRpowAEEqFun μ p f =
      AEEqFun.mk (fun ω ↦ |f ω| ^ p)
        (((continuous_abs.measurable.pow_const p).comp f.measurable).aestronglyMeasurable) :=
  rfl

/-- Almost-everywhere representative of `absRpowAEEqFun μ p f`. -/
theorem coeFn_absRpowAEEqFun (μ : Measure Ω) (p : ℝ) (f : Ω →ₘ[μ] ℝ) :
    (absRpowAEEqFun μ p f : Ω → ℝ) =ᵐ[μ] fun ω ↦ |f ω| ^ p :=
  AEEqFun.coeFn_mk _ _

/-- **Remark 4.5 (`p`-convexified functional)**: for a Köthe function space `X` over `(Ω, μ)` and
`p : ℝ`, the `p`-convexified functional `‖f‖_{X^{(p)}} = ‖|f|^p‖_X^{1/p}` on `f : Ω →ₘ[μ] ℝ`
(taking the value `0` outside the `p`-convexified domain). -/
@[expose] def pConvexNorm (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] (p : ℝ) (f : Ω →ₘ[μ] ℝ) : ℝ := by
  classical
  exact if h : ∃ u : X, KoetheFunctionSpace.toAEEqFun (μ := μ) u = absRpowAEEqFun μ p f then
    ‖h.choose‖ ^ (1 / p)
  else 0

/-- Definitional unfolding of `pConvexNorm`. -/
theorem pConvexNorm_def (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] (p : ℝ) (f : Ω →ₘ[μ] ℝ) :
    pConvexNorm μ X p f = by
      classical
      exact if h : ∃ u : X, KoetheFunctionSpace.toAEEqFun (μ := μ) u = absRpowAEEqFun μ p f then
        ‖h.choose‖ ^ (1 / p)
      else 0 :=
  rfl

/-- Nonnegativity of `pConvexNorm μ X p f`. -/
theorem pConvexNorm_nonneg (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] (p : ℝ) (f : Ω →ₘ[μ] ℝ) :
    0 ≤ pConvexNorm μ X p f := by
  rw [pConvexNorm_def]; split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

/-- Evaluation of `pConvexNorm μ X p f` when `u : X` represents `|f|^p`. -/
theorem pConvexNorm_eq_norm_rpow {μ : Measure Ω} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] {p : ℝ} {f : Ω →ₘ[μ] ℝ} {u : X}
    (hu : KoetheFunctionSpace.toAEEqFun (μ := μ) u = absRpowAEEqFun μ p f) :
    pConvexNorm μ X p f = ‖u‖ ^ (1 / p) := by
  rw [pConvexNorm_def]
  split_ifs with h
  · congr 1
    exact congrArg norm (KoetheFunctionSpace.toAEEqFun_injective (h.choose_spec.trans hu.symm))
  · exact (h ⟨u, hu⟩).elim

/-- For `p = 1`, `pConvexNorm μ X 1 (toAEEqFun x)` coincides with `‖x‖` for every `x : X`. -/
@[simp]
theorem pConvexNorm_one_toAEEqFun (μ : Measure Ω) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] (x : X) :
    pConvexNorm μ X 1 (KoetheFunctionSpace.toAEEqFun (μ := μ) x) = ‖x‖ := by
  have hu : KoetheFunctionSpace.toAEEqFun (μ := μ) |x| =
      absRpowAEEqFun μ 1 (KoetheFunctionSpace.toAEEqFun (μ := μ) x) := by
    rw [KoetheFunctionSpace.toAEEqFun_abs]
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) x),
      coeFn_absRpowAEEqFun μ 1 (KoetheFunctionSpace.toAEEqFun (μ := μ) x)] with ω h1 h2
    rw [h1, h2, Real.rpow_one]
  rw [pConvexNorm_eq_norm_rpow hu, div_self one_ne_zero, Real.rpow_one, norm_abs_eq_norm]

/-- **Remark 4.5 (Rearrangement invariance of `pConvexNorm`)**: if `X` is a
rearrangement-invariant Köthe function space over `(Ω, μ)` and `0 < p`, then norm-equimeasurable
classes `f, g : Ω →ₘ[μ] ℝ` have identical `p`-convexified norms
`pConvexNorm μ X p f = pConvexNorm μ X p g`. -/
theorem pConvexNorm_eq_of_equimeasurableENorm {μ : Measure Ω} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsRearrangementInvariant μ X]
    {p : ℝ} (hp : 0 < p) {f g : Ω →ₘ[μ] ℝ}
    (hfg : EquimeasurableENorm f μ g μ) :
    pConvexNorm μ X p f = pConvexNorm μ X p g := by
  have hpow : EquimeasurableENorm (absRpowAEEqFun μ p f) μ (absRpowAEEqFun μ p g) μ :=
    (equimeasurableENorm_abs_rpow hfg hp).congr_ae
      (coeFn_absRpowAEEqFun μ p f).symm (coeFn_absRpowAEEqFun μ p g).symm
  by_cases hf : ∃ u : X, KoetheFunctionSpace.toAEEqFun (μ := μ) u = absRpowAEEqFun μ p f
  · obtain ⟨u, hu⟩ := hf
    have hpow' : EquimeasurableENorm (absRpowAEEqFun μ p g) μ
        (KoetheFunctionSpace.toAEEqFun (μ := μ) u) μ := hu ▸ hpow.symm
    obtain ⟨v, hv, hv_norm⟩ :=
      IsRearrangementInvariant.exists_toAEEqFun_eq_and_norm_eq u (absRpowAEEqFun μ p g) hpow'
    rw [pConvexNorm_eq_norm_rpow hu, pConvexNorm_eq_norm_rpow hv, hv_norm]
  · have hg : ¬ ∃ v : X, KoetheFunctionSpace.toAEEqFun (μ := μ) v = absRpowAEEqFun μ p g := by
      rintro ⟨v, hv⟩
      have hpow' : EquimeasurableENorm (absRpowAEEqFun μ p f) μ
          (KoetheFunctionSpace.toAEEqFun (μ := μ) v) μ := hv ▸ hpow
      obtain ⟨u, hu, -⟩ :=
        IsRearrangementInvariant.exists_toAEEqFun_eq_and_norm_eq v (absRpowAEEqFun μ p f) hpow'
      exact hf ⟨u, hu⟩
    rw [pConvexNorm_def, pConvexNorm_def]
    split_ifs; simp_all

end PConvexification

end Papers.arxiv_1708_09263
