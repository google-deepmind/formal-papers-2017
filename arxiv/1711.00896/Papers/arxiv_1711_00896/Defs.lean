module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, Hesam Mahzoon, "Notes on the
   starlike log--harmonic mappings of order alpha", arXiv:1711.00896 (v4),
   https://arxiv.org/abs/1711.00896, DOI: https://doi.org/10.1007/s40590-019-00249-z. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.UnivalentFunctions.DifferentialSubordination
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Definitions, Wirtinger Identities, and Preliminary Lemmas for Log-Harmonic Mappings

Formalizes Section 1 (`Introduction`) of Rahim Kargar and Hesam Mahzoon,
*"Notes on the starlike log--harmonic mappings of order alpha"* (`arXiv:1711.00896v4`):
unit-ball analytic dilatations $\mathcal{B}(\Delta)$, Schwarz maps on discs of radius $r$,
univalent analytic maps $\mathcal{U}$, the log-harmonic PDE Eq. (1.1), the canonical
representation $f(z) = z |z|^{2\beta} h(z)\overline{g(z)}$ (Eq. (1.2)), Wirtinger
derivative and dilatation formulas (Eqs. (2.2)–(2.4), Eq. (2.11)), the Jacobian formula
Eq. (1.3), the class $\mathcal{S}^*_{LH}(\alpha)$ (Eq. (1.4)), and the Miller–Mocanu
Lemma 1.1.

## Main declarations

* `IsUnitBallMap`, `IsUnitBallMapOn`, `IsSchwarzMapOn`, `IsUnivalentOn`, `IsUnivalent`:
  classes $\mathcal{B}(\Delta)$, Schwarz maps on radius-$r$ discs, and univalent functions.
* `logHarmonicRep`: canonical log-harmonic expression $z |z|^{2\beta} h(z)\overline{g(z)}$.
* `SatisfiesLogHarmonicEqOn`, `IsLogHarmonic`, `IsLogHarmonicOn`:
  nonlinear elliptic log-harmonic PDE Eq. (1.1).
* `IsStarlikeLogHarmonicOfOrder`, `IsStarlikeLogHarmonicOfOrderOn`:
  starlike log-harmonic mappings of order $\alpha \in [0, 1)$ (Eq. (1.4)).
* `complexJacobian_eq_mul_one_sub_norm_sq`, `complexJacobian_pos_of_satisfiesLogHarmonicEqOn`,
  `isSensePreservingOn_of_satisfiesLogHarmonicEqOn`, `planarWirtingerDeriv_logHarmonicRep_div`,
  `planarWirtingerDerivBar_logHarmonicRep_div`, `logHarmonic_radial_deriv_ratio`,
  `deriv_circle_eq_I_mul_radial_wirtinger`, `im_deriv_circle_div_eq_re_radial_wirtinger`,
  `deriv_arg_circle_eq_re_radial_wirtinger`, `logHarmonic_dilatation_eq`,
  `dilatation_at_zero_of_isLogHarmonic`: Jacobian Eq. (1.3), angular derivative
  Eq. (1.4), and Wirtinger quotient formulas Eqs. (2.2)–(2.4) and Eq. (2.11).
* `miller_mocanu_re_pos`: Miller–Mocanu differential subordination Lemma 1.1.

## Source correspondence

Compiled source: `logharmonic_KM_.tex` (`arXiv:1711.00896v4`):
* Lines 55–66 (Eq. (1.1), `\label{equ. log}`): `IsUnivalent`, `isSubordinate_iff_of_isUnivalent`,
  `IsUnitBallMap`, `SatisfiesLogHarmonicEqOn`, `IsLogHarmonic`.
* Lines 73–76 (Eq. (1.2), `\label{repres}`): `logHarmonicRep`, `continuousAt_logHarmonicRep_zero`,
  `isLogHarmonic_nonvanishing_factors`.
* Lines 110–115 (Eq. (1.3), `\label{jaco}`): `complexJacobian_eq_mul_one_sub_norm_sq`,
  `complexJacobian_pos_of_satisfiesLogHarmonicEqOn`,
  `isSensePreservingOn_of_satisfiesLogHarmonicEqOn`.
* Lines 118–124 (Eq. (1.4), `\label{SLH}`): `IsStarlikeLogHarmonicOfOrder`,
  `deriv_circle_eq_I_mul_radial_wirtinger`, `im_deriv_circle_div_eq_re_radial_wirtinger`,
  `deriv_arg_circle_eq_re_radial_wirtinger`.
* Lines 128–146 (Lemma 1.1, `\label{MIMO}`): `miller_mocanu_re_pos`.
* Lines 166–179 (Eqs. (2.2)–(2.4), `\label{zfz}`, `\label{zbar fzbar}`, `\label{zf pr. th.1}`):
  `planarWirtingerDeriv_logHarmonicRep_div`, `planarWirtingerDerivBar_logHarmonicRep_div`,
  `logHarmonic_radial_deriv_ratio`.
* Lines 309–314 (Eq. (2.11), `\label{w(z)}`): `logHarmonic_dilatation_eq`,
  `dilatation_at_zero_of_isLogHarmonic`.

## Formalization notes

`miller_mocanu_re_pos` generalizes the simply connected proper-domain assumption of Lemma 1.1
(`\label{MIMO}`) to an arbitrary subset `Ξ : Set ℂ`. See `README.md` (`## Formalization Notes`)
for formalization notes on Section 2 of the source preprint.
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_1711_00896

/-! ### Analytic classes on open discs -/

section AnalyticClasses

/-- Analytic maps `w : ℂ → ℂ` on `Metric.ball 0 r` satisfying `‖w z‖ < 1` everywhere on
`Metric.ball 0 r` (`0 < r`). -/
def IsUnitBallMapOn (r : ℝ) (w : ℂ → ℂ) : Prop :=
  0 < r ∧ DifferentiableOn ℂ w (ball 0 r) ∧ ∀ z ∈ ball (0 : ℂ) r, ‖w z‖ < 1

/-- Definitional unfolding of `IsUnitBallMapOn`. -/
lemma isUnitBallMapOn_def {r : ℝ} {w : ℂ → ℂ} :
    IsUnitBallMapOn r w ↔
      0 < r ∧ DifferentiableOn ℂ w (ball 0 r) ∧ ∀ z ∈ ball (0 : ℂ) r, ‖w z‖ < 1 :=
  Iff.rfl

/-- Pointwise characterization of `IsUnitBallMapOn`. -/
@[simp, grind =]
lemma isUnitBallMapOn_iff {r : ℝ} {w : ℂ → ℂ} :
    IsUnitBallMapOn r w ↔
      0 < r ∧ DifferentiableOn ℂ w (ball 0 r) ∧ ∀ z ∈ ball (0 : ℂ) r, ‖w z‖ < 1 :=
  Iff.rfl

/-- Analytic maps `w : ℂ → ℂ` on `Metric.ball 0 1` satisfying `‖w z‖ < 1` everywhere on the unit
disc (the class $\mathcal{B}(\Delta)$). -/
def IsUnitBallMap (w : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ w (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖w z‖ < 1

/-- Definitional unfolding of `IsUnitBallMap`. -/
lemma isUnitBallMap_def {w : ℂ → ℂ} :
    IsUnitBallMap w ↔ DifferentiableOn ℂ w (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖w z‖ < 1 :=
  Iff.rfl

/-- Pointwise characterization of `IsUnitBallMap`. -/
@[simp, grind =]
lemma isUnitBallMap_iff {w : ℂ → ℂ} :
    IsUnitBallMap w ↔ DifferentiableOn ℂ w (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖w z‖ < 1 :=
  Iff.rfl

/-- On the unit disc `r = 1`, `IsUnitBallMapOn 1 w` coincides with `IsUnitBallMap w`. -/
lemma isUnitBallMapOn_one_iff {w : ℂ → ℂ} : IsUnitBallMapOn 1 w ↔ IsUnitBallMap w := by
  simp [IsUnitBallMapOn, IsUnitBallMap]

lemma IsUnitBallMapOn.pos {r : ℝ} {w : ℂ → ℂ} (hw : IsUnitBallMapOn r w) : 0 < r := hw.1

lemma IsUnitBallMapOn.differentiableOn {r : ℝ} {w : ℂ → ℂ} (hw : IsUnitBallMapOn r w) :
    DifferentiableOn ℂ w (ball 0 r) := hw.2.1

lemma IsUnitBallMapOn.norm_lt_one {r : ℝ} {w : ℂ → ℂ} (hw : IsUnitBallMapOn r w) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) : ‖w z‖ < 1 := hw.2.2 z hz

lemma IsUnitBallMap.differentiableOn {w : ℂ → ℂ} (hw : IsUnitBallMap w) :
    DifferentiableOn ℂ w (ball 0 1) := hw.1

lemma IsUnitBallMap.norm_lt_one {w : ℂ → ℂ} (hw : IsUnitBallMap w) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖w z‖ < 1 := hw.2 z hz

lemma IsUnitBallMap.mapsTo {w : ℂ → ℂ} (hw : IsUnitBallMap w) :
    MapsTo w (ball 0 1) (ball 0 1) :=
  fun _ hz ↦ mem_ball_zero_iff.mpr (hw.norm_lt_one hz)

lemma IsUnitBallMap.congr {w₁ w₂ : ℂ → ℂ} (hw : IsUnitBallMap w₁)
    (heq : EqOn w₁ w₂ (ball 0 1)) : IsUnitBallMap w₂ :=
  ⟨hw.differentiableOn.congr heq.symm, fun z hz ↦ by rw [← heq hz]; exact hw.norm_lt_one hz⟩

/-- Any constant `c` with `‖c‖ < 1` defines a member of `IsUnitBallMapOn r` for `0 < r`. -/
lemma isUnitBallMapOn_const {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : ‖c‖ < 1) :
    IsUnitBallMapOn r (fun _ ↦ c) :=
  ⟨hr, differentiableOn_const c, fun _ _ ↦ hc⟩

/-- Any constant `c` with `‖c‖ < 1` defines a member of `IsUnitBallMap`. -/
lemma isUnitBallMap_const {c : ℂ} (hc : ‖c‖ < 1) : IsUnitBallMap (fun _ ↦ c) :=
  ⟨differentiableOn_const c, fun _ _ ↦ hc⟩

/-- Schwarz maps on `Metric.ball 0 r` (`0 < r`): holomorphic maps fixing `0` and sending
`Metric.ball 0 r` into `Metric.ball 0 r`. -/
def IsSchwarzMapOn (r : ℝ) (ω : ℂ → ℂ) : Prop :=
  0 < r ∧ DifferentiableOn ℂ ω (ball 0 r) ∧ MapsTo ω (ball 0 r) (ball 0 r) ∧ ω 0 = 0

/-- Definitional unfolding of `IsSchwarzMapOn`. -/
lemma isSchwarzMapOn_def {r : ℝ} {ω : ℂ → ℂ} :
    IsSchwarzMapOn r ω ↔
      0 < r ∧ DifferentiableOn ℂ ω (ball 0 r) ∧ MapsTo ω (ball 0 r) (ball 0 r) ∧ ω 0 = 0 :=
  Iff.rfl

/-- Characterization of `IsSchwarzMapOn`. -/
@[simp, grind =]
lemma isSchwarzMapOn_iff {r : ℝ} {ω : ℂ → ℂ} :
    IsSchwarzMapOn r ω ↔
      0 < r ∧ DifferentiableOn ℂ ω (ball 0 r) ∧ MapsTo ω (ball 0 r) (ball 0 r) ∧ ω 0 = 0 :=
  Iff.rfl

/-- On `r = 1`, `IsSchwarzMapOn 1` coincides with `Complex.IsSchwarzMap`. -/
lemma isSchwarzMapOn_one_iff {ω : ℂ → ℂ} : IsSchwarzMapOn 1 ω ↔ IsSchwarzMap ω := by
  rw [isSchwarzMapOn_iff, isSchwarzMap_iff]
  simp [zero_lt_one]

/-- Univalent (holomorphic and injective) functions on an open set `U ⊆ ℂ`. -/
def IsUnivalentOn (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ InjOn f U

/-- Definitional unfolding of `IsUnivalentOn`. -/
lemma isUnivalentOn_def {f : ℂ → ℂ} {U : Set ℂ} :
    IsUnivalentOn f U ↔ DifferentiableOn ℂ f U ∧ InjOn f U :=
  Iff.rfl

/-- Characterization of `IsUnivalentOn`. -/
@[simp, grind =]
lemma isUnivalentOn_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsUnivalentOn f U ↔ DifferentiableOn ℂ f U ∧ InjOn f U :=
  Iff.rfl

/-- The class $\mathcal{U}$ of univalent (analytic and one-to-one) functions on
`Metric.ball 0 1`. -/
def IsUnivalent (f : ℂ → ℂ) : Prop :=
  IsUnivalentOn f (ball 0 1)

/-- Definitional unfolding of `IsUnivalent`. -/
lemma isUnivalent_def {f : ℂ → ℂ} :
    IsUnivalent f ↔ DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) :=
  Iff.rfl

/-- Characterization of `IsUnivalent`. -/
@[simp, grind =]
lemma isUnivalent_iff {f : ℂ → ℂ} :
    IsUnivalent f ↔ DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) :=
  Iff.rfl

/-- For `f` holomorphic on `Metric.ball 0 1` and `g ∈ IsUnivalent`, `f` is subordinate to `g` if
and only if `f 0 = g 0` and `f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1`. -/
theorem isSubordinate_iff_of_isUnivalent {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : IsUnivalent g) :
    IsSubordinate f g ↔ f 0 = g 0 ∧ f '' ball 0 1 ⊆ g '' ball 0 1 :=
  Complex.isSubordinate_iff_of_injOn hf hg.1 hg.2

end AnalyticClasses

/-! ### Canonical representation and Wirtinger calculus of `z |z|^{2β} h(z) conj(g(z))` -/

section RepresentationAndWirtinger

/-- Canonical log-harmonic representation `z ↦ z * (‖z‖ : ℂ) ^ (2 * β) * h z * conj (g z)`. -/
noncomputable def logHarmonicRep (β : ℂ) (h g : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * ((‖z‖ : ℂ) ^ (2 * β)) * h z * conj (g z)

/-- Pointwise evaluation of `logHarmonicRep`. -/
@[simp, grind =]
lemma logHarmonicRep_apply (β : ℂ) (h g : ℂ → ℂ) (z : ℂ) :
    logHarmonicRep β h g z = z * ((‖z‖ : ℂ) ^ (2 * β)) * h z * conj (g z) := by
  rw [logHarmonicRep]

/-- Definitional unfolding of `logHarmonicRep`. -/
lemma logHarmonicRep_def (β : ℂ) (h g : ℂ → ℂ) :
    logHarmonicRep β h g = fun z ↦ z * ((‖z‖ : ℂ) ^ (2 * β)) * h z * conj (g z) := by
  ext z
  exact logHarmonicRep_apply β h g z

/-- Every canonical representation vanishes at `0`. -/
lemma logHarmonicRep_zero (β : ℂ) (h g : ℂ → ℂ) : logHarmonicRep β h g 0 = 0 := by
  simp [logHarmonicRep_apply]

/-- For `z ≠ 0`, `((‖z‖ : ℂ) ^ (2 * β)) ≠ 0`. -/
lemma norm_cpow_ne_zero (β : ℂ) {z : ℂ} (hz : z ≠ 0) : ((‖z‖ : ℂ) ^ (2 * β)) ≠ 0 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz_pos.ne')]
  exact exp_ne_zero _

/-- For `z ≠ 0`, `logHarmonicRep β h g z ≠ 0` if and only if `h z ≠ 0 ∧ g z ≠ 0`. -/
lemma logHarmonicRep_ne_zero_iff (β : ℂ) {h g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    logHarmonicRep β h g z ≠ 0 ↔ h z ≠ 0 ∧ g z ≠ 0 := by
  rw [logHarmonicRep_apply]
  simp [hz, norm_cpow_ne_zero β hz, mul_eq_zero]

/-- Continuity at `z = 0` of `logHarmonicRep β h g` when `-1 / 2 < β.re` and `h, g` are continuous
at `0`. -/
theorem continuousAt_logHarmonicRep_zero {β : ℂ} (hβ : -1 / 2 < β.re) {h g : ℂ → ℂ}
    (hh : ContinuousAt h 0) (hg : ContinuousAt g 0) :
    ContinuousAt (logHarmonicRep β h g) 0 := by
  have hexp_pos : 0 < 1 + 2 * β.re := by linarith
  have hrpow : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (1 + 2 * β.re)) (𝓝 0) (𝓝 0) := by
    have ht0 : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto
    have hpow0 : ContinuousAt (fun t : ℝ ↦ t ^ (1 + 2 * β.re)) 0 :=
      Real.continuousAt_rpow_const 0 (1 + 2 * β.re) (Or.inr hexp_pos.le)
    have hcomp := hpow0.tendsto.comp ht0
    simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using hcomp
  have hpref : Tendsto (fun z : ℂ ↦ z * ((‖z‖ : ℂ) ^ (2 * β))) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) hrpow
    by_cases hz : z = 0
    · simp [hz, Real.zero_rpow hexp_pos.ne']
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hnorm_cpow : ‖((‖z‖ : ℂ) ^ (2 * β))‖ = ‖z‖ ^ (2 * β.re) := by
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz_pos.ne'), Complex.norm_exp]
        have hlog : Complex.log (‖z‖ : ℂ) = ((Real.log ‖z‖ : ℝ) : ℂ) :=
          (Complex.ofReal_log (norm_nonneg z)).symm
        rw [hlog, Real.rpow_def_of_pos hz_pos]
        congr 1
        simp [mul_comm]
      rw [norm_mul, hnorm_cpow]
      have hmul : ‖z‖ * ‖z‖ ^ (2 * β.re) = ‖z‖ ^ (1 + 2 * β.re) := by
        calc ‖z‖ * ‖z‖ ^ (2 * β.re)
            = ‖z‖ ^ (1 : ℝ) * ‖z‖ ^ (2 * β.re) := by rw [Real.rpow_one]
          _ = ‖z‖ ^ (1 + 2 * β.re) := (Real.rpow_add hz_pos 1 (2 * β.re)).symm
      exact hmul.le
  have hprod : Tendsto (logHarmonicRep β h g) (𝓝 0) (𝓝 (0 * h 0 * conj (g 0))) := by
    rw [logHarmonicRep_def]
    exact (hpref.mul hh.tendsto).mul (continuous_conj.continuousAt.comp hg).tendsto
  simpa [ContinuousAt, logHarmonicRep_zero] using hprod

private lemma hasFDerivAt_normSq_real (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  have hre := Complex.reCLM.hasFDerivAt (x := z)
  have him := Complex.imCLM.hasFDerivAt (x := z)
  have hsum := (hre.mul hre).add (him.mul him)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
  · simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  · ext v
    simp
    ring

private lemma hasFDerivAt_log_normSq_real {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((‖z‖ ^ 2)⁻¹ •
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM))) z := by
  have hpos : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h1 := (Real.hasDerivAt_log hpos).comp_hasFDerivAt z (hasFDerivAt_normSq_real z)
  exact Complex.ofRealCLM.hasFDerivAt.comp z h1

private lemma norm_cpow_eventuallyEq_exp_log (β : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (fun w : ℂ ↦ ((‖w‖ : ℂ) ^ (2 * β))) =ᶠ[𝓝 z]
      fun w : ℂ ↦ Complex.exp (β * ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)) := by
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hw_pos.ne')]
  have hlog : Complex.log (‖w‖ : ℂ) = ((Real.log ‖w‖ : ℝ) : ℂ) :=
    (Complex.ofReal_log (norm_nonneg w)).symm
  have hlog2 : Real.log (‖w‖ ^ 2) = 2 * Real.log ‖w‖ := by
    rw [Real.log_pow]; norm_num
  rw [hlog, hlog2, ofReal_mul, ofReal_ofNat]
  congr 1
  ring

private lemma differentiableAt_norm_cpow_real (β : ℂ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun w : ℂ ↦ ((‖w‖ : ℂ) ^ (2 * β))) z := by
  have hev := norm_cpow_eventuallyEq_exp_log β hz
  have hlogd : DifferentiableAt ℝ (fun w : ℂ ↦ ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)) z :=
    (hasFDerivAt_log_normSq_real hz).differentiableAt
  have hexp_at : DifferentiableAt ℂ Complex.exp (β * ((Real.log (‖z‖ ^ 2) : ℝ) : ℂ)) :=
    Complex.differentiableAt_exp
  have hexp : DifferentiableAt ℝ
      (fun w : ℂ ↦ Complex.exp (β * ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ))) z :=
    (hexp_at.restrictScalars ℝ).comp z ((differentiableAt_const (𝕜 := ℝ) β).mul hlogd)
  exact hexp.congr_of_eventuallyEq hev

private lemma planarWirtingerDeriv_log_normSq {z : ℂ} (hz : z ≠ 0) :
    planarWirtingerDeriv (fun w : ℂ ↦ ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)) z = z⁻¹ := by
  rw [planarWirtingerDeriv_eq_fderiv, (hasFDerivAt_log_normSq_real hz).fderiv]
  have hns : ((‖z‖ : ℂ) ^ 2) = z * conj z := by
    rw [← ofReal_pow, ← Complex.normSq_eq_norm_sq, mul_conj]
  have hcz : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  have hc : (((2 * z.re / ‖z‖ ^ 2 : ℝ) : ℂ) - I * ((2 * z.im / ‖z‖ ^ 2 : ℝ) : ℂ)) =
      (2 : ℂ) * conj z / (z * conj z) := by
    rw [← hns]
    apply Complex.ext
    · simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]; ring
  have h1 : (Complex.ofRealCLM.comp ((‖z‖ ^ 2)⁻¹ •
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM))) 1 =
      ((2 * z.re / ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp [div_eq_mul_inv, mul_comm]
  have hI : (Complex.ofRealCLM.comp ((‖z‖ ^ 2)⁻¹ •
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM))) I =
      ((2 * z.im / ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp [div_eq_mul_inv, mul_comm]
  rw [h1, hI, hc]
  field_simp [hz, hcz]

private lemma planarWirtingerDerivBar_log_normSq {z : ℂ} (hz : z ≠ 0) :
    planarWirtingerDerivBar (fun w : ℂ ↦ ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)) z = (conj z)⁻¹ := by
  rw [planarWirtingerDerivBar_eq_fderiv, (hasFDerivAt_log_normSq_real hz).fderiv]
  have hns : ((‖z‖ : ℂ) ^ 2) = z * conj z := by
    rw [← ofReal_pow, ← Complex.normSq_eq_norm_sq, mul_conj]
  have hcz : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  have hc : (((2 * z.re / ‖z‖ ^ 2 : ℝ) : ℂ) + I * ((2 * z.im / ‖z‖ ^ 2 : ℝ) : ℂ)) =
      (2 : ℂ) * z / (z * conj z) := by
    rw [← hns]
    apply Complex.ext <;> simp [div_eq_mul_inv]
  have h1 : (Complex.ofRealCLM.comp ((‖z‖ ^ 2)⁻¹ •
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM))) 1 =
      ((2 * z.re / ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp [div_eq_mul_inv, mul_comm]
  have hI : (Complex.ofRealCLM.comp ((‖z‖ ^ 2)⁻¹ •
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM))) I =
      ((2 * z.im / ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp [div_eq_mul_inv, mul_comm]
  rw [h1, hI, hc]
  field_simp [hz, hcz]

private lemma planarWirtingerDeriv_norm_cpow (β : ℂ) {z : ℂ} (hz : z ≠ 0) :
    planarWirtingerDeriv (fun w : ℂ ↦ ((‖w‖ : ℂ) ^ (2 * β))) z =
      β * ((‖z‖ : ℂ) ^ (2 * β)) / z := by
  let L : ℂ → ℂ := fun w ↦ ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)
  have hev : (fun w : ℂ ↦ ((‖w‖ : ℂ) ^ (2 * β))) =ᶠ[𝓝 z] fun w ↦ Complex.exp (β * L w) :=
    norm_cpow_eventuallyEq_exp_log β hz
  have hL_at : DifferentiableAt ℝ L z := (hasFDerivAt_log_normSq_real hz).differentiableAt
  have hchain : planarWirtingerDeriv (fun w ↦ Complex.exp (β * L w)) z =
      Complex.exp (β * L z) * planarWirtingerDeriv (fun w ↦ β * L w) z := by
    have h0 := planarWirtingerDeriv_comp_of_differentiableAt_left (g := Complex.exp)
      (F := fun w ↦ β * L w) Complex.differentiableAt_exp
      ((differentiableAt_const (𝕜 := ℝ) β).mul hL_at)
    simpa [Function.comp_def, Complex.deriv_exp] using h0
  have hmul_β : planarWirtingerDeriv (fun w ↦ β * L w) z = β * planarWirtingerDeriv L z := by
    change TauCeti.wirtingerDeriv (fun w ↦ β • L w) z 1 = _
    rw [TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const β) hL_at 1]
    simp [planarWirtingerDeriv_apply]
  have hself : Complex.exp (β * L z) = ((‖z‖ : ℂ) ^ (2 * β)) := (hev.self_of_nhds).symm
  rw [hev.planarWirtingerDeriv, hchain, hmul_β, planarWirtingerDeriv_log_normSq hz, hself]
  ring

private lemma planarWirtingerDerivBar_norm_cpow (β : ℂ) {z : ℂ} (hz : z ≠ 0) :
    planarWirtingerDerivBar (fun w : ℂ ↦ ((‖w‖ : ℂ) ^ (2 * β))) z =
      β * ((‖z‖ : ℂ) ^ (2 * β)) / conj z := by
  let L : ℂ → ℂ := fun w ↦ ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)
  have hev : (fun w : ℂ ↦ ((‖w‖ : ℂ) ^ (2 * β))) =ᶠ[𝓝 z] fun w ↦ Complex.exp (β * L w) :=
    norm_cpow_eventuallyEq_exp_log β hz
  have hL_at : DifferentiableAt ℝ L z := (hasFDerivAt_log_normSq_real hz).differentiableAt
  have hchain : planarWirtingerDerivBar (fun w ↦ Complex.exp (β * L w)) z =
      Complex.exp (β * L z) * planarWirtingerDerivBar (fun w ↦ β * L w) z := by
    have h0 := planarWirtingerDerivBar_comp_of_differentiableAt_left (g := Complex.exp)
      (F := fun w ↦ β * L w) Complex.differentiableAt_exp
      ((differentiableAt_const (𝕜 := ℝ) β).mul hL_at)
    simpa [Function.comp_def, Complex.deriv_exp] using h0
  have hmul_β : planarWirtingerDerivBar (fun w ↦ β * L w) z =
      β * planarWirtingerDerivBar L z := by
    change TauCeti.conjWirtingerDeriv (fun w ↦ β • L w) z 1 = _
    rw [TauCeti.conjWirtingerDeriv_smul_apply (differentiableAt_const β) hL_at 1]
    simp [planarWirtingerDerivBar_apply]
  have hself : Complex.exp (β * L z) = ((‖z‖ : ℂ) ^ (2 * β)) := (hev.self_of_nhds).symm
  rw [hev.planarWirtingerDerivBar, hchain, hmul_β, planarWirtingerDerivBar_log_normSq hz, hself]
  ring

private lemma planarWirtingerDeriv_mul {u v : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    planarWirtingerDeriv (fun w ↦ u w * v w) z =
      planarWirtingerDeriv u z * v z + u z * planarWirtingerDeriv v z := by
  change TauCeti.wirtingerDeriv (fun w ↦ u w • v w) z 1 = _
  rw [TauCeti.wirtingerDeriv_smul_apply hu hv 1]
  simp only [planarWirtingerDeriv_apply, smul_eq_mul]
  ring

private lemma planarWirtingerDerivBar_mul {u v : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    planarWirtingerDerivBar (fun w ↦ u w * v w) z =
      planarWirtingerDerivBar u z * v z + u z * planarWirtingerDerivBar v z := by
  change TauCeti.conjWirtingerDeriv (fun w ↦ u w • v w) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_smul_apply hu hv 1]
  simp only [planarWirtingerDerivBar_apply, smul_eq_mul]
  ring

private lemma differentiableAt_conj_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℝ (fun w ↦ conj (g w)) z :=
  conjCLE.differentiableAt.comp z (hg.restrictScalars ℝ)

private lemma planarWirtingerDeriv_conj_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    planarWirtingerDeriv (fun w ↦ conj (g w)) z = 0 := by
  have hconj : DifferentiableAt ℝ (conj : ℂ → ℂ) (g z) := conjCLE.differentiableAt
  have h0 := planarWirtingerDeriv_comp (g := (conj : ℂ → ℂ)) (F := g) hconj
    (hg.restrictScalars ℝ)
  simpa [Function.comp_def, planarWirtingerDeriv_conj,
    planarWirtingerDerivBar_of_differentiableAt hg] using h0

private lemma planarWirtingerDerivBar_conj_comp {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) :
    planarWirtingerDerivBar (fun w ↦ conj (g w)) z = conj (deriv g z) := by
  have hconj : DifferentiableAt ℝ (conj : ℂ → ℂ) (g z) := conjCLE.differentiableAt
  have h0 := planarWirtingerDerivBar_comp (g := (conj : ℂ → ℂ)) (F := g) hconj
    (hg.restrictScalars ℝ)
  simpa [Function.comp_def, planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj,
    planarWirtingerDeriv_of_differentiableAt hg] using h0

/-- Real differentiability of `logHarmonicRep β h g` at every nonzero `z` where `h` and `g` are
complex differentiable. -/
theorem differentiableAt_real_logHarmonicRep (β : ℂ) {h g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℝ (logHarmonicRep β h g) z := by
  rw [logHarmonicRep_def]
  have hz_r : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
  have hp_r : DifferentiableAt ℝ (fun w : ℂ ↦ ((‖w‖ : ℂ) ^ (2 * β))) z :=
    differentiableAt_norm_cpow_real β hz
  have hh_r : DifferentiableAt ℝ h z := hh.restrictScalars ℝ
  have hgc_r : DifferentiableAt ℝ (fun w ↦ conj (g w)) z := differentiableAt_conj_comp hg
  exact ((hz_r.mul hp_r).mul hh_r).mul hgc_r

/-- Exact formula for `planarWirtingerDeriv (logHarmonicRep β h g) z` at `z ≠ 0`. -/
theorem planarWirtingerDeriv_logHarmonicRep (β : ℂ) {h g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    planarWirtingerDeriv (logHarmonicRep β h g) z =
      ((‖z‖ : ℂ) ^ (2 * β)) * conj (g z) * ((1 + β) * h z + z * deriv h z) := by
  rw [logHarmonicRep_def]
  have hz_r : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
  have hp_r : DifferentiableAt ℝ (fun w : ℂ ↦ ((‖w‖ : ℂ) ^ (2 * β))) z :=
    differentiableAt_norm_cpow_real β hz
  have hzp_r : DifferentiableAt ℝ (fun w : ℂ ↦ w * ((‖w‖ : ℂ) ^ (2 * β))) z := hz_r.mul hp_r
  have hh_r : DifferentiableAt ℝ h z := hh.restrictScalars ℝ
  have hzph_r : DifferentiableAt ℝ (fun w : ℂ ↦ w * ((‖w‖ : ℂ) ^ (2 * β)) * h w) z :=
    hzp_r.mul hh_r
  have hgc_r : DifferentiableAt ℝ (fun w ↦ conj (g w)) z := differentiableAt_conj_comp hg
  have h1 : planarWirtingerDeriv (fun w : ℂ ↦ w * ((‖w‖ : ℂ) ^ (2 * β))) z =
      (1 + β) * ((‖z‖ : ℂ) ^ (2 * β)) := by
    rw [planarWirtingerDeriv_mul hz_r hp_r, planarWirtingerDeriv_id,
      planarWirtingerDeriv_norm_cpow β hz]
    field_simp [hz]
  have h2 : planarWirtingerDeriv (fun w : ℂ ↦ w * ((‖w‖ : ℂ) ^ (2 * β)) * h w) z =
      ((‖z‖ : ℂ) ^ (2 * β)) * ((1 + β) * h z + z * deriv h z) := by
    rw [planarWirtingerDeriv_mul hzp_r hh_r, h1, planarWirtingerDeriv_of_differentiableAt hh]
    ring
  have h3 : planarWirtingerDeriv (fun w ↦ w * ((‖w‖ : ℂ) ^ (2 * β)) * h w * conj (g w)) z =
      planarWirtingerDeriv (fun w : ℂ ↦ w * ((‖w‖ : ℂ) ^ (2 * β)) * h w) z * conj (g z) +
      (z * ((‖z‖ : ℂ) ^ (2 * β)) * h z) * planarWirtingerDeriv (fun w ↦ conj (g w)) z :=
    planarWirtingerDeriv_mul hzph_r hgc_r
  rw [h3, h2, planarWirtingerDeriv_conj_comp hg]
  ring

/-- Exact formula for `planarWirtingerDerivBar (logHarmonicRep β h g) z` at `z ≠ 0`. -/
theorem planarWirtingerDerivBar_logHarmonicRep (β : ℂ) {h g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    planarWirtingerDerivBar (logHarmonicRep β h g) z =
      z * ((‖z‖ : ℂ) ^ (2 * β)) * h z *
        (β * conj (g z) / conj z + conj (deriv g z)) := by
  rw [logHarmonicRep_def]
  have hz_r : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
  have hp_r : DifferentiableAt ℝ (fun w : ℂ ↦ ((‖w‖ : ℂ) ^ (2 * β))) z :=
    differentiableAt_norm_cpow_real β hz
  have hzp_r : DifferentiableAt ℝ (fun w : ℂ ↦ w * ((‖w‖ : ℂ) ^ (2 * β))) z := hz_r.mul hp_r
  have hh_r : DifferentiableAt ℝ h z := hh.restrictScalars ℝ
  have hzph_r : DifferentiableAt ℝ (fun w : ℂ ↦ w * ((‖w‖ : ℂ) ^ (2 * β)) * h w) z :=
    hzp_r.mul hh_r
  have hgc_r : DifferentiableAt ℝ (fun w ↦ conj (g w)) z := differentiableAt_conj_comp hg
  have h1 : planarWirtingerDerivBar (fun w : ℂ ↦ w * ((‖w‖ : ℂ) ^ (2 * β))) z =
      z * β * ((‖z‖ : ℂ) ^ (2 * β)) / conj z := by
    rw [planarWirtingerDerivBar_mul hz_r hp_r, planarWirtingerDerivBar_id,
      planarWirtingerDerivBar_norm_cpow β hz]
    ring
  have h2 : planarWirtingerDerivBar (fun w : ℂ ↦ w * ((‖w‖ : ℂ) ^ (2 * β)) * h w) z =
      z * β * ((‖z‖ : ℂ) ^ (2 * β)) / conj z * h z := by
    rw [planarWirtingerDerivBar_mul hzp_r hh_r, h1,
      planarWirtingerDerivBar_of_differentiableAt hh]
    ring
  have h3 : planarWirtingerDerivBar (fun w ↦ w * ((‖w‖ : ℂ) ^ (2 * β)) * h w * conj (g w)) z =
      planarWirtingerDerivBar (fun w : ℂ ↦ w * ((‖w‖ : ℂ) ^ (2 * β)) * h w) z * conj (g z) +
      (z * ((‖z‖ : ℂ) ^ (2 * β)) * h z) * planarWirtingerDerivBar (fun w ↦ conj (g w)) z :=
    planarWirtingerDerivBar_mul hzph_r hgc_r
  rw [h3, h2, planarWirtingerDerivBar_conj_comp hg]
  ring

/-- Radial holomorphic Wirtinger ratio identity:
`z * f_z / f = 1 + β + z * h'(z) / h(z)` at nonzero `z`. -/
theorem planarWirtingerDeriv_logHarmonicRep_div (β : ℂ) {h g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z)
    (hhz : h z ≠ 0) (hgz : g z ≠ 0) :
    z * planarWirtingerDeriv (logHarmonicRep β h g) z / logHarmonicRep β h g z =
      1 + β + z * deriv h z / h z := by
  rw [planarWirtingerDeriv_logHarmonicRep β hz hh hg, logHarmonicRep_apply]
  have hpow : ((‖z‖ : ℂ) ^ (2 * β)) ≠ 0 := norm_cpow_ne_zero β hz
  have hgc : conj (g z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hgz
  field_simp [hz, hpow, hhz, hgc]

/-- Radial antiholomorphic Wirtinger ratio identity:
`\bar z * f_{\bar z} / f = β + \bar z * conj(g'(z) / g(z))` at nonzero `z`. -/
theorem planarWirtingerDerivBar_logHarmonicRep_div (β : ℂ) {h g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z)
    (hhz : h z ≠ 0) (hgz : g z ≠ 0) :
    conj z * planarWirtingerDerivBar (logHarmonicRep β h g) z / logHarmonicRep β h g z =
      β + conj (z * deriv g z / g z) := by
  rw [planarWirtingerDerivBar_logHarmonicRep β hz hh hg, logHarmonicRep_apply]
  have hpow : ((‖z‖ : ℂ) ^ (2 * β)) ≠ 0 := norm_cpow_ne_zero β hz
  have hcz : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  have hgc : conj (g z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hgz
  simp only [map_div₀, map_mul]
  field_simp [hz, hpow, hhz, hcz, hgc]

/-- Angular logarithmic-derivative ratio identity:
`(z f_z - \bar z f_{\bar z}) / f = 1 + z h'/h - conj(z g'/g)` at nonzero `z`. -/
theorem logHarmonic_radial_deriv_ratio (β : ℂ) {h g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z)
    (hhz : h z ≠ 0) (hgz : g z ≠ 0) :
    (z * planarWirtingerDeriv (logHarmonicRep β h g) z -
        conj z * planarWirtingerDerivBar (logHarmonicRep β h g) z) / logHarmonicRep β h g z =
      1 + z * deriv h z / h z - conj (z * deriv g z / g z) := by
  rw [sub_div, planarWirtingerDeriv_logHarmonicRep_div β hz hh hg hhz hgz,
    planarWirtingerDerivBar_logHarmonicRep_div β hz hh hg hhz hgz]
  ring

/-- Real part of the angular logarithmic-derivative ratio:
`Re((z f_z - \bar z f_{\bar z}) / f) = 1 + Re(z h'/h - z g'/g)`. -/
theorem re_logHarmonic_radial_deriv_ratio (β : ℂ) {h g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z)
    (hhz : h z ≠ 0) (hgz : g z ≠ 0) :
    ((z * planarWirtingerDeriv (logHarmonicRep β h g) z -
        conj z * planarWirtingerDerivBar (logHarmonicRep β h g) z) / logHarmonicRep β h g z).re =
      1 + (z * deriv h z / h z - z * deriv g z / g z).re := by
  rw [logHarmonic_radial_deriv_ratio β hz hh hg hhz hgz]
  simp only [add_re, one_re, sub_re, conj_re]
  ring

end RepresentationAndWirtinger

/-! ### Log-harmonic PDE, Jacobian formula, and starlike class $\mathcal{S}^*_{LH}(\alpha)$ -/

section LogHarmonicAndStarlike

/-- A mapping `f : ℂ → ℂ` satisfies the nonlinear elliptic log-harmonic PDE with dilatation `w` on
`U ⊆ ℂ` if at every `z ∈ U`, `f` is `ℝ`-differentiable, `f z ≠ 0`, and
`conj (f_{\bar z}(z)) / conj (f z) = w z * (f_z(z) / f z)`. -/
def SatisfiesLogHarmonicEqOn (f w : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, DifferentiableAt ℝ f z ∧ f z ≠ 0 ∧
    conj (planarWirtingerDerivBar f z) / conj (f z) = w z * (planarWirtingerDeriv f z / f z)

/-- Definitional unfolding of `SatisfiesLogHarmonicEqOn`. -/
lemma satisfiesLogHarmonicEqOn_def {f w : ℂ → ℂ} {U : Set ℂ} :
    SatisfiesLogHarmonicEqOn f w U ↔
      ∀ z ∈ U, DifferentiableAt ℝ f z ∧ f z ≠ 0 ∧
        conj (planarWirtingerDerivBar f z) / conj (f z) = w z * (planarWirtingerDeriv f z / f z) :=
  Iff.rfl

/-- Pointwise characterization of `SatisfiesLogHarmonicEqOn`. -/
@[simp, grind =]
lemma satisfiesLogHarmonicEqOn_iff {f w : ℂ → ℂ} {U : Set ℂ} :
    SatisfiesLogHarmonicEqOn f w U ↔
      ∀ z ∈ U, DifferentiableAt ℝ f z ∧ f z ≠ 0 ∧
        conj (planarWirtingerDerivBar f z) / conj (f z) = w z * (planarWirtingerDeriv f z / f z) :=
  Iff.rfl

/-- A mapping `f : ℂ → ℂ` is *log-harmonic on `Metric.ball 0 r`* (`0 < r`) if there exists
`w ∈ IsUnitBallMapOn r` satisfying the log-harmonic PDE on `Metric.ball 0 r \ {0}`. -/
def IsLogHarmonicOn (r : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ w : ℂ → ℂ, IsUnitBallMapOn r w ∧ SatisfiesLogHarmonicEqOn f w (ball 0 r \ {0})

/-- Definitional unfolding of `IsLogHarmonicOn`. -/
lemma isLogHarmonicOn_def {r : ℝ} {f : ℂ → ℂ} :
    IsLogHarmonicOn r f ↔
      ∃ w : ℂ → ℂ, IsUnitBallMapOn r w ∧ SatisfiesLogHarmonicEqOn f w (ball 0 r \ {0}) :=
  Iff.rfl

/-- Characterization of `IsLogHarmonicOn`. -/
@[simp, grind =]
lemma isLogHarmonicOn_iff {r : ℝ} {f : ℂ → ℂ} :
    IsLogHarmonicOn r f ↔
      ∃ w : ℂ → ℂ, IsUnitBallMapOn r w ∧ SatisfiesLogHarmonicEqOn f w (ball 0 r \ {0}) :=
  Iff.rfl

/-- A mapping `f : ℂ → ℂ` is *log-harmonic on `Δ = Metric.ball 0 1`* if there exists
`w ∈ IsUnitBallMap` (`\mathcal{B}(Δ)`) solving the log-harmonic PDE on `Δ \ {0}`. -/
def IsLogHarmonic (f : ℂ → ℂ) : Prop :=
  ∃ w : ℂ → ℂ, IsUnitBallMap w ∧ SatisfiesLogHarmonicEqOn f w (ball 0 1 \ {0})

/-- Definitional unfolding of `IsLogHarmonic`. -/
lemma isLogHarmonic_def {f : ℂ → ℂ} :
    IsLogHarmonic f ↔
      ∃ w : ℂ → ℂ, IsUnitBallMap w ∧ SatisfiesLogHarmonicEqOn f w (ball 0 1 \ {0}) :=
  Iff.rfl

/-- Characterization of `IsLogHarmonic`. -/
@[simp, grind =]
lemma isLogHarmonic_iff {f : ℂ → ℂ} :
    IsLogHarmonic f ↔
      ∃ w : ℂ → ℂ, IsUnitBallMap w ∧ SatisfiesLogHarmonicEqOn f w (ball 0 1 \ {0}) :=
  Iff.rfl

/-- On `r = 1`, `IsLogHarmonicOn 1 f` coincides with `IsLogHarmonic f`. -/
lemma isLogHarmonicOn_one_iff {f : ℂ → ℂ} : IsLogHarmonicOn 1 f ↔ IsLogHarmonic f := by
  simp [IsLogHarmonicOn, IsLogHarmonic]

/-- Complex Jacobian identity for log-harmonic mappings: under `SatisfiesLogHarmonicEqOn f w U`,
the complex Jacobian equals `|f_z(z)|^2 * (1 - |w(z)|^2)` at every `z ∈ U`. -/
theorem complexJacobian_eq_mul_one_sub_norm_sq {f w : ℂ → ℂ} {U : Set ℂ}
    (hf : SatisfiesLogHarmonicEqOn f w U) {z : ℂ} (hz : z ∈ U) :
    complexJacobian f z = ‖planarWirtingerDeriv f z‖ ^ 2 * (1 - ‖w z‖ ^ 2) := by
  obtain ⟨_, hfz, hpde⟩ := hf z hz
  have hnorm_eq : ‖planarWirtingerDerivBar f z‖ = ‖w z‖ * ‖planarWirtingerDeriv f z‖ := by
    have hnorm := congrArg norm hpde
    rw [norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, norm_div] at hnorm
    have hfpos : 0 < ‖f z‖ := norm_pos_iff.mpr hfz
    field_simp [hfpos.ne'] at hnorm
    exact hnorm
  rw [complexJacobian_apply, hnorm_eq, mul_pow]
  ring

/-- Under the log-harmonic PDE with `‖w z‖ < 1` and `planarWirtingerDeriv f z ≠ 0`, the complex
Jacobian `complexJacobian f z` is strictly positive. -/
theorem complexJacobian_pos_of_satisfiesLogHarmonicEqOn {f w : ℂ → ℂ} {U : Set ℂ}
    (hf : SatisfiesLogHarmonicEqOn f w U) {z : ℂ} (hz : z ∈ U) (hw : ‖w z‖ < 1)
    (hfz : planarWirtingerDeriv f z ≠ 0) : 0 < complexJacobian f z := by
  rw [complexJacobian_eq_mul_one_sub_norm_sq hf hz]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hfz)) (by nlinarith [norm_nonneg (w z)])

/-- Under the log-harmonic PDE with `‖w z‖ < 1` and nonvanishing `f_z` on `U`, `f` is
sense-preserving on `U`. -/
theorem isSensePreservingOn_of_satisfiesLogHarmonicEqOn {f w : ℂ → ℂ} {U : Set ℂ}
    (hf : SatisfiesLogHarmonicEqOn f w U) (hw : ∀ z ∈ U, ‖w z‖ < 1)
    (hfz : ∀ z ∈ U, planarWirtingerDeriv f z ≠ 0) : IsSensePreservingOn f U := by
  rw [isSensePreservingOn_iff_complexJacobian_pos]
  exact fun z hz ↦ complexJacobian_pos_of_satisfiesLogHarmonicEqOn hf hz (hw z hz) (hfz z hz)

/-- Every log-harmonic mapping of the form `logHarmonicRep β h g` with `h 0 ≠ 0` and `g 0 ≠ 0`
has nonvanishing factors `h` and `g` on all of `Metric.ball 0 r`. -/
theorem isLogHarmonicOn_nonvanishing_factors {r : ℝ} {β : ℂ} {h g : ℂ → ℂ}
    (hf : IsLogHarmonicOn r (logHarmonicRep β h g)) (hh0 : h 0 ≠ 0) (hg0 : g 0 ≠ 0) :
    ∀ z ∈ ball (0 : ℂ) r, h z ≠ 0 ∧ g z ≠ 0 := by
  obtain ⟨w, _, hw⟩ := hf
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0; exact ⟨hh0, hg0⟩
  · have hne := (hw z ⟨hz, hz0⟩).2.1
    exact (logHarmonicRep_ne_zero_iff β hz0).mp hne

/-- Every log-harmonic mapping of the form `logHarmonicRep β h g` on `Δ` with `h 0 ≠ 0` and
`g 0 ≠ 0` has nonvanishing factors `h` and `g` on `Metric.ball 0 1`. -/
theorem isLogHarmonic_nonvanishing_factors {β : ℂ} {h g : ℂ → ℂ}
    (hf : IsLogHarmonic (logHarmonicRep β h g)) (hh0 : h 0 ≠ 0) (hg0 : g 0 ≠ 0) :
    ∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0 ∧ g z ≠ 0 :=
  isLogHarmonicOn_nonvanishing_factors (isLogHarmonicOn_one_iff.mpr hf) hh0 hg0

/-- Multiplicative dilatation identity: if `logHarmonicRep β h g` solves the log-harmonic PDE
with dilatation `w` at `z ≠ 0`, then
`w z * (1 + β + z * h'(z) / h(z)) = conj β + z * g'(z) / g(z)`. -/
theorem logHarmonic_dilatation_mul_eq {β : ℂ} {h g w : ℂ → ℂ} {U : Set ℂ}
    (hf : SatisfiesLogHarmonicEqOn (logHarmonicRep β h g) w U) {z : ℂ} (hz_mem : z ∈ U)
    (hz : z ≠ 0) (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    w z * (1 + β + z * deriv h z / h z) = conj β + z * deriv g z / g z := by
  obtain ⟨_, hfz, hpde⟩ := hf z hz_mem
  obtain ⟨hhz, hgz⟩ := (logHarmonicRep_ne_zero_iff β hz).mp hfz
  have h1 : z * (conj (planarWirtingerDerivBar (logHarmonicRep β h g) z) /
      conj (logHarmonicRep β h g z)) = conj β + z * deriv g z / g z := by
    have hdbar := planarWirtingerDerivBar_logHarmonicRep_div β hz hh hg hhz hgz
    have hconj := congrArg conj hdbar
    simp only [map_div₀, map_mul, map_add, conj_conj] at hconj
    rw [mul_div_assoc', hconj]
  have h2 : z * (planarWirtingerDeriv (logHarmonicRep β h g) z / logHarmonicRep β h g z) =
      1 + β + z * deriv h z / h z := by
    rw [mul_div_assoc']
    exact planarWirtingerDeriv_logHarmonicRep_div β hz hh hg hhz hgz
  have hz_mul := congrArg (z * ·) hpde
  rw [h1, show z * (w z * (planarWirtingerDeriv (logHarmonicRep β h g) z /
      logHarmonicRep β h g z)) = w z * (z * (planarWirtingerDeriv (logHarmonicRep β h g) z /
      logHarmonicRep β h g z)) by ring, h2] at hz_mul
  exact hz_mul.symm

/-- Explicit dilatation quotient formula: whenever `1 + β + z * h'(z) / h(z) ≠ 0`,
`w z = (conj β + z * g'(z) / g(z)) / (1 + β + z * h'(z) / h(z))`. -/
theorem logHarmonic_dilatation_eq {β : ℂ} {h g w : ℂ → ℂ} {U : Set ℂ}
    (hf : SatisfiesLogHarmonicEqOn (logHarmonicRep β h g) w U) {z : ℂ} (hz_mem : z ∈ U)
    (hz : z ≠ 0) (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z)
    (hden : 1 + β + z * deriv h z / h z ≠ 0) :
    w z = (conj β + z * deriv g z / g z) / (1 + β + z * deriv h z / h z) :=
  eq_div_of_mul_eq hden (logHarmonic_dilatation_mul_eq hf hz_mem hz hh hg)

/-- Under `-1 / 2 < β.re`, `1 + β ≠ 0` and `‖conj β / (1 + β)‖ < 1`. -/
theorem norm_conj_div_one_add_lt_one {β : ℂ} (hβ : -1 / 2 < β.re) :
    1 + β ≠ 0 ∧ ‖conj β / (1 + β)‖ < 1 := by
  have hre : 0 < (1 + β).re := by simp only [add_re, one_re]; linarith
  have h1β : 1 + β ≠ 0 := fun h0 ↦ by
    have hr := congrArg re h0; simp only [zero_re] at hr; linarith
  refine ⟨h1β, ?_⟩
  rw [norm_div, Complex.norm_conj, div_lt_one (norm_pos_iff.mpr h1β)]
  have hsq : ‖β‖ ^ 2 < ‖1 + β‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im]
    linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Continuity recovery of the dilatation at the origin: if `logHarmonicRep β h g` solves
the log-harmonic PDE on `Metric.ball 0 r \ {0}` (`0 < r`) with `w` continuous at `0`, `h, g`
holomorphic on `Metric.ball 0 r`, `h 0 ≠ 0`, `g 0 ≠ 0`, and `-1 / 2 < β.re`, then
`w 0 = conj β / (1 + β)`. -/
theorem dilatation_at_zero_of_isLogHarmonic {r : ℝ} (hr : 0 < r) {β : ℂ} (hβ : -1 / 2 < β.re)
    {h g w : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 r))
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hh0 : h 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (hw_cont : ContinuousAt w 0)
    (hf : SatisfiesLogHarmonicEqOn (logHarmonicRep β h g) w (ball 0 r \ {0})) :
    w 0 = conj β / (1 + β) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hh_at : DifferentiableAt ℂ h 0 := hh.differentiableAt (isOpen_ball.mem_nhds h0_mem)
  have hg_at : DifferentiableAt ℂ g 0 := hg.differentiableAt (isOpen_ball.mem_nhds h0_mem)
  have hh_c : ContinuousAt h 0 := hh_at.continuousAt
  have hg_c : ContinuousAt g 0 := hg_at.continuousAt
  have hh'_c : ContinuousAt (deriv h) 0 :=
    ((hh.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
  have hg'_c : ContinuousAt (deriv g) 0 :=
    ((hg.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
  have h_lhs : Tendsto (fun z : ℂ ↦ w z * (1 + β + z * deriv h z / h z))
      (𝓝[≠] 0) (𝓝 (w 0 * (1 + β))) := by
    have hnum : Tendsto (fun z : ℂ ↦ 1 + β + z * deriv h z / h z) (𝓝 0) (𝓝 (1 + β)) := by
      have hdiv : Tendsto (fun z : ℂ ↦ z * deriv h z / h z) (𝓝 0) (𝓝 (0 * deriv h 0 / h 0)) :=
        ((continuousAt_id.mul hh'_c).tendsto).div hh_c.tendsto hh0
      simpa using (tendsto_const_nhds.add hdiv)
    exact (hw_cont.tendsto.mul hnum).mono_left nhdsWithin_le_nhds
  have h_rhs : Tendsto (fun z : ℂ ↦ conj β + z * deriv g z / g z)
      (𝓝[≠] 0) (𝓝 (conj β)) := by
    have hdiv : Tendsto (fun z : ℂ ↦ z * deriv g z / g z) (𝓝 0) (𝓝 (0 * deriv g 0 / g 0)) :=
      ((continuousAt_id.mul hg'_c).tendsto).div hg_c.tendsto hg0
    simpa using (tendsto_const_nhds.add hdiv).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ z : ℂ in 𝓝[≠] 0,
      w z * (1 + β + z * deriv h z / h z) = conj β + z * deriv g z / g z := by
    filter_upwards [nhdsWithin_mono (0 : ℂ) (fun _ hz ↦ hz)
      (inter_mem_nhdsWithin {0}ᶜ (isOpen_ball.mem_nhds h0_mem))] with z hz
    have hz0 : z ≠ 0 := hz.1
    have hz_ball : z ∈ ball (0 : ℂ) r := hz.2
    exact logHarmonic_dilatation_mul_eq hf ⟨hz_ball, hz0⟩ hz0
      (hh.differentiableAt (isOpen_ball.mem_nhds hz_ball))
      (hg.differentiableAt (isOpen_ball.mem_nhds hz_ball))
  have hlim : w 0 * (1 + β) = conj β :=
    tendsto_nhds_unique (h_lhs.congr' hev) h_rhs
  exact eq_div_of_mul_eq (norm_conj_div_one_add_lt_one hβ).1 hlim

/-- Starlike log-harmonic mappings of order `α` on `Metric.ball 0 r` (`0 < r`). -/
def IsStarlikeLogHarmonicOfOrderOn (r : ℝ) (α : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < r ∧ 0 ≤ α ∧ α < 1 ∧ IsLogHarmonicOn r f ∧
    (∃ β : ℂ, ∃ h g : ℂ → ℂ,
      -1 / 2 < β.re ∧ DifferentiableOn ℂ h (ball 0 r) ∧ DifferentiableOn ℂ g (ball 0 r) ∧
      h 0 = 1 ∧ g 0 = 1 ∧ EqOn f (logHarmonicRep β h g) (ball 0 r)) ∧
    ∀ z ∈ ball (0 : ℂ) r \ {0},
      α < ((z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) / f z).re

/-- Definitional unfolding of `IsStarlikeLogHarmonicOfOrderOn`. -/
lemma isStarlikeLogHarmonicOfOrderOn_def {r : ℝ} {α : ℝ} {f : ℂ → ℂ} :
    IsStarlikeLogHarmonicOfOrderOn r α f ↔
      0 < r ∧ 0 ≤ α ∧ α < 1 ∧ IsLogHarmonicOn r f ∧
        (∃ β : ℂ, ∃ h g : ℂ → ℂ,
          -1 / 2 < β.re ∧ DifferentiableOn ℂ h (ball 0 r) ∧ DifferentiableOn ℂ g (ball 0 r) ∧
          h 0 = 1 ∧ g 0 = 1 ∧ EqOn f (logHarmonicRep β h g) (ball 0 r)) ∧
        ∀ z ∈ ball (0 : ℂ) r \ {0},
          α < ((z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) / f z).re :=
  Iff.rfl

/-- Characterization of `IsStarlikeLogHarmonicOfOrderOn`. -/
@[simp, grind =]
lemma isStarlikeLogHarmonicOfOrderOn_iff {r : ℝ} {α : ℝ} {f : ℂ → ℂ} :
    IsStarlikeLogHarmonicOfOrderOn r α f ↔
      0 < r ∧ 0 ≤ α ∧ α < 1 ∧ IsLogHarmonicOn r f ∧
        (∃ β : ℂ, ∃ h g : ℂ → ℂ,
          -1 / 2 < β.re ∧ DifferentiableOn ℂ h (ball 0 r) ∧ DifferentiableOn ℂ g (ball 0 r) ∧
          h 0 = 1 ∧ g 0 = 1 ∧ EqOn f (logHarmonicRep β h g) (ball 0 r)) ∧
        ∀ z ∈ ball (0 : ℂ) r \ {0},
          α < ((z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) / f z).re :=
  Iff.rfl

/-- The class $\mathcal{S}^*_{LH}(\alpha)$ of starlike log-harmonic mappings of order `α` on
`Metric.ball 0 1`. -/
def IsStarlikeLogHarmonicOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  0 ≤ α ∧ α < 1 ∧ IsLogHarmonic f ∧
    (∃ β : ℂ, ∃ h g : ℂ → ℂ,
      -1 / 2 < β.re ∧ DifferentiableOn ℂ h (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      h 0 = 1 ∧ g 0 = 1 ∧ EqOn f (logHarmonicRep β h g) (ball 0 1)) ∧
    ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      α < ((z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) / f z).re

/-- Definitional unfolding of `IsStarlikeLogHarmonicOfOrder`. -/
lemma isStarlikeLogHarmonicOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsStarlikeLogHarmonicOfOrder α f ↔
      0 ≤ α ∧ α < 1 ∧ IsLogHarmonic f ∧
        (∃ β : ℂ, ∃ h g : ℂ → ℂ,
          -1 / 2 < β.re ∧ DifferentiableOn ℂ h (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
          h 0 = 1 ∧ g 0 = 1 ∧ EqOn f (logHarmonicRep β h g) (ball 0 1)) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ {0},
          α < ((z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) / f z).re :=
  Iff.rfl

/-- Characterization of `IsStarlikeLogHarmonicOfOrder`. -/
@[simp, grind =]
lemma isStarlikeLogHarmonicOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsStarlikeLogHarmonicOfOrder α f ↔
      0 ≤ α ∧ α < 1 ∧ IsLogHarmonic f ∧
        (∃ β : ℂ, ∃ h g : ℂ → ℂ,
          -1 / 2 < β.re ∧ DifferentiableOn ℂ h (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
          h 0 = 1 ∧ g 0 = 1 ∧ EqOn f (logHarmonicRep β h g) (ball 0 1)) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ {0},
          α < ((z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) / f z).re :=
  Iff.rfl

/-- On `r = 1`, `IsStarlikeLogHarmonicOfOrderOn 1 α f` coincides with
`IsStarlikeLogHarmonicOfOrder α f`. -/
lemma isStarlikeLogHarmonicOfOrderOn_one_iff {α : ℝ} {f : ℂ → ℂ} :
    IsStarlikeLogHarmonicOfOrderOn 1 α f ↔ IsStarlikeLogHarmonicOfOrder α f := by
  simp [IsStarlikeLogHarmonicOfOrderOn, IsStarlikeLogHarmonicOfOrder]

/-- Local congruence: agreement on `Metric.ball 0 r` preserves `IsLogHarmonicOn r`. -/
theorem IsLogHarmonicOn.congr {r : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsLogHarmonicOn r f₁)
    (heq : EqOn f₁ f₂ (ball 0 r)) : IsLogHarmonicOn r f₂ := by
  obtain ⟨w, hw, hpde⟩ := hf
  refine ⟨w, hw, fun z hz ↦ ?_⟩
  have hmem : ball (0 : ℂ) r ∈ 𝓝 z := isOpen_ball.mem_nhds hz.1
  have hev : f₁ =ᶠ[𝓝 z] f₂ := heq.eventuallyEq_of_mem hmem
  obtain ⟨hd, hne, he⟩ := hpde z hz
  refine ⟨hd.congr_of_eventuallyEq hev.symm, by rw [← heq hz.1]; exact hne, ?_⟩
  rw [← hev.planarWirtingerDerivBar, ← hev.planarWirtingerDeriv, ← heq hz.1]
  exact he

/-- Local congruence: agreement on `Metric.ball 0 1` preserves `IsLogHarmonic`. -/
theorem IsLogHarmonic.congr {f₁ f₂ : ℂ → ℂ} (hf : IsLogHarmonic f₁)
    (heq : EqOn f₁ f₂ (ball 0 1)) : IsLogHarmonic f₂ :=
  isLogHarmonicOn_one_iff.mp ((isLogHarmonicOn_one_iff.mpr hf).congr heq)

/-- Local congruence: agreement on `Metric.ball 0 r` preserves `IsStarlikeLogHarmonicOfOrderOn`. -/
theorem IsStarlikeLogHarmonicOfOrderOn.congr {r : ℝ} {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsStarlikeLogHarmonicOfOrderOn r α f₁) (heq : EqOn f₁ f₂ (ball 0 r)) :
    IsStarlikeLogHarmonicOfOrderOn r α f₂ := by
  obtain ⟨hr, hα0, hα1, hlog, ⟨β, h, g, hβ, hh, hg, hh0, hg0, hrep⟩, hstar⟩ := hf
  refine ⟨hr, hα0, hα1, hlog.congr heq, ⟨β, h, g, hβ, hh, hg, hh0, hg0, heq.symm.trans hrep⟩, ?_⟩
  intro z hz
  have hmem : ball (0 : ℂ) r ∈ 𝓝 z := isOpen_ball.mem_nhds hz.1
  have hev : f₁ =ᶠ[𝓝 z] f₂ := heq.eventuallyEq_of_mem hmem
  have h1 := hstar z hz
  rwa [hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar, heq hz.1] at h1

/-- Local congruence: agreement on `Metric.ball 0 1` preserves `IsStarlikeLogHarmonicOfOrder`. -/
theorem IsStarlikeLogHarmonicOfOrder.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsStarlikeLogHarmonicOfOrder α f₁) (heq : EqOn f₁ f₂ (ball 0 1)) :
    IsStarlikeLogHarmonicOfOrder α f₂ :=
  isStarlikeLogHarmonicOfOrderOn_one_iff.mp
    ((isStarlikeLogHarmonicOfOrderOn_one_iff.mpr hf).congr heq)

/-- Explicit representation characterization of `IsStarlikeLogHarmonicOfOrderOn` when
`f = logHarmonicRep β h g`. -/
theorem isStarlikeLogHarmonicOfOrderOn_logHarmonicRep_iff {r : ℝ} (hr : 0 < r) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {β : ℂ} (hβ : -1 / 2 < β.re) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 r)) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hh0 : h 0 = 1) (hg0 : g 0 = 1) (hlog : IsLogHarmonicOn r (logHarmonicRep β h g)) :
    IsStarlikeLogHarmonicOfOrderOn r α (logHarmonicRep β h g) ↔
      ∀ z ∈ ball (0 : ℂ) r, α < 1 + (z * deriv h z / h z - z * deriv g z / g z).re := by
  have hne := isLogHarmonicOn_nonvanishing_factors hlog (by simp [hh0]) (by simp [hg0])
  rw [isStarlikeLogHarmonicOfOrderOn_iff]
  refine ⟨fun ⟨_, _, _, _, _, hstar⟩ z hz ↦ ?_, fun hre ↦ ?_⟩
  · by_cases hz0 : z = 0
    · subst hz0; simp [hα1]
    · have hh_at := hh.differentiableAt (isOpen_ball.mem_nhds hz)
      have hg_at := hg.differentiableAt (isOpen_ball.mem_nhds hz)
      have hrw := re_logHarmonic_radial_deriv_ratio β hz0 hh_at hg_at (hne z hz).1 (hne z hz).2
      rw [← hrw]
      exact hstar z ⟨hz, hz0⟩
  · refine ⟨hr, hα0, hα1, hlog, ⟨β, h, g, hβ, hh, hg, hh0, hg0, fun _ _ ↦ rfl⟩, fun z hz ↦ ?_⟩
    have hh_at := hh.differentiableAt (isOpen_ball.mem_nhds hz.1)
    have hg_at := hg.differentiableAt (isOpen_ball.mem_nhds hz.1)
    rw [re_logHarmonic_radial_deriv_ratio β hz.2 hh_at hg_at (hne z hz.1).1 (hne z hz.1).2]
    exact hre z hz.1

/-- Explicit representation characterization of `IsStarlikeLogHarmonicOfOrder` when
`f = logHarmonicRep β h g`. -/
theorem isStarlikeLogHarmonicOfOrder_logHarmonicRep_iff {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {β : ℂ} (hβ : -1 / 2 < β.re) {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hh0 : h 0 = 1) (hg0 : g 0 = 1)
    (hlog : IsLogHarmonic (logHarmonicRep β h g)) :
    IsStarlikeLogHarmonicOfOrder α (logHarmonicRep β h g) ↔
      ∀ z ∈ ball (0 : ℂ) 1, α < 1 + (z * deriv h z / h z - z * deriv g z / g z).re := by
  rw [← isStarlikeLogHarmonicOfOrderOn_one_iff]
  exact isStarlikeLogHarmonicOfOrderOn_logHarmonicRep_iff one_pos hα0 hα1 hβ hh hg hh0 hg0
    (isLogHarmonicOn_one_iff.mpr hlog)

/-- Angular Wirtinger derivative identity along a circle: for any `ℝ`-differentiable `f : ℂ → ℂ`
at `z = r * exp (θ * I)`, the angular derivative `deriv (fun t ↦ f (r * exp (t * I))) θ` equals
`I * (z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z)`. -/
theorem deriv_circle_eq_I_mul_radial_wirtinger {f : ℂ → ℂ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
    deriv (fun t : ℝ ↦ f ((r : ℂ) * Complex.exp ((t : ℂ) * I))) θ =
      I * (z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) := by
  dsimp only
  let γ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((t : ℂ) * I)
  let z : ℂ := γ θ
  have hγ_d : HasDerivAt γ (I * z) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp.mul_const I
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I))
        (Complex.exp ((θ : ℂ) * I) * I) θ :=
      (hasDerivAt_exp _).comp θ h1
    simpa [γ, z, mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (r : ℂ)
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (γ t)) (fderiv ℝ f z (I * z)) θ :=
    hf.hasFDerivAt.comp_hasDerivAt θ hγ_d
  rw [hcomp.deriv, fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
  dsimp only [z, γ]
  simp only [map_mul, conj_I]
  ring

/-- Imaginary-part angular logarithmic derivative identity along a circle:
`(deriv (fun t ↦ f (r * exp (t * I))) θ / f z).im =
Re ((z * f_z(z) - conj z * f_{\bar z}(z)) / f z)`. -/
theorem im_deriv_circle_div_eq_re_radial_wirtinger {f : ℂ → ℂ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
    (deriv (fun t : ℝ ↦ f ((r : ℂ) * Complex.exp ((t : ℂ) * I))) θ / f z).im =
      ((z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) / f z).re := by
  dsimp only
  rw [deriv_circle_eq_I_mul_radial_wirtinger hf, mul_div_assoc, I_mul_im]

/-- Argument-branch angular derivative identity: if `f (r * exp (t * I))` admits a locally
differentiable modulus and argument lift `φ` near `θ` with `f z ≠ 0`, then
`φ' = Re ((z * f_z(z) - conj z * f_{\bar z}(z)) / f z)`. -/
theorem deriv_arg_circle_eq_re_radial_wirtinger {f : ℂ → ℂ} {r θ φ' : ℝ} {φ : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))
    (hfz : f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ≠ 0)
    (hφ : HasDerivAt φ φ' θ)
    (hrep : (fun t : ℝ ↦ f ((r : ℂ) * Complex.exp ((t : ℂ) * I))) =ᶠ[𝓝 θ]
      fun t ↦ ((‖f ((r : ℂ) * Complex.exp ((t : ℂ) * I))‖ : ℝ) : ℂ) *
        Complex.exp ((φ t : ℂ) * I)) :
    φ' = (((r : ℂ) * Complex.exp ((θ : ℂ) * I) *
        planarWirtingerDeriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) -
      conj ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) *
        planarWirtingerDerivBar f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) /
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re := by
  let γ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((t : ℂ) * I)
  have hγ_d : HasDerivAt γ (I * γ θ) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp.mul_const I
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I))
        (Complex.exp ((θ : ℂ) * I) * I) θ :=
      (hasDerivAt_exp _).comp θ h1
    simpa [γ, mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (r : ℂ)
  have hcomp_d : HasDerivAt (fun t : ℝ ↦ f (γ t)) (fderiv ℝ f (γ θ) (I * γ θ)) θ :=
    hf.hasFDerivAt.comp_hasDerivAt θ hγ_d
  have hre_d : DifferentiableAt ℝ (fun t : ℝ ↦ (f (γ t)).re) θ :=
    Complex.reCLM.differentiableAt.comp θ hcomp_d.differentiableAt
  have him_d : DifferentiableAt ℝ (fun t : ℝ ↦ (f (γ t)).im) θ :=
    Complex.imCLM.differentiableAt.comp θ hcomp_d.differentiableAt
  have hnorm_d : DifferentiableAt ℝ (fun t : ℝ ↦ ‖f (γ t)‖) θ := by
    have hsq_pos : (f (γ θ)).re ^ 2 + (f (γ θ)).im ^ 2 ≠ 0 := by
      simp only [sq, ← Complex.normSq_apply]
      exact (Complex.normSq_pos.mpr hfz).ne'
    have hsqrt_d : DifferentiableAt ℝ
        (fun t : ℝ ↦ Real.sqrt ((f (γ t)).re ^ 2 + (f (γ t)).im ^ 2)) θ :=
      ((hre_d.pow 2).add (him_d.pow 2)).sqrt hsq_pos
    refine hsqrt_d.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hm' := hnorm_d.hasDerivAt
  set m' : ℝ := deriv (fun t : ℝ ↦ ‖f (γ t)‖) θ
  have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp ((φ t : ℂ) * I))
      (Complex.exp ((φ θ : ℂ) * I) * ((φ' : ℂ) * I)) θ :=
    (hasDerivAt_exp _).comp θ (hφ.ofReal_comp.mul_const I)
  have hprod_d : HasDerivAt
      (fun t : ℝ ↦ ((‖f (γ t)‖ : ℝ) : ℂ) * Complex.exp ((φ t : ℂ) * I))
      (((m' : ℂ) * Complex.exp ((φ θ : ℂ) * I)) +
        ((‖f (γ θ)‖ : ℝ) : ℂ) * (Complex.exp ((φ θ : ℂ) * I) * ((φ' : ℂ) * I))) θ :=
    hm'.ofReal_comp.mul hexp_d
  have heq_deriv : deriv (fun t : ℝ ↦ f (γ t)) θ =
      (m' : ℂ) * Complex.exp ((φ θ : ℂ) * I) +
        ((‖f (γ θ)‖ : ℝ) : ℂ) * (Complex.exp ((φ θ : ℂ) * I) * ((φ' : ℂ) * I)) := by
    rw [hrep.deriv_eq, hprod_d.deriv]
  have hfz_eq : f (γ θ) = ((‖f (γ θ)‖ : ℝ) : ℂ) * Complex.exp ((φ θ : ℂ) * I) :=
    hrep.self_of_nhds
  have hnorm_ne : ((‖f (γ θ)‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfz)
  have hdiv_eq : deriv (fun t : ℝ ↦ f (γ t)) θ / f (γ θ) =
      ((m' / ‖f (γ θ)‖ : ℝ) : ℂ) + (φ' : ℂ) * I := by
    rw [div_eq_iff hfz]
    calc
      deriv (fun t : ℝ ↦ f (γ t)) θ
        = (m' : ℂ) * Complex.exp ((φ θ : ℂ) * I) +
            ((‖f (γ θ)‖ : ℝ) : ℂ) * (Complex.exp ((φ θ : ℂ) * I) * ((φ' : ℂ) * I)) := heq_deriv
      _ = (((m' / ‖f (γ θ)‖ : ℝ) : ℂ) + (φ' : ℂ) * I) *
            (((‖f (γ θ)‖ : ℝ) : ℂ) * Complex.exp ((φ θ : ℂ) * I)) := by
          push_cast
          field_simp [hnorm_ne]
      _ = (((m' / ‖f (γ θ)‖ : ℝ) : ℂ) + (φ' : ℂ) * I) * f (γ θ) := by rw [← hfz_eq]
  have him : (deriv (fun t : ℝ ↦ f (γ t)) θ / f (γ θ)).im = φ' := by
    rw [hdiv_eq, add_im, ofReal_im, zero_add, mul_I_im, ofReal_re]
  rw [← him]
  exact im_deriv_circle_div_eq_re_radial_wirtinger hf

/-- Miller–Mocanu positive-real-part differential subordination criterion on `Metric.ball 0 1`
(generalizing the simply connected proper-domain case to arbitrary `Ξ : Set ℂ`). -/
theorem miller_mocanu_re_pos {Ξ : Set ℂ} {b : ℂ} (hb : 0 < b.re) {ψ : ℂ → ℂ → ℂ → ℂ}
    (hadm : ∀ ρ σ : ℝ, σ ≤ -‖b - (ρ : ℂ) * I‖ ^ 2 / (2 * b.re) →
      ∀ z ∈ ball (0 : ℂ) 1, ψ ((ρ : ℂ) * I) (σ : ℂ) z ∉ Ξ)
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1)) (hp0 : p 0 = b)
    (hψ : ∀ z ∈ ball (0 : ℂ) 1, ψ (p z) (z * deriv p z) z ∈ Ξ) :
    ∀ z ∈ ball (0 : ℂ) 1, 0 < (p z).re :=
  re_pos_of_differentialSubordination hb hadm hp hp0 hψ

end LogHarmonicAndStarlike

end Papers.arxiv_1711_00896
