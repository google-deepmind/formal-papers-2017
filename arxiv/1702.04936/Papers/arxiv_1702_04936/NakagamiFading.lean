module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Yang, Ming Ding, Guoqiang Mao, Xiaohu
   Ge, "Performance Analysis of Dense Small Cell Networks with Generalized Fading",
   arXiv:1702.04936 (v1), https://arxiv.org/abs/1702.04936. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nakagami-m and Rayleigh/Rician Fading Intensity Evaluations

Formalizes the closed-form cumulative intensity measures `Λ^NL([0, t])`, `Λ^L([0, t])` and
intensity densities `λ^NL(t)`, `λ^L(t)` of the equivalent-distance point processes under
Nakagami-`m` fading and step-function LOS probability (Special Case 1), as well as their
Rayleigh NLOS and Rician/Nakagami-`m` LOS specializations (Special Case 2).

## Main declarations

- `Papers.arxiv_1702_04936.gammaGainDensity`: Gamma channel power gain PDF of Nakagami-`m` fading.
- `Papers.arxiv_1702_04936.stepLosProb`, `Papers.arxiv_1702_04936.stepNlosProb`: step-function LOS
  and NLOS probabilities with critical distance `d`.
- `Papers.arxiv_1702_04936.cumIntensityFromPdf`: expected radial intensity measure integral.
- `Papers.arxiv_1702_04936.nakagamiNlosCumIntensity`,
  `Papers.arxiv_1702_04936.nakagamiLosCumIntensity`: closed-form incomplete-gamma expressions for
  `Λ^NL([0, t])` and `Λ^L([0, t])`.
- `Papers.arxiv_1702_04936.nakagamiNlosCumIntensity_eq`,
  `Papers.arxiv_1702_04936.nakagamiLosCumIntensity_eq`: evaluation of `cumIntensityFromPdf` under
  Nakagami-`m` fading and step-function LOS probability.
- `Papers.arxiv_1702_04936.hasDerivAt_nakagamiNlosCumIntensity`,
  `Papers.arxiv_1702_04936.hasDerivAt_nakagamiLosCumIntensity`: derivatives yielding the
  closed-form intensity densities `λ^NL(t)` and `λ^L(t)`.
- `Papers.arxiv_1702_04936.ricianToNakagamiM`,
  `Papers.arxiv_1702_04936.rayleighNlosCumIntensity_eq`,
  `Papers.arxiv_1702_04936.rayleighNlosIntensity_eq`: Rician-to-Nakagami parameter mapping and
  Rayleigh NLOS specializations (`m^NL = 1`).

## Source correspondence

- `Draft_ICC2017_v4.tex` (`arXiv:1702.04936v1`):
  - Section III-A (Eqs. (13)–(16)): `cumIntensityFromPdf`.
  - Section III-B (Eqs. (17)–(22)): `gammaGainDensity`, `stepLosProb`, `stepNlosProb`,
    `nakagamiNlosCumIntensity`, `nakagamiLosCumIntensity`, `nakagamiNlosCumIntensity_eq`,
    `nakagamiLosCumIntensity_eq`, `nakagamiNlosIntensity`, `nakagamiLosIntensity`,
    `hasDerivAt_nakagamiNlosCumIntensity`, `hasDerivAt_nakagamiLosCumIntensity`.
  - Section III-C (inline Rician mapping at line 440, Eqs. (23)–(24)):
    `ricianToNakagamiM`, `rayleighNlosCumIntensity_eq`, `rayleighNlosIntensity_eq`.

## Formalization notes

- `ricianToNakagamiM` formalizes the inline Rician-to-Nakagami mapping at line 440 of
  `Draft_ICC2017_v4.tex` with the intended grouping `(K + 1) ^ 2 / (2 * K + 1)`; see
  `Papers/arxiv-1702.04936/README.md`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_1702_04936

/-- Gamma channel power gain probability density function
`f_H(h) = m^m / Γ(m) * h^(m-1) * exp(-m h)` corresponding to Nakagami-`m` amplitude fading with
shape parameter `m > 0`. -/
@[expose] def gammaGainDensity (m h : ℝ) : ℝ :=
  m ^ m / Real.Gamma m * h ^ (m - 1) * Real.exp (-m * h)

/-- Defining equation for `gammaGainDensity`. -/
theorem gammaGainDensity_def (m h : ℝ) :
    gammaGainDensity m h = m ^ m / Real.Gamma m * h ^ (m - 1) * Real.exp (-m * h) :=
  rfl

/-- Step-function LOS probability `p^L(r)`: `1` for `r ∈ (0, d]` and `0` otherwise. -/
@[expose] def stepLosProb (d r : ℝ) : ℝ :=
  if 0 < r ∧ r ≤ d then 1 else 0

/-- Defining equation for `stepLosProb`. -/
theorem stepLosProb_def (d r : ℝ) :
    stepLosProb d r = if 0 < r ∧ r ≤ d then 1 else 0 :=
  rfl

/-- Step-function NLOS probability `p^NL(r) = 1 - p^L(r)`. -/
@[expose] def stepNlosProb (d r : ℝ) : ℝ :=
  1 - stepLosProb d r

/-- Defining equation for `stepNlosProb`. -/
theorem stepNlosProb_def (d r : ℝ) : stepNlosProb d r = 1 - stepLosProb d r :=
  rfl

/-- Complementary sum `stepNlosProb d r + stepLosProb d r = 1`. -/
@[simp]
theorem stepNlosProb_add_stepLosProb (d r : ℝ) :
    stepNlosProb d r + stepLosProb d r = 1 :=
  sub_add_cancel 1 (stepLosProb d r)

/-- Expected cumulative intensity measure `Λ([0, t])` induced by a fading gain PDF `fH`,
link probability `p`, path-loss constant `B`, path-loss exponent `α`, and BS density `lam`. -/
@[expose] def cumIntensityFromPdf (fH p : ℝ → ℝ) (B α lam t : ℝ) : ℝ :=
  ∫ h in Ioi (0 : ℝ),
    fH h * (2 * Real.pi * lam * ∫ r in Ioc (0 : ℝ) (t * (B * h) ^ (1 / α)), p r * r)

/-- Defining equation for `cumIntensityFromPdf`. -/
theorem cumIntensityFromPdf_def (fH p : ℝ → ℝ) (B α lam t : ℝ) :
    cumIntensityFromPdf fH p B α lam t =
      ∫ h in Ioi (0 : ℝ),
        fH h * (2 * Real.pi * lam * ∫ r in Ioc (0 : ℝ) (t * (B * h) ^ (1 / α)), p r * r) :=
  rfl

/-- Closed-form NLOS cumulative intensity measure `Λ^NL([0, t])` under Nakagami-`m` fading and
step-function LOS cutoff distance `d`. -/
@[expose] def nakagamiNlosCumIntensity (m B α lam d t : ℝ) : ℝ :=
  -(Real.pi * lam * d ^ 2 / Real.Gamma m) *
      Real.upperIncompleteGamma m (m / B * (d / t) ^ α) +
    Real.pi * lam * t ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) *
      Real.upperIncompleteGamma (2 / α + m) (m / B * (d / t) ^ α)

/-- Defining equation for `nakagamiNlosCumIntensity`. -/
theorem nakagamiNlosCumIntensity_def (m B α lam d t : ℝ) :
    nakagamiNlosCumIntensity m B α lam d t =
      -(Real.pi * lam * d ^ 2 / Real.Gamma m) *
          Real.upperIncompleteGamma m (m / B * (d / t) ^ α) +
        Real.pi * lam * t ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) *
          Real.upperIncompleteGamma (2 / α + m) (m / B * (d / t) ^ α) :=
  rfl

/-- Closed-form LOS cumulative intensity measure `Λ^L([0, t])` under Nakagami-`m` fading and
step-function LOS cutoff distance `d`. -/
@[expose] def nakagamiLosCumIntensity (m B α lam d t : ℝ) : ℝ :=
  Real.pi * lam * d ^ 2 / Real.Gamma m *
      Real.upperIncompleteGamma m (m / B * (d / t) ^ α) +
    Real.pi * lam * t ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) *
      TauCeti.lowerIncompleteGamma (2 / α + m) (m / B * (d / t) ^ α)

/-- Defining equation for `nakagamiLosCumIntensity`. -/
theorem nakagamiLosCumIntensity_def (m B α lam d t : ℝ) :
    nakagamiLosCumIntensity m B α lam d t =
      Real.pi * lam * d ^ 2 / Real.Gamma m *
          Real.upperIncompleteGamma m (m / B * (d / t) ^ α) +
        Real.pi * lam * t ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) *
          TauCeti.lowerIncompleteGamma (2 / α + m) (m / B * (d / t) ^ α) :=
  rfl

/-- Closed-form NLOS intensity density `λ^NL(t)` under Nakagami-`m` fading and step-function LOS
cutoff distance `d`. -/
@[expose] def nakagamiNlosIntensity (m B α lam d t : ℝ) : ℝ :=
  2 * Real.pi * lam * t / Real.Gamma m * (B / m) ^ (2 / α) *
    Real.upperIncompleteGamma (2 / α + m) (m / B * (d / t) ^ α)

/-- Defining equation for `nakagamiNlosIntensity`. -/
theorem nakagamiNlosIntensity_def (m B α lam d t : ℝ) :
    nakagamiNlosIntensity m B α lam d t =
      2 * Real.pi * lam * t / Real.Gamma m * (B / m) ^ (2 / α) *
        Real.upperIncompleteGamma (2 / α + m) (m / B * (d / t) ^ α) :=
  rfl

/-- Closed-form LOS intensity density `λ^L(t)` under Nakagami-`m` fading and step-function LOS
cutoff distance `d`. -/
@[expose] def nakagamiLosIntensity (m B α lam d t : ℝ) : ℝ :=
  2 * Real.pi * lam * t / Real.Gamma m * (B / m) ^ (2 / α) *
    TauCeti.lowerIncompleteGamma (2 / α + m) (m / B * (d / t) ^ α)

/-- Defining equation for `nakagamiLosIntensity`. -/
theorem nakagamiLosIntensity_def (m B α lam d t : ℝ) :
    nakagamiLosIntensity m B α lam d t =
      2 * Real.pi * lam * t / Real.Gamma m * (B / m) ^ (2 / α) *
        TauCeti.lowerIncompleteGamma (2 / α + m) (m / B * (d / t) ^ α) :=
  rfl

/-- Rician `K`-factor to Nakagami-`m` shape parameter approximation `m = (K + 1)^2 / (2 K + 1)`. -/
@[expose] def ricianToNakagamiM (K : ℝ) : ℝ :=
  (K + 1) ^ 2 / (2 * K + 1)

/-- Defining equation for `ricianToNakagamiM`. -/
theorem ricianToNakagamiM_def (K : ℝ) :
    ricianToNakagamiM K = (K + 1) ^ 2 / (2 * K + 1) :=
  rfl

private theorem measurable_stepLosProb (d : ℝ) : Measurable (stepLosProb d) := by
  unfold stepLosProb
  exact Measurable.ite
    ((measurableSet_Ioi (a := (0 : ℝ))).inter (measurableSet_Iic (a := d)))
    measurable_const measurable_const

private theorem intervalIntegrable_stepLosProb_mul (d a b : ℝ) :
    IntervalIntegrable (fun r ↦ stepLosProb d r * r) volume a b := by
  refine (continuous_abs.intervalIntegrable a b).mono_fun'
    ((measurable_stepLosProb d).mul measurable_id).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun r ↦ ?_
  dsimp only
  rw [Real.norm_eq_abs, abs_mul]
  unfold stepLosProb
  split_ifs <;> simp

private theorem integral_Ioc_stepLosProb_mul {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R) :
    ∫ r in Ioc (0 : ℝ) R, stepLosProb d r * r = (min d R) ^ 2 / 2 := by
  by_cases hRd : R ≤ d
  · have hmin : min d R = R := min_eq_right hRd
    rw [hmin]
    have hcongr : EqOn (fun r ↦ stepLosProb d r * r) (fun r ↦ r) (Ioc (0 : ℝ) R) := by
      intro r hr
      simp [stepLosProb, hr.1, le_trans hr.2 hRd]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hR]
    simp [sub_zero]
  · push Not at hRd
    have hmin : min d R = d := min_eq_left hRd.le
    rw [hmin, ← intervalIntegral.integral_of_le hR,
      ← intervalIntegral.integral_add_adjacent_intervals
        (b := d) (intervalIntegrable_stepLosProb_mul d 0 d)
        (intervalIntegrable_stepLosProb_mul d d R),
      intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_of_le hRd.le]
    have h1 : EqOn (fun r ↦ stepLosProb d r * r) (fun r ↦ r) (Ioc (0 : ℝ) d) := by
      intro r hr
      simp [stepLosProb, hr.1, hr.2]
    have h2 : EqOn (fun r ↦ stepLosProb d r * r) (fun _ ↦ 0) (Ioc d R) := by
      intro r hr
      have hnot : ¬ r ≤ d := not_le.2 hr.1
      simp [stepLosProb, hnot]
    rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioc h2,
      ← intervalIntegral.integral_of_le hd.le]
    simp [sub_zero]

private theorem integral_Ioc_stepNlosProb_mul {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R) :
    ∫ r in Ioc (0 : ℝ) R, stepNlosProb d r * r = R ^ 2 / 2 - (min d R) ^ 2 / 2 := by
  have h1 : IntegrableOn (fun r : ℝ ↦ r) (Ioc 0 R) :=
    continuous_id.integrableOn_Ioc
  have h2 : IntegrableOn (fun r : ℝ ↦ stepLosProb d r * r) (Ioc 0 R) :=
    (intervalIntegrable_stepLosProb_mul d 0 R).1
  have hsub : (fun r ↦ stepNlosProb d r * r) = fun r ↦ r - stepLosProb d r * r := by
    ext r; unfold stepNlosProb; ring
  rw [hsub, integral_sub h1 h2, ← intervalIntegral.integral_of_le hR,
    integral_Ioc_stepLosProb_mul hd hR]
  simp [sub_zero]

private theorem hasDerivAt_cutoffArg {m B α d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    HasDerivAt (fun s ↦ m / B * (d / s) ^ α) (-(α / t) * (m / B * (d / t) ^ α)) t := by
  have hdiv : HasDerivAt (fun s ↦ d / s) (-d / t ^ 2) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv ht.ne').const_mul d
  have hd_ne : d / t ≠ 0 := (div_pos hd ht).ne'
  have hrpow : HasDerivAt (fun s ↦ (d / s) ^ α)
      (α * (d / t) ^ (α - 1) * (-d / t ^ 2)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl hd_ne)).comp t hdiv
  have hmul := hrpow.const_mul (m / B)
  convert hmul using 1
  have h1 : (d / t) ^ (α - 1) * (d / t) = (d / t) ^ α := by
    rw [← Real.rpow_add_one hd_ne, sub_add_cancel]
  calc
    -(α / t) * (m / B * (d / t) ^ α)
        = -(α / t) * (m / B * ((d / t) ^ (α - 1) * (d / t))) := by rw [h1]
    _ = m / B * (α * (d / t) ^ (α - 1) * (-d / t ^ 2)) := by
        field_simp [ht.ne']

/-- Derivative identity `d/dt Λ^NL([0, t]) = λ^NL(t)` for Nakagami-`m` fading with step-function
LOS cutoff `d > 0` at `t > 0`. -/
theorem hasDerivAt_nakagamiNlosCumIntensity {m B α lam d t : ℝ}
    (hm : 0 < m) (hB : 0 < B) (hα : 0 < α) (hd : 0 < d) (ht : 0 < t) :
    HasDerivAt (nakagamiNlosCumIntensity m B α lam d)
      (nakagamiNlosIntensity m B α lam d t) t := by
  unfold nakagamiNlosCumIntensity nakagamiNlosIntensity
  set x := m / B * (d / t) ^ α
  have hx_pos : 0 < x := mul_pos (div_pos hm hB) (Real.rpow_pos_of_pos (div_pos hd ht) α)
  have hx_deriv := hasDerivAt_cutoffArg (m := m) (B := B) (α := α) hd ht
  have hg1 := (Real.hasDerivAt_upperIncompleteGamma m hx_pos).comp t hx_deriv
  have hterm1 := hg1.const_mul (-(Real.pi * lam * d ^ 2 / Real.Gamma m))
  have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hpref : HasDerivAt
      (fun s : ℝ ↦ Real.pi * lam * s ^ 2 / Real.Gamma m * (B / m) ^ (2 / α))
      (Real.pi * lam * (2 * t) / Real.Gamma m * (B / m) ^ (2 / α)) t := by
    simpa [mul_div_assoc] using
      ((ht2.const_mul (Real.pi * lam)).div_const (Real.Gamma m)).mul_const ((B / m) ^ (2 / α))
  have hg2 := (Real.hasDerivAt_upperIncompleteGamma (2 / α + m) hx_pos).comp t hx_deriv
  have hterm2 := hpref.mul hg2
  have hsum_deriv := hterm1.add hterm2
  have hfn_eq : (fun s : ℝ ↦
      -(Real.pi * lam * d ^ 2 / Real.Gamma m) *
          Real.upperIncompleteGamma m (m / B * (d / s) ^ α) +
        Real.pi * lam * s ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) *
          Real.upperIncompleteGamma (2 / α + m) (m / B * (d / s) ^ α)) =
      (fun y ↦ -(Real.pi * lam * d ^ 2 / Real.Gamma m) *
          (Real.upperIncompleteGamma m ∘ fun s ↦ m / B * (d / s) ^ α) y) +
        (fun s ↦ Real.pi * lam * s ^ 2 / Real.Gamma m * (B / m) ^ (2 / α)) *
          (Real.upperIncompleteGamma (2 / α + m) ∘ fun s ↦ m / B * (d / s) ^ α) := by
    ext s; rfl
  rw [hfn_eq]
  convert hsum_deriv using 1
  dsimp only [Function.comp_apply]
  have hBm : (B / m) ^ (2 / α) * x ^ (2 / α) = (d / t) ^ 2 := by
    rw [← Real.mul_rpow (div_nonneg hB.le hm.le) hx_pos.le]
    have hprod : B / m * x = (d / t) ^ α := by
      dsimp [x]; field_simp [hm.ne', hB.ne']
    rw [hprod, ← Real.rpow_mul (div_nonneg hd.le ht.le)]
    have hexp : α * (2 / α) = (2 : ℝ) := mul_div_cancel₀ 2 hα.ne'
    rw [hexp, Real.rpow_two]
  have hx_pow1 : x ^ (m - 1) * x = x ^ m := by
    rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
  have hx_pow2 : x ^ (2 / α + m - 1) * x = x ^ (2 / α) * x ^ m := by
    rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel, Real.rpow_add hx_pos]
  have hΓ : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hc1 : -(Real.pi * lam * d ^ 2 / Real.Gamma m) *
      (-(x ^ (m - 1) * Real.exp (-x)) * (-(α / t) * x)) =
      -(Real.pi * lam * d ^ 2 * α / (t * Real.Gamma m) * (x ^ m * Real.exp (-x))) := by
    have hp : x ^ (m - 1) * Real.exp (-x) * (α / t * x) =
        (α / t) * (x ^ m * Real.exp (-x)) := by
      calc
        x ^ (m - 1) * Real.exp (-x) * (α / t * x)
            = (α / t) * ((x ^ (m - 1) * x) * Real.exp (-x)) := by ring
        _ = (α / t) * (x ^ m * Real.exp (-x)) := by rw [hx_pow1]
    calc
      -(Real.pi * lam * d ^ 2 / Real.Gamma m) *
          (-(x ^ (m - 1) * Real.exp (-x)) * (-(α / t) * x))
        = -(Real.pi * lam * d ^ 2 / Real.Gamma m) *
            (x ^ (m - 1) * Real.exp (-x) * (α / t * x)) := by ring
      _ = -(Real.pi * lam * d ^ 2 / Real.Gamma m) *
            ((α / t) * (x ^ m * Real.exp (-x))) := by rw [hp]
      _ = -(Real.pi * lam * d ^ 2 * α / (t * Real.Gamma m) * (x ^ m * Real.exp (-x))) := by
            field_simp [ht.ne', hΓ]
  have hc2 : Real.pi * lam * t ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) *
      (-(x ^ (2 / α + m - 1) * Real.exp (-x)) * (-(α / t) * x)) =
      Real.pi * lam * d ^ 2 * α / (t * Real.Gamma m) * (x ^ m * Real.exp (-x)) := by
    calc
      Real.pi * lam * t ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) *
          (-(x ^ (2 / α + m - 1) * Real.exp (-x)) * (-(α / t) * x))
        = Real.pi * lam * t ^ 2 * α / (t * Real.Gamma m) *
            ((B / m) ^ (2 / α) * (x ^ (2 / α + m - 1) * x)) * Real.exp (-x) := by
            field_simp [ht.ne', hΓ]
      _ = Real.pi * lam * t ^ 2 * α / (t * Real.Gamma m) *
            (((B / m) ^ (2 / α) * x ^ (2 / α)) * x ^ m) * Real.exp (-x) := by
            rw [hx_pow2]; ring
      _ = Real.pi * lam * t ^ 2 * α / (t * Real.Gamma m) *
            ((d / t) ^ 2 * x ^ m) * Real.exp (-x) := by rw [hBm]
      _ = Real.pi * lam * d ^ 2 * α / (t * Real.Gamma m) * (x ^ m * Real.exp (-x)) := by
            field_simp [ht.ne', hΓ]
  change _ = -(Real.pi * lam * d ^ 2 / Real.Gamma m) *
      (-(x ^ (m - 1) * Real.exp (-x)) * (-(α / t) * x)) +
    (Real.pi * lam * (2 * t) / Real.Gamma m * (B / m) ^ (2 / α) *
        Real.upperIncompleteGamma (2 / α + m) x +
      Real.pi * lam * t ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) *
        (-(x ^ (2 / α + m - 1) * Real.exp (-x)) * (-(α / t) * x)))
  rw [hc1, hc2]
  ring

/-- Derivative identity `d/dt Λ^L([0, t]) = λ^L(t)` for Nakagami-`m` fading with step-function
LOS cutoff `d > 0` at `t > 0`. -/
theorem hasDerivAt_nakagamiLosCumIntensity {m B α lam d t : ℝ}
    (hm : 0 < m) (hB : 0 < B) (hα : 0 < α) (hd : 0 < d) (ht : 0 < t) :
    HasDerivAt (nakagamiLosCumIntensity m B α lam d)
      (nakagamiLosIntensity m B α lam d t) t := by
  have hsum : ∀ s : ℝ, nakagamiLosCumIntensity m B α lam d s =
      -nakagamiNlosCumIntensity m B α lam d s +
        Real.pi * lam * s ^ 2 * (B / m) ^ (2 / α) *
          (Real.Gamma (2 / α + m) / Real.Gamma m) := by
    intro s
    unfold nakagamiLosCumIntensity nakagamiNlosCumIntensity
    set xs := m / B * (d / s) ^ α
    have h2αm : 0 < 2 / α + m := by positivity
    have hlow := Real.lowerIncompleteGamma_add_upperIncompleteGamma h2αm xs
    have hlow_eq : TauCeti.lowerIncompleteGamma (2 / α + m) xs =
        Real.Gamma (2 / α + m) - Real.upperIncompleteGamma (2 / α + m) xs := by linarith
    rw [hlow_eq]
    ring
  have hnlos : HasDerivAt (nakagamiNlosCumIntensity m B α lam d)
      (nakagamiNlosIntensity m B α lam d t) t :=
    hasDerivAt_nakagamiNlosCumIntensity hm hB hα hd ht
  have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hpoly : HasDerivAt
      (fun s : ℝ ↦ Real.pi * lam * s ^ 2 * (B / m) ^ (2 / α) *
        (Real.Gamma (2 / α + m) / Real.Gamma m))
      (Real.pi * lam * (2 * t) * (B / m) ^ (2 / α) *
        (Real.Gamma (2 / α + m) / Real.Gamma m)) t := by
    simpa [mul_assoc] using
      (((ht2.const_mul (Real.pi * lam)).mul_const ((B / m) ^ (2 / α))).mul_const
        (Real.Gamma (2 / α + m) / Real.Gamma m))
  have heq_fn : nakagamiLosCumIntensity m B α lam d =
      fun s : ℝ ↦ -nakagamiNlosCumIntensity m B α lam d s +
        Real.pi * lam * s ^ 2 * (B / m) ^ (2 / α) *
          (Real.Gamma (2 / α + m) / Real.Gamma m) := funext hsum
  rw [heq_fn]
  convert hnlos.neg.add hpoly using 1
  unfold nakagamiLosIntensity nakagamiNlosIntensity
  set x := m / B * (d / t) ^ α
  have h2αm : 0 < 2 / α + m := by positivity
  have hlow := Real.lowerIncompleteGamma_add_upperIncompleteGamma h2αm x
  have hlow_eq : TauCeti.lowerIncompleteGamma (2 / α + m) x =
      Real.Gamma (2 / α + m) - Real.upperIncompleteGamma (2 / α + m) x := by linarith
  rw [hlow_eq]
  ring

private theorem gamma_rpow_integrand_eq {m B α lam t h : ℝ}
    (hB : 0 < B) (hh : 0 < h) :
    gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2) =
      (Real.pi * lam * t ^ 2 * B ^ (2 / α) * m ^ m / Real.Gamma m) *
        (h ^ ((2 / α + m) - 1) * Real.exp (-(m * h))) := by
  unfold gammaGainDensity
  have h1 : ((B * h) ^ (1 / α)) ^ 2 = (B * h) ^ (2 / α) := by
    rw [← Real.rpow_natCast ((B * h) ^ (1 / α)) 2,
      ← Real.rpow_mul (mul_nonneg hB.le hh.le)]
    congr 1
    ring
  have hp1 : (t * (B * h) ^ (1 / α)) ^ 2 = t ^ 2 * B ^ (2 / α) * h ^ (2 / α) := by
    rw [mul_pow, h1, Real.mul_rpow hB.le hh.le]
    ring
  have hp2 : h ^ (m - 1) * h ^ (2 / α) = h ^ ((2 / α + m) - 1) := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  rw [hp1]
  have h_exp : -m * h = -(m * h) := by ring
  rw [h_exp]
  calc
    m ^ m / Real.Gamma m * h ^ (m - 1) * Real.exp (-(m * h)) *
        (Real.pi * lam * (t ^ 2 * B ^ (2 / α) * h ^ (2 / α)))
      = (Real.pi * lam * t ^ 2 * B ^ (2 / α) * m ^ m / Real.Gamma m) *
          ((h ^ (m - 1) * h ^ (2 / α)) * Real.exp (-(m * h))) := by ring
    _ = (Real.pi * lam * t ^ 2 * B ^ (2 / α) * m ^ m / Real.Gamma m) *
          (h ^ ((2 / α + m) - 1) * Real.exp (-(m * h))) := by rw [hp2]

private theorem integral_Ioi_gamma_const_of_gt {m x0 C : ℝ} (hm : 0 < m) (hx0 : 0 ≤ x0) :
    ∫ h in Ioi (x0 / m), gammaGainDensity m h * C =
      C / Real.Gamma m * Real.upperIncompleteGamma m x0 := by
  have hcongr : EqOn (fun h ↦ gammaGainDensity m h * C)
      (fun h ↦ (m ^ m / Real.Gamma m * C) *
        (h ^ (m - 1) * Real.exp (-(m * h)))) (Ioi (x0 / m)) := by
    intro h _
    dsimp only
    unfold gammaGainDensity
    have h_exp : -m * h = -(m * h) := by ring
    rw [h_exp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_Ioi_rpow_mul_exp_neg_mul m hm (div_nonneg hx0 hm.le)]
  have hmx : m * (x0 / m) = x0 := mul_div_cancel₀ x0 hm.ne'
  rw [hmx, Real.rpow_neg hm.le]
  field_simp [hm.ne', (Real.rpow_pos_of_pos hm m).ne']

private theorem integral_Ioi_gamma_rpow_of_gt {m B α lam t x0 : ℝ}
    (hm : 0 < m) (hB : 0 < B) (hα : 0 < α) (hx0 : 0 ≤ x0) :
    ∫ h in Ioi (x0 / m), gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2) =
      Real.pi * lam * t ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) *
        Real.upperIncompleteGamma (2 / α + m) x0 := by
  have hcongr : EqOn
      (fun h ↦ gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2))
      (fun h ↦ (Real.pi * lam * t ^ 2 * B ^ (2 / α) * m ^ m / Real.Gamma m) *
        (h ^ ((2 / α + m) - 1) * Real.exp (-(m * h)))) (Ioi (x0 / m)) := by
    intro h hh
    exact gamma_rpow_integrand_eq hB (lt_of_le_of_lt (div_nonneg hx0 hm.le) hh)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_Ioi_rpow_mul_exp_neg_mul (2 / α + m) hm (div_nonneg hx0 hm.le)]
  have hmx : m * (x0 / m) = x0 := mul_div_cancel₀ x0 hm.ne'
  rw [hmx, Real.rpow_neg hm.le, Real.div_rpow hB.le hm.le, Real.rpow_add hm]
  have _ := hα
  field_simp [hm.ne', (Real.rpow_pos_of_pos hm m).ne', (Real.rpow_pos_of_pos hm (2 / α)).ne']

/-- Exact closed-form evaluation of `Λ^NL([0, t])` (Eq. (19)) under Nakagami-`m` fading and
step-function LOS probability. -/
theorem nakagamiNlosCumIntensity_eq {m B α lam d t : ℝ}
    (hm : 0 < m) (hB : 0 < B) (hα : 0 < α) (hd : 0 < d) (ht : 0 < t) :
    cumIntensityFromPdf (gammaGainDensity m) (stepNlosProb d) B α lam t =
      nakagamiNlosCumIntensity m B α lam d t := by
  unfold cumIntensityFromPdf nakagamiNlosCumIntensity
  set x := m / B * (d / t) ^ α
  have hx_pos : 0 < x := mul_pos (div_pos hm hB) (Real.rpow_pos_of_pos (div_pos hd ht) α)
  have hxm_pos : 0 < x / m := div_pos hx_pos hm
  have hinner : EqOn
      (fun h ↦ gammaGainDensity m h *
        (2 * Real.pi * lam * ∫ r in Ioc (0 : ℝ) (t * (B * h) ^ (1 / α)), stepNlosProb d r * r))
      (fun h ↦ if x / m < h then
        gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2) -
          gammaGainDensity m h * (Real.pi * lam * d ^ 2)
        else 0) (Ioi (0 : ℝ)) := by
    intro h hh
    have hh_pos : 0 < h := hh
    have hR_nonneg : 0 ≤ t * (B * h) ^ (1 / α) :=
      mul_nonneg ht.le (Real.rpow_nonneg (mul_nonneg hB.le hh_pos.le) _)
    dsimp only
    rw [integral_Ioc_stepNlosProb_mul hd hR_nonneg]
    have hcmp : x / m < h ↔ d < t * (B * h) ^ (1 / α) := by
      have hxm : x / m = (d / t) ^ α / B := by
        dsimp [x]; field_simp [hm.ne', hB.ne']
      rw [hxm, div_lt_iff₀ hB, mul_comm h B,
        ← Real.rpow_lt_rpow_iff
          (Real.rpow_nonneg (div_nonneg hd.le ht.le) α)
          (mul_nonneg hB.le hh_pos.le) (one_div_pos.2 hα),
        ← Real.rpow_mul (div_nonneg hd.le ht.le),
        mul_one_div_cancel hα.ne', Real.rpow_one, div_lt_iff₀ ht, mul_comm t]
    split_ifs with hgt
    · have hdR : d < t * (B * h) ^ (1 / α) := hcmp.1 hgt
      rw [min_eq_left hdR.le]
      ring
    · have hRd : t * (B * h) ^ (1 / α) ≤ d := not_lt.1 (fun hlt ↦ hgt (hcmp.2 hlt))
      rw [min_eq_right hRd]
      ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) (x / m) ∪ Ioi (x / m) :=
    (Ioc_union_Ioi_eq_Ioi hxm_pos.le).symm
  have hint1 : IntegrableOn
      (fun h ↦ gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2))
      (Ioi (x / m)) := by
    have hcongr : EqOn
        (fun h ↦ (Real.pi * lam * t ^ 2 * B ^ (2 / α) * m ^ m / Real.Gamma m) *
          (h ^ ((2 / α + m) - 1) * Real.exp (-(m * h))))
        (fun h ↦ gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2))
        (Ioi (x / m)) := fun h hh ↦ (gamma_rpow_integrand_eq hB (lt_trans hxm_pos hh)).symm
    exact IntegrableOn.congr_fun
      ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by positivity) hm
        hxm_pos.le).const_mul _) hcongr measurableSet_Ioi
  have hint2 : IntegrableOn
      (fun h ↦ gammaGainDensity m h * (Real.pi * lam * d ^ 2)) (Ioi (x / m)) := by
    have hcongr : EqOn
        (fun h ↦ (m ^ m / Real.Gamma m * (Real.pi * lam * d ^ 2)) *
          (h ^ (m - 1) * Real.exp (-(m * h))))
        (fun h ↦ gammaGainDensity m h * (Real.pi * lam * d ^ 2)) (Ioi (x / m)) := by
      intro h _
      dsimp only
      unfold gammaGainDensity
      have h_exp : -m * h = -(m * h) := by ring
      rw [h_exp]; ring
    exact IntegrableOn.congr_fun
      ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hm hm
        hxm_pos.le).const_mul _) hcongr measurableSet_Ioi
  have hcongr0 : EqOn (fun _ : ℝ ↦ (0 : ℝ))
      (fun h ↦ if x / m < h then
        gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2) -
          gammaGainDensity m h * (Real.pi * lam * d ^ 2)
      else 0) (Ioc (0 : ℝ) (x / m)) := by
    intro h hh
    simp [not_lt.2 hh.2]
  have hzero_int : IntegrableOn
      (fun h ↦ if x / m < h then
        gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2) -
          gammaGainDensity m h * (Real.pi * lam * d ^ 2)
      else 0) (Ioc (0 : ℝ) (x / m)) :=
    IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Ioc 0 (x / m))) hcongr0
      measurableSet_Ioc
  have hgt_congr : EqOn
      (fun h ↦ gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2) -
        gammaGainDensity m h * (Real.pi * lam * d ^ 2))
      (fun h ↦ if x / m < h then
        gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2) -
          gammaGainDensity m h * (Real.pi * lam * d ^ 2)
      else 0) (Ioi (x / m)) := by
    intro h hh; exact (ite_eq_left hh).symm
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hzero_int
    ((hint1.sub hint2).congr_fun hgt_congr measurableSet_Ioi)]
  have hzero : ∫ h in Ioc (0 : ℝ) (x / m),
      (if x / m < h then
        gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2) -
          gammaGainDensity m h * (Real.pi * lam * d ^ 2)
      else 0) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr0.symm]
    simp
  rw [hzero, zero_add, setIntegral_congr_fun measurableSet_Ioi hgt_congr.symm,
    integral_sub hint1 hint2, integral_Ioi_gamma_rpow_of_gt hm hB hα hx_pos.le,
    integral_Ioi_gamma_const_of_gt hm hx_pos.le]
  ring

/-- Exact closed-form evaluation of `Λ^L([0, t])` (Eq. (20)) under Nakagami-`m` fading and
step-function LOS probability. -/
theorem nakagamiLosCumIntensity_eq {m B α lam d t : ℝ}
    (hm : 0 < m) (hB : 0 < B) (hα : 0 < α) (hd : 0 < d) (ht : 0 < t) :
    cumIntensityFromPdf (gammaGainDensity m) (stepLosProb d) B α lam t =
      nakagamiLosCumIntensity m B α lam d t := by
  have hsum : cumIntensityFromPdf (gammaGainDensity m) (stepNlosProb d) B α lam t +
      cumIntensityFromPdf (gammaGainDensity m) (stepLosProb d) B α lam t =
      Real.pi * lam * t ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) * Real.Gamma (2 / α + m) := by
    unfold cumIntensityFromPdf
    have hcongr1 : EqOn
        (fun h ↦ gammaGainDensity m h *
          (2 * Real.pi * lam * ∫ r in Ioc (0 : ℝ) (t * (B * h) ^ (1 / α)), stepNlosProb d r * r))
        (fun h ↦ gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2) -
          gammaGainDensity m h * (Real.pi * lam * (min d (t * (B * h) ^ (1 / α))) ^ 2))
        (Ioi (0 : ℝ)) := by
      intro h hh
      have hR : 0 ≤ t * (B * h) ^ (1 / α) :=
        mul_nonneg ht.le (Real.rpow_nonneg (mul_nonneg hB.le hh.le) _)
      dsimp only
      rw [integral_Ioc_stepNlosProb_mul hd hR]
      ring
    have hcongr2 : EqOn
        (fun h ↦ gammaGainDensity m h *
          (2 * Real.pi * lam * ∫ r in Ioc (0 : ℝ) (t * (B * h) ^ (1 / α)), stepLosProb d r * r))
        (fun h ↦ gammaGainDensity m h *
          (Real.pi * lam * (min d (t * (B * h) ^ (1 / α))) ^ 2)) (Ioi (0 : ℝ)) := by
      intro h hh
      have hR : 0 ≤ t * (B * h) ^ (1 / α) :=
        mul_nonneg ht.le (Real.rpow_nonneg (mul_nonneg hB.le hh.le) _)
      dsimp only
      rw [integral_Ioc_stepLosProb_mul hd hR]
      ring
    have hint_tot : IntegrableOn
        (fun h ↦ gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2))
        (Ioi (0 : ℝ)) := by
      have hcongr : EqOn
          (fun h ↦ (Real.pi * lam * t ^ 2 * B ^ (2 / α) * m ^ m / Real.Gamma m) *
            (h ^ ((2 / α + m) - 1) * Real.exp (-(m * h))))
          (fun h ↦ gammaGainDensity m h * (Real.pi * lam * (t * (B * h) ^ (1 / α)) ^ 2))
          (Ioi (0 : ℝ)) := fun h hh ↦ (gamma_rpow_integrand_eq hB hh).symm
      exact IntegrableOn.congr_fun
        ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by positivity) hm
          le_rfl).const_mul _) hcongr measurableSet_Ioi
    have hint_min : IntegrableOn
        (fun h ↦ gammaGainDensity m h * (Real.pi * lam * (min d (t * (B * h) ^ (1 / α))) ^ 2))
        (Ioi (0 : ℝ)) := by
      have hint_const : IntegrableOn
          (fun h ↦ gammaGainDensity m h * (Real.pi * |lam| * d ^ 2)) (Ioi (0 : ℝ)) := by
        have hcongr : EqOn
            (fun h ↦ (m ^ m / Real.Gamma m * (Real.pi * |lam| * d ^ 2)) *
              (h ^ (m - 1) * Real.exp (-(m * h))))
            (fun h ↦ gammaGainDensity m h * (Real.pi * |lam| * d ^ 2)) (Ioi (0 : ℝ)) := by
          intro h _
          dsimp only
          unfold gammaGainDensity
          have h_exp : -m * h = -(m * h) := by ring
          rw [h_exp]; ring
        exact IntegrableOn.congr_fun
          ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hm hm
            le_rfl).const_mul _) hcongr measurableSet_Ioi
      have hmeas_g : Measurable (gammaGainDensity m) := by
        unfold gammaGainDensity
        exact ((measurable_const.mul (measurable_id.pow_const _)).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
      refine hint_const.norm.mono' ?_ ?_
      · exact (hmeas_g.mul (measurable_const.mul
          ((measurable_const.min (measurable_const.mul
            ((measurable_const.mul measurable_id).pow_const _))).pow_const 2))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
        have hR : 0 ≤ t * (B * h) ^ (1 / α) :=
          mul_nonneg ht.le (Real.rpow_nonneg (mul_nonneg hB.le hh.le) _)
        have hmin_le : min d (t * (B * h) ^ (1 / α)) ≤ d := min_le_left _ _
        have hmin_nn : 0 ≤ min d (t * (B * h) ^ (1 / α)) := le_min hd.le hR
        have hgam_nn : 0 ≤ gammaGainDensity m h := by
          unfold gammaGainDensity
          exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hm.le _)
            (Real.Gamma_pos_of_pos hm).le) (Real.rpow_nonneg hh.le _)) (Real.exp_nonneg _)
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgam_nn,
          abs_of_nonneg Real.pi_pos.le, abs_sq, abs_abs]
        gcongr
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr1,
      setIntegral_congr_fun measurableSet_Ioi hcongr2,
      integral_sub hint_tot hint_min, sub_add_cancel]
    have h0 := integral_Ioi_gamma_rpow_of_gt (lam := lam) (t := t) (x0 := 0) hm hB hα le_rfl
    rw [zero_div, Real.upperIncompleteGamma_zero_right (by positivity)] at h0
    exact h0
  rw [nakagamiNlosCumIntensity_eq hm hB hα hd ht] at hsum
  have hlos : cumIntensityFromPdf (gammaGainDensity m) (stepLosProb d) B α lam t =
      Real.pi * lam * t ^ 2 / Real.Gamma m * (B / m) ^ (2 / α) * Real.Gamma (2 / α + m) -
        nakagamiNlosCumIntensity m B α lam d t := by linarith
  rw [hlos]
  unfold nakagamiLosCumIntensity nakagamiNlosCumIntensity
  set x := m / B * (d / t) ^ α
  have hlow := Real.lowerIncompleteGamma_add_upperIncompleteGamma (by positivity : 0 < 2 / α + m) x
  have hlow_eq : TauCeti.lowerIncompleteGamma (2 / α + m) x =
      Real.Gamma (2 / α + m) - Real.upperIncompleteGamma (2 / α + m) x := by linarith
  rw [hlow_eq]
  ring

/-- Special Case 2 (Eq. (23)): closed-form NLOS cumulative intensity measure `Λ^NL([0, t])` under
Rayleigh NLOS fading (`m^NL = 1`, exponential power gain `f_H(h) = exp(-h)`). -/
theorem rayleighNlosCumIntensity_eq {B α lam d t : ℝ}
    (hB : 0 < B) (hα : 0 < α) (hd : 0 < d) (ht : 0 < t) :
    cumIntensityFromPdf (gammaGainDensity 1) (stepNlosProb d) B α lam t =
      Real.pi * lam * t ^ 2 * B ^ (2 / α) *
          Real.upperIncompleteGamma (2 / α + 1) ((d / t) ^ α / B) -
        Real.pi * lam * d ^ 2 * Real.exp (-((d / t) ^ α / B)) := by
  rw [nakagamiNlosCumIntensity_eq zero_lt_one hB hα hd ht]
  unfold nakagamiNlosCumIntensity
  have hx : 1 / B * (d / t) ^ α = (d / t) ^ α / B := one_div_mul_eq_div B _
  have hx_nonneg : 0 ≤ (d / t) ^ α / B :=
    div_nonneg (Real.rpow_nonneg (div_nonneg hd.le ht.le) α) hB.le
  rw [hx, Real.Gamma_one, div_one, div_one, div_one,
    Real.upperIncompleteGamma_one_left hx_nonneg]
  ring

/-- Special Case 2 (Eq. (24)): closed-form NLOS intensity density `λ^NL(t)` under Rayleigh NLOS
fading (`m^NL = 1`). -/
theorem rayleighNlosIntensity_eq {B α lam d t : ℝ} :
    nakagamiNlosIntensity 1 B α lam d t =
      2 * Real.pi * lam * t * B ^ (2 / α) *
        Real.upperIncompleteGamma (2 / α + 1) ((d / t) ^ α / B) := by
  unfold nakagamiNlosIntensity
  have hx : 1 / B * (d / t) ^ α = (d / t) ^ α / B := one_div_mul_eq_div B _
  rw [hx, Real.Gamma_one, div_one, div_one]

end Papers.arxiv_1702_04936
