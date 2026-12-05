module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1709_06517.FiniteDifferenceStability
public import Papers.arxiv_1709_06517.VasicekAndBondModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Source Discrepancy Counterexamples for `arXiv:1709.06517v2`

Provides machine-checked counterexamples on genuine carriers for the compiled-source statement
discrepancies documented in `README.md` (`## Formalization Notes`) for Hyong-chol O, Jong-Chol Kim,
and Il-Gwang Jon, *"Numerical analysis for a unified 2 factor model of structural and reduced form
types for corporate bonds with fixed discrete coupon"* (`arXiv:1709.06517v2`).

## Main declarations

* `Papers.arxiv_1709_06517.vasicekBSrc`,
  `Papers.arxiv_1709_06517.vasicekZeroCouponBondSrc`: literal Vasicek zero-coupon bond formula
  from Equations (2.2)–(2.3) using the sign-reversed exponent $+a_2(T - t)$.
* `Papers.arxiv_1709_06517.vasicekBSrc_neg_at_benchmark`,
  `Papers.arxiv_1709_06517.vasicekZeroCouponBondSrc_fails_pde`: counterexamples at the Section 4
  benchmark parameters ($a_2 = 0.379$, $t = 0$, $T = 1$, $r = 0.04$) showing that the source sign
  produces negative duration and fails the Vasicek PDE (2.1), whereas `vasicekB` and
  `vasicekZeroCouponBond` succeed.
* `Papers.arxiv_1709_06517.meshRatio_source_bound_unsatisfiable_at_third`: proof that the lower
  bound $1/(2\rho) > \sqrt{\mu_r/\mu_x} > 2$ stated at Section 3, line 333 is unsatisfiable at the
  paper's own example $\rho = 1/3$, whereas $2\rho < \sqrt{\mu_r/\mu_x} < 1/(2\rho)$ holds at
  $\sqrt{\mu_r/\mu_x} = 1$ together with `ForwardMixedStabilityCond`.
* `Papers.arxiv_1709_06517.central_corner_coeff_source_mismatch`: counterexample showing that the
  printed $\pm\frac{\rho}{2}\sqrt{\mu_x}\sqrt{\mu_r}$ corner coefficient in Equations (3.6)–(3.7)
  differs from the $\pm\frac{\rho}{4}\sqrt{\mu_x}\sqrt{\mu_r}$ coefficient obtained from the
  central mixed stencil (3.2) in (3.5) whenever $\rho \ne 0$.

## Source correspondence

* `README.md` (`## Formalization Notes`, Items 1–3);
  `NA_4_unified_2_factor_fixed_discrete_coupon.TEX`, lines 124, 260, 271, and 333.

## Formalization notes

* All counterexamples in this module correspond directly to Items 1–3 of
  `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace Papers.arxiv_1709_06517

/-! ### Item 1: Sign error in Equation (2.3) for $\tilde{B}(t, T)$ -/

/-- Literal affine duration coefficient from Equation (2.3) (line 124) with $+a_2(T - t)$ in the
exponential: $\tilde{B}_{\mathrm{src}}(t, T) = (1 - e^{a_2(T - t)}) / a_2$. -/
def vasicekBSrc (a₂ t T : ℝ) : ℝ :=
  (1 - exp (a₂ * (T - t))) / a₂

/-- Unfolding lemma for `vasicekBSrc`. -/
theorem vasicekBSrc_def (a₂ t T : ℝ) :
    vasicekBSrc a₂ t T = (1 - exp (a₂ * (T - t))) / a₂ :=
  rfl

/-- Literal affine intercept from Equation (2.3) evaluated with `vasicekBSrc`. -/
def vasicekASrc (a₁ a₂ Sᵣ t T : ℝ) : ℝ :=
  -∫ u in t..T, (a₁ * vasicekBSrc a₂ u T - Sᵣ ^ 2 * vasicekBSrc a₂ u T ^ 2 / 2)

/-- Unfolding lemma for `vasicekASrc`. -/
theorem vasicekASrc_def (a₁ a₂ Sᵣ t T : ℝ) :
    vasicekASrc a₁ a₂ Sᵣ t T =
      -∫ u in t..T, (a₁ * vasicekBSrc a₂ u T - Sᵣ ^ 2 * vasicekBSrc a₂ u T ^ 2 / 2) :=
  rfl

/-- Literal zero-coupon bond function formed with `vasicekASrc` and `vasicekBSrc`. -/
def vasicekZeroCouponBondSrc (a₁ a₂ Sᵣ r t T : ℝ) : ℝ :=
  exp (vasicekASrc a₁ a₂ Sᵣ t T - vasicekBSrc a₂ t T * r)

/-- Unfolding lemma for `vasicekZeroCouponBondSrc`. -/
theorem vasicekZeroCouponBondSrc_def (a₁ a₂ Sᵣ r t T : ℝ) :
    vasicekZeroCouponBondSrc a₁ a₂ Sᵣ r t T =
      exp (vasicekASrc a₁ a₂ Sᵣ t T - vasicekBSrc a₂ t T * r) :=
  rfl

/-- **Counterexample to Equation (2.3) sign (positivity of Vasicek duration)**: at the Section 4
benchmark parameters $a_2 = 0.379$, $t = 0$, $T = 1$, the source expression `vasicekBSrc` is
strictly negative, whereas the true Vasicek duration `vasicekB` is strictly positive. -/
theorem vasicekBSrc_neg_at_benchmark :
    vasicekBSrc (379 / 1000) 0 1 < 0 ∧ 0 < vasicekB (379 / 1000) 0 1 := by
  refine ⟨?_, vasicekB_pos (by norm_num) (by norm_num)⟩
  rw [vasicekBSrc_def]
  apply div_neg_of_neg_of_pos _ (by norm_num)
  have hexp : (1 : ℝ) < exp ((379 / 1000) * (1 - 0)) :=
    one_lt_exp_iff.mpr (by norm_num)
  linarith

private theorem hasDerivAt_vasicekBSrc {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (t T : ℝ) :
    HasDerivAt (fun s ↦ vasicekBSrc a₂ s T) (-a₂ * vasicekBSrc a₂ t T + 1) t := by
  have hlin : HasDerivAt (fun s ↦ a₂ * (T - s)) (-a₂) t := by
    have hsub : HasDerivAt (fun s ↦ T - s) (-1) t := (hasDerivAt_id t).const_sub T
    simpa [mul_comm] using hsub.const_mul a₂
  have hexp : HasDerivAt (fun s ↦ exp (a₂ * (T - s))) (exp (a₂ * (T - t)) * (-a₂)) t :=
    hlin.exp
  have hnum : HasDerivAt (fun s ↦ 1 - exp (a₂ * (T - s))) (-(exp (a₂ * (T - t)) * (-a₂))) t :=
    hexp.const_sub 1
  have hdiv := hnum.div_const a₂
  convert hdiv using 1
  · exact funext fun s ↦ vasicekBSrc_def a₂ s T
  · rw [vasicekBSrc_def]
    field_simp [ha₂]
    ring

private theorem hasDerivAt_vasicekASrc (a₁ a₂ Sᵣ t T : ℝ) :
    HasDerivAt (fun s ↦ vasicekASrc a₁ a₂ Sᵣ s T)
      (a₁ * vasicekBSrc a₂ t T - Sᵣ ^ 2 * vasicekBSrc a₂ t T ^ 2 / 2) t := by
  have hcont : Continuous fun u ↦
      a₁ * vasicekBSrc a₂ u T - Sᵣ ^ 2 * vasicekBSrc a₂ u T ^ 2 / 2 := by
    have hB : Continuous fun u ↦ vasicekBSrc a₂ u T := by
      unfold vasicekBSrc
      fun_prop
    fun_prop
  have hint := intervalIntegral.integral_hasDerivAt_left
    (hcont.intervalIntegrable t T) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  convert hint.neg using 1
  · exact funext fun s ↦ vasicekASrc_def a₁ a₂ Sᵣ s T
  · ring

/-- **Counterexample to Equation (2.3) sign (Vasicek PDE residual)**: at the Section 4 parameters
$a_1 = 0.379 \times 0.098$, $a_2 = 0.379$, $S_r = 0.077$, $r = 0.04$, $t = 0$, $T = 1$, the source
formula `vasicekZeroCouponBondSrc` fails the Vasicek PDE (2.1) (producing a strictly negative
residual), whereas `vasicekZeroCouponBond` solves (2.1) identically. -/
theorem vasicekZeroCouponBondSrc_fails_pde :
    let a₁ : ℝ := (379 / 1000) * (98 / 1000)
    let a₂ : ℝ := 379 / 1000
    let Sr : ℝ := 77 / 1000
    let r : ℝ := 4 / 100
    deriv (fun s ↦ vasicekZeroCouponBondSrc a₁ a₂ Sr r s 1) 0 +
      (1 / 2) * Sr ^ 2 *
        deriv (deriv (fun ρ ↦ vasicekZeroCouponBondSrc a₁ a₂ Sr ρ 0 1)) r +
      vasicekDrift a₁ a₂ r *
        deriv (fun ρ ↦ vasicekZeroCouponBondSrc a₁ a₂ Sr ρ 0 1) r -
      r * vasicekZeroCouponBondSrc a₁ a₂ Sr r 0 1 ≠ 0 := by
  intro a₁ a₂ Sr r
  have ha₂ : a₂ ≠ 0 := by norm_num [a₂]
  have hZr : ∀ ρ, HasDerivAt (fun x ↦ vasicekZeroCouponBondSrc a₁ a₂ Sr x 0 1)
      (-vasicekBSrc a₂ 0 1 * vasicekZeroCouponBondSrc a₁ a₂ Sr ρ 0 1) ρ := by
    intro ρ
    have hlin : HasDerivAt (fun x ↦ vasicekASrc a₁ a₂ Sr 0 1 - vasicekBSrc a₂ 0 1 * x)
        (-vasicekBSrc a₂ 0 1) ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul (vasicekBSrc a₂ 0 1)).const_sub
        (vasicekASrc a₁ a₂ Sr 0 1)
    convert hlin.exp using 1
    · exact funext fun x ↦ vasicekZeroCouponBondSrc_def a₁ a₂ Sr x 0 1
    · rw [vasicekZeroCouponBondSrc_def]
      ring
  have hZr_fn : deriv (fun ρ ↦ vasicekZeroCouponBondSrc a₁ a₂ Sr ρ 0 1) =
      fun ρ ↦ -vasicekBSrc a₂ 0 1 * vasicekZeroCouponBondSrc a₁ a₂ Sr ρ 0 1 :=
    funext fun ρ ↦ (hZr ρ).deriv
  have hZrr : deriv (deriv (fun ρ ↦ vasicekZeroCouponBondSrc a₁ a₂ Sr ρ 0 1)) r =
      vasicekBSrc a₂ 0 1 ^ 2 * vasicekZeroCouponBondSrc a₁ a₂ Sr r 0 1 := by
    rw [hZr_fn]
    have h2 := (hZr r).const_mul (-vasicekBSrc a₂ 0 1)
    convert h2.deriv using 1
    ring
  have hZt : deriv (fun s ↦ vasicekZeroCouponBondSrc a₁ a₂ Sr r s 1) 0 =
      (((a₁ * vasicekBSrc a₂ 0 1 - Sr ^ 2 * vasicekBSrc a₂ 0 1 ^ 2 / 2) -
        (-a₂ * vasicekBSrc a₂ 0 1 + 1) * r) * vasicekZeroCouponBondSrc a₁ a₂ Sr r 0 1) := by
    have hA := hasDerivAt_vasicekASrc a₁ a₂ Sr 0 1
    have hB := (hasDerivAt_vasicekBSrc ha₂ 0 1).mul_const r
    have hexp := (hA.sub hB).exp
    have hfun : ((fun s ↦ vasicekASrc a₁ a₂ Sr s 1) - fun s ↦ vasicekBSrc a₂ s 1 * r) =
        fun s ↦ vasicekASrc a₁ a₂ Sr s 1 - vasicekBSrc a₂ s 1 * r := rfl
    rw [hfun] at hexp
    have hd := hexp.deriv
    convert hd using 1
    · exact congrFun (congrArg deriv (funext fun s ↦ vasicekZeroCouponBondSrc_def a₁ a₂ Sr r s 1)) 0
    · rw [vasicekZeroCouponBondSrc_def]
      ring
  have hres :
      deriv (fun s ↦ vasicekZeroCouponBondSrc a₁ a₂ Sr r s 1) 0 +
        (1 / 2) * Sr ^ 2 *
          deriv (deriv (fun ρ ↦ vasicekZeroCouponBondSrc a₁ a₂ Sr ρ 0 1)) r +
        vasicekDrift a₁ a₂ r *
          deriv (fun ρ ↦ vasicekZeroCouponBondSrc a₁ a₂ Sr ρ 0 1) r -
        r * vasicekZeroCouponBondSrc a₁ a₂ Sr r 0 1 =
      2 * r * (a₂ * vasicekBSrc a₂ 0 1 - 1) * vasicekZeroCouponBondSrc a₁ a₂ Sr r 0 1 := by
    rw [hZt, hZrr, congrFun hZr_fn r, vasicekDrift_def]
    ring
  rw [hres]
  have hBneg : vasicekBSrc a₂ 0 1 < 0 := vasicekBSrc_neg_at_benchmark.1
  have hZpos : 0 < vasicekZeroCouponBondSrc a₁ a₂ Sr r 0 1 := exp_pos _
  have ha₂pos : 0 < a₂ := by norm_num [a₂]
  have hrpos : 0 < r := by norm_num [r]
  have hfac : a₂ * vasicekBSrc a₂ 0 1 - 1 < 0 := by nlinarith
  have hneg :
      2 * r * (a₂ * vasicekBSrc a₂ 0 1 - 1) * vasicekZeroCouponBondSrc a₁ a₂ Sr r 0 1 < 0 := by
    nlinarith [mul_pos hrpos hZpos]
  exact hneg.ne

/-! ### Item 2: Lower bound typo in mesh-ratio compatibility interval (Section 3, line 333) -/

/-- **Counterexample to Section 3, line 333**: the printed compatibility inequality
$1/(2\rho) > \sqrt{\mu_r/\mu_x} > 2$ has no real solution at the paper's own benchmark
$\rho = 1/3$ (where $1/(2\rho) = 3/2 < 2$), whereas the corrected condition
$2\rho < \sqrt{\mu_r/\mu_x} < 1/(2\rho)$ holds at $\sqrt{\mu_r/\mu_x} = 1$ (e.g., $\mu_x = \mu_r =
1/4$) together with the full stability hypotheses `ForwardMixedStabilityCond` of Theorem 3.2. -/
theorem meshRatio_source_bound_unsatisfiable_at_third :
    let ρ : ℝ := 1 / 3
    (¬ ∃ q : ℝ, 1 / (2 * ρ) > q ∧ q > 2) ∧
      (2 * ρ < 1 ∧ (1 : ℝ) < 1 / (2 * ρ)) ∧
      ForwardMixedStabilityCond 1 4 ρ (1 / 20) 0 (1 / 5) (1 / 64) (1 / 4) 1 (1 / 20) := by
  intro ρ
  refine ⟨?_, ⟨by norm_num [ρ], by norm_num [ρ]⟩, ?_⟩
  · rintro ⟨q, h1, h2⟩
    norm_num [ρ] at h1
    linarith
  · rw [forwardMixedStabilityCond_def, meshRatioX_def, meshRatioR_def]
    have hdiv1 : ((4 : ℝ) ^ 2 * (1 / 64) / 1 ^ 2) / ((1 : ℝ) ^ 2 * (1 / 64) / (1 / 4) ^ 2) = 1 := by
      norm_num
    have hsqrt4 : sqrt ((1 : ℝ) ^ 2 * (1 / 64) / (1 / 4) ^ 2) = 1 / 2 := by
      rw [show (1 : ℝ) ^ 2 * (1 / 64) / (1 / 4) ^ 2 = (1 / 2) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
    have hsqrt4' : sqrt ((4 : ℝ) ^ 2 * (1 / 64) / 1 ^ 2) = 1 / 2 := by
      rw [show (4 : ℝ) ^ 2 * (1 / 64) / 1 ^ 2 = (1 / 2) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
    rw [hdiv1, sqrt_one, hsqrt4, hsqrt4']
    norm_num [ρ, vasicekDrift_def]

/-! ### Item 3: Diagonal corner coefficient mismatch in Equations (3.6)–(3.7) -/

/-- **Counterexample to Equations (3.6)–(3.7) corner coefficient**: for $\rho = 1/4$,
$S_x = S_r = 1$, $\Delta t = 1/4$, $\Delta x = \Delta r = 1$ ($\mu_x = \mu_r = 1/4$), and a unit
impulse $E_{1,1} = 1$ (zero at all other grid points), the central mixed stencil (3.2) yields
`centralErrorStep` $= 1/64 = \frac{\rho}{4}\sqrt{\mu_x}\sqrt{\mu_r}$, whereas the printed
$\frac{\rho}{2}\sqrt{\mu_x}\sqrt{\mu_r}$ coefficient at line 271 equals $1/32 \ne 1/64$. -/
theorem central_corner_coeff_source_mismatch :
    let ρ : ℝ := 1 / 4
    let μx : ℝ := meshRatioX 1 (1 / 4) 1
    let μr : ℝ := meshRatioR 1 (1 / 4) 1
    let E : ℤ → ℤ → ℝ := fun l m ↦ if l = 1 ∧ m = 1 then 1 else 0
    centralErrorStep 1 1 ρ 0 0 0 0 (1 / 4) 1 1 0 E 0 0 =
      (ρ / 4) * sqrt μx * sqrt μr ∧
      (ρ / 2) * sqrt μx * sqrt μr ≠ (ρ / 4) * sqrt μx * sqrt μr := by
  intro ρ μx μr E
  have hμx : μx = 1 / 4 := by norm_num [μx, meshRatioX_def]
  have hμr : μr = 1 / 4 := by norm_num [μr, meshRatioR_def]
  have hsqrt : sqrt μx = 1 / 2 ∧ sqrt μr = 1 / 2 := by
    rw [hμx, hμr, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [centralErrorStep_def]
    simp only [E, μx, μr, ρ, vasicekDrift_def]
    norm_num [hsqrt.1, hsqrt.2]
  · rw [hsqrt.1, hsqrt.2]
    norm_num [ρ]

end Papers.arxiv_1709_06517
