module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Harekrishna Das, and
   Nijamuddin Ali, "Study of LG-Holling type III predator-prey model with disease in predator",
   arXiv:1706.09144 (v1, 2017-06-28), https://arxiv.org/abs/1706.09144. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1706_09144.BoundaryStability
public import Papers.arxiv_1706_09144.InteriorLocalStability
public import Papers.arxiv_1706_09144.ParameterCases

/-!
# Concrete Stability and Instability Verification for Tables 3–6 (`paramS1`–`paramS4`)

Complete nonlinear local asymptotic stability (`ODE.IsLocallyAsymptoticallyStable`) and Lyapunov
instability (`¬ ODE.IsLyapunovStable`) verification for all feasible planar (`E₅`, `E₆`) and
interior coexistence (`E_*`) equilibria across Table 2 parameter sets `paramS1`, `paramS2`,
`paramS3`, and `paramS4` (Shaikh, Das, and Ali, `arXiv:1706.09144v1`, Section 7, Tables 3–6).

## Main declarations

* **Algebraic Jacobian & Routh–Hurwitz sign reductions**:
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqFiveJacobian_zero_zero_eq_of_vectorField_eq_zero`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqFiveJacobian_two_two_eq`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqSixJacobian_zero_zero_eq_of_vectorField_eq_zero`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqSixJacobian_one_one_eq`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqCoexistJacobian_two_one_eq`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.section5_cond_iii_of_c₃_le_c₂`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.rhA₃_pos_of_eqCoexist_poly_pos`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.rhA₃_neg_of_eqCoexist_poly_neg`.
* **Table 3 (`paramS1`)**:
  `Papers.arxiv_1706_09144.not_isLyapunovStable_eqFive_paramS1`,
  `Papers.arxiv_1706_09144.not_isLyapunovStable_eqSix_paramS1`,
  `Papers.arxiv_1706_09144.isLocallyAsymptoticallyStable_eqCoexist_paramS1`.
* **Table 4 (`paramS2`)**:
  `Papers.arxiv_1706_09144.eqFive_planar_stable_and_not_isLyapunovStable_paramS2`,
  `Papers.arxiv_1706_09144.isLocallyAsymptoticallyStable_eqSix_paramS2`.
* **Table 5 (`paramS3`)**:
  `Papers.arxiv_1706_09144.eqFive_planar_stable_and_not_isLyapunovStable_paramS3`,
  `Papers.arxiv_1706_09144.stability_eqSix_paramS3`,
  `Papers.arxiv_1706_09144.stability_eqCoexist_paramS3`.
* **Table 6 (`paramS4`)**:
  `Papers.arxiv_1706_09144.not_isLyapunovStable_eqFive_paramS4`,
  `Papers.arxiv_1706_09144.not_isLyapunovStable_eqSix_paramS4`,
  `Papers.arxiv_1706_09144.stability_eqCoexist_paramS4`.

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 7, Table 3 (`S₁`, L612–640) and Figure 1 (L508–514):
  `not_isLyapunovStable_eqFive_paramS1`, `not_isLyapunovStable_eqSix_paramS1`,
  `isLocallyAsymptoticallyStable_eqCoexist_paramS1`.
- Section 7, Table 4 (`S₂`, L649–689) and Figures 7–8 (L588–606):
  `eqFive_planar_stable_and_not_isLyapunovStable_paramS2`,
  `isLocallyAsymptoticallyStable_eqSix_paramS2`.
- Section 7, Table 5 (`S₃`, L703–743) and Figures 2–4 (L521–559):
  `eqFive_planar_stable_and_not_isLyapunovStable_paramS3`, `stability_eqSix_paramS3`,
  `stability_eqCoexist_paramS3`.
- Section 7, Table 6 (`S₄`, L752–776) and Figures 5–6 (L561–580):
  `not_isLyapunovStable_eqFive_paramS4`, `not_isLyapunovStable_eqSix_paramS4`,
  `stability_eqCoexist_paramS4`.

## Formalization notes

- Section 7, Figure 3 caption (`S₃` around `E₅`, L540–541) & Figure 8 (`S₂` around `E₅`, L604):
  both simulations start on the invariant disease-free plane `z₀ = 0`, where the `(x, y)` block of
  `E₅^I` is Hurwitz stable (`m₁₁ < 0`, `m₂₂ = -a₂ < 0`). However, in Figure 3 (L541),
  `c₃ y₅ / (x₅ + k₂)` is evaluated as `12.6285` using `c₁ = 1.7` in place of `c₃ = 1.0`; its true
  value is `a₂ c₃ / c₂ = 52 / 7 ≈ 7.4286 < 10.4238 ≈ θ y₅ + a₃`, so `m₃₃ > 0` (`m₃₃ ≈ +2.995` for
  `S₃`, and `m₃₃ ≈ +4.288` for `S₂`), rendering `E₅^I` Lyapunov unstable in the full 3D system.
-/

@[expose] public section

open Matrix Polynomial Set

namespace Papers.arxiv_1706_09144

namespace LeslieGowerParams

/-! ### 1. Algebraic Jacobian and Routh–Hurwitz Sign Reductions -/

/-- At any positive-prey equilibrium `E₅(x₅)`, `m₁₁` reduces to
`(-2 b₁ x₅^3 + a₁ x₅^2 - a₁ k₁) / (x₅^2 + k₁)`. -/
theorem eqFiveJacobian_zero_zero_eq_of_vectorField_eq_zero (P : LeslieGowerParams) {x₅ : ℝ}
    (hx₅ : x₅ ≠ 0) (hk₁x : x₅ ^ 2 + P.k₁ ≠ 0)
    (hvf : P.vectorField (P.eqFive x₅) = 0) :
    P.eqFiveJacobian x₅ 0 0 =
      (-2 * P.b₁ * x₅ ^ 3 + P.a₁ * x₅ ^ 2 - P.a₁ * P.k₁) / (x₅ ^ 2 + P.k₁) := by
  have hvf0 := congrFun hvf 0
  simp only [vectorField_apply_zero, eqFive_apply_zero, eqFive_apply_one, eqFive_apply_two,
    mul_zero, zero_div, sub_zero, Pi.zero_apply] at hvf0
  have hk₁x' : P.k₁ + x₅ ^ 2 ≠ 0 := by rw [add_comm]; exact hk₁x
  have hbal : P.c₁ * x₅ * P.eqFiveY x₅ = (P.a₁ - P.b₁ * x₅) * (x₅ ^ 2 + P.k₁) := by
    apply mul_left_cancel₀ hx₅
    field_simp [hk₁x'] at hvf0
    linear_combination -hvf0
  rw [eqFiveJacobian_apply_zero_zero]
  field_simp [hk₁x]
  linear_combination (x₅ ^ 2 - P.k₁) * hbal

/-- Linear formula in `x₅` for the transverse eigenvalue `m₃₃` at `E₅(x₅)`. -/
theorem eqFiveJacobian_two_two_eq (P : LeslieGowerParams) {x₅ : ℝ}
    (hc₂ : P.c₂ ≠ 0) (hk₂x : x₅ + P.k₂ ≠ 0) :
    P.eqFiveJacobian x₅ 2 2 =
      (P.a₃ * P.c₂ - P.a₂ * P.c₃ + P.a₂ * (P.k₂ + x₅) * P.theta) / P.c₂ := by
  rw [eqFiveJacobian_apply_two_two, eqFiveY_def]
  field_simp [hc₂, hk₂x]; ring

/-- At any positive-prey equilibrium `E₆(x₆)`, `m₁₁` reduces to
`(-2 b₁ x₆^3 + a₁ x₆^2 - a₁ k₁) / (x₆^2 + k₁)`. -/
theorem eqSixJacobian_zero_zero_eq_of_vectorField_eq_zero (P : LeslieGowerParams) {x₆ : ℝ}
    (hx₆ : x₆ ≠ 0) (hk₁x : x₆ ^ 2 + P.k₁ ≠ 0)
    (hvf : P.vectorField (P.eqSix x₆) = 0) :
    P.eqSixJacobian x₆ 0 0 =
      (-2 * P.b₁ * x₆ ^ 3 + P.a₁ * x₆ ^ 2 - P.a₁ * P.k₁) / (x₆ ^ 2 + P.k₁) := by
  have hvf0 := congrFun hvf 0
  simp only [vectorField_apply_zero, eqSix_apply_zero, eqSix_apply_one, eqSix_apply_two,
    mul_zero, zero_div, sub_zero, Pi.zero_apply] at hvf0
  have hk₁x' : P.k₁ + x₆ ^ 2 ≠ 0 := by rw [add_comm]; exact hk₁x
  have hbal : P.p * P.c₁ * x₆ * P.eqSixZ x₆ = (P.a₁ - P.b₁ * x₆) * (x₆ ^ 2 + P.k₁) := by
    apply mul_left_cancel₀ hx₆
    field_simp [hk₁x'] at hvf0
    linear_combination -hvf0
  rw [eqSixJacobian_apply_zero_zero]
  field_simp [hk₁x]
  linear_combination (x₆ ^ 2 - P.k₁) * hbal

/-- Linear formula in `x₆` for the transverse eigenvalue `m₂₂` at `E₆(x₆)`. -/
theorem eqSixJacobian_one_one_eq (P : LeslieGowerParams) {x₆ : ℝ}
    (hc₃ : P.c₃ ≠ 0) (hk₂x : x₆ + P.k₂ ≠ 0) :
    P.eqSixJacobian x₆ 1 1 =
      (P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + x₆) * P.theta)) / P.c₃ := by
  rw [eqSixJacobian_apply_one_one, eqSixZ_def]
  field_simp [hc₃, hk₂x]; ring

/-- Factored formula for the `(2, 1)` coexistence Jacobian entry `m₃₂` at `E_*(x_*)`. -/
theorem eqCoexistJacobian_two_one_eq (P : LeslieGowerParams) {x_ : ℝ}
    (hk₂x : x_ + P.k₂ ≠ 0) :
    P.eqCoexistJacobian x_ 2 1 =
      P.eqCoexistZ x_ * (P.theta * (x_ + P.k₂) - P.c₃) / (x_ + P.k₂) := by
  rw [eqCoexistJacobian_apply_two_one]
  apply mul_right_cancel₀ hk₂x
  rw [sub_mul, div_mul_cancel₀ _ hk₂x, div_mul_cancel₀ _ hk₂x]
  ring

/-- Sufficient polynomial criterion for the third signed combination of Section 5.1 `(iii)` when
`c₃ ≤ c₂`. -/
theorem section5_cond_iii_of_c₃_le_c₂ (P : LeslieGowerParams) (hP : P.IsPositive) {x_ : ℝ}
    (hx_ : 0 < x_) (hy_ : 0 < P.eqCoexistY x_) (hz_ : 0 < P.eqCoexistZ x_)
    (hc₃_le : P.c₃ ≤ P.c₂)
    (hineq : P.p * P.c₁ * P.c₂ * x_ ^ 2 <
      P.c₃ * (P.c₂ + P.theta * (x_ + P.k₂)) * (x_ ^ 2 + P.k₁)) :
    0 < P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 1 2 +
      P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 1 2 +
      P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 1 0 := by
  set y := P.eqCoexistY x_
  set z := P.eqCoexistZ x_
  have hk₁x : 0 < x_ ^ 2 + P.k₁ := by positivity [hP.k₁_pos]
  have hk₂x : 0 < x_ + P.k₂ := by linarith [hP.k₂_pos]
  have hS : 0 < y + z := add_pos hy_ hz_
  have hc_ge : P.c₃ * (y + z) ≤ P.c₂ * y + P.c₃ * z := by nlinarith
  have hfac_pos : 0 < y * (P.c₂ + P.theta * (x_ + P.k₂)) / (x_ + P.k₂) ^ 2 :=
    div_pos (mul_pos hy_ (by positivity [hP.c₂_pos, hP.theta_pos])) (sq_pos_of_pos hk₂x)
  have hterm12 : P.c₃ * (y + z) * y * (P.c₂ + P.theta * (x_ + P.k₂)) / (x_ + P.k₂) ^ 2 ≤
      P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 1 2 +
        P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 1 2 := by
    have heq : P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 1 2 +
        P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 1 2 =
        (P.c₂ * y + P.c₃ * z) * (y * (P.c₂ + P.theta * (x_ + P.k₂)) / (x_ + P.k₂) ^ 2) := by
      rw [eqCoexistJacobian_apply_one_one, eqCoexistJacobian_apply_one_two,
        eqCoexistJacobian_apply_two_two]
      dsimp only [y, z]; field_simp [hk₂x.ne']; ring
    rw [heq, show P.c₃ * (y + z) * y * (P.c₂ + P.theta * (x_ + P.k₂)) / (x_ + P.k₂) ^ 2 =
      (P.c₃ * (y + z)) * (y * (P.c₂ + P.theta * (x_ + P.k₂)) / (x_ + P.k₂) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right hc_ge hfac_pos.le
  have hdiff : P.c₃ * (y + z) * y * (P.c₂ + P.theta * (x_ + P.k₂)) / (x_ + P.k₂) ^ 2 +
      P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 1 0 =
      y * (y + z) / ((x_ ^ 2 + P.k₁) * (x_ + P.k₂) ^ 2) *
        (P.c₃ * (P.c₂ + P.theta * (x_ + P.k₂)) * (x_ ^ 2 + P.k₁) -
          P.p * P.c₁ * P.c₂ * x_ ^ 2) := by
    rw [eqCoexistJacobian_apply_zero_two, eqCoexistJacobian_apply_one_zero]
    dsimp only [y, z]; field_simp [hk₁x.ne', hk₂x.ne']; ring
  have hpos_rhs : 0 < y * (y + z) / ((x_ ^ 2 + P.k₁) * (x_ + P.k₂) ^ 2) *
      (P.c₃ * (P.c₂ + P.theta * (x_ + P.k₂)) * (x_ ^ 2 + P.k₁) -
        P.p * P.c₁ * P.c₂ * x_ ^ 2) :=
    mul_pos (div_pos (mul_pos hy_ hS) (mul_pos hk₁x (sq_pos_of_pos hk₂x))) (sub_pos.mpr hineq)
  linarith

private lemma rhA₃_eq_coexist_poly_mul (P : LeslieGowerParams) (hP : P.IsPositive) {x_ : ℝ}
    (hx_ : 0 < x_) (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0) :
    rhA₃ (P.eqCoexistJacobian x_) =
      P.eqCoexistY x_ * P.eqCoexistZ x_ * P.theta /
        ((x_ + P.k₂) * (x_ ^ 2 + P.k₁) * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃)) *
        ((2 * P.b₁ * x_ ^ 3 - P.a₁ * x_ ^ 2 + P.a₁ * P.k₁) *
          (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃) ^ 2 -
          (P.a₂ - P.a₃) * P.c₁ * x_ ^ 2 * (P.c₃ - P.p * P.c₂)) := by
  have hk₁x : 0 < x_ ^ 2 + P.k₁ := by positivity [hP.k₁_pos]
  have hk₂x : 0 < x_ + P.k₂ := by linarith [hP.k₂_pos]
  set q := P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃
  rw [P.rhA₃_eqCoexistJacobian_eq hP.theta_pos.ne' hk₁x.ne' hk₂x.ne' hden,
    P.eqCoexistJacobian_zero_zero_eq_of_vectorField_eq_zero hx_.ne' hk₁x.ne' hvf,
    show P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ = q from rfl]
  field_simp [hk₁x.ne', hk₂x.ne', hden]; ring

/-- Polynomial positivity criterion for `rhA₃ > 0` at a feasible coexistence equilibrium. -/
theorem rhA₃_pos_of_eqCoexist_poly_pos (P : LeslieGowerParams) (hP : P.IsPositive) {x_ : ℝ}
    (hx_ : 0 < x_) (hy_ : 0 < P.eqCoexistY x_) (hz_ : 0 < P.eqCoexistZ x_)
    (hden : 0 < P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (hpoly : 0 < (2 * P.b₁ * x_ ^ 3 - P.a₁ * x_ ^ 2 + P.a₁ * P.k₁) *
        (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃) ^ 2 -
        (P.a₂ - P.a₃) * P.c₁ * x_ ^ 2 * (P.c₃ - P.p * P.c₂)) :
    0 < rhA₃ (P.eqCoexistJacobian x_) := by
  have hk₁x : 0 < x_ ^ 2 + P.k₁ := by positivity [hP.k₁_pos]
  have hk₂x : 0 < x_ + P.k₂ := by linarith [hP.k₂_pos]
  rw [P.rhA₃_eq_coexist_poly_mul hP hx_ hden.ne' hvf]
  exact mul_pos
    (div_pos (mul_pos (mul_pos hy_ hz_) hP.theta_pos) (mul_pos (mul_pos hk₂x hk₁x) hden)) hpoly

/-- Polynomial negativity criterion for `rhA₃ < 0` at a feasible coexistence equilibrium. -/
theorem rhA₃_neg_of_eqCoexist_poly_neg (P : LeslieGowerParams) (hP : P.IsPositive) {x_ : ℝ}
    (hx_ : 0 < x_) (hy_ : 0 < P.eqCoexistY x_) (hz_ : 0 < P.eqCoexistZ x_)
    (hden : 0 < P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (hpoly : (2 * P.b₁ * x_ ^ 3 - P.a₁ * x_ ^ 2 + P.a₁ * P.k₁) *
        (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃) ^ 2 -
        (P.a₂ - P.a₃) * P.c₁ * x_ ^ 2 * (P.c₃ - P.p * P.c₂) < 0) :
    rhA₃ (P.eqCoexistJacobian x_) < 0 := by
  have hk₁x : 0 < x_ ^ 2 + P.k₁ := by positivity [hP.k₁_pos]
  have hk₂x : 0 < x_ + P.k₂ := by linarith [hP.k₂_pos]
  rw [P.rhA₃_eq_coexist_poly_mul hP hx_ hden.ne' hvf]
  exact mul_neg_of_pos_of_neg
    (div_pos (mul_pos (mul_pos hy_ hz_) hP.theta_pos) (mul_pos (mul_pos hk₂x hk₁x) hden)) hpoly

end LeslieGowerParams

private lemma pow_two_bounds {x lo hi : ℝ} (hlo : 0 ≤ lo) (hx : x ∈ Set.Ioo lo hi) :
    lo ^ 2 < x ^ 2 ∧ x ^ 2 < hi ^ 2 :=
  ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2]⟩

private lemma pow_three_bounds {x lo hi : ℝ} (hlo : 0 ≤ lo) (hx : x ∈ Set.Ioo lo hi) :
    lo ^ 3 < x ^ 3 ∧ x ^ 3 < hi ^ 3 := by
  obtain ⟨h2l, h2u⟩ := pow_two_bounds hlo hx
  exact ⟨by nlinarith [hx.1, sq_nonneg lo], by nlinarith [hx.1, hx.2, sq_nonneg x]⟩

/-! ### 2. Table 3 (`paramS1`) Stability and Instability -/

/-- **Table 3 (`paramS1`, `E₅^I`)**: the unique disease-free equilibrium `E₅(x₅)` of `paramS1`
is Lyapunov unstable (`m₃₃ > 0`). -/
theorem not_isLyapunovStable_eqFive_paramS1 :
    ∃ x₅ ∈ Set.Ioo (51 / 100 : ℝ) (52 / 100),
      (∀ x : ℝ, paramS1.polyQ.eval x = 0 ↔ x = x₅) ∧
      0 < paramS1.eqFiveY x₅ ∧
      paramS1.vectorField (paramS1.eqFive x₅) = 0 ∧
      ¬ ODE.IsLyapunovStable paramS1.vectorField (paramS1.eqFive x₅) := by
  obtain ⟨x₅, hx₅, huniq, hy₅, hvf⟩ := exists_unique_root_polyQ_paramS1
  have hP := paramS1_isBiological.isPositive
  refine ⟨x₅, hx₅, huniq, hy₅, hvf,
    paramS1.not_isLyapunovStable_eqFive_of_m₃₃_pos hP.k₁_pos
      (by linarith [hP.k₂_pos, hx₅.1]) hvf ?_⟩
  rw [paramS1.eqFiveJacobian_two_two_eq hP.c₂_pos.ne' (by linarith [hP.k₂_pos, hx₅.1])]
  refine div_pos ?_ hP.c₂_pos
  simp only [paramS1_a₂, paramS1_a₃, paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]
  linarith [hx₅.1]

/-- **Table 3 (`paramS1`, `E₆^I`)**: the unique susceptible-free equilibrium `E₆(x₆)` of `paramS1`
is Lyapunov unstable (`m₂₂ > 0`). -/
theorem not_isLyapunovStable_eqSix_paramS1 :
    ∃ x₆ ∈ Set.Ioo (59 : ℝ) 60,
      (∀ x : ℝ, paramS1.polyR.eval x = 0 ↔ x = x₆) ∧
      0 < paramS1.eqSixZ x₆ ∧
      paramS1.vectorField (paramS1.eqSix x₆) = 0 ∧
      ¬ ODE.IsLyapunovStable paramS1.vectorField (paramS1.eqSix x₆) := by
  obtain ⟨x₆, hx₆, huniq, hz₆, hvf⟩ := exists_unique_root_polyR_paramS1
  have hP := paramS1_isBiological.isPositive
  refine ⟨x₆, hx₆, huniq, hz₆, hvf,
    paramS1.not_isLyapunovStable_eqSix_of_m₂₂_pos hP.k₁_pos
      (by linarith [hP.k₂_pos, hx₆.1]) hvf ?_⟩
  rw [paramS1.eqSixJacobian_one_one_eq hP.c₃_pos.ne' (by linarith [hP.k₂_pos, hx₆.1])]
  refine div_pos ?_ hP.c₃_pos
  simp only [paramS1_a₂, paramS1_a₃, paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]
  linarith [hx₆.2]

/-- **Table 3 & Figure 1 (`paramS1`, `E_*^I`)**: the unique feasible coexistence equilibrium
`E_*(x_*)` of `paramS1` satisfies all hypotheses of Section 5.1 (including `A₃ > 0`) and is
locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_eqCoexist_paramS1 :
    ∃ x_ ∈ Set.Ioo (56434 / 1000 : ℝ) (56435 / 1000),
      paramS1.eqCoexist x_ ∈ posOrthant ∧
      paramS1.vectorField (paramS1.eqCoexist x_) = 0 ∧
      ODE.IsLocallyAsymptoticallyStable paramS1.vectorField (paramS1.eqCoexist x_) := by
  obtain ⟨_, _, x_, hx_, _, hpos, hvf⟩ := exists_two_roots_polyP_paramS1
  have hP := paramS1_isBiological.isPositive
  have hx_pos : 0 < x_ := by linarith [hx_.1]
  have hy_ : 0 < paramS1.eqCoexistY x_ := by
    simpa [LeslieGowerParams.eqCoexist_apply_one] using hpos 1
  have hz_ : 0 < paramS1.eqCoexistZ x_ := by
    simpa [LeslieGowerParams.eqCoexist_apply_two] using hpos 2
  have hden : 0 < paramS1.theta * x_ + paramS1.k₂ * paramS1.theta + paramS1.c₂ - paramS1.c₃ := by
    simp only [paramS1_theta, paramS1_k₂, paramS1_c₂, paramS1_c₃]; linarith [hx_.1]
  obtain ⟨h2l, h2u⟩ := pow_two_bounds (by norm_num) hx_
  obtain ⟨h3l, _⟩ := pow_three_bounds (by norm_num) hx_
  have hi : paramS1.eqCoexistJacobian x_ 0 0 < 0 := by
    have hk₁x : 0 < x_ ^ 2 + paramS1.k₁ := by positivity [hP.k₁_pos]
    rw [paramS1.eqCoexistJacobian_zero_zero_eq_of_vectorField_eq_zero hx_pos.ne' hk₁x.ne' hvf]
    refine div_neg_of_neg_of_pos ?_ hk₁x
    simp only [paramS1_b₁, paramS1_a₁, paramS1_k₁]; linarith
  have hii : 0 < paramS1.eqCoexistJacobian x_ 2 1 := by
    rw [paramS1.eqCoexistJacobian_two_one_eq (by linarith [hP.k₂_pos])]
    refine div_pos (mul_pos hz_ ?_) (by linarith [hP.k₂_pos])
    simp only [paramS1_theta, paramS1_k₂, paramS1_c₃]; linarith [hx_.1]
  have hiii := paramS1.section5_cond_iii_of_c₃_le_c₂ hP hx_pos hy_ hz_
    (by simp only [paramS1_c₂, paramS1_c₃]; norm_num) (by
      simp only [paramS1_p, paramS1_c₁, paramS1_c₂, paramS1_c₃, paramS1_theta, paramS1_k₂,
        paramS1_k₁]
      nlinarith [hx_.1])
  have hA₃ : 0 < rhA₃ (paramS1.eqCoexistJacobian x_) := by
    refine paramS1.rhA₃_pos_of_eqCoexist_poly_pos hP hx_pos hy_ hz_ hden hvf ?_
    simp only [paramS1_b₁, paramS1_a₁, paramS1_k₁, paramS1_theta, paramS1_k₂, paramS1_c₂,
      paramS1_c₃, paramS1_a₂, paramS1_a₃, paramS1_c₁, paramS1_p]
    have hq_lo : (937 / 10000 : ℝ) * (56434 / 1000) + 160 * (937 / 10000) + 197 / 100 - 39 / 20 <
        937 / 10000 * x_ + 160 * (937 / 10000) + 197 / 100 - 39 / 20 := by linarith [hx_.1]
    have hw_lo : (0 : ℝ) < 2 * (3 / 40) * (56434 / 1000) ^ 3 - 9 / 2 * (56435 / 1000) ^ 2 +
        9 / 2 * 100 := by norm_num
    have hsq_q : ((937 / 10000 : ℝ) * (56434 / 1000) + 160 * (937 / 10000) +
        197 / 100 - 39 / 20) ^ 2 <
        (937 / 10000 * x_ + 160 * (937 / 10000) + 197 / 100 - 39 / 20) ^ 2 := by nlinarith
    nlinarith
  exact ⟨x_, hx_, hpos, hvf,
    paramS1.isLocallyAsymptoticallyStable_eqCoexist_of_section5 hP hx_pos hy_ hz_ hden.ne' hvf
      hi hii (Or.inr (Or.inr hiii)) hA₃⟩

/-! ### 3. Table 4 (`paramS2`) Stability and Instability -/

/-- **Table 4 & Figure 8 (`paramS2`, `E₅^I`)**: the unique disease-free equilibrium `E₅(x₅)` of
`paramS2` is planar-stable in the `(x, y)` block (`m₁₁ < 0`, matching `z₀ = 0` in Figure 8) but
Lyapunov unstable in the full 3D system (`m₃₃ > 0`). -/
theorem eqFive_planar_stable_and_not_isLyapunovStable_paramS2 :
    ∃ x₅ ∈ Set.Ioo (37 / 10 : ℝ) (38 / 10),
      (∀ x : ℝ, paramS2.polyQ.eval x = 0 ↔ x = x₅) ∧
      0 < paramS2.eqFiveY x₅ ∧
      paramS2.vectorField (paramS2.eqFive x₅) = 0 ∧
      paramS2.eqFiveJacobian x₅ 0 0 < 0 ∧
      0 < paramS2.eqFiveJacobian x₅ 2 2 ∧
      ¬ ODE.IsLyapunovStable paramS2.vectorField (paramS2.eqFive x₅) := by
  obtain ⟨x₅, hx₅, huniq, hy₅, hvf⟩ := exists_unique_root_polyQ_paramS2
  have hP := paramS2_isBiological.isPositive
  have hx₅_pos : 0 < x₅ := by linarith [hx₅.1]
  obtain ⟨_, h2u⟩ := pow_two_bounds (by norm_num) hx₅
  obtain ⟨h3l, _⟩ := pow_three_bounds (by norm_num) hx₅
  have hm₁₁ : paramS2.eqFiveJacobian x₅ 0 0 < 0 := by
    have hk₁x : 0 < x₅ ^ 2 + paramS2.k₁ := by positivity [hP.k₁_pos]
    rw [paramS2.eqFiveJacobian_zero_zero_eq_of_vectorField_eq_zero hx₅_pos.ne' hk₁x.ne' hvf]
    refine div_neg_of_neg_of_pos ?_ hk₁x
    simp only [paramS2_b₁, paramS2_a₁, paramS2_k₁]; linarith
  have hm₃₃ : 0 < paramS2.eqFiveJacobian x₅ 2 2 := by
    rw [paramS2.eqFiveJacobian_two_two_eq hP.c₂_pos.ne' (by linarith [hP.k₂_pos])]
    refine div_pos ?_ hP.c₂_pos
    simp only [paramS2_a₂, paramS2_a₃, paramS2_c₂, paramS2_c₃, paramS2_k₂, paramS2_theta]
    linarith [hx₅.1]
  exact ⟨x₅, hx₅, huniq, hy₅, hvf, hm₁₁, hm₃₃,
    paramS2.not_isLyapunovStable_eqFive_of_m₃₃_pos hP.k₁_pos (by linarith [hP.k₂_pos]) hvf hm₃₃⟩

/-- **Table 4 & Figure 7 (`paramS2`, `E₆^I`)**: the unique susceptible-free equilibrium `E₆(x₆)` of
`paramS2` is locally asymptotically stable in 3D. -/
theorem isLocallyAsymptoticallyStable_eqSix_paramS2 :
    ∃ x₆ ∈ Set.Ioo (57 : ℝ) 58,
      (∀ x : ℝ, paramS2.polyR.eval x = 0 ↔ x = x₆) ∧
      0 < paramS2.eqSixZ x₆ ∧
      paramS2.vectorField (paramS2.eqSix x₆) = 0 ∧
      ODE.IsLocallyAsymptoticallyStable paramS2.vectorField (paramS2.eqSix x₆) := by
  obtain ⟨x₆, hx₆, huniq, hz₆, hvf⟩ := exists_unique_root_polyR_paramS2
  have hP := paramS2_isBiological.isPositive
  have hx₆_pos : 0 < x₆ := by linarith [hx₆.1]
  obtain ⟨_, h2u⟩ := pow_two_bounds (by norm_num) hx₆
  obtain ⟨h3l, _⟩ := pow_three_bounds (by norm_num) hx₆
  have hm₁₁ : paramS2.eqSixJacobian x₆ 0 0 < 0 := by
    have hk₁x : 0 < x₆ ^ 2 + paramS2.k₁ := by positivity [hP.k₁_pos]
    rw [paramS2.eqSixJacobian_zero_zero_eq_of_vectorField_eq_zero hx₆_pos.ne' hk₁x.ne' hvf]
    refine div_neg_of_neg_of_pos ?_ hk₁x
    simp only [paramS2_b₁, paramS2_a₁, paramS2_k₁]; linarith
  have hm₂₂ : paramS2.eqSixJacobian x₆ 1 1 < 0 := by
    rw [paramS2.eqSixJacobian_one_one_eq hP.c₃_pos.ne' (by linarith [hP.k₂_pos])]
    refine div_neg_of_neg_of_pos ?_ hP.c₃_pos
    simp only [paramS2_a₂, paramS2_a₃, paramS2_c₂, paramS2_c₃, paramS2_k₂, paramS2_theta]
    linarith [hx₆.1]
  rw [LeslieGowerParams.eqSixJacobian_apply_zero_zero] at hm₁₁
  rw [LeslieGowerParams.eqSixJacobian_apply_one_one] at hm₂₂
  exact ⟨x₆, hx₆, huniq, hz₆, hvf, paramS2.isLocallyAsymptoticallyStable_eqSix hP hx₆_pos hvf
    (by linarith) (by linarith)⟩

/-! ### 4. Table 5 (`paramS3`) Stability and Instability -/

/-- **Table 5 & Figure 3 (`paramS3`, `E₅^I`)**: the unique feasible disease-free equilibrium
`E₅(x₅)` of `paramS3` satisfies planar `(x, y)` stability (`m₁₁ < 0`, matching `z₀ = 0` in
Figure 3) but has `m₃₃ > 0` (`¬ ODE.IsLyapunovStable` in 3D, correcting the `c₁` vs `c₃`
evaluation misprint in the caption of Figure 3). -/
theorem eqFive_planar_stable_and_not_isLyapunovStable_paramS3 :
    ∃ x₅ ∈ Set.Ioo (35 / 100 : ℝ) (36 / 100),
      0 < paramS3.eqFiveY x₅ ∧
      paramS3.vectorField (paramS3.eqFive x₅) = 0 ∧
      paramS3.eqFiveJacobian x₅ 0 0 < 0 ∧
      0 < paramS3.eqFiveJacobian x₅ 2 2 ∧
      ¬ ODE.IsLyapunovStable paramS3.vectorField (paramS3.eqFive x₅) := by
  obtain ⟨_, _, _, _, x₅, hx₅, _, _, _, hy₅, hvf⟩ := exists_three_roots_polyQ_paramS3
  have hP := paramS3_isBiological.isPositive
  have hx₅_pos : 0 < x₅ := by linarith [hx₅.1]
  obtain ⟨_, h2u⟩ := pow_two_bounds (by norm_num) hx₅
  obtain ⟨h3l, _⟩ := pow_three_bounds (by norm_num) hx₅
  have hm₁₁ : paramS3.eqFiveJacobian x₅ 0 0 < 0 := by
    have hk₁x : 0 < x₅ ^ 2 + paramS3.k₁ := by positivity [hP.k₁_pos]
    rw [paramS3.eqFiveJacobian_zero_zero_eq_of_vectorField_eq_zero hx₅_pos.ne' hk₁x.ne' hvf]
    refine div_neg_of_neg_of_pos ?_ hk₁x
    simp only [paramS3_b₁, paramS3_a₁, paramS3_k₁]; linarith
  have hm₃₃ : 0 < paramS3.eqFiveJacobian x₅ 2 2 := by
    rw [paramS3.eqFiveJacobian_two_two_eq hP.c₂_pos.ne' (by linarith [hP.k₂_pos])]
    refine div_pos ?_ hP.c₂_pos
    simp only [paramS3_a₂, paramS3_a₃, paramS3_c₂, paramS3_c₃, paramS3_k₂, paramS3_theta]
    linarith [hx₅.1]
  exact ⟨x₅, hx₅, hy₅, hvf, hm₁₁, hm₃₃,
    paramS3.not_isLyapunovStable_eqFive_of_m₃₃_pos hP.k₁_pos (by linarith [hP.k₂_pos]) hvf hm₃₃⟩

/-- **Table 5 & Figure 4 (`paramS3`, `E₆^I`, `E₆^II`, `E₆^III`)**: of the three feasible
susceptible-free equilibria of `paramS3`, `E₆^II` (`x ∈ (2.6, 2.7)`) and `E₆^III`
(`x ∈ (30.1, 30.2)`) are Lyapunov unstable, while `E₆^I` (`x ∈ (6244, 6245)`) is locally
asymptotically stable. -/
theorem stability_eqSix_paramS3 :
    ∃ x₆₂ ∈ Set.Ioo (26 / 10 : ℝ) (27 / 10),
      ∃ x₆₃ ∈ Set.Ioo (301 / 10 : ℝ) (302 / 10),
      ∃ x₆₁ ∈ Set.Ioo (6244 : ℝ) 6245,
      (∀ x : ℝ, paramS3.polyR.eval x = 0 ↔ x = x₆₂ ∨ x = x₆₃ ∨ x = x₆₁) ∧
      ¬ ODE.IsLyapunovStable paramS3.vectorField (paramS3.eqSix x₆₂) ∧
      ¬ ODE.IsLyapunovStable paramS3.vectorField (paramS3.eqSix x₆₃) ∧
      ODE.IsLocallyAsymptoticallyStable paramS3.vectorField (paramS3.eqSix x₆₁) := by
  obtain ⟨x₆₂, hx₂, x₆₃, hx₃, x₆₁, hx₁, _, _, huniq, ⟨_, hvf₂⟩, ⟨_, hvf₃⟩, ⟨_, hvf₁⟩⟩ :=
    exists_three_roots_polyR_paramS3
  have hP := paramS3_isBiological.isPositive
  have mk_instab {x : ℝ} (hx_pos : 0 < x) (hx_hi : x < 31)
      (hvf : paramS3.vectorField (paramS3.eqSix x) = 0) :
      ¬ ODE.IsLyapunovStable paramS3.vectorField (paramS3.eqSix x) := by
    refine paramS3.not_isLyapunovStable_eqSix_of_m₂₂_pos hP.k₁_pos
      (by linarith [hP.k₂_pos]) hvf ?_
    rw [paramS3.eqSixJacobian_one_one_eq hP.c₃_pos.ne' (by linarith [hP.k₂_pos])]
    refine div_pos ?_ hP.c₃_pos
    simp only [paramS3_a₂, paramS3_a₃, paramS3_c₂, paramS3_c₃, paramS3_k₂, paramS3_theta]
    linarith
  have hx₁_pos : 0 < x₆₁ := by linarith [hx₁.1]
  obtain ⟨_, h2u⟩ := pow_two_bounds (by norm_num) hx₁
  obtain ⟨h3l, _⟩ := pow_three_bounds (by norm_num) hx₁
  have hm₁₁ : paramS3.eqSixJacobian x₆₁ 0 0 < 0 := by
    have hk₁x : 0 < x₆₁ ^ 2 + paramS3.k₁ := by positivity [hP.k₁_pos]
    rw [paramS3.eqSixJacobian_zero_zero_eq_of_vectorField_eq_zero hx₁_pos.ne' hk₁x.ne' hvf₁]
    refine div_neg_of_neg_of_pos ?_ hk₁x
    simp only [paramS3_b₁, paramS3_a₁, paramS3_k₁]; linarith
  have hm₂₂ : paramS3.eqSixJacobian x₆₁ 1 1 < 0 := by
    rw [paramS3.eqSixJacobian_one_one_eq hP.c₃_pos.ne' (by linarith [hP.k₂_pos])]
    refine div_neg_of_neg_of_pos ?_ hP.c₃_pos
    simp only [paramS3_a₂, paramS3_a₃, paramS3_c₂, paramS3_c₃, paramS3_k₂, paramS3_theta]
    linarith [hx₁.1]
  rw [LeslieGowerParams.eqSixJacobian_apply_zero_zero] at hm₁₁
  rw [LeslieGowerParams.eqSixJacobian_apply_one_one] at hm₂₂
  exact ⟨x₆₂, hx₂, x₆₃, hx₃, x₆₁, hx₁, huniq,
    mk_instab (by linarith [hx₂.1]) (by linarith [hx₂.2]) hvf₂,
    mk_instab (by linarith [hx₃.1]) (by linarith [hx₃.2]) hvf₃,
    paramS3.isLocallyAsymptoticallyStable_eqSix hP hx₁_pos hvf₁ (by linarith) (by linarith)⟩

/-- **Table 5 & Figure 2 (`paramS3`, `E_*^I`, `E_*^II`)**: of the two feasible coexistence
equilibria of `paramS3`, `E_*^I` (`x ∈ (0.599, 0.6)`) is locally asymptotically stable while
`E_*^II` (`x ∈ (73.6, 73.7)`) is Lyapunov unstable (`A₃ < 0`). -/
theorem stability_eqCoexist_paramS3 :
    ∃ x₁ ∈ Set.Ioo (599 / 1000 : ℝ) (6 / 10),
      ∃ x₂ ∈ Set.Ioo (736 / 10 : ℝ) (737 / 10),
      (paramS3.eqCoexist x₁ ∈ posOrthant ∧
        paramS3.vectorField (paramS3.eqCoexist x₁) = 0 ∧
        ODE.IsLocallyAsymptoticallyStable paramS3.vectorField (paramS3.eqCoexist x₁)) ∧
      (paramS3.eqCoexist x₂ ∈ posOrthant ∧
        paramS3.vectorField (paramS3.eqCoexist x₂) = 0 ∧
        ¬ ODE.IsLyapunovStable paramS3.vectorField (paramS3.eqCoexist x₂)) := by
  obtain ⟨_, _, x₁, hx₁, x₂, hx₂, _, _, _, _, _, _, ⟨hpos₁, hvf₁⟩, ⟨hpos₂, hvf₂⟩, _⟩ :=
    exists_four_roots_polyP_paramS3
  have hP := paramS3_isBiological.isPositive
  have hx₁_pos : 0 < x₁ := by linarith [hx₁.1]
  have hy₁ : 0 < paramS3.eqCoexistY x₁ := by
    simpa [LeslieGowerParams.eqCoexist_apply_one] using hpos₁ 1
  have hz₁ : 0 < paramS3.eqCoexistZ x₁ := by
    simpa [LeslieGowerParams.eqCoexist_apply_two] using hpos₁ 2
  have hden₁ : 0 < paramS3.theta * x₁ + paramS3.k₂ * paramS3.theta + paramS3.c₂ - paramS3.c₃ := by
    simp only [paramS3_theta, paramS3_k₂, paramS3_c₂, paramS3_c₃]; linarith [hx₁.1]
  obtain ⟨h2l₁, h2u₁⟩ := pow_two_bounds (by norm_num) hx₁
  obtain ⟨h3l₁, _⟩ := pow_three_bounds (by norm_num) hx₁
  have hi₁ : paramS3.eqCoexistJacobian x₁ 0 0 < 0 := by
    have hk₁x : 0 < x₁ ^ 2 + paramS3.k₁ := by positivity [hP.k₁_pos]
    rw [paramS3.eqCoexistJacobian_zero_zero_eq_of_vectorField_eq_zero hx₁_pos.ne' hk₁x.ne' hvf₁]
    refine div_neg_of_neg_of_pos ?_ hk₁x
    simp only [paramS3_b₁, paramS3_a₁, paramS3_k₁]; linarith
  have hii₁ : 0 < paramS3.eqCoexistJacobian x₁ 2 1 := by
    rw [paramS3.eqCoexistJacobian_two_one_eq (by linarith [hP.k₂_pos])]
    refine div_pos (mul_pos hz₁ ?_) (by linarith [hP.k₂_pos])
    simp only [paramS3_theta, paramS3_k₂, paramS3_c₃]; linarith [hx₁.1]
  have hiii₁ := paramS3.section5_cond_iii_of_c₃_le_c₂ hP hx₁_pos hy₁ hz₁
    (by simp only [paramS3_c₂, paramS3_c₃]; norm_num) (by
      simp only [paramS3_p, paramS3_c₁, paramS3_c₂, paramS3_c₃, paramS3_theta, paramS3_k₂,
        paramS3_k₁]
      nlinarith [hx₁.1])
  have hA₃_₁ : 0 < rhA₃ (paramS3.eqCoexistJacobian x₁) := by
    refine paramS3.rhA₃_pos_of_eqCoexist_poly_pos hP hx₁_pos hy₁ hz₁ hden₁ hvf₁ ?_
    simp only [paramS3_b₁, paramS3_a₁, paramS3_k₁, paramS3_theta, paramS3_k₂, paramS3_c₂,
      paramS3_c₃, paramS3_a₂, paramS3_a₃, paramS3_c₁, paramS3_p]
    have hsq_q : ((217 / 10000 : ℝ) * (599 / 1000) + 55 * (217 / 10000) + 21 / 20 - 1) ^ 2 <
        (217 / 10000 * x₁ + 55 * (217 / 10000) + 21 / 20 - 1) ^ 2 := by nlinarith [hx₁.1]
    nlinarith
  have hx₂_pos : 0 < x₂ := by linarith [hx₂.1]
  have hy₂ : 0 < paramS3.eqCoexistY x₂ := by
    simpa [LeslieGowerParams.eqCoexist_apply_one] using hpos₂ 1
  have hz₂ : 0 < paramS3.eqCoexistZ x₂ := by
    simpa [LeslieGowerParams.eqCoexist_apply_two] using hpos₂ 2
  have hden₂ : 0 < paramS3.theta * x₂ + paramS3.k₂ * paramS3.theta + paramS3.c₂ - paramS3.c₃ := by
    simp only [paramS3_theta, paramS3_k₂, paramS3_c₂, paramS3_c₃]; linarith [hx₂.1]
  obtain ⟨h2l₂, _⟩ := pow_two_bounds (by norm_num) hx₂
  obtain ⟨_, h3u₂⟩ := pow_three_bounds (by norm_num) hx₂
  have hA₃_₂ : rhA₃ (paramS3.eqCoexistJacobian x₂) < 0 := by
    refine paramS3.rhA₃_neg_of_eqCoexist_poly_neg hP hx₂_pos hy₂ hz₂ hden₂ hvf₂ ?_
    simp only [paramS3_b₁, paramS3_a₁, paramS3_k₁, paramS3_theta, paramS3_k₂, paramS3_c₂,
      paramS3_c₃, paramS3_a₂, paramS3_a₃, paramS3_c₁, paramS3_p]
    have hsq_q : ((217 / 10000 : ℝ) * (736 / 10) + 55 * (217 / 10000) + 21 / 20 - 1) ^ 2 <
        (217 / 10000 * x₂ + 55 * (217 / 10000) + 21 / 20 - 1) ^ 2 := by nlinarith [hx₂.1]
    nlinarith
  exact ⟨x₁, hx₁, x₂, hx₂,
    ⟨hpos₁, hvf₁, paramS3.isLocallyAsymptoticallyStable_eqCoexist_of_section5 hP hx₁_pos hy₁ hz₁
      hden₁.ne' hvf₁ hi₁ hii₁ (Or.inr (Or.inr hiii₁)) hA₃_₁⟩,
    ⟨hpos₂, hvf₂, paramS3.not_isLyapunovStable_eqCoexist_of_rhA₃_neg hP hx₂_pos hden₂.ne'
      hvf₂ hA₃_₂⟩⟩

/-! ### 5. Table 6 (`paramS4`) Stability and Instability -/

/-- **Table 6 (`paramS4`, `E₅^I`, `E₅^II`, `E₅^III`)**: all three disease-free equilibria of
`paramS4` are Lyapunov unstable (`m₃₃ > 0`). -/
theorem not_isLyapunovStable_eqFive_paramS4 :
    ∃ x₅₁ ∈ Set.Ioo (31 / 10 : ℝ) (32 / 10),
      ∃ x₅₂ ∈ Set.Ioo (411 / 10 : ℝ) (412 / 10),
      ∃ x₅₃ ∈ Set.Ioo (618 : ℝ) 619,
      (∀ x : ℝ, paramS4.polyQ.eval x = 0 ↔ x = x₅₁ ∨ x = x₅₂ ∨ x = x₅₃) ∧
      ¬ ODE.IsLyapunovStable paramS4.vectorField (paramS4.eqFive x₅₁) ∧
      ¬ ODE.IsLyapunovStable paramS4.vectorField (paramS4.eqFive x₅₂) ∧
      ¬ ODE.IsLyapunovStable paramS4.vectorField (paramS4.eqFive x₅₃) := by
  obtain ⟨x₅₁, hx₁, x₅₂, hx₂, x₅₃, hx₃, _, _, huniq, ⟨_, hvf₁⟩, ⟨_, hvf₂⟩, ⟨_, hvf₃⟩⟩ :=
    exists_three_roots_polyQ_paramS4
  have hP := paramS4_isBiological.isPositive
  have mk_instab {x : ℝ} (hx_pos : 0 < x) (hvf : paramS4.vectorField (paramS4.eqFive x) = 0) :
      ¬ ODE.IsLyapunovStable paramS4.vectorField (paramS4.eqFive x) := by
    refine paramS4.not_isLyapunovStable_eqFive_of_m₃₃_pos hP.k₁_pos
      (by linarith [hP.k₂_pos]) hvf ?_
    rw [paramS4.eqFiveJacobian_two_two_eq hP.c₂_pos.ne' (by linarith [hP.k₂_pos])]
    refine div_pos ?_ hP.c₂_pos
    simp only [paramS4_a₂, paramS4_a₃, paramS4_c₂, paramS4_c₃, paramS4_k₂, paramS4_theta]
    linarith
  exact ⟨x₅₁, hx₁, x₅₂, hx₂, x₅₃, hx₃, huniq,
    mk_instab (by linarith [hx₁.1]) hvf₁,
    mk_instab (by linarith [hx₂.1]) hvf₂,
    mk_instab (by linarith [hx₃.1]) hvf₃⟩

/-- **Table 6 (`paramS4`, `E₆^I`)**: the unique susceptible-free equilibrium `E₆(x₆)` of `paramS4`
is Lyapunov unstable (`m₂₂ > 0`). -/
theorem not_isLyapunovStable_eqSix_paramS4 :
    ∃ x₆ ∈ Set.Ioo (798 : ℝ) 799,
      (∀ x : ℝ, paramS4.polyR.eval x = 0 ↔ x = x₆) ∧
      0 < paramS4.eqSixZ x₆ ∧
      paramS4.vectorField (paramS4.eqSix x₆) = 0 ∧
      ¬ ODE.IsLyapunovStable paramS4.vectorField (paramS4.eqSix x₆) := by
  obtain ⟨x₆, hx₆, huniq, hz₆, hvf⟩ := exists_unique_root_polyR_paramS4
  have hP := paramS4_isBiological.isPositive
  refine ⟨x₆, hx₆, huniq, hz₆, hvf,
    paramS4.not_isLyapunovStable_eqSix_of_m₂₂_pos hP.k₁_pos
      (by linarith [hP.k₂_pos, hx₆.1]) hvf ?_⟩
  rw [paramS4.eqSixJacobian_one_one_eq hP.c₃_pos.ne' (by linarith [hP.k₂_pos, hx₆.1])]
  refine div_pos ?_ hP.c₃_pos
  simp only [paramS4_a₂, paramS4_a₃, paramS4_c₂, paramS4_c₃, paramS4_k₂, paramS4_theta]
  linarith [hx₆.2]

/-- **Table 6 & Figures 5–6 (`paramS4`, `E_*^I`, `E_*^II`, `E_*^III`)**: for `paramS4`, both
`E_*^I` (`x ∈ (3.27, 3.28)`) and `E_*^II` (`x ∈ (756, 757)`) are locally asymptotically stable
(bistability), while the intermediate coexistence equilibrium `E_*^III` (`x ∈ (33.1, 33.2)`) is
Lyapunov unstable (`A₃ < 0`). -/
theorem stability_eqCoexist_paramS4 :
    ∃ x₁ ∈ Set.Ioo (327 / 100 : ℝ) (328 / 100),
      ∃ x₃ ∈ Set.Ioo (331 / 10 : ℝ) (332 / 10),
      ∃ x₂ ∈ Set.Ioo (756 : ℝ) 757,
      (paramS4.eqCoexist x₁ ∈ posOrthant ∧
        paramS4.vectorField (paramS4.eqCoexist x₁) = 0 ∧
        ODE.IsLocallyAsymptoticallyStable paramS4.vectorField (paramS4.eqCoexist x₁)) ∧
      (paramS4.eqCoexist x₃ ∈ posOrthant ∧
        paramS4.vectorField (paramS4.eqCoexist x₃) = 0 ∧
        ¬ ODE.IsLyapunovStable paramS4.vectorField (paramS4.eqCoexist x₃)) ∧
      (paramS4.eqCoexist x₂ ∈ posOrthant ∧
        paramS4.vectorField (paramS4.eqCoexist x₂) = 0 ∧
        ODE.IsLocallyAsymptoticallyStable paramS4.vectorField (paramS4.eqCoexist x₂)) := by
  obtain ⟨_, _, x₁, hx₁, x₃, hx₃, x₂, hx₂, _, _, _, _, ⟨hpos₁, hvf₁⟩, ⟨hpos₃, hvf₃⟩,
    ⟨hpos₂, hvf₂⟩⟩ := exists_four_roots_polyP_paramS4
  have hP := paramS4_isBiological.isPositive
  have hc₃_le_p_c₂ : paramS4.c₃ ≤ paramS4.p * paramS4.c₂ := by
    simp only [paramS4_c₃, paramS4_p, paramS4_c₂]; norm_num
  have mk_las {x : ℝ} {lo hi : ℝ} (hlo_pos : 0 < lo) (hx : x ∈ Set.Ioo lo hi)
      (hpos : paramS4.eqCoexist x ∈ posOrthant)
      (hvf : paramS4.vectorField (paramS4.eqCoexist x) = 0)
      (hw_neg : -2 * paramS4.b₁ * lo ^ 3 + paramS4.a₁ * hi ^ 2 - paramS4.a₁ * paramS4.k₁ < 0) :
      ODE.IsLocallyAsymptoticallyStable paramS4.vectorField (paramS4.eqCoexist x) := by
    have hx_pos : 0 < x := hlo_pos.trans hx.1
    have hy : 0 < paramS4.eqCoexistY x := by
      simpa [LeslieGowerParams.eqCoexist_apply_one] using hpos 1
    have hz : 0 < paramS4.eqCoexistZ x := by
      simpa [LeslieGowerParams.eqCoexist_apply_two] using hpos 2
    have hden : 0 < paramS4.theta * x + paramS4.k₂ * paramS4.theta + paramS4.c₂ - paramS4.c₃ := by
      simp only [paramS4_theta, paramS4_k₂, paramS4_c₂, paramS4_c₃]; linarith
    obtain ⟨_, h2u⟩ := pow_two_bounds hlo_pos.le hx
    obtain ⟨h3l, _⟩ := pow_three_bounds hlo_pos.le hx
    have hi_m : paramS4.eqCoexistJacobian x 0 0 < 0 := by
      have hk₁x : 0 < x ^ 2 + paramS4.k₁ := by positivity [hP.k₁_pos]
      rw [paramS4.eqCoexistJacobian_zero_zero_eq_of_vectorField_eq_zero hx_pos.ne' hk₁x.ne' hvf]
      exact div_neg_of_neg_of_pos (by nlinarith [hP.b₁_pos, hP.a₁_pos, h3l, h2u, hw_neg]) hk₁x
    have hii_m : 0 < paramS4.eqCoexistJacobian x 2 1 := by
      rw [paramS4.eqCoexistJacobian_two_one_eq (by linarith [hP.k₂_pos])]
      refine div_pos (mul_pos hz ?_) (by linarith [hP.k₂_pos])
      simp only [paramS4_theta, paramS4_k₂, paramS4_c₃]; linarith
    have hiii_m := paramS4.section5_cond_iii_of_c₃_le_c₂ hP hx_pos hy hz
      (by simp only [paramS4_c₂, paramS4_c₃]; norm_num) (by
        simp only [paramS4_p, paramS4_c₁, paramS4_c₂, paramS4_c₃, paramS4_theta, paramS4_k₂,
          paramS4_k₁]
        nlinarith [sq_nonneg x])
    exact paramS4.isLocallyAsymptoticallyStable_eqCoexist_of_section5_and_c₃_le_p_c₂
      paramS4_isBiological hx_pos hy hz hden hc₃_le_p_c₂ hvf hi_m hii_m (Or.inr (Or.inr hiii_m))
  have hx₃_pos : 0 < x₃ := by linarith [hx₃.1]
  have hy₃ : 0 < paramS4.eqCoexistY x₃ := by
    simpa [LeslieGowerParams.eqCoexist_apply_one] using hpos₃ 1
  have hz₃ : 0 < paramS4.eqCoexistZ x₃ := by
    simpa [LeslieGowerParams.eqCoexist_apply_two] using hpos₃ 2
  have hden₃ : 0 < paramS4.theta * x₃ + paramS4.k₂ * paramS4.theta + paramS4.c₂ - paramS4.c₃ := by
    simp only [paramS4_theta, paramS4_k₂, paramS4_c₂, paramS4_c₃]; linarith [hx₃.1]
  obtain ⟨h2l₃, h2u₃⟩ := pow_two_bounds (by norm_num) hx₃
  obtain ⟨_, h3u₃⟩ := pow_three_bounds (by norm_num) hx₃
  have hA₃_₃ : rhA₃ (paramS4.eqCoexistJacobian x₃) < 0 := by
    refine paramS4.rhA₃_neg_of_eqCoexist_poly_neg hP hx₃_pos hy₃ hz₃ hden₃ hvf₃ ?_
    simp only [paramS4_b₁, paramS4_a₁, paramS4_k₁, paramS4_theta, paramS4_k₂, paramS4_c₂,
      paramS4_c₃, paramS4_a₂, paramS4_a₃, paramS4_c₁, paramS4_p]
    have hsq_q : ((2537 / 1000000 : ℝ) * (331 / 10) + 200 * (2537 / 1000000) +
        7 / 10 - 1 / 2) ^ 2 <
        (2537 / 1000000 * x₃ + 200 * (2537 / 1000000) + 7 / 10 - 1 / 2) ^ 2 := by
      nlinarith [hx₃.1]
    nlinarith
  exact ⟨x₁, hx₁, x₃, hx₃, x₂, hx₂,
    ⟨hpos₁, hvf₁, mk_las (by norm_num) hx₁ hpos₁ hvf₁
      (by simp only [paramS4_b₁, paramS4_a₁, paramS4_k₁]; norm_num)⟩,
    ⟨hpos₃, hvf₃, paramS4.not_isLyapunovStable_eqCoexist_of_rhA₃_neg hP hx₃_pos hden₃.ne'
      hvf₃ hA₃_₃⟩,
    ⟨hpos₂, hvf₂, mk_las (by norm_num) hx₂ hpos₂ hvf₂
      (by simp only [paramS4_b₁, paramS4_a₁, paramS4_k₁]; norm_num)⟩⟩

end Papers.arxiv_1706_09144
