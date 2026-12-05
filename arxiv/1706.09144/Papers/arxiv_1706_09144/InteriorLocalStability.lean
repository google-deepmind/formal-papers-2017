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

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_1706_09144.Equilibria

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.SpectralInstability
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Interior Coexistence Equilibrium `E_*`: Jacobian, Routh–Hurwitz Local Stability, and Instability

Exact simplified Jacobian at the interior coexistence equilibrium `E_*`, exact characterization of
the Section 5 `(1, 1)` Jacobian discrepancy, cubic characteristic polynomial coefficients `A₁`,
`A₂`, `A₃`, Routh–Hurwitz local asymptotic stability, Section 5.1 sufficient conditions
`(i)`–`(iii)`, and spectral instability converses (Shaikh, Das, and Ali, `arXiv:1706.09144v1`,
Section 5–5.1).

## Main declarations

* **Coexistence Jacobian & Section 5 `(1, 1)` discrepancy**:
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqCoexistJacobian`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.jacobian_eqCoexist`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.paperEqCoexistM11`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.paperEqCoexistM11_sub_jacobian`,
  `Papers.arxiv_1706_09144.paramGlobalWeighted_paperEqCoexistM11_ne`.
* **Routh–Hurwitz invariants & characteristic polynomial**:
  `Papers.arxiv_1706_09144.rhA₁`, `Papers.arxiv_1706_09144.rhA₁_def`,
  `Papers.arxiv_1706_09144.rhA₁_eq_neg_trace`,
  `Papers.arxiv_1706_09144.rhA₂`, `Papers.arxiv_1706_09144.rhA₂_def`,
  `Papers.arxiv_1706_09144.rhA₂_eq_principalMinorSum`, `Papers.arxiv_1706_09144.rhA₃`,
  `Papers.arxiv_1706_09144.rhA₃_def`,
  `Papers.arxiv_1706_09144.rhA₃_eq_neg_det`,
  `Papers.arxiv_1706_09144.charpoly_eqCoexistJacobian`,
  `Papers.arxiv_1706_09144.charpoly_jacobian_eqCoexist`, `Papers.arxiv_1706_09144.rhDelta_eq`.
* **Local asymptotic stability, Section 5.1 counterexample, & instability at `E_*`**:
  `LeslieGowerParams.eqCoexistJacobian_zero_zero_eq_of_vectorField_eq_zero`,
  `LeslieGowerParams.rhA₃_eqCoexistJacobian_eq`,
  `LeslieGowerParams.isHurwitzStable_eqCoexistJacobian_of_routhHurwitz`,
  `LeslieGowerParams.isHurwitzStable_jacobian_eqCoexist_of_routhHurwitz`,
  `LeslieGowerParams.isLocallyAsymptoticallyStable_eqCoexist_of_routhHurwitz`,
  `LeslieGowerParams.exists_ball_localExpDecay_eqCoexist_of_routhHurwitz`,
  `LeslieGowerParams.routhHurwitz_pos_of_section5_conds`,
  `LeslieGowerParams.isLocallyAsymptoticallyStable_eqCoexist_of_section5`,
  `LeslieGowerParams.isLocallyAsymptoticallyStable_eqCoexist_of_section5_and_c₃_le_p_c₂`,
  `paramCounterexampleSection5_witness`,
  `not_forall_section5_conds_imply_rhA₃_pos`,
  `not_forall_section5_conds_imply_locallyAsymptoticallyStable`,
  `isLocallyAsymptoticallyStable_paramSection5Witness`,
  `LeslieGowerParams.not_isLyapunovStable_eqCoexist_of_charpoly_re_pos`,
  `LeslieGowerParams.not_isLyapunovStable_eqCoexist_of_rhA₃_neg`,
  `LeslieGowerParams.not_isLyapunovStable_eqCoexist_of_rhA₁_neg`,
  `LeslieGowerParams.not_isLyapunovStable_eqCoexist_of_rhDelta_neg`.

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 5 (`\label{E_*}`, L339–343): `eqCoexistJacobian`, `jacobian_eqCoexist`,
  `paperEqCoexistM11`, `paperEqCoexistM11_sub_jacobian`.
- Section 5.1 (Local Stability, L345–354): `rhA₁`–`rhA₃`, `charpoly_eqCoexistJacobian`,
  `charpoly_jacobian_eqCoexist`, `rhDelta_eq`,
  `isLocallyAsymptoticallyStable_eqCoexist_of_routhHurwitz`, `routhHurwitz_pos_of_section5_conds`,
  `isLocallyAsymptoticallyStable_eqCoexist_of_section5`,
  `paramCounterexampleSection5_witness`, and instability converses.

## Formalization notes

- Section 5 (L342): the printed `(1, 1)` Jacobian entry `m₁₁` omits the negative terms
  `-2 c₁ x_* y_* / (x_*^2 + k₁) - 2 p c₁ x_* z_* / (x_*^2 + k₁)` before substituting `a₁`, so
  `paperEqCoexistM11` exceeds `P.jacobian (P.eqCoexist x_) 0 0` by
  `2 c₁ x_* y_* / (x_*^2 + k₁) + 2 p c₁ x_* z_* / (x_*^2 + k₁)`
  (`paperEqCoexistM11_sub_jacobian`, witnessed on `paramGlobalWeighted`).
- Section 5.1 (L351–354): Section 5.1 asserts that conditions `(i)`–`(iii)` alone
  make `E_*` locally asymptotically stable via Routh–Hurwitz (`A₁ > 0`, `A₃ > 0`,
  `A₁ A₂ - A₃ > 0`). While `(i)`–`(iii)` do imply `A₁ > 0` and `A₁ A₂ - A₃ > 0`
  (`routhHurwitz_pos_of_section5_conds`), they do **not** imply `A₃ > 0`: for the biologically
  feasible parameter set `paramCounterexampleSection5` (`p = 1 / 10`) at `E_* = (2, 1, 4)`,
  conditions `(i)`–`(iii)` hold strictly yet `A₃ = -3028 / 45 < 0` and `E_*` is Lyapunov unstable
  (`paramCounterexampleSection5_witness`, `not_forall_section5_conds_imply_rhA₃_pos`,
  `not_forall_section5_conds_imply_locallyAsymptoticallyStable`). Adding `hA₃ : 0 < rhA₃ ...`
  (or `c₃ ≤ p c₂` under `IsBiological`) repairs the theorem cleanly
  (`isLocallyAsymptoticallyStable_eqCoexist_of_section5`, witnessed by
  `isLocallyAsymptoticallyStable_paramSection5Witness`).
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set Topology

namespace Papers.arxiv_1706_09144

/-! ### 1. Coexistence Equilibrium Jacobian and Section 5 `(1, 1)` Discrepancy -/

namespace LeslieGowerParams

/-- Exact simplified Jacobian matrix `J_*` at `E_*(x_*) = (x_*, y_*(x_*), z_*(x_*))`. -/
noncomputable def eqCoexistJacobian (P : LeslieGowerParams) (x_ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let y_ := P.eqCoexistY x_
  let z_ := P.eqCoexistZ x_
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -P.b₁ * x_ - P.c₁ * x_ * y_ / (x_ ^ 2 + P.k₁) -
        P.p * P.c₁ * x_ * z_ / (x_ ^ 2 + P.k₁) +
        2 * P.c₁ * x_ ^ 3 * y_ / (x_ ^ 2 + P.k₁) ^ 2 +
        2 * P.p * P.c₁ * x_ ^ 3 * z_ / (x_ ^ 2 + P.k₁) ^ 2
    | 0, 1 => -(P.c₁ * x_ ^ 2 / (x_ ^ 2 + P.k₁))
    | 0, 2 => -(P.p * P.c₁ * x_ ^ 2 / (x_ ^ 2 + P.k₁))
    | 1, 0 => P.c₂ * y_ * (y_ + z_) / (x_ + P.k₂) ^ 2
    | 1, 1 => -(P.c₂ * y_ / (x_ + P.k₂))
    | 1, 2 => -(P.c₂ * y_ / (x_ + P.k₂)) - P.theta * y_
    | 2, 0 => P.c₃ * z_ * (y_ + z_) / (x_ + P.k₂) ^ 2
    | 2, 1 => P.theta * z_ - P.c₃ * z_ / (x_ + P.k₂)
    | 2, 2 => -(P.c₃ * z_ / (x_ + P.k₂))

/-- Definitional equality for `LeslieGowerParams.eqCoexistJacobian`. -/
theorem eqCoexistJacobian_def (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistJacobian x_ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -P.b₁ * x_ - P.c₁ * x_ * P.eqCoexistY x_ / (x_ ^ 2 + P.k₁) -
          P.p * P.c₁ * x_ * P.eqCoexistZ x_ / (x_ ^ 2 + P.k₁) +
          2 * P.c₁ * x_ ^ 3 * P.eqCoexistY x_ / (x_ ^ 2 + P.k₁) ^ 2 +
          2 * P.p * P.c₁ * x_ ^ 3 * P.eqCoexistZ x_ / (x_ ^ 2 + P.k₁) ^ 2
      | 0, 1 => -(P.c₁ * x_ ^ 2 / (x_ ^ 2 + P.k₁))
      | 0, 2 => -(P.p * P.c₁ * x_ ^ 2 / (x_ ^ 2 + P.k₁))
      | 1, 0 => P.c₂ * P.eqCoexistY x_ * (P.eqCoexistY x_ + P.eqCoexistZ x_) / (x_ + P.k₂) ^ 2
      | 1, 1 => -(P.c₂ * P.eqCoexistY x_ / (x_ + P.k₂))
      | 1, 2 => -(P.c₂ * P.eqCoexistY x_ / (x_ + P.k₂)) - P.theta * P.eqCoexistY x_
      | 2, 0 => P.c₃ * P.eqCoexistZ x_ * (P.eqCoexistY x_ + P.eqCoexistZ x_) / (x_ + P.k₂) ^ 2
      | 2, 1 => P.theta * P.eqCoexistZ x_ - P.c₃ * P.eqCoexistZ x_ / (x_ + P.k₂)
      | 2, 2 => -(P.c₃ * P.eqCoexistZ x_ / (x_ + P.k₂)) := rfl

@[simp, grind =] theorem eqCoexistJacobian_apply_zero_zero (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistJacobian x_ 0 0 = -P.b₁ * x_ - P.c₁ * x_ * P.eqCoexistY x_ / (x_ ^ 2 + P.k₁) -
      P.p * P.c₁ * x_ * P.eqCoexistZ x_ / (x_ ^ 2 + P.k₁) +
      2 * P.c₁ * x_ ^ 3 * P.eqCoexistY x_ / (x_ ^ 2 + P.k₁) ^ 2 +
      2 * P.p * P.c₁ * x_ ^ 3 * P.eqCoexistZ x_ / (x_ ^ 2 + P.k₁) ^ 2 := rfl
@[simp, grind =] theorem eqCoexistJacobian_apply_zero_one (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistJacobian x_ 0 1 = -(P.c₁ * x_ ^ 2 / (x_ ^ 2 + P.k₁)) := rfl
@[simp, grind =] theorem eqCoexistJacobian_apply_zero_two (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistJacobian x_ 0 2 = -(P.p * P.c₁ * x_ ^ 2 / (x_ ^ 2 + P.k₁)) := rfl
@[simp, grind =] theorem eqCoexistJacobian_apply_one_zero (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistJacobian x_ 1 0 =
      P.c₂ * P.eqCoexistY x_ * (P.eqCoexistY x_ + P.eqCoexistZ x_) / (x_ + P.k₂) ^ 2 := rfl
@[simp, grind =] theorem eqCoexistJacobian_apply_one_one (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistJacobian x_ 1 1 = -(P.c₂ * P.eqCoexistY x_ / (x_ + P.k₂)) := rfl
@[simp, grind =] theorem eqCoexistJacobian_apply_one_two (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistJacobian x_ 1 2 =
      -(P.c₂ * P.eqCoexistY x_ / (x_ + P.k₂)) - P.theta * P.eqCoexistY x_ := rfl
@[simp, grind =] theorem eqCoexistJacobian_apply_two_zero (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistJacobian x_ 2 0 =
      P.c₃ * P.eqCoexistZ x_ * (P.eqCoexistY x_ + P.eqCoexistZ x_) / (x_ + P.k₂) ^ 2 := rfl
@[simp, grind =] theorem eqCoexistJacobian_apply_two_one (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistJacobian x_ 2 1 =
      P.theta * P.eqCoexistZ x_ - P.c₃ * P.eqCoexistZ x_ / (x_ + P.k₂) := rfl
@[simp, grind =] theorem eqCoexistJacobian_apply_two_two (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistJacobian x_ 2 2 = -(P.c₃ * P.eqCoexistZ x_ / (x_ + P.k₂)) := rfl

private lemma coexist_balance_predator (P : LeslieGowerParams) {x_ : ℝ}
    (hθ : P.theta ≠ 0) (hk₂x : x_ + P.k₂ ≠ 0)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0) :
    P.a₂ - P.c₂ * (P.eqCoexistY x_ + P.eqCoexistZ x_) / (x_ + P.k₂) -
        P.theta * P.eqCoexistZ x_ = 0 ∧
      P.theta * P.eqCoexistY x_ + P.a₃ -
        P.c₃ * (P.eqCoexistY x_ + P.eqCoexistZ x_) / (x_ + P.k₂) = 0 := by
  set D := P.theta * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃)
  set Ny := -P.a₃ * P.theta * x_ - P.a₃ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂
  set Nz := -P.a₂ * P.theta * x_ - P.a₂ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂
  have hD : D ≠ 0 := mul_ne_zero hθ hden
  have hmul : D * (x_ + P.k₂) ≠ 0 := mul_ne_zero hD hk₂x
  rw [eqCoexistY_def, eqCoexistZ_def]
  constructor
  · apply mul_right_cancel₀ hmul; rw [zero_mul]
    have h1 : (P.a₂ - P.c₂ * (Ny / D + -(Nz / D)) / (x_ + P.k₂) - P.theta * -(Nz / D)) *
        (D * (x_ + P.k₂)) = P.a₂ * D * (x_ + P.k₂) - P.c₂ * (Ny / D * D - Nz / D * D) *
        ((x_ + P.k₂) / (x_ + P.k₂)) + P.theta * (Nz / D * D) * (x_ + P.k₂) := by ring
    change (P.a₂ - P.c₂ * (Ny / D + -(Nz / D)) / (x_ + P.k₂) - P.theta * -(Nz / D)) *
        (D * (x_ + P.k₂)) = 0
    rw [h1, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD, div_self hk₂x, mul_one]
    dsimp [D, Ny, Nz]; ring
  · apply mul_right_cancel₀ hmul; rw [zero_mul]
    have h2 : (P.theta * (Ny / D) + P.a₃ - P.c₃ * (Ny / D + -(Nz / D)) / (x_ + P.k₂)) *
        (D * (x_ + P.k₂)) = P.theta * (Ny / D * D) * (x_ + P.k₂) + P.a₃ * D * (x_ + P.k₂) -
        P.c₃ * (Ny / D * D - Nz / D * D) * ((x_ + P.k₂) / (x_ + P.k₂)) := by ring
    change (P.theta * (Ny / D) + P.a₃ - P.c₃ * (Ny / D + -(Nz / D)) / (x_ + P.k₂)) *
        (D * (x_ + P.k₂)) = 0
    rw [h2, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD, div_self hk₂x, mul_one]
    dsimp [D, Ny, Nz]; ring

/-- Exact Jacobian equality `P.jacobian (P.eqCoexist x_) = P.eqCoexistJacobian x_` at any
coexistence equilibrium `E_*(x_*)` with `x_* ≠ 0`, `x_* + k₂ ≠ 0`, `θ ≠ 0`, and nonvanishing
predator denominator. -/
theorem jacobian_eqCoexist (P : LeslieGowerParams) {x_ : ℝ}
    (hθ : P.theta ≠ 0) (hx_ : x_ ≠ 0) (hk₂x : x_ + P.k₂ ≠ 0)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0) :
    P.jacobian (P.eqCoexist x_) = P.eqCoexistJacobian x_ := by
  have heq0 : P.a₁ - P.b₁ * x_ - P.c₁ * x_ * P.eqCoexistY x_ / (x_ ^ 2 + P.k₁) -
      P.p * P.c₁ * x_ * P.eqCoexistZ x_ / (x_ ^ 2 + P.k₁) = 0 := by
    have hvf0 := congrFun hvf 0
    simp only [vectorField_apply_zero, eqCoexist_apply_zero, eqCoexist_apply_one,
      eqCoexist_apply_two, Pi.zero_apply] at hvf0
    apply mul_left_cancel₀ hx_
    rw [add_comm P.k₁ (x_ ^ 2)] at hvf0
    linear_combination (norm := ring) hvf0
  obtain ⟨heq1, heq2⟩ := coexist_balance_predator P hθ hk₂x hden
  ext i j; fin_cases i <;> fin_cases j <;> try (simp; done)
  · simp only [Fin.zero_eta, Fin.isValue, jacobian_apply_zero_zero, eqCoexist_apply_zero,
      eqCoexist_apply_one, eqCoexist_apply_two, eqCoexistJacobian_apply_zero_zero]
    linear_combination heq0
  · simp only [Fin.mk_one, Fin.isValue, jacobian_apply_one_one, eqCoexist_apply_zero,
      eqCoexist_apply_one, eqCoexist_apply_two, eqCoexistJacobian_apply_one_one]
    linear_combination heq1
  · simp only [Fin.reduceFinMk, Fin.isValue, jacobian_apply_two_two, eqCoexist_apply_zero,
      eqCoexist_apply_one, eqCoexist_apply_two, eqCoexistJacobian_apply_two_two]
    linear_combination heq2

/-- Literal `(1, 1)` Jacobian formula `m₁₁` printed in Section 5 of the paper. -/
noncomputable def paperEqCoexistM11 (P : LeslieGowerParams) (x_ : ℝ) : ℝ :=
  P.a₁ - 2 * P.b₁ * x_ + 2 * P.c₁ * x_ ^ 3 * P.eqCoexistY x_ / (x_ ^ 2 + P.k₁) ^ 2 +
    2 * P.p * P.c₁ * x_ ^ 3 * P.eqCoexistZ x_ / (x_ ^ 2 + P.k₁) ^ 2

/-- Definitional equality for `LeslieGowerParams.paperEqCoexistM11`. -/
theorem paperEqCoexistM11_def (P : LeslieGowerParams) (x_ : ℝ) :
    P.paperEqCoexistM11 x_ =
      P.a₁ - 2 * P.b₁ * x_ + 2 * P.c₁ * x_ ^ 3 * P.eqCoexistY x_ / (x_ ^ 2 + P.k₁) ^ 2 +
        2 * P.p * P.c₁ * x_ ^ 3 * P.eqCoexistZ x_ / (x_ ^ 2 + P.k₁) ^ 2 := rfl

/-- **Section 5 `(1, 1)` Jacobian discrepancy**: `P.paperEqCoexistM11 x_` exceeds the true Jacobian
entry `P.jacobian (P.eqCoexist x_) 0 0` by
`2 * P.c₁ * x_ * P.eqCoexistY x_ / (x_ ^ 2 + P.k₁) + 2 * P.p * P.c₁ * x_ * P.eqCoexistZ x_ /
(x_ ^ 2 + P.k₁)`. -/
theorem paperEqCoexistM11_sub_jacobian (P : LeslieGowerParams) (x_ : ℝ) :
    P.paperEqCoexistM11 x_ - P.jacobian (P.eqCoexist x_) 0 0 =
      2 * P.c₁ * x_ * P.eqCoexistY x_ / (x_ ^ 2 + P.k₁) +
        2 * P.p * P.c₁ * x_ * P.eqCoexistZ x_ / (x_ ^ 2 + P.k₁) := by
  simp only [paperEqCoexistM11_def, jacobian_apply_zero_zero, eqCoexist_apply_zero,
    eqCoexist_apply_one, eqCoexist_apply_two]
  ring

end LeslieGowerParams

/-- Concrete Section 5 `(1, 1)` Jacobian witness on `paramGlobalWeighted` at `E_* = (1, 1, 1)`:
`paramGlobalWeighted.jacobian ![1, 1, 1] 0 0 < paramGlobalWeighted.paperEqCoexistM11 1`. -/
theorem paramGlobalWeighted_paperEqCoexistM11_ne :
    paramGlobalWeighted.eqCoexist 1 = ![1, 1, 1] ∧
      paramGlobalWeighted.vectorField ![1, 1, 1] = 0 ∧
      paramGlobalWeighted.jacobian ![1, 1, 1] 0 0 < paramGlobalWeighted.paperEqCoexistM11 1 := by
  refine ⟨eqCoexist_paramGlobalWeighted.1, eqCoexist_paramGlobalWeighted.2, ?_⟩
  have heq : paramGlobalWeighted.eqCoexist 1 = ![1, 1, 1] := eqCoexist_paramGlobalWeighted.1
  have h1 : paramGlobalWeighted.eqCoexistY 1 = 1 := by
    rw [← LeslieGowerParams.eqCoexist_apply_one, heq]; rfl
  have h2 : paramGlobalWeighted.eqCoexistZ 1 = 1 := by
    rw [← LeslieGowerParams.eqCoexist_apply_two, heq]; rfl
  rw [LeslieGowerParams.paperEqCoexistM11_def, LeslieGowerParams.jacobian_apply_zero_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h1, h2,
    paramGlobalWeighted_a₁, paramGlobalWeighted_b₁, paramGlobalWeighted_c₁,
    paramGlobalWeighted_k₁, paramGlobalWeighted_p]
  norm_num

/-! ### 2. Cubic Routh–Hurwitz Invariants and Local Stability at `E_*` -/

/-- Characteristic polynomial quadratic coefficient `A₁ = -m₁₁ - m₂₂ - m₃₃`. -/
def rhA₁ (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := -M 0 0 - M 1 1 - M 2 2

/-- Characteristic polynomial linear coefficient `A₂`. -/
def rhA₂ (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 - M 0 2 * M 2 0 - M 1 2 * M 2 1 - M 1 0 * M 0 1

/-- Characteristic polynomial constant coefficient `A₃ = -det M`. -/
def rhA₃ (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 + M 0 2 * M 1 1 * M 2 0 -
    M 0 0 * M 1 1 * M 2 2 - M 0 1 * M 1 2 * M 2 0 - M 0 2 * M 1 0 * M 2 1

/-- Definitional equality for `Papers.arxiv_1706_09144.rhA₁`. -/
theorem rhA₁_def (M : Matrix (Fin 3) (Fin 3) ℝ) : rhA₁ M = -M 0 0 - M 1 1 - M 2 2 := rfl

/-- Definitional equality for `Papers.arxiv_1706_09144.rhA₂`. -/
theorem rhA₂_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rhA₂ M = M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
      M 0 2 * M 2 0 - M 1 2 * M 2 1 - M 1 0 * M 0 1 := rfl

/-- Definitional equality for `Papers.arxiv_1706_09144.rhA₃`. -/
theorem rhA₃_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rhA₃ M = M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 + M 0 2 * M 1 1 * M 2 0 -
      M 0 0 * M 1 1 * M 2 2 - M 0 1 * M 1 2 * M 2 0 - M 0 2 * M 1 0 * M 2 1 := rfl

/-- `rhA₁ M` equals `-M.trace`. -/
theorem rhA₁_eq_neg_trace (M : Matrix (Fin 3) (Fin 3) ℝ) : rhA₁ M = -M.trace := by
  rw [rhA₁_def, Matrix.trace_fin_three]; ring

/-- `rhA₂ M` equals `M.principalMinorSum 2`. -/
theorem rhA₂_eq_principalMinorSum (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rhA₂ M = M.principalMinorSum 2 := by
  rw [rhA₂_def, Matrix.principalMinorSum_two_fin_three]; ring

/-- `rhA₃ M` equals `-M.det`. -/
theorem rhA₃_eq_neg_det (M : Matrix (Fin 3) (Fin 3) ℝ) : rhA₃ M = -M.det := by
  rw [rhA₃_def, Matrix.det_fin_three]; ring

/-- Characteristic polynomial of `P.eqCoexistJacobian x_` written in terms of `rhA₁`, `rhA₂`, and
`rhA₃`. -/
theorem charpoly_eqCoexistJacobian (P : LeslieGowerParams) (x_ : ℝ) :
    (P.eqCoexistJacobian x_).charpoly =
      X ^ 3 + C (rhA₁ (P.eqCoexistJacobian x_)) * X ^ 2 +
        C (rhA₂ (P.eqCoexistJacobian x_)) * X + C (rhA₃ (P.eqCoexistJacobian x_)) := by
  rw [Matrix.charpoly_fin_three, rhA₁_eq_neg_trace, rhA₂_eq_principalMinorSum, rhA₃_eq_neg_det,
    map_neg, map_neg]
  ring

/-- Characteristic polynomial of `P.jacobian (P.eqCoexist x_)` written in terms of `rhA₁`, `rhA₂`,
and `rhA₃`. -/
theorem charpoly_jacobian_eqCoexist (P : LeslieGowerParams) {x_ : ℝ}
    (hθ : P.theta ≠ 0) (hx_ : x_ ≠ 0) (hk₂x : x_ + P.k₂ ≠ 0)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0) :
    (P.jacobian (P.eqCoexist x_)).charpoly =
      X ^ 3 + C (rhA₁ (P.eqCoexistJacobian x_)) * X ^ 2 +
        C (rhA₂ (P.eqCoexistJacobian x_)) * X + C (rhA₃ (P.eqCoexistJacobian x_)) := by
  rw [P.jacobian_eqCoexist hθ hx_ hk₂x hden hvf, charpoly_eqCoexistJacobian]

/-- Exact 15-term expansion of `A₁ A₂ - A₃` matching Section 5.1. -/
theorem rhDelta_eq (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rhA₁ M * rhA₂ M - rhA₃ M =
      -(M 0 0 ^ 2 * M 1 1) - M 0 0 ^ 2 * M 2 2 - M 1 1 ^ 2 * M 2 2 - M 0 0 * M 1 1 ^ 2 -
      M 0 0 * M 2 2 ^ 2 - M 1 1 * M 2 2 ^ 2 - 2 * M 0 0 * M 1 1 * M 2 2 +
      M 0 0 * M 0 2 * M 2 0 + M 0 0 * M 0 1 * M 1 0 + M 1 1 * M 0 1 * M 1 0 +
      M 1 1 * M 1 2 * M 2 1 + M 2 2 * M 1 2 * M 2 1 + M 2 2 * M 0 2 * M 2 0 +
      M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 := by
  rw [rhA₁_def, rhA₂_def, rhA₃_def]; ring

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}; have hV_sub := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩) (fun s hs ↦ by
      have hlt : V s < B := by_contra fun hge ↦ not_le_of_gt hs.2
        (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le) ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]

private lemma isLyapunovStable_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → H} {y₀ : H} {B : H →L[ℝ] H}
    (hg0 : g y₀ = 0) (hgderiv : HasFDerivAt g B y₀) (hB : B.IsHurwitzStable) :
    ODE.IsLyapunovStable g y₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1)); have hc₁ : 0 < c₁ := by positivity
  have hlow := hB.le_lyapunovQuadratic; obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦
    (le_abs_self _).trans ((hub u u).trans_eq (by ring))
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hgderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  refine ⟨hg0, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε ρ₁; have hr : 0 < r := lt_min hε hρ₁
  let Bbar : ℝ := c₁ * (r / 2) ^ 2; have hBbar : 0 < Bbar := by positivity
  refine ⟨Real.sqrt (Bbar / c₂), Real.sqrt_pos.mpr (div_pos hBbar hc₂),
    fun T _ y hy hy0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (y s - y₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (y s - y₀) (g (y s))
  have hV0 : V 0 < Bbar := by
    have hsq := sq_lt_sq' (by linarith [norm_nonneg (y 0 - y₀)]) hy0
    rw [Real.sq_sqrt (div_pos hBbar hc₂).le] at hsq
    exact (hup _).trans_lt ((mul_lt_mul_of_pos_left hsq hc₂).trans_eq (mul_div_cancel₀ _ hc₂.ne'))
  have hdec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ 0 := fun s _ hVs ↦ by
    set u : H := y s - y₀
    have hu_lt : dist (y s) y₀ < ρ₁ := (dist_eq_norm (y s) y₀).symm ▸
      (le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hVs) hc₁) (by positivity)).trans_lt
        ((half_lt_self hr).trans_le (min_le_right ε ρ₁))
    have hrem_s : ‖g (y s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hg0, sub_zero, u] using hrem hu_lt
    set w : H := g (y s) - B u
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']
      rw [show g (y s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 := (le_abs_self _).trans (hub u w)
      have h2 := mul_le_mul_of_nonneg_left hrem_s (by positivity : 0 ≤ c₂ * ‖u‖)
      linarith [show c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 by
        field_simp [hc₂.ne']]
    linarith [sq_nonneg ‖u‖]
  have hVt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos
    (hB.continuous_lyapunovQuadratic.comp_continuousOn (hy.continuousOn.sub continuousOn_const))
    (fun s hs ↦ hB.hasDerivWithinAt_lyapunovQuadratic_comp
      ((hy.hasDerivWithinAt_Ici hs).sub_const y₀)) hV0 hdec t ht
  exact (lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (lt_of_mul_lt_mul_left ((hlow _).trans_lt hVt) hc₁.le)).trans_le
    ((half_le_self hr.le).trans (min_le_left ε ρ₁))

private lemma isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) : ODE.IsLocallyAsymptoticallyStable f x₀ := by
  let H := EuclideanSpace ℝ (Fin 3)
  let e : (Fin 3 → ℝ) ≃L[ℝ] H :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  let g : H → H := fun y ↦ e (f (e.symm y)); let y₀ : H := e x₀
  let B : H →L[ℝ] H := (e : (Fin 3 → ℝ) →L[ℝ] H).comp
    ((LinearMap.toContinuousLinearMap J.mulVecLin).comp (e.symm : H →L[ℝ] (Fin 3 → ℝ)))
  have hgderiv : HasFDerivAt g B y₀ := (e : (Fin 3 → ℝ) →L[ℝ] H).hasFDerivAt.comp y₀
    ((by simpa [y₀] using hfderiv :
      HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) (e.symm y₀)).comp y₀
        (e.symm : H →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt)
  have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e _).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ)
  have hstab_f : ODE.IsLyapunovStable f x₀ := by
    simpa only [g, y₀, ContinuousLinearEquiv.symm_apply_apply] using
      (ODE.isLyapunovStable_conj_iff e f x₀).mp
        (isLyapunovStable_innerProductSpace (by simp [hf0]) hgderiv hB)
  obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable one_pos hf0 hfderiv hJ
  refine ⟨hstab_f, δ, hδ.1, fun x hx hx0 ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(α * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    simpa only [mul_zero, zero_mul, neg_mul] using (tendsto_const_nhds.mul h0).mul_const ‖x 0 - x₀‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hx0 t ht).2)

namespace LeslieGowerParams

/-- Hurwitz stability of `P.eqCoexistJacobian x_` under the cubic Routh–Hurwitz conditions
`A₁ > 0`, `A₃ > 0`, `A₁ A₂ - A₃ > 0`. -/
theorem isHurwitzStable_eqCoexistJacobian_of_routhHurwitz (P : LeslieGowerParams) (x_ : ℝ)
    (hA₁ : 0 < rhA₁ (P.eqCoexistJacobian x_)) (hA₃ : 0 < rhA₃ (P.eqCoexistJacobian x_))
    (hDelta : 0 < rhA₁ (P.eqCoexistJacobian x_) * rhA₂ (P.eqCoexistJacobian x_) -
      rhA₃ (P.eqCoexistJacobian x_)) :
    (P.eqCoexistJacobian x_).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_three_iff_minimal]
  have h1 := rhA₁_eq_neg_trace (P.eqCoexistJacobian x_)
  have h2 := rhA₂_eq_principalMinorSum (P.eqCoexistJacobian x_)
  have h3 := rhA₃_eq_neg_det (P.eqCoexistJacobian x_)
  rw [h1] at hA₁; rw [h3] at hA₃; rw [h1, h2, h3] at hDelta
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Hurwitz stability of `P.jacobian (P.eqCoexist x_)` under the Routh–Hurwitz conditions. -/
theorem isHurwitzStable_jacobian_eqCoexist_of_routhHurwitz (P : LeslieGowerParams) {x_ : ℝ}
    (hθ : P.theta ≠ 0) (hx_ : x_ ≠ 0) (hk₂x : x_ + P.k₂ ≠ 0)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (hA₁ : 0 < rhA₁ (P.eqCoexistJacobian x_)) (hA₃ : 0 < rhA₃ (P.eqCoexistJacobian x_))
    (hDelta : 0 < rhA₁ (P.eqCoexistJacobian x_) * rhA₂ (P.eqCoexistJacobian x_) -
      rhA₃ (P.eqCoexistJacobian x_)) :
    (P.jacobian (P.eqCoexist x_)).IsHurwitzStable := by
  rw [P.jacobian_eqCoexist hθ hx_ hk₂x hden hvf]
  exact P.isHurwitzStable_eqCoexistJacobian_of_routhHurwitz x_ hA₁ hA₃ hDelta

/-- **Section 5.1 local asymptotic stability (Routh–Hurwitz form)**: `E_*(x_*)` is locally
asymptotically stable whenever `P.IsPositive`, `0 < x_*`, `θ x_* + k₂ θ + c₂ - c₃ ≠ 0`,
`P.vectorField (P.eqCoexist x_*) = 0`, and `A₁ > 0`, `A₃ > 0`, `A₁ A₂ - A₃ > 0`. -/
theorem isLocallyAsymptoticallyStable_eqCoexist_of_routhHurwitz (P : LeslieGowerParams)
    (hP : P.IsPositive) {x_ : ℝ} (hx_ : 0 < x_)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (hA₁ : 0 < rhA₁ (P.eqCoexistJacobian x_)) (hA₃ : 0 < rhA₃ (P.eqCoexistJacobian x_))
    (hDelta : 0 < rhA₁ (P.eqCoexistJacobian x_) * rhA₂ (P.eqCoexistJacobian x_) -
      rhA₃ (P.eqCoexistJacobian x_)) :
    ODE.IsLocallyAsymptoticallyStable P.vectorField (P.eqCoexist x_) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable hvf
    (P.hasFDerivAt_vectorField hP.k₁_pos
      (by rw [mem_domainStrip_iff, eqCoexist_apply_zero]; linarith [hP.k₂_pos]))
    (P.isHurwitzStable_jacobian_eqCoexist_of_routhHurwitz hP.theta_pos.ne' hx_.ne'
      (by linarith [hP.k₂_pos]) hden hvf hA₁ hA₃ hDelta)

/-- Local exponential decay in an arbitrary prescribed ball of radius `r > 0` around `E_*(x_*)`
under the Section 5.1 Routh–Hurwitz conditions. -/
theorem exists_ball_localExpDecay_eqCoexist_of_routhHurwitz (P : LeslieGowerParams)
    (hP : P.IsPositive) {x_ r : ℝ} (hr : 0 < r) (hx_ : 0 < x_)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (hA₁ : 0 < rhA₁ (P.eqCoexistJacobian x_)) (hA₃ : 0 < rhA₃ (P.eqCoexistJacobian x_))
    (hDelta : 0 < rhA₁ (P.eqCoexistJacobian x_) * rhA₂ (P.eqCoexistJacobian x_) -
      rhA₃ (P.eqCoexistJacobian x_)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (P.vectorField (x t)) (Set.Ici 0) t) →
        ‖x 0 - P.eqCoexist x_‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - P.eqCoexist x_‖ < r ∧
          ‖x t - P.eqCoexist x_‖ ≤ K * Real.exp (-α * t) * ‖x 0 - P.eqCoexist x_‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hvf
    (P.hasFDerivAt_vectorField hP.k₁_pos
      (by rw [mem_domainStrip_iff, eqCoexist_apply_zero]; linarith [hP.k₂_pos]))
    (P.isHurwitzStable_jacobian_eqCoexist_of_routhHurwitz hP.theta_pos.ne' hx_.ne'
      (by linarith [hP.k₂_pos]) hden hvf hA₁ hA₃ hDelta)

/-- **Section 5.1 conditions (i)–(iii) imply `A₁ > 0` and `A₁ A₂ - A₃ > 0`**: at any feasible
coexistence equilibrium `E_*(x_*) ∈ posOrthant`, conditions (i) `m₁₁ < 0`, (ii) `m₃₂ > 0`, and
(iii) any of the three signed combinations of off-diagonal minors imply `A₁ > 0` and
`A₁ A₂ - A₃ > 0`. -/
theorem routhHurwitz_pos_of_section5_conds (P : LeslieGowerParams) (hP : P.IsPositive)
    {x_ : ℝ} (hx_ : 0 < x_) (hy_ : 0 < P.eqCoexistY x_) (hz_ : 0 < P.eqCoexistZ x_)
    (hi : P.eqCoexistJacobian x_ 0 0 < 0) (hii : 0 < P.eqCoexistJacobian x_ 2 1)
    (hiii :
      P.eqCoexistJacobian x_ 0 0 * P.eqCoexistJacobian x_ 2 0 +
          P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 2 0 +
          P.eqCoexistJacobian x_ 1 0 * P.eqCoexistJacobian x_ 2 1 < 0 ∨
        0 < P.eqCoexistJacobian x_ 0 0 * P.eqCoexistJacobian x_ 0 1 +
          P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 0 1 +
          P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 2 1 ∨
        0 < P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 1 2 +
          P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 1 2 +
          P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 1 0) :
    0 < rhA₁ (P.eqCoexistJacobian x_) ∧
      0 < rhA₁ (P.eqCoexistJacobian x_) * rhA₂ (P.eqCoexistJacobian x_) -
        rhA₃ (P.eqCoexistJacobian x_) := by
  set M := P.eqCoexistJacobian x_
  have hk₂x : 0 < x_ + P.k₂ := by linarith [hP.k₂_pos]
  have hk₁x : 0 < x_ ^ 2 + P.k₁ := by positivity [hP.k₁_pos]
  have hm22 : M 1 1 < 0 := by
    simp only [M, eqCoexistJacobian_apply_one_one, neg_lt_zero]
    exact div_pos (mul_pos hP.c₂_pos hy_) hk₂x
  have hm33 : M 2 2 < 0 := by
    simp only [M, eqCoexistJacobian_apply_two_two, neg_lt_zero]
    exact div_pos (mul_pos hP.c₃_pos hz_) hk₂x
  have hm12 : M 0 1 ≤ 0 := by
    simp only [M, eqCoexistJacobian_apply_zero_one, neg_nonpos]
    exact div_nonneg (mul_nonneg hP.c₁_nonneg (sq_nonneg x_)) hk₁x.le
  have hm13 : M 0 2 ≤ 0 := by
    simp only [M, eqCoexistJacobian_apply_zero_two, neg_nonpos]
    exact div_nonneg (mul_nonneg (mul_nonneg hP.p_nonneg hP.c₁_nonneg) (sq_nonneg x_)) hk₁x.le
  have hm21 : 0 < M 1 0 := by
    simp only [M, eqCoexistJacobian_apply_one_zero]
    exact div_pos (mul_pos (mul_pos hP.c₂_pos hy_) (add_pos hy_ hz_)) (sq_pos_of_pos hk₂x)
  have hm23 : M 1 2 < 0 := by
    simp only [M, eqCoexistJacobian_apply_one_two]
    linarith [div_pos (mul_pos hP.c₂_pos hy_) hk₂x, mul_pos hP.theta_pos hy_]
  have hm31 : 0 < M 2 0 := by
    simp only [M, eqCoexistJacobian_apply_two_zero]
    exact div_pos (mul_pos (mul_pos hP.c₃_pos hz_) (add_pos hy_ hz_)) (sq_pos_of_pos hk₂x)
  have hA₁ : 0 < rhA₁ M := by rw [rhA₁_def]; linarith
  refine ⟨hA₁, ?_⟩
  rw [rhDelta_eq]
  have t1 : 0 < -(M 0 0 ^ 2 * M 1 1) := by nlinarith [sq_pos_of_neg hi]
  have t2 : 0 ≤ -(M 0 0 ^ 2 * M 2 2) := by nlinarith [sq_nonneg (M 0 0)]
  have t3 : 0 ≤ -(M 1 1 ^ 2 * M 2 2) := by nlinarith [sq_nonneg (M 1 1)]
  have t4 : 0 ≤ -(M 0 0 * M 1 1 ^ 2) := by nlinarith [sq_nonneg (M 1 1)]
  have t5 : 0 ≤ -(M 0 0 * M 2 2 ^ 2) := by nlinarith [sq_nonneg (M 2 2)]
  have t6 : 0 ≤ -(M 1 1 * M 2 2 ^ 2) := by nlinarith [sq_nonneg (M 2 2)]
  have t7 : 0 < -(2 * M 0 0 * M 1 1 * M 2 2) := by nlinarith [mul_pos_of_neg_of_neg hi hm22]
  have t14 : 0 ≤ M 0 1 * M 1 2 * M 2 0 :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hm12 hm23.le) hm31.le
  have p1 : 0 ≤ M 0 0 * M 0 2 * M 2 0 :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hi.le hm13) hm31.le
  have p2 : 0 ≤ M 0 0 * M 0 1 * M 1 0 :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hi.le hm12) hm21.le
  have p3 : 0 ≤ M 1 1 * M 0 1 * M 1 0 :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hm22.le hm12) hm21.le
  have p4 : 0 ≤ M 1 1 * M 1 2 * M 2 1 :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hm22.le hm23.le) hii.le
  have p5 : 0 ≤ M 2 2 * M 1 2 * M 2 1 :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hm33.le hm23.le) hii.le
  have p6 : 0 ≤ M 2 2 * M 0 2 * M 2 0 :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hm33.le hm13) hm31.le
  rcases hiii with h3a | h3b | h3c
  · have hgrp : 0 ≤ M 0 2 * (M 0 0 * M 2 0 + M 2 2 * M 2 0 + M 1 0 * M 2 1) :=
      mul_nonneg_of_nonpos_of_nonpos hm13 h3a.le
    linarith
  · have hgrp : 0 ≤ M 1 0 * (M 0 0 * M 0 1 + M 1 1 * M 0 1 + M 0 2 * M 2 1) :=
      mul_nonneg hm21.le h3b.le
    linarith
  · have hgrp : 0 ≤ M 2 1 * (M 1 1 * M 1 2 + M 2 2 * M 1 2 + M 0 2 * M 1 0) :=
      mul_nonneg hii.le h3c.le
    linarith

/-- **Section 5.1 local asymptotic stability (conditions (i)–(iii) + `A₃ > 0`)**: combining
conditions `(i)`, `(ii)`, `(iii)` of Section 5.1 with `A₃ > 0` yields local asymptotic stability
of `E_*(x_*)`. -/
theorem isLocallyAsymptoticallyStable_eqCoexist_of_section5 (P : LeslieGowerParams)
    (hP : P.IsPositive) {x_ : ℝ} (hx_ : 0 < x_) (hy_ : 0 < P.eqCoexistY x_)
    (hz_ : 0 < P.eqCoexistZ x_)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (hi : P.eqCoexistJacobian x_ 0 0 < 0) (hii : 0 < P.eqCoexistJacobian x_ 2 1)
    (hiii :
      P.eqCoexistJacobian x_ 0 0 * P.eqCoexistJacobian x_ 2 0 +
          P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 2 0 +
          P.eqCoexistJacobian x_ 1 0 * P.eqCoexistJacobian x_ 2 1 < 0 ∨
        0 < P.eqCoexistJacobian x_ 0 0 * P.eqCoexistJacobian x_ 0 1 +
          P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 0 1 +
          P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 2 1 ∨
        0 < P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 1 2 +
          P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 1 2 +
          P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 1 0)
    (hA₃ : 0 < rhA₃ (P.eqCoexistJacobian x_)) :
    ODE.IsLocallyAsymptoticallyStable P.vectorField (P.eqCoexist x_) :=
  have ⟨hA₁, hDelta⟩ := P.routhHurwitz_pos_of_section5_conds hP hx_ hy_ hz_ hi hii hiii
  P.isLocallyAsymptoticallyStable_eqCoexist_of_routhHurwitz hP hx_ hden hvf hA₁ hA₃ hDelta

/-- Spectral instability converse for `E_*(x_*)` from any Jacobian root with `0 < μ.re`. -/
theorem not_isLyapunovStable_eqCoexist_of_charpoly_re_pos (P : LeslieGowerParams)
    (hk₁ : 0 < P.k₁) (hk₂ : 0 < P.k₂) {x_ : ℝ} (hx_ : 0 < x_)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (heig : ∃ μ : ℂ, aeval μ (P.jacobian (P.eqCoexist x_)).charpoly = 0 ∧ 0 < μ.re) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqCoexist x_) :=
  ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos hvf
    (P.contDiffAt_vectorField hk₁
      (by rw [mem_domainStrip_iff, eqCoexist_apply_zero]; linarith) 1)
    (P.hasFDerivAt_vectorField hk₁
      (by rw [mem_domainStrip_iff, eqCoexist_apply_zero]; linarith)) heig

/-- Instability converse for `E_*(x_*)`: if `A₃ < 0` (i.e. `det J_* > 0`), then `J_*` has a
positive real eigenvalue and `E_*(x_*)` is not Lyapunov stable. -/
theorem not_isLyapunovStable_eqCoexist_of_rhA₃_neg (P : LeslieGowerParams)
    (hP : P.IsPositive) {x_ : ℝ} (hx_ : 0 < x_)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (hA₃ : rhA₃ (P.eqCoexistJacobian x_) < 0) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqCoexist x_) := by
  have hjac := P.jacobian_eqCoexist hP.theta_pos.ne' hx_.ne' (by linarith [hP.k₂_pos]) hden hvf
  set J := P.jacobian (P.eqCoexist x_)
  have hdet_pos : 0 < J.det := by
    rw [hjac]; linarith [rhA₃_eq_neg_det (P.eqCoexistJacobian x_)]
  have h0 : J.charpoly.eval 0 < 0 := by
    rw [Matrix.eval_charpoly_fin_three]; simp [hdet_pos]
  let R : ℝ := 1 + |J.trace| + |J.principalMinorSum 2| + |J.det|
  have hR1 : 1 ≤ R := by
    dsimp [R]; linarith [abs_nonneg J.trace, abs_nonneg (J.principalMinorSum 2), abs_nonneg J.det]
  have hR_pos : 0 < R := by linarith
  have hR_sq : 1 ≤ R ^ 2 := by nlinarith
  have hR_dom : |J.trace| + |J.principalMinorSum 2| + |J.det| < R := by dsimp [R]; linarith
  have hR_eval : 0 < J.charpoly.eval R := by
    rw [Matrix.eval_charpoly_fin_three]
    have htr : -(|J.trace| * R ^ 2) ≤ -(J.trace * R ^ 2) := by
      have h := mul_le_mul_of_nonneg_right (le_abs_self J.trace) (sq_nonneg R)
      linarith
    have hm2 : -(|J.principalMinorSum 2| * R ^ 2) ≤ J.principalMinorSum 2 * R := by
      have h1 := mul_le_mul_of_nonneg_right (neg_abs_le (J.principalMinorSum 2)) hR_pos.le
      have h2 : |J.principalMinorSum 2| * R ≤ |J.principalMinorSum 2| * (R * R) := by
        calc |J.principalMinorSum 2| * R = |J.principalMinorSum 2| * R * 1 := by ring
          _ ≤ |J.principalMinorSum 2| * R * R :=
            mul_le_mul_of_nonneg_left hR1 (mul_nonneg (abs_nonneg _) hR_pos.le)
          _ = |J.principalMinorSum 2| * (R * R) := by ring
      rw [← sq] at h2
      linarith
    have hdt : -(|J.det| * R ^ 2) ≤ -J.det := by
      have h1 : -|J.det| ≤ -J.det := neg_le_neg (le_abs_self J.det)
      have h2 := le_mul_of_one_le_right (abs_nonneg J.det) hR_sq
      linarith
    have hmain : 0 < R ^ 2 * (R - (|J.trace| + |J.principalMinorSum 2| + |J.det|)) :=
      mul_pos (sq_pos_of_pos hR_pos) (sub_pos.mpr hR_dom)
    linarith
  obtain ⟨r, hr_mem, hr_eval⟩ :=
    intermediate_value_Ioo hR_pos.le J.charpoly.continuous.continuousOn ⟨h0, hR_eval⟩
  dsimp only at hr_eval
  have hroot : aeval (r : ℂ) J.charpoly = 0 := by
    have hcast : aeval (algebraMap ℝ ℂ r) J.charpoly = algebraMap ℝ ℂ (J.charpoly.eval r) := by
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id]
    change aeval (algebraMap ℝ ℂ r) J.charpoly = 0
    rw [hcast, hr_eval, map_zero]
  exact P.not_isLyapunovStable_eqCoexist_of_charpoly_re_pos hP.k₁_pos hP.k₂_pos hx_ hvf
    ⟨(r : ℂ), hroot, by simpa only [Complex.ofReal_re] using hr_mem.1⟩

private lemma multiset_sum_nonpos {m : Multiset ℝ} (hm : ∀ x ∈ m, x ≤ 0) : m.sum ≤ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : a ≤ 0 := hm a (Multiset.mem_cons_self _ _)
      have hs : s.sum ≤ 0 := ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.sum_cons]
      linarith

/-- Instability converse for `E_*(x_*)`: if `A₁ < 0` (i.e. `trace J_* > 0`), then `J_*` has an
eigenvalue with strictly positive real part and `E_*(x_*)` is not Lyapunov stable. -/
theorem not_isLyapunovStable_eqCoexist_of_rhA₁_neg (P : LeslieGowerParams)
    (hP : P.IsPositive) {x_ : ℝ} (hx_ : 0 < x_)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (hA₁ : rhA₁ (P.eqCoexistJacobian x_) < 0) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqCoexist x_) := by
  have hjac := P.jacobian_eqCoexist hP.theta_pos.ne' hx_.ne' (by linarith [hP.k₂_pos]) hden hvf
  set J := P.jacobian (P.eqCoexist x_)
  have htr_pos : 0 < J.trace := by
    rw [hjac]; linarith [rhA₁_eq_neg_trace (P.eqCoexistJacobian x_)]
  let Q : ℂ[X] := (J.map (algebraMap ℝ ℂ)).charpoly
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  have hmonic : Q.Monic := Matrix.charpoly_monic _
  have hdeg : Q.natDegree = 3 := by
    change (J.map (algebraMap ℝ ℂ)).charpoly.natDegree = 3
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hnext : Q.nextCoeff = -(J.trace : ℂ) := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hdeg]
    have htr := Matrix.trace_eq_neg_charpoly_coeff (J.map (algebraMap ℝ ℂ))
    rw [Fintype.card_fin] at htr
    have hmap : (J.map (algebraMap ℝ ℂ)).trace = (J.trace : ℂ) := by
      change (J.map (algebraMap ℝ ℂ)).trace = algebraMap ℝ ℂ J.trace
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
    change Q.coeff (3 - 1) = -(J.trace : ℂ)
    rw [← hmap, htr, neg_neg]
  have hsumC : Q.roots.sum = (J.trace : ℂ) := by
    have hns := hsplits.nextCoeff_eq_neg_sum_roots_of_monic hmonic
    rw [hnext] at hns; exact neg_inj.mp hns.symm
  have hsumR : (Q.roots.map Complex.re).sum = J.trace := by
    have hre : (Q.roots.sum).re = (Q.roots.map Complex.re).sum :=
      map_multiset_sum Complex.reAddGroupHom Q.roots
    rw [← hre, hsumC, Complex.ofReal_re]
  have hex : ∃ x ∈ Q.roots.map Complex.re, 0 < x := by
    by_contra hno; push Not at hno
    have hle := multiset_sum_nonpos hno
    linarith [hsumR]
  obtain ⟨r, hr_mem, hr_pos⟩ := hex
  obtain ⟨μ, hμ_mem, rfl⟩ := Multiset.mem_map.mp hr_mem
  have haeval : aeval μ J.charpoly = 0 := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
    exact Polynomial.isRoot_of_mem_roots hμ_mem
  exact P.not_isLyapunovStable_eqCoexist_of_charpoly_re_pos hP.k₁_pos hP.k₂_pos hx_ hvf
    ⟨μ, haeval, hr_pos⟩

/-- Instability converse for `E_*(x_*)`: if `A₃ > 0` and `A₁ A₂ - A₃ < 0`, then `J_*` has an
eigenvalue with strictly positive real part and `E_*(x_*)` is not Lyapunov stable. -/
theorem not_isLyapunovStable_eqCoexist_of_rhDelta_neg (P : LeslieGowerParams)
    (hP : P.IsPositive) {x_ : ℝ} (hx_ : 0 < x_)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (hA₃ : 0 < rhA₃ (P.eqCoexistJacobian x_))
    (hDelta : rhA₁ (P.eqCoexistJacobian x_) * rhA₂ (P.eqCoexistJacobian x_) -
      rhA₃ (P.eqCoexistJacobian x_) < 0) :
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqCoexist x_) := by
  have hjac := P.jacobian_eqCoexist hP.theta_pos.ne' hx_.ne' (by linarith [hP.k₂_pos]) hden hvf
  set J := P.jacobian (P.eqCoexist x_)
  have h1 := rhA₁_eq_neg_trace (P.eqCoexistJacobian x_)
  have h2 := rhA₂_eq_principalMinorSum (P.eqCoexistJacobian x_)
  have h3 := rhA₃_eq_neg_det (P.eqCoexistJacobian x_)
  have hnotH : ¬ J.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_three_iff_minimal, hjac]
    rw [h1, h2, h3] at hDelta
    intro ⟨_, _, hle⟩; linarith
  rw [Matrix.isHurwitzStable_iff] at hnotH; push Not at hnotH
  obtain ⟨μ, hμ_root, hμ_ge⟩ := hnotH
  refine P.not_isLyapunovStable_eqCoexist_of_charpoly_re_pos hP.k₁_pos hP.k₂_pos hx_ hvf
    ⟨μ, hμ_root, lt_of_le_of_ne hμ_ge fun hre ↦ ?_⟩
  have htr_c : ((J.trace : ℝ) : ℂ) = -(rhA₁ (P.eqCoexistJacobian x_) : ℂ) := by
    exact_mod_cast (show J.trace = -rhA₁ (P.eqCoexistJacobian x_) by rw [hjac, h1, neg_neg])
  have hm2_c : ((J.principalMinorSum 2 : ℝ) : ℂ) = (rhA₂ (P.eqCoexistJacobian x_) : ℂ) := by
    exact_mod_cast (by rw [hjac, h2])
  have hdet_c : ((J.det : ℝ) : ℂ) = -(rhA₃ (P.eqCoexistJacobian x_) : ℂ) := by
    exact_mod_cast (show J.det = -rhA₃ (P.eqCoexistJacobian x_) by rw [hjac, h3, neg_neg])
  have haeval : μ ^ 3 + (rhA₁ (P.eqCoexistJacobian x_) : ℂ) * μ ^ 2 +
      (rhA₂ (P.eqCoexistJacobian x_) : ℂ) * μ + (rhA₃ (P.eqCoexistJacobian x_) : ℂ) = 0 := by
    rw [Matrix.aeval_charpoly_fin_three] at hμ_root
    change μ ^ 3 - (J.trace : ℂ) * μ ^ 2 + (J.principalMinorSum 2 : ℂ) * μ - (J.det : ℂ) = 0
      at hμ_root
    rw [htr_c, hm2_c, hdet_c] at hμ_root
    linear_combination hμ_root
  have hμ_im : μ = ⟨0, μ.im⟩ := Complex.ext hre.symm rfl
  have hre_eq : (μ ^ 3 + (rhA₁ (P.eqCoexistJacobian x_) : ℂ) * μ ^ 2 +
      (rhA₂ (P.eqCoexistJacobian x_) : ℂ) * μ + (rhA₃ (P.eqCoexistJacobian x_) : ℂ)).re =
      -rhA₁ (P.eqCoexistJacobian x_) * μ.im ^ 2 + rhA₃ (P.eqCoexistJacobian x_) := by
    rw [hμ_im]; simp [pow_succ, Complex.mul_re, Complex.mul_im]
  have him_eq : (μ ^ 3 + (rhA₁ (P.eqCoexistJacobian x_) : ℂ) * μ ^ 2 +
      (rhA₂ (P.eqCoexistJacobian x_) : ℂ) * μ + (rhA₃ (P.eqCoexistJacobian x_) : ℂ)).im =
      μ.im * (rhA₂ (P.eqCoexistJacobian x_) - μ.im ^ 2) := by
    rw [hμ_im]; simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have hre0 : -rhA₁ (P.eqCoexistJacobian x_) * μ.im ^ 2 + rhA₃ (P.eqCoexistJacobian x_) = 0 := by
    rw [← hre_eq, haeval, Complex.zero_re]
  have him0 : μ.im * (rhA₂ (P.eqCoexistJacobian x_) - μ.im ^ 2) = 0 := by
    rw [← him_eq, haeval, Complex.zero_im]
  rcases mul_eq_zero.mp him0 with him_zero | him_sq
  · rw [him_zero] at hre0; simp at hre0; linarith
  · have h1' : rhA₃ (P.eqCoexistJacobian x_) = rhA₁ (P.eqCoexistJacobian x_) * μ.im ^ 2 := by
      linarith
    have h2' : μ.im ^ 2 = rhA₂ (P.eqCoexistJacobian x_) := by linarith
    rw [h2'] at h1'; linarith

/-- At any positive-prey coexistence equilibrium `E_*(x_*)`, the `(0, 0)` Jacobian entry reduces to
`(-2 b₁ x_*^3 + a₁ x_*^2 - a₁ k₁) / (x_*^2 + k₁)`. -/
theorem eqCoexistJacobian_zero_zero_eq_of_vectorField_eq_zero (P : LeslieGowerParams) {x_ : ℝ}
    (hx_ : x_ ≠ 0) (hk₁x : x_ ^ 2 + P.k₁ ≠ 0)
    (hvf : P.vectorField (P.eqCoexist x_) = 0) :
    P.eqCoexistJacobian x_ 0 0 =
      (-2 * P.b₁ * x_ ^ 3 + P.a₁ * x_ ^ 2 - P.a₁ * P.k₁) / (x_ ^ 2 + P.k₁) := by
  have hvf0 := congrFun hvf 0
  simp only [vectorField_apply_zero, eqCoexist_apply_zero, eqCoexist_apply_one,
    eqCoexist_apply_two, Pi.zero_apply] at hvf0
  have hk₁x' : P.k₁ + x_ ^ 2 ≠ 0 := by rw [add_comm]; exact hk₁x
  have hbal : P.c₁ * x_ * P.eqCoexistY x_ + P.p * P.c₁ * x_ * P.eqCoexistZ x_ =
      (P.a₁ - P.b₁ * x_) * (x_ ^ 2 + P.k₁) := by
    apply mul_left_cancel₀ hx_
    field_simp [hk₁x'] at hvf0
    linear_combination -hvf0
  rw [eqCoexistJacobian_apply_zero_zero]
  field_simp [hk₁x]
  linear_combination (x_ ^ 2 - P.k₁) * hbal

/-- **Exact factored determinant formula for `rhA₃` at `E_*(x_*)`**: reveals the competing term
`- (a₂ - a₃) c₁ x_*^2 (c₃ - p c₂)` responsible for `A₃ < 0` when `p < c₃ / c₂`. -/
theorem rhA₃_eqCoexistJacobian_eq (P : LeslieGowerParams) {x_ : ℝ}
    (hθ : P.theta ≠ 0) (hk₁x : x_ ^ 2 + P.k₁ ≠ 0) (hk₂x : x_ + P.k₂ ≠ 0)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0) :
    rhA₃ (P.eqCoexistJacobian x_) =
      P.eqCoexistY x_ * P.eqCoexistZ x_ * P.theta / (x_ + P.k₂) *
        (-P.eqCoexistJacobian x_ 0 0 * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃) -
          (P.a₂ - P.a₃) * P.c₁ * x_ ^ 2 * (P.c₃ - P.p * P.c₂) /
            ((x_ ^ 2 + P.k₁) * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃))) := by
  set q := P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃
  have hq : q ≠ 0 := hden
  have hsum : P.eqCoexistY x_ + P.eqCoexistZ x_ = (P.a₂ - P.a₃) * (x_ + P.k₂) / q := by
    rw [eqCoexistY_def, eqCoexistZ_def,
      show P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ = q from rfl]
    field_simp [hθ, hq]; ring
  rw [rhA₃_def, eqCoexistJacobian_apply_zero_one, eqCoexistJacobian_apply_zero_two,
    eqCoexistJacobian_apply_one_zero, eqCoexistJacobian_apply_one_one,
    eqCoexistJacobian_apply_one_two, eqCoexistJacobian_apply_two_zero,
    eqCoexistJacobian_apply_two_one, eqCoexistJacobian_apply_two_two, hsum]
  field_simp [hk₁x, hk₂x, hq]; ring

/-- **Sharp sufficient Section 5.1 corollary under `c₃ ≤ p c₂`**: when `P.IsBiological`,
`0 < θ x_* + k₂ θ + c₂ - c₃`, and `c₃ ≤ p c₂`, conditions `(i)`–`(iii)` automatically imply
`A₃ > 0` and hence local asymptotic stability of `E_*(x_*)`. -/
theorem isLocallyAsymptoticallyStable_eqCoexist_of_section5_and_c₃_le_p_c₂
    (P : LeslieGowerParams) (hP : P.IsBiological) {x_ : ℝ} (hx_ : 0 < x_)
    (hy_ : 0 < P.eqCoexistY x_) (hz_ : 0 < P.eqCoexistZ x_)
    (hden : 0 < P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃)
    (hc₃_le : P.c₃ ≤ P.p * P.c₂)
    (hvf : P.vectorField (P.eqCoexist x_) = 0)
    (hi : P.eqCoexistJacobian x_ 0 0 < 0) (hii : 0 < P.eqCoexistJacobian x_ 2 1)
    (hiii :
      P.eqCoexistJacobian x_ 0 0 * P.eqCoexistJacobian x_ 2 0 +
          P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 2 0 +
          P.eqCoexistJacobian x_ 1 0 * P.eqCoexistJacobian x_ 2 1 < 0 ∨
        0 < P.eqCoexistJacobian x_ 0 0 * P.eqCoexistJacobian x_ 0 1 +
          P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 0 1 +
          P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 2 1 ∨
        0 < P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 1 2 +
          P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 1 2 +
          P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 1 0) :
    ODE.IsLocallyAsymptoticallyStable P.vectorField (P.eqCoexist x_) := by
  have hk₁x : 0 < x_ ^ 2 + P.k₁ := by positivity [hP.k₁_pos]
  have hk₂x : 0 < x_ + P.k₂ := by linarith [hP.k₂_pos]
  refine P.isLocallyAsymptoticallyStable_eqCoexist_of_section5 hP.isPositive hx_ hy_ hz_
    hden.ne' hvf hi hii hiii ?_
  rw [P.rhA₃_eqCoexistJacobian_eq hP.theta_pos.ne' hk₁x.ne' hk₂x.ne' hden.ne']
  have hpref : 0 < P.eqCoexistY x_ * P.eqCoexistZ x_ * P.theta / (x_ + P.k₂) :=
    div_pos (mul_pos (mul_pos hy_ hz_) hP.theta_pos) hk₂x
  have hterm1 : 0 < -P.eqCoexistJacobian x_ 0 0 * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃) :=
    mul_pos (neg_pos.mpr hi) hden
  have hnum_nonpos : (P.a₂ - P.a₃) * P.c₁ * x_ ^ 2 * (P.c₃ - P.p * P.c₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hP.a₃_le_a₂) hP.c₁_nonneg) (sq_nonneg x_))
      (sub_nonpos.mpr hc₃_le)
  have hterm2 : (P.a₂ - P.a₃) * P.c₁ * x_ ^ 2 * (P.c₃ - P.p * P.c₂) /
      ((x_ ^ 2 + P.k₁) * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum_nonpos (mul_pos hk₁x hden).le
  exact mul_pos hpref (by linarith)

end LeslieGowerParams

/-! ### 3. Section 5.1 Counterexample (`A₃ < 0`) and Repaired Stability Witness -/

/-- **Section 5.1 Counterexample Witness**: for the biologically feasible parameter set
`paramCounterexampleSection5` (`p = 1 / 10`) at the interior coexistence equilibrium
`E_* = paramCounterexampleSection5.eqCoexist 2 = ![2, 1, 4] ∈ posOrthant`, conditions `(i)`,
`(ii)`, and `(iii)` of Section 5.1 hold strictly (`m₁₁ = -1 / 50 < 0`, `m₃₂ = 16 / 3 > 0`, and
both the first and third signed combinations in `(iii)` hold), yet
`rhA₃ (paramCounterexampleSection5.eqCoexistJacobian 2) = -3028 / 45 < 0` and `E_*` is not
Lyapunov stable. -/
theorem paramCounterexampleSection5_witness :
    let P := paramCounterexampleSection5
    P.IsBiological ∧
    P.eqCoexist 2 = ![2, 1, 4] ∧
    P.eqCoexist 2 ∈ posOrthant ∧
    P.vectorField (P.eqCoexist 2) = 0 ∧
    P.eqCoexistJacobian 2 0 0 = -1 / 50 ∧
    P.eqCoexistJacobian 2 2 1 = 16 / 3 ∧
    P.eqCoexistJacobian 2 0 0 * P.eqCoexistJacobian 2 2 0 +
      P.eqCoexistJacobian 2 2 2 * P.eqCoexistJacobian 2 2 0 +
      P.eqCoexistJacobian 2 1 0 * P.eqCoexistJacobian 2 2 1 = -404 / 45 ∧
    P.eqCoexistJacobian 2 1 1 * P.eqCoexistJacobian 2 1 2 +
      P.eqCoexistJacobian 2 2 2 * P.eqCoexistJacobian 2 1 2 +
      P.eqCoexistJacobian 2 0 2 * P.eqCoexistJacobian 2 1 0 = 59 / 9 ∧
    rhA₃ (P.eqCoexistJacobian 2) = -3028 / 45 ∧
    ¬ ODE.IsLyapunovStable P.vectorField (P.eqCoexist 2) := by
  dsimp only
  set P := paramCounterexampleSection5
  have hy : P.eqCoexistY 2 = 1 := by
    rw [LeslieGowerParams.eqCoexistY_def]
    simp only [P, paramCounterexampleSection5_a₂, paramCounterexampleSection5_a₃,
      paramCounterexampleSection5_c₂, paramCounterexampleSection5_c₃,
      paramCounterexampleSection5_k₂, paramCounterexampleSection5_theta]
    norm_num
  have hz : P.eqCoexistZ 2 = 4 := by
    rw [LeslieGowerParams.eqCoexistZ_def]
    simp only [P, paramCounterexampleSection5_a₂, paramCounterexampleSection5_a₃,
      paramCounterexampleSection5_c₂, paramCounterexampleSection5_c₃,
      paramCounterexampleSection5_k₂, paramCounterexampleSection5_theta]
    norm_num
  have heq : P.eqCoexist 2 = ![2, 1, 4] := by
    ext i; fin_cases i <;> simp [hy, hz]
  have hpos : P.eqCoexist 2 ∈ posOrthant := by
    rw [heq]; intro i; fin_cases i <;> simp
  have hvf : P.vectorField (P.eqCoexist 2) = 0 := by
    rw [heq]; ext i; fin_cases i <;> simp [P] <;> norm_num
  have hm00 : P.eqCoexistJacobian 2 0 0 = -1 / 50 := by
    rw [LeslieGowerParams.eqCoexistJacobian_apply_zero_zero, hy, hz]
    simp only [P, paramCounterexampleSection5_b₁, paramCounterexampleSection5_c₁,
      paramCounterexampleSection5_k₁, paramCounterexampleSection5_p]; norm_num
  have hm21 : P.eqCoexistJacobian 2 2 1 = 16 / 3 := by
    rw [LeslieGowerParams.eqCoexistJacobian_apply_two_one, hz]
    simp only [P, paramCounterexampleSection5_c₃, paramCounterexampleSection5_k₂,
      paramCounterexampleSection5_theta]; norm_num
  have h3a : P.eqCoexistJacobian 2 0 0 * P.eqCoexistJacobian 2 2 0 +
      P.eqCoexistJacobian 2 2 2 * P.eqCoexistJacobian 2 2 0 +
      P.eqCoexistJacobian 2 1 0 * P.eqCoexistJacobian 2 2 1 = -404 / 45 := by
    rw [hm00, hm21, LeslieGowerParams.eqCoexistJacobian_apply_one_zero,
      LeslieGowerParams.eqCoexistJacobian_apply_two_zero,
      LeslieGowerParams.eqCoexistJacobian_apply_two_two, hy, hz]
    simp only [P, paramCounterexampleSection5_c₂, paramCounterexampleSection5_c₃,
      paramCounterexampleSection5_k₂]; norm_num
  have h3c : P.eqCoexistJacobian 2 1 1 * P.eqCoexistJacobian 2 1 2 +
      P.eqCoexistJacobian 2 2 2 * P.eqCoexistJacobian 2 1 2 +
      P.eqCoexistJacobian 2 0 2 * P.eqCoexistJacobian 2 1 0 = 59 / 9 := by
    rw [LeslieGowerParams.eqCoexistJacobian_apply_zero_two,
      LeslieGowerParams.eqCoexistJacobian_apply_one_zero,
      LeslieGowerParams.eqCoexistJacobian_apply_one_one,
      LeslieGowerParams.eqCoexistJacobian_apply_one_two,
      LeslieGowerParams.eqCoexistJacobian_apply_two_two, hy, hz]
    simp only [P, paramCounterexampleSection5_c₁, paramCounterexampleSection5_c₂,
      paramCounterexampleSection5_c₃, paramCounterexampleSection5_theta,
      paramCounterexampleSection5_k₁, paramCounterexampleSection5_k₂,
      paramCounterexampleSection5_p]; norm_num
  have hA₃ : rhA₃ (P.eqCoexistJacobian 2) = -3028 / 45 := by
    rw [rhA₃_def, hm00, hm21, LeslieGowerParams.eqCoexistJacobian_apply_zero_one,
      LeslieGowerParams.eqCoexistJacobian_apply_zero_two,
      LeslieGowerParams.eqCoexistJacobian_apply_one_zero,
      LeslieGowerParams.eqCoexistJacobian_apply_one_one,
      LeslieGowerParams.eqCoexistJacobian_apply_one_two,
      LeslieGowerParams.eqCoexistJacobian_apply_two_zero,
      LeslieGowerParams.eqCoexistJacobian_apply_two_two, hy, hz]
    simp only [P, paramCounterexampleSection5_c₁, paramCounterexampleSection5_c₂,
      paramCounterexampleSection5_c₃, paramCounterexampleSection5_theta,
      paramCounterexampleSection5_k₁, paramCounterexampleSection5_k₂,
      paramCounterexampleSection5_p]; norm_num
  have hinstab : ¬ ODE.IsLyapunovStable P.vectorField (P.eqCoexist 2) :=
    P.not_isLyapunovStable_eqCoexist_of_rhA₃_neg paramCounterexampleSection5_isBiological.isPositive
      (by norm_num)
      (by simp only [P, paramCounterexampleSection5_c₂, paramCounterexampleSection5_c₃,
            paramCounterexampleSection5_k₂, paramCounterexampleSection5_theta]; norm_num)
      hvf (by rw [hA₃]; norm_num)
  exact ⟨paramCounterexampleSection5_isBiological, heq, hpos, hvf, hm00, hm21, h3a, h3c, hA₃,
    hinstab⟩

/-- **Formal refutation of `A₃ > 0` from Section 5.1 conditions `(i)`–`(iii)`**: conditions `(i)`,
`(ii)`, and `(iii)` at a biologically feasible coexistence equilibrium `E_* ∈ posOrthant` do not
imply `0 < rhA₃ (P.eqCoexistJacobian x_*)`. -/
theorem not_forall_section5_conds_imply_rhA₃_pos :
    ¬ ∀ (P : LeslieGowerParams) (x_ : ℝ),
      P.IsBiological → 0 < x_ → 0 < P.eqCoexistY x_ → 0 < P.eqCoexistZ x_ →
      P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 →
      P.vectorField (P.eqCoexist x_) = 0 →
      P.eqCoexistJacobian x_ 0 0 < 0 →
      0 < P.eqCoexistJacobian x_ 2 1 →
      (P.eqCoexistJacobian x_ 0 0 * P.eqCoexistJacobian x_ 2 0 +
          P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 2 0 +
          P.eqCoexistJacobian x_ 1 0 * P.eqCoexistJacobian x_ 2 1 < 0 ∨
        0 < P.eqCoexistJacobian x_ 0 0 * P.eqCoexistJacobian x_ 0 1 +
          P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 0 1 +
          P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 2 1 ∨
        0 < P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 1 2 +
          P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 1 2 +
          P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 1 0) →
      0 < rhA₃ (P.eqCoexistJacobian x_) := by
  intro hall
  obtain ⟨hbio, _, hpos, hvf, hm00, hm21, h3a, _, hA₃, _⟩ := paramCounterexampleSection5_witness
  have hy : 0 < paramCounterexampleSection5.eqCoexistY 2 := by
    simpa [LeslieGowerParams.eqCoexist_apply_one] using hpos 1
  have hz : 0 < paramCounterexampleSection5.eqCoexistZ 2 := by
    simpa [LeslieGowerParams.eqCoexist_apply_two] using hpos 2
  have hposA₃ := hall paramCounterexampleSection5 2 hbio (by norm_num) hy hz
    (by simp only [paramCounterexampleSection5_c₂, paramCounterexampleSection5_c₃,
          paramCounterexampleSection5_k₂, paramCounterexampleSection5_theta]; norm_num)
    hvf (by rw [hm00]; norm_num) (by rw [hm21]; norm_num)
    (Or.inl (by rw [h3a]; norm_num))
  rw [hA₃] at hposA₃
  norm_num at hposA₃

/-- **Formal refutation of the unamended Section 5.1 local stability claim**: conditions `(i)`,
`(ii)`, and `(iii)` at a biologically feasible coexistence equilibrium `E_* ∈ posOrthant` do not
imply `ODE.IsLocallyAsymptoticallyStable P.vectorField (P.eqCoexist x_*)`. -/
theorem not_forall_section5_conds_imply_locallyAsymptoticallyStable :
    ¬ ∀ (P : LeslieGowerParams) (x_ : ℝ),
      P.IsBiological → 0 < x_ → 0 < P.eqCoexistY x_ → 0 < P.eqCoexistZ x_ →
      P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 →
      P.vectorField (P.eqCoexist x_) = 0 →
      P.eqCoexistJacobian x_ 0 0 < 0 →
      0 < P.eqCoexistJacobian x_ 2 1 →
      (P.eqCoexistJacobian x_ 0 0 * P.eqCoexistJacobian x_ 2 0 +
          P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 2 0 +
          P.eqCoexistJacobian x_ 1 0 * P.eqCoexistJacobian x_ 2 1 < 0 ∨
        0 < P.eqCoexistJacobian x_ 0 0 * P.eqCoexistJacobian x_ 0 1 +
          P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 0 1 +
          P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 2 1 ∨
        0 < P.eqCoexistJacobian x_ 1 1 * P.eqCoexistJacobian x_ 1 2 +
          P.eqCoexistJacobian x_ 2 2 * P.eqCoexistJacobian x_ 1 2 +
          P.eqCoexistJacobian x_ 0 2 * P.eqCoexistJacobian x_ 1 0) →
      ODE.IsLocallyAsymptoticallyStable P.vectorField (P.eqCoexist x_) := by
  intro hall
  obtain ⟨hbio, _, hpos, hvf, hm00, hm21, h3a, _, _, hinstab⟩ := paramCounterexampleSection5_witness
  have hy : 0 < paramCounterexampleSection5.eqCoexistY 2 := by
    simpa [LeslieGowerParams.eqCoexist_apply_one] using hpos 1
  have hz : 0 < paramCounterexampleSection5.eqCoexistZ 2 := by
    simpa [LeslieGowerParams.eqCoexist_apply_two] using hpos 2
  have hstab := hall paramCounterexampleSection5 2 hbio (by norm_num) hy hz
    (by simp only [paramCounterexampleSection5_c₂, paramCounterexampleSection5_c₃,
          paramCounterexampleSection5_k₂, paramCounterexampleSection5_theta]; norm_num)
    hvf (by rw [hm00]; norm_num) (by rw [hm21]; norm_num)
    (Or.inl (by rw [h3a]; norm_num))
  exact hinstab hstab.1

/-- **Concrete rational non-vacuity witness for repaired Section 5.1 local stability**: for
`paramSection5Witness` (`p = 9 / 10`, `b₁ = 10`, `a₁ = 192 / 5`), `E_* = (2, 1, 4) ∈ posOrthant`
satisfies all hypotheses of `isLocallyAsymptoticallyStable_eqCoexist_of_section5` with
`rhA₃ = 3616 / 45 > 0`, hence is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_paramSection5Witness :
    paramSection5Witness.IsBiological ∧
    paramSection5Witness.eqCoexist 2 = ![2, 1, 4] ∧
    paramSection5Witness.vectorField ![2, 1, 4] = 0 ∧
    rhA₃ (paramSection5Witness.eqCoexistJacobian 2) = 3616 / 45 ∧
    ODE.IsLocallyAsymptoticallyStable paramSection5Witness.vectorField ![2, 1, 4] := by
  set P := paramSection5Witness
  have hy : P.eqCoexistY 2 = 1 := by
    rw [LeslieGowerParams.eqCoexistY_def]
    simp only [P, paramSection5Witness_a₂, paramSection5Witness_a₃, paramSection5Witness_c₂,
      paramSection5Witness_c₃, paramSection5Witness_k₂, paramSection5Witness_theta]; norm_num
  have hz : P.eqCoexistZ 2 = 4 := by
    rw [LeslieGowerParams.eqCoexistZ_def]
    simp only [P, paramSection5Witness_a₂, paramSection5Witness_a₃, paramSection5Witness_c₂,
      paramSection5Witness_c₃, paramSection5Witness_k₂, paramSection5Witness_theta]; norm_num
  have heq : P.eqCoexist 2 = ![2, 1, 4] := by
    ext i; fin_cases i <;> simp [hy, hz]
  have hvf : P.vectorField (P.eqCoexist 2) = 0 := by
    rw [heq]; ext i; fin_cases i <;> simp [P] <;> norm_num
  have hm00 : P.eqCoexistJacobian 2 0 0 = -224 / 25 := by
    rw [LeslieGowerParams.eqCoexistJacobian_apply_zero_zero, hy, hz]
    simp only [P, paramSection5Witness_b₁, paramSection5Witness_c₁,
      paramSection5Witness_k₁, paramSection5Witness_p]; norm_num
  have hm21 : P.eqCoexistJacobian 2 2 1 = 16 / 3 := by
    rw [LeslieGowerParams.eqCoexistJacobian_apply_two_one, hz]
    simp only [P, paramSection5Witness_c₃, paramSection5Witness_k₂,
      paramSection5Witness_theta]; norm_num
  have h3a : P.eqCoexistJacobian 2 0 0 * P.eqCoexistJacobian 2 2 0 +
      P.eqCoexistJacobian 2 2 2 * P.eqCoexistJacobian 2 2 0 +
      P.eqCoexistJacobian 2 1 0 * P.eqCoexistJacobian 2 2 1 < 0 := by
    rw [hm00, hm21, LeslieGowerParams.eqCoexistJacobian_apply_one_zero,
      LeslieGowerParams.eqCoexistJacobian_apply_two_zero,
      LeslieGowerParams.eqCoexistJacobian_apply_two_two, hy, hz]
    simp only [P, paramSection5Witness_c₂, paramSection5Witness_c₃,
      paramSection5Witness_k₂]; norm_num
  have hA₃ : rhA₃ (P.eqCoexistJacobian 2) = 3616 / 45 := by
    rw [rhA₃_def, hm00, hm21, LeslieGowerParams.eqCoexistJacobian_apply_zero_one,
      LeslieGowerParams.eqCoexistJacobian_apply_zero_two,
      LeslieGowerParams.eqCoexistJacobian_apply_one_zero,
      LeslieGowerParams.eqCoexistJacobian_apply_one_one,
      LeslieGowerParams.eqCoexistJacobian_apply_one_two,
      LeslieGowerParams.eqCoexistJacobian_apply_two_zero,
      LeslieGowerParams.eqCoexistJacobian_apply_two_two, hy, hz]
    simp only [P, paramSection5Witness_c₁, paramSection5Witness_c₂, paramSection5Witness_c₃,
      paramSection5Witness_theta, paramSection5Witness_k₁, paramSection5Witness_k₂,
      paramSection5Witness_p]; norm_num
  have hstab : ODE.IsLocallyAsymptoticallyStable P.vectorField (P.eqCoexist 2) :=
    P.isLocallyAsymptoticallyStable_eqCoexist_of_section5
      paramSection5Witness_isBiological.isPositive
      (by norm_num) (by rw [hy]; norm_num) (by rw [hz]; norm_num)
      (by simp only [P, paramSection5Witness_c₂, paramSection5Witness_c₃,
            paramSection5Witness_k₂, paramSection5Witness_theta]; norm_num)
      hvf (by rw [hm00]; norm_num) (by rw [hm21]; norm_num) (Or.inl h3a) (by rw [hA₃]; norm_num)
  exact ⟨paramSection5Witness_isBiological, heq, heq ▸ hvf, hA₃, heq ▸ hstab⟩

end Papers.arxiv_1706_09144
