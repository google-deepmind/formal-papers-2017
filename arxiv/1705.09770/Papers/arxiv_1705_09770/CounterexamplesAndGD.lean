module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Hazim Shakhatreh, Abdallah Khreishah, Bo Ji,
"Providing Wireless Coverage to High-rise Buildings Using UAVs",
arXiv:1705.09770 (v1), https://arxiv.org/abs/1705.09770.
Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1705_09770.SymmetricPlacement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Symmetric Placement Counterexamples, Gradient Descent, and Table I Parameters

Formalization of the global disproofs of Theorems 2 and 3, the stand-off non-vacuity
witness, the horizontal derivative and gradient descent algorithm (Equation (13) and Algorithm 1),
and Section V Table I simulation parameters from Shakhatreh, Khreishah, and Ji
(`arXiv:1705.09770v1`).

## Main declarations

* `counterexamplePermZ`, `counterexamplePermY`, `counterexampleUsersZ`,
  `ituUavTotalPathLoss_counterexampleUsersZ_lt_mid`,
  `totalTransmitPower_counterexampleUsersZ_lt_mid`, `disproof_theorem_two`: global refutation
  of Theorem 2 showing that for $4$ distinct users strictly inside $(0, 20) \times (0, 50) \times
  (0, 200)$ symmetric across both $z = 100$ and $y = 25$, `(-1, 25, 1)` strictly beats every
  midplane placement `(x_UAV, y_UAV, 0.5 * 200)` in total path loss and total transmit power.
* `counterexampleUsersY`, `ituUavTotalPathLoss_counterexampleUsersY_lt_mid`,
  `totalTransmitPower_counterexampleUsersY_lt_mid`, `disproof_theorem_three`,
  `standOff_midZ_witness`: global refutation of Theorem 3 showing that `(-1, 1, 100)`
  strictly beats every midplane placement `(x_UAV, 0.5 * 50, z_UAV)`, plus a stand-off
  non-vacuity witness at `x_UAV = -200` where `z_UAV = 100` is globally optimal over $[0, 200]$.
* `userPathLossDerivX`, `totalPathLossDerivX`, `hasDerivAt_uavTotalPathLoss_x`,
  `gradDescentStep`, `gradDescentAlgo`: horizontal gradient (Equation (13)) and Algorithm 1.
* `tableOneHeights`, `tableOneHorizontalWidths`, `tableOneVerticalWidth`, `tableOneFloorHeight`,
  `tableOneStepSize`, `tableOneMaxIterations`, `tableOneCarrierFreqGhz`, `tableOneUsersPerFloor`:
  Section V Table I numerical parameters.

## Source correspondence & errata

* Section IV.B, Theorems 2 & 3 (`ICC.tex:203-205`, `ICC.tex:268-270`): `disproof_theorem_two`,
  `disproof_theorem_three`, and `standOff_midZ_witness`.
* Section IV.B, Equation (13) & Algorithm 1 (`ICC.tex:278-314`): `userPathLossDerivX`,
  `totalPathLossDerivX`, `hasDerivAt_uavTotalPathLoss_x`, `gradDescentStep`, `gradDescentAlgo`.
* Section V, Table I (`ICC.tex:322-350`): `tableOneHeights` through `tableOneUsersPerFloor`.
-/

public section

namespace Papers.arxiv_1705_09770

private theorem one_sub_cosIncidentAngle_sq_le_one (uav user : ℝ × ℝ × ℝ) :
    (1 - cosIncidentAngle uav user) ^ 2 ≤ 1 := by
  have h0 : 0 ≤ cosIncidentAngle uav user := cosIncidentAngle_nonneg uav user
  have h1 : cosIncidentAngle uav user ≤ 1 := cosIncidentAngle_le_one uav user
  nlinarith

private theorem sum_itu_lower_bound_of_dist3D_ge {d : ℝ} (hd : 0 < d)
    (users : Fin 4 → ℝ × ℝ × ℝ) (uav : ℝ × ℝ × ℝ)
    (hdist : ∀ i : Fin 4, d ≤ dist3D uav (users i)) :
    80 * Real.logb 10 d ≤ ∑ i : Fin 4,
      (ituW * Real.logb 10 (dist3D uav (users i)) +
        ituG3 * (1 - cosIncidentAngle uav (users i)) ^ 2) := by
  have hterm : ∀ i : Fin 4, 20 * Real.logb 10 d ≤
      ituW * Real.logb 10 (dist3D uav (users i)) +
        ituG3 * (1 - cosIncidentAngle uav (users i)) ^ 2 := by
    intro i
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) hd (hdist i)
    have hpen : 0 ≤ ituG3 * (1 - cosIncidentAngle uav (users i)) ^ 2 :=
      mul_nonneg (le_of_lt ituG3_pos) (sq_nonneg _)
    rw [ituW_def]; linarith
  calc (80 : ℝ) * Real.logb 10 d
      = ∑ _i : Fin 4, 20 * Real.logb 10 d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i

/-! ### Section 1: Global Disproof of Theorem 2 (`ICC.tex:203-205`) -/

/-- Involutive permutation swapping $(0 \leftrightarrow 2)$ and $(1 \leftrightarrow 3)$ on `Fin 4`,
pairing users reflected across $z = 0.5 z_b$. -/
def counterexamplePermZ : Fin 4 ≃ Fin 4 := Equiv.swap 0 2 * Equiv.swap 1 3
/-- Unfolding lemma for `counterexamplePermZ`. -/
theorem counterexamplePermZ_def :
    counterexamplePermZ = Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 := by rfl

@[simp] private theorem counterexamplePermZ_zero : counterexamplePermZ 0 = 2 := by decide
@[simp] private theorem counterexamplePermZ_one : counterexamplePermZ 1 = 3 := by decide
@[simp] private theorem counterexamplePermZ_two : counterexamplePermZ 2 = 0 := by decide
@[simp] private theorem counterexamplePermZ_three : counterexamplePermZ 3 = 1 := by decide

/-- Involutive permutation swapping $(0 \leftrightarrow 1)$ and $(2 \leftrightarrow 3)$ on `Fin 4`,
pairing users reflected across $y = 0.5 y_b$. -/
def counterexamplePermY : Fin 4 ≃ Fin 4 := Equiv.swap 0 1 * Equiv.swap 2 3
/-- Unfolding lemma for `counterexamplePermY`. -/
theorem counterexamplePermY_def :
    counterexamplePermY = Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 := by rfl

@[simp] private theorem counterexamplePermY_zero : counterexamplePermY 0 = 1 := by decide
@[simp] private theorem counterexamplePermY_one : counterexamplePermY 1 = 0 := by decide
@[simp] private theorem counterexamplePermY_two : counterexamplePermY 2 = 3 := by decide
@[simp] private theorem counterexamplePermY_three : counterexamplePermY 3 = 2 := by decide

/-- Four distinct indoor users strictly inside $(0, 20) \times (0, 50) \times (0, 200)$ that are
symmetric across both $z = 100$ and $y = 25$ and refute global optimality of $z_{\mathrm{UAV}} =
0.5 z_b$. -/
def counterexampleUsersZ : Fin 4 → ℝ × ℝ × ℝ :=
  ![(1, 24, 1), (1, 26, 1), (1, 24, 199), (1, 26, 199)]
/-- Unfolding lemma for `counterexampleUsersZ`. -/
theorem counterexampleUsersZ_def :
    counterexampleUsersZ = ![(1, 24, 1), (1, 26, 1), (1, 24, 199), (1, 26, 199)] := by rfl

/-- All four users in `counterexampleUsersZ` have distinct 3D positions. -/
theorem counterexampleUsersZ_injective : Function.Injective counterexampleUsersZ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [counterexampleUsersZ] at hij ⊢

/-- All four users in `counterexampleUsersZ` lie in the strict building interior
$(0, 20) \times (0, 50) \times (0, 200)$. -/
theorem counterexampleUsersZ_mem_interior (i : Fin 4) :
    counterexampleUsersZ i ∈ Set.Ioo (0 : ℝ) 20 ×ˢ (Set.Ioo 0 50 ×ˢ Set.Ioo 0 200) := by
  simp only [Set.mem_prod, Set.mem_Ioo]
  fin_cases i <;> norm_num [counterexampleUsersZ]

/-- All four users in `counterexampleUsersZ` lie inside `buildingBox 20 50 200`. -/
theorem counterexampleUsersZ_mem_buildingBox (i : Fin 4) :
    counterexampleUsersZ i ∈ buildingBox 20 50 200 := by
  fin_cases i <;> norm_num [counterexampleUsersZ]

/-- `counterexampleUsersZ` is symmetric across $z = 0.5 \times 200 = 100$. -/
theorem isZSymmetricUsers_counterexampleUsersZ :
    IsZSymmetricUsers 200 counterexampleUsersZ counterexamplePermZ := by
  rw [isZSymmetricUsers_iff]
  intro i
  fin_cases i <;> norm_num [counterexampleUsersZ]

/-- `counterexampleUsersZ` is symmetric across $y = 0.5 \times 50 = 25$. -/
theorem isYSymmetricUsers_counterexampleUsersZ :
    IsYSymmetricUsers 50 counterexampleUsersZ counterexamplePermY := by
  rw [isYSymmetricUsers_iff]
  intro i
  fin_cases i <;> norm_num [counterexampleUsersZ]

/-- For `counterexampleUsersZ`, the outdoor placement `(-1, 25, 1)` yields strictly smaller total
ITU path loss than EVERY midplane placement `(x_UAV, y_UAV, 0.5 * 200)`. -/
theorem ituUavTotalPathLoss_counterexampleUsersZ_lt_mid (x_UAV y_UAV : ℝ) :
    ituUavTotalPathLoss counterexampleUsersZ (-1, 25, 1) <
      ituUavTotalPathLoss counterexampleUsersZ (x_UAV, y_UAV, 0.5 * 200) := by
  rw [ituUavTotalPathLoss_eq_uavTotalPathLoss, ituUavTotalPathLoss_eq_uavTotalPathLoss,
    uavTotalPathLoss_eq_sum_add_pathLossConstK, uavTotalPathLoss_eq_sum_add_pathLossConstK,
    add_lt_add_iff_right]
  have hz_sq : ∀ i : Fin 4, (0.5 * 200 - (counterexampleUsersZ i).2.2) ^ 2 = 99 ^ 2 := by
    intro i; fin_cases i <;> norm_num [counterexampleUsersZ]
  have hrhs := sum_itu_lower_bound_of_dist3D_ge (by norm_num : (0 : ℝ) < 99)
    counterexampleUsersZ (x_UAV, y_UAV, 0.5 * 200) fun i ↦ by
      rw [dist3D_def]; refine Real.le_sqrt_of_sq_le ?_
      have h1 : 0 ≤ (x_UAV - (counterexampleUsersZ i).1) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (y_UAV - (counterexampleUsersZ i).2.1) ^ 2 := sq_nonneg _
      linarith [hz_sq i]
  have hlhs : ∑ i : Fin 4,
      (ituW * Real.logb 10 (dist3D (-1, 25, 1) (counterexampleUsersZ i)) +
        ituG3 * (1 - cosIncidentAngle (-1, 25, 1) (counterexampleUsersZ i)) ^ 2) <
      80 * Real.logb 10 99 := by
    have hs5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hs39209_pos : (0 : ℝ) < Real.sqrt 39209 := Real.sqrt_pos.mpr (by norm_num)
    have hs39209_lt : Real.sqrt 39209 < 199 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hlog39209 : Real.logb 10 (Real.sqrt 39209) < Real.logb 10 199 :=
      Real.logb_lt_logb (by norm_num) hs39209_pos hs39209_lt
    have hpen2 : (1 - Real.sqrt 5 / Real.sqrt 39209) ^ 2 ≤ 1 := by
      have h := one_sub_cosIncidentAngle_sq_le_one (-1, 25, 1) (counterexampleUsersZ 2)
      simp only [counterexampleUsersZ, Matrix.cons_val, dist3D_def, distHoriz_def,
        cosIncidentAngle_def] at h
      convert h using 4 <;> norm_num
    have hpen3 : (1 - Real.sqrt 5 / Real.sqrt 39209) ^ 2 ≤ 1 := hpen2
    have hlogb_sqrt5 : Real.logb 10 (Real.sqrt 5) = (1 / 2 : ℝ) * Real.logb 10 5 := by
      simp only [Real.logb, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring
    have hlogb_ineq :
        20 * Real.logb 10 5 + 40 * Real.logb 10 199 + 30 < 80 * Real.logb 10 99 := by
      have hlog10 : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
      have hpow : Real.log ((5 : ℝ) ^ 2 * 199 ^ 4 * 10 ^ 3) < Real.log ((99 : ℝ) ^ 8) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hpow
      norm_num at hpow
      simp only [Real.logb]
      rw [show (30 : ℝ) = 30 * Real.log 10 / Real.log 10 by
        rw [mul_div_assoc, div_self (ne_of_gt hlog10), mul_one]]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, ← mul_div_assoc]
      exact div_lt_div_of_pos_right (by linarith) hlog10
    rw [Fin.sum_univ_four]
    simp only [counterexampleUsersZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [dist3D_def, distHoriz_def, cosIncidentAngle_def, ituW_def, ituG3_def]
    norm_num [div_self hs5_ne, hlogb_sqrt5]
    linarith
  exact lt_of_lt_of_le hlhs hrhs

/-- For any $v, B, N > 0$, total transmit power for `counterexampleUsersZ` at `(-1, 25, 1)` is
strictly smaller than at EVERY midplane placement `(x_UAV, y_UAV, 0.5 * 200)`. -/
theorem totalTransmitPower_counterexampleUsersZ_lt_mid {v B N : ℝ}
    (hv : 0 < v) (hB : 0 < B) (hN : 0 < N) (x_UAV y_UAV : ℝ) :
    totalTransmitPower v B 4 N (fun i ↦ ituUserPathLoss (-1, 25, 1) (counterexampleUsersZ i)) <
      totalTransmitPower v B 4 N
        (fun i ↦ ituUserPathLoss (x_UAV, y_UAV, 0.5 * 200) (counterexampleUsersZ i)) := by
  rw [totalTransmitPower_eq_const_mul_totalPathLoss, totalTransmitPower_eq_const_mul_totalPathLoss,
    ← ituUavTotalPathLoss_def, ← ituUavTotalPathLoss_def]
  have hpow : (1 : ℝ) < 2 ^ (v * (4 : ℝ) / B) := Real.one_lt_rpow (by norm_num) (by positivity)
  exact mul_lt_mul_of_pos_left (ituUavTotalPathLoss_counterexampleUsersZ_lt_mid x_UAV y_UAV)
    (mul_pos (sub_pos.mpr hpow) hN)

/-- Global disproof of Theorem 2 (`ICC.tex:203-205`): under all standing and local
hypotheses ($M = 4$ distinct indoor users in the strict interior of $[0, 20] \times [0, 50] \times
[0, 200]$, symmetric across both $z = 100$ and $y = 25$), the valid outdoor placement
`(-1, 25, 1)` strictly beats EVERY midplane placement `(x_UAV, y_UAV, 0.5 * 200)` in both total
path loss and total transmit power. -/
theorem disproof_theorem_two :
    ∃ (M : ℕ) (users : Fin M → ℝ × ℝ × ℝ) (σZ σY : Fin M ≃ Fin M) (uav : ℝ × ℝ × ℝ),
      M = 4 ∧
      (∀ i : Fin M, users i ∈ Set.Ioo (0 : ℝ) 20 ×ˢ (Set.Ioo 0 50 ×ˢ Set.Ioo 0 200)) ∧
      (∀ i : Fin M, users i ∈ buildingBox 20 50 200) ∧
      Function.Injective users ∧
      IsZSymmetricUsers 200 users σZ ∧
      IsYSymmetricUsers 50 users σY ∧
      uav.1 < 0 ∧
      uav.2.1 = 0.5 * 50 ∧
      0 < uav.2.2 ∧
      uav.2.2 < 200 ∧
      uav.2.2 ≠ 0.5 * 200 ∧
      (∀ x_UAV y_UAV : ℝ,
        ituUavTotalPathLoss users uav < ituUavTotalPathLoss users (x_UAV, y_UAV, 0.5 * 200)) ∧
      (∀ {v B N : ℝ}, 0 < v → 0 < B → 0 < N → ∀ x_UAV y_UAV : ℝ,
        totalTransmitPower v B M N (fun i ↦ ituUserPathLoss uav (users i)) <
          totalTransmitPower v B M N
            (fun i ↦ ituUserPathLoss (x_UAV, y_UAV, 0.5 * 200) (users i))) := by
  refine ⟨4, counterexampleUsersZ, counterexamplePermZ, counterexamplePermY, (-1, 25, 1),
    rfl, counterexampleUsersZ_mem_interior, counterexampleUsersZ_mem_buildingBox,
    counterexampleUsersZ_injective, isZSymmetricUsers_counterexampleUsersZ,
    isYSymmetricUsers_counterexampleUsersZ, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ituUavTotalPathLoss_counterexampleUsersZ_lt_mid, ?_⟩
  intro v B N hv hB hN x_UAV y_UAV
  exact totalTransmitPower_counterexampleUsersZ_lt_mid hv hB hN x_UAV y_UAV

/-! ### Section 2: Global Disproof of Theorem 3 (`ICC.tex:268-270`) & Stand-Off Witness -/

/-- Four distinct indoor users strictly inside $(0, 20) \times (0, 50) \times (0, 200)$ that are
symmetric across both $z = 100$ and $y = 25$ and refute global optimality of $y_{\mathrm{UAV}} =
0.5 y_b$. -/
def counterexampleUsersY : Fin 4 → ℝ × ℝ × ℝ :=
  ![(1, 1, 99), (1, 49, 99), (1, 1, 101), (1, 49, 101)]
/-- Unfolding lemma for `counterexampleUsersY`. -/
theorem counterexampleUsersY_def :
    counterexampleUsersY = ![(1, 1, 99), (1, 49, 99), (1, 1, 101), (1, 49, 101)] := by rfl

/-- All four users in `counterexampleUsersY` have distinct 3D positions. -/
theorem counterexampleUsersY_injective : Function.Injective counterexampleUsersY := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [counterexampleUsersY] at hij ⊢

/-- All four users in `counterexampleUsersY` lie in the strict building interior
$(0, 20) \times (0, 50) \times (0, 200)$. -/
theorem counterexampleUsersY_mem_interior (i : Fin 4) :
    counterexampleUsersY i ∈ Set.Ioo (0 : ℝ) 20 ×ˢ (Set.Ioo 0 50 ×ˢ Set.Ioo 0 200) := by
  simp only [Set.mem_prod, Set.mem_Ioo]
  fin_cases i <;> norm_num [counterexampleUsersY]

/-- All four users in `counterexampleUsersY` lie inside `buildingBox 20 50 200`. -/
theorem counterexampleUsersY_mem_buildingBox (i : Fin 4) :
    counterexampleUsersY i ∈ buildingBox 20 50 200 := by
  fin_cases i <;> norm_num [counterexampleUsersY]

/-- `counterexampleUsersY` is symmetric across $z = 0.5 \times 200 = 100$. -/
theorem isZSymmetricUsers_counterexampleUsersY :
    IsZSymmetricUsers 200 counterexampleUsersY counterexamplePermZ := by
  rw [isZSymmetricUsers_iff]
  intro i
  fin_cases i <;> norm_num [counterexampleUsersY]

/-- `counterexampleUsersY` is symmetric across $y = 0.5 \times 50 = 25$. -/
theorem isYSymmetricUsers_counterexampleUsersY :
    IsYSymmetricUsers 50 counterexampleUsersY counterexamplePermY := by
  rw [isYSymmetricUsers_iff]
  intro i
  fin_cases i <;> norm_num [counterexampleUsersY]

/-- For `counterexampleUsersY`, the outdoor placement `(-1, 1, 100)` yields strictly smaller total
ITU path loss than EVERY midplane placement `(x_UAV, 0.5 * 50, z_UAV)`. -/
theorem ituUavTotalPathLoss_counterexampleUsersY_lt_mid (x_UAV z_UAV : ℝ) :
    ituUavTotalPathLoss counterexampleUsersY (-1, 1, 100) <
      ituUavTotalPathLoss counterexampleUsersY (x_UAV, 0.5 * 50, z_UAV) := by
  rw [ituUavTotalPathLoss_eq_uavTotalPathLoss, ituUavTotalPathLoss_eq_uavTotalPathLoss,
    uavTotalPathLoss_eq_sum_add_pathLossConstK, uavTotalPathLoss_eq_sum_add_pathLossConstK,
    add_lt_add_iff_right]
  have hy_sq : ∀ i : Fin 4, (0.5 * 50 - (counterexampleUsersY i).2.1) ^ 2 = 24 ^ 2 := by
    intro i; fin_cases i <;> norm_num [counterexampleUsersY]
  have hrhs := sum_itu_lower_bound_of_dist3D_ge (by norm_num : (0 : ℝ) < 24)
    counterexampleUsersY (x_UAV, 0.5 * 50, z_UAV) fun i ↦ by
      rw [dist3D_def]; refine Real.le_sqrt_of_sq_le ?_
      have h1 : 0 ≤ (x_UAV - (counterexampleUsersY i).1) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ (z_UAV - (counterexampleUsersY i).2.2) ^ 2 := sq_nonneg _
      linarith [hy_sq i]
  have hlhs : ∑ i : Fin 4,
      (ituW * Real.logb 10 (dist3D (-1, 1, 100) (counterexampleUsersY i)) +
        ituG3 * (1 - cosIncidentAngle (-1, 1, 100) (counterexampleUsersY i)) ^ 2) <
      80 * Real.logb 10 24 := by
    have hsqrt4 : Real.sqrt 4 = 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hs5_lt : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hcos_gt0 : (4 / 5 : ℝ) < 2 / Real.sqrt 5 := by rw [lt_div_iff₀ hs5_pos]; linarith
    have hcos_le0 : 2 / Real.sqrt 5 ≤ 1 :=
      div_le_one_of_le₀ ((Real.le_sqrt' (by norm_num)).mpr (by norm_num)) (le_of_lt hs5_pos)
    have hpen_near : (1 - 2 / Real.sqrt 5) ^ 2 < 1 / 25 := by nlinarith
    have hs2309_pos : (0 : ℝ) < Real.sqrt 2309 := Real.sqrt_pos.mpr (by norm_num)
    have hs2309_lt : Real.sqrt 2309 < 49 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hs2308_gt : 48 < Real.sqrt 2308 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hlog2309 : Real.logb 10 (Real.sqrt 2309) < Real.logb 10 49 :=
      Real.logb_lt_logb (by norm_num) hs2309_pos hs2309_lt
    have hcos_gt1 : (48 / 49 : ℝ) < Real.sqrt 2308 / Real.sqrt 2309 := by
      rw [div_lt_div_iff₀ (by norm_num) hs2309_pos]; nlinarith
    have hcos_le1 : Real.sqrt 2308 / Real.sqrt 2309 ≤ 1 :=
      div_le_one_of_le₀ (Real.sqrt_le_sqrt (by norm_num)) (le_of_lt hs2309_pos)
    have hpen_far : (1 - Real.sqrt 2308 / Real.sqrt 2309) ^ 2 < 1 / 100 := by nlinarith
    have hlogb_sqrt5 : Real.logb 10 (Real.sqrt 5) = (1 / 2 : ℝ) * Real.logb 10 5 := by
      simp only [Real.logb, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring
    have hlogb_ineq :
        20 * Real.logb 10 5 + 40 * Real.logb 10 49 + 3 / 2 < 80 * Real.logb 10 24 := by
      have hlog10 : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
      have hpow : Real.log ((5 : ℝ) * 49 ^ 2 * 10) < Real.log ((24 : ℝ) ^ 4) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hpow
      norm_num at hpow
      simp only [Real.logb]
      rw [show (3 / 2 : ℝ) = (3 / 2) * Real.log 10 / Real.log 10 by
        rw [mul_div_assoc, div_self (ne_of_gt hlog10), mul_one]]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, ← mul_div_assoc]
      exact div_lt_div_of_pos_right (by linarith) hlog10
    rw [Fin.sum_univ_four]
    simp only [counterexampleUsersY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [dist3D_def, distHoriz_def, cosIncidentAngle_def, ituW_def, ituG3_def]
    norm_num [hsqrt4, hlogb_sqrt5]
    linarith
  exact lt_of_lt_of_le hlhs hrhs

/-- For any $v, B, N > 0$, total transmit power for `counterexampleUsersY` at `(-1, 1, 100)` is
strictly smaller than at EVERY midplane placement `(x_UAV, 0.5 * 50, z_UAV)`. -/
theorem totalTransmitPower_counterexampleUsersY_lt_mid {v B N : ℝ}
    (hv : 0 < v) (hB : 0 < B) (hN : 0 < N) (x_UAV z_UAV : ℝ) :
    totalTransmitPower v B 4 N (fun i ↦ ituUserPathLoss (-1, 1, 100) (counterexampleUsersY i)) <
      totalTransmitPower v B 4 N
        (fun i ↦ ituUserPathLoss (x_UAV, 0.5 * 50, z_UAV) (counterexampleUsersY i)) := by
  rw [totalTransmitPower_eq_const_mul_totalPathLoss, totalTransmitPower_eq_const_mul_totalPathLoss,
    ← ituUavTotalPathLoss_def, ← ituUavTotalPathLoss_def]
  have hpow : (1 : ℝ) < 2 ^ (v * (4 : ℝ) / B) := Real.one_lt_rpow (by norm_num) (by positivity)
  exact mul_lt_mul_of_pos_left (ituUavTotalPathLoss_counterexampleUsersY_lt_mid x_UAV z_UAV)
    (mul_pos (sub_pos.mpr hpow) hN)

/-- Global disproof of Theorem 3 (`ICC.tex:268-270`): under all standing and local
hypotheses ($M = 4$ distinct indoor users in the strict interior of $[0, 20] \times [0, 50] \times
[0, 200]$, symmetric across both $z = 100$ and $y = 25$), the valid outdoor placement
`(-1, 1, 100)` strictly beats EVERY midplane placement `(x_UAV, 0.5 * 50, z_UAV)` in both total
path loss and total transmit power. -/
theorem disproof_theorem_three :
    ∃ (M : ℕ) (users : Fin M → ℝ × ℝ × ℝ) (σZ σY : Fin M ≃ Fin M) (uav : ℝ × ℝ × ℝ),
      M = 4 ∧
      (∀ i : Fin M, users i ∈ Set.Ioo (0 : ℝ) 20 ×ˢ (Set.Ioo 0 50 ×ˢ Set.Ioo 0 200)) ∧
      (∀ i : Fin M, users i ∈ buildingBox 20 50 200) ∧
      Function.Injective users ∧
      IsZSymmetricUsers 200 users σZ ∧
      IsYSymmetricUsers 50 users σY ∧
      uav.1 < 0 ∧
      0 < uav.2.1 ∧
      uav.2.1 < 50 ∧
      uav.2.1 ≠ 0.5 * 50 ∧
      uav.2.2 = 0.5 * 200 ∧
      (∀ x_UAV z_UAV : ℝ,
        ituUavTotalPathLoss users uav < ituUavTotalPathLoss users (x_UAV, 0.5 * 50, z_UAV)) ∧
      (∀ {v B N : ℝ}, 0 < v → 0 < B → 0 < N → ∀ x_UAV z_UAV : ℝ,
        totalTransmitPower v B M N (fun i ↦ ituUserPathLoss uav (users i)) <
          totalTransmitPower v B M N
            (fun i ↦ ituUserPathLoss (x_UAV, 0.5 * 50, z_UAV) (users i))) := by
  refine ⟨4, counterexampleUsersY, counterexamplePermZ, counterexamplePermY, (-1, 1, 100),
    rfl, counterexampleUsersY_mem_interior, counterexampleUsersY_mem_buildingBox,
    counterexampleUsersY_injective, isZSymmetricUsers_counterexampleUsersY,
    isYSymmetricUsers_counterexampleUsersY, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ituUavTotalPathLoss_counterexampleUsersY_lt_mid, ?_⟩
  intro v B N hv hB hN x_UAV z_UAV
  exact totalTransmitPower_counterexampleUsersY_lt_mid hv hB hN x_UAV z_UAV

/-- Concrete non-vacuity witness for stand-off global optimality: on the exact same configuration
`counterexampleUsersZ`, placing the UAV at large horizontal stand-off $x_{\mathrm{UAV}} = -200 \le
-z_b$ makes $z_{\mathrm{UAV}} = 0.5 \times 200 = 100$ globally optimal over all $z \in [0, 200]$.
-/
theorem standOff_midZ_witness (y_UAV z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 200) :
    ituUavTotalPathLoss counterexampleUsersZ (-200, y_UAV, 0.5 * 200) ≤
      ituUavTotalPathLoss counterexampleUsersZ (-200, y_UAV, z) :=
  ituUavTotalPathLoss_midZ_le_of_x_le_neg_height 20 50 200 (-200) y_UAV z
    (by norm_num) counterexampleUsersZ_mem_buildingBox
    isZSymmetricUsers_counterexampleUsersZ (by norm_num) hz

/-! ### Section 3: Equation (13) and Algorithm 1 (`ICC.tex:278-314`) -/

/-- Partial derivative $\partial L_i / \partial x_{\mathrm{UAV}}$ of single-user path loss with
respect to $x_{\mathrm{UAV}}$. -/
noncomputable def userPathLossDerivX (w g3 : ℝ) (uav user : ℝ × ℝ × ℝ) : ℝ :=
  (w / Real.log 10) * (-(user.1 - uav.1) / dist3D uav user ^ 2) +
    2 * g3 * (1 - distHoriz uav user / dist3D uav user) *
      (((user.1 - uav.1) * dist3D uav user * (distHoriz uav user)⁻¹ / dist3D uav user ^ 2) -
        (distHoriz uav user * (user.1 - uav.1) * (dist3D uav user)⁻¹ / dist3D uav user ^ 2))
/-- Unfolding lemma for `userPathLossDerivX`. -/
theorem userPathLossDerivX_def (w g3 : ℝ) (uav user : ℝ × ℝ × ℝ) :
    userPathLossDerivX w g3 uav user =
      (w / Real.log 10) * (-(user.1 - uav.1) / dist3D uav user ^ 2) +
        2 * g3 * (1 - distHoriz uav user / dist3D uav user) *
          (((user.1 - uav.1) * dist3D uav user * (distHoriz uav user)⁻¹ / dist3D uav user ^ 2) -
            (distHoriz uav user * (user.1 - uav.1) * (dist3D uav user)⁻¹ /
              dist3D uav user ^ 2)) := by rfl

/-- Total partial derivative $\mathrm{d} L_{\mathrm{Total}} / \mathrm{d} x_{\mathrm{UAV}}$ across
all $M$ indoor users. -/
noncomputable def totalPathLossDerivX (w g3 : ℝ) {M : ℕ}
    (users : Fin M → ℝ × ℝ × ℝ) (uav : ℝ × ℝ × ℝ) : ℝ :=
  ∑ i : Fin M, userPathLossDerivX w g3 uav (users i)
/-- Unfolding lemma for `totalPathLossDerivX`. -/
theorem totalPathLossDerivX_def (w g3 : ℝ) {M : ℕ}
    (users : Fin M → ℝ × ℝ × ℝ) (uav : ℝ × ℝ × ℝ) :
    totalPathLossDerivX w g3 users uav =
      ∑ i : Fin M, userPathLossDerivX w g3 uav (users i) := by rfl

/-- Derivative of `distHoriz (x, uav.2.1, uav.2.2) user` with respect to $x$ at `uav.1`. -/
theorem hasDerivAt_distHoriz_x {uav user : ℝ × ℝ × ℝ} (hH : distHoriz uav user ≠ 0) :
    HasDerivAt (fun x ↦ distHoriz (x, uav.2.1, uav.2.2) user)
      ((uav.1 - user.1) / distHoriz uav user) uav.1 := by
  have hsq : (uav.1 - user.1) ^ 2 + (uav.2.1 - user.2.1) ^ 2 ≠ 0 := by
    rw [← sq_distHoriz]; exact pow_ne_zero 2 hH
  simp only [distHoriz_def]; exact hasDerivAt_sqrt_sq_add uav.1 user.1 _ hsq

/-- Derivative of `dist3D (x, uav.2.1, uav.2.2) user` with respect to $x$ at `uav.1`. -/
theorem hasDerivAt_dist3D_x {uav user : ℝ × ℝ × ℝ} (hd : dist3D uav user ≠ 0) :
    HasDerivAt (fun x ↦ dist3D (x, uav.2.1, uav.2.2) user)
      ((uav.1 - user.1) / dist3D uav user) uav.1 := by
  have hsq : (uav.1 - user.1) ^ 2 + ((uav.2.1 - user.2.1) ^ 2 + (uav.2.2 - user.2.2) ^ 2) ≠ 0 := by
    rw [← add_assoc, ← sq_dist3D]; exact pow_ne_zero 2 hd
  convert hasDerivAt_sqrt_sq_add uav.1 user.1 _ hsq using 1
  all_goals (try ext x); simp only [dist3D_def, add_assoc]

/-- Single-user path loss has derivative `userPathLossDerivX w g3 uav user` with respect to
$x_{\mathrm{UAV}}$ whenever `0 < distHoriz uav user`. -/
theorem hasDerivAt_userPathLoss_x (w f_Ghz g1 g2 g3 g4 d2D : ℝ)
    {uav user : ℝ × ℝ × ℝ} (hH : 0 < distHoriz uav user) :
    HasDerivAt (fun x ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (x, uav.2.1, uav.2.2) user d2D)
      (userPathLossDerivX w g3 uav user) uav.1 := by
  have hH_ne : distHoriz uav user ≠ 0 := ne_of_gt hH
  have hd_ne : dist3D uav user ≠ 0 := ne_of_gt (dist3D_pos_of_distHoriz_pos hH)
  have h := hasDerivAt_userPathLoss_of_coord w f_Ghz g1 g2 g3 g4 d2D uav.1
    ((uav.1 - user.1) / distHoriz uav user) ((uav.1 - user.1) / dist3D uav user)
    (fun x ↦ (x, uav.2.1, uav.2.2)) user (by simpa only [Prod.mk.eta] using hd_ne)
    (hasDerivAt_distHoriz_x hH_ne) (hasDerivAt_dist3D_x hd_ne)
  rw [userPathLossDerivX_def]; convert h using 1; simp only [Prod.mk.eta]; ring

/-- Total path loss has derivative `totalPathLossDerivX w g3 users uav` with respect to
$x_{\mathrm{UAV}}$ whenever `0 < distHoriz uav (users i)` for all $i$. -/
theorem hasDerivAt_uavTotalPathLoss_x (w f_Ghz g1 g2 g3 g4 : ℝ) {M : ℕ}
    (users : Fin M → ℝ × ℝ × ℝ) (d2D : Fin M → ℝ) {uav : ℝ × ℝ × ℝ}
    (hH : ∀ i : Fin M, 0 < distHoriz uav (users i)) :
    HasDerivAt (fun x ↦ uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x, uav.2.1, uav.2.2))
      (totalPathLossDerivX w g3 users uav) uav.1 := by
  simp only [uavTotalPathLoss_def, totalPathLoss_def, totalPathLossDerivX_def]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_userPathLoss_x w f_Ghz g1 g2 g3 g4 (d2D i) (hH i)

/-- Single gradient descent update step $x_{\mathrm{UAV}, n+1} = x_{\mathrm{UAV}, n} - a
\frac{\mathrm{d} L_{\mathrm{Total}}}{\mathrm{d} x_{\mathrm{UAV}, n}}$ (Equation (13)) along the
midplane line $(x_{\mathrm{UAV}}, 0.5 y_b, 0.5 z_b)$ with step size $a$. -/
noncomputable def gradDescentStep (w g3 y_b z_b a : ℝ) {M : ℕ}
    (users : Fin M → ℝ × ℝ × ℝ) (x_UAV : ℝ) : ℝ :=
  x_UAV - a * totalPathLossDerivX w g3 users (x_UAV, 0.5 * y_b, 0.5 * z_b)
/-- Unfolding lemma for `gradDescentStep`. -/
theorem gradDescentStep_def (w g3 y_b z_b a : ℝ) {M : ℕ}
    (users : Fin M → ℝ × ℝ × ℝ) (x_UAV : ℝ) :
    gradDescentStep w g3 y_b z_b a users x_UAV =
      x_UAV - a * totalPathLossDerivX w g3 users (x_UAV, 0.5 * y_b, 0.5 * z_b) := by rfl

/-- For nonzero step size $a \ne 0$, a horizontal coordinate $x_{\mathrm{UAV}}$ is a fixed point of
`gradDescentStep` if and only if the horizontal gradient vanishes at $(x_{\mathrm{UAV}}, 0.5 y_b,
0.5 z_b)$. -/
theorem gradDescentStep_eq_self_iff {w g3 y_b z_b a : ℝ} {M : ℕ}
    {users : Fin M → ℝ × ℝ × ℝ} {x_UAV : ℝ} (ha : a ≠ 0) :
    gradDescentStep w g3 y_b z_b a users x_UAV = x_UAV ↔
      totalPathLossDerivX w g3 users (x_UAV, 0.5 * y_b, 0.5 * z_b) = 0 := by
  rw [gradDescentStep_def, sub_eq_self, mul_eq_zero, or_iff_right ha]

/-- Iterative gradient descent algorithm (Algorithm 1) for finding the horizontal UAV coordinate
$x_{\mathrm{UAV}}$ with step size $a$, step tolerance $\epsilon$, and maximum iteration budget. -/
noncomputable def gradDescentAlgo (w g3 y_b z_b a eps : ℝ) {M : ℕ}
    (users : Fin M → ℝ × ℝ × ℝ) : ℕ → ℝ → ℝ
  | 0, x_UAV => x_UAV
  | n + 1, x_UAV =>
    let x_next := gradDescentStep w g3 y_b z_b a users x_UAV
    if |x_UAV - x_next| < eps then x_next else gradDescentAlgo w g3 y_b z_b a eps users n x_next
/-- Zero-iteration base case for `gradDescentAlgo`. -/
@[simp, grind =]
theorem gradDescentAlgo_zero (w g3 y_b z_b a eps : ℝ) {M : ℕ}
    (users : Fin M → ℝ × ℝ × ℝ) (x_UAV : ℝ) :
    gradDescentAlgo w g3 y_b z_b a eps users 0 x_UAV = x_UAV := by rfl
/-- Successor-iteration unfolding lemma for `gradDescentAlgo`. -/
theorem gradDescentAlgo_succ (w g3 y_b z_b a eps : ℝ) {M : ℕ}
    (users : Fin M → ℝ × ℝ × ℝ) (n : ℕ) (x_UAV : ℝ) :
    gradDescentAlgo w g3 y_b z_b a eps users (n + 1) x_UAV =
      let x_next := gradDescentStep w g3 y_b z_b a users x_UAV
      if |x_UAV - x_next| < eps then x_next
      else gradDescentAlgo w g3 y_b z_b a eps users n x_next := by rfl

/-- When $|x_{\mathrm{UAV}} - x_{\mathrm{next}}| < \epsilon$, `gradDescentAlgo` terminates
immediately and returns the updated point. -/
theorem gradDescentAlgo_stop_of_abs_sub_lt {w g3 y_b z_b a eps : ℝ} {M : ℕ}
    {users : Fin M → ℝ × ℝ × ℝ} {n : ℕ} {x_UAV : ℝ}
    (hstop : |x_UAV - gradDescentStep w g3 y_b z_b a users x_UAV| < eps) :
    gradDescentAlgo w g3 y_b z_b a eps users (n + 1) x_UAV =
      gradDescentStep w g3 y_b z_b a users x_UAV := by
  simp [gradDescentAlgo, hstop]

/-- At any stationary point where the horizontal derivative vanishes and the tolerance $\epsilon >
0$ is positive, `gradDescentAlgo` terminates in one step and returns $x_{\mathrm{UAV}}$. -/
theorem gradDescentAlgo_stationary {w g3 y_b z_b a eps : ℝ} {M : ℕ}
    {users : Fin M → ℝ × ℝ × ℝ} {x_UAV : ℝ} (heps : 0 < eps)
    (hstat : totalPathLossDerivX w g3 users (x_UAV, 0.5 * y_b, 0.5 * z_b) = 0) (n : ℕ) :
    gradDescentAlgo w g3 y_b z_b a eps users n x_UAV = x_UAV := by
  cases n with
  | zero => rfl
  | succ k =>
    have hstep : gradDescentStep w g3 y_b z_b a users x_UAV = x_UAV := by
      simp [gradDescentStep, hstat]
    simp [gradDescentAlgo, hstep, heps]

/-- When $|x_{\mathrm{UAV}} - x_{\mathrm{next}}| < \epsilon$ holds for $a > 0$, the horizontal
path-loss derivative at $(x_{\mathrm{UAV}}, 0.5 y_b, 0.5 z_b)$ is strictly bounded by $\epsilon /
a$. -/
theorem abs_totalPathLossDerivX_lt_of_abs_sub_gradDescentStep_lt
    {w g3 y_b z_b a eps : ℝ} {M : ℕ} {users : Fin M → ℝ × ℝ × ℝ} {x_UAV : ℝ}
    (ha : 0 < a) (hstop : |x_UAV - gradDescentStep w g3 y_b z_b a users x_UAV| < eps) :
    |totalPathLossDerivX w g3 users (x_UAV, 0.5 * y_b, 0.5 * z_b)| < eps / a := by
  rw [gradDescentStep_def, sub_sub_cancel, abs_mul, abs_of_pos ha, ← lt_div_iff₀' ha] at hstop
  exact hstop

/-! ### Section 4: Section V Table I Numerical Analysis Parameters (`ICC.tex:322-350`) -/

/-- The building heights $z_b \in \{200, 250, 300\}$ (in meters) listed in Table I. -/
def tableOneHeights : List ℝ := [200, 250, 300]
/-- Unfolding lemma for `tableOneHeights`. -/
theorem tableOneHeights_def : tableOneHeights = [200, 250, 300] := by rfl
/-- The horizontal building widths $x_b \in \{10, 20, 50\}$ (in meters) listed in Table I. -/
def tableOneHorizontalWidths : List ℝ := [10, 20, 50]
/-- Unfolding lemma for `tableOneHorizontalWidths`. -/
theorem tableOneHorizontalWidths_def : tableOneHorizontalWidths = [10, 20, 50] := by rfl
/-- The vertical building width $y_b = 50$ (in meters) listed in Table I. -/
def tableOneVerticalWidth : ℝ := 50
/-- Unfolding lemma for `tableOneVerticalWidth`. -/
theorem tableOneVerticalWidth_def : tableOneVerticalWidth = 50 := by rfl
/-- The height of each floor ($5$ meters) listed in Table I. -/
def tableOneFloorHeight : ℝ := 5
/-- Unfolding lemma for `tableOneFloorHeight`. -/
theorem tableOneFloorHeight_def : tableOneFloorHeight = 5 := by rfl
/-- The gradient descent step size $a = 0.01$ listed in Table I. -/
def tableOneStepSize : ℝ := 0.01
/-- Unfolding lemma for `tableOneStepSize`. -/
theorem tableOneStepSize_def : tableOneStepSize = 0.01 := by rfl
/-- The maximum number of gradient descent iterations $N_{\max} = 500$ listed in Table I. -/
def tableOneMaxIterations : ℕ := 500
/-- Unfolding lemma for `tableOneMaxIterations`. -/
theorem tableOneMaxIterations_def : tableOneMaxIterations = 500 := by rfl
/-- The carrier frequency $f_{\mathrm{GHz}} = 2$ (in GHz) listed in Table I. -/
def tableOneCarrierFreqGhz : ℝ := 2
/-- Unfolding lemma for `tableOneCarrierFreqGhz`. -/
theorem tableOneCarrierFreqGhz_def : tableOneCarrierFreqGhz = 2 := by rfl
/-- The number of indoor users per floor ($20$ users) listed in Table I. -/
def tableOneUsersPerFloor : ℕ := 20
/-- Unfolding lemma for `tableOneUsersPerFloor`. -/
theorem tableOneUsersPerFloor_def : tableOneUsersPerFloor = 20 := by rfl

end Papers.arxiv_1705_09770

end
