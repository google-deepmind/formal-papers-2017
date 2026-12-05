module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijin Pan, Cunhua Pan, Zhaohui Yang, Ming
   Chen, "Resource Allocation for D2D Communications Underlaying a NOMA-Based Cellular Network",
   arXiv:1710.05149 (v1), https://arxiv.org/abs/1710.05149. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_05149.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancy Counterexamples and Sharp Repairs for `arXiv:1710.05149v1`

Formal counterexamples on genuine `NomaD2dSystem` carriers and sharp repairs for the three
compiled typographical statement discrepancies in
`Final_2017_09_27_NOMA_D2D_Uderlay_RA_Onecolumn.tex` (`arXiv:1710.05149v1`), proved under standard
Lean axioms:

1. **Quadratic discriminant formula following Eq. `(30)` (line 320)**:
   `kktQuadratic_discriminant_eq`, `kktDiscriminantTrue_gt_sq`, `kktDiscriminantTrue_pos`, and
   `erratum_discriminant_counterexample` on `NomaD2dSystem.sampleSystem`.
2. **Auxiliary D2D power recovery formula `q^n_k = α^n_k x^n_k` (line 349, following Eq. `(34)`)**:
   `power_recovery_of_pos`, `power_recovery_binary`, and
   `erratum_power_recovery_counterexample` on `NomaD2dSystem.sampleSystem`.
3. **KKT assignment domain typo `α^* ∈ (0, Q^n_k)` in Eq. `(29)` (line 310)**:
   `largeBoundSystem`, `alpha_kkt_domain_disjoint`, and `erratum_alpha_domain_counterexample`.

## Main declarations

- `Papers.arxiv_1710_05149.kktQuadratic_discriminant_eq`
- `Papers.arxiv_1710_05149.kktDiscriminantTrue_gt_sq`
- `Papers.arxiv_1710_05149.kktDiscriminantTrue_pos`
- `Papers.arxiv_1710_05149.erratum_discriminant_counterexample`
- `Papers.arxiv_1710_05149.power_recovery_of_pos`
- `Papers.arxiv_1710_05149.power_recovery_binary`
- `Papers.arxiv_1710_05149.erratum_power_recovery_counterexample`
- `Papers.arxiv_1710_05149.largeBoundSystem`
- `Papers.arxiv_1710_05149.alpha_kkt_domain_disjoint`
- `Papers.arxiv_1710_05149.erratum_alpha_domain_counterexample`

## Source correspondence

Corresponds to `Final_2017_09_27_NOMA_D2D_Uderlay_RA_Onecolumn.tex` (`arXiv:1710.05149v1`):
- Line 320 and Eq. `(30)`: `kktQuadratic_discriminant_eq`,
  `kktDiscriminantTrue_gt_sq`, `kktDiscriminantTrue_pos`, `erratum_discriminant_counterexample`.
- Line 349 (following Eq. `(34)`): `power_recovery_of_pos`,
  `power_recovery_binary`, `erratum_power_recovery_counterexample`.
- Line 310 and Eq. `(29)`: `largeBoundSystem`, `alpha_kkt_domain_disjoint`,
  `erratum_alpha_domain_counterexample`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1710_05149

/-! ### 1. Quadratic Discriminant Discrepancy -/

/-- Exact discriminant expansion `b^2 - 4 a c` for the stationarity quadratic equation
`(d^n_k + 1) t^2 + (d^n_k + 2) e^n_k t + (e^n_k)^2 - d^n_k e^n_k / (λ_k ln 2) = 0`. -/
theorem kktQuadratic_discriminant_eq {N M K : ℕ} (sys : NomaD2dSystem N M K)
    (n : Fin N) (k : Fin K) (lam_k : ℝ) :
    ((sys.dCoeff n k + 2) * sys.eCoeff n k) ^ 2 -
      4 * (sys.dCoeff n k + 1) *
        ((sys.eCoeff n k) ^ 2 - sys.dCoeff n k * sys.eCoeff n k / (lam_k * Real.log 2)) =
      sys.kktDiscriminantTrue n k lam_k := by
  rw [NomaD2dSystem.kktDiscriminantTrue_def]
  ring

/-- Strictly positive D2D rate parameters `d^n_k > 0`, `e^n_k > 0`, and multiplier `λ_k > 0`
yield `Δ_true > (d^n_k e^n_k)^2`. -/
theorem kktDiscriminantTrue_gt_sq {N M K : ℕ} (sys : NomaD2dSystem N M K)
    (n : Fin N) (k : Fin K) (lam_k : ℝ)
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) (hlam : 0 < lam_k) :
    (sys.dCoeff n k * sys.eCoeff n k) ^ 2 < sys.kktDiscriminantTrue n k lam_k := by
  rw [NomaD2dSystem.kktDiscriminantTrue_def]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 0 < 4 * (sys.dCoeff n k) ^ 2 * sys.eCoeff n k / (lam_k * Real.log 2) := by
    positivity
  have h2 : 0 < 4 * sys.dCoeff n k * sys.eCoeff n k / (lam_k * Real.log 2) := by
    positivity
  linarith

/-- Strict positivity of the exact quadratic discriminant `Δ_true` when `d^n_k > 0`,
`e^n_k > 0`, and `λ_k > 0`. -/
theorem kktDiscriminantTrue_pos {N M K : ℕ} (sys : NomaD2dSystem N M K)
    (n : Fin N) (k : Fin K) (lam_k : ℝ)
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) (hlam : 0 < lam_k) :
    0 < sys.kktDiscriminantTrue n k lam_k := by
  have hsq : 0 ≤ (sys.dCoeff n k * sys.eCoeff n k) ^ 2 := sq_nonneg _
  linarith [kktDiscriminantTrue_gt_sq sys n k lam_k hd he hlam]

private lemma sampleSystem_cuGain_zero :
    NomaD2dSystem.sampleSystem.cuGain 0 0 = 1 := rfl

private lemma sampleSystem_cuGain_one :
    NomaD2dSystem.sampleSystem.cuGain 0 1 = 2 := rfl

private lemma sampleSystem_d2dToCuGain_zero :
    NomaD2dSystem.sampleSystem.d2dToCuGain 0 0 0 = 1 / 2 := rfl

private lemma sampleSystem_d2dToCuGain_one :
    NomaD2dSystem.sampleSystem.d2dToCuGain 0 0 1 = 1 / 4 := rfl

private lemma sampleSystem_d2dGain :
    NomaD2dSystem.sampleSystem.d2dGain 0 0 = 2 := rfl

private lemma sampleSystem_bsToD2dGain :
    NomaD2dSystem.sampleSystem.bsToD2dGain 0 0 = 1 / 2 := rfl

private lemma sampleSystem_noisePower :
    NomaD2dSystem.sampleSystem.noisePower = 1 / 4 := rfl

private lemma sampleSystem_minCuRate (n j : Fin 2) :
    NomaD2dSystem.sampleSystem.minCuRate n j = 1 := rfl

private lemma sampleSystem_maxBsPower :
    NomaD2dSystem.sampleSystem.maxBsPower = 4 := rfl

private lemma sampleSystem_maxD2dPower :
    NomaD2dSystem.sampleSystem.maxD2dPower = 2 := rfl

private lemma sampleSystem_gammaWeight_zero :
    NomaD2dSystem.sampleSystem.gammaWeight 0 0 = 1 := by
  rw [NomaD2dSystem.gammaWeight_def, sampleSystem_minCuRate]
  have hfilt : (Finset.univ.filter (fun l : Fin 2 ↦ l < (0 : Fin 2))) = ∅ := by decide
  rw [hfilt, Finset.sum_empty]
  norm_num

private lemma sampleSystem_gammaWeight_one :
    NomaD2dSystem.sampleSystem.gammaWeight 0 1 = 2 := by
  rw [NomaD2dSystem.gammaWeight_def, sampleSystem_minCuRate]
  have hfilt : (Finset.univ.filter (fun l : Fin 2 ↦ l < (1 : Fin 2))) = {0} := by decide
  rw [hfilt, Finset.sum_singleton, sampleSystem_minCuRate]
  norm_num

private lemma sampleSystem_xiCoeff_zero :
    NomaD2dSystem.sampleSystem.xiCoeff 0 0 0 = 1 / 2 := by
  rw [NomaD2dSystem.xiCoeff_def, sampleSystem_d2dToCuGain_zero, sampleSystem_cuGain_zero]
  norm_num

private lemma sampleSystem_xiCoeff_one :
    NomaD2dSystem.sampleSystem.xiCoeff 0 0 1 = 1 / 8 := by
  rw [NomaD2dSystem.xiCoeff_def, sampleSystem_d2dToCuGain_one, sampleSystem_cuGain_one]
  norm_num

private lemma sampleSystem_xi_sum :
    (∑ j : Fin 2, NomaD2dSystem.sampleSystem.gammaWeight 0 j *
      NomaD2dSystem.sampleSystem.xiCoeff 0 0 j) = 3 / 4 := by
  rw [Fin.sum_univ_two, sampleSystem_gammaWeight_zero, sampleSystem_gammaWeight_one,
    sampleSystem_xiCoeff_zero, sampleSystem_xiCoeff_one]
  norm_num

private lemma sampleSystem_delta_sum :
    (∑ j : Fin 2, NomaD2dSystem.sampleSystem.gammaWeight 0 j *
      NomaD2dSystem.sampleSystem.deltaCoeff 0 j) = 1 / 2 := by
  rw [Fin.sum_univ_two, sampleSystem_gammaWeight_zero, sampleSystem_gammaWeight_one,
    NomaD2dSystem.deltaCoeff_def, NomaD2dSystem.deltaCoeff_def, sampleSystem_noisePower,
    sampleSystem_cuGain_zero, sampleSystem_cuGain_one]
  norm_num

private lemma sampleSystem_dCoeff_zero_zero :
    NomaD2dSystem.sampleSystem.dCoeff 0 0 = 16 / 3 := by
  rw [NomaD2dSystem.dCoeff_def, sampleSystem_d2dGain, sampleSystem_bsToD2dGain,
    sampleSystem_xi_sum]
  norm_num

private lemma sampleSystem_eCoeff_zero_zero :
    NomaD2dSystem.sampleSystem.eCoeff 0 0 = 4 / 3 := by
  rw [NomaD2dSystem.eCoeff_def, sampleSystem_bsToD2dGain, sampleSystem_delta_sum,
    sampleSystem_noisePower, sampleSystem_xi_sum]
  norm_num

/-- Counterexample on `NomaD2dSystem.sampleSystem` (`n = 0`, `k = 0`, `λ_k = 1`) showing that the
printed discriminant `Δ_paper` differs from the true discriminant `Δ_true` of the stationarity
quadratic equation by `(1600 / 27) / Real.log 2 ≠ 0`. -/
theorem erratum_discriminant_counterexample :
    NomaD2dSystem.sampleSystem.kktDiscriminantPaper 0 0 1 ≠
      NomaD2dSystem.sampleSystem.kktDiscriminantTrue 0 0 1 := by
  rw [NomaD2dSystem.kktDiscriminantPaper_def, NomaD2dSystem.kktDiscriminantTrue_def]
  rw [sampleSystem_dCoeff_zero_zero, sampleSystem_eCoeff_zero_zero]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  intro h
  have hpos : 0 < (1600 / 27 : ℝ) / Real.log 2 := by positivity
  have hzero : (1600 / 27 : ℝ) / Real.log 2 = 0 := by
    have hring :
        ((16 / 3 * (4 / 3)) ^ 2 + 4 * (16 / 3) ^ 2 * (4 / 3) / (1 * Real.log 2) +
          4 * (16 / 3) * (4 / 3) / (1 * Real.log 2)) -
        ((4 / 3 * (16 / 3)) ^ 2 + 4 * (16 / 3) ^ 2 / (1 * Real.log 2) +
          4 / 3 * (16 / 3) / (1 * Real.log 2)) = (1600 / 27 : ℝ) / Real.log 2 := by
      ring
    linarith
  linarith

/-! ### 2. Auxiliary Power Recovery Discrepancy -/

/-- Sharp power recovery repair for active assignments (`0 < α`): under the perspective
substitution `x = α * q`, the physical D2D transmit power is `q = x / α`. -/
theorem power_recovery_of_pos {α q x : ℝ} (hα : 0 < α) (hx : x = α * q) :
    x / α = q := by
  rw [hx]
  exact mul_div_cancel_left₀ q hα.ne'

/-- At binary assignment vertices `α ∈ {0, 1}` satisfying `0 ≤ x ≤ α Q`, the product `α * x`
evaluates to `x` when `α = 1` and `0` when `α = 0`, matching the true transmit power only at
integer vertices and failing on fractional points of the perspective relaxation. -/
theorem power_recovery_binary {α x Q : ℝ} (hbin : α = 0 ∨ α = 1)
    (hx : 0 ≤ x ∧ x ≤ α * Q) :
    α * x = if α = 1 then x else 0 := by
  rcases hbin with rfl | rfl
  · have hx_zero : x = 0 := by linarith [hx.1, hx.2]
    simp [hx_zero]
  · simp

private lemma sampleSystem_maxD2dPowerBound_zero_zero :
    NomaD2dSystem.sampleSystem.maxD2dPowerBound 0 0 = 14 / 3 := by
  rw [NomaD2dSystem.maxD2dPowerBound_def]
  have hinterf : NomaD2dSystem.sampleSystem.hasD2dToCuInterf 0 0 := by
    rw [NomaD2dSystem.hasD2dToCuInterf_iff, sampleSystem_xi_sum]
    norm_num
  have hsic : ¬ (NomaD2dSystem.sampleSystem.SicBoundSet 0 0).Nonempty := by
    rw [NomaD2dSystem.sicBoundSet_def, Finset.not_nonempty_iff_eq_empty]
    ext r
    fin_cases r
    simp only [Fin.zero_eta, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    change ¬ NomaD2dSystem.sampleSystem.xiCoeff 0 0 0 <
      NomaD2dSystem.sampleSystem.xiCoeff 0 0 1
    rw [sampleSystem_xiCoeff_zero, sampleSystem_xiCoeff_one]
    norm_num
  have hcap : NomaD2dSystem.sampleSystem.bsPowerCapD2d 0 0 = 14 / 3 := by
    rw [NomaD2dSystem.bsPowerCapD2d_def, sampleSystem_maxBsPower, sampleSystem_delta_sum,
      sampleSystem_xi_sum]
    norm_num
  split_ifs
  rw [hcap]
  norm_num

/-- Counterexample on `NomaD2dSystem.sampleSystem` with feasible fractional relaxation point
`α 0 0 = 1 / 2`, `q 0 0 = 1`, and `x 0 0 = α 0 0 * q 0 0 = 1 / 2`: the point `(α, x)` is
feasible for the convex perspective problem, yet `α 0 0 * x 0 0 = 1 / 4 ≠ 1 = q 0 0`, whereas
`x 0 0 / α 0 0 = q 0 0`. -/
theorem erratum_power_recovery_counterexample :
    let α : Fin 2 → Fin 2 → ℝ := fun n k ↦ if n = 0 ∧ k = 0 then 1 / 2 else 0
    let q : Fin 2 → Fin 2 → ℝ := fun n k ↦ if n = 0 ∧ k = 0 then 1 else 0
    let x : Fin 2 → Fin 2 → ℝ := fun n k ↦ α n k * q n k
    NomaD2dSystem.sampleSystem.IsP3Feasible α x ∧
      α 0 0 * x 0 0 ≠ q 0 0 ∧
      x 0 0 / α 0 0 = q 0 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [NomaD2dSystem.isP3Feasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n k
      fin_cases n <;> fin_cases k <;> norm_num
    · intro n k
      fin_cases n <;> fin_cases k
      · change 0 ≤ (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then (1 / 2 : ℝ) else 0) *
            (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then (1 : ℝ) else 0) ∧
          (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then (1 / 2 : ℝ) else 0) *
            (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then (1 : ℝ) else 0) ≤
            (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then (1 / 2 : ℝ) else 0) *
              NomaD2dSystem.sampleSystem.maxD2dPowerBound 0 0
        rw [sampleSystem_maxD2dPowerBound_zero_zero]
        norm_num
      · simp
      · simp
      · simp
    · intro k
      rw [Fin.sum_univ_two, sampleSystem_maxD2dPower]
      fin_cases k <;> norm_num
    · intro n
      rw [Fin.sum_univ_two]
      fin_cases n <;> norm_num
  · norm_num
  · norm_num

/-! ### 3. KKT Assignment Domain Typo Discrepancy -/

/-- Concrete non-degenerate `1 × 1 × 1` NOMA-D2D underlay system witness (`N = 1`, `M = 1`,
`K = 1`) satisfying all standing positivity and monotonicity assumptions with per-subchannel D2D
power bound `Q^0_0 = 2 > 1`. -/
def largeBoundSystem : NomaD2dSystem 1 1 1 where
  cuGain := fun _ _ ↦ 1
  cuGain_pos := by intro _ _; norm_num
  cuGain_mono := by intro _ i j _; fin_cases i; fin_cases j; exact le_rfl
  d2dToCuGain := fun _ _ _ ↦ 1
  d2dToCuGain_nonneg := by intro _ _ _; norm_num
  d2dGain := fun _ _ ↦ 1
  d2dGain_pos := by intro _ _; norm_num
  bsToD2dGain := fun _ _ ↦ 1
  bsToD2dGain_nonneg := by intro _ _; norm_num
  noisePower := 1
  noisePower_pos := by norm_num
  minCuRate := fun _ _ ↦ 1
  minCuRate_pos := by intro _ _; norm_num
  maxBsPower := 3
  maxBsPower_pos := by norm_num
  maxD2dPower := 2
  maxD2dPower_pos := by norm_num

private lemma largeBoundSystem_maxD2dPowerBound_zero_zero :
    largeBoundSystem.maxD2dPowerBound 0 0 = 2 := by
  rw [NomaD2dSystem.maxD2dPowerBound_def]
  have hgw : largeBoundSystem.gammaWeight 0 0 = 1 := by
    rw [NomaD2dSystem.gammaWeight_def]
    have hfilt : (Finset.univ.filter (fun l : Fin 1 ↦ l < (0 : Fin 1))) = ∅ := by decide
    rw [hfilt, Finset.sum_empty]
    change (2 : ℝ) ^ (0 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) = 1
    norm_num
  have hxi : largeBoundSystem.xiCoeff 0 0 0 = 1 := by
    rw [NomaD2dSystem.xiCoeff_def]
    change (1 : ℝ) / 1 = 1
    norm_num
  have hdelta : largeBoundSystem.deltaCoeff 0 0 = 1 := by
    rw [NomaD2dSystem.deltaCoeff_def]
    change (1 : ℝ) / 1 = 1
    norm_num
  have hinterf : largeBoundSystem.hasD2dToCuInterf 0 0 := by
    rw [NomaD2dSystem.hasD2dToCuInterf_iff, Fin.sum_univ_one, hgw, hxi]
    norm_num
  have hsic : ¬ (largeBoundSystem.SicBoundSet 0 0).Nonempty := by
    rw [NomaD2dSystem.sicBoundSet_def, Finset.not_nonempty_iff_eq_empty]
    ext r
    exact Fin.elim0 r
  have hcap : largeBoundSystem.bsPowerCapD2d 0 0 = 2 := by
    rw [NomaD2dSystem.bsPowerCapD2d_def, Fin.sum_univ_one, Fin.sum_univ_one, hgw, hdelta, hxi]
    change ((3 : ℝ) - 1 * 1) / (1 * 1) = 2
    norm_num
  split_ifs
  rw [hcap]
  norm_num

/-- Sharp domain repair for the assignment KKT condition: replacing the open interval `(0, Q^n_k)`
by `(0, 1)` makes the interior branch `0 < α < 1` disjoint from the upper boundary `α = 1`. -/
theorem alpha_kkt_domain_disjoint (α : ℝ) :
    ¬ ((0 < α ∧ α < 1) ∧ α = 1) := by
  rintro ⟨⟨_, hlt⟩, rfl⟩
  linarith

/-- Counterexample on `largeBoundSystem` (`Q^0_0 = 2 > 1`) showing that at `α^* = 1`, both
`0 < α^* < largeBoundSystem.maxD2dPowerBound 0 0` and `α^* = 1` hold simultaneously, so the
interval `(0, Q^n_k)` in the piecewise KKT condition overlaps with `α^* = 1` and must be
`(0, 1)`. -/
theorem erratum_alpha_domain_counterexample :
    1 < largeBoundSystem.maxD2dPowerBound 0 0 ∧
      let αStar : ℝ := 1
      (0 < αStar ∧ αStar < largeBoundSystem.maxD2dPowerBound 0 0) ∧ αStar = 1 := by
  rw [largeBoundSystem_maxD2dPowerBound_zero_zero]
  dsimp only
  refine ⟨?_, ⟨?_, ?_⟩, rfl⟩ <;> norm_num

end Papers.arxiv_1710_05149
