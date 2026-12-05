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

public import Papers.arxiv_1706_09144.Model

import Mathlib.Topology.Algebra.Polynomial

/-!
# Equilibrium Points and Equilibrium Polynomials of the Leslie–Gower Eco-Epidemiological Model

Definitions, algebraic characterizations, full classification on the nonnegative orthant,
feasibility conditions, positive root existence via the intermediate value theorem, and concrete
rational witness equilibria for the three-species Leslie–Gower Holling type-III predator–prey model
with disease in the predator population (Shaikh, Das, and Ali, `arXiv:1706.09144`).

## Main declarations

* `Papers.arxiv_1706_09144.eqZero`, `Papers.arxiv_1706_09144.LeslieGowerParams.eqOne`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqTwo`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqThree`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqFour`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqFive`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqSix`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqCoexist`:
  the eight equilibrium families `E₀`–`E₆` and `E_*`, together with coordinate components
  `eqThreeY`, `eqThreeZ`, `eqFiveY`, `eqSixZ`, `eqCoexistY`, `eqCoexistZ` and `@[simp, grind =]`
  coordinate lemmas.
* `Papers.arxiv_1706_09144.LeslieGowerParams.polyP`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyQ`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyR`: the equilibrium polynomials `P(x)`, `Q(x)`,
  and `R(x)`
  determining the prey coordinate of `E_*`, `E₅`, and `E₆`.
* `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField_eqZero_eq`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField_eqOne_eq`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField_eqTwo_eq`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField_eqThree_eq`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField_eqFour_eq`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField_eqFive_eq_zero_iff`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField_eqSix_eq_zero_iff`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField_eqCoexist_eq_zero_iff`:
  exact equilibrium characterizations of `E₀`–`E₆` and `E_*`.
* `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField_eq_zero_classify`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField_eq_zero_iff_cases`:
  exhaustive classification of all zeros of `P.vectorField` in `nonnegOrthant`.
* `Papers.arxiv_1706_09144.LeslieGowerParams.eqThree_pos_of_cond`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.exists_pos_root_polyQ`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.exists_pos_root_polyR`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.exists_pos_root_polyP`:
  feasibility of `E₃` and positive-root existence for `Q`, `R`, and `P`.
* `Papers.arxiv_1706_09144.eqCoexist_paramGlobalWeighted`,
  `Papers.arxiv_1706_09144.eqCoexist_paramGlobalLaSalle`,
  `Papers.arxiv_1706_09144.exists_eqCoexist_paramPersistent`:
  exact coexistence equilibria for the analytical witness parameter sets.

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 3.3 (Equilibrium points, L198–235): `eqZero`–`eqCoexist`, `polyP`, `polyQ`, `polyR`,
  equilibrium equations, and root existence.
- Section 4.4 (Stability for `E₃`, L287–288): explicit formulas `eqThreeY`, `eqThreeZ`.
- Section 8 (Conclusions and comments, L786): existence conditions `eqThree_pos_of_cond` for `E₃`.

## Formalization notes

None.
-/

@[expose] public section

open Polynomial Set

namespace Papers.arxiv_1706_09144

private lemma fin3_eq_zero_iff {v : Fin 3 → ℝ} : v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2⟩ ↦ ?_⟩; ext i; fin_cases i <;> simpa

private lemma fin3_eq_vec_iff {s : Fin 3 → ℝ} {x y z : ℝ} :
    s = ![x, y, z] ↔ s 0 = x ∧ s 1 = y ∧ s 2 = z := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2⟩ ↦ ?_⟩; ext i; fin_cases i <;> simpa

private lemma vec_mem_nonnegOrthant {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ![x, y, z] ∈ nonnegOrthant := by
  rw [mem_nonnegOrthant_iff]; intro i; fin_cases i <;> simpa

private lemma vec_mem_posOrthant {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ![x, y, z] ∈ posOrthant := by
  rw [mem_posOrthant_iff]; intro i; fin_cases i <;> simpa

private lemma eq_div_of_mul_sub_div_eq_zero {a b c x : ℝ} (hc : c ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ 0) (h : a * x - c * x * x / b = 0) : x = a * b / c := by
  rw [eq_div_iff hc]; apply mul_left_cancel₀ hx
  have hmul : b * (a * x - c * x * x / b) = 0 := by rw [h, mul_zero]
  field_simp [hb] at hmul; linarith

private lemma quartic_exists_pos_val {A₄ : ℝ} (hA₄ : 0 < A₄) (A₃ A₂ A₁ A₀ : ℝ) :
    ∃ M > 0, 0 < A₄ * M ^ 4 + A₃ * M ^ 3 + A₂ * M ^ 2 + A₁ * M + A₀ := by
  let M : ℝ := 1 + (|A₃| + |A₂| + |A₁| + |A₀|) / A₄
  have hM_ge : 1 ≤ M := by
    have : 0 ≤ (|A₃| + |A₂| + |A₁| + |A₀|) / A₄ := by positivity
    linarith
  have hM_pos : 0 < M := by linarith
  have hdom : |A₃| + |A₂| + |A₁| + |A₀| < A₄ * M := by
    have hmul : A₄ * M = A₄ + (|A₃| + |A₂| + |A₁| + |A₀|) := by dsimp [M]; field_simp [hA₄.ne']
    linarith
  have hbound (c p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ M ^ 3) : -(|c| * M ^ 3) ≤ c * p := by
    have h1 : -(|c| * p) ≤ c * p := by nlinarith [neg_abs_le c]
    nlinarith [mul_le_mul_of_nonneg_left hp (abs_nonneg c)]
  have h3 := hbound A₃ (M ^ 3) (pow_nonneg hM_pos.le 3) le_rfl
  have h2 := hbound A₂ (M ^ 2) (sq_nonneg M) (by nlinarith [hM_ge, sq_nonneg M])
  have h1 := hbound A₁ M hM_pos.le (by nlinarith [hM_ge, sq_nonneg M])
  have h0 := hbound A₀ 1 zero_le_one (by nlinarith [hM_ge, sq_nonneg M])
  have hmain : 0 < M ^ 3 * (A₄ * M - (|A₃| + |A₂| + |A₁| + |A₀|)) :=
    mul_pos (pow_pos hM_pos 3) (sub_pos.mpr hdom)
  exact ⟨M, hM_pos, by linarith⟩

/-! ### 1. The Eight Equilibrium Points -/

/-- The trivial extinction equilibrium `E₀ = (0, 0, 0)`. -/
def eqZero : Fin 3 → ℝ := ![0, 0, 0]

/-- Definitional equality for `Papers.arxiv_1706_09144.eqZero`. -/
theorem eqZero_def : eqZero = ![0, 0, 0] := rfl

@[simp, grind =] theorem eqZero_apply_zero : eqZero 0 = 0 := rfl
@[simp, grind =] theorem eqZero_apply_one : eqZero 1 = 0 := rfl
@[simp, grind =] theorem eqZero_apply_two : eqZero 2 = 0 := rfl

/-- The trivial equilibrium `E₀` lies in `Papers.arxiv_1706_09144.nonnegOrthant`. -/
theorem eqZero_mem_nonnegOrthant : eqZero ∈ nonnegOrthant := by
  rw [eqZero_def]; exact vec_mem_nonnegOrthant le_rfl le_rfl le_rfl

namespace LeslieGowerParams

/-- The infected-predator-only axial equilibrium `E₁ = (0, 0, a₃ k₂ / c₃)`. -/
noncomputable def eqOne (P : LeslieGowerParams) : Fin 3 → ℝ := ![0, 0, P.a₃ * P.k₂ / P.c₃]

/-- Definitional equality for `LeslieGowerParams.eqOne`. -/
theorem eqOne_def (P : LeslieGowerParams) : P.eqOne = ![0, 0, P.a₃ * P.k₂ / P.c₃] := rfl

@[simp, grind =] theorem eqOne_apply_zero (P : LeslieGowerParams) : P.eqOne 0 = 0 := rfl
@[simp, grind =] theorem eqOne_apply_one (P : LeslieGowerParams) : P.eqOne 1 = 0 := rfl
@[simp, grind =]
theorem eqOne_apply_two (P : LeslieGowerParams) : P.eqOne 2 = P.a₃ * P.k₂ / P.c₃ := rfl

/-- The susceptible-predator-only axial equilibrium `E₂ = (0, a₂ k₂ / c₂, 0)`. -/
noncomputable def eqTwo (P : LeslieGowerParams) : Fin 3 → ℝ := ![0, P.a₂ * P.k₂ / P.c₂, 0]

/-- Definitional equality for `LeslieGowerParams.eqTwo`. -/
theorem eqTwo_def (P : LeslieGowerParams) : P.eqTwo = ![0, P.a₂ * P.k₂ / P.c₂, 0] := rfl

@[simp, grind =] theorem eqTwo_apply_zero (P : LeslieGowerParams) : P.eqTwo 0 = 0 := rfl
@[simp, grind =]
theorem eqTwo_apply_one (P : LeslieGowerParams) : P.eqTwo 1 = P.a₂ * P.k₂ / P.c₂ := rfl
@[simp, grind =] theorem eqTwo_apply_two (P : LeslieGowerParams) : P.eqTwo 2 = 0 := rfl

/-- Susceptible predator coordinate `y₃` of the prey-free equilibrium `E₃`. -/
noncomputable def eqThreeY (P : LeslieGowerParams) : ℝ :=
  (-P.a₃ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂) /
    (P.theta * (P.k₂ * P.theta + P.c₂ - P.c₃))

/-- Definitional equality for `LeslieGowerParams.eqThreeY`. -/
theorem eqThreeY_def (P : LeslieGowerParams) :
    P.eqThreeY = (-P.a₃ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂) /
      (P.theta * (P.k₂ * P.theta + P.c₂ - P.c₃)) := rfl

/-- Infected predator coordinate `z₃` of the prey-free equilibrium `E₃`. -/
noncomputable def eqThreeZ (P : LeslieGowerParams) : ℝ :=
  -((-P.a₂ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂) /
    (P.theta * (P.k₂ * P.theta + P.c₂ - P.c₃)))

/-- Definitional equality for `LeslieGowerParams.eqThreeZ`. -/
theorem eqThreeZ_def (P : LeslieGowerParams) :
    P.eqThreeZ = -((-P.a₂ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂) /
      (P.theta * (P.k₂ * P.theta + P.c₂ - P.c₃))) := rfl

/-- The prey-free predator coexistence equilibrium `E₃ = (0, y₃, z₃)`. -/
noncomputable def eqThree (P : LeslieGowerParams) : Fin 3 → ℝ := ![0, P.eqThreeY, P.eqThreeZ]

/-- Definitional equality for `LeslieGowerParams.eqThree`. -/
theorem eqThree_def (P : LeslieGowerParams) : P.eqThree = ![0, P.eqThreeY, P.eqThreeZ] := rfl

@[simp, grind =] theorem eqThree_apply_zero (P : LeslieGowerParams) : P.eqThree 0 = 0 := rfl
@[simp, grind =] theorem eqThree_apply_one (P : LeslieGowerParams) : P.eqThree 1 = P.eqThreeY := rfl
@[simp, grind =] theorem eqThree_apply_two (P : LeslieGowerParams) : P.eqThree 2 = P.eqThreeZ := rfl

/-- The prey-only axial equilibrium `E₄ = (a₁ / b₁, 0, 0)`. -/
noncomputable def eqFour (P : LeslieGowerParams) : Fin 3 → ℝ := ![P.a₁ / P.b₁, 0, 0]

/-- Definitional equality for `LeslieGowerParams.eqFour`. -/
theorem eqFour_def (P : LeslieGowerParams) : P.eqFour = ![P.a₁ / P.b₁, 0, 0] := rfl

@[simp, grind =] theorem eqFour_apply_zero (P : LeslieGowerParams) : P.eqFour 0 = P.a₁ / P.b₁ := rfl
@[simp, grind =] theorem eqFour_apply_one (P : LeslieGowerParams) : P.eqFour 1 = 0 := rfl
@[simp, grind =] theorem eqFour_apply_two (P : LeslieGowerParams) : P.eqFour 2 = 0 := rfl

/-- Susceptible predator coordinate `y₅(x₅)` of the disease-free planar equilibrium `E₅`. -/
noncomputable def eqFiveY (P : LeslieGowerParams) (x₅ : ℝ) : ℝ := P.a₂ * (x₅ + P.k₂) / P.c₂

/-- Definitional equality for `LeslieGowerParams.eqFiveY`. -/
theorem eqFiveY_def (P : LeslieGowerParams) (x₅ : ℝ) :
    P.eqFiveY x₅ = P.a₂ * (x₅ + P.k₂) / P.c₂ := rfl

/-- The disease-free planar equilibrium `E₅(x₅) = (x₅, y₅(x₅), 0)`. -/
noncomputable def eqFive (P : LeslieGowerParams) (x₅ : ℝ) : Fin 3 → ℝ := ![x₅, P.eqFiveY x₅, 0]

/-- Definitional equality for `LeslieGowerParams.eqFive`. -/
theorem eqFive_def (P : LeslieGowerParams) (x₅ : ℝ) : P.eqFive x₅ = ![x₅, P.eqFiveY x₅, 0] := rfl

@[simp, grind =]
theorem eqFive_apply_zero (P : LeslieGowerParams) (x₅ : ℝ) : P.eqFive x₅ 0 = x₅ := rfl
@[simp, grind =]
theorem eqFive_apply_one (P : LeslieGowerParams) (x₅ : ℝ) : P.eqFive x₅ 1 = P.eqFiveY x₅ := rfl
@[simp, grind =]
theorem eqFive_apply_two (P : LeslieGowerParams) (x₅ : ℝ) : P.eqFive x₅ 2 = 0 := rfl

/-- Infected predator coordinate `z₆(x₆)` of the susceptible-free planar equilibrium `E₆`. -/
noncomputable def eqSixZ (P : LeslieGowerParams) (x₆ : ℝ) : ℝ := P.a₃ * (x₆ + P.k₂) / P.c₃

/-- Definitional equality for `LeslieGowerParams.eqSixZ`. -/
theorem eqSixZ_def (P : LeslieGowerParams) (x₆ : ℝ) :
    P.eqSixZ x₆ = P.a₃ * (x₆ + P.k₂) / P.c₃ := rfl

/-- The susceptible-predator-free planar equilibrium `E₆(x₆) = (x₆, 0, z₆(x₆))`. -/
noncomputable def eqSix (P : LeslieGowerParams) (x₆ : ℝ) : Fin 3 → ℝ := ![x₆, 0, P.eqSixZ x₆]

/-- Definitional equality for `LeslieGowerParams.eqSix`. -/
theorem eqSix_def (P : LeslieGowerParams) (x₆ : ℝ) : P.eqSix x₆ = ![x₆, 0, P.eqSixZ x₆] := rfl

@[simp, grind =]
theorem eqSix_apply_zero (P : LeslieGowerParams) (x₆ : ℝ) : P.eqSix x₆ 0 = x₆ := rfl
@[simp, grind =]
theorem eqSix_apply_one (P : LeslieGowerParams) (x₆ : ℝ) : P.eqSix x₆ 1 = 0 := rfl
@[simp, grind =]
theorem eqSix_apply_two (P : LeslieGowerParams) (x₆ : ℝ) : P.eqSix x₆ 2 = P.eqSixZ x₆ := rfl

/-- Susceptible predator coordinate `y_*(x_*)` of the coexistence equilibrium `E_*`. -/
noncomputable def eqCoexistY (P : LeslieGowerParams) (x_ : ℝ) : ℝ :=
  (-P.a₃ * P.theta * x_ - P.a₃ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂) /
    (P.theta * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃))

/-- Definitional equality for `LeslieGowerParams.eqCoexistY`. -/
theorem eqCoexistY_def (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistY x_ =
      (-P.a₃ * P.theta * x_ - P.a₃ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂) /
        (P.theta * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃)) := rfl

/-- Infected predator coordinate `z_*(x_*)` of the coexistence equilibrium `E_*`. -/
noncomputable def eqCoexistZ (P : LeslieGowerParams) (x_ : ℝ) : ℝ :=
  -((-P.a₂ * P.theta * x_ - P.a₂ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂) /
    (P.theta * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃)))

/-- Definitional equality for `LeslieGowerParams.eqCoexistZ`. -/
theorem eqCoexistZ_def (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexistZ x_ =
      -((-P.a₂ * P.theta * x_ - P.a₂ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂) /
        (P.theta * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃))) := rfl

/-- The interior coexistence equilibrium family `E_*(x_*) = (x_*, y_*(x_*), z_*(x_*))`. -/
noncomputable def eqCoexist (P : LeslieGowerParams) (x_ : ℝ) : Fin 3 → ℝ :=
  ![x_, P.eqCoexistY x_, P.eqCoexistZ x_]

/-- Definitional equality for `LeslieGowerParams.eqCoexist`. -/
theorem eqCoexist_def (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexist x_ = ![x_, P.eqCoexistY x_, P.eqCoexistZ x_] := rfl

@[simp, grind =]
theorem eqCoexist_apply_zero (P : LeslieGowerParams) (x_ : ℝ) : P.eqCoexist x_ 0 = x_ := rfl
@[simp, grind =]
theorem eqCoexist_apply_one (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexist x_ 1 = P.eqCoexistY x_ := rfl
@[simp, grind =]
theorem eqCoexist_apply_two (P : LeslieGowerParams) (x_ : ℝ) :
    P.eqCoexist x_ 2 = P.eqCoexistZ x_ := rfl

/-- Evaluating `eqCoexistY` at `0` recovers `eqThreeY`. -/
theorem eqCoexistY_zero (P : LeslieGowerParams) : P.eqCoexistY 0 = P.eqThreeY := by
  simp [eqCoexistY_def, eqThreeY_def]

/-- Evaluating `eqCoexistZ` at `0` recovers `eqThreeZ`. -/
theorem eqCoexistZ_zero (P : LeslieGowerParams) : P.eqCoexistZ 0 = P.eqThreeZ := by
  simp [eqCoexistZ_def, eqThreeZ_def]

/-- Evaluating `eqCoexist` at `0` recovers `eqThree`. -/
theorem eqCoexist_zero (P : LeslieGowerParams) : P.eqCoexist 0 = P.eqThree := by
  rw [eqCoexist_def, eqThree_def, fin3_eq_vec_iff]; simp [eqCoexistY_zero, eqCoexistZ_zero]

/-! ### 2. Equilibrium Polynomials `P`, `Q`, and `R` -/

/-- Quartic polynomial `P(x)` whose positive roots give the prey component `x_*` of `E_*`. -/
noncomputable def polyP (P : LeslieGowerParams) : ℝ[X] :=
  C (P.b₁ * P.theta ^ 2) * X ^ 4 + C (P.b₁ * P.k₂ * P.theta ^ 2 - P.a₁ * P.theta ^ 2 +
    P.b₁ * P.c₂ * P.theta - P.b₁ * P.c₃ * P.theta) * X ^ 3 + C (-P.a₁ * P.k₂ * P.theta ^ 2 +
    P.a₂ * P.c₁ * P.theta * P.p + P.b₁ * P.k₁ * P.theta ^ 2 - P.a₁ * P.c₂ * P.theta +
    P.a₁ * P.c₃ * P.theta - P.a₃ * P.c₁ * P.theta) * X ^ 2 + C (P.a₂ * P.c₁ * P.k₂ * P.theta *
    P.p + P.b₁ * P.k₁ * P.k₂ * P.theta ^ 2 - P.a₁ * P.k₁ * P.theta ^ 2 -
    P.a₂ * P.c₁ * P.c₃ * P.p + P.a₃ * P.c₁ * P.c₂ * P.p - P.a₃ * P.c₁ * P.k₂ * P.theta +
    P.b₁ * P.c₂ * P.k₁ * P.theta - P.b₁ * P.c₃ * P.k₁ * P.theta + P.a₂ * P.c₁ * P.c₃ -
    P.a₃ * P.c₁ * P.c₂) * X + C (-P.a₁ * P.k₁ * P.k₂ * P.theta ^ 2 -
    P.a₁ * P.c₂ * P.k₁ * P.theta + P.a₁ * P.c₃ * P.k₁ * P.theta)

/-- Definitional equality for `LeslieGowerParams.polyP`. -/
theorem polyP_def (P : LeslieGowerParams) :
    P.polyP = C (P.b₁ * P.theta ^ 2) * X ^ 4 + C (P.b₁ * P.k₂ * P.theta ^ 2 -
      P.a₁ * P.theta ^ 2 + P.b₁ * P.c₂ * P.theta - P.b₁ * P.c₃ * P.theta) * X ^ 3 +
      C (-P.a₁ * P.k₂ * P.theta ^ 2 + P.a₂ * P.c₁ * P.theta * P.p + P.b₁ * P.k₁ * P.theta ^ 2 -
        P.a₁ * P.c₂ * P.theta + P.a₁ * P.c₃ * P.theta - P.a₃ * P.c₁ * P.theta) * X ^ 2 +
      C (P.a₂ * P.c₁ * P.k₂ * P.theta * P.p + P.b₁ * P.k₁ * P.k₂ * P.theta ^ 2 -
        P.a₁ * P.k₁ * P.theta ^ 2 - P.a₂ * P.c₁ * P.c₃ * P.p + P.a₃ * P.c₁ * P.c₂ * P.p -
        P.a₃ * P.c₁ * P.k₂ * P.theta + P.b₁ * P.c₂ * P.k₁ * P.theta -
        P.b₁ * P.c₃ * P.k₁ * P.theta + P.a₂ * P.c₁ * P.c₃ - P.a₃ * P.c₁ * P.c₂) * X +
      C (-P.a₁ * P.k₁ * P.k₂ * P.theta ^ 2 - P.a₁ * P.c₂ * P.k₁ * P.theta +
        P.a₁ * P.c₃ * P.k₁ * P.theta) := rfl

/-- Evaluation formula for `P.polyP.eval x` matching coefficients `A₄`–`A₀`. -/
theorem eval_polyP (P : LeslieGowerParams) (x : ℝ) :
    P.polyP.eval x = (P.b₁ * P.theta ^ 2) * x ^ 4 + (P.b₁ * P.k₂ * P.theta ^ 2 -
      P.a₁ * P.theta ^ 2 + P.b₁ * P.c₂ * P.theta - P.b₁ * P.c₃ * P.theta) * x ^ 3 +
      (-P.a₁ * P.k₂ * P.theta ^ 2 + P.a₂ * P.c₁ * P.theta * P.p + P.b₁ * P.k₁ * P.theta ^ 2 -
        P.a₁ * P.c₂ * P.theta + P.a₁ * P.c₃ * P.theta - P.a₃ * P.c₁ * P.theta) * x ^ 2 +
      (P.a₂ * P.c₁ * P.k₂ * P.theta * P.p + P.b₁ * P.k₁ * P.k₂ * P.theta ^ 2 -
        P.a₁ * P.k₁ * P.theta ^ 2 - P.a₂ * P.c₁ * P.c₃ * P.p + P.a₃ * P.c₁ * P.c₂ * P.p -
        P.a₃ * P.c₁ * P.k₂ * P.theta + P.b₁ * P.c₂ * P.k₁ * P.theta -
        P.b₁ * P.c₃ * P.k₁ * P.theta + P.a₂ * P.c₁ * P.c₃ - P.a₃ * P.c₁ * P.c₂) * x +
      (-P.a₁ * P.k₁ * P.k₂ * P.theta ^ 2 - P.a₁ * P.c₂ * P.k₁ * P.theta +
        P.a₁ * P.c₃ * P.k₁ * P.theta) := by
  rw [polyP_def]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]

/-- Factored form of `P.polyP.eval x` from clearing denominators in `f₁(x, y_*(x), z_*(x))`. -/
theorem eval_polyP_factored (P : LeslieGowerParams) (x : ℝ) :
    P.polyP.eval x =
      (P.b₁ * x - P.a₁) * (x ^ 2 + P.k₁) * P.theta * (P.theta * x + P.k₂ * P.theta + P.c₂ - P.c₃) +
      P.c₁ * x * ((P.a₂ * P.p * P.theta - P.a₃ * P.theta) * x +
        (P.a₂ * P.k₂ * P.theta * P.p - P.a₃ * P.k₂ * P.theta - P.a₂ * P.c₃ * P.p +
          P.a₃ * P.c₂ * P.p + P.a₂ * P.c₃ - P.a₃ * P.c₂)) := by
  rw [eval_polyP]; ring

/-- Cubic polynomial `Q(x)` whose positive roots give the prey component `x₅` of `E₅`. -/
noncomputable def polyQ (P : LeslieGowerParams) : ℝ[X] :=
  C (P.b₁ * P.c₂) * X ^ 3 + C (-P.a₁ * P.c₂ + P.a₂ * P.c₁) * X ^ 2 +
  C (P.a₂ * P.c₁ * P.k₂ + P.b₁ * P.c₂ * P.k₁) * X + C (-P.a₁ * P.c₂ * P.k₁)

/-- Definitional equality for `LeslieGowerParams.polyQ`. -/
theorem polyQ_def (P : LeslieGowerParams) :
    P.polyQ =
      C (P.b₁ * P.c₂) * X ^ 3 + C (-P.a₁ * P.c₂ + P.a₂ * P.c₁) * X ^ 2 +
      C (P.a₂ * P.c₁ * P.k₂ + P.b₁ * P.c₂ * P.k₁) * X + C (-P.a₁ * P.c₂ * P.k₁) := rfl

/-- Evaluation formula for `P.polyQ.eval x` matching coefficients `A₃`–`A₀`. -/
theorem eval_polyQ (P : LeslieGowerParams) (x : ℝ) :
    P.polyQ.eval x =
      (P.b₁ * P.c₂) * x ^ 3 + (-P.a₁ * P.c₂ + P.a₂ * P.c₁) * x ^ 2 +
      (P.a₂ * P.c₁ * P.k₂ + P.b₁ * P.c₂ * P.k₁) * x + (-P.a₁ * P.c₂ * P.k₁) := by
  rw [polyQ_def]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]

/-- Factored form of `P.polyQ.eval x`. -/
theorem eval_polyQ_factored (P : LeslieGowerParams) (x : ℝ) :
    P.polyQ.eval x =
      (P.b₁ * x - P.a₁) * (x ^ 2 + P.k₁) * P.c₂ + P.a₂ * P.c₁ * x * (x + P.k₂) := by
  rw [eval_polyQ]; ring

/-- Cubic polynomial `R(x)` whose positive roots give the prey component `x₆` of `E₆`. -/
noncomputable def polyR (P : LeslieGowerParams) : ℝ[X] :=
  C (P.b₁ * P.c₃) * X ^ 3 + C (-P.a₁ * P.c₃ + P.a₃ * P.c₁ * P.p) * X ^ 2 +
  C (P.a₃ * P.c₁ * P.k₂ * P.p + P.b₁ * P.c₃ * P.k₁) * X + C (-P.a₁ * P.c₃ * P.k₁)

/-- Definitional equality for `LeslieGowerParams.polyR`. -/
theorem polyR_def (P : LeslieGowerParams) :
    P.polyR =
      C (P.b₁ * P.c₃) * X ^ 3 + C (-P.a₁ * P.c₃ + P.a₃ * P.c₁ * P.p) * X ^ 2 +
      C (P.a₃ * P.c₁ * P.k₂ * P.p + P.b₁ * P.c₃ * P.k₁) * X + C (-P.a₁ * P.c₃ * P.k₁) := rfl

/-- Evaluation formula for `P.polyR.eval x` matching coefficients `A₃`–`A₀`. -/
theorem eval_polyR (P : LeslieGowerParams) (x : ℝ) :
    P.polyR.eval x =
      (P.b₁ * P.c₃) * x ^ 3 + (-P.a₁ * P.c₃ + P.a₃ * P.c₁ * P.p) * x ^ 2 +
      (P.a₃ * P.c₁ * P.k₂ * P.p + P.b₁ * P.c₃ * P.k₁) * x + (-P.a₁ * P.c₃ * P.k₁) := by
  rw [polyR_def]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]

/-- Factored form of `P.polyR.eval x`. -/
theorem eval_polyR_factored (P : LeslieGowerParams) (x : ℝ) :
    P.polyR.eval x =
      (P.b₁ * x - P.a₁) * (x ^ 2 + P.k₁) * P.c₃ + P.a₃ * P.p * P.c₁ * x * (x + P.k₂) := by
  rw [eval_polyR]; ring

/-! ### 3. Exact Equilibrium Characterizations and Full Classification -/

/-- The origin `E₀ = (0, 0, 0)` is an equilibrium of `P.vectorField` for every parameter record. -/
theorem vectorField_eqZero_eq (P : LeslieGowerParams) : P.vectorField eqZero = 0 := by
  rw [fin3_eq_zero_iff]; simp

/-- The axial point `E₁` is an equilibrium whenever `P.c₃ ≠ 0` and `P.k₂ ≠ 0`. -/
theorem vectorField_eqOne_eq (P : LeslieGowerParams) (hc₃ : P.c₃ ≠ 0) (hk₂ : P.k₂ ≠ 0) :
    P.vectorField P.eqOne = 0 := by
  rw [fin3_eq_zero_iff]; refine ⟨by simp, by simp, ?_⟩
  simp only [vectorField_apply_two, eqOne_apply_zero, eqOne_apply_one, eqOne_apply_two]
  field_simp [hc₃, hk₂]; ring

/-- The axial point `E₂` is an equilibrium whenever `P.c₂ ≠ 0` and `P.k₂ ≠ 0`. -/
theorem vectorField_eqTwo_eq (P : LeslieGowerParams) (hc₂ : P.c₂ ≠ 0) (hk₂ : P.k₂ ≠ 0) :
    P.vectorField P.eqTwo = 0 := by
  rw [fin3_eq_zero_iff]; refine ⟨by simp, ?_, by simp⟩
  simp only [vectorField_apply_one, eqTwo_apply_zero, eqTwo_apply_one, eqTwo_apply_two]
  field_simp [hc₂, hk₂]; ring

private lemma vectorField_coexist_predator_eq_zero (P : LeslieGowerParams) {x : ℝ}
    (hθ : P.theta ≠ 0) (hk₂x : P.k₂ + x ≠ 0)
    (hden : P.theta * x + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0) :
    P.vectorField (P.eqCoexist x) 1 = 0 ∧ P.vectorField (P.eqCoexist x) 2 = 0 := by
  have hθd : P.theta * (P.theta * x + P.k₂ * P.theta + P.c₂ - P.c₃) ≠ 0 := mul_ne_zero hθ hden
  set D := P.theta * (P.theta * x + P.k₂ * P.theta + P.c₂ - P.c₃)
  set Ny := -P.a₃ * P.theta * x - P.a₃ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂
  set Nz := -P.a₂ * P.theta * x - P.a₂ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂
  have hmul : D ^ 2 * (P.k₂ + x) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hθd) hk₂x
  constructor
  · apply mul_right_cancel₀ hmul
    simp only [zero_mul, vectorField_apply_one, eqCoexist_apply_zero, eqCoexist_apply_one,
      eqCoexist_apply_two, eqCoexistY_def, eqCoexistZ_def]
    have h1 : (P.a₂ * (Ny / D) - P.c₂ * (Ny / D) * (Ny / D + -(Nz / D)) / (P.k₂ + x) -
        P.theta * (Ny / D) * -(Nz / D)) * (D ^ 2 * (P.k₂ + x)) = P.a₂ * (Ny / D * D) *
        (D * (P.k₂ + x)) - P.c₂ * (Ny / D * D) * (Ny / D * D - Nz / D * D) *
        ((P.k₂ + x) / (P.k₂ + x)) + P.theta * (Ny / D * D) * (Nz / D * D) * (P.k₂ + x) := by ring
    rw [h1, div_mul_cancel₀ _ hθd, div_mul_cancel₀ _ hθd, div_self hk₂x, mul_one]
    dsimp [D, Ny, Nz]; ring
  · apply mul_right_cancel₀ hmul
    simp only [zero_mul, vectorField_apply_two, eqCoexist_apply_zero, eqCoexist_apply_one,
      eqCoexist_apply_two, eqCoexistY_def, eqCoexistZ_def]
    have h2 : (P.theta * (Ny / D) * -(Nz / D) + P.a₃ * -(Nz / D) - P.c₃ * -(Nz / D) *
        (Ny / D + -(Nz / D)) / (P.k₂ + x)) * (D ^ 2 * (P.k₂ + x)) = -P.theta * (Ny / D * D) *
        (Nz / D * D) * (P.k₂ + x) - P.a₃ * (Nz / D * D) * (D * (P.k₂ + x)) + P.c₃ * (Nz / D * D) *
        (Ny / D * D - Nz / D * D) * ((P.k₂ + x) / (P.k₂ + x)) := by ring
    rw [h2, div_mul_cancel₀ _ hθd, div_mul_cancel₀ _ hθd, div_self hk₂x, mul_one]
    dsimp [D, Ny, Nz]; ring

/-- The prey-free planar point `E₃` is an equilibrium whenever `P.theta ≠ 0`, `P.k₂ ≠ 0`, and
`P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0`. -/
theorem vectorField_eqThree_eq (P : LeslieGowerParams) (hθ : P.theta ≠ 0) (hk₂ : P.k₂ ≠ 0)
    (hden : P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0) :
    P.vectorField P.eqThree = 0 := by
  rw [← eqCoexist_zero, fin3_eq_zero_iff]
  have hpred := vectorField_coexist_predator_eq_zero P (x := 0) hθ (by simpa using hk₂)
    (by simpa using hden)
  exact ⟨by simp, hpred.1, hpred.2⟩

/-- The prey-only axial point `E₄` is an equilibrium whenever `P.b₁ ≠ 0`. -/
theorem vectorField_eqFour_eq (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) :
    P.vectorField P.eqFour = 0 := by
  rw [fin3_eq_zero_iff]; refine ⟨?_, by simp, by simp⟩
  simp only [vectorField_apply_zero, eqFour_apply_zero, eqFour_apply_one, eqFour_apply_two]
  field_simp [hb₁]; ring

/-- For `0 < P.c₂`, `0 < P.k₁`, `-P.k₂ < x₅`, and `x₅ ≠ 0`, the disease-free planar point
`P.eqFive x₅` is an equilibrium if and only if `P.polyQ.eval x₅ = 0`. -/
theorem vectorField_eqFive_eq_zero_iff (P : LeslieGowerParams) {x₅ : ℝ}
    (hc₂ : 0 < P.c₂) (hk₁ : 0 < P.k₁) (hx₅_strip : -P.k₂ < x₅) (hx₅_ne : x₅ ≠ 0) :
    P.vectorField (P.eqFive x₅) = 0 ↔ P.polyQ.eval x₅ = 0 := by
  have hk₂x : P.k₂ + x₅ ≠ 0 := by linarith
  have hden₁ : P.k₁ + x₅ ^ 2 ≠ 0 := (P.k₁_add_sq_pos hk₁ x₅).ne'
  have h1 : P.vectorField (P.eqFive x₅) 1 = 0 := by
    simp only [vectorField_apply_one, eqFive_apply_zero, eqFive_apply_one, eqFive_apply_two,
      eqFiveY_def]
    field_simp [hc₂.ne', hk₂x]; ring
  rw [fin3_eq_zero_iff, and_iff_left ⟨h1, by simp⟩]
  have hrel : P.vectorField (P.eqFive x₅) 0 =
      -(x₅ * P.polyQ.eval x₅) / (P.c₂ * (P.k₁ + x₅ ^ 2)) := by
    simp only [vectorField_apply_zero, eqFive_apply_zero, eqFive_apply_one, eqFive_apply_two,
      eqFiveY_def]
    rw [eval_polyQ_factored]; field_simp [hc₂.ne', hden₁]; ring
  rw [hrel, div_eq_zero_iff, neg_eq_zero, mul_eq_zero]; simp [hx₅_ne, mul_ne_zero hc₂.ne' hden₁]

/-- For `0 < P.c₃`, `0 < P.k₁`, `-P.k₂ < x₆`, and `x₆ ≠ 0`, the susceptible-predator-free planar
point `P.eqSix x₆` is an equilibrium if and only if `P.polyR.eval x₆ = 0`. -/
theorem vectorField_eqSix_eq_zero_iff (P : LeslieGowerParams) {x₆ : ℝ}
    (hc₃ : 0 < P.c₃) (hk₁ : 0 < P.k₁) (hx₆_strip : -P.k₂ < x₆) (hx₆_ne : x₆ ≠ 0) :
    P.vectorField (P.eqSix x₆) = 0 ↔ P.polyR.eval x₆ = 0 := by
  have hk₂x : P.k₂ + x₆ ≠ 0 := by linarith
  have hden₁ : P.k₁ + x₆ ^ 2 ≠ 0 := (P.k₁_add_sq_pos hk₁ x₆).ne'
  have h2 : P.vectorField (P.eqSix x₆) 2 = 0 := by
    simp only [vectorField_apply_two, eqSix_apply_zero, eqSix_apply_one, eqSix_apply_two,
      eqSixZ_def]
    field_simp [hc₃.ne', hk₂x]; ring
  have h1 : P.vectorField (P.eqSix x₆) 1 = 0 := by simp
  rw [fin3_eq_zero_iff, and_iff_left ⟨h1, h2⟩]
  have hrel : P.vectorField (P.eqSix x₆) 0 =
      -(x₆ * P.polyR.eval x₆) / (P.c₃ * (P.k₁ + x₆ ^ 2)) := by
    simp only [vectorField_apply_zero, eqSix_apply_zero, eqSix_apply_one, eqSix_apply_two,
      eqSixZ_def]
    rw [eval_polyR_factored]; field_simp [hc₃.ne', hden₁]; ring
  rw [hrel, div_eq_zero_iff, neg_eq_zero, mul_eq_zero]; simp [hx₆_ne, mul_ne_zero hc₃.ne' hden₁]

/-- For `0 < P.theta`, `0 < P.k₁`, `-P.k₂ < x_`, `P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0`,
and `x_ ≠ 0`, the coexistence point `P.eqCoexist x_` is an equilibrium if and only if
`P.polyP.eval x_ = 0`. -/
theorem vectorField_eqCoexist_eq_zero_iff (P : LeslieGowerParams) {x_ : ℝ}
    (hθ : 0 < P.theta) (hk₁ : 0 < P.k₁) (hx_strip : -P.k₂ < x_)
    (hden : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0) (hx_ne : x_ ≠ 0) :
    P.vectorField (P.eqCoexist x_) = 0 ↔ P.polyP.eval x_ = 0 := by
  have hk₂x : P.k₂ + x_ ≠ 0 := by linarith
  have hden₁ : P.k₁ + x_ ^ 2 ≠ 0 := (P.k₁_add_sq_pos hk₁ x_).ne'
  rw [fin3_eq_zero_iff, and_iff_left (vectorField_coexist_predator_eq_zero P hθ.ne' hk₂x hden)]
  have hθd : P.theta * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃) ≠ 0 :=
    mul_ne_zero hθ.ne' hden
  have hD_ne : P.theta * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃) * (P.k₁ + x_ ^ 2) ≠ 0 :=
    mul_ne_zero hθd hden₁
  have hmul : P.vectorField (P.eqCoexist x_) 0 *
      (P.theta * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃) * (P.k₁ + x_ ^ 2)) =
      -(x_ * P.polyP.eval x_) := by
    simp only [vectorField_apply_zero, eqCoexist_apply_zero, eqCoexist_apply_one,
      eqCoexist_apply_two, eqCoexistY_def, eqCoexistZ_def]
    rw [eval_polyP_factored]
    set D := P.theta * (P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃)
    set Ny := -P.a₃ * P.theta * x_ - P.a₃ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂
    set Nz := -P.a₂ * P.theta * x_ - P.a₂ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂
    have h1 : (P.a₁ * x_ - P.b₁ * x_ ^ 2 - P.c₁ * x_ ^ 2 * (Ny / D) / (P.k₁ + x_ ^ 2) -
        P.p * P.c₁ * x_ ^ 2 * (-(Nz / D)) / (P.k₁ + x_ ^ 2)) * (D * (P.k₁ + x_ ^ 2)) =
        (P.a₁ * x_ - P.b₁ * x_ ^ 2) * (D * (P.k₁ + x_ ^ 2)) -
          P.c₁ * x_ ^ 2 * (Ny / D * D) * ((P.k₁ + x_ ^ 2) / (P.k₁ + x_ ^ 2)) +
          P.p * P.c₁ * x_ ^ 2 * (Nz / D * D) * ((P.k₁ + x_ ^ 2) / (P.k₁ + x_ ^ 2)) := by ring
    rw [h1, div_mul_cancel₀ _ hθd, div_mul_cancel₀ _ hθd, div_self hden₁, mul_one, mul_one]
    dsimp [D, Ny, Nz]; ring
  rw [← mul_eq_zero_iff_right hD_ne, hmul, neg_eq_zero, mul_eq_zero]; simp [hx_ne]

private lemma predator_subsystem_linear {P : LeslieGowerParams} {s : Fin 3 → ℝ}
    (hk₂x : P.k₂ + s 0 ≠ 0) (hy : s 1 ≠ 0) (hz : s 2 ≠ 0)
    (hf1 : P.vectorField s 1 = 0) (hf2 : P.vectorField s 2 = 0) :
    P.c₂ * s 1 + (P.c₂ + P.theta * (P.k₂ + s 0)) * s 2 = P.a₂ * (P.k₂ + s 0) ∧
      (P.c₃ - P.theta * (P.k₂ + s 0)) * s 1 + P.c₃ * s 2 = P.a₃ * (P.k₂ + s 0) := by
  simp only [vectorField_apply_one, vectorField_apply_two] at hf1 hf2
  have eq1 : P.a₂ - P.c₂ * (s 1 + s 2) / (P.k₂ + s 0) - P.theta * s 2 = 0 := by
    apply mul_left_cancel₀ hy; linear_combination (norm := ring) hf1
  have eq2 : P.theta * s 1 + P.a₃ - P.c₃ * (s 1 + s 2) / (P.k₂ + s 0) = 0 := by
    apply mul_left_cancel₀ hz; linear_combination (norm := ring) hf2
  constructor
  · have h1 := congrArg (· * (P.k₂ + s 0)) eq1; field_simp [hk₂x] at h1; linarith
  · have h2 := congrArg (· * (P.k₂ + s 0)) eq2; field_simp [hk₂x] at h2; linarith

private lemma predator_subsystem_solve {P : LeslieGowerParams} {s : Fin 3 → ℝ}
    (hk₂x : P.k₂ + s 0 ≠ 0) (hy : s 1 ≠ 0) (hz : s 2 ≠ 0)
    (hf1 : P.vectorField s 1 = 0) (hf2 : P.vectorField s 2 = 0) :
    (P.k₂ + s 0) * (P.a₂ - P.a₃) =
        (P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃) * (s 1 + s 2) ∧
      (P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ = 0 → P.a₂ = P.a₃) ∧
      (P.theta ≠ 0 → P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 →
        s 1 = P.eqCoexistY (s 0) ∧ s 2 = P.eqCoexistZ (s 0)) := by
  obtain ⟨e1, e2⟩ := predator_subsystem_linear hk₂x hy hz hf1 hf2
  have hdiff : (P.k₂ + s 0) * (P.a₂ - P.a₃) =
      (P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃) * (s 1 + s 2) := by linear_combination e2 - e1
  refine ⟨hdiff, fun hdet ↦ ?_, fun hθ hdet ↦ ?_⟩
  · have hzero : (P.k₂ + s 0) * (P.a₂ - P.a₃) = 0 := by rw [hdiff, hdet, zero_mul]
    exact (mul_eq_zero.mp hzero).elim (False.elim ∘ hk₂x) sub_eq_zero.mp
  · have hθd : P.theta * (P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃) ≠ 0 := mul_ne_zero hθ hdet
    constructor
    · rw [eqCoexistY_def, eq_div_iff hθd]; apply mul_left_cancel₀ hk₂x
      linear_combination P.c₃ * e1 - (P.c₂ + P.theta * (P.k₂ + s 0)) * e2
    · rw [eqCoexistZ_def, ← neg_div, eq_div_iff hθd]; apply mul_left_cancel₀ hk₂x
      linear_combination -(P.c₃ - P.theta * (P.k₂ + s 0)) * e1 + P.c₂ * e2

/-- Exhaustive classification of all equilibrium points of `P.vectorField` in `nonnegOrthant`
under `P.IsPositive`. -/
theorem vectorField_eq_zero_classify (P : LeslieGowerParams) (hP : P.IsPositive)
    {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) (hvf : P.vectorField s = 0) :
    s = eqZero ∨ s = P.eqOne ∨ s = P.eqTwo ∨
      (s 0 = 0 ∧ 0 < s 1 ∧ 0 < s 2 ∧
        (P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 → s = P.eqThree) ∧
        (P.k₂ * P.theta + P.c₂ - P.c₃ = 0 → P.a₂ = P.a₃)) ∨
      s = P.eqFour ∨
      (0 < s 0 ∧ s = P.eqFive (s 0) ∧ P.polyQ.eval (s 0) = 0) ∨
      (0 < s 0 ∧ s = P.eqSix (s 0) ∧ P.polyR.eval (s 0) = 0) ∨
      (0 < s 0 ∧ 0 < s 1 ∧ 0 < s 2 ∧
        (P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 →
          s = P.eqCoexist (s 0) ∧ P.polyP.eval (s 0) = 0) ∧
        (P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ = 0 → P.a₂ = P.a₃)) := by
  have hk₂x : P.k₂ + s 0 ≠ 0 := by linarith [hP.k₂_pos, hs 0]
  have hx_strip : -P.k₂ < s 0 := by linarith [hP.k₂_pos, hs 0]
  rcases (hs 0).eq_or_lt with hx | hx
  · rcases (hs 1).eq_or_lt with hy | hy
    · rcases (hs 2).eq_or_lt with hz | hz
      · left; rw [eqZero_def, fin3_eq_vec_iff]; exact ⟨hx.symm, hy.symm, hz.symm⟩
      · right; left; rw [eqOne_def, fin3_eq_vec_iff]
        have hf2' : P.a₃ * s 2 - P.c₃ * s 2 * s 2 / P.k₂ = 0 := by
          simpa [vectorField_apply_two, ← hx, ← hy] using congrFun hvf 2
        exact ⟨hx.symm, hy.symm, eq_div_of_mul_sub_div_eq_zero hP.c₃_pos.ne' hP.k₂_pos.ne'
          hz.ne' hf2'⟩
    · rcases (hs 2).eq_or_lt with hz | hz
      · right; right; left; rw [eqTwo_def, fin3_eq_vec_iff]
        have hf1' : P.a₂ * s 1 - P.c₂ * s 1 * s 1 / P.k₂ = 0 := by
          simpa [vectorField_apply_one, ← hx, ← hz] using congrFun hvf 1
        exact ⟨hx.symm, eq_div_of_mul_sub_div_eq_zero hP.c₂_pos.ne' hP.k₂_pos.ne' hy.ne' hf1',
          hz.symm⟩
      · right; right; right; left
        obtain ⟨_, hdet_eq, hsolve⟩ :=
          predator_subsystem_solve hk₂x hy.ne' hz.ne' (congrFun hvf 1) (congrFun hvf 2)
        have h0 : P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ = P.k₂ * P.theta + P.c₂ - P.c₃ := by
          rw [← hx]; ring
        refine ⟨hx.symm, hy, hz, fun hne ↦ ?_, fun heq ↦ hdet_eq (by rwa [h0])⟩
        obtain ⟨hy_eq, hz_eq⟩ := hsolve hP.theta_pos.ne' (by rwa [h0])
        rw [eqThree_def, fin3_eq_vec_iff]
        exact ⟨hx.symm, by rwa [← hx, eqCoexistY_zero] at hy_eq,
          by rwa [← hx, eqCoexistZ_zero] at hz_eq⟩
  · rcases (hs 1).eq_or_lt with hy | hy
    · rcases (hs 2).eq_or_lt with hz | hz
      · right; right; right; right; left; rw [eqFour_def, fin3_eq_vec_iff]
        have hf0' : P.a₁ * s 0 - P.b₁ * s 0 ^ 2 = 0 := by
          simpa [vectorField_apply_zero, ← hy, ← hz] using congrFun hvf 0
        refine ⟨?_, hy.symm, hz.symm⟩
        rw [eq_div_iff hP.b₁_pos.ne']; apply mul_left_cancel₀ hx.ne'
        linear_combination (norm := ring) -hf0'
      · right; right; right; right; right; right; left
        have hf2' : P.a₃ * s 2 - P.c₃ * s 2 * s 2 / (P.k₂ + s 0) = 0 := by
          simpa [vectorField_apply_two, ← hy] using congrFun hvf 2
        have hs_eq : s = P.eqSix (s 0) := by
          rw [eqSix_def, fin3_eq_vec_iff, eqSixZ_def, add_comm (s 0) P.k₂]
          exact ⟨rfl, hy.symm, eq_div_of_mul_sub_div_eq_zero hP.c₃_pos.ne' hk₂x hz.ne' hf2'⟩
        refine ⟨hx, hs_eq, ?_⟩
        rw [← P.vectorField_eqSix_eq_zero_iff hP.c₃_pos hP.k₁_pos hx_strip hx.ne', ← hs_eq]
        exact hvf
    · rcases (hs 2).eq_or_lt with hz | hz
      · right; right; right; right; right; left
        have hf1' : P.a₂ * s 1 - P.c₂ * s 1 * s 1 / (P.k₂ + s 0) = 0 := by
          simpa [vectorField_apply_one, ← hz] using congrFun hvf 1
        have hs_eq : s = P.eqFive (s 0) := by
          rw [eqFive_def, fin3_eq_vec_iff, eqFiveY_def, add_comm (s 0) P.k₂]
          exact ⟨rfl, eq_div_of_mul_sub_div_eq_zero hP.c₂_pos.ne' hk₂x hy.ne' hf1', hz.symm⟩
        refine ⟨hx, hs_eq, ?_⟩
        rw [← P.vectorField_eqFive_eq_zero_iff hP.c₂_pos hP.k₁_pos hx_strip hx.ne', ← hs_eq]
        exact hvf
      · right; right; right; right; right; right; right
        obtain ⟨_, hdet_eq, hsolve⟩ :=
          predator_subsystem_solve hk₂x hy.ne' hz.ne' (congrFun hvf 1) (congrFun hvf 2)
        refine ⟨hx, hy, hz, fun hne ↦ ?_, hdet_eq⟩
        obtain ⟨hy_eq, hz_eq⟩ := hsolve hP.theta_pos.ne' hne
        have hs_eq : s = P.eqCoexist (s 0) := by
          rw [eqCoexist_def, fin3_eq_vec_iff]; exact ⟨rfl, hy_eq, hz_eq⟩
        exact ⟨hs_eq, by
          rw [← P.vectorField_eqCoexist_eq_zero_iff hP.theta_pos hP.k₁_pos hx_strip hne hx.ne',
            ← hs_eq]
          exact hvf⟩

/-- Simplified classification of equilibria in `nonnegOrthant` whenever `P.a₂ ≠ P.a₃` (which rules
out the degenerate predator-determinant locus `θ (k₂ + x) + c₂ - c₃ = 0`). -/
theorem vectorField_eq_zero_classify_of_a₂_ne_a₃ (P : LeslieGowerParams) (hP : P.IsPositive)
    (ha : P.a₂ ≠ P.a₃) {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) (hvf : P.vectorField s = 0) :
    s = eqZero ∨ s = P.eqOne ∨ s = P.eqTwo ∨
      (P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 ∧ s = P.eqThree) ∨ s = P.eqFour ∨
      (0 < s 0 ∧ s = P.eqFive (s 0) ∧ P.polyQ.eval (s 0) = 0) ∨
      (0 < s 0 ∧ s = P.eqSix (s 0) ∧ P.polyR.eval (s 0) = 0) ∨
      (0 < s 0 ∧ P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 ∧
        s = P.eqCoexist (s 0) ∧ P.polyP.eval (s 0) = 0) := by
  rcases P.vectorField_eq_zero_classify hP hs hvf with
      h | h | h | ⟨_, _, _, h3, h3d⟩ | h | h | h | ⟨hx, _, _, h8, h8d⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · have hne : P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 := fun heq ↦ ha (h3d heq)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, h3 hne⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · have hne : P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 := fun heq ↦ ha (h8d heq)
    obtain ⟨hs_eq, hP0⟩ := h8 hne
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hne, hs_eq, hP0⟩))))))

/-- Full equivalence characterizing all equilibrium points of `P.vectorField` in `nonnegOrthant`
under `P.IsPositive` and `P.a₂ ≠ P.a₃`. -/
theorem vectorField_eq_zero_iff_cases_of_a₂_ne_a₃ (P : LeslieGowerParams) (hP : P.IsPositive)
    (ha : P.a₂ ≠ P.a₃) {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) :
    P.vectorField s = 0 ↔
      s = eqZero ∨ s = P.eqOne ∨ s = P.eqTwo ∨
        (P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 ∧ s = P.eqThree) ∨ s = P.eqFour ∨
        (0 < s 0 ∧ s = P.eqFive (s 0) ∧ P.polyQ.eval (s 0) = 0) ∨
        (0 < s 0 ∧ s = P.eqSix (s 0) ∧ P.polyR.eval (s 0) = 0) ∨
        (0 < s 0 ∧ P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 ∧
          s = P.eqCoexist (s 0) ∧ P.polyP.eval (s 0) = 0) := by
  have hx_strip : -P.k₂ < s 0 := by linarith [hP.k₂_pos, hs 0]
  refine ⟨P.vectorField_eq_zero_classify_of_a₂_ne_a₃ hP ha hs, ?_⟩
  rintro (rfl | rfl | rfl | ⟨hden, rfl⟩ | rfl | ⟨hx, hs_eq, hQ⟩ | ⟨hx, hs_eq, hR⟩ |
    ⟨hx, hden, hs_eq, hP0⟩)
  · exact P.vectorField_eqZero_eq
  · exact P.vectorField_eqOne_eq hP.c₃_pos.ne' hP.k₂_pos.ne'
  · exact P.vectorField_eqTwo_eq hP.c₂_pos.ne' hP.k₂_pos.ne'
  · exact P.vectorField_eqThree_eq hP.theta_pos.ne' hP.k₂_pos.ne' hden
  · exact P.vectorField_eqFour_eq hP.b₁_pos.ne'
  · rw [hs_eq]
    exact (P.vectorField_eqFive_eq_zero_iff hP.c₂_pos hP.k₁_pos hx_strip hx.ne').mpr hQ
  · rw [hs_eq]
    exact (P.vectorField_eqSix_eq_zero_iff hP.c₃_pos hP.k₁_pos hx_strip hx.ne').mpr hR
  · rw [hs_eq]
    exact (P.vectorField_eqCoexist_eq_zero_iff hP.theta_pos hP.k₁_pos hx_strip hden hx.ne').mpr hP0

/-- Full equivalence characterizing all equilibrium points of `P.vectorField` in `nonnegOrthant`
under `P.IsPositive`, including the degenerate `θ (k₂ + x) + c₂ - c₃ = 0` predator branch when
`P.a₂ = P.a₃`. -/
theorem vectorField_eq_zero_iff_cases (P : LeslieGowerParams) (hP : P.IsPositive)
    {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) :
    P.vectorField s = 0 ↔
      s = eqZero ∨ s = P.eqOne ∨ s = P.eqTwo ∨
        (s 0 = 0 ∧ 0 < s 1 ∧ 0 < s 2 ∧
          ((P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 ∧ s = P.eqThree) ∨
            (P.k₂ * P.theta + P.c₂ - P.c₃ = 0 ∧ P.a₂ = P.a₃ ∧
              P.c₂ * s 1 + P.c₃ * s 2 = P.a₂ * P.k₂))) ∨
        s = P.eqFour ∨
        (0 < s 0 ∧ s = P.eqFive (s 0) ∧ P.polyQ.eval (s 0) = 0) ∨
        (0 < s 0 ∧ s = P.eqSix (s 0) ∧ P.polyR.eval (s 0) = 0) ∨
        (0 < s 0 ∧ 0 < s 1 ∧ 0 < s 2 ∧
          ((P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 ∧
              s = P.eqCoexist (s 0) ∧ P.polyP.eval (s 0) = 0) ∨
            (P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ = 0 ∧ P.a₂ = P.a₃ ∧
              P.vectorField s 0 = 0 ∧
              P.c₂ * s 1 + (P.c₂ + P.theta * (P.k₂ + s 0)) * s 2 = P.a₂ * (P.k₂ + s 0)))) := by
  have hx_strip : -P.k₂ < s 0 := by linarith [hP.k₂_pos, hs 0]
  have hk₂x : P.k₂ + s 0 ≠ 0 := by linarith [hP.k₂_pos, hs 0]
  constructor
  · intro hvf
    rcases P.vectorField_eq_zero_classify hP hs hvf with
      h | h | h | ⟨hx, hy, hz, h3, h3d⟩ | h | h | h | ⟨hx, hy, hz, h8, h8d⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy, hz, ?_⟩)))
      by_cases hden : P.k₂ * P.theta + P.c₂ - P.c₃ = 0
      · obtain ⟨e1, _⟩ := predator_subsystem_linear hk₂x hy.ne' hz.ne'
          (congrFun hvf 1) (congrFun hvf 2)
        refine Or.inr ⟨hden, h3d hden, ?_⟩
        rw [hx, add_zero] at e1; linear_combination e1 - s 2 * hden
      · exact Or.inl ⟨hden, h3 hden⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy, hz, ?_⟩))))))
      by_cases hden : P.theta * s 0 + P.k₂ * P.theta + P.c₂ - P.c₃ = 0
      · obtain ⟨e1, _⟩ := predator_subsystem_linear hk₂x hy.ne' hz.ne'
          (congrFun hvf 1) (congrFun hvf 2)
        exact Or.inr ⟨hden, h8d hden, congrFun hvf 0, e1⟩
      · exact Or.inl ⟨hden, h8 hden⟩
  · rintro (rfl | rfl | rfl | ⟨hx, _, _, ⟨hden, rfl⟩ | ⟨hden, ha, heq⟩⟩ | rfl |
      ⟨hx, hs_eq, hQ⟩ | ⟨hx, hs_eq, hR⟩ |
      ⟨hx, _, _, ⟨hden, hs_eq, hP0⟩ | ⟨hden, ha, hf0, heq⟩⟩)
    · exact P.vectorField_eqZero_eq
    · exact P.vectorField_eqOne_eq hP.c₃_pos.ne' hP.k₂_pos.ne'
    · exact P.vectorField_eqTwo_eq hP.c₂_pos.ne' hP.k₂_pos.ne'
    · exact P.vectorField_eqThree_eq hP.theta_pos.ne' hP.k₂_pos.ne' hden
    · rw [fin3_eq_zero_iff]; refine ⟨by simp [vectorField_apply_zero, hx], ?_, ?_⟩
      · simp only [vectorField_apply_one, hx, add_zero]; field_simp [hP.k₂_pos.ne']
        linear_combination -s 1 * heq - s 1 * s 2 * hden
      · simp only [vectorField_apply_two, hx, add_zero]; field_simp [hP.k₂_pos.ne']
        linear_combination -s 2 * (P.k₂ * ha) - s 2 * heq + s 2 * s 1 * hden
    · exact P.vectorField_eqFour_eq hP.b₁_pos.ne'
    · rw [hs_eq]
      exact (P.vectorField_eqFive_eq_zero_iff hP.c₂_pos hP.k₁_pos hx_strip hx.ne').mpr hQ
    · rw [hs_eq]
      exact (P.vectorField_eqSix_eq_zero_iff hP.c₃_pos hP.k₁_pos hx_strip hx.ne').mpr hR
    · rw [hs_eq]
      exact (P.vectorField_eqCoexist_eq_zero_iff hP.theta_pos hP.k₁_pos hx_strip hden
        hx.ne').mpr hP0
    · rw [fin3_eq_zero_iff]; refine ⟨hf0, ?_, ?_⟩
      · simp only [vectorField_apply_one]; field_simp [hk₂x]; linear_combination -s 1 * heq
      · simp only [vectorField_apply_two]; field_simp [hk₂x]
        linear_combination -s 2 * ((P.k₂ + s 0) * ha) - s 2 * heq + s 2 * (s 1 + s 2) * hden

/-! ### 4. Feasibility, Section 8 Existence Conditions, and Positive Roots -/

/-- The axial point `E₁` lies in `Papers.arxiv_1706_09144.nonnegOrthant`. -/
theorem eqOne_mem_nonnegOrthant (P : LeslieGowerParams) (ha₃ : 0 ≤ P.a₃) (hk₂ : 0 ≤ P.k₂)
    (hc₃ : 0 < P.c₃) : P.eqOne ∈ nonnegOrthant := by
  rw [eqOne_def]; exact vec_mem_nonnegOrthant le_rfl le_rfl (div_nonneg (mul_nonneg ha₃ hk₂) hc₃.le)

/-- The axial point `E₂` lies in `Papers.arxiv_1706_09144.nonnegOrthant`. -/
theorem eqTwo_mem_nonnegOrthant (P : LeslieGowerParams) (ha₂ : 0 ≤ P.a₂) (hk₂ : 0 ≤ P.k₂)
    (hc₂ : 0 < P.c₂) : P.eqTwo ∈ nonnegOrthant := by
  rw [eqTwo_def]; exact vec_mem_nonnegOrthant le_rfl (div_nonneg (mul_nonneg ha₂ hk₂) hc₂.le) le_rfl

/-- The axial point `E₄` lies in `Papers.arxiv_1706_09144.nonnegOrthant`. -/
theorem eqFour_mem_nonnegOrthant (P : LeslieGowerParams) (ha₁ : 0 ≤ P.a₁) (hb₁ : 0 < P.b₁) :
    P.eqFour ∈ nonnegOrthant := by
  rw [eqFour_def]; exact vec_mem_nonnegOrthant (div_nonneg ha₁ hb₁.le) le_rfl le_rfl

/-- For `0 ≤ x₅`, `P.eqFive x₅` lies in `Papers.arxiv_1706_09144.nonnegOrthant`. -/
theorem eqFive_mem_nonnegOrthant (P : LeslieGowerParams) {x₅ : ℝ} (hx₅ : 0 ≤ x₅)
    (ha₂ : 0 ≤ P.a₂) (hk₂ : 0 ≤ P.k₂) (hc₂ : 0 < P.c₂) :
    P.eqFive x₅ ∈ nonnegOrthant := by
  rw [eqFive_def, eqFiveY_def]
  exact vec_mem_nonnegOrthant hx₅ (div_nonneg (mul_nonneg ha₂ (add_nonneg hx₅ hk₂)) hc₂.le) le_rfl

/-- For `0 ≤ x₆`, `P.eqSix x₆` lies in `Papers.arxiv_1706_09144.nonnegOrthant`. -/
theorem eqSix_mem_nonnegOrthant (P : LeslieGowerParams) {x₆ : ℝ} (hx₆ : 0 ≤ x₆)
    (ha₃ : 0 ≤ P.a₃) (hk₂ : 0 ≤ P.k₂) (hc₃ : 0 < P.c₃) :
    P.eqSix x₆ ∈ nonnegOrthant := by
  rw [eqSix_def, eqSixZ_def]
  exact vec_mem_nonnegOrthant hx₆ le_rfl (div_nonneg (mul_nonneg ha₃ (add_nonneg hx₆ hk₂)) hc₃.le)

/-- Sharp existence and strict predator positivity for `E₃`, requiring only
`0 < P.k₂ * P.theta + P.c₂ - P.c₃` for the denominator factor. -/
theorem eqThree_pos_of_cond_sharp (P : LeslieGowerParams)
    (h₁ : P.a₃ * P.k₂ * P.theta < P.a₂ * P.c₃ - P.a₃ * P.c₂)
    (h₂ : P.a₂ * P.c₃ - P.a₃ * P.c₂ < P.a₂ * P.k₂ * P.theta)
    (hθ : 0 < P.theta) (hden : 0 < P.k₂ * P.theta + P.c₂ - P.c₃) :
    0 < P.eqThreeY ∧ 0 < P.eqThreeZ ∧ P.eqThree ∈ nonnegOrthant := by
  have hden_pos : 0 < P.theta * (P.k₂ * P.theta + P.c₂ - P.c₃) := mul_pos hθ hden
  have hy : 0 < P.eqThreeY := by rw [eqThreeY_def]; refine div_pos ?_ hden_pos; linarith
  have hz : 0 < P.eqThreeZ := by
    rw [eqThreeZ_def, neg_pos]; refine div_neg_of_neg_of_pos ?_ hden_pos; linarith
  rw [eqThree_def]; exact ⟨hy, hz, vec_mem_nonnegOrthant le_rfl hy.le hz.le⟩

/-- Feasibility and strict predator positivity of `E₃` under the Section 8 existence hypotheses. -/
theorem eqThree_pos_of_cond (P : LeslieGowerParams)
    (h₁ : P.a₃ * P.k₂ * P.theta < P.a₂ * P.c₃ - P.a₃ * P.c₂)
    (h₂ : P.a₂ * P.c₃ - P.a₃ * P.c₂ < P.a₂ * P.k₂ * P.theta)
    (hc : P.c₃ < P.c₂) (hθ : 0 < P.theta) (hk₂ : 0 < P.k₂) :
    0 < P.eqThreeY ∧ 0 < P.eqThreeZ ∧ P.eqThree ∈ nonnegOrthant :=
  P.eqThree_pos_of_cond_sharp h₁ h₂ hθ (by nlinarith)

/-- Whenever `P.IsPositive` and `0 < P.c₁`, `P.polyQ` has a root `x₅ ∈ Set.Ioo 0 (P.a₁ / P.b₁)`,
giving a feasible disease-free planar equilibrium `P.eqFive x₅ ∈ nonnegOrthant`. -/
theorem exists_root_polyQ_Ioo (P : LeslieGowerParams) (hP : P.IsPositive) (hc₁ : 0 < P.c₁) :
    ∃ x₅ ∈ Set.Ioo 0 (P.a₁ / P.b₁),
      P.polyQ.eval x₅ = 0 ∧ P.vectorField (P.eqFive x₅) = 0 ∧ P.eqFive x₅ ∈ nonnegOrthant := by
  have h0 : P.polyQ.eval 0 < 0 := by
    rw [eval_polyQ]; nlinarith [mul_pos hP.a₁_pos (mul_pos hP.c₂_pos hP.k₁_pos)]
  have hb_pos : 0 < P.a₁ / P.b₁ := div_pos hP.a₁_pos hP.b₁_pos
  have hb : 0 < P.polyQ.eval (P.a₁ / P.b₁) := by
    rw [eval_polyQ_factored, mul_div_cancel₀ _ hP.b₁_pos.ne', sub_self, zero_mul, zero_mul,
      zero_add]
    exact mul_pos (mul_pos (mul_pos hP.a₂_pos hc₁) hb_pos) (add_pos hb_pos hP.k₂_pos)
  obtain ⟨x₅, hx₅_mem, hx₅_eval⟩ :=
    intermediate_value_Ioo hb_pos.le (P.polyQ.continuous.continuousOn) ⟨h0, hb⟩
  have hx₅_strip : -P.k₂ < x₅ := by linarith [hP.k₂_pos, hx₅_mem.1]
  exact ⟨x₅, hx₅_mem, hx₅_eval,
    (P.vectorField_eqFive_eq_zero_iff hP.c₂_pos hP.k₁_pos hx₅_strip hx₅_mem.1.ne').mpr hx₅_eval,
    P.eqFive_mem_nonnegOrthant hx₅_mem.1.le hP.a₂_pos.le hP.k₂_pos.le hP.c₂_pos⟩

/-- Whenever `P.IsPositive`, `P.polyQ` has a positive root `x₅ ∈ Set.Ioc 0 (P.a₁ / P.b₁)`,
giving a feasible disease-free planar equilibrium `P.eqFive x₅ ∈ nonnegOrthant`. -/
theorem exists_pos_root_polyQ (P : LeslieGowerParams) (hP : P.IsPositive) :
    ∃ x₅ ∈ Set.Ioc 0 (P.a₁ / P.b₁),
      P.polyQ.eval x₅ = 0 ∧ P.vectorField (P.eqFive x₅) = 0 ∧ P.eqFive x₅ ∈ nonnegOrthant := by
  rcases hP.c₁_nonneg.eq_or_lt with hc₁ | hc₁
  · have hb_pos : 0 < P.a₁ / P.b₁ := div_pos hP.a₁_pos hP.b₁_pos
    have hroot : P.polyQ.eval (P.a₁ / P.b₁) = 0 := by
      rw [eval_polyQ_factored, mul_div_cancel₀ _ hP.b₁_pos.ne', ← hc₁]; ring
    exact ⟨P.a₁ / P.b₁, ⟨hb_pos, le_rfl⟩, hroot,
      (P.vectorField_eqFive_eq_zero_iff hP.c₂_pos hP.k₁_pos (by linarith [hP.k₂_pos, hb_pos])
        hb_pos.ne').mpr hroot,
      P.eqFive_mem_nonnegOrthant hb_pos.le hP.a₂_pos.le hP.k₂_pos.le hP.c₂_pos⟩
  · obtain ⟨x₅, hx₅, hroot, hvf, hmem⟩ := P.exists_root_polyQ_Ioo hP hc₁
    exact ⟨x₅, ⟨hx₅.1, hx₅.2.le⟩, hroot, hvf, hmem⟩

/-- Whenever `P.IsPositive` and `0 < P.p * P.c₁`, `P.polyR` has a root
`x₆ ∈ Set.Ioo 0 (P.a₁ / P.b₁)`, giving a feasible equilibrium `P.eqSix x₆ ∈ nonnegOrthant`. -/
theorem exists_root_polyR_Ioo (P : LeslieGowerParams) (hP : P.IsPositive) (hpc₁ : 0 < P.p * P.c₁) :
    ∃ x₆ ∈ Set.Ioo 0 (P.a₁ / P.b₁),
      P.polyR.eval x₆ = 0 ∧ P.vectorField (P.eqSix x₆) = 0 ∧ P.eqSix x₆ ∈ nonnegOrthant := by
  have h0 : P.polyR.eval 0 < 0 := by
    rw [eval_polyR]; nlinarith [mul_pos hP.a₁_pos (mul_pos hP.c₃_pos hP.k₁_pos)]
  have hb_pos : 0 < P.a₁ / P.b₁ := div_pos hP.a₁_pos hP.b₁_pos
  have hb : 0 < P.polyR.eval (P.a₁ / P.b₁) := by
    rw [eval_polyR_factored, mul_div_cancel₀ _ hP.b₁_pos.ne', sub_self, zero_mul, zero_mul,
      zero_add, mul_assoc P.a₃ P.p P.c₁]
    exact mul_pos (mul_pos (mul_pos hP.a₃_pos hpc₁) hb_pos) (add_pos hb_pos hP.k₂_pos)
  obtain ⟨x₆, hx₆_mem, hx₆_eval⟩ :=
    intermediate_value_Ioo hb_pos.le (P.polyR.continuous.continuousOn) ⟨h0, hb⟩
  have hx₆_strip : -P.k₂ < x₆ := by linarith [hP.k₂_pos, hx₆_mem.1]
  exact ⟨x₆, hx₆_mem, hx₆_eval,
    (P.vectorField_eqSix_eq_zero_iff hP.c₃_pos hP.k₁_pos hx₆_strip hx₆_mem.1.ne').mpr hx₆_eval,
    P.eqSix_mem_nonnegOrthant hx₆_mem.1.le hP.a₃_pos.le hP.k₂_pos.le hP.c₃_pos⟩

/-- Whenever `P.IsPositive`, `P.polyR` has a positive root `x₆ ∈ Set.Ioc 0 (P.a₁ / P.b₁)`,
giving a feasible equilibrium `P.eqSix x₆ ∈ nonnegOrthant`. -/
theorem exists_pos_root_polyR (P : LeslieGowerParams) (hP : P.IsPositive) :
    ∃ x₆ ∈ Set.Ioc 0 (P.a₁ / P.b₁),
      P.polyR.eval x₆ = 0 ∧ P.vectorField (P.eqSix x₆) = 0 ∧ P.eqSix x₆ ∈ nonnegOrthant := by
  have hpc₁_nonneg : 0 ≤ P.p * P.c₁ := mul_nonneg hP.p_nonneg hP.c₁_nonneg
  rcases hpc₁_nonneg.eq_or_lt with hpc₁ | hpc₁
  · have hb_pos : 0 < P.a₁ / P.b₁ := div_pos hP.a₁_pos hP.b₁_pos
    have hroot : P.polyR.eval (P.a₁ / P.b₁) = 0 := by
      rw [eval_polyR_factored, mul_div_cancel₀ _ hP.b₁_pos.ne', mul_assoc P.a₃ P.p P.c₁,
        ← hpc₁]; ring
    exact ⟨P.a₁ / P.b₁, ⟨hb_pos, le_rfl⟩, hroot,
      (P.vectorField_eqSix_eq_zero_iff hP.c₃_pos hP.k₁_pos (by linarith [hP.k₂_pos, hb_pos])
        hb_pos.ne').mpr hroot,
      P.eqSix_mem_nonnegOrthant hb_pos.le hP.a₃_pos.le hP.k₂_pos.le hP.c₃_pos⟩
  · obtain ⟨x₆, hx₆, hroot, hvf, hmem⟩ := P.exists_root_polyR_Ioo hP hpc₁
    exact ⟨x₆, ⟨hx₆.1, hx₆.2.le⟩, hroot, hvf, hmem⟩

/-- Whenever `P.IsPositive` and `0 < P.k₂ * P.theta + P.c₂ - P.c₃`, `P.polyP` has a positive root
`x_* ∈ Set.Ioi 0`, yielding `P.vectorField (P.eqCoexist x_*) = 0`. -/
theorem exists_pos_root_polyP (P : LeslieGowerParams) (hP : P.IsPositive)
    (hden : 0 < P.k₂ * P.theta + P.c₂ - P.c₃) :
    ∃ x_ ∈ Set.Ioi 0, P.polyP.eval x_ = 0 ∧ P.vectorField (P.eqCoexist x_) = 0 := by
  have h0 : P.polyP.eval 0 < 0 := by
    rw [eval_polyP_factored]
    simpa using (by nlinarith [mul_pos (mul_pos hP.a₁_pos hP.k₁_pos) (mul_pos hP.theta_pos hden)] :
      -P.a₁ * P.k₁ * P.theta * (P.k₂ * P.theta + P.c₂ - P.c₃) < 0)
  obtain ⟨M, hM_pos, hM_poly⟩ := quartic_exists_pos_val
    (mul_pos hP.b₁_pos (sq_pos_of_pos hP.theta_pos))
    (P.b₁ * P.k₂ * P.theta ^ 2 - P.a₁ * P.theta ^ 2 + P.b₁ * P.c₂ * P.theta -
      P.b₁ * P.c₃ * P.theta)
    (-P.a₁ * P.k₂ * P.theta ^ 2 + P.a₂ * P.c₁ * P.theta * P.p + P.b₁ * P.k₁ * P.theta ^ 2 -
      P.a₁ * P.c₂ * P.theta + P.a₁ * P.c₃ * P.theta - P.a₃ * P.c₁ * P.theta)
    (P.a₂ * P.c₁ * P.k₂ * P.theta * P.p + P.b₁ * P.k₁ * P.k₂ * P.theta ^ 2 -
      P.a₁ * P.k₁ * P.theta ^ 2 - P.a₂ * P.c₁ * P.c₃ * P.p + P.a₃ * P.c₁ * P.c₂ * P.p -
      P.a₃ * P.c₁ * P.k₂ * P.theta + P.b₁ * P.c₂ * P.k₁ * P.theta -
      P.b₁ * P.c₃ * P.k₁ * P.theta + P.a₂ * P.c₁ * P.c₃ - P.a₃ * P.c₁ * P.c₂)
    (-P.a₁ * P.k₁ * P.k₂ * P.theta ^ 2 - P.a₁ * P.c₂ * P.k₁ * P.theta +
      P.a₁ * P.c₃ * P.k₁ * P.theta)
  have hM_eval : 0 < P.polyP.eval M := by rwa [eval_polyP]
  obtain ⟨x_, hx_mem, hx_eval⟩ :=
    intermediate_value_Ioo hM_pos.le (P.polyP.continuous.continuousOn) ⟨h0, hM_eval⟩
  have hden_x : P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0 :=
    (by nlinarith [mul_pos hP.theta_pos hx_mem.1] :
      0 < P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃).ne'
  exact ⟨x_, hx_mem.1, hx_eval, (P.vectorField_eqCoexist_eq_zero_iff hP.theta_pos hP.k₁_pos
    (by linarith [hP.k₂_pos, hx_mem.1]) hden_x hx_mem.1.ne').mpr hx_eval⟩

end LeslieGowerParams

/-! ### 5. Exact Witness Equilibria -/

/-- For `paramGlobalWeighted`, `E_*(1) = (1, 1, 1)` and vanishes under `vectorField`. -/
theorem eqCoexist_paramGlobalWeighted :
    paramGlobalWeighted.eqCoexist 1 = ![1, 1, 1] ∧
      paramGlobalWeighted.vectorField ![1, 1, 1] = 0 := by
  refine ⟨?_, ?_⟩
  · rw [LeslieGowerParams.eqCoexist_def, fin3_eq_vec_iff]
    refine ⟨rfl, ?_, ?_⟩ <;>
    · simp only [LeslieGowerParams.eqCoexistY_def, LeslieGowerParams.eqCoexistZ_def,
        paramGlobalWeighted_a₂, paramGlobalWeighted_a₃, paramGlobalWeighted_c₂,
        paramGlobalWeighted_c₃, paramGlobalWeighted_theta, paramGlobalWeighted_k₂]; norm_num
  · rw [fin3_eq_zero_iff]; refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [LeslieGowerParams.vectorField_apply_zero, LeslieGowerParams.vectorField_apply_one,
        LeslieGowerParams.vectorField_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, paramGlobalWeighted_a₁, paramGlobalWeighted_a₂,
        paramGlobalWeighted_a₃, paramGlobalWeighted_b₁, paramGlobalWeighted_c₁,
        paramGlobalWeighted_c₂, paramGlobalWeighted_c₃, paramGlobalWeighted_theta,
        paramGlobalWeighted_k₁, paramGlobalWeighted_k₂, paramGlobalWeighted_p]; norm_num

/-- For `paramGlobalLaSalle`, `E_*(1) = (1, 1, 1)` and vanishes under `vectorField`. -/
theorem eqCoexist_paramGlobalLaSalle :
    paramGlobalLaSalle.eqCoexist 1 = ![1, 1, 1] ∧
      paramGlobalLaSalle.vectorField ![1, 1, 1] = 0 := by
  refine ⟨?_, ?_⟩
  · rw [LeslieGowerParams.eqCoexist_def, fin3_eq_vec_iff]
    refine ⟨rfl, ?_, ?_⟩ <;>
    · simp only [LeslieGowerParams.eqCoexistY_def, LeslieGowerParams.eqCoexistZ_def,
        paramGlobalLaSalle_a₂, paramGlobalLaSalle_a₃, paramGlobalLaSalle_c₂,
        paramGlobalLaSalle_c₃, paramGlobalLaSalle_theta, paramGlobalLaSalle_k₂]; norm_num
  · rw [fin3_eq_zero_iff]; refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [LeslieGowerParams.vectorField_apply_zero, LeslieGowerParams.vectorField_apply_one,
        LeslieGowerParams.vectorField_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, paramGlobalLaSalle_a₁, paramGlobalLaSalle_a₂,
        paramGlobalLaSalle_a₃, paramGlobalLaSalle_b₁, paramGlobalLaSalle_c₁,
        paramGlobalLaSalle_c₂, paramGlobalLaSalle_c₃, paramGlobalLaSalle_theta,
        paramGlobalLaSalle_k₁, paramGlobalLaSalle_k₂, paramGlobalLaSalle_p]; norm_num

/-- `paramPersistent` admits a strictly positive coexistence equilibrium `E_*(x_*) ∈ posOrthant`
with `x_* ∈ Set.Ioo (1 / 2 : ℝ) 1`. -/
theorem exists_eqCoexist_paramPersistent :
    ∃ x_ ∈ Set.Ioo (1 / 2 : ℝ) 1,
      paramPersistent.vectorField (paramPersistent.eqCoexist x_) = 0 ∧
        paramPersistent.eqCoexist x_ ∈ posOrthant := by
  have hhalf : paramPersistent.polyP.eval (1 / 2) < 0 := by
    rw [LeslieGowerParams.eval_polyP]
    simp only [paramPersistent_a₁, paramPersistent_a₂, paramPersistent_a₃, paramPersistent_b₁,
      paramPersistent_c₁, paramPersistent_c₂, paramPersistent_c₃, paramPersistent_theta,
      paramPersistent_k₁, paramPersistent_k₂, paramPersistent_p]; norm_num
  have hone : 0 < paramPersistent.polyP.eval 1 := by
    rw [LeslieGowerParams.eval_polyP]
    simp only [paramPersistent_a₁, paramPersistent_a₂, paramPersistent_a₃, paramPersistent_b₁,
      paramPersistent_c₁, paramPersistent_c₂, paramPersistent_c₃, paramPersistent_theta,
      paramPersistent_k₁, paramPersistent_k₂, paramPersistent_p]; norm_num
  obtain ⟨x_, hx_mem, hx_eval⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (paramPersistent.polyP.continuous.continuousOn) ⟨hhalf, hone⟩
  have hbio := paramPersistent_isBiological.isPositive
  have hx_pos : 0 < x_ := by linarith [hx_mem.1]
  have hx_strip : -paramPersistent.k₂ < x_ := by rw [paramPersistent_k₂]; linarith [hx_mem.1]
  have hden_pos : 0 < paramPersistent.theta * x_ + paramPersistent.k₂ * paramPersistent.theta +
      paramPersistent.c₂ - paramPersistent.c₃ := by
    simp only [paramPersistent_theta, paramPersistent_k₂, paramPersistent_c₂, paramPersistent_c₃]
    linarith [hx_mem.1]
  have hden_full := mul_pos hbio.theta_pos hden_pos
  have hy_pos : 0 < paramPersistent.eqCoexistY x_ := by
    rw [LeslieGowerParams.eqCoexistY_def]; refine div_pos ?_ hden_full
    simp only [paramPersistent_a₂, paramPersistent_a₃, paramPersistent_c₂, paramPersistent_c₃,
      paramPersistent_theta, paramPersistent_k₂]; linarith [hx_mem.2]
  have hz_pos : 0 < paramPersistent.eqCoexistZ x_ := by
    rw [LeslieGowerParams.eqCoexistZ_def, neg_pos]; refine div_neg_of_neg_of_pos ?_ hden_full
    simp only [paramPersistent_a₂, paramPersistent_a₃, paramPersistent_c₂, paramPersistent_c₃,
      paramPersistent_theta, paramPersistent_k₂]; linarith [hx_mem.1]
  exact ⟨x_, hx_mem, (paramPersistent.vectorField_eqCoexist_eq_zero_iff hbio.theta_pos hbio.k₁_pos
    hx_strip hden_pos.ne' hx_pos.ne').mpr hx_eval,
    by rw [LeslieGowerParams.eqCoexist_def]; exact vec_mem_posOrthant hx_pos hy_pos hz_pos⟩

end Papers.arxiv_1706_09144
