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

public import Papers.arxiv_1706_09144.Equilibria

import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 3.3 Polynomial Factorizations and Parameter-Set Equilibrium Root Classifications

General Case-1 and Case-2 real-root classification theorems for factored quartic (`polyP`) and
cubic (`polyQ`, `polyR`) equilibrium polynomials, together with complete exact root counts,
isolating intervals, and orthant feasibility classifications for the four Table 2 numerical
parameter sets `S₁`–`S₄` (Shaikh, Das, and Ali, `arXiv:1706.09144v1`, Section 3.3 and Tables
3–6).

## Main declarations

* **Section 3.3 general polynomial factorization root-count theorems**:
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyP_two_roots_caseOne`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyP_roots_card_caseTwo`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyP_four_roots_caseTwo`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyQ_unique_root_caseOne`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyQ_roots_card_caseTwo`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyQ_three_roots_caseTwo`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyR_unique_root_caseOne`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyR_roots_card_caseTwo`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.polyR_three_roots_caseTwo`.
* **Parameter set `S₁` equilibria & feasibility**:
  `Papers.arxiv_1706_09144.exists_unique_root_polyQ_paramS1`,
  `Papers.arxiv_1706_09144.exists_unique_root_polyR_paramS1`,
  `Papers.arxiv_1706_09144.exists_two_roots_polyP_paramS1`,
  `Papers.arxiv_1706_09144.eqThree_mem_posPredator_paramS1`.
* **Parameter set `S₂` equilibria & feasibility**:
  `Papers.arxiv_1706_09144.not_mem_nonnegOrthant_eqThree_paramS2`,
  `Papers.arxiv_1706_09144.exists_unique_root_polyQ_paramS2`,
  `Papers.arxiv_1706_09144.exists_unique_root_polyR_paramS2`,
  `Papers.arxiv_1706_09144.exists_two_roots_polyP_paramS2`,
  `Papers.arxiv_1706_09144.no_coexist_posOrthant_paramS2`.
* **Parameter set `S₃` equilibria & feasibility**:
  `Papers.arxiv_1706_09144.eqThree_mem_posPredator_paramS3`,
  `Papers.arxiv_1706_09144.exists_three_roots_polyQ_paramS3`,
  `Papers.arxiv_1706_09144.exists_three_roots_polyR_paramS3`,
  `Papers.arxiv_1706_09144.exists_four_roots_polyP_paramS3`.
* **Parameter set `S₄` equilibria & feasibility**:
  `Papers.arxiv_1706_09144.eqThree_mem_posPredator_paramS4`,
  `Papers.arxiv_1706_09144.exists_three_roots_polyQ_paramS4`,
  `Papers.arxiv_1706_09144.exists_unique_root_polyR_paramS4`,
  `Papers.arxiv_1706_09144.exists_four_roots_polyP_paramS4`.

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 3.3 (`polyP`, `polyQ`, `polyR` Case-1 / Case-2, L204–235): general factorization
  root-count theorems and concrete `S₁` / `S₃` root-count verifications.
- Section 7 (Tables 3–6, Existence and Feasibility columns, L612–775): complete equilibrium root
  counts, isolating intervals, and positivity/infeasibility classifications for `paramS1`–`paramS4`.

## Formalization notes

None.
-/

@[expose] public section

open Polynomial Set

namespace Papers.arxiv_1706_09144

/-! ### 1. General Quadratic, Cubic, and Quartic Real-Root Helpers -/

private lemma quadratic_ne_zero_of_disc_neg {a b c : ℝ} (hd : b ^ 2 - 4 * a * c < 0)
    (x : ℝ) : a * x ^ 2 + b * x + c ≠ 0 := by
  intro h
  have hsq : 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c) := by
    ring
  rw [h, mul_zero] at hsq
  nlinarith [sq_nonneg (2 * a * x + b)]

private lemma quadratic_factor_of_disc_pos {a b c : ℝ} (ha : a ≠ 0) (hd : 0 < b ^ 2 - 4 * a * c) :
    ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ C a * X ^ 2 + C b * X + C c = C a * (X - C r₁) * (X - C r₂) := by
  let s : ℝ := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd
  have hs_sq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hd.le
  let u : ℝ := (-b - s) / (2 * a)
  let v : ℝ := (-b + s) / (2 * a)
  have huv_ne : u ≠ v := by
    dsimp [u, v]; intro heq
    have h1 : (-b - s) / (2 * a) * (2 * a) = (-b + s) / (2 * a) * (2 * a) := by rw [heq]
    rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ha),
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ha)] at h1
    linarith
  let r₁ : ℝ := min u v
  let r₂ : ℝ := max u v
  have hr_lt : r₁ < r₂ := min_lt_max.mpr huv_ne
  have hr_sum : r₁ + r₂ = -b / a := by
    have hmm : min u v + max u v = u + v := min_add_max u v
    change r₁ + r₂ = u + v at hmm
    rw [hmm]; dsimp [u, v]; field_simp [ha]; ring
  have hr_prod : r₁ * r₂ = c / a := by
    have hmm : min u v * max u v = u * v := min_mul_max u v
    change r₁ * r₂ = u * v at hmm
    rw [hmm]; dsimp [u, v]; field_simp [ha]; linarith
  refine ⟨r₁, r₂, hr_lt, ?_⟩
  have h1 : a * (r₁ + r₂) = -b := by rw [hr_sum]; field_simp [ha]
  have h2 : a * (r₁ * r₂) = c := by rw [hr_prod]; field_simp [ha]
  calc C a * X ^ 2 + C b * X + C c
      = C a * X ^ 2 - C (a * (r₁ + r₂)) * X + C (a * (r₁ * r₂)) := by rw [h1, h2]; simp
    _ = C a * (X - C r₁) * (X - C r₂) := by
        simp only [map_mul, map_add]; ring

private lemma quadratic_eval_eq (a b c x : ℝ) :
    (C a * X ^ 2 + C b * X + C c).eval x = a * x ^ 2 + b * x + c := by
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]

private lemma linear_eval_eq (μ α x : ℝ) : (C μ * X + C α).eval x = μ * x + α := by
  simp only [eval_add, eval_mul, eval_C, eval_X]

private lemma linear_mul_quadratic_roots_card {μ α ν ξ η : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hd : 0 < ξ ^ 2 - 4 * ν * η) :
    ((C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η)).roots.card = 3 := by
  obtain ⟨r₁, r₂, _, hq⟩ := quadratic_factor_of_disc_pos hν hd
  have hmul : μ * (-α / μ) = -α := by field_simp [hμ]
  have hl : C μ * X + C α = C μ * (X - C (-α / μ)) := by
    calc C μ * X + C α = C μ * X - C (μ * (-α / μ)) := by rw [hmul, map_neg]; ring
      _ = C μ * (X - C (-α / μ)) := by rw [map_mul]; ring
  rw [hq, hl]
  have hne : C μ * (X - C (-α / μ)) * (C ν * (X - C r₁) * (X - C r₂)) =
      C (μ * ν) * ((X - C (-α / μ)) * (X - C r₁) * (X - C r₂)) := by
    simp only [map_mul]; ring
  rw [hne, roots_C_mul _ (mul_ne_zero hμ hν),
    roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _)),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  simp

private lemma quartic_factor_roots_card {γ₁ δ₁ ϕ₁ γ₂ δ₂ ϕ₂ : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hd₁ : 0 < δ₁ ^ 2 - 4 * γ₁ * ϕ₁) (hd₂ : 0 < δ₂ ^ 2 - 4 * γ₂ * ϕ₂) :
    ((C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁) * (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂)).roots.card = 4 := by
  obtain ⟨r₁, r₂, _, hq₁⟩ := quadratic_factor_of_disc_pos hγ₁ hd₁
  obtain ⟨r₃, r₄, _, hq₂⟩ := quadratic_factor_of_disc_pos hγ₂ hd₂
  rw [hq₁, hq₂]
  have heq : C γ₁ * (X - C r₁) * (X - C r₂) * (C γ₂ * (X - C r₃) * (X - C r₄)) =
      C (γ₁ * γ₂) * (((X - C r₁) * (X - C r₂)) * ((X - C r₃) * (X - C r₄))) := by
    simp only [map_mul]; ring
  rw [heq, roots_C_mul _ (mul_ne_zero hγ₁ hγ₂),
    roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
      (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  simp

private lemma quartic_factor_two_roots {γ₁ δ₁ ϕ₁ γ₂ δ₂ ϕ₂ : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hc : (0 < δ₁ ^ 2 - 4 * γ₁ * ϕ₁ ∧ δ₂ ^ 2 - 4 * γ₂ * ϕ₂ < 0) ∨
      (δ₁ ^ 2 - 4 * γ₁ * ϕ₁ < 0 ∧ 0 < δ₂ ^ 2 - 4 * γ₂ * ϕ₂)) :
    ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧
      ∀ x : ℝ, ((C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁) * (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂)).eval x = 0 ↔
        x = r₁ ∨ x = r₂ := by
  rcases hc with ⟨hd₁, hd₂⟩ | ⟨hd₁, hd₂⟩
  · obtain ⟨r₁, r₂, hr_lt, hq⟩ := quadratic_factor_of_disc_pos hγ₁ hd₁
    refine ⟨r₁, r₂, hr_lt, fun x ↦ ?_⟩
    have hq₂ : γ₂ * x ^ 2 + δ₂ * x + ϕ₂ ≠ 0 := quadratic_ne_zero_of_disc_neg hd₂ x
    rw [eval_mul, hq, quadratic_eval_eq]
    simp [eval_mul, eval_sub, eval_C, eval_X, mul_eq_zero, hγ₁, hq₂, sub_eq_zero]
  · obtain ⟨r₁, r₂, hr_lt, hq⟩ := quadratic_factor_of_disc_pos hγ₂ hd₂
    refine ⟨r₁, r₂, hr_lt, fun x ↦ ?_⟩
    have hq₁ : γ₁ * x ^ 2 + δ₁ * x + ϕ₁ ≠ 0 := quadratic_ne_zero_of_disc_neg hd₁ x
    rw [eval_mul, hq, quadratic_eval_eq]
    simp [eval_mul, eval_sub, eval_C, eval_X, mul_eq_zero, hγ₂, hq₁, sub_eq_zero]

private lemma quartic_factor_four_roots {γ₁ δ₁ ϕ₁ γ₂ δ₂ ϕ₂ : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hd₁ : 0 < δ₁ ^ 2 - 4 * γ₁ * ϕ₁) (hd₂ : 0 < δ₂ ^ 2 - 4 * γ₂ * ϕ₂)
    (hdisj : ∀ x : ℝ, γ₁ * x ^ 2 + δ₁ * x + ϕ₁ = 0 → γ₂ * x ^ 2 + δ₂ * x + ϕ₂ ≠ 0) :
    ∃ r₁ r₂ r₃ r₄ : ℝ, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
      ∀ x : ℝ, ((C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁) * (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂)).eval x = 0 ↔
        x = r₁ ∨ x = r₂ ∨ x = r₃ ∨ x = r₄ := by
  obtain ⟨r₁, r₂, hr₁₂, hq₁⟩ := quadratic_factor_of_disc_pos hγ₁ hd₁
  obtain ⟨r₃, r₄, hr₃₄, hq₂⟩ := quadratic_factor_of_disc_pos hγ₂ hd₂
  have hr_ne (r : ℝ) (hr : (C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁).eval r = 0)
      (s : ℝ) (hs : (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂).eval s = 0) : r ≠ s := by
    intro heq; subst heq
    rw [quadratic_eval_eq] at hr hs
    exact hdisj r hr hs
  have hr₁_eval : (C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁).eval r₁ = 0 := by rw [hq₁]; simp
  have hr₂_eval : (C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁).eval r₂ = 0 := by rw [hq₁]; simp
  have hr₃_eval : (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂).eval r₃ = 0 := by rw [hq₂]; simp
  have hr₄_eval : (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂).eval r₄ = 0 := by rw [hq₂]; simp
  refine ⟨r₁, r₂, r₃, r₄, hr₁₂.ne, hr_ne r₁ hr₁_eval r₃ hr₃_eval,
    hr_ne r₁ hr₁_eval r₄ hr₄_eval, hr_ne r₂ hr₂_eval r₃ hr₃_eval,
    hr_ne r₂ hr₂_eval r₄ hr₄_eval, hr₃₄.ne, fun x ↦ ?_⟩
  rw [eval_mul, hq₁, hq₂]
  simp [eval_mul, eval_sub, eval_C, eval_X, hγ₁, hγ₂, mul_eq_zero, sub_eq_zero, or_assoc]

private lemma linear_mul_quadratic_unique_root {μ α ν ξ η : ℝ} (hμ : μ ≠ 0)
    (hd : ξ ^ 2 - 4 * ν * η < 0) (x : ℝ) :
    ((C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η)).eval x = 0 ↔ x = -α / μ := by
  rw [eval_mul, linear_eval_eq, quadratic_eval_eq, mul_eq_zero,
    or_iff_left (quadratic_ne_zero_of_disc_neg hd x)]
  constructor
  · intro h; field_simp [hμ]; linarith
  · intro h; rw [h]; field_simp [hμ]; ring

private lemma linear_mul_quadratic_three_roots {μ α ν ξ η : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hd : 0 < ξ ^ 2 - 4 * ν * η) (hdisj : ν * (-α / μ) ^ 2 + ξ * (-α / μ) + η ≠ 0) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      ∀ x : ℝ, ((C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η)).eval x = 0 ↔
        x = r₁ ∨ x = r₂ ∨ x = r₃ := by
  obtain ⟨r₂, r₃, hr₂₃, hq⟩ := quadratic_factor_of_disc_pos hν hd
  have h12 : -α / μ ≠ r₂ := by
    intro heq
    have h0 : (C ν * X ^ 2 + C ξ * X + C η).eval r₂ = 0 := by rw [hq]; simp
    rw [quadratic_eval_eq, ← heq] at h0; exact hdisj h0
  have h13 : -α / μ ≠ r₃ := by
    intro heq
    have h0 : (C ν * X ^ 2 + C ξ * X + C η).eval r₃ = 0 := by rw [hq]; simp
    rw [quadratic_eval_eq, ← heq] at h0; exact hdisj h0
  refine ⟨-α / μ, r₂, r₃, h12, h13, hr₂₃.ne, fun x ↦ ?_⟩
  rw [eval_mul, linear_eval_eq, hq]
  simp only [eval_mul, eval_C, eval_sub, eval_X, mul_eq_zero, sub_eq_zero, hν, false_or]
  constructor
  · rintro (hlin | (rfl | rfl))
    · left; field_simp [hμ]; linarith
    · right; left; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · left; field_simp [hμ]; ring
    · right; left; rfl
    · right; right; rfl

private lemma polyP_coeff_four (P : LeslieGowerParams) : P.polyP.coeff 4 = P.b₁ * P.theta ^ 2 := by
  rw [LeslieGowerParams.polyP_def]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

private lemma polyQ_coeff_three (P : LeslieGowerParams) : P.polyQ.coeff 3 = P.b₁ * P.c₂ := by
  rw [LeslieGowerParams.polyQ_def]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

private lemma polyR_coeff_three (P : LeslieGowerParams) : P.polyR.coeff 3 = P.b₁ * P.c₃ := by
  rw [LeslieGowerParams.polyR_def]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

private lemma quartic_factors_leading_ne {γ₁ δ₁ ϕ₁ γ₂ δ₂ ϕ₂ : ℝ} {f : ℝ[X]}
    (hf : f = (C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁) * (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂))
    (h4 : f.coeff 4 ≠ 0) : γ₁ ≠ 0 ∧ γ₂ ≠ 0 := by
  have hmul : γ₁ * γ₂ = f.coeff 4 := by
    rw [hf]
    have hexp : (C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁) * (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂) =
        C (γ₁ * γ₂) * X ^ 4 + C (γ₁ * δ₂ + δ₁ * γ₂) * X ^ 3 +
          C (γ₁ * ϕ₂ + δ₁ * δ₂ + ϕ₁ * γ₂) * X ^ 2 + C (δ₁ * ϕ₂ + ϕ₁ * δ₂) * X + C (ϕ₁ * ϕ₂) := by
      simp only [map_mul, map_add]; ring
    rw [hexp]; simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  exact mul_ne_zero_iff.mp (hmul.symm ▸ h4)

private lemma cubic_factors_leading_ne {μ α ν ξ η : ℝ} {f : ℝ[X]}
    (hf : f = (C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η))
    (h3 : f.coeff 3 ≠ 0) : μ ≠ 0 ∧ ν ≠ 0 := by
  have hmul : μ * ν = f.coeff 3 := by
    rw [hf]
    have hexp : (C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η) =
        C (μ * ν) * X ^ 3 + C (μ * ξ + α * ν) * X ^ 2 + C (μ * η + α * ξ) * X + C (α * η) := by
      simp only [map_mul, map_add]; ring
    rw [hexp]; simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  exact mul_ne_zero_iff.mp (hmul.symm ▸ h3)

/-! ### 2. Section 3.3 General Factorization Theorems for `P`, `Q`, and `R` -/

namespace LeslieGowerParams

/-- **Section 3.3 (`polyP` Case 1)**: given a quadratic factorization
`P.polyP = (C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁) * (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂)` with `P.b₁ ≠ 0`
and `P.theta ≠ 0`, if one factor has strictly positive discriminant and the other has strictly
negative discriminant, then `P.polyP` has exactly two distinct real roots. -/
theorem polyP_two_roots_caseOne (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) (hθ : P.theta ≠ 0)
    {γ₁ δ₁ ϕ₁ γ₂ δ₂ ϕ₂ : ℝ}
    (hfac : P.polyP = (C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁) * (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂))
    (hdisc : (0 < δ₁ ^ 2 - 4 * γ₁ * ϕ₁ ∧ δ₂ ^ 2 - 4 * γ₂ * ϕ₂ < 0) ∨
      (δ₁ ^ 2 - 4 * γ₁ * ϕ₁ < 0 ∧ 0 < δ₂ ^ 2 - 4 * γ₂ * ϕ₂)) :
    ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ ∀ x : ℝ, P.polyP.eval x = 0 ↔ x = r₁ ∨ x = r₂ := by
  have h4 : P.polyP.coeff 4 ≠ 0 := by
    rw [polyP_coeff_four]; exact mul_ne_zero hb₁ (pow_ne_zero 2 hθ)
  obtain ⟨hγ₁, hγ₂⟩ := quartic_factors_leading_ne hfac h4
  obtain ⟨r₁, r₂, hr_lt, hev⟩ := quartic_factor_two_roots hγ₁ hγ₂ hdisc
  exact ⟨r₁, r₂, hr_lt, fun x ↦ by rw [hfac]; exact hev x⟩

/-- **Section 3.3 (`polyP` Case 2, with multiplicity)**: given a quadratic factorization of
`P.polyP` with `P.b₁ ≠ 0` and `P.theta ≠ 0`, if both quadratic factors have strictly positive
discriminants, then `P.polyP` splits completely over `ℝ` with four real roots counted with
multiplicity. -/
theorem polyP_roots_card_caseTwo (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) (hθ : P.theta ≠ 0)
    {γ₁ δ₁ ϕ₁ γ₂ δ₂ ϕ₂ : ℝ}
    (hfac : P.polyP = (C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁) * (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂))
    (hd₁ : 0 < δ₁ ^ 2 - 4 * γ₁ * ϕ₁) (hd₂ : 0 < δ₂ ^ 2 - 4 * γ₂ * ϕ₂) :
    P.polyP.roots.card = 4 := by
  have h4 : P.polyP.coeff 4 ≠ 0 := by
    rw [polyP_coeff_four]; exact mul_ne_zero hb₁ (pow_ne_zero 2 hθ)
  obtain ⟨hγ₁, hγ₂⟩ := quartic_factors_leading_ne hfac h4
  rw [hfac]; exact quartic_factor_roots_card hγ₁ hγ₂ hd₁ hd₂

/-- **Section 3.3 (`polyP` Case 2, distinct roots)**: if in addition the two quadratic factors share
no common real root, then `P.polyP` has exactly four distinct real roots. -/
theorem polyP_four_roots_caseTwo (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) (hθ : P.theta ≠ 0)
    {γ₁ δ₁ ϕ₁ γ₂ δ₂ ϕ₂ : ℝ}
    (hfac : P.polyP = (C γ₁ * X ^ 2 + C δ₁ * X + C ϕ₁) * (C γ₂ * X ^ 2 + C δ₂ * X + C ϕ₂))
    (hd₁ : 0 < δ₁ ^ 2 - 4 * γ₁ * ϕ₁) (hd₂ : 0 < δ₂ ^ 2 - 4 * γ₂ * ϕ₂)
    (hdisj : ∀ x : ℝ, γ₁ * x ^ 2 + δ₁ * x + ϕ₁ = 0 → γ₂ * x ^ 2 + δ₂ * x + ϕ₂ ≠ 0) :
    ∃ r₁ r₂ r₃ r₄ : ℝ, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
      ∀ x : ℝ, P.polyP.eval x = 0 ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ ∨ x = r₄ := by
  have h4 : P.polyP.coeff 4 ≠ 0 := by
    rw [polyP_coeff_four]; exact mul_ne_zero hb₁ (pow_ne_zero 2 hθ)
  obtain ⟨hγ₁, hγ₂⟩ := quartic_factors_leading_ne hfac h4
  obtain ⟨r₁, r₂, r₃, r₄, h12, h13, h14, h23, h24, h34, hev⟩ :=
    quartic_factor_four_roots hγ₁ hγ₂ hd₁ hd₂ hdisj
  exact ⟨r₁, r₂, r₃, r₄, h12, h13, h14, h23, h24, h34, fun x ↦ by rw [hfac]; exact hev x⟩

/-- **Section 3.3 (`polyQ` Case 1)**: given a linear-quadratic factorization
`P.polyQ = (C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η)` with `P.b₁ ≠ 0` and `P.c₂ ≠ 0`, if
`ξ ^ 2 - 4 * ν * η < 0`, then `-α / μ` is the unique real root of `P.polyQ`. -/
theorem polyQ_unique_root_caseOne (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) (hc₂ : P.c₂ ≠ 0)
    {μ α ν ξ η : ℝ} (hfac : P.polyQ = (C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η))
    (hd : ξ ^ 2 - 4 * ν * η < 0) :
    (∀ x : ℝ, P.polyQ.eval x = 0 ↔ x = -α / μ) := by
  have h3 : P.polyQ.coeff 3 ≠ 0 := by rw [polyQ_coeff_three]; exact mul_ne_zero hb₁ hc₂
  obtain ⟨hμ, _⟩ := cubic_factors_leading_ne hfac h3
  intro x; rw [hfac]; exact linear_mul_quadratic_unique_root hμ hd x

/-- **Section 3.3 (`polyQ` Case 2, with multiplicity)**: given a linear-quadratic factorization of
`P.polyQ` with `P.b₁ ≠ 0` and `P.c₂ ≠ 0`, if `0 < ξ ^ 2 - 4 * ν * η`, then `P.polyQ` splits
completely over `ℝ` with three real roots counted with multiplicity. -/
theorem polyQ_roots_card_caseTwo (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) (hc₂ : P.c₂ ≠ 0)
    {μ α ν ξ η : ℝ} (hfac : P.polyQ = (C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η))
    (hd : 0 < ξ ^ 2 - 4 * ν * η) : P.polyQ.roots.card = 3 := by
  have h3 : P.polyQ.coeff 3 ≠ 0 := by rw [polyQ_coeff_three]; exact mul_ne_zero hb₁ hc₂
  obtain ⟨hμ, hν⟩ := cubic_factors_leading_ne hfac h3
  rw [hfac]; exact linear_mul_quadratic_roots_card hμ hν hd

/-- **Section 3.3 (`polyQ` Case 2, distinct roots)**: if in addition `-α / μ` is not a root of the
quadratic factor, then `P.polyQ` has exactly three distinct real roots. -/
theorem polyQ_three_roots_caseTwo (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) (hc₂ : P.c₂ ≠ 0)
    {μ α ν ξ η : ℝ} (hfac : P.polyQ = (C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η))
    (hd : 0 < ξ ^ 2 - 4 * ν * η) (hdisj : ν * (-α / μ) ^ 2 + ξ * (-α / μ) + η ≠ 0) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      ∀ x : ℝ, P.polyQ.eval x = 0 ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ := by
  have h3 : P.polyQ.coeff 3 ≠ 0 := by rw [polyQ_coeff_three]; exact mul_ne_zero hb₁ hc₂
  obtain ⟨hμ, hν⟩ := cubic_factors_leading_ne hfac h3
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hev⟩ := linear_mul_quadratic_three_roots hμ hν hd hdisj
  exact ⟨r₁, r₂, r₃, h12, h13, h23, fun x ↦ by rw [hfac]; exact hev x⟩

/-- **Section 3.3 (`polyR` Case 1)**: given a linear-quadratic factorization
`P.polyR = (C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η)` with `P.b₁ ≠ 0` and `P.c₃ ≠ 0`, if
`ξ ^ 2 - 4 * ν * η < 0`, then `-α / μ` is the unique real root of `P.polyR`. -/
theorem polyR_unique_root_caseOne (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) (hc₃ : P.c₃ ≠ 0)
    {μ α ν ξ η : ℝ} (hfac : P.polyR = (C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η))
    (hd : ξ ^ 2 - 4 * ν * η < 0) :
    (∀ x : ℝ, P.polyR.eval x = 0 ↔ x = -α / μ) := by
  have h3 : P.polyR.coeff 3 ≠ 0 := by rw [polyR_coeff_three]; exact mul_ne_zero hb₁ hc₃
  obtain ⟨hμ, _⟩ := cubic_factors_leading_ne hfac h3
  intro x; rw [hfac]; exact linear_mul_quadratic_unique_root hμ hd x

/-- **Section 3.3 (`polyR` Case 2, with multiplicity)**: given a linear-quadratic factorization of
`P.polyR` with `P.b₁ ≠ 0` and `P.c₃ ≠ 0`, if `0 < ξ ^ 2 - 4 * ν * η`, then `P.polyR` splits
completely over `ℝ` with three real roots counted with multiplicity. -/
theorem polyR_roots_card_caseTwo (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) (hc₃ : P.c₃ ≠ 0)
    {μ α ν ξ η : ℝ} (hfac : P.polyR = (C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η))
    (hd : 0 < ξ ^ 2 - 4 * ν * η) : P.polyR.roots.card = 3 := by
  have h3 : P.polyR.coeff 3 ≠ 0 := by rw [polyR_coeff_three]; exact mul_ne_zero hb₁ hc₃
  obtain ⟨hμ, hν⟩ := cubic_factors_leading_ne hfac h3
  rw [hfac]; exact linear_mul_quadratic_roots_card hμ hν hd

/-- **Section 3.3 (`polyR` Case 2, distinct roots)**: if in addition `-α / μ` is not a root of the
quadratic factor, then `P.polyR` has exactly three distinct real roots. -/
theorem polyR_three_roots_caseTwo (P : LeslieGowerParams) (hb₁ : P.b₁ ≠ 0) (hc₃ : P.c₃ ≠ 0)
    {μ α ν ξ η : ℝ} (hfac : P.polyR = (C μ * X + C α) * (C ν * X ^ 2 + C ξ * X + C η))
    (hd : 0 < ξ ^ 2 - 4 * ν * η) (hdisj : ν * (-α / μ) ^ 2 + ξ * (-α / μ) + η ≠ 0) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      ∀ x : ℝ, P.polyR.eval x = 0 ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ := by
  have h3 : P.polyR.coeff 3 ≠ 0 := by rw [polyR_coeff_three]; exact mul_ne_zero hb₁ hc₃
  obtain ⟨hμ, hν⟩ := cubic_factors_leading_ne hfac h3
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hev⟩ := linear_mul_quadratic_three_roots hμ hν hd hdisj
  exact ⟨r₁, r₂, r₃, h12, h13, h23, fun x ↦ by rw [hfac]; exact hev x⟩

end LeslieGowerParams

/-! ### 3. Generic Polynomial Root Isolation Helpers -/

private lemma cubic_strictMono_of_deriv_disc_neg {a₃ a₂ a₁ a₀ : ℝ} (ha₃ : 0 < a₃)
    (hd : a₂ ^ 2 < 3 * a₃ * a₁) :
    StrictMono (fun x : ℝ ↦ a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀) := by
  intro x y hxy
  have hdiff : (a₃ * y ^ 3 + a₂ * y ^ 2 + a₁ * y + a₀) -
      (a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀) =
      (y - x) * (a₃ * (y ^ 2 + x * y + x ^ 2) + a₂ * (y + x) + a₁) := by ring
  have hquad_mul : 3 * a₃ * (a₃ * (y ^ 2 + x * y + x ^ 2) + a₂ * (y + x) + a₁) =
      (3 / 2 * a₃ * (y + x) + a₂) ^ 2 + 3 / 4 * a₃ ^ 2 * (y - x) ^ 2 + (3 * a₃ * a₁ - a₂ ^ 2) := by
    ring
  have hpos3 : 0 < (3 / 2 * a₃ * (y + x) + a₂) ^ 2 + 3 / 4 * a₃ ^ 2 * (y - x) ^ 2 +
      (3 * a₃ * a₁ - a₂ ^ 2) := by
    nlinarith [sq_nonneg (3 / 2 * a₃ * (y + x) + a₂), sq_nonneg (y - x), sq_nonneg a₃]
  have hquad_pos : 0 < a₃ * (y ^ 2 + x * y + x ^ 2) + a₂ * (y + x) + a₁ := by nlinarith
  linarith [mul_pos (sub_pos.mpr hxy) hquad_pos]

private lemma cubic_unique_root_Ioo_of_deriv_disc_neg {f : ℝ[X]} {a₃ a₂ a₁ a₀ : ℝ}
    (lo hi : ℝ) (hf : ∀ x, f.eval x = a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀) (ha₃ : 0 < a₃)
    (hd : a₂ ^ 2 < 3 * a₃ * a₁) (hlo_le : lo ≤ hi) (hlo : f.eval lo < 0) (hhi : 0 < f.eval hi) :
    ∃ r ∈ Set.Ioo lo hi, ∀ x : ℝ, f.eval x = 0 ↔ x = r := by
  obtain ⟨r, hr_mem, hr_eval⟩ := intermediate_value_Ioo hlo_le f.continuous.continuousOn ⟨hlo, hhi⟩
  have hsm := cubic_strictMono_of_deriv_disc_neg (a₀ := a₀) ha₃ hd
  refine ⟨r, hr_mem, fun x ↦ ⟨fun hx ↦ hsm.injective ?_, fun h ↦ h ▸ hr_eval⟩⟩
  have heq : f.eval x = f.eval r := hx.trans hr_eval.symm
  rwa [hf x, hf r] at heq

private lemma cubic_unique_root_Ioo_of_quotient {f : ℝ[X]} {a₃ a₂ a₁ a₀ r_lo r_hi Bmax : ℝ}
    (hf : ∀ x, f.eval x = a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀)
    (ha₃ : 0 < a₃) (hr_lo : 0 < r_lo) (hle : r_lo ≤ r_hi)
    (hflo : f.eval r_lo < 0) (hfhi : 0 < f.eval r_hi)
    (hB_lo : |a₃ * r_lo + a₂| ≤ Bmax) (hB_hi : |a₃ * r_hi + a₂| ≤ Bmax)
    (hdisc : r_hi * Bmax ^ 2 < 4 * a₃ * (-a₀)) :
    ∃ r ∈ Set.Ioo r_lo r_hi, ∀ x : ℝ, f.eval x = 0 ↔ x = r := by
  obtain ⟨r, hr_mem, hr_eval⟩ := intermediate_value_Ioo hle f.continuous.continuousOn ⟨hflo, hfhi⟩
  have hr_pos : 0 < r := hr_lo.trans hr_mem.1
  have hB_r : |a₃ * r + a₂| ≤ Bmax := by
    have hlo' := abs_le.mp hB_lo
    have hhi' := abs_le.mp hB_hi
    exact abs_le.mpr ⟨by nlinarith [hr_mem.1, hr_mem.2], by nlinarith [hr_mem.1, hr_mem.2]⟩
  have hB_sq : (a₃ * r + a₂) ^ 2 ≤ Bmax ^ 2 := by
    rw [← sq_abs (a₃ * r + a₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) hB_r 2
  have hdq : (r * (a₃ * r + a₂)) ^ 2 - 4 * (r * a₃) * (-a₀) < 0 := by
    have h1 : r * (a₃ * r + a₂) ^ 2 ≤ r_hi * Bmax ^ 2 :=
      mul_le_mul hr_mem.2.le hB_sq (sq_nonneg _) (hr_pos.trans hr_mem.2).le
    have h2 : (r * (a₃ * r + a₂)) ^ 2 - 4 * (r * a₃) * (-a₀) =
        r * (r * (a₃ * r + a₂) ^ 2 - 4 * a₃ * (-a₀)) := by ring
    rw [h2]; exact mul_neg_of_pos_of_neg hr_pos (by linarith)
  have hq_ne (x : ℝ) : r * a₃ * x ^ 2 + r * (a₃ * r + a₂) * x + (-a₀) ≠ 0 :=
    quadratic_ne_zero_of_disc_neg hdq x
  refine ⟨r, hr_mem, fun x ↦ ?_⟩
  have hid : r * f.eval x =
      (x - r) * (r * a₃ * x ^ 2 + r * (a₃ * r + a₂) * x + (-a₀)) := by
    have hr' : a₃ * r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0 := by rwa [← hf r]
    rw [hf x]; linear_combination x * hr'
  constructor
  · intro hx
    have hmul : (x - r) * (r * a₃ * x ^ 2 + r * (a₃ * r + a₂) * x + (-a₀)) = 0 := by
      rw [← hid, hx, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hq_ne x))
  · intro hx; subst hx; exact hr_eval

private lemma quartic_two_roots_Ioo_of_quotient {f : ℝ[X]}
    {A₄ A₃ A₂ A₁ A₀ r₁_lo r₁_hi r₂_lo r₂_hi Bmax : ℝ}
    (hf : ∀ x, f.eval x = A₄ * x ^ 4 + A₃ * x ^ 3 + A₂ * x ^ 2 + A₁ * x + A₀)
    (hr₁_le : r₁_lo ≤ r₁_hi) (hr₁_neg : r₁_hi ≤ 0)
    (hr₂_pos : 0 ≤ r₂_lo) (hr₂_le : r₂_lo ≤ r₂_hi)
    (hf1_pos : 0 < f.eval r₁_lo) (hf1_neg : f.eval r₁_hi < 0)
    (hf2_neg : f.eval r₂_lo < 0) (hf2_pos : 0 < f.eval r₂_hi)
    (hB_lo : |A₄ * (r₁_lo + r₂_lo) + A₃| ≤ Bmax) (hB_hi : |A₄ * (r₁_hi + r₂_hi) + A₃| ≤ Bmax)
    (hdisc : (-r₁_lo * r₂_hi) * Bmax ^ 2 < 4 * A₄ * (-A₀)) :
    ∃ r₁ ∈ Set.Ioo r₁_lo r₁_hi, ∃ r₂ ∈ Set.Ioo r₂_lo r₂_hi,
      ∀ x : ℝ, f.eval x = 0 ↔ x = r₁ ∨ x = r₂ := by
  obtain ⟨r₁, hr₁_mem, hr₁_eval⟩ :=
    intermediate_value_Ioo' hr₁_le f.continuous.continuousOn ⟨hf1_neg, hf1_pos⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eval⟩ :=
    intermediate_value_Ioo hr₂_le f.continuous.continuousOn ⟨hf2_neg, hf2_pos⟩
  dsimp only at hr₁_eval hr₂_eval
  have hr₁_lt0 : r₁ < 0 := hr₁_mem.2.trans_le hr₁_neg
  have hr₂_gt0 : 0 < r₂ := hr₂_pos.trans_lt hr₂_mem.1
  have hr₁₂_ne : r₁ ≠ r₂ := (hr₁_lt0.trans hr₂_gt0).ne
  set B := A₄ * (r₁ + r₂) + A₃
  set C₀ := A₄ * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + A₃ * (r₁ + r₂) + A₂
  have hfac (x : ℝ) : f.eval x = (x - r₁) * (x - r₂) * (A₄ * x ^ 2 + B * x + C₀) := by
    let α : ℝ := A₁ - (r₁ * r₂ * B - (r₁ + r₂) * C₀)
    let β : ℝ := A₀ - r₁ * r₂ * C₀
    have hrem (t : ℝ) : f.eval t - (t - r₁) * (t - r₂) * (A₄ * t ^ 2 + B * t + C₀) =
        α * t + β := by rw [hf t]; dsimp [α, β, B, C₀]; ring
    have hq1 : α * r₁ + β = 0 := by rw [← hrem r₁, hr₁_eval]; ring
    have hq2 : α * r₂ + β = 0 := by rw [← hrem r₂, hr₂_eval]; ring
    have hα : α = 0 := by
      have hsub : α * (r₁ - r₂) = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hr₁₂_ne)
    have hβ : β = 0 := by rw [hα, zero_mul, zero_add] at hq1; exact hq1
    have h0 := hrem x; rw [hα, hβ, zero_mul, zero_add] at h0; linarith
  have hvieta : r₁ * r₂ * C₀ = A₀ := by
    have h0 := hfac 0; rw [hf 0] at h0; linarith
  have hPneg : 0 < -r₁ * r₂ := mul_pos (neg_pos.mpr hr₁_lt0) hr₂_gt0
  have hPbound : -r₁ * r₂ ≤ -r₁_lo * r₂_hi := by
    nlinarith [hr₁_mem.1, hr₂_mem.2, hr₁_lt0, hr₂_gt0]
  have hB_r : |B| ≤ Bmax := by
    have hlo' := abs_le.mp hB_lo
    have hhi' := abs_le.mp hB_hi
    exact abs_le.mpr ⟨by dsimp [B]; nlinarith [hr₁_mem.1, hr₁_mem.2, hr₂_mem.1, hr₂_mem.2],
      by dsimp [B]; nlinarith [hr₁_mem.1, hr₁_mem.2, hr₂_mem.1, hr₂_mem.2]⟩
  have hB_sq : B ^ 2 ≤ Bmax ^ 2 := by rw [← sq_abs B]; exact pow_le_pow_left₀ (abs_nonneg _) hB_r 2
  have hdq : ((-r₁ * r₂) * B) ^ 2 - 4 * ((-r₁ * r₂) * A₄) * (-A₀) < 0 := by
    have h1 : (-r₁ * r₂) * B ^ 2 ≤ (-r₁_lo * r₂_hi) * Bmax ^ 2 :=
      mul_le_mul hPbound hB_sq (sq_nonneg _) (mul_nonneg (by linarith) (hr₂_pos.trans hr₂_le))
    have h2 : ((-r₁ * r₂) * B) ^ 2 - 4 * ((-r₁ * r₂) * A₄) * (-A₀) =
        (-r₁ * r₂) * ((-r₁ * r₂) * B ^ 2 - 4 * A₄ * (-A₀)) := by ring
    rw [h2]; exact mul_neg_of_pos_of_neg hPneg (by linarith)
  have hq_ne (x : ℝ) : (-r₁ * r₂) * A₄ * x ^ 2 + (-r₁ * r₂) * B * x + (-A₀) ≠ 0 :=
    quadratic_ne_zero_of_disc_neg hdq x
  refine ⟨r₁, hr₁_mem, r₂, hr₂_mem, fun x ↦ ?_⟩
  have hid : (-r₁ * r₂) * f.eval x =
      (x - r₁) * (x - r₂) * ((-r₁ * r₂) * A₄ * x ^ 2 + (-r₁ * r₂) * B * x + (-A₀)) := by
    rw [hfac x]; linear_combination -(x - r₁) * (x - r₂) * hvieta
  constructor
  · intro hx
    have hmul : (x - r₁) * (x - r₂) *
        ((-r₁ * r₂) * A₄ * x ^ 2 + (-r₁ * r₂) * B * x + (-A₀)) = 0 := by
      rw [← hid, hx, mul_zero]
    have hx12 : (x - r₁) * (x - r₂) = 0 := (mul_eq_zero.mp hmul).resolve_right (hq_ne x)
    rcases mul_eq_zero.mp hx12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (rfl | rfl) <;> assumption

private lemma eval_eq_zero_iff_mem_of_card {f : ℝ[X]} {n : ℕ} (hdeg : f.natDegree ≤ n)
    (hne : f ≠ 0) {s : Finset ℝ} (hcard : s.card = n) (hsub : ∀ r ∈ s, f.eval r = 0) (x : ℝ) :
    f.eval x = 0 ↔ x ∈ s := by
  have hs_sub : s ⊆ f.roots.toFinset := fun r hr ↦ by
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]; exact hsub r hr
  have hto_card : f.roots.toFinset.card ≤ n :=
    (Multiset.toFinset_card_le f.roots).trans ((Polynomial.card_roots' f).trans hdeg)
  have hfin_eq : s = f.roots.toFinset := Finset.eq_of_subset_of_card_le hs_sub (by omega)
  rw [hfin_eq, Multiset.mem_toFinset, mem_roots hne, IsRoot]

private lemma cubic_three_roots_of_Ioo {f : ℝ[X]} (hdeg : f.natDegree ≤ 3) (hne : f ≠ 0)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁₂ : b₁ ≤ a₂) (h₂₃ : b₂ ≤ a₃)
    (hr₁ : ∃ r₁ ∈ Set.Ioo a₁ b₁, f.eval r₁ = 0)
    (hr₂ : ∃ r₂ ∈ Set.Ioo a₂ b₂, f.eval r₂ = 0)
    (hr₃ : ∃ r₃ ∈ Set.Ioo a₃ b₃, f.eval r₃ = 0) :
    ∃ r₁ ∈ Set.Ioo a₁ b₁, ∃ r₂ ∈ Set.Ioo a₂ b₂, ∃ r₃ ∈ Set.Ioo a₃ b₃,
      r₁ < r₂ ∧ r₂ < r₃ ∧ ∀ x : ℝ, f.eval x = 0 ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ := by
  rcases hr₁ with ⟨r₁, hr₁m, hr₁e⟩; rcases hr₂ with ⟨r₂, hr₂m, hr₂e⟩
  rcases hr₃ with ⟨r₃, hr₃m, hr₃e⟩
  have hr₁₂ : r₁ < r₂ := hr₁m.2.trans_le (h₁₂.trans hr₂m.1.le)
  have hr₂₃ : r₂ < r₃ := hr₂m.2.trans_le (h₂₃.trans hr₃m.1.le)
  have hr₁₃ : r₁ < r₃ := hr₁₂.trans hr₂₃
  let s : Finset ℝ := {r₁, r₂, r₃}
  have hiff := eval_eq_zero_iff_mem_of_card hdeg hne (s := s)
    (by simp [s, Finset.card_insert_of_notMem, hr₁₂.ne, hr₁₃.ne, hr₂₃.ne])
    (fun r hr ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption)
  exact ⟨r₁, hr₁m, r₂, hr₂m, r₃, hr₃m, hr₁₂, hr₂₃,
    fun x ↦ by simpa [s, or_assoc] using hiff x⟩

private lemma quartic_four_roots_of_Ioo {f : ℝ[X]} (hdeg : f.natDegree ≤ 4) (hne : f ≠ 0)
    (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) (h₁₂ : b₁ ≤ a₂) (h₂₃ : b₂ ≤ a₃) (h₃₄ : b₃ ≤ a₄)
    (hr₁ : ∃ r₁ ∈ Set.Ioo a₁ b₁, f.eval r₁ = 0)
    (hr₂ : ∃ r₂ ∈ Set.Ioo a₂ b₂, f.eval r₂ = 0)
    (hr₃ : ∃ r₃ ∈ Set.Ioo a₃ b₃, f.eval r₃ = 0)
    (hr₄ : ∃ r₄ ∈ Set.Ioo a₄ b₄, f.eval r₄ = 0) :
    ∃ r₁ ∈ Set.Ioo a₁ b₁, ∃ r₂ ∈ Set.Ioo a₂ b₂, ∃ r₃ ∈ Set.Ioo a₃ b₃, ∃ r₄ ∈ Set.Ioo a₄ b₄,
      r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
        ∀ x : ℝ, f.eval x = 0 ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ ∨ x = r₄ := by
  rcases hr₁ with ⟨r₁, hr₁m, hr₁e⟩; rcases hr₂ with ⟨r₂, hr₂m, hr₂e⟩
  rcases hr₃ with ⟨r₃, hr₃m, hr₃e⟩; rcases hr₄ with ⟨r₄, hr₄m, hr₄e⟩
  have hr₁₂ : r₁ < r₂ := hr₁m.2.trans_le (h₁₂.trans hr₂m.1.le)
  have hr₂₃ : r₂ < r₃ := hr₂m.2.trans_le (h₂₃.trans hr₃m.1.le)
  have hr₃₄ : r₃ < r₄ := hr₃m.2.trans_le (h₃₄.trans hr₄m.1.le)
  have hr₁₃ : r₁ < r₃ := hr₁₂.trans hr₂₃
  have hr₁₄ : r₁ < r₄ := hr₁₃.trans hr₃₄
  have hr₂₄ : r₂ < r₄ := hr₂₃.trans hr₃₄
  let s : Finset ℝ := {r₁, r₂, r₃, r₄}
  have hiff := eval_eq_zero_iff_mem_of_card hdeg hne (s := s)
    (by simp [s, Finset.card_insert_of_notMem, hr₁₂.ne, hr₁₃.ne, hr₁₄.ne, hr₂₃.ne, hr₂₄.ne,
          hr₃₄.ne])
    (fun r hr ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption)
  exact ⟨r₁, hr₁m, r₂, hr₂m, r₃, hr₃m, r₄, hr₄m, hr₁₂, hr₂₃, hr₃₄,
    fun x ↦ by simpa [s, or_assoc] using hiff x⟩

private lemma natDegree_C_mul_X_le' (c : ℝ) : (C c * X).natDegree ≤ 1 := by
  simpa only [pow_one] using natDegree_C_mul_X_pow_le c 1

private lemma natDegree_cubic_le (a b c d : ℝ) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).natDegree ≤ 3 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
      ((natDegree_C_mul_X_pow_le _ _).trans (by omega))))
    ((natDegree_C_mul_X_le' _).trans (by omega)))) (natDegree_C _ |>.le.trans (by omega)))

private lemma polyQ_natDegree_le (P : LeslieGowerParams) : P.polyQ.natDegree ≤ 3 := by
  rw [LeslieGowerParams.polyQ_def]; exact natDegree_cubic_le _ _ _ _

private lemma polyR_natDegree_le (P : LeslieGowerParams) : P.polyR.natDegree ≤ 3 := by
  rw [LeslieGowerParams.polyR_def]; exact natDegree_cubic_le _ _ _ _

private lemma polyP_natDegree_le (P : LeslieGowerParams) : P.polyP.natDegree ≤ 4 := by
  rw [LeslieGowerParams.polyP_def]
  exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
      ((natDegree_C_mul_X_pow_le _ _).trans (by omega))))
      ((natDegree_C_mul_X_pow_le _ _).trans (by omega))))
    ((natDegree_C_mul_X_le' _).trans (by omega)))) (natDegree_C _ |>.le.trans (by omega))))

private lemma polyQ_ne_zero {P : LeslieGowerParams} (hP : P.IsPositive) : P.polyQ ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 3) h
  rw [polyQ_coeff_three, coeff_zero] at hc; exact (mul_pos hP.b₁_pos hP.c₂_pos).ne' hc

private lemma polyR_ne_zero {P : LeslieGowerParams} (hP : P.IsPositive) : P.polyR ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 3) h
  rw [polyR_coeff_three, coeff_zero] at hc; exact (mul_pos hP.b₁_pos hP.c₃_pos).ne' hc

private lemma polyP_ne_zero {P : LeslieGowerParams} (hP : P.IsPositive) : P.polyP ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 4) h
  rw [polyP_coeff_four, coeff_zero] at hc
  exact (mul_pos hP.b₁_pos (sq_pos_of_pos hP.theta_pos)).ne' hc

private lemma root_Ioo_of_neg_pos {f : ℝ[X]} {lo hi : ℝ} (hle : lo ≤ hi) (hlo : f.eval lo < 0)
    (hhi : 0 < f.eval hi) : ∃ r ∈ Set.Ioo lo hi, f.eval r = 0 :=
  intermediate_value_Ioo hle f.continuous.continuousOn ⟨hlo, hhi⟩

private lemma root_Ioo_of_pos_neg {f : ℝ[X]} {lo hi : ℝ} (hle : lo ≤ hi) (hlo : 0 < f.eval lo)
    (hhi : f.eval hi < 0) : ∃ r ∈ Set.Ioo lo hi, f.eval r = 0 :=
  intermediate_value_Ioo' hle f.continuous.continuousOn ⟨hhi, hlo⟩

private lemma eqFive_pos_and_vf {P : LeslieGowerParams} (hP : P.IsPositive) {x₅ : ℝ}
    (hx₅ : 0 < x₅) (hr : P.polyQ.eval x₅ = 0) :
    0 < P.eqFiveY x₅ ∧ P.vectorField (P.eqFive x₅) = 0 :=
  ⟨by rw [LeslieGowerParams.eqFiveY_def]
      exact div_pos (mul_pos hP.a₂_pos (add_pos hx₅ hP.k₂_pos)) hP.c₂_pos,
    (P.vectorField_eqFive_eq_zero_iff hP.c₂_pos hP.k₁_pos
      (by linarith [hP.k₂_pos, hx₅]) hx₅.ne').mpr hr⟩

private lemma eqSix_pos_and_vf {P : LeslieGowerParams} (hP : P.IsPositive) {x₆ : ℝ}
    (hx₆ : 0 < x₆) (hr : P.polyR.eval x₆ = 0) :
    0 < P.eqSixZ x₆ ∧ P.vectorField (P.eqSix x₆) = 0 :=
  ⟨by rw [LeslieGowerParams.eqSixZ_def]
      exact div_pos (mul_pos hP.a₃_pos (add_pos hx₆ hP.k₂_pos)) hP.c₃_pos,
    (P.vectorField_eqSix_eq_zero_iff hP.c₃_pos hP.k₁_pos
      (by linarith [hP.k₂_pos, hx₆]) hx₆.ne').mpr hr⟩

private lemma eqCoexist_pos_and_vf {P : LeslieGowerParams} (hP : P.IsPositive) {x_ : ℝ}
    (hx_ : 0 < x_) (hden : 0 < P.theta * x_ + P.k₂ * P.theta + P.c₂ - P.c₃)
    (hy_num : 0 < -P.a₃ * P.theta * x_ - P.a₃ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂)
    (hz_num : -P.a₂ * P.theta * x_ - P.a₂ * P.k₂ * P.theta + P.a₂ * P.c₃ - P.a₃ * P.c₂ < 0)
    (hr : P.polyP.eval x_ = 0) :
    P.eqCoexist x_ ∈ posOrthant ∧ P.vectorField (P.eqCoexist x_) = 0 := by
  have hden_full := mul_pos hP.theta_pos hden
  have hy : 0 < P.eqCoexistY x_ := by
    rw [LeslieGowerParams.eqCoexistY_def]; exact div_pos hy_num hden_full
  have hz : 0 < P.eqCoexistZ x_ := by
    rw [LeslieGowerParams.eqCoexistZ_def, neg_pos]; exact div_neg_of_neg_of_pos hz_num hden_full
  exact ⟨fun i ↦ by fin_cases i <;> simp [hx_, hy, hz],
    (P.vectorField_eqCoexist_eq_zero_iff hP.theta_pos hP.k₁_pos
      (by linarith [hP.k₂_pos, hx_]) hden.ne' hx_.ne').mpr hr⟩

private lemma eval_polyQ_S1 (x : ℝ) : paramS1.polyQ.eval x =
    (591 / 4000) * x ^ 3 + (71 / 40) * x ^ 2 + (68687 / 40) * x - (1773 / 2) := by
  rw [LeslieGowerParams.eval_polyQ]
  simp only [paramS1_a₁, paramS1_a₂, paramS1_b₁, paramS1_c₁, paramS1_c₂, paramS1_k₁, paramS1_k₂]
  ring

private lemma eval_polyR_S1 (x : ℝ) : paramS1.polyR.eval x =
    (117 / 800) * x ^ 3 - (4387171 / 500000) * x ^ 2 + (368257 / 25000) * x - (1755 / 2) := by
  rw [LeslieGowerParams.eval_polyR]
  simp only [paramS1_a₁, paramS1_a₃, paramS1_b₁, paramS1_c₁, paramS1_c₃, paramS1_k₁, paramS1_k₂,
    paramS1_p]; ring

private lemma eval_polyP_S1 (x : ℝ) : paramS1.polyP.eval x =
    (2633907 / 4000000000) * x ^ 4 + (2639529 / 40000000) * x ^ 3 -
      (6218416429 / 1000000000) * x ^ 2 + (840817353 / 25000000) * x - (31649049 / 50000) := by
  rw [LeslieGowerParams.eval_polyP]
  simp only [paramS1_a₁, paramS1_a₂, paramS1_a₃, paramS1_b₁, paramS1_c₁, paramS1_c₂, paramS1_c₃,
    paramS1_theta, paramS1_k₁, paramS1_k₂, paramS1_p]; ring

private lemma eval_polyQ_S2 (x : ℝ) : paramS2.polyQ.eval x =
    (591 / 4000) * x ^ 3 + (71 / 40) * x ^ 2 + (9103 / 40) * x - (1773 / 2) := by
  rw [LeslieGowerParams.eval_polyQ]
  simp only [paramS2_a₁, paramS2_a₂, paramS2_b₁, paramS2_c₁, paramS2_c₂, paramS2_k₁, paramS2_k₂]
  ring

private lemma eval_polyR_S2 (x : ℝ) : paramS2.polyR.eval x =
    (3 / 8000) * x ^ 3 - (10921 / 500000) * x ^ 2 + (2533 / 50000) * x - (9 / 4) := by
  rw [LeslieGowerParams.eval_polyR]
  simp only [paramS2_a₁, paramS2_a₃, paramS2_b₁, paramS2_c₁, paramS2_c₃, paramS2_k₁, paramS2_k₂,
    paramS2_p]; ring

private lemma eval_polyP_S2 (x : ℝ) : paramS2.polyP.eval x =
    (2633907 / 4000000000) * x ^ 4 - (5012013 / 400000000) * x ^ 3 -
      (1507320979 / 1000000000) * x ^ 2 - (31767347 / 100000000) * x - (32374287 / 200000) := by
  rw [LeslieGowerParams.eval_polyP]
  simp only [paramS2_a₁, paramS2_a₂, paramS2_a₃, paramS2_b₁, paramS2_c₁, paramS2_c₂, paramS2_c₃,
    paramS2_theta, paramS2_k₁, paramS2_k₂, paramS2_p]; ring

private lemma eval_polyQ_S3 (x : ℝ) : paramS3.polyQ.eval x =
    (21 / 40000) * x ^ 3 + (801 / 100) * x ^ 2 + (583461 / 800) * x - (525 / 2) := by
  rw [LeslieGowerParams.eval_polyQ]
  simp only [paramS3_a₁, paramS3_a₂, paramS3_b₁, paramS3_c₁, paramS3_c₂, paramS3_k₁, paramS3_k₂]
  ring

private lemma eval_polyR_S3 (x : ℝ) : paramS3.polyR.eval x =
    (1 / 2000) * x ^ 3 - (6277 / 2000) * x ^ 2 + (40963 / 400) * x - 250 := by
  rw [LeslieGowerParams.eval_polyR]
  simp only [paramS3_a₁, paramS3_a₃, paramS3_b₁, paramS3_c₁, paramS3_c₃, paramS3_k₁, paramS3_k₂,
    paramS3_p]; ring

private lemma eval_polyP_S3 (x : ℝ) : paramS3.polyP.eval x =
    (47089 / 200000000000) * x ^ 4 - (93638321 / 40000000000) * x ^ 3 +
      (79234729 / 4000000000) * x ^ 2 + (8999714719 / 800000000) * x - (539679 / 80000) := by
  rw [LeslieGowerParams.eval_polyP]
  simp only [paramS3_a₁, paramS3_a₂, paramS3_a₃, paramS3_b₁, paramS3_c₁, paramS3_c₂, paramS3_c₃,
    paramS3_theta, paramS3_k₁, paramS3_k₂, paramS3_p]; ring

private lemma eval_polyQ_S4 (x : ℝ) : paramS4.polyQ.eval x =
    (7 / 2000) * x ^ 3 - (58 / 25) * x ^ 2 + (1927 / 20) * x - 280 := by
  rw [LeslieGowerParams.eval_polyQ]
  simp only [paramS4_a₁, paramS4_a₂, paramS4_b₁, paramS4_c₁, paramS4_c₂, paramS4_k₁, paramS4_k₂]
  ring

private lemma eval_polyR_S4 (x : ℝ) : paramS4.polyR.eval x =
    (1 / 400) * x ^ 3 - (49907 / 25000) * x ^ 2 + (497 / 500) * x - 200 := by
  rw [LeslieGowerParams.eval_polyR]
  simp only [paramS4_a₁, paramS4_a₃, paramS4_b₁, paramS4_c₁, paramS4_c₃, paramS4_k₁, paramS4_k₂,
    paramS4_p]; ring

private lemma eval_polyP_S4 (x : ℝ) : paramS4.polyP.eval x =
    (6436369 / 200000000000000) * x ^ 4 - (16772107 / 1000000000000) * x ^ 3 -
      (12106216431 / 2000000000000) * x ^ 2 + (2394005493 / 10000000000) * x -
      (8973369 / 12500000) := by
  rw [LeslieGowerParams.eval_polyP]
  simp only [paramS4_a₁, paramS4_a₂, paramS4_a₃, paramS4_b₁, paramS4_c₁, paramS4_c₂, paramS4_c₃,
    paramS4_theta, paramS4_k₁, paramS4_k₂, paramS4_p]; ring

/-! ### 4. Parameter Set `S₁` Root Classification and Feasibility (Table 3) -/

/-- For parameter set `paramS1`, `E₃` is strictly positive in its predator coordinates. -/
theorem eqThree_mem_posPredator_paramS1 :
    0 < paramS1.eqThreeY ∧ 0 < paramS1.eqThreeZ ∧ paramS1.eqThree ∈ nonnegOrthant :=
  paramS1.eqThree_pos_of_cond_sharp
    (by simp only [paramS1_a₂, paramS1_a₃, paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]
        norm_num)
    (by simp only [paramS1_a₂, paramS1_a₃, paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]
        norm_num)
    paramS1_isBiological.theta_pos
    (by simp only [paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]; norm_num)

/-- **Table 3 (`paramS1`, `E₅^I`)**: `paramS1.polyQ` has a unique real root `x₅`, satisfying
`x₅ ∈ Set.Ioo (51 / 100) (52 / 100)`, `0 < paramS1.eqFiveY x₅`, and
`paramS1.vectorField (paramS1.eqFive x₅) = 0`. -/
theorem exists_unique_root_polyQ_paramS1 :
    ∃ x₅ ∈ Set.Ioo (51 / 100 : ℝ) (52 / 100),
      (∀ x : ℝ, paramS1.polyQ.eval x = 0 ↔ x = x₅) ∧
      0 < paramS1.eqFiveY x₅ ∧ paramS1.vectorField (paramS1.eqFive x₅) = 0 := by
  have hP := paramS1_isBiological.isPositive
  obtain ⟨x₅, hx_mem, huniq⟩ := cubic_unique_root_Ioo_of_deriv_disc_neg (f := paramS1.polyQ)
    (a₃ := 591 / 4000) (a₂ := 71 / 40) (a₁ := 68687 / 40) (a₀ := -(1773 / 2)) (51 / 100)
    (52 / 100) (fun x ↦ by rw [eval_polyQ_S1]; ring) (by norm_num) (by norm_num) (by norm_num)
    (by rw [eval_polyQ_S1]; norm_num) (by rw [eval_polyQ_S1]; norm_num)
  obtain ⟨hy_pos, hvf⟩ := eqFive_pos_and_vf hP (by linarith [hx_mem.1]) ((huniq x₅).mpr rfl)
  exact ⟨x₅, hx_mem, huniq, hy_pos, hvf⟩

/-- **Table 3 (`paramS1`, `E₆^I`)**: `paramS1.polyR` has a unique real root `x₆`, satisfying
`x₆ ∈ Set.Ioo (59 : ℝ) 60`, `0 < paramS1.eqSixZ x₆`, and
`paramS1.vectorField (paramS1.eqSix x₆) = 0`. -/
theorem exists_unique_root_polyR_paramS1 :
    ∃ x₆ ∈ Set.Ioo (59 : ℝ) 60,
      (∀ x : ℝ, paramS1.polyR.eval x = 0 ↔ x = x₆) ∧
      0 < paramS1.eqSixZ x₆ ∧ paramS1.vectorField (paramS1.eqSix x₆) = 0 := by
  have hP := paramS1_isBiological.isPositive
  obtain ⟨x₆, hx_mem, huniq⟩ := cubic_unique_root_Ioo_of_quotient (f := paramS1.polyR)
    (a₃ := 117 / 800) (a₂ := -(4387171 / 500000)) (a₁ := 368257 / 25000) (a₀ := -(1755 / 2))
    (r_lo := 59) (r_hi := 60) (Bmax := 1) (fun x ↦ by rw [eval_polyR_S1]; ring)
    (by norm_num) (by norm_num) (by norm_num) (by rw [eval_polyR_S1]; norm_num)
    (by rw [eval_polyR_S1]; norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hz_pos, hvf⟩ := eqSix_pos_and_vf hP (by linarith [hx_mem.1]) ((huniq x₆).mpr rfl)
  exact ⟨x₆, hx_mem, huniq, hz_pos, hvf⟩

/-- **Section 3.3 / Table 3 (`paramS1`, `E_*^I`)**: `paramS1.polyP` has exactly two real roots:
one negative infeasible root in `(-162, -161)` and one strictly positive coexistence root
`x_* ∈ Set.Ioo (56434 / 1000) (56435 / 1000)` with `paramS1.eqCoexist x_* ∈ posOrthant` and
`paramS1.vectorField (paramS1.eqCoexist x_*) = 0`. -/
theorem exists_two_roots_polyP_paramS1 :
    ∃ r₁ ∈ Set.Ioo (-162 : ℝ) (-161), ∃ x_ ∈ Set.Ioo (56434 / 1000 : ℝ) (56435 / 1000),
      (∀ x : ℝ, paramS1.polyP.eval x = 0 ↔ x = r₁ ∨ x = x_) ∧
      paramS1.eqCoexist x_ ∈ posOrthant ∧ paramS1.vectorField (paramS1.eqCoexist x_) = 0 := by
  have hP := paramS1_isBiological.isPositive
  obtain ⟨r₁, hr₁, x_, hx_, huniq⟩ := quartic_two_roots_Ioo_of_quotient (f := paramS1.polyP)
    (A₄ := 2633907 / 4000000000) (A₃ := 2639529 / 40000000) (A₂ := -(6218416429 / 1000000000))
    (A₁ := 840817353 / 25000000) (A₀ := -(31649049 / 50000))
    (r₁_lo := -162) (r₁_hi := -161) (r₂_lo := 56434 / 1000) (r₂_hi := 56435 / 1000)
    (Bmax := 1 / 100) (fun x ↦ by rw [eval_polyP_S1]; ring) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [eval_polyP_S1]; norm_num) (by rw [eval_polyP_S1]; norm_num)
    (by rw [eval_polyP_S1]; norm_num) (by rw [eval_polyP_S1]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hpos, hvf⟩ := eqCoexist_pos_and_vf hP (by linarith [hx_.1])
    (by simp only [paramS1_theta, paramS1_k₂, paramS1_c₂, paramS1_c₃]; linarith [hx_.1])
    (by simp only [paramS1_a₂, paramS1_a₃, paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]
        linarith [hx_.2])
    (by simp only [paramS1_a₂, paramS1_a₃, paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]
        linarith [hx_.1])
    ((huniq x_).mpr (Or.inr rfl))
  exact ⟨r₁, hr₁, x_, hx_, huniq, hpos, hvf⟩

/-! ### 5. Parameter Set `S₂` Root Classification and Feasibility (Table 4) -/

/-- **Table 4 (`paramS2`, `E₃`)**: for `paramS2`, `paramS2.eqThreeY < 0`, so `paramS2.eqThree` does
not lie in `nonnegOrthant`. -/
theorem not_mem_nonnegOrthant_eqThree_paramS2 :
    paramS2.eqThreeY < 0 ∧ paramS2.eqThree ∉ nonnegOrthant := by
  have hy : paramS2.eqThreeY < 0 := by
    rw [LeslieGowerParams.eqThreeY_def]
    simp only [paramS2_a₂, paramS2_a₃, paramS2_c₂, paramS2_c₃, paramS2_k₂, paramS2_theta]; norm_num
  exact ⟨hy, fun h ↦ not_le_of_gt hy (by simpa using h 1)⟩

/-- **Table 4 (`paramS2`, `E₅^I`)**: `paramS2.polyQ` has a unique real root `x₅`, satisfying
`x₅ ∈ Set.Ioo (37 / 10) (38 / 10)`, `0 < paramS2.eqFiveY x₅`, and
`paramS2.vectorField (paramS2.eqFive x₅) = 0`. -/
theorem exists_unique_root_polyQ_paramS2 :
    ∃ x₅ ∈ Set.Ioo (37 / 10 : ℝ) (38 / 10),
      (∀ x : ℝ, paramS2.polyQ.eval x = 0 ↔ x = x₅) ∧
      0 < paramS2.eqFiveY x₅ ∧ paramS2.vectorField (paramS2.eqFive x₅) = 0 := by
  have hP := paramS2_isBiological.isPositive
  obtain ⟨x₅, hx_mem, huniq⟩ := cubic_unique_root_Ioo_of_deriv_disc_neg (f := paramS2.polyQ)
    (a₃ := 591 / 4000) (a₂ := 71 / 40) (a₁ := 9103 / 40) (a₀ := -(1773 / 2)) (37 / 10) (38 / 10)
    (fun x ↦ by rw [eval_polyQ_S2]; ring) (by norm_num) (by norm_num) (by norm_num)
    (by rw [eval_polyQ_S2]; norm_num) (by rw [eval_polyQ_S2]; norm_num)
  obtain ⟨hy_pos, hvf⟩ := eqFive_pos_and_vf hP (by linarith [hx_mem.1]) ((huniq x₅).mpr rfl)
  exact ⟨x₅, hx_mem, huniq, hy_pos, hvf⟩

/-- **Table 4 (`paramS2`, `E₆^I`)**: `paramS2.polyR` has a unique real root `x₆`, satisfying
`x₆ ∈ Set.Ioo (57 : ℝ) 58`, `0 < paramS2.eqSixZ x₆`, and
`paramS2.vectorField (paramS2.eqSix x₆) = 0`. -/
theorem exists_unique_root_polyR_paramS2 :
    ∃ x₆ ∈ Set.Ioo (57 : ℝ) 58,
      (∀ x : ℝ, paramS2.polyR.eval x = 0 ↔ x = x₆) ∧
      0 < paramS2.eqSixZ x₆ ∧ paramS2.vectorField (paramS2.eqSix x₆) = 0 := by
  have hP := paramS2_isBiological.isPositive
  obtain ⟨x₆, hx_mem, huniq⟩ := cubic_unique_root_Ioo_of_quotient (f := paramS2.polyR)
    (a₃ := 3 / 8000) (a₂ := -(10921 / 500000)) (a₁ := 2533 / 50000) (a₀ := -(9 / 4))
    (r_lo := 57) (r_hi := 58) (Bmax := 1 / 1000) (fun x ↦ by rw [eval_polyR_S2]; ring)
    (by norm_num) (by norm_num) (by norm_num) (by rw [eval_polyR_S2]; norm_num)
    (by rw [eval_polyR_S2]; norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hz_pos, hvf⟩ := eqSix_pos_and_vf hP (by linarith [hx_mem.1]) ((huniq x₆).mpr rfl)
  exact ⟨x₆, hx_mem, huniq, hz_pos, hvf⟩

/-- **Table 4 (`paramS2`, `polyP`)**: `paramS2.polyP` has exactly two real roots in `(-41, -40)` and
`(59, 60)`. -/
theorem exists_two_roots_polyP_paramS2 :
    ∃ r₁ ∈ Set.Ioo (-41 : ℝ) (-40), ∃ r₂ ∈ Set.Ioo (59 : ℝ) 60,
      ∀ x : ℝ, paramS2.polyP.eval x = 0 ↔ x = r₁ ∨ x = r₂ :=
  quartic_two_roots_Ioo_of_quotient (f := paramS2.polyP)
    (A₄ := 2633907 / 4000000000) (A₃ := -(5012013 / 400000000))
    (A₂ := -(1507320979 / 1000000000)) (A₁ := -(31767347 / 100000000))
    (A₀ := -(32374287 / 200000)) (r₁_lo := -41) (r₁_hi := -40) (r₂_lo := 59) (r₂_hi := 60)
    (Bmax := 1 / 100) (fun x ↦ by rw [eval_polyP_S2]; ring) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [eval_polyP_S2]; norm_num) (by rw [eval_polyP_S2]; norm_num)
    (by rw [eval_polyP_S2]; norm_num) (by rw [eval_polyP_S2]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Table 4 (`paramS2`, no coexistence equilibria)**: for `paramS2`, `paramS2.eqCoexistY x < 0`
for every `x ≥ 0`, so `paramS2.vectorField` has no equilibria in `posOrthant`. -/
theorem no_coexist_posOrthant_paramS2 :
    (∀ x ≥ (0 : ℝ), paramS2.eqCoexistY x < 0) ∧
      ∀ s ∈ posOrthant, paramS2.vectorField s ≠ 0 := by
  have hy_neg : ∀ x ≥ (0 : ℝ), paramS2.eqCoexistY x < 0 := fun x hx ↦ by
    rw [LeslieGowerParams.eqCoexistY_def]
    refine div_neg_of_neg_of_pos ?_ (mul_pos paramS2_isBiological.theta_pos ?_)
    · simp only [paramS2_a₂, paramS2_a₃, paramS2_c₂, paramS2_c₃, paramS2_k₂, paramS2_theta]
      linarith
    · simp only [paramS2_c₂, paramS2_c₃, paramS2_k₂, paramS2_theta]; linarith
  refine ⟨hy_neg, fun s hs hvf ↦ ?_⟩
  rcases paramS2.vectorField_eq_zero_classify_of_a₂_ne_a₃ paramS2_isBiological.isPositive
      (by simp only [paramS2_a₂, paramS2_a₃]; norm_num)
      (posOrthant_subset_nonnegOrthant hs) hvf with
      rfl | rfl | rfl | ⟨_, rfl⟩ | rfl | ⟨_, hs_eq, _⟩ | ⟨_, hs_eq, _⟩ | ⟨hx, _, hs_eq, _⟩
  · exact (hs 0).ne' rfl
  · exact (hs 0).ne' rfl
  · exact (hs 0).ne' rfl
  · exact (hs 0).ne' rfl
  · exact (hs 1).ne' rfl
  · rw [hs_eq] at hs; exact (hs 2).ne' rfl
  · rw [hs_eq] at hs; exact (hs 1).ne' rfl
  · have hs1 : 0 < s 1 := hs 1
    rw [hs_eq, LeslieGowerParams.eqCoexist_apply_one] at hs1
    exact absurd (hy_neg (s 0) hx.le) (not_lt_of_ge hs1.le)

/-! ### 6. Parameter Set `S₃` Root Classification and Feasibility (Table 5) -/

/-- For parameter set `paramS3`, `E₃` is strictly positive in its predator coordinates. -/
theorem eqThree_mem_posPredator_paramS3 :
    0 < paramS3.eqThreeY ∧ 0 < paramS3.eqThreeZ ∧ paramS3.eqThree ∈ nonnegOrthant :=
  paramS3.eqThree_pos_of_cond_sharp
    (by simp only [paramS3_a₂, paramS3_a₃, paramS3_c₂, paramS3_c₃, paramS3_k₂, paramS3_theta]
        norm_num)
    (by simp only [paramS3_a₂, paramS3_a₃, paramS3_c₂, paramS3_c₃, paramS3_k₂, paramS3_theta]
        norm_num)
    paramS3_isBiological.theta_pos
    (by simp only [paramS3_c₂, paramS3_c₃, paramS3_k₂, paramS3_theta]; norm_num)

/-- **Section 3.3 / Table 5 (`paramS3`, `E₅`)**: `paramS3.polyQ` has exactly three real roots,
lying in `(-15166, -15165)` (infeasible), `(-92, -91)` (infeasible), and
`(35 / 100, 36 / 100)` (feasible `E₅^I`). -/
theorem exists_three_roots_polyQ_paramS3 :
    ∃ r₁ ∈ Set.Ioo (-15166 : ℝ) (-15165), ∃ r₂ ∈ Set.Ioo (-92 : ℝ) (-91),
      ∃ x₅ ∈ Set.Ioo (35 / 100 : ℝ) (36 / 100),
      r₁ < r₂ ∧ r₂ < x₅ ∧
      (∀ x : ℝ, paramS3.polyQ.eval x = 0 ↔ x = r₁ ∨ x = r₂ ∨ x = x₅) ∧
      0 < paramS3.eqFiveY x₅ ∧ paramS3.vectorField (paramS3.eqFive x₅) = 0 := by
  have hP := paramS3_isBiological.isPositive
  obtain ⟨r₁, hr₁, r₂, hr₂, x₅, hx₅, h12, h23, huniq⟩ := cubic_three_roots_of_Ioo
    (polyQ_natDegree_le paramS3) (polyQ_ne_zero hP) (-15166) (-15165) (-92) (-91)
    (35 / 100) (36 / 100) (by norm_num) (by norm_num)
    (root_Ioo_of_neg_pos (by norm_num)
      (by rw [eval_polyQ_S3]; norm_num) (by rw [eval_polyQ_S3]; norm_num))
    (root_Ioo_of_pos_neg (by norm_num)
      (by rw [eval_polyQ_S3]; norm_num) (by rw [eval_polyQ_S3]; norm_num))
    (root_Ioo_of_neg_pos (by norm_num)
      (by rw [eval_polyQ_S3]; norm_num) (by rw [eval_polyQ_S3]; norm_num))
  obtain ⟨hy_pos, hvf⟩ := eqFive_pos_and_vf hP (by linarith [hx₅.1])
    ((huniq x₅).mpr (Or.inr (Or.inr rfl)))
  exact ⟨r₁, hr₁, r₂, hr₂, x₅, hx₅, h12, h23, huniq, hy_pos, hvf⟩

/-- **Section 3.3 / Table 5 (`paramS3`, `E₆`)**: `paramS3.polyR` has exactly three real roots, all
strictly positive and yielding feasible equilibria `E₆^II`, `E₆^III`, and `E₆^I` in
`(26 / 10, 27 / 10)`, `(301 / 10, 302 / 10)`, and `(6244, 6245)`. -/
theorem exists_three_roots_polyR_paramS3 :
    ∃ x₆₂ ∈ Set.Ioo (26 / 10 : ℝ) (27 / 10), ∃ x₆₃ ∈ Set.Ioo (301 / 10 : ℝ) (302 / 10),
      ∃ x₆₁ ∈ Set.Ioo (6244 : ℝ) 6245,
      x₆₂ < x₆₃ ∧ x₆₃ < x₆₁ ∧
      (∀ x : ℝ, paramS3.polyR.eval x = 0 ↔ x = x₆₂ ∨ x = x₆₃ ∨ x = x₆₁) ∧
      (0 < paramS3.eqSixZ x₆₂ ∧ paramS3.vectorField (paramS3.eqSix x₆₂) = 0) ∧
      (0 < paramS3.eqSixZ x₆₃ ∧ paramS3.vectorField (paramS3.eqSix x₆₃) = 0) ∧
      (0 < paramS3.eqSixZ x₆₁ ∧ paramS3.vectorField (paramS3.eqSix x₆₁) = 0) := by
  have hP := paramS3_isBiological.isPositive
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h23, huniq⟩ := cubic_three_roots_of_Ioo
    (polyR_natDegree_le paramS3) (polyR_ne_zero hP) (26 / 10) (27 / 10) (301 / 10) (302 / 10)
    6244 6245 (by norm_num) (by norm_num)
    (root_Ioo_of_neg_pos (by norm_num)
      (by rw [eval_polyR_S3]; norm_num) (by rw [eval_polyR_S3]; norm_num))
    (root_Ioo_of_pos_neg (by norm_num)
      (by rw [eval_polyR_S3]; norm_num) (by rw [eval_polyR_S3]; norm_num))
    (root_Ioo_of_neg_pos (by norm_num)
      (by rw [eval_polyR_S3]; norm_num) (by rw [eval_polyR_S3]; norm_num))
  exact ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h23, huniq,
    eqSix_pos_and_vf hP (by linarith [hx₁.1]) ((huniq x₁).mpr (Or.inl rfl)),
    eqSix_pos_and_vf hP (by linarith [hx₂.1]) ((huniq x₂).mpr (Or.inr (Or.inl rfl))),
    eqSix_pos_and_vf hP (by linarith [hx₃.1]) ((huniq x₃).mpr (Or.inr (Or.inr rfl)))⟩

/-- **Section 3.3 / Table 5 (`paramS3`, `E_*`)**: `paramS3.polyP` has exactly four distinct real
roots: `-66 < r₁ < -65` (infeasible), `599/1000 < x₁ < 6/10` (`E_*^I ∈ posOrthant`),
`736/10 < x₂ < 737/10` (`E_*^II ∈ posOrthant`), and `9933 < r₄ < 9934` (infeasible with
`eqCoexistY r₄ < 0`). -/
theorem exists_four_roots_polyP_paramS3 :
    ∃ r₁ ∈ Set.Ioo (-66 : ℝ) (-65), ∃ x₁ ∈ Set.Ioo (599 / 1000 : ℝ) (6 / 10),
      ∃ x₂ ∈ Set.Ioo (736 / 10 : ℝ) (737 / 10), ∃ r₄ ∈ Set.Ioo (9933 : ℝ) 9934,
      r₁ < x₁ ∧ x₁ < x₂ ∧ x₂ < r₄ ∧
      (∀ x : ℝ, paramS3.polyP.eval x = 0 ↔ x = r₁ ∨ x = x₁ ∨ x = x₂ ∨ x = r₄) ∧
      (paramS3.eqCoexist x₁ ∈ posOrthant ∧ paramS3.vectorField (paramS3.eqCoexist x₁) = 0) ∧
      (paramS3.eqCoexist x₂ ∈ posOrthant ∧ paramS3.vectorField (paramS3.eqCoexist x₂) = 0) ∧
      paramS3.eqCoexistY r₄ < 0 := by
  have hP := paramS3_isBiological.isPositive
  obtain ⟨r₁, hr₁, x₁, hx₁, x₂, hx₂, r₄, hr₄, h12, h23, h34, huniq⟩ := quartic_four_roots_of_Ioo
    (polyP_natDegree_le paramS3) (polyP_ne_zero hP) (-66) (-65) (599 / 1000) (6 / 10)
    (736 / 10) (737 / 10) 9933 9934 (by norm_num) (by norm_num) (by norm_num)
    (root_Ioo_of_pos_neg (by norm_num)
      (by rw [eval_polyP_S3]; norm_num) (by rw [eval_polyP_S3]; norm_num))
    (root_Ioo_of_neg_pos (by norm_num)
      (by rw [eval_polyP_S3]; norm_num) (by rw [eval_polyP_S3]; norm_num))
    (root_Ioo_of_pos_neg (by norm_num)
      (by rw [eval_polyP_S3]; norm_num) (by rw [eval_polyP_S3]; norm_num))
    (root_Ioo_of_neg_pos (by norm_num)
      (by rw [eval_polyP_S3]; norm_num) (by rw [eval_polyP_S3]; norm_num))
  have mk_coex {x : ℝ} (hx_pos : 0 < x) (hx_hi : x < 74) (hr : paramS3.polyP.eval x = 0) :=
    eqCoexist_pos_and_vf hP hx_pos
      (by simp only [paramS3_theta, paramS3_k₂, paramS3_c₂, paramS3_c₃]; linarith)
      (by simp only [paramS3_a₂, paramS3_a₃, paramS3_c₂, paramS3_c₃, paramS3_k₂, paramS3_theta]
          linarith)
      (by simp only [paramS3_a₂, paramS3_a₃, paramS3_c₂, paramS3_c₃, paramS3_k₂, paramS3_theta]
          linarith)
      hr
  have hy₄_neg : paramS3.eqCoexistY r₄ < 0 := by
    rw [LeslieGowerParams.eqCoexistY_def]
    refine div_neg_of_neg_of_pos ?_ (mul_pos hP.theta_pos ?_)
    · simp only [paramS3_a₂, paramS3_a₃, paramS3_c₂, paramS3_c₃, paramS3_k₂, paramS3_theta]
      linarith [hr₄.1]
    · simp only [paramS3_c₂, paramS3_c₃, paramS3_k₂, paramS3_theta]; linarith [hr₄.1]
  exact ⟨r₁, hr₁, x₁, hx₁, x₂, hx₂, r₄, hr₄, h12, h23, h34, huniq,
    mk_coex (by linarith [hx₁.1]) (by linarith [hx₁.2]) ((huniq x₁).mpr (Or.inr (Or.inl rfl))),
    mk_coex (by linarith [hx₂.1]) (by linarith [hx₂.2])
      ((huniq x₂).mpr (Or.inr (Or.inr (Or.inl rfl)))),
    hy₄_neg⟩

/-! ### 7. Parameter Set `S₄` Root Classification and Feasibility (Table 6) -/

/-- For parameter set `paramS4`, `E₃` is strictly positive in its predator coordinates. -/
theorem eqThree_mem_posPredator_paramS4 :
    0 < paramS4.eqThreeY ∧ 0 < paramS4.eqThreeZ ∧ paramS4.eqThree ∈ nonnegOrthant :=
  paramS4.eqThree_pos_of_cond_sharp
    (by simp only [paramS4_a₂, paramS4_a₃, paramS4_c₂, paramS4_c₃, paramS4_k₂, paramS4_theta]
        norm_num)
    (by simp only [paramS4_a₂, paramS4_a₃, paramS4_c₂, paramS4_c₃, paramS4_k₂, paramS4_theta]
        norm_num)
    paramS4_isBiological.theta_pos
    (by simp only [paramS4_c₂, paramS4_c₃, paramS4_k₂, paramS4_theta]; norm_num)

/-- **Table 6 (`paramS4`, `E₅`)**: `paramS4.polyQ` has exactly three real roots, all strictly
positive and yielding feasible equilibria `E₅^I` in `(31/10, 32/10)`, `E₅^II` in `(411/10, 412/10)`,
and `E₅^III` in `(618, 619)`. -/
theorem exists_three_roots_polyQ_paramS4 :
    ∃ x₅₁ ∈ Set.Ioo (31 / 10 : ℝ) (32 / 10), ∃ x₅₂ ∈ Set.Ioo (411 / 10 : ℝ) (412 / 10),
      ∃ x₅₃ ∈ Set.Ioo (618 : ℝ) 619,
      x₅₁ < x₅₂ ∧ x₅₂ < x₅₃ ∧
      (∀ x : ℝ, paramS4.polyQ.eval x = 0 ↔ x = x₅₁ ∨ x = x₅₂ ∨ x = x₅₃) ∧
      (0 < paramS4.eqFiveY x₅₁ ∧ paramS4.vectorField (paramS4.eqFive x₅₁) = 0) ∧
      (0 < paramS4.eqFiveY x₅₂ ∧ paramS4.vectorField (paramS4.eqFive x₅₂) = 0) ∧
      (0 < paramS4.eqFiveY x₅₃ ∧ paramS4.vectorField (paramS4.eqFive x₅₃) = 0) := by
  have hP := paramS4_isBiological.isPositive
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h23, huniq⟩ := cubic_three_roots_of_Ioo
    (polyQ_natDegree_le paramS4) (polyQ_ne_zero hP) (31 / 10) (32 / 10) (411 / 10) (412 / 10)
    618 619 (by norm_num) (by norm_num)
    (root_Ioo_of_neg_pos (by norm_num)
      (by rw [eval_polyQ_S4]; norm_num) (by rw [eval_polyQ_S4]; norm_num))
    (root_Ioo_of_pos_neg (by norm_num)
      (by rw [eval_polyQ_S4]; norm_num) (by rw [eval_polyQ_S4]; norm_num))
    (root_Ioo_of_neg_pos (by norm_num)
      (by rw [eval_polyQ_S4]; norm_num) (by rw [eval_polyQ_S4]; norm_num))
  exact ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h23, huniq,
    eqFive_pos_and_vf hP (by linarith [hx₁.1]) ((huniq x₁).mpr (Or.inl rfl)),
    eqFive_pos_and_vf hP (by linarith [hx₂.1]) ((huniq x₂).mpr (Or.inr (Or.inl rfl))),
    eqFive_pos_and_vf hP (by linarith [hx₃.1]) ((huniq x₃).mpr (Or.inr (Or.inr rfl)))⟩

/-- **Table 6 (`paramS4`, `E₆^I`)**: `paramS4.polyR` has a unique real root `x₆`, satisfying
`x₆ ∈ Set.Ioo (798 : ℝ) 799`, `0 < paramS4.eqSixZ x₆`, and
`paramS4.vectorField (paramS4.eqSix x₆) = 0`. -/
theorem exists_unique_root_polyR_paramS4 :
    ∃ x₆ ∈ Set.Ioo (798 : ℝ) 799,
      (∀ x : ℝ, paramS4.polyR.eval x = 0 ↔ x = x₆) ∧
      0 < paramS4.eqSixZ x₆ ∧ paramS4.vectorField (paramS4.eqSix x₆) = 0 := by
  have hP := paramS4_isBiological.isPositive
  obtain ⟨x₆, hx_mem, huniq⟩ := cubic_unique_root_Ioo_of_quotient (f := paramS4.polyR)
    (a₃ := 1 / 400) (a₂ := -(49907 / 25000)) (a₁ := 497 / 500) (a₀ := -200)
    (r_lo := 798) (r_hi := 799) (Bmax := 1 / 500) (fun x ↦ by rw [eval_polyR_S4]; ring)
    (by norm_num) (by norm_num) (by norm_num) (by rw [eval_polyR_S4]; norm_num)
    (by rw [eval_polyR_S4]; norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hz_pos, hvf⟩ := eqSix_pos_and_vf hP (by linarith [hx_mem.1]) ((huniq x₆).mpr rfl)
  exact ⟨x₆, hx_mem, huniq, hz_pos, hvf⟩

/-- **Table 6 (`paramS4`, `E_*`)**: `paramS4.polyP` has exactly four distinct real roots:
`-273 < r₁ < -272` (infeasible), `327/100 < x₁ < 328/100` (`E_*^I ∈ posOrthant`),
`331/10 < x₃ < 332/10` (`E_*^III ∈ posOrthant`), and `756 < x₂ < 757` (`E_*^II ∈ posOrthant`). -/
theorem exists_four_roots_polyP_paramS4 :
    ∃ r₁ ∈ Set.Ioo (-273 : ℝ) (-272), ∃ x₁ ∈ Set.Ioo (327 / 100 : ℝ) (328 / 100),
      ∃ x₃ ∈ Set.Ioo (331 / 10 : ℝ) (332 / 10), ∃ x₂ ∈ Set.Ioo (756 : ℝ) 757,
      r₁ < x₁ ∧ x₁ < x₃ ∧ x₃ < x₂ ∧
      (∀ x : ℝ, paramS4.polyP.eval x = 0 ↔ x = r₁ ∨ x = x₁ ∨ x = x₃ ∨ x = x₂) ∧
      (paramS4.eqCoexist x₁ ∈ posOrthant ∧ paramS4.vectorField (paramS4.eqCoexist x₁) = 0) ∧
      (paramS4.eqCoexist x₃ ∈ posOrthant ∧ paramS4.vectorField (paramS4.eqCoexist x₃) = 0) ∧
      (paramS4.eqCoexist x₂ ∈ posOrthant ∧ paramS4.vectorField (paramS4.eqCoexist x₂) = 0) := by
  have hP := paramS4_isBiological.isPositive
  obtain ⟨r₁, hr₁, x₁, hx₁, x₃, hx₃, x₂, hx₂, h12, h23, h34, huniq⟩ := quartic_four_roots_of_Ioo
    (polyP_natDegree_le paramS4) (polyP_ne_zero hP) (-273) (-272) (327 / 100) (328 / 100)
    (331 / 10) (332 / 10) 756 757 (by norm_num) (by norm_num) (by norm_num)
    (root_Ioo_of_pos_neg (by norm_num)
      (by rw [eval_polyP_S4]; norm_num) (by rw [eval_polyP_S4]; norm_num))
    (root_Ioo_of_neg_pos (by norm_num)
      (by rw [eval_polyP_S4]; norm_num) (by rw [eval_polyP_S4]; norm_num))
    (root_Ioo_of_pos_neg (by norm_num)
      (by rw [eval_polyP_S4]; norm_num) (by rw [eval_polyP_S4]; norm_num))
    (root_Ioo_of_neg_pos (by norm_num)
      (by rw [eval_polyP_S4]; norm_num) (by rw [eval_polyP_S4]; norm_num))
  have mk_coex {x : ℝ} (hx_pos : 0 < x) (hx_hi : x < 760) (hr : paramS4.polyP.eval x = 0) :=
    eqCoexist_pos_and_vf hP hx_pos
      (by simp only [paramS4_theta, paramS4_k₂, paramS4_c₂, paramS4_c₃]; linarith)
      (by simp only [paramS4_a₂, paramS4_a₃, paramS4_c₂, paramS4_c₃, paramS4_k₂, paramS4_theta]
          linarith)
      (by simp only [paramS4_a₂, paramS4_a₃, paramS4_c₂, paramS4_c₃, paramS4_k₂, paramS4_theta]
          linarith)
      hr
  exact ⟨r₁, hr₁, x₁, hx₁, x₃, hx₃, x₂, hx₂, h12, h23, h34, huniq,
    mk_coex (by linarith [hx₁.1]) (by linarith [hx₁.2]) ((huniq x₁).mpr (Or.inr (Or.inl rfl))),
    mk_coex (by linarith [hx₃.1]) (by linarith [hx₃.2])
      ((huniq x₃).mpr (Or.inr (Or.inr (Or.inl rfl)))),
    mk_coex (by linarith [hx₂.1]) (by linarith [hx₂.2])
      ((huniq x₂).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩

end Papers.arxiv_1706_09144
