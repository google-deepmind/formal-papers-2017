module

public import Papers.arxiv_1708_03600.Defs

import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

/-!
# Order-Three Symmetric Toeplitz Determinants for $q$-Bounded Turning Functions

This module formalizes the order-three symmetric Toeplitz determinant estimates in Section 3 of
Nanjundan Magesh, Şahsene Altınkaya, and Sibel Yalçın, *"Construction of Toeplitz Matrices whose
elements are the coefficients of univalent functions associated with $q$-derivative operator"*
(`arXiv:1708.03600v1`), together with exact sharpness witnesses on
`Papers.arxiv_1708_03600.qBoundedTurningExtremal`, standing-assumption-compliant counterexamples to
the printed bounds for every $0 < q < 1$, and the real-$a_2$ specialization under which the printed
bound for $T_3(1)$ holds:

1. **Equations `(3.5)`, `(3.6)`, and Theorem 3.3 (`|T_3(2)|`)**: sharp repaired estimates for
   `|a_2 - a_4|`, `|a_2^2 - 2 a_3^2 + a_2 a_4|`, and `|T_3(2)|` for every $f \in R(q)$ with
   $0 < q < 1$, proved via `Complex.IsNormalizedCaratheodory.exists_coeff_one_two_three_repr`,
   exact equality on `Papers.arxiv_1708_03600.qBoundedTurningExtremal q`, and counterexamples
   refuting the printed bounds for all $0 < q < 1$.
2. **Theorem 3.4 (`|T_3(1)|`) and its real-$a_2$ specialization**: the sharp repaired bound for
   `|T_3(1)|` across all $f \in R(q)$ ($0 < q < 1$), proved via
   `Complex.IsNormalizedCaratheodory.exists_coeff_one_two_repr`, exact equality on
   `Papers.arxiv_1708_03600.qBoundedTurningExtremal q`, the real-$a_2$ specialization
   (`(taylorCoeff f 2).im = 0`) recovering the printed bound `1 + 4 / (1 + q + q ^ 2) ^ 2`, and
   counterexamples refuting the unrestricted printed bound for all $0 < q < 1$.

## Main declarations

All declarations below live in `namespace Papers.arxiv_1708_03600`:

- `IsQBoundedTurning.norm_taylorCoeff_two_sub_four_le`,
  `IsQBoundedTurning.norm_quadFactor_three_two_le`,
  `IsQBoundedTurning.norm_symmetricToeplitzDet_three_two_le`: sharp repaired estimates for
  `|a_2 - a_4|`, `|a_2^2 - 2 a_3^2 + a_2 a_4|`, and `|T_3(2)|` on $R(q)$ ($0 < q < 1$).
- `norm_taylorCoeff_two_sub_four_qBoundedTurningExtremal`,
  `norm_quadFactor_three_two_qBoundedTurningExtremal`,
  `norm_symmetricToeplitzDet_three_two_qBoundedTurningExtremal`: exact sharpness of the three
  repaired bounds on `qBoundedTurningExtremal q` for $0 < q$.
- `gt_printed_bound_two_sub_four_qBoundedTurningExtremal`,
  `gt_printed_bound_quadFactor_three_two_qBoundedTurningExtremal`,
  `gt_printed_bound_three_two_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_taylorCoeff_two_sub_four_le_printed`,
  `not_forall_isQBoundedTurning_norm_quadFactor_three_two_le_printed`,
  `not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_three_two_le_printed`:
  standing-assumption-compliant counterexamples for all $0 < q < 1$.
- `IsQBoundedTurning.norm_symmetricToeplitzDet_three_one_le`,
  `norm_symmetricToeplitzDet_three_one_qBoundedTurningExtremal`,
  `IsQBoundedTurning.norm_symmetricToeplitzDet_three_one_le_of_im_zero`,
  `gt_printed_bound_three_one_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_three_one_le_printed`:
  sharp repaired bound for `|T_3(1)|`, exact extremal attainment, real-$a_2$ specialization, and
  standing-assumption-compliant counterexamples for all $0 < q < 1$.

## Source correspondence

In `main.tex` (`arXiv:1708.03600v1`), under `namespace Papers.arxiv_1708_03600`:
- Section 3, Eq. `(3.5)` (lines 373–385):
  `IsQBoundedTurning.norm_taylorCoeff_two_sub_four_le`,
  `norm_taylorCoeff_two_sub_four_qBoundedTurningExtremal`,
  `gt_printed_bound_two_sub_four_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_taylorCoeff_two_sub_four_le_printed`.
- Section 3, Eq. `(3.6)` (lines 386–391):
  `IsQBoundedTurning.norm_quadFactor_three_two_le`,
  `norm_quadFactor_three_two_qBoundedTurningExtremal`,
  `gt_printed_bound_quadFactor_three_two_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_quadFactor_three_two_le_printed`.
- Section 3, Theorem 3.3 (`|T_3(2)|`, lines 363–398):
  `IsQBoundedTurning.norm_symmetricToeplitzDet_three_two_le`,
  `norm_symmetricToeplitzDet_three_two_qBoundedTurningExtremal`,
  `gt_printed_bound_three_two_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_three_two_le_printed`.
- Section 3, Theorem 3.4 (`|T_3(1)|`, lines 400–434):
  `IsQBoundedTurning.norm_symmetricToeplitzDet_three_one_le`,
  `norm_symmetricToeplitzDet_three_one_qBoundedTurningExtremal`,
  `IsQBoundedTurning.norm_symmetricToeplitzDet_three_one_le_of_im_zero`,
  `gt_printed_bound_three_one_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_three_one_le_printed`.

## Formalization notes

- In Section 3 (Eqs. `(3.5)`–`(3.6)` and Theorems 3.3–3.4, lines 363–434 of `main.tex`),
  several statement discrepancies arise from assuming without loss of generality that `p_1 ∈ [0, 2]`
  for non-rotationally-invariant functionals, applying an unconjugated third-coefficient formula,
  and sign/coefficient slips in triangle-inequality expansions:
  1. For `(3.5)`, the printed bound `2 q^2 / [4]_q` is exceeded by
     `Papers.arxiv_1708_03600.qBoundedTurningExtremal q` for every $0 < q < 1$ (since $a_2$ and
     $a_4$ have opposite imaginary signs); the sharp bound is
     `2 / (1 + q) + 2 / (1 + q + q^2 + q^3)`.
  2. For `(3.6)`, the printed bound `8 / [3]_q^2` is exceeded by
     `Papers.arxiv_1708_03600.qBoundedTurningExtremal q` for every $0 < q < 1$; the sharp bound is
     `4 / (1 + q)^2 + 8 / (1 + q + q^2)^2 - 4 / ((1 + q) * (1 + q + q^2 + q^3))`.
  3. Consequently, for `|T_3(2)|`, the printed bound `16 q^2 / ([4]_q [3]_q^2)` is exceeded by
     `Papers.arxiv_1708_03600.qBoundedTurningExtremal q` for every $0 < q < 1$; the sharp bound is
     the product of the repaired `(3.5)` and `(3.6)` bounds.
  4. For `|T_3(1)|`, the printed bound `1 + 4 / [3]_q^2` is exceeded by
     `Papers.arxiv_1708_03600.qBoundedTurningExtremal q` for every $0 < q < 1$; the sharp bound is
     `1 + 8 / (1 + q)^2 + 16 / ((1 + q)^2 * (1 + q + q^2)) - 4 / (1 + q + q^2)^2`. When
     `(taylorCoeff f 2).im = 0`, the printed bound `1 + 4 / (1 + q + q^2)^2` holds.
-/

public section

namespace Papers.arxiv_1708_03600

open Complex

/-! ### Equations `(3.5)`, `(3.6)`, and the order-three Toeplitz determinant `T_3(2)` -/

section OrderThreeTwo

private lemma qBoundedTurningExtremal_coeffs_two_three_four {q : ℝ} (hq0 : 0 < q) :
    taylorCoeff (qBoundedTurningExtremal q) 2 = 2 * I / (1 + (q : ℂ)) ∧
      taylorCoeff (qBoundedTurningExtremal q) 3 =
        -(2 : ℂ) / (1 + (q : ℂ) + (q : ℂ) ^ 2) ∧
      taylorCoeff (qBoundedTurningExtremal q) 4 =
        -(2 * I) / (1 + (q : ℂ) + (q : ℂ) ^ 2 + (q : ℂ) ^ 3) := by
  have h2 := taylorCoeff_qBoundedTurningExtremal_of_two_le hq0 (n := 2) (by decide)
  have h3 := taylorCoeff_qBoundedTurningExtremal_of_two_le hq0 (n := 3) (by decide)
  have h4 := taylorCoeff_qBoundedTurningExtremal_of_two_le hq0 (n := 4) (by decide)
  rw [qInt_two] at h2
  rw [qInt_three] at h3
  rw [qInt_four] at h4
  refine ⟨?_, ?_, ?_⟩
  · simpa using h2
  · rw [h3, show (3 - 1 : ℕ) = 2 by rfl, I_sq]
    ring
  · rw [h4, show (4 - 1 : ℕ) = 3 by rfl, show I ^ 3 = -I by linear_combination I * I_sq]
    ring

private lemma quadFactor_real_bound {q s u : ℝ} (hq0 : 0 < q) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let d₂ := 1 + q
    let d₃ := 1 + q + q ^ 2
    let d₄ := 1 + q + q ^ 2 + q ^ 3
    let r := 1 - s ^ 2
    (4 / d₂ ^ 2) * s ^ 2 +
        (8 / d₃ ^ 2 - 4 / (d₂ * d₄)) * s ^ 4 +
        (16 / d₃ ^ 2 - 8 / (d₂ * d₄)) * s ^ 2 * r * u +
        (8 / d₃ ^ 2 * r + 4 / (d₂ * d₄) * s ^ 2) * r * u ^ 2 +
        (4 / (d₂ * d₄)) * s * r * (1 - u ^ 2) ≤
      4 / d₂ ^ 2 + 8 / d₃ ^ 2 - 4 / (d₂ * d₄) := by
  intro d₂ d₃ d₄ r
  have hd₂ : 0 < d₂ := by dsimp [d₂]; positivity
  have hd₃ : 0 < d₃ := by dsimp [d₃]; positivity
  have hd₄ : 0 < d₄ := by dsimp [d₄]; positivity
  have hd₂_lt_d₄ : d₂ < d₄ := by dsimp [d₂, d₄]; nlinarith [sq_nonneg q]
  have h243 : 0 < 2 * d₂ * d₄ - d₃ ^ 2 := by
    have heq : 2 * d₂ * d₄ - d₃ ^ 2 = 1 + 2 * q + q ^ 2 + 2 * q ^ 3 + q ^ 4 := by
      dsimp [d₂, d₃, d₄]
      ring
    rw [heq]
    positivity
  have h83_424 : 0 < 8 / d₃ ^ 2 - 4 / (d₂ * d₄) := by
    have heq : 8 / d₃ ^ 2 - 4 / (d₂ * d₄) =
        4 * (2 * d₂ * d₄ - d₃ ^ 2) / (d₂ * d₃ ^ 2 * d₄) := by
      field_simp [hd₂.ne', hd₃.ne', hd₄.ne']
      ring
    rw [heq]
    positivity
  have h42_424 : 0 ≤ 4 / d₂ ^ 2 - 4 / (d₂ * d₄) := by
    have heq : 4 / d₂ ^ 2 - 4 / (d₂ * d₄) = 4 * (d₄ - d₂) / (d₂ ^ 2 * d₄) := by
      field_simp [hd₂.ne', hd₄.ne']
    rw [heq]
    have hdiff : 0 < d₄ - d₂ := sub_pos.mpr hd₂_lt_d₄
    positivity
  have h83_4s24 : 0 ≤ 8 / d₃ ^ 2 - 4 * s / (d₂ * d₄) := by
    have hs_le : 4 * s / (d₂ * d₄) ≤ 4 / (d₂ * d₄) := by
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hd₂ hd₄).le
    linarith
  have hr : 0 ≤ r := by dsimp [r]; nlinarith
  have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have h1u_sq : 0 ≤ s ^ 2 * (1 - u) ^ 2 := by positivity
  have hterm1 : 0 ≤ (8 / d₃ ^ 2 - 4 * s / (d₂ * d₄)) * (1 - u ^ 2) := mul_nonneg h83_4s24 h1u2
  have hterm2 : 0 ≤ (8 / d₃ ^ 2 - 4 / (d₂ * d₄)) * s ^ 2 * (1 - u) ^ 2 := by
    rw [mul_assoc]
    exact mul_nonneg h83_424.le h1u_sq
  have hdiff_eq :
      (4 / d₂ ^ 2 + 8 / d₃ ^ 2 - 4 / (d₂ * d₄)) -
        ((4 / d₂ ^ 2) * s ^ 2 +
          (8 / d₃ ^ 2 - 4 / (d₂ * d₄)) * s ^ 4 +
          (16 / d₃ ^ 2 - 8 / (d₂ * d₄)) * s ^ 2 * r * u +
          (8 / d₃ ^ 2 * r + 4 / (d₂ * d₄) * s ^ 2) * r * u ^ 2 +
          (4 / (d₂ * d₄)) * s * r * (1 - u ^ 2)) =
        r * ((4 / d₂ ^ 2 - 4 / (d₂ * d₄)) +
          (8 / d₃ ^ 2 - 4 * s / (d₂ * d₄)) * (1 - u ^ 2) +
          (8 / d₃ ^ 2 - 4 / (d₂ * d₄)) * s ^ 2 * (1 - u) ^ 2) := by
    dsimp [r]
    ring
  have hdiff_nonneg :
      0 ≤ (4 / d₂ ^ 2 + 8 / d₃ ^ 2 - 4 / (d₂ * d₄)) -
        ((4 / d₂ ^ 2) * s ^ 2 +
          (8 / d₃ ^ 2 - 4 / (d₂ * d₄)) * s ^ 4 +
          (16 / d₃ ^ 2 - 8 / (d₂ * d₄)) * s ^ 2 * r * u +
          (8 / d₃ ^ 2 * r + 4 / (d₂ * d₄) * s ^ 2) * r * u ^ 2 +
          (4 / (d₂ * d₄)) * s * r * (1 - u ^ 2)) := by
    rw [hdiff_eq]
    exact mul_nonneg hr (add_nonneg (add_nonneg h42_424 hterm1) hterm2)
  linarith

/-- Sharp difference bound `‖a_2 - a_4‖ ≤ 2 / (1 + q) + 2 / (1 + q + q ^ 2 + q ^ 3)` for every
`q`-bounded turning function `f` with `0 < q < 1`. -/
theorem IsQBoundedTurning.norm_taylorCoeff_two_sub_four_le {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    ‖taylorCoeff f 2 - taylorCoeff f 4‖ ≤
      2 / (1 + q) + 2 / (1 + q + q ^ 2 + q ^ 3) := by
  have ha2 : ‖taylorCoeff f 2‖ ≤ 2 / (1 + q) := by
    simpa only [qInt_two] using hf.norm_taylorCoeff_le hq0 hq1 (n := 2) (by decide)
  have ha4 : ‖taylorCoeff f 4‖ ≤ 2 / (1 + q + q ^ 2 + q ^ 3) := by
    simpa only [qInt_four] using hf.norm_taylorCoeff_le hq0 hq1 (n := 4) (by decide)
  exact (norm_sub_le _ _).trans (add_le_add ha2 ha4)

/-- Sharp quadratic-factor bound
`‖a_2 ^ 2 - 2 a_3 ^ 2 + a_2 a_4‖ ≤ 4 / (1 + q) ^ 2 + 8 / (1 + q + q ^ 2) ^ 2 -
4 / ((1 + q) * (1 + q + q ^ 2 + q ^ 3))` for every `q`-bounded turning function `f` with
`0 < q < 1`. -/
theorem IsQBoundedTurning.norm_quadFactor_three_two_le {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    ‖taylorCoeff f 2 ^ 2 - 2 * taylorCoeff f 3 ^ 2 +
        taylorCoeff f 2 * taylorCoeff f 4‖ ≤
      4 / (1 + q) ^ 2 + 8 / (1 + q + q ^ 2) ^ 2 -
        4 / ((1 + q) * (1 + q + q ^ 2 + q ^ 3)) := by
  have hp : IsNormalizedCaratheodory (QCalculus.qDeriv (q : ℂ) f) :=
    hf.isNormalizedCaratheodory_qDeriv hq0 hq1
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hp₁, hp₂, hp₃⟩ := hp.exists_coeff_one_two_three_repr
  let d₂ : ℝ := 1 + q
  let d₃ : ℝ := 1 + q + q ^ 2
  let d₄ : ℝ := 1 + q + q ^ 2 + q ^ 3
  let s : ℝ := ‖t₁‖
  let u : ℝ := ‖t₂‖
  let r : ℝ := 1 - s ^ 2
  have hs0 : 0 ≤ s := norm_nonneg t₁
  have hu0 : 0 ≤ u := norm_nonneg t₂
  have hr : 0 ≤ r := by dsimp [r, s]; nlinarith
  have h1u2 : 0 ≤ 1 - u ^ 2 := by dsimp [u]; nlinarith
  have hd₂ : 0 < d₂ := by dsimp [d₂]; positivity
  have hd₃ : 0 < d₃ := by dsimp [d₃]; positivity
  have hd₄ : 0 < d₄ := by dsimp [d₄]; positivity
  have hd₂_ne : (d₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₂.ne'
  have hd₃_ne : (d₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₃.ne'
  have hd₄_ne : (d₄ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₄.ne'
  have ha₂ : taylorCoeff f 2 = (2 * t₁) / (d₂ : ℂ) := by
    rw [hf.taylorCoeff_two_eq_div hq0 hq1, taylorCoeff_one, hp₁]
    dsimp [d₂]
    push_cast
    rfl
  have ha₃ : taylorCoeff f 3 = (2 * t₁ ^ 2 + 2 * (r : ℂ) * t₂) / (d₃ : ℂ) := by
    rw [hf.taylorCoeff_three_eq_div hq0 hq1, taylorCoeff_two, hp₂]
    dsimp [d₃, r, s]
    push_cast
    rfl
  have ha₄ : taylorCoeff f 4 =
      (2 * t₁ ^ 3 + 4 * (r : ℂ) * t₁ * t₂ - 2 * (r : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
        2 * (r : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₃) / (d₄ : ℂ) := by
    rw [hf.taylorCoeff_four_eq_div hq0 hq1, taylorCoeff_three, hp₃]
    dsimp [d₄, r, s, u]
    push_cast
    rfl
  have hconj : t₁ * starRingEnd ℂ t₁ = (s : ℂ) ^ 2 := by
    dsimp [s]
    rw [mul_comm, Complex.conj_mul']
  have halg :
      taylorCoeff f 2 ^ 2 - 2 * taylorCoeff f 3 ^ 2 + taylorCoeff f 2 * taylorCoeff f 4 =
        ((4 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 -
          ((8 / d₃ ^ 2 - 4 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 4 -
          ((16 / d₃ ^ 2 - 8 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 2 * (r : ℂ) * t₂ -
          ((8 / d₃ ^ 2 * r + 4 / (d₂ * d₄) * s ^ 2 : ℝ) : ℂ) * (r : ℂ) * t₂ ^ 2 +
          ((4 / (d₂ * d₄) : ℝ) : ℂ) * t₁ * (r : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₃ := by
    rw [ha₂, ha₃, ha₄]
    push_cast
    field_simp [hd₂_ne, hd₃_ne, hd₄_ne]
    linear_combination -4 * (d₂ : ℂ) * (d₃ : ℂ) ^ 2 * (r : ℂ) * t₂ ^ 2 * hconj
  have h243 : 0 < 2 * d₂ * d₄ - d₃ ^ 2 := by
    have heq : 2 * d₂ * d₄ - d₃ ^ 2 = 1 + 2 * q + q ^ 2 + 2 * q ^ 3 + q ^ 4 := by
      dsimp [d₂, d₃, d₄]
      ring
    rw [heq]
    positivity
  have hcb_pos : 0 < 8 / d₃ ^ 2 - 4 / (d₂ * d₄) := by
    have heq : 8 / d₃ ^ 2 - 4 / (d₂ * d₄) =
        4 * (2 * d₂ * d₄ - d₃ ^ 2) / (d₂ * d₃ ^ 2 * d₄) := by
      field_simp [hd₂.ne', hd₃.ne', hd₄.ne']
      ring
    rw [heq]
    positivity
  have hcc_eq : 16 / d₃ ^ 2 - 8 / (d₂ * d₄) = 2 * (8 / d₃ ^ 2 - 4 / (d₂ * d₄)) := by ring
  have hcc_nonneg : 0 ≤ 16 / d₃ ^ 2 - 8 / (d₂ * d₄) := by rw [hcc_eq]; linarith
  have hca_nonneg : 0 ≤ 4 / d₂ ^ 2 := by positivity
  have hcd_nonneg : 0 ≤ 8 / d₃ ^ 2 * r + 4 / (d₂ * d₄) * s ^ 2 := by positivity
  have hce_nonneg : 0 ≤ 4 / (d₂ * d₄) := by positivity
  have htri :
      ‖taylorCoeff f 2 ^ 2 - 2 * taylorCoeff f 3 ^ 2 + taylorCoeff f 2 * taylorCoeff f 4‖ ≤
        (4 / d₂ ^ 2) * s ^ 2 +
          (8 / d₃ ^ 2 - 4 / (d₂ * d₄)) * s ^ 4 +
          (16 / d₃ ^ 2 - 8 / (d₂ * d₄)) * s ^ 2 * r * u +
          (8 / d₃ ^ 2 * r + 4 / (d₂ * d₄) * s ^ 2) * r * u ^ 2 +
          (4 / (d₂ * d₄)) * s * r * (1 - u ^ 2) := by
    rw [halg]
    have h1 := norm_add_le
      (((4 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 -
        ((8 / d₃ ^ 2 - 4 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 4 -
        ((16 / d₃ ^ 2 - 8 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 2 * (r : ℂ) * t₂ -
        ((8 / d₃ ^ 2 * r + 4 / (d₂ * d₄) * s ^ 2 : ℝ) : ℂ) * (r : ℂ) * t₂ ^ 2)
      (((4 / (d₂ * d₄) : ℝ) : ℂ) * t₁ * (r : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₃)
    have h2 := norm_sub_le
      (((4 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 -
        ((8 / d₃ ^ 2 - 4 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 4 -
        ((16 / d₃ ^ 2 - 8 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 2 * (r : ℂ) * t₂)
      (((8 / d₃ ^ 2 * r + 4 / (d₂ * d₄) * s ^ 2 : ℝ) : ℂ) * (r : ℂ) * t₂ ^ 2)
    have h3 := norm_sub_le
      (((4 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 -
        ((8 / d₃ ^ 2 - 4 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 4)
      (((16 / d₃ ^ 2 - 8 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 2 * (r : ℂ) * t₂)
    have h4 := norm_sub_le
      (((4 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2)
      (((8 / d₃ ^ 2 - 4 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 4)
    have hnorms :
        ‖((4 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2‖ = (4 / d₂ ^ 2) * s ^ 2 ∧
          ‖((8 / d₃ ^ 2 - 4 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 4‖ =
            (8 / d₃ ^ 2 - 4 / (d₂ * d₄)) * s ^ 4 ∧
          ‖((16 / d₃ ^ 2 - 8 / (d₂ * d₄) : ℝ) : ℂ) * t₁ ^ 2 * (r : ℂ) * t₂‖ =
            (16 / d₃ ^ 2 - 8 / (d₂ * d₄)) * s ^ 2 * r * u ∧
          ‖((8 / d₃ ^ 2 * r + 4 / (d₂ * d₄) * s ^ 2 : ℝ) : ℂ) * (r : ℂ) * t₂ ^ 2‖ =
            (8 / d₃ ^ 2 * r + 4 / (d₂ * d₄) * s ^ 2) * r * u ^ 2 ∧
          ‖((4 / (d₂ * d₄) : ℝ) : ℂ) * t₁ * (r : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * t₃‖ =
            (4 / (d₂ * d₄)) * s * r * (1 - u ^ 2) * ‖t₃‖ := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hca_nonneg,
        Real.norm_of_nonneg hcb_pos.le, Real.norm_of_nonneg hcc_nonneg,
        Real.norm_of_nonneg hcd_nonneg, Real.norm_of_nonneg hce_nonneg,
        Real.norm_of_nonneg hr, Real.norm_of_nonneg h1u2, s, u, and_self]
    have hlast : (4 / (d₂ * d₄)) * s * r * (1 - u ^ 2) * ‖t₃‖ ≤
        (4 / (d₂ * d₄)) * s * r * (1 - u ^ 2) :=
      mul_le_of_le_one_right (by positivity) ht₃
    linarith
  exact htri.trans (quadFactor_real_bound hq0 hs0 ht₁ hu0 ht₂)

/-- Sharp bound on the order-three symmetric Toeplitz determinant `‖T_3(2)‖` for every
`q`-bounded turning function `f` with `0 < q < 1`. -/
theorem IsQBoundedTurning.norm_symmetricToeplitzDet_three_two_le {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    ‖symmetricToeplitzDet f 3 2‖ ≤
      (2 / (1 + q) + 2 / (1 + q + q ^ 2 + q ^ 3)) *
        (4 / (1 + q) ^ 2 + 8 / (1 + q + q ^ 2) ^ 2 -
          4 / ((1 + q) * (1 + q + q ^ 2 + q ^ 3))) := by
  rw [symmetricToeplitzDet_three_two, norm_mul]
  exact mul_le_mul (hf.norm_taylorCoeff_two_sub_four_le hq0 hq1)
    (hf.norm_quadFactor_three_two_le hq0 hq1) (norm_nonneg _) (by positivity)

/-- Exact attainment of the difference bound `‖a_2 - a_4‖` on `qBoundedTurningExtremal q` for
every `0 < q`. -/
theorem norm_taylorCoeff_two_sub_four_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    ‖taylorCoeff (qBoundedTurningExtremal q) 2 - taylorCoeff (qBoundedTurningExtremal q) 4‖ =
      2 / (1 + q) + 2 / (1 + q + q ^ 2 + q ^ 3) := by
  obtain ⟨ha2, _, ha4⟩ := qBoundedTurningExtremal_coeffs_two_three_four hq0
  have hd2 : (1 + (q : ℂ)) ≠ 0 := by exact_mod_cast (show 0 < 1 + q by positivity).ne'
  have hd4 : (1 + (q : ℂ) + (q : ℂ) ^ 2 + (q : ℂ) ^ 3) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + q + q ^ 2 + q ^ 3 by positivity).ne'
  have hsub :
      taylorCoeff (qBoundedTurningExtremal q) 2 - taylorCoeff (qBoundedTurningExtremal q) 4 =
        ((2 / (1 + q) + 2 / (1 + q + q ^ 2 + q ^ 3) : ℝ) : ℂ) * I := by
    rw [ha2, ha4]
    push_cast
    field_simp [hd2, hd4]
    ring
  rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Exact attainment of the quadratic-factor bound `‖a_2 ^ 2 - 2 a_3 ^ 2 + a_2 a_4‖` on
`Papers.arxiv_1708_03600.qBoundedTurningExtremal q` for every `0 < q`. -/
theorem norm_quadFactor_three_two_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    ‖taylorCoeff (qBoundedTurningExtremal q) 2 ^ 2 -
        2 * taylorCoeff (qBoundedTurningExtremal q) 3 ^ 2 +
        taylorCoeff (qBoundedTurningExtremal q) 2 * taylorCoeff (qBoundedTurningExtremal q) 4‖ =
      4 / (1 + q) ^ 2 + 8 / (1 + q + q ^ 2) ^ 2 -
        4 / ((1 + q) * (1 + q + q ^ 2 + q ^ 3)) := by
  obtain ⟨ha2, ha3, ha4⟩ := qBoundedTurningExtremal_coeffs_two_three_four hq0
  have hd2 : (1 + (q : ℂ)) ≠ 0 := by exact_mod_cast (show 0 < 1 + q by positivity).ne'
  have hd3 : (1 + (q : ℂ) + (q : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + q + q ^ 2 by positivity).ne'
  have hd4 : (1 + (q : ℂ) + (q : ℂ) ^ 2 + (q : ℂ) ^ 3) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + q + q ^ 2 + q ^ 3 by positivity).ne'
  have hval :
      taylorCoeff (qBoundedTurningExtremal q) 2 ^ 2 -
          2 * taylorCoeff (qBoundedTurningExtremal q) 3 ^ 2 +
          taylorCoeff (qBoundedTurningExtremal q) 2 * taylorCoeff (qBoundedTurningExtremal q) 4 =
        -((4 / (1 + q) ^ 2 + 8 / (1 + q + q ^ 2) ^ 2 -
          4 / ((1 + q) * (1 + q + q ^ 2 + q ^ 3)) : ℝ) : ℂ) := by
    rw [ha2, ha3, ha4]
    push_cast
    field_simp [hd2, hd3, hd4]
    linear_combination 4 * (1 + (q : ℂ) + (q : ℂ) ^ 2) ^ 2 *
      (1 + (q : ℂ) + (q : ℂ) ^ 2 + (q : ℂ) ^ 3) * I_sq -
      4 * (1 + (q : ℂ)) * (1 + (q : ℂ) + (q : ℂ) ^ 2) ^ 2 * I_sq
  have hnonneg :
      0 ≤ 4 / (1 + q) ^ 2 + 8 / (1 + q + q ^ 2) ^ 2 -
        4 / ((1 + q) * (1 + q + q ^ 2 + q ^ 3)) := by
    have hsub :
        (4 / (1 + q) ^ 2 + 8 / (1 + q + q ^ 2) ^ 2 -
          4 / ((1 + q) * (1 + q + q ^ 2 + q ^ 3))) -
          8 / (1 + q + q ^ 2) ^ 2 =
          4 * (q ^ 2 + q ^ 3) / ((1 + q) ^ 2 * (1 + q + q ^ 2 + q ^ 3)) := by
      field_simp
      ring
    have hpos : 0 ≤ 4 * (q ^ 2 + q ^ 3) / ((1 + q) ^ 2 * (1 + q + q ^ 2 + q ^ 3)) := by
      positivity
    linarith [show 0 ≤ 8 / (1 + q + q ^ 2) ^ 2 by positivity]
  rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- Exact attainment of the `‖T_3(2)‖` bound on `qBoundedTurningExtremal q` for every
`0 < q`. -/
theorem norm_symmetricToeplitzDet_three_two_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    ‖symmetricToeplitzDet (qBoundedTurningExtremal q) 3 2‖ =
      (2 / (1 + q) + 2 / (1 + q + q ^ 2 + q ^ 3)) *
        (4 / (1 + q) ^ 2 + 8 / (1 + q + q ^ 2) ^ 2 -
          4 / ((1 + q) * (1 + q + q ^ 2 + q ^ 3))) := by
  rw [symmetricToeplitzDet_three_two, norm_mul,
    norm_taylorCoeff_two_sub_four_qBoundedTurningExtremal hq0,
    norm_quadFactor_three_two_qBoundedTurningExtremal hq0]

/-- For every `0 < q`, `qBoundedTurningExtremal q` strictly exceeds the bound
`2 * q ^ 2 / (1 + q + q ^ 2 + q ^ 3)` for `‖a_2 - a_4‖`. -/
theorem gt_printed_bound_two_sub_four_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    2 * q ^ 2 / (1 + q + q ^ 2 + q ^ 3) <
      ‖taylorCoeff (qBoundedTurningExtremal q) 2 - taylorCoeff (qBoundedTurningExtremal q) 4‖ := by
  rw [norm_taylorCoeff_two_sub_four_qBoundedTurningExtremal hq0]
  have hdiff :
      (2 / (1 + q) + 2 / (1 + q + q ^ 2 + q ^ 3)) - 2 * q ^ 2 / (1 + q + q ^ 2 + q ^ 3) =
        4 / (1 + q + q ^ 2 + q ^ 3) := by
    field_simp
    ring
  have hpos : 0 < 4 / (1 + q + q ^ 2 + q ^ 3) := by positivity
  linarith

/-- For every `0 < q`, `qBoundedTurningExtremal q` strictly exceeds the bound
`8 / (1 + q + q ^ 2) ^ 2` for `‖a_2 ^ 2 - 2 a_3 ^ 2 + a_2 a_4‖`. -/
theorem gt_printed_bound_quadFactor_three_two_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    8 / (1 + q + q ^ 2) ^ 2 <
      ‖taylorCoeff (qBoundedTurningExtremal q) 2 ^ 2 -
        2 * taylorCoeff (qBoundedTurningExtremal q) 3 ^ 2 +
        taylorCoeff (qBoundedTurningExtremal q) 2 * taylorCoeff (qBoundedTurningExtremal q) 4‖ := by
  rw [norm_quadFactor_three_two_qBoundedTurningExtremal hq0]
  have hdiff :
      (4 / (1 + q) ^ 2 + 8 / (1 + q + q ^ 2) ^ 2 -
        4 / ((1 + q) * (1 + q + q ^ 2 + q ^ 3))) -
        8 / (1 + q + q ^ 2) ^ 2 =
        4 * (q ^ 2 + q ^ 3) / ((1 + q) ^ 2 * (1 + q + q ^ 2 + q ^ 3)) := by
    field_simp
    ring
  have hpos : 0 < 4 * (q ^ 2 + q ^ 3) / ((1 + q) ^ 2 * (1 + q + q ^ 2 + q ^ 3)) := by positivity
  linarith

/-- For every `0 < q`, `qBoundedTurningExtremal q` strictly exceeds the bound
`16 * q ^ 2 / ((1 + q + q ^ 2 + q ^ 3) * (1 + q + q ^ 2) ^ 2)` for `‖T_3(2)‖`. -/
theorem gt_printed_bound_three_two_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    16 * q ^ 2 / ((1 + q + q ^ 2 + q ^ 3) * (1 + q + q ^ 2) ^ 2) <
      ‖symmetricToeplitzDet (qBoundedTurningExtremal q) 3 2‖ := by
  have h1 := gt_printed_bound_two_sub_four_qBoundedTurningExtremal hq0
  have h2 := gt_printed_bound_quadFactor_three_two_qBoundedTurningExtremal hq0
  have hprod :
      (2 * q ^ 2 / (1 + q + q ^ 2 + q ^ 3)) * (8 / (1 + q + q ^ 2) ^ 2) <
        ‖taylorCoeff (qBoundedTurningExtremal q) 2 - taylorCoeff (qBoundedTurningExtremal q) 4‖ *
          ‖taylorCoeff (qBoundedTurningExtremal q) 2 ^ 2 -
            2 * taylorCoeff (qBoundedTurningExtremal q) 3 ^ 2 +
            taylorCoeff (qBoundedTurningExtremal q) 2 *
              taylorCoeff (qBoundedTurningExtremal q) 4‖ :=
    mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  rw [← norm_mul, ← symmetricToeplitzDet_three_two] at hprod
  have hdiv :
      (2 * q ^ 2 / (1 + q + q ^ 2 + q ^ 3)) * (8 / (1 + q + q ^ 2) ^ 2) =
        16 * q ^ 2 / ((1 + q + q ^ 2 + q ^ 3) * (1 + q + q ^ 2) ^ 2) := by
    rw [div_mul_div_comm]
    ring
  rwa [hdiv] at hprod

/-- Counterexample showing that for every `0 < q < 1`, the bound
`‖a_2 - a_4‖ ≤ 2 * q ^ 2 / (1 + q + q ^ 2 + q ^ 3)` fails on `IsQBoundedTurning q`. -/
theorem not_forall_isQBoundedTurning_norm_taylorCoeff_two_sub_four_le_printed
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ∀ f : ℂ → ℂ, IsQBoundedTurning q f →
      ‖taylorCoeff f 2 - taylorCoeff f 4‖ ≤ 2 * q ^ 2 / (1 + q + q ^ 2 + q ^ 3) := by
  intro hall
  have hle := hall (qBoundedTurningExtremal q) (isQBoundedTurning_qBoundedTurningExtremal hq0 hq1)
  linarith [gt_printed_bound_two_sub_four_qBoundedTurningExtremal hq0]

/-- Counterexample showing that for every `0 < q < 1`, the bound `8 / (1 + q + q ^ 2) ^ 2` for
`‖a_2 ^ 2 - 2 a_3 ^ 2 + a_2 a_4‖` fails on `Papers.arxiv_1708_03600.IsQBoundedTurning q`. -/
theorem not_forall_isQBoundedTurning_norm_quadFactor_three_two_le_printed
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ∀ f : ℂ → ℂ, IsQBoundedTurning q f →
      ‖taylorCoeff f 2 ^ 2 - 2 * taylorCoeff f 3 ^ 2 +
        taylorCoeff f 2 * taylorCoeff f 4‖ ≤ 8 / (1 + q + q ^ 2) ^ 2 := by
  intro hall
  have hle := hall (qBoundedTurningExtremal q) (isQBoundedTurning_qBoundedTurningExtremal hq0 hq1)
  linarith [gt_printed_bound_quadFactor_three_two_qBoundedTurningExtremal hq0]

/-- Counterexample showing that for every `0 < q < 1`, the bound
`16 * q ^ 2 / ((1 + q + q ^ 2 + q ^ 3) * (1 + q + q ^ 2) ^ 2)` for `‖T_3(2)‖` fails on
`Papers.arxiv_1708_03600.IsQBoundedTurning q`. -/
theorem not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_three_two_le_printed
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ∀ f : ℂ → ℂ, IsQBoundedTurning q f →
      ‖symmetricToeplitzDet f 3 2‖ ≤
        16 * q ^ 2 / ((1 + q + q ^ 2 + q ^ 3) * (1 + q + q ^ 2) ^ 2) := by
  intro hall
  have hle := hall (qBoundedTurningExtremal q) (isQBoundedTurning_qBoundedTurningExtremal hq0 hq1)
  linarith [gt_printed_bound_three_two_qBoundedTurningExtremal hq0]

end OrderThreeTwo

/-! ### The order-three Toeplitz determinant `T_3(1)` and its real-`a_2` specialization -/

section OrderThreeOne

private lemma detThreeOne_real_bound {q s u : ℝ} (hq0 : 0 < q) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let d₂ := 1 + q
    let d₃ := 1 + q + q ^ 2
    let r := 1 - s ^ 2
    1 + (8 / d₂ ^ 2) * s ^ 2 +
        (16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2) * s ^ 4 +
        (16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2) * s ^ 2 * r * u +
        (4 / d₃ ^ 2) * r ^ 2 * u ^ 2 ≤
      1 + 8 / d₂ ^ 2 + 16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2 := by
  intro d₂ d₃ r
  have hd₂ : 0 < d₂ := by dsimp [d₂]; positivity
  have hd₃ : 0 < d₃ := by dsimp [d₃]; positivity
  have h23_2 : 0 < 2 * d₃ - d₂ ^ 2 := by
    have heq : 2 * d₃ - d₂ ^ 2 = 1 + q ^ 2 := by dsimp [d₂, d₃]; ring
    rw [heq]
    positivity
  have hc2_pos : 0 < 16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2 := by
    have heq : 16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2 =
        8 * (2 * d₃ - d₂ ^ 2) / (d₂ ^ 2 * d₃ ^ 2) := by
      field_simp [hd₂.ne', hd₃.ne']
      ring
    rw [heq]
    positivity
  have hr : 0 ≤ r := by dsimp [r]; nlinarith
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hstep1 :
      (16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2) * s ^ 2 * r * u ≤
        (16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2) * s ^ 2 * r :=
    mul_le_of_le_one_right (by positivity) hu1
  have hstep2 : (4 / d₃ ^ 2) * r ^ 2 * u ^ 2 ≤ (4 / d₃ ^ 2) * r ^ 2 :=
    mul_le_of_le_one_right (by positivity) hu2
  have hpoly :
      1 + (8 / d₂ ^ 2) * s ^ 2 +
          (16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2) * s ^ 4 +
          (16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2) * s ^ 2 * r +
          (4 / d₃ ^ 2) * r ^ 2 =
        (1 + 4 / d₃ ^ 2) +
          (8 / d₂ ^ 2 + 16 / (d₂ ^ 2 * d₃) - 16 / d₃ ^ 2) * s ^ 2 +
          (8 / d₃ ^ 2) * s ^ 4 := by
    dsimp [r]
    ring
  have hs2_coeff : 0 ≤ 8 / d₂ ^ 2 + 16 / (d₂ ^ 2 * d₃) - 16 / d₃ ^ 2 := by
    have hnum : 0 < 8 * d₃ ^ 2 + 16 * d₃ - 16 * d₂ ^ 2 := by
      have heq : 8 * d₃ ^ 2 + 16 * d₃ - 16 * d₂ ^ 2 =
          8 + 24 * q ^ 2 + 16 * q ^ 3 + 8 * q ^ 4 := by
        dsimp [d₂, d₃]
        ring
      rw [heq]
      positivity
    have heq : 8 / d₂ ^ 2 + 16 / (d₂ ^ 2 * d₃) - 16 / d₃ ^ 2 =
        (8 * d₃ ^ 2 + 16 * d₃ - 16 * d₂ ^ 2) / (d₂ ^ 2 * d₃ ^ 2) := by
      field_simp [hd₂.ne', hd₃.ne']
    rw [heq]
    positivity
  have hs2_le : s ^ 2 ≤ 1 := by nlinarith
  have hs4_le : s ^ 4 ≤ 1 := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg s]
  have hbound2 :
      (8 / d₂ ^ 2 + 16 / (d₂ ^ 2 * d₃) - 16 / d₃ ^ 2) * s ^ 2 ≤
        8 / d₂ ^ 2 + 16 / (d₂ ^ 2 * d₃) - 16 / d₃ ^ 2 :=
    mul_le_of_le_one_right hs2_coeff hs2_le
  have hbound4 : (8 / d₃ ^ 2) * s ^ 4 ≤ 8 / d₃ ^ 2 :=
    mul_le_of_le_one_right (by positivity) hs4_le
  have hrhs_eq :
      (1 + 4 / d₃ ^ 2) + (8 / d₂ ^ 2 + 16 / (d₂ ^ 2 * d₃) - 16 / d₃ ^ 2) + 8 / d₃ ^ 2 =
        1 + 8 / d₂ ^ 2 + 16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2 := by
    ring
  linarith

private lemma detThreeOne_real_im_zero_bound {q w : ℝ} (hq0 : 0 < q) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    let d₂ := 1 + q
    let d₃ := 1 + q + q ^ 2
    let c₁ := 16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2
    let c₂ := 16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2
    |1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2| + c₂ * w * (1 - w) + 4 / d₃ ^ 2 * (1 - w) ^ 2 ≤
      1 + 4 / d₃ ^ 2 := by
  intro d₂ d₃ c₁ c₂
  have hd₂ : 0 < d₂ := by dsimp [d₂]; positivity
  have hd₃ : 0 < d₃ := by dsimp [d₃]; positivity
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, abs_le]
  refine ⟨?_, ?_⟩
  · let A_num : ℝ := 16 * (1 + q ^ 2)
    let B_num : ℝ := -8 * (1 + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4)
    let disc_num : ℝ := 64 + 512 * q + 768 * q ^ 2 + 1536 * q ^ 3 + 1344 * q ^ 4 +
      1024 * q ^ 5 + 512 * q ^ 6 + 256 * q ^ 7 + 64 * q ^ 8
    have hA : 0 < A_num := by dsimp [A_num]; positivity
    have hdisc : 0 < disc_num := by dsimp [disc_num]; positivity
    have hid :
        4 * A_num * d₂ ^ 2 * d₃ ^ 2 *
          ((1 + 4 / d₃ ^ 2 - 4 / d₃ ^ 2 * (1 - w) ^ 2 - c₂ * w * (1 - w)) -
            (-(1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2))) =
          (2 * A_num * w + B_num) ^ 2 + disc_num := by
      dsimp [A_num, B_num, disc_num, c₁, c₂, d₂, d₃]
      field_simp [hd₂.ne', hd₃.ne']
      ring
    have hpos_mul : 0 < 4 * A_num * d₂ ^ 2 * d₃ ^ 2 := by positivity
    have hrhs_pos :
        0 < 4 * A_num * d₂ ^ 2 * d₃ ^ 2 *
          ((1 + 4 / d₃ ^ 2 - 4 / d₃ ^ 2 * (1 - w) ^ 2 - c₂ * w * (1 - w)) -
            (-(1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2))) := by
      rw [hid]
      linarith [sq_nonneg (2 * A_num * w + B_num)]
    have hdiff_pos :
        0 < (1 + 4 / d₃ ^ 2 - 4 / d₃ ^ 2 * (1 - w) ^ 2 - c₂ * w * (1 - w)) -
          (-(1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2)) :=
      (mul_pos_iff_of_pos_left hpos_mul).mp hrhs_pos
    linarith
  · have hid :
        (1 + 4 / d₃ ^ 2 - 4 / d₃ ^ 2 * (1 - w) ^ 2 - c₂ * w * (1 - w)) -
          (1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2) =
          w * (8 * (2 * q + 2 * q ^ 2 + 2 * q ^ 3 + q ^ 4) / (d₂ ^ 2 * d₃ ^ 2) +
            8 / d₃ ^ 2 * (1 - w)) := by
      dsimp [c₁, c₂, d₂, d₃]
      field_simp [hd₂.ne', hd₃.ne']
      ring
    have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
    have hnonneg :
        0 ≤ (1 + 4 / d₃ ^ 2 - 4 / d₃ ^ 2 * (1 - w) ^ 2 - c₂ * w * (1 - w)) -
          (1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2) := by
      rw [hid]
      positivity
    linarith

/-- Sharp bound on the order-three symmetric Toeplitz determinant `‖T_3(1)‖` for every
`q`-bounded turning function `f` with `0 < q < 1`. -/
theorem IsQBoundedTurning.norm_symmetricToeplitzDet_three_one_le {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    ‖symmetricToeplitzDet f 3 1‖ ≤
      1 + 8 / (1 + q) ^ 2 +
        16 / ((1 + q) ^ 2 * (1 + q + q ^ 2)) -
        4 / (1 + q + q ^ 2) ^ 2 := by
  rw [symmetricToeplitzDet_three_one_of_isNormalizedAnalytic hf.isNormalizedAnalytic]
  have hp : IsNormalizedCaratheodory (QCalculus.qDeriv (q : ℂ) f) :=
    hf.isNormalizedCaratheodory_qDeriv hq0 hq1
  obtain ⟨t₁, t₂, ht₁, ht₂, hp₁, hp₂⟩ := hp.exists_coeff_one_two_repr
  let d₂ : ℝ := 1 + q
  let d₃ : ℝ := 1 + q + q ^ 2
  let s : ℝ := ‖t₁‖
  let u : ℝ := ‖t₂‖
  let r : ℝ := 1 - s ^ 2
  have hs0 : 0 ≤ s := norm_nonneg t₁
  have hu0 : 0 ≤ u := norm_nonneg t₂
  have hr : 0 ≤ r := by dsimp [r, s]; nlinarith
  have hd₂ : 0 < d₂ := by dsimp [d₂]; positivity
  have hd₃ : 0 < d₃ := by dsimp [d₃]; positivity
  have hd₂_ne : (d₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₂.ne'
  have hd₃_ne : (d₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₃.ne'
  have ha₂ : taylorCoeff f 2 = (2 * t₁) / (d₂ : ℂ) := by
    rw [hf.taylorCoeff_two_eq_div hq0 hq1, taylorCoeff_one, hp₁]
    dsimp [d₂]
    push_cast
    rfl
  have ha₃ : taylorCoeff f 3 = (2 * t₁ ^ 2 + 2 * (r : ℂ) * t₂) / (d₃ : ℂ) := by
    rw [hf.taylorCoeff_three_eq_div hq0 hq1, taylorCoeff_two, hp₂]
    dsimp [d₃, r, s]
    push_cast
    rfl
  have halg :
      1 + 2 * taylorCoeff f 2 ^ 2 * (taylorCoeff f 3 - 1) - taylorCoeff f 3 ^ 2 =
        1 - ((8 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 +
          ((16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2 : ℝ) : ℂ) * t₁ ^ 4 +
          ((16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 * (r : ℂ) * t₂ -
          ((4 / d₃ ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ 2 * t₂ ^ 2 := by
    rw [ha₂, ha₃]
    push_cast
    field_simp [hd₂_ne, hd₃_ne]
    ring
  have h23_2 : 0 < 2 * d₃ - d₂ ^ 2 := by
    have heq : 2 * d₃ - d₂ ^ 2 = 1 + q ^ 2 := by dsimp [d₂, d₃]; ring
    rw [heq]
    positivity
  have hc2_pos : 0 < 16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2 := by
    have heq : 16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2 =
        8 * (2 * d₃ - d₂ ^ 2) / (d₂ ^ 2 * d₃ ^ 2) := by
      field_simp [hd₂.ne', hd₃.ne']
      ring
    rw [heq]
    positivity
  have hc1_eq :
      16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2 = (16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2) + 4 / d₃ ^ 2 := by
    ring
  have hc1_nonneg : 0 ≤ 16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2 := by
    rw [hc1_eq]
    have : 0 ≤ 4 / d₃ ^ 2 := by positivity
    linarith
  have h8_nonneg : 0 ≤ 8 / d₂ ^ 2 := by positivity
  have h4_nonneg : 0 ≤ 4 / d₃ ^ 2 := by positivity
  have htri :
      ‖1 + 2 * taylorCoeff f 2 ^ 2 * (taylorCoeff f 3 - 1) - taylorCoeff f 3 ^ 2‖ ≤
        1 + (8 / d₂ ^ 2) * s ^ 2 +
          (16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2) * s ^ 4 +
          (16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2) * s ^ 2 * r * u +
          (4 / d₃ ^ 2) * r ^ 2 * u ^ 2 := by
    rw [halg]
    have h1 := norm_sub_le
      (1 - ((8 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 +
        ((16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2 : ℝ) : ℂ) * t₁ ^ 4 +
        ((16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 * (r : ℂ) * t₂)
      (((4 / d₃ ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ 2 * t₂ ^ 2)
    have h2 := norm_add_le
      (1 - ((8 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 +
        ((16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2 : ℝ) : ℂ) * t₁ ^ 4)
      (((16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 * (r : ℂ) * t₂)
    have h3 := norm_add_le
      (1 - ((8 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2)
      (((16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2 : ℝ) : ℂ) * t₁ ^ 4)
    have h4 := norm_sub_le (1 : ℂ) (((8 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2)
    have hnorms :
        ‖((8 / d₂ ^ 2 : ℝ) : ℂ) * t₁ ^ 2‖ = (8 / d₂ ^ 2) * s ^ 2 ∧
          ‖((16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2 : ℝ) : ℂ) * t₁ ^ 4‖ =
            (16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2) * s ^ 4 ∧
          ‖((16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2 : ℝ) : ℂ) * t₁ ^ 2 * (r : ℂ) * t₂‖ =
            (16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2) * s ^ 2 * r * u ∧
          ‖((4 / d₃ ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ 2 * t₂ ^ 2‖ = (4 / d₃ ^ 2) * r ^ 2 * u ^ 2 := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h8_nonneg,
        Real.norm_of_nonneg hc1_nonneg, Real.norm_of_nonneg hc2_pos.le,
        Real.norm_of_nonneg h4_nonneg, Real.norm_of_nonneg hr, s, u, and_self]
    have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
    linarith
  exact htri.trans (detThreeOne_real_bound hq0 hs0 ht₁ hu0 ht₂)

/-- Exact attainment of the `‖T_3(1)‖` bound on `qBoundedTurningExtremal q` for every
`0 < q`. -/
theorem norm_symmetricToeplitzDet_three_one_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    ‖symmetricToeplitzDet (qBoundedTurningExtremal q) 3 1‖ =
      1 + 8 / (1 + q) ^ 2 +
        16 / ((1 + q) ^ 2 * (1 + q + q ^ 2)) -
        4 / (1 + q + q ^ 2) ^ 2 := by
  rw [symmetricToeplitzDet_three_one_of_isNormalizedAnalytic
    (isNormalizedAnalytic_qBoundedTurningExtremal hq0)]
  obtain ⟨ha2, ha3, _⟩ := qBoundedTurningExtremal_coeffs_two_three_four hq0
  have hd2 : (1 + (q : ℂ)) ≠ 0 := by exact_mod_cast (show 0 < 1 + q by positivity).ne'
  have hd3 : (1 + (q : ℂ) + (q : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + q + q ^ 2 by positivity).ne'
  have hval :
      1 + 2 * taylorCoeff (qBoundedTurningExtremal q) 2 ^ 2 *
          (taylorCoeff (qBoundedTurningExtremal q) 3 - 1) -
          taylorCoeff (qBoundedTurningExtremal q) 3 ^ 2 =
        ((1 + 8 / (1 + q) ^ 2 + 16 / ((1 + q) ^ 2 * (1 + q + q ^ 2)) -
          4 / (1 + q + q ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [ha2, ha3]
    push_cast
    field_simp [hd2, hd3]
    linear_combination -8 * (1 + (q : ℂ) + (q : ℂ) ^ 2) ^ 2 * I_sq -
      16 * (1 + (q : ℂ) + (q : ℂ) ^ 2) * I_sq
  have hnonneg :
      0 ≤ 1 + 8 / (1 + q) ^ 2 + 16 / ((1 + q) ^ 2 * (1 + q + q ^ 2)) -
        4 / (1 + q + q ^ 2) ^ 2 := by
    have hsub :
        16 / ((1 + q) ^ 2 * (1 + q + q ^ 2)) - 4 / (1 + q + q ^ 2) ^ 2 =
          4 * (3 + 2 * q + 3 * q ^ 2) / ((1 + q) ^ 2 * (1 + q + q ^ 2) ^ 2) := by
      field_simp
      ring
    have hpos : 0 ≤ 4 * (3 + 2 * q + 3 * q ^ 2) / ((1 + q) ^ 2 * (1 + q + q ^ 2) ^ 2) := by
      positivity
    linarith [show 0 ≤ 1 + 8 / (1 + q) ^ 2 by positivity]
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- Real-`a_2` specialization of the `‖T_3(1)‖` bound: when `f` is `q`-bounded turning
(`0 < q < 1`) and `(taylorCoeff f 2).im = 0`, `‖T_3(1)‖ ≤ 1 + 4 / (1 + q + q ^ 2) ^ 2`. -/
theorem IsQBoundedTurning.norm_symmetricToeplitzDet_three_one_le_of_im_zero {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {f : ℂ → ℂ} (hf : IsQBoundedTurning q f)
    (him : (taylorCoeff f 2).im = 0) :
    ‖symmetricToeplitzDet f 3 1‖ ≤ 1 + 4 / (1 + q + q ^ 2) ^ 2 := by
  rw [symmetricToeplitzDet_three_one_of_isNormalizedAnalytic hf.isNormalizedAnalytic]
  have hp : IsNormalizedCaratheodory (QCalculus.qDeriv (q : ℂ) f) :=
    hf.isNormalizedCaratheodory_qDeriv hq0 hq1
  obtain ⟨t₁, t₂, ht₁, ht₂, hp₁, hp₂⟩ := hp.exists_coeff_one_two_repr
  let d₂ : ℝ := 1 + q
  let d₃ : ℝ := 1 + q + q ^ 2
  have hd₂ : 0 < d₂ := by dsimp [d₂]; positivity
  have hd₃ : 0 < d₃ := by dsimp [d₃]; positivity
  have hd₂_ne : (d₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₂.ne'
  have hd₃_ne : (d₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₃.ne'
  have ha₂ : taylorCoeff f 2 = (2 * t₁) / (d₂ : ℂ) := by
    rw [hf.taylorCoeff_two_eq_div hq0 hq1, taylorCoeff_one, hp₁]
    dsimp [d₂]
    push_cast
    rfl
  have h2t₁ : 2 * t₁ = (d₂ : ℂ) * taylorCoeff f 2 := by
    rw [ha₂]
    field_simp [hd₂_ne]
  have ht₁_im : t₁.im = 0 := by
    have him2 := congrArg Complex.im h2t₁
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      Complex.ofReal_re, Complex.ofReal_im, him, mul_zero] at him2
    linarith
  have ht₁_re : t₁ = (t₁.re : ℂ) := by
    apply Complex.ext <;> simp [ht₁_im]
  let x : ℝ := t₁.re
  let w : ℝ := x ^ 2
  have hw0 : 0 ≤ w := sq_nonneg x
  have hw1 : w ≤ 1 := by
    have hnorm : ‖t₁‖ = |x| := by
      rw [ht₁_re, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |x| ≤ 1 := hnorm ▸ ht₁
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    dsimp [w]
    rw [hsq]
    nlinarith [abs_nonneg x]
  have hnorm_t₁_sq : ‖t₁‖ ^ 2 = w := by
    rw [ht₁_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have ha₃ : taylorCoeff f 3 = (2 * t₁ ^ 2 + 2 * ((1 - w : ℝ) : ℂ) * t₂) / (d₃ : ℂ) := by
    rw [hf.taylorCoeff_three_eq_div hq0 hq1, taylorCoeff_two, hp₂, hnorm_t₁_sq]
    dsimp [d₃]
    push_cast
    rfl
  let c₁ : ℝ := 16 / (d₂ ^ 2 * d₃) - 4 / d₃ ^ 2
  let c₂ : ℝ := 16 / (d₂ ^ 2 * d₃) - 8 / d₃ ^ 2
  have halg :
      1 + 2 * taylorCoeff f 2 ^ 2 * (taylorCoeff f 3 - 1) - taylorCoeff f 3 ^ 2 =
        ((1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2 : ℝ) : ℂ) +
          ((c₂ * w * (1 - w) : ℝ) : ℂ) * t₂ -
          ((4 / d₃ ^ 2 * (1 - w) ^ 2 : ℝ) : ℂ) * t₂ ^ 2 := by
    rw [ha₂, ha₃, ht₁_re]
    dsimp [c₁, c₂, w, x]
    push_cast
    field_simp [hd₂_ne, hd₃_ne]
    ring
  have hc2_pos : 0 < c₂ := by
    have h23_2 : 0 < 2 * d₃ - d₂ ^ 2 := by
      have heq : 2 * d₃ - d₂ ^ 2 = 1 + q ^ 2 := by dsimp [d₂, d₃]; ring
      rw [heq]
      positivity
    have heq : c₂ = 8 * (2 * d₃ - d₂ ^ 2) / (d₂ ^ 2 * d₃ ^ 2) := by
      dsimp [c₂]
      field_simp [hd₂.ne', hd₃.ne']
      ring
    rw [heq]
    positivity
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hcw_nonneg : 0 ≤ c₂ * w * (1 - w) := by positivity
  have h4w_nonneg : 0 ≤ 4 / d₃ ^ 2 * (1 - w) ^ 2 := by positivity
  have htri :
      ‖1 + 2 * taylorCoeff f 2 ^ 2 * (taylorCoeff f 3 - 1) - taylorCoeff f 3 ^ 2‖ ≤
        |1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2| + c₂ * w * (1 - w) + 4 / d₃ ^ 2 * (1 - w) ^ 2 := by
    rw [halg]
    have h1 := norm_sub_le
      (((1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2 : ℝ) : ℂ) + ((c₂ * w * (1 - w) : ℝ) : ℂ) * t₂)
      (((4 / d₃ ^ 2 * (1 - w) ^ 2 : ℝ) : ℂ) * t₂ ^ 2)
    have h2 := norm_add_le
      ((1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2 : ℝ) : ℂ)
      (((c₂ * w * (1 - w) : ℝ) : ℂ) * t₂)
    have hna : ‖((1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2 : ℝ) : ℂ)‖ =
        |1 - (8 / d₂ ^ 2) * w + c₁ * w ^ 2| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hnb : ‖((c₂ * w * (1 - w) : ℝ) : ℂ) * t₂‖ ≤ c₂ * w * (1 - w) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcw_nonneg]
      exact mul_le_of_le_one_right hcw_nonneg ht₂
    have hnc : ‖((4 / d₃ ^ 2 * (1 - w) ^ 2 : ℝ) : ℂ) * t₂ ^ 2‖ ≤ 4 / d₃ ^ 2 * (1 - w) ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h4w_nonneg]
      exact mul_le_of_le_one_right h4w_nonneg (by nlinarith [norm_nonneg t₂])
    linarith
  exact htri.trans (detThreeOne_real_im_zero_bound hq0 hw0 hw1)

/-- For every `0 < q`, `qBoundedTurningExtremal q` strictly exceeds the bound
`1 + 4 / (1 + q + q ^ 2) ^ 2` for `‖T_3(1)‖`. -/
theorem gt_printed_bound_three_one_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    1 + 4 / (1 + q + q ^ 2) ^ 2 < ‖symmetricToeplitzDet (qBoundedTurningExtremal q) 3 1‖ := by
  rw [norm_symmetricToeplitzDet_three_one_qBoundedTurningExtremal hq0]
  have hdiff :
      (1 + 8 / (1 + q) ^ 2 + 16 / ((1 + q) ^ 2 * (1 + q + q ^ 2)) -
        4 / (1 + q + q ^ 2) ^ 2) - (1 + 4 / (1 + q + q ^ 2) ^ 2) =
        8 * (2 + 2 * q + 4 * q ^ 2 + 2 * q ^ 3 + q ^ 4) /
          ((1 + q) ^ 2 * (1 + q + q ^ 2) ^ 2) := by
    field_simp
    ring
  have hpos :
      0 < 8 * (2 + 2 * q + 4 * q ^ 2 + 2 * q ^ 3 + q ^ 4) /
        ((1 + q) ^ 2 * (1 + q + q ^ 2) ^ 2) := by
    positivity
  linarith

/-- Counterexample showing that for every `0 < q < 1`, the bound `1 + 4 / (1 + q + q ^ 2) ^ 2` for
`‖T_3(1)‖` fails on `IsQBoundedTurning q` without a real-`a_2` assumption. -/
theorem not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_three_one_le_printed
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ∀ f : ℂ → ℂ, IsQBoundedTurning q f →
      ‖symmetricToeplitzDet f 3 1‖ ≤ 1 + 4 / (1 + q + q ^ 2) ^ 2 := by
  intro hall
  have hle := hall (qBoundedTurningExtremal q) (isQBoundedTurning_qBoundedTurningExtremal hq0 hq1)
  linarith [gt_printed_bound_three_one_qBoundedTurningExtremal hq0]

end OrderThreeOne

end Papers.arxiv_1708_03600
