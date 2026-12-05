module

public import Papers.arxiv_1708_03600.Defs

import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

/-!
# Second-Order Symmetric Toeplitz Determinants for $q$-Bounded Turning Functions

This module formalizes the third-order Carathéodory coefficient parameterization and the sharp
estimates for the second-order symmetric Toeplitz determinants $T_2(2)$ and $T_2(3)$ on the
$q$-bounded turning class $R(q)$ (`Papers.arxiv_1708_03600.IsQBoundedTurning q`) from Section 2 and
Section 3 of Nanjundan Magesh, Şahsene Altınkaya, and Sibel Yalçın, *"Construction of Toeplitz
Matrices whose elements are the coefficients of univalent functions associated with $q$-derivative
operator"* (`arXiv:1708.03600v1`):

1. **Third-order Carathéodory coefficient parameterization**: the general conjugated
   Libera–Złotkiewicz / Grenander–Szegő representation in terms of
   `Papers.arxiv_1708_03600.taylorCoeff`, its unconjugated specialization under
   `(taylorCoeff p 1).im = 0`, and explicit witnesses refuting the unconjugated representation on
   `Complex.IsNormalizedCaratheodory` without the real-part assumption.
2. **Sharp bound for `|T_2(2)|` on `R(q)`**: `‖symmetricToeplitzDet f 2 2‖ ≤ 4 / (1 + q)^2 + 4 /
   (1 + q + q^2)^2` (and its single-fraction equivalent), exact attainment on
   `Papers.arxiv_1708_03600.qBoundedTurningExtremal q`, and counterexamples for every `0 < q < 1`
   refuting the printed inequality.
3. **Sharp bound for `|T_2(3)|` on `R(q)`**: `‖symmetricToeplitzDet f 2 3‖ ≤ 4 / (1 + q + q^2)^2
   + 4 / (1 + q + q^2 + q^3)^2`, exact attainment on
   `Papers.arxiv_1708_03600.qBoundedTurningExtremal q`, and counterexamples for every `0 < q < 1`
   refuting both the printed theorem bound and the intermediate bound stated at the end of its
   proof.

## Main declarations

All declarations below live in `namespace Papers.arxiv_1708_03600`:

- `exists_taylorCoeff_two_three_repr_of_isNormalizedCaratheodory`,
  `exists_taylorCoeff_two_three_repr_of_im_zero`,
  `exists_isNormalizedCaratheodory_not_unconjugated_taylorCoeff_repr`,
  `not_forall_isNormalizedCaratheodory_unconjugated_taylorCoeff_repr`.
- `IsQBoundedTurning.norm_symmetricToeplitzDet_two_two_le`,
  `IsQBoundedTurning.norm_symmetricToeplitzDet_two_two_le_div`,
  `norm_symmetricToeplitzDet_two_two_qBoundedTurningExtremal`,
  `gt_printed_bound_two_two_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_two_le_printed`.
- `IsQBoundedTurning.norm_symmetricToeplitzDet_two_three_le`,
  `norm_symmetricToeplitzDet_two_three_qBoundedTurningExtremal`,
  `gt_printed_bound_two_three_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_three_le_printed`,
  `gt_proof_bound_two_three_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_three_le_proof_bound`.

## Source correspondence

In `main.tex` (`arXiv:1708.03600v1`), under `namespace Papers.arxiv_1708_03600`:
- Section 2, Lemma 2.2 (lines 220–231):
  `exists_taylorCoeff_two_three_repr_of_isNormalizedCaratheodory`,
  `exists_taylorCoeff_two_three_repr_of_im_zero`,
  `exists_isNormalizedCaratheodory_not_unconjugated_taylorCoeff_repr`,
  `not_forall_isNormalizedCaratheodory_unconjugated_taylorCoeff_repr`.
- Section 3, Theorem 3.1 (lines 253–313):
  `IsQBoundedTurning.norm_symmetricToeplitzDet_two_two_le`,
  `IsQBoundedTurning.norm_symmetricToeplitzDet_two_two_le_div`,
  `norm_symmetricToeplitzDet_two_two_qBoundedTurningExtremal`,
  `gt_printed_bound_two_two_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_two_le_printed`.
- Section 3, Theorem 3.2 (lines 315–361):
  `IsQBoundedTurning.norm_symmetricToeplitzDet_two_three_le`,
  `norm_symmetricToeplitzDet_two_three_qBoundedTurningExtremal`,
  `gt_printed_bound_two_three_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_three_le_printed`,
  `gt_proof_bound_two_three_qBoundedTurningExtremal`,
  `not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_three_le_proof_bound`.

## Formalization notes

- In Section 2, Lemma 2.2 (lines 220–231 of `main.tex`), the unconjugated formulas replace
  `4 - |p_1|^2` by `4 - p_1^2` and `\overline{p_1}` by `p_1` in the `x^2` term. This statement
  discrepancy holds under `Im(p_1) = 0` (formalized in
  `Papers.arxiv_1708_03600.exists_taylorCoeff_two_three_repr_of_im_zero`), whereas for general `p`
  in `Complex.IsNormalizedCaratheodory` the conjugated identity
  `Papers.arxiv_1708_03600.exists_taylorCoeff_two_three_repr_of_isNormalizedCaratheodory` holds and
  the unconjugated system fails (witnessed by `caratheodoryExtremalTwo (-1 / 2 + I / 4) (-1)`).
- In Section 3, Theorem 3.1 (lines 253–313 of `main.tex`), the printed bound
  `4 q^2 (q^2 + 2q + 2) / (1 + 2q + 2q^2 + q^3)^2 = 4 / [2]_q^2 - 4 / [3]_q^2` arises from a
  non-invariant rotation reduction to `p_1 ∈ [0, 2]` (since `a_3^2 - a_2^2` is not
  rotation-invariant) together with an omitted positive term in lines 305–312. For every
  `0 < q < 1`, `Papers.arxiv_1708_03600.qBoundedTurningExtremal q` belongs to `R(q)` and attains
  the sharp bound `4 / (1 + q)^2 + 4 / (1 + q + q^2)^2`, strictly exceeding the printed bound by
  `8 / (1 + q + q^2)^2 > 0`.
- In Section 3, Theorem 3.2 (lines 315–361 of `main.tex`), the printed bound
  `16 q^2 / ((1 + q + q^2 + q^3)(1 + q + q^2)^2)` and the proof's concluding expression
  `4 / (1 + q + q^2)^2` (line 359) both underestimate `|T_2(3)|` on `R(q)` due to the same
  rotation reduction and dropped terms. For every `0 < q < 1`,
  `Papers.arxiv_1708_03600.qBoundedTurningExtremal q` belongs to `R(q)` and attains the sharp bound
  `4 / (1 + q + q^2)^2 + 4 / (1 + q + q^2 + q^3)^2`, strictly exceeding both bounds.
-/

public section

namespace Papers.arxiv_1708_03600

open Complex

/-! ### Third-order Carathéodory coefficient representation -/

section CaratheodoryRepr

/-- Conjugated third-order Carathéodory–Schur / Libera–Złotkiewicz coefficient representation
in terms of `Papers.arxiv_1708_03600.taylorCoeff`: for every `p` in
`Complex.IsNormalizedCaratheodory`, there exist `x, z : ℂ` with `‖x‖ ≤ 1` and `‖z‖ ≤ 1`
parameterizing `taylorCoeff p 2` and `taylorCoeff p 3` in terms of `taylorCoeff p 1` and
`starRingEnd ℂ (taylorCoeff p 1)`. -/
theorem exists_taylorCoeff_two_three_repr_of_isNormalizedCaratheodory {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      2 * taylorCoeff p 2 =
        taylorCoeff p 1 ^ 2 + ((4 - ‖taylorCoeff p 1‖ ^ 2 : ℝ) : ℂ) * x ∧
      4 * taylorCoeff p 3 =
        taylorCoeff p 1 ^ 3 +
          2 * ((4 - ‖taylorCoeff p 1‖ ^ 2 : ℝ) : ℂ) * taylorCoeff p 1 * x -
          starRingEnd ℂ (taylorCoeff p 1) *
            ((4 - ‖taylorCoeff p 1‖ ^ 2 : ℝ) : ℂ) * x ^ 2 +
          2 * ((4 - ‖taylorCoeff p 1‖ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  rw [taylorCoeff_one, taylorCoeff_two, taylorCoeff_three]
  exact hp.exists_liberaZlotkiewicz_repr

/-- Unconjugated third-order Carathéodory coefficient representation in terms of
`Papers.arxiv_1708_03600.taylorCoeff` under the real-coefficient hypothesis
`(taylorCoeff p 1).im = 0`. -/
theorem exists_taylorCoeff_two_three_repr_of_im_zero {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (him : (taylorCoeff p 1).im = 0) :
    ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      2 * taylorCoeff p 2 =
        taylorCoeff p 1 ^ 2 + x * (4 - taylorCoeff p 1 ^ 2) ∧
      4 * taylorCoeff p 3 =
        taylorCoeff p 1 ^ 3 +
          2 * (4 - taylorCoeff p 1 ^ 2) * taylorCoeff p 1 * x -
          taylorCoeff p 1 * (4 - taylorCoeff p 1 ^ 2) * x ^ 2 +
          2 * (4 - taylorCoeff p 1 ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  rw [taylorCoeff_one] at him
  rw [taylorCoeff_one, taylorCoeff_two, taylorCoeff_three]
  obtain ⟨x, z, hx, hz, h2, h3⟩ := hp.exists_liberaZlotkiewicz_repr_of_im_zero him
  refine ⟨x, z, hx, hz, ?_, h3⟩
  rw [mul_comm x]
  exact h2

/-- Existential witness in `Complex.IsNormalizedCaratheodory` refuting the unconjugated
third-order Taylor-coefficient representation when `(taylorCoeff p 1).im = 0` is omitted. -/
theorem exists_isNormalizedCaratheodory_not_unconjugated_taylorCoeff_repr :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ¬ ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
        2 * taylorCoeff p 2 =
          taylorCoeff p 1 ^ 2 + x * (4 - taylorCoeff p 1 ^ 2) ∧
        4 * taylorCoeff p 3 =
          taylorCoeff p 1 ^ 3 +
            2 * (4 - taylorCoeff p 1 ^ 2) * taylorCoeff p 1 * x -
            taylorCoeff p 1 * (4 - taylorCoeff p 1 ^ 2) * x ^ 2 +
            2 * (4 - taylorCoeff p 1 ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  have hnot := not_forall_isNormalizedCaratheodory_unconjugated_liberaZlotkiewicz
  push Not at hnot
  obtain ⟨p, hp, hcounter⟩ := hnot
  refine ⟨p, hp, ?_⟩
  rintro ⟨x, z, hx, hz, h2, h3⟩
  rw [taylorCoeff_one, taylorCoeff_two] at h2
  rw [taylorCoeff_one, taylorCoeff_three] at h3
  rw [mul_comm x] at h2
  exact hcounter x z hx hz h2 h3

/-- Universal refutation of the unconjugated third-order Taylor-coefficient representation on
`Complex.IsNormalizedCaratheodory` without the hypothesis `(taylorCoeff p 1).im = 0`. -/
theorem not_forall_isNormalizedCaratheodory_unconjugated_taylorCoeff_repr :
    ¬ ∀ p : ℂ → ℂ, IsNormalizedCaratheodory p →
      ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
        2 * taylorCoeff p 2 =
          taylorCoeff p 1 ^ 2 + x * (4 - taylorCoeff p 1 ^ 2) ∧
        4 * taylorCoeff p 3 =
          taylorCoeff p 1 ^ 3 +
            2 * (4 - taylorCoeff p 1 ^ 2) * taylorCoeff p 1 * x -
            taylorCoeff p 1 * (4 - taylorCoeff p 1 ^ 2) * x ^ 2 +
            2 * (4 - taylorCoeff p 1 ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  intro hall
  obtain ⟨p, hp, hnot⟩ := exists_isNormalizedCaratheodory_not_unconjugated_taylorCoeff_repr
  exact hnot (hall p hp)

end CaratheodoryRepr

/-! ### Sharp `T_2(2)` bound, extremal attainment, and counterexample -/

section OrderTwoTwo

/-- Sharp upper bound on the second-order symmetric Toeplitz determinant `T_2(2)` for `f` in
`Papers.arxiv_1708_03600.IsQBoundedTurning q` (`0 < q < 1`):
`‖symmetricToeplitzDet f 2 2‖ ≤ 4 / (1 + q)^2 + 4 / (1 + q + q^2)^2`. -/
theorem IsQBoundedTurning.norm_symmetricToeplitzDet_two_two_le {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    ‖symmetricToeplitzDet f 2 2‖ ≤ 4 / (1 + q) ^ 2 + 4 / (1 + q + q ^ 2) ^ 2 := by
  have ha2 : ‖taylorCoeff f 2‖ ≤ 2 / (1 + q) := by
    simpa only [qInt_two] using hf.norm_taylorCoeff_le hq0 hq1 (by decide : 2 ≤ 2)
  have ha3 : ‖taylorCoeff f 3‖ ≤ 2 / (1 + q + q ^ 2) := by
    simpa only [qInt_three] using hf.norm_taylorCoeff_le hq0 hq1 (by decide : 2 ≤ 3)
  have ha2_sq : ‖taylorCoeff f 2‖ ^ 2 ≤ 4 / (1 + q) ^ 2 := by
    calc
      ‖taylorCoeff f 2‖ ^ 2 ≤ (2 / (1 + q)) ^ 2 := by gcongr
      _ = 4 / (1 + q) ^ 2 := by rw [div_pow]; norm_num
  have ha3_sq : ‖taylorCoeff f 3‖ ^ 2 ≤ 4 / (1 + q + q ^ 2) ^ 2 := by
    calc
      ‖taylorCoeff f 3‖ ^ 2 ≤ (2 / (1 + q + q ^ 2)) ^ 2 := by gcongr
      _ = 4 / (1 + q + q ^ 2) ^ 2 := by rw [div_pow]; norm_num
  rw [norm_symmetricToeplitzDet_two_two]
  calc
    ‖taylorCoeff f 3 ^ 2 - taylorCoeff f 2 ^ 2‖
        ≤ ‖taylorCoeff f 3 ^ 2‖ + ‖taylorCoeff f 2 ^ 2‖ := norm_sub_le _ _
    _ = ‖taylorCoeff f 3‖ ^ 2 + ‖taylorCoeff f 2‖ ^ 2 := by rw [norm_pow, norm_pow]
    _ ≤ 4 / (1 + q + q ^ 2) ^ 2 + 4 / (1 + q) ^ 2 := add_le_add ha3_sq ha2_sq
    _ = 4 / (1 + q) ^ 2 + 4 / (1 + q + q ^ 2) ^ 2 := add_comm _ _

/-- Single-fraction form of the sharp upper bound on `‖symmetricToeplitzDet f 2 2‖` for `f` in
`Papers.arxiv_1708_03600.IsQBoundedTurning q` (`0 < q < 1`). -/
theorem IsQBoundedTurning.norm_symmetricToeplitzDet_two_two_le_div {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    ‖symmetricToeplitzDet f 2 2‖ ≤
      4 * (2 + 4 * q + 4 * q ^ 2 + 2 * q ^ 3 + q ^ 4) /
        (1 + 2 * q + 2 * q ^ 2 + q ^ 3) ^ 2 := by
  have hle := hf.norm_symmetricToeplitzDet_two_two_le hq0 hq1
  have h1 : 0 < 1 + q := by linarith
  have h2 : 0 < 1 + q + q ^ 2 := by positivity
  have h3 : 0 < 1 + 2 * q + 2 * q ^ 2 + q ^ 3 := by positivity
  have heq : 4 / (1 + q) ^ 2 + 4 / (1 + q + q ^ 2) ^ 2 =
      4 * (2 + 4 * q + 4 * q ^ 2 + 2 * q ^ 3 + q ^ 4) /
        (1 + 2 * q + 2 * q ^ 2 + q ^ 3) ^ 2 := by
    field_simp
    ring
  rwa [← heq]

/-- Exact attainment of the sharp `T_2(2)` bound on `qBoundedTurningExtremal q` for every
`0 < q`. -/
theorem norm_symmetricToeplitzDet_two_two_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    ‖symmetricToeplitzDet (qBoundedTurningExtremal q) 2 2‖ =
      4 / (1 + q) ^ 2 + 4 / (1 + q + q ^ 2) ^ 2 := by
  rw [norm_symmetricToeplitzDet_two_two,
    taylorCoeff_qBoundedTurningExtremal_of_two_le hq0 (by decide : 2 ≤ 2),
    taylorCoeff_qBoundedTurningExtremal_of_two_le hq0 (by decide : 2 ≤ 3),
    qInt_two, qInt_three]
  have hd2_pos : 0 < 1 + q := by linarith
  have hd3_pos : 0 < 1 + q + q ^ 2 := by positivity
  have hd2 : (1 + (q : ℂ)) ≠ 0 := by exact_mod_cast hd2_pos.ne'
  have hd3 : (1 + (q : ℂ) + (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd3_pos.ne'
  have hval :
      (2 * I ^ (3 - 1) / (1 + (q : ℂ) + (q : ℂ) ^ 2)) ^ 2 -
          (2 * I ^ (2 - 1) / (1 + (q : ℂ))) ^ 2 =
        ((4 / (1 + q) ^ 2 + 4 / (1 + q + q ^ 2) ^ 2 : ℝ) : ℂ) := by
    norm_num
    field_simp
    rw [I_sq]
    ring
  rw [hval, Complex.norm_of_nonneg (by positivity)]

/-- Explicit counterexample witness for every `0 < q < 1`: `qBoundedTurningExtremal q` belongs to
`IsQBoundedTurning q` and strictly exceeds the printed `T_2(2)` bound. -/
theorem gt_printed_bound_two_two_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsQBoundedTurning q (qBoundedTurningExtremal q) ∧
      4 * q ^ 2 * (q ^ 2 + 2 * q + 2) / (1 + 2 * q + 2 * q ^ 2 + q ^ 3) ^ 2 <
        ‖symmetricToeplitzDet (qBoundedTurningExtremal q) 2 2‖ := by
  refine ⟨isQBoundedTurning_qBoundedTurningExtremal hq0 hq1, ?_⟩
  rw [norm_symmetricToeplitzDet_two_two_qBoundedTurningExtremal hq0]
  have hd2_pos : 0 < 1 + q := by linarith
  have hd3_pos : 0 < 1 + q + q ^ 2 := by positivity
  have hd23_pos : 0 < 1 + 2 * q + 2 * q ^ 2 + q ^ 3 := by positivity
  have hdiff :
      4 / (1 + q) ^ 2 + 4 / (1 + q + q ^ 2) ^ 2 -
          4 * q ^ 2 * (q ^ 2 + 2 * q + 2) / (1 + 2 * q + 2 * q ^ 2 + q ^ 3) ^ 2 =
        8 / (1 + q + q ^ 2) ^ 2 := by
    field_simp
    ring
  linarith [show 0 < 8 / (1 + q + q ^ 2) ^ 2 by positivity]

/-- For every `0 < q < 1`, the printed `T_2(2)` bound fails to hold universally on
`Papers.arxiv_1708_03600.IsQBoundedTurning q`. -/
theorem not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_two_le_printed
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ∀ f : ℂ → ℂ, IsQBoundedTurning q f →
      ‖symmetricToeplitzDet f 2 2‖ ≤
        4 * q ^ 2 * (q ^ 2 + 2 * q + 2) / (1 + 2 * q + 2 * q ^ 2 + q ^ 3) ^ 2 := by
  intro hall
  obtain ⟨hf, hlt⟩ := gt_printed_bound_two_two_qBoundedTurningExtremal hq0 hq1
  exact hlt.not_ge (hall _ hf)

end OrderTwoTwo

/-! ### Sharp `T_2(3)` bound, extremal attainment, and counterexamples -/

section OrderTwoThree

/-- Sharp upper bound on the second-order symmetric Toeplitz determinant `T_2(3)` for `f` in
`Papers.arxiv_1708_03600.IsQBoundedTurning q` (`0 < q < 1`):
`‖symmetricToeplitzDet f 2 3‖ ≤ 4 / (1 + q + q^2)^2 + 4 / (1 + q + q^2 + q^3)^2`. -/
theorem IsQBoundedTurning.norm_symmetricToeplitzDet_two_three_le {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    ‖symmetricToeplitzDet f 2 3‖ ≤
      4 / (1 + q + q ^ 2) ^ 2 + 4 / (1 + q + q ^ 2 + q ^ 3) ^ 2 := by
  have ha3 : ‖taylorCoeff f 3‖ ≤ 2 / (1 + q + q ^ 2) := by
    simpa only [qInt_three] using hf.norm_taylorCoeff_le hq0 hq1 (by decide : 2 ≤ 3)
  have ha4 : ‖taylorCoeff f 4‖ ≤ 2 / (1 + q + q ^ 2 + q ^ 3) := by
    simpa only [qInt_four] using hf.norm_taylorCoeff_le hq0 hq1 (by decide : 2 ≤ 4)
  have ha3_sq : ‖taylorCoeff f 3‖ ^ 2 ≤ 4 / (1 + q + q ^ 2) ^ 2 := by
    calc
      ‖taylorCoeff f 3‖ ^ 2 ≤ (2 / (1 + q + q ^ 2)) ^ 2 := by gcongr
      _ = 4 / (1 + q + q ^ 2) ^ 2 := by rw [div_pow]; norm_num
  have ha4_sq : ‖taylorCoeff f 4‖ ^ 2 ≤ 4 / (1 + q + q ^ 2 + q ^ 3) ^ 2 := by
    calc
      ‖taylorCoeff f 4‖ ^ 2 ≤ (2 / (1 + q + q ^ 2 + q ^ 3)) ^ 2 := by gcongr
      _ = 4 / (1 + q + q ^ 2 + q ^ 3) ^ 2 := by rw [div_pow]; norm_num
  rw [norm_symmetricToeplitzDet_two_three]
  calc
    ‖taylorCoeff f 4 ^ 2 - taylorCoeff f 3 ^ 2‖
        ≤ ‖taylorCoeff f 4 ^ 2‖ + ‖taylorCoeff f 3 ^ 2‖ := norm_sub_le _ _
    _ = ‖taylorCoeff f 4‖ ^ 2 + ‖taylorCoeff f 3‖ ^ 2 := by rw [norm_pow, norm_pow]
    _ ≤ 4 / (1 + q + q ^ 2 + q ^ 3) ^ 2 + 4 / (1 + q + q ^ 2) ^ 2 := add_le_add ha4_sq ha3_sq
    _ = 4 / (1 + q + q ^ 2) ^ 2 + 4 / (1 + q + q ^ 2 + q ^ 3) ^ 2 := add_comm _ _

/-- Exact attainment of the sharp `T_2(3)` bound on `qBoundedTurningExtremal q` for every
`0 < q`. -/
theorem norm_symmetricToeplitzDet_two_three_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    ‖symmetricToeplitzDet (qBoundedTurningExtremal q) 2 3‖ =
      4 / (1 + q + q ^ 2) ^ 2 + 4 / (1 + q + q ^ 2 + q ^ 3) ^ 2 := by
  rw [norm_symmetricToeplitzDet_two_three,
    taylorCoeff_qBoundedTurningExtremal_of_two_le hq0 (by decide : 2 ≤ 3),
    taylorCoeff_qBoundedTurningExtremal_of_two_le hq0 (by decide : 2 ≤ 4),
    qInt_three, qInt_four]
  have hd3_pos : 0 < 1 + q + q ^ 2 := by positivity
  have hd4_pos : 0 < 1 + q + q ^ 2 + q ^ 3 := by positivity
  have hd3 : (1 + (q : ℂ) + (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd3_pos.ne'
  have hd4 : (1 + (q : ℂ) + (q : ℂ) ^ 2 + (q : ℂ) ^ 3) ≠ 0 := by exact_mod_cast hd4_pos.ne'
  have hval :
      (2 * I ^ (4 - 1) / (1 + (q : ℂ) + (q : ℂ) ^ 2 + (q : ℂ) ^ 3)) ^ 2 -
          (2 * I ^ (3 - 1) / (1 + (q : ℂ) + (q : ℂ) ^ 2)) ^ 2 =
        -((4 / (1 + q + q ^ 2) ^ 2 + 4 / (1 + q + q ^ 2 + q ^ 3) ^ 2 : ℝ) : ℂ) := by
    norm_num
    field_simp
    rw [I_sq]
    ring
  rw [hval, norm_neg, Complex.norm_of_nonneg (by positivity)]

/-- Explicit counterexample witness for every `0 < q < 1`: `qBoundedTurningExtremal q` belongs to
`IsQBoundedTurning q` and strictly exceeds the printed `T_2(3)` bound. -/
theorem gt_printed_bound_two_three_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsQBoundedTurning q (qBoundedTurningExtremal q) ∧
      16 * q ^ 2 / ((1 + q + q ^ 2 + q ^ 3) * (1 + q + q ^ 2) ^ 2) <
        ‖symmetricToeplitzDet (qBoundedTurningExtremal q) 2 3‖ := by
  refine ⟨isQBoundedTurning_qBoundedTurningExtremal hq0 hq1, ?_⟩
  rw [norm_symmetricToeplitzDet_two_three_qBoundedTurningExtremal hq0]
  have hd3_pos : 0 < 1 + q + q ^ 2 := by positivity
  have hd4_pos : 0 < 1 + q + q ^ 2 + q ^ 3 := by positivity
  have h1q2_pos : 0 < 1 - q ^ 2 := by nlinarith
  have hdiff :
      4 / (1 + q + q ^ 2) ^ 2 + 4 / (1 + q + q ^ 2 + q ^ 3) ^ 2 -
          16 * q ^ 2 / ((1 + q + q ^ 2 + q ^ 3) * (1 + q + q ^ 2) ^ 2) =
        4 * (2 + 4 * q + 2 * q ^ 2 + 2 * q ^ 3 * (1 - q ^ 2) + q ^ 6) /
          ((1 + q + q ^ 2) ^ 2 * (1 + q + q ^ 2 + q ^ 3) ^ 2) := by
    field_simp
    ring
  linarith [show 0 < 4 * (2 + 4 * q + 2 * q ^ 2 + 2 * q ^ 3 * (1 - q ^ 2) + q ^ 6) /
      ((1 + q + q ^ 2) ^ 2 * (1 + q + q ^ 2 + q ^ 3) ^ 2) by positivity]

/-- For every `0 < q < 1`, the printed `T_2(3)` bound fails to hold universally on
`Papers.arxiv_1708_03600.IsQBoundedTurning q`. -/
theorem not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_three_le_printed
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ∀ f : ℂ → ℂ, IsQBoundedTurning q f →
      ‖symmetricToeplitzDet f 2 3‖ ≤
        16 * q ^ 2 / ((1 + q + q ^ 2 + q ^ 3) * (1 + q + q ^ 2) ^ 2) := by
  intro hall
  obtain ⟨hf, hlt⟩ := gt_printed_bound_two_three_qBoundedTurningExtremal hq0 hq1
  exact hlt.not_ge (hall _ hf)

/-- Explicit counterexample witness for every `0 < q < 1`: `qBoundedTurningExtremal q` belongs to
`IsQBoundedTurning q` and strictly exceeds the bound `4 / (1 + q + q^2)^2` concluded at the end of
the proof of `|T_2(3)|`. -/
theorem gt_proof_bound_two_three_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsQBoundedTurning q (qBoundedTurningExtremal q) ∧
      4 / (1 + q + q ^ 2) ^ 2 < ‖symmetricToeplitzDet (qBoundedTurningExtremal q) 2 3‖ := by
  refine ⟨isQBoundedTurning_qBoundedTurningExtremal hq0 hq1, ?_⟩
  rw [norm_symmetricToeplitzDet_two_three_qBoundedTurningExtremal hq0]
  have hd4_pos : 0 < 1 + q + q ^ 2 + q ^ 3 := by positivity
  linarith [show 0 < 4 / (1 + q + q ^ 2 + q ^ 3) ^ 2 by positivity]

/-- For every `0 < q < 1`, the proof-conclusion bound `4 / (1 + q + q^2)^2` fails to hold
universally on `Papers.arxiv_1708_03600.IsQBoundedTurning q`. -/
theorem not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_three_le_proof_bound
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ∀ f : ℂ → ℂ, IsQBoundedTurning q f →
      ‖symmetricToeplitzDet f 2 3‖ ≤ 4 / (1 + q + q ^ 2) ^ 2 := by
  intro hall
  obtain ⟨hf, hlt⟩ := gt_proof_bound_two_three_qBoundedTurningExtremal hq0 hq1
  exact hlt.not_ge (hall _ hf)

end OrderTwoThree

end Papers.arxiv_1708_03600
