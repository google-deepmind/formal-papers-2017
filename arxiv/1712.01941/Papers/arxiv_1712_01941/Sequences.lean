module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Savin, "Special numbers, special
   quaternions and special symbol elements", arXiv:1712.01941v1, https://arxiv.org/abs/1712.01941.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special Metallic-Type Sequences, Identities, and Scaled Product Expansions

This module formalizes the number-theoretic sequence theory of Section 3 of Diana Savin,
*Special numbers, special quaternions and special symbol elements* (`arXiv:1712.01941v1`), under
standard Lean axioms.

For a natural parameter `l : ℕ`, we study the companion second-order recurrences `(a_n)_{n ≥ 0}`
(`seqA l`, with `a_0 = 0`, `a_1 = 1`, `a_{n + 2} = l a_{n + 1} + a_n`) and `(b_n)_{n ≥ 0}`
(`seqB l`, with `b_0 = 2`, `b_1 = l`, `b_{n + 2} = l b_{n + 1} + b_n`), their characteristic roots
`rootAlpha l` and `rootBeta l`, Binet's formulas, product-to-sum and sum-of-squares identities,
Cassini-type determinant identities, `2`-adic and modulo-`4` congruences, the bilateral extension
`seqAZ`, the two-parameter `(l, 1, p + 2q, q l)`-sequence `seqU`, and the `6`-term product
expansion showing multiplicative closure of the `(l^2 + 4)`-scaled scalar span `setM3 l`.

## Main declarations

* `Papers.arxiv_1712_01941.seqA`, `Papers.arxiv_1712_01941.seqB`: the metallic-type sequences
  `(a_n)` and `(b_n)` specializing at `l = 1` to `Nat.fib` (`seqA_one_eq_fib`) and `Nat.lucas`
  (`seqB_one_eq_lucas`), with positivity (`seqA_pos`, `seqB_pos`).
* `Papers.arxiv_1712_01941.rootAlpha`, `Papers.arxiv_1712_01941.rootBeta`,
  `Papers.arxiv_1712_01941.binet_seqA`, `Papers.arxiv_1712_01941.binet_seqA_sqrt`,
  `Papers.arxiv_1712_01941.binet_seqB`: characteristic roots and Binet's formulas over `ℝ`.
* `Papers.arxiv_1712_01941.prop_3_1_i`–`Papers.arxiv_1712_01941.prop_3_1_vii`: product-to-sum,
  companion-sum, and sum-of-squares identities for `(a_n)` and `(b_n)`.
* `Papers.arxiv_1712_01941.cassini_fib`, `Papers.arxiv_1712_01941.cassini_lucas`,
  `Papers.arxiv_1712_01941.prop_3_2_i`, `Papers.arxiv_1712_01941.prop_3_2_ii`,
  `Papers.arxiv_1712_01941.seqB_mul_pred_pos`: Cassini identities and strict positivity of
  `b_{n + 1} b_{n - 1}` for `l ≠ 0` and `1 ≤ n`.
* `Papers.arxiv_1712_01941.prop_3_3_i`–`Papers.arxiv_1712_01941.prop_3_3_iv`: parity criteria
  for `b_n` and modulo-`4` congruences for `b_{n - 1} b_{n + 1}`.
* `Papers.arxiv_1712_01941.seqAZ`, `Papers.arxiv_1712_01941.seqU`,
  `Papers.arxiv_1712_01941.remark_3_5`, `Papers.arxiv_1712_01941.setM3`,
  `Papers.arxiv_1712_01941.mem_setM3_iff`,
  `Papers.arxiv_1712_01941.seqU_scaled_mul_expansion`: bilateral extension `a_{-n}`,
  `(l, 1, p + 2q, q l)`-numbers `u_n^{p, q}`, linear-combination and zero-characterization lemmas,
  characterization `x ∈ M_3 ↔ (l^2 + 4) ∣ x`, and the `6`-term product identity.

## Source correspondence

From Diana Savin, `arXiv:1712.01941v1`, Section 3:
* Lines 162–183 (definitions of `(a_n)`, `(b_n)` and Binet's formulas): `seqA`, `seqB`,
  `rootAlpha`, `rootBeta`, `binet_seqA`, `binet_seqA_sqrt`, `binet_seqB`.
* Lines 187–299 (Proposition 3.1 (i)–(vii)): `prop_3_1_i`, `prop_3_1_ii`, `prop_3_1_iii`,
  `prop_3_1_iv_int`, `prop_3_1_iv`, `prop_3_1_v`, `prop_3_1_vi`, `prop_3_1_vii`.
* Lines 300–341 (Cassini identities and Proposition 3.2 (i)–(ii)): `cassini_fib`, `cassini_lucas`,
  `prop_3_2_i`, `prop_3_2_ii`, `prop_3_2_ii_printed_sign_counterexample`, `seqB_mul_pred_pos`.
* Lines 342–351 (Proposition 3.3 (i)–(iv)): `prop_3_3_i`, `prop_3_3_ii`, `prop_3_3_iii`,
  `prop_3_3_iv`, `prop_3_3_iii_even_counterexample`, `prop_3_3_iv_even_counterexample`.
* Lines 419–442 (`a_{-n}`, `(l, 1, p + 2q, q l)`-numbers, Remark 3.5): `seqAZ`, `seqU`,
  `remark_3_5`, `seqU_cast_eq_zero_iff_of_two`, `seqU_eq_zero_iff_of_two`.
* Lines 555–648 (`M_3` and product expansion in the proof of Proposition 3.9): `seqU_linear_comb`,
  `setM3`, `mem_setM3_iff`, `seqU_scaled_mul_expansion`,
  `seqU_scaled_mul_line619_sign_counterexample`, `setM3_mul_mem`.

## Formalization notes

1. **Proposition 3.2 (ii) (`arXiv:1712.01941v1`, `main.tex` line 324)**: the displayed statement
   prints `b_{n + 1} b_{n - 1} - b_n^2 = (-1)^n (l^2 + 4)`, whereas the paper's own proof on line
   340 derives `(-1)^{n - 1} (l^2 + 4)` (matching `cassini_lucas` at `l = 1` on line 308). We
   formalize the true identity `(-1)^{n - 1} (l^2 + 4)` in `prop_3_2_ii` and witness the sign
   discrepancy at `l = 1, n = 1` in `prop_3_2_ii_printed_sign_counterexample`.
2. **Proposition 3.3 (iii)–(iv) (`arXiv:1712.01941v1`, `main.tex` lines 347–348)**: parts (iii) and
   (iv) omit the hypothesis `Odd l` carried by part (ii) (note that Proposition 3.4 (ix) on line
   371 explicitly restores `"If l is odd and n ≡ 0 (mod 6)"` when invoking part (iii)). When `l`
   is a nonzero even natural number, part (i) implies `2 ∣ b_{n - 1}` and `2 ∣ b_{n + 1}`, so
   `b_{n - 1} b_{n + 1} ≡ 0 (mod 4)`; see `prop_3_3_iii_even_counterexample` (`l = 2, n = 6`) and
   `prop_3_3_iv_even_counterexample` (`l = 2, n = 3`).
3. **Proof of Proposition 3.9 (`arXiv:1712.01941v1`, `main.tex` lines 619 and 638–640)**: in the
   expansion of `(l^2 + 4) u_n^{p, q} · (l^2 + 4) u_m^{p', q'}`, line 604–605 obtains
   `(l^2 + 4)^2 p q' [a_{m + n - 1} + (-1)^n a_{m - n + 1}]`, which line 619 regroups with sign
   `(-1)^{n - 1}` instead of `(-1)^n`, propagating to the third and fourth summands on lines
   638–640 (this sign does not affect membership in `M_3`). We prove the exact `6`-term identity
   with `(-1)^n` in `seqU_scaled_mul_expansion` and exhibit a counterexample to the printed
   `(-1)^{n - 1}` sign at `l = 1, n = 2, m = 3, p = 1, q = 0, p' = 0, q' = 1` in
   `seqU_scaled_mul_line619_sign_counterexample`.
-/

public section

namespace Papers.arxiv_1712_01941

/-! ### Sequences `(a_n)` and `(b_n)`, specializations, and Binet's formulas -/

/-- The metallic-type companion sequence `(a_n)_{n ≥ 0}` of the first kind with parameter `l : ℕ`,
defined by `a_0 = 0`, `a_1 = 1`, and `a_{n + 2} = l * a_{n + 1} + a_n`. -/
def seqA (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => l * seqA l (n + 1) + seqA l n

/-- Explicit pattern-matching characterization of `seqA`. -/
theorem seqA_def (l n : ℕ) :
    seqA l n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => l * seqA l (n + 1) + seqA l n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Initial value `seqA l 0 = 0`. -/
@[simp, grind =]
theorem seqA_zero (l : ℕ) : seqA l 0 = 0 := by
  rfl

/-- Initial value `seqA l 1 = 1`. -/
@[simp, grind =]
theorem seqA_one (l : ℕ) : seqA l 1 = 1 := by
  rfl

/-- Second-order recurrence `seqA l (n + 2) = l * seqA l (n + 1) + seqA l n`. -/
@[simp, grind =]
theorem seqA_add_two (l n : ℕ) : seqA l (n + 2) = l * seqA l (n + 1) + seqA l n := by
  rfl

/-- The metallic-type companion sequence `(b_n)_{n ≥ 0}` of the second kind with parameter `l : ℕ`,
defined by `b_0 = 2`, `b_1 = l`, and `b_{n + 2} = l * b_{n + 1} + b_n`. -/
def seqB (l : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => l
  | n + 2 => l * seqB l (n + 1) + seqB l n

/-- Explicit pattern-matching characterization of `seqB`. -/
theorem seqB_def (l n : ℕ) :
    seqB l n = match n with
      | 0 => 2
      | 1 => l
      | n + 2 => l * seqB l (n + 1) + seqB l n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Initial value `seqB l 0 = 2`. -/
@[simp, grind =]
theorem seqB_zero (l : ℕ) : seqB l 0 = 2 := by
  rfl

/-- Initial value `seqB l 1 = l`. -/
@[simp, grind =]
theorem seqB_one (l : ℕ) : seqB l 1 = l := by
  rfl

/-- Second-order recurrence `seqB l (n + 2) = l * seqB l (n + 1) + seqB l n`. -/
@[simp, grind =]
theorem seqB_add_two (l n : ℕ) : seqB l (n + 2) = l * seqB l (n + 1) + seqB l n := by
  rfl

/-- At `l = 1`, `seqA 1` coincides with the Fibonacci sequence `Nat.fib`. -/
theorem seqA_one_eq_fib (n : ℕ) : seqA 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 => rw [seqA_add_two, Nat.fib_add_two, one_mul, ih0, ih1, add_comm]

/-- At `l = 1`, `seqB 1` coincides with the Lucas sequence `Nat.lucas`. -/
theorem seqB_one_eq_lucas (n : ℕ) : seqB 1 n = Nat.lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 => rw [seqB_add_two, Nat.lucas_add_two, one_mul, ih0, ih1, add_comm]

/-- For every nonzero parameter `l ≠ 0` and index `1 ≤ n`, `seqA l n` is strictly positive. -/
theorem seqA_pos {l n : ℕ} (hl : l ≠ 0) (hn : 1 ≤ n) : 0 < seqA l n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [seqA_add_two]
    exact Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero hl) ih) _

/-- For every nonzero parameter `l ≠ 0` and natural number `n`, `seqB l n` is strictly positive. -/
theorem seqB_pos {l : ℕ} (hl : l ≠ 0) (n : ℕ) : 0 < seqB l n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => exact Nat.pos_of_ne_zero hl
  | more n ih0 _ =>
    rw [seqB_add_two]
    omega

/-- Dominant real characteristic root `α = (l + √(l^2 + 4)) / 2` of `X^2 - l X - 1 = 0`. -/
noncomputable def rootAlpha (l : ℕ) : ℝ :=
  ((l : ℝ) + Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2

/-- Explicit formula for `rootAlpha`. -/
theorem rootAlpha_def (l : ℕ) :
    rootAlpha l = ((l : ℝ) + Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2 := by
  rfl

/-- Conjugate real characteristic root `β = (l - √(l^2 + 4)) / 2` of `X^2 - l X - 1 = 0`. -/
noncomputable def rootBeta (l : ℕ) : ℝ :=
  ((l : ℝ) - Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2

/-- Explicit formula for `rootBeta`. -/
theorem rootBeta_def (l : ℕ) :
    rootBeta l = ((l : ℝ) - Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2 := by
  rfl

/-- Vieta sum relation `rootAlpha l + rootBeta l = l`. -/
theorem rootAlpha_add_rootBeta (l : ℕ) : rootAlpha l + rootBeta l = l := by
  rw [rootAlpha_def, rootBeta_def]
  ring

/-- Vieta product relation `rootAlpha l * rootBeta l = -1`. -/
theorem rootAlpha_mul_rootBeta (l : ℕ) : rootAlpha l * rootBeta l = -1 := by
  have hsq : Real.sqrt ((l : ℝ) ^ 2 + 4) ^ 2 = (l : ℝ) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  rw [rootAlpha_def, rootBeta_def]
  linear_combination -hsq / 4

/-- Difference of the characteristic roots `rootAlpha l - rootBeta l = √(l^2 + 4)`. -/
theorem rootAlpha_sub_rootBeta (l : ℕ) :
    rootAlpha l - rootBeta l = Real.sqrt ((l : ℝ) ^ 2 + 4) := by
  rw [rootAlpha_def, rootBeta_def]
  ring

private theorem rootAlpha_sq (l : ℕ) : rootAlpha l ^ 2 = l * rootAlpha l + 1 := by
  have h1 := rootAlpha_add_rootBeta l
  have h2 := rootAlpha_mul_rootBeta l
  linear_combination rootAlpha l * h1 - h2

private theorem rootBeta_sq (l : ℕ) : rootBeta l ^ 2 = l * rootBeta l + 1 := by
  have h1 := rootAlpha_add_rootBeta l
  have h2 := rootAlpha_mul_rootBeta l
  linear_combination rootBeta l * h1 - h2

private theorem rootAlpha_pow_mul_rootBeta_pow (l n : ℕ) :
    rootAlpha l ^ n * rootBeta l ^ n = (-1 : ℝ) ^ n := by
  rw [← mul_pow, rootAlpha_mul_rootBeta]

/-- Binet's formula for `seqA`: `a_n = (α^n - β^n) / (α - β)` over `ℝ`. -/
theorem binet_seqA (l n : ℕ) :
    (seqA l n : ℝ) = (rootAlpha l ^ n - rootBeta l ^ n) / (rootAlpha l - rootBeta l) := by
  have hne : rootAlpha l - rootBeta l ≠ 0 := by
    rw [rootAlpha_sub_rootBeta]
    positivity
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [div_self hne]
  | more n ih0 ih1 =>
    push_cast [seqA_add_two]
    rw [ih0, ih1, pow_add _ n 2, pow_add _ n 2, rootAlpha_sq, rootBeta_sq, pow_succ, pow_succ]
    ring

/-- Radical form of Binet's formula for `seqA`: `a_n = (α^n - β^n) / √(l^2 + 4)` over `ℝ`. -/
theorem binet_seqA_sqrt (l n : ℕ) :
    (seqA l n : ℝ) = (rootAlpha l ^ n - rootBeta l ^ n) / Real.sqrt ((l : ℝ) ^ 2 + 4) := by
  rw [binet_seqA, rootAlpha_sub_rootBeta]

/-- Binet's formula for `seqB`: `b_n = α^n + β^n` over `ℝ`. -/
theorem binet_seqB (l n : ℕ) : (seqB l n : ℝ) = rootAlpha l ^ n + rootBeta l ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [seqB_zero, Nat.cast_ofNat, pow_zero]
    norm_num
  | one => simp [← rootAlpha_add_rootBeta]
  | more n ih0 ih1 =>
    push_cast [seqB_add_two]
    rw [ih0, ih1, pow_add _ n 2, pow_add _ n 2, rootAlpha_sq, rootBeta_sq, pow_succ, pow_succ]
    ring

private theorem seqA_mul_sqrt (l n : ℕ) :
    (seqA l n : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 4) = rootAlpha l ^ n - rootBeta l ^ n := by
  have hs : Real.sqrt ((l : ℝ) ^ 2 + 4) ≠ 0 := by positivity
  rw [binet_seqA_sqrt, div_mul_cancel₀ _ hs]

/-! ### Product-to-sum and sum-of-squares identities -/

/-- Product-to-sum identity `b_n * b_{n + m} = b_{2n + m} + (-1)^n * b_m` in `ℤ`. -/
theorem prop_3_1_i (l n m : ℕ) :
    (seqB l n : ℤ) * seqB l (n + m) = seqB l (2 * n + m) + (-1) ^ n * seqB l m := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [binet_seqB, binet_seqB, binet_seqB, binet_seqB, show 2 * n + m = n + (n + m) by omega]
  simp only [pow_add, ← rootAlpha_pow_mul_rootBeta_pow l n]
  ring

/-- Mixed product-to-sum identity `a_n * b_{n + m} = a_{2n + m} + (-1)^{n + 1} * a_m` in `ℤ`. -/
theorem prop_3_1_ii (l n m : ℕ) :
    (seqA l n : ℤ) * seqB l (n + m) = seqA l (2 * n + m) + (-1) ^ (n + 1) * seqA l m := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [binet_seqA_sqrt, binet_seqB, binet_seqA_sqrt, binet_seqA_sqrt,
    show 2 * n + m = n + (n + m) by omega]
  simp only [pow_add, pow_one, ← rootAlpha_pow_mul_rootBeta_pow l n]
  ring

/-- Mixed product-to-sum identity `a_{n + m} * b_n = a_{2n + m} + (-1)^n * a_m` in `ℤ`. -/
theorem prop_3_1_iii (l n m : ℕ) :
    (seqA l (n + m) : ℤ) * seqB l n = seqA l (2 * n + m) + (-1) ^ n * seqA l m := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [binet_seqA_sqrt, binet_seqB, binet_seqA_sqrt, binet_seqA_sqrt,
    show 2 * n + m = n + (n + m) by omega]
  simp only [pow_add, ← rootAlpha_pow_mul_rootBeta_pow l n]
  ring

/-- Scaled product-to-sum identity `(l^2 + 4) * a_n * a_{n + m} = b_{2n + m} + (-1)^{n + 1} * b_m`
in `ℤ`. -/
theorem prop_3_1_iv_int (l n m : ℕ) :
    ((l : ℤ) ^ 2 + 4) * seqA l n * seqA l (n + m) =
      seqB l (2 * n + m) + (-1) ^ (n + 1) * seqB l m := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  have hsq : (l : ℝ) ^ 2 + 4 = Real.sqrt ((l : ℝ) ^ 2 + 4) ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  calc
    ((l : ℝ) ^ 2 + 4) * seqA l n * seqA l (n + m)
      = ((seqA l n : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 4)) *
          ((seqA l (n + m) : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 4)) := by
        linear_combination (seqA l n : ℝ) * (seqA l (n + m) : ℝ) * hsq
    _ = (seqB l (2 * n + m) : ℝ) + (-1) ^ (n + 1) * seqB l m := by
        rw [seqA_mul_sqrt, seqA_mul_sqrt, binet_seqB, binet_seqB,
          show 2 * n + m = n + (n + m) by omega]
        simp only [pow_add, pow_one, ← rootAlpha_pow_mul_rootBeta_pow l n]
        ring

/-- Rational product-to-sum identity
`a_n * a_{n + m} = (1 / (l^2 + 4)) * (b_{2n + m} + (-1)^{n + 1} * b_m)` in `ℚ`. -/
theorem prop_3_1_iv (l n m : ℕ) :
    (seqA l n : ℚ) * seqA l (n + m) =
      1 / ((l : ℚ) ^ 2 + 4) * (seqB l (2 * n + m) + (-1) ^ (n + 1) * seqB l m) := by
  have hd : ((l : ℚ) ^ 2 + 4) ≠ 0 := by positivity
  have h := congrArg (Int.cast (R := ℚ)) (prop_3_1_iv_int l n m)
  push_cast at h
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hd]
  linear_combination h

/-- Companion sum identity `b_n + b_{n + 2} = (l^2 + 4) * a_{n + 1}` in `ℕ`. -/
theorem prop_3_1_v (l n : ℕ) : seqB l n + seqB l (n + 2) = (l ^ 2 + 4) * seqA l (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    change seqB l 0 + (l * seqB l 1 + seqB l 0) = (l ^ 2 + 4) * seqA l 1
    rw [seqB_zero, seqB_one, seqA_one]
    ring
  | one =>
    change seqB l 1 + (l * (l * seqB l 1 + seqB l 0) + seqB l 1) =
      (l ^ 2 + 4) * (l * seqA l 1 + seqA l 0)
    rw [seqB_zero, seqB_one, seqA_zero, seqA_one]
    ring
  | more n ih0 ih1 =>
    calc
      seqB l (n + 2) + seqB l (n + 2 + 2)
        = l * (seqB l (n + 1) + seqB l (n + 1 + 2)) + (seqB l n + seqB l (n + 2)) := by
          rw [seqB_add_two l (n + 2)]
          nth_rw 1 [seqB_add_two l n]
          ring
      _ = (l ^ 2 + 4) * seqA l (n + 1 + 2) := by
          rw [ih1, ih0, seqA_add_two l (n + 1)]
          ring

/-- Sum-of-squares identity `a_n^2 + a_{n + 1}^2 = a_{2n + 1}` in `ℕ`. -/
theorem prop_3_1_vi (l n : ℕ) : seqA l n ^ 2 + seqA l (n + 1) ^ 2 = seqA l (2 * n + 1) := by
  have h0 := prop_3_1_iv_int l n 0
  have h1 := prop_3_1_iv_int l (n + 1) 0
  have hv := congrArg (Nat.cast (R := ℤ)) (prop_3_1_v l (2 * n))
  simp only [add_zero, show 2 * (n + 1) = 2 * n + 2 by omega] at h0 h1
  push_cast at hv
  have hsum : ((l : ℤ) ^ 2 + 4) * ((seqA l n : ℤ) ^ 2 + (seqA l (n + 1) : ℤ) ^ 2) =
      ((l : ℤ) ^ 2 + 4) * seqA l (2 * n + 1) := by
    have hsign : (-1 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ (n + 2) = 0 := by
      rw [pow_succ _ (n + 1)]
      ring
    linear_combination h0 + h1 + hv - (seqB l 0 : ℤ) * hsign
  have hd : ((l : ℤ) ^ 2 + 4) ≠ 0 := by positivity
  exact_mod_cast mul_left_cancel₀ hd hsum

/-- Sum-of-squares identity `b_n^2 + b_{n + 1}^2 = (l^2 + 4) * a_{2n + 1}` in `ℕ`. -/
theorem prop_3_1_vii (l n : ℕ) :
    seqB l n ^ 2 + seqB l (n + 1) ^ 2 = (l ^ 2 + 4) * seqA l (2 * n + 1) := by
  have h0 := prop_3_1_i l n 0
  have h1 := prop_3_1_i l (n + 1) 0
  have hv := congrArg (Nat.cast (R := ℤ)) (prop_3_1_v l (2 * n))
  simp only [add_zero, show 2 * (n + 1) = 2 * n + 2 by omega] at h0 h1
  push_cast at hv
  have hsum : (seqB l n : ℤ) ^ 2 + (seqB l (n + 1) : ℤ) ^ 2 =
      ((l : ℤ) ^ 2 + 4) * seqA l (2 * n + 1) := by
    have hsign : (-1 : ℤ) ^ n + (-1 : ℤ) ^ (n + 1) = 0 := by
      rw [pow_succ]
      ring
    linear_combination h0 + h1 + hv - (seqB l 0 : ℤ) * hsign
  exact_mod_cast hsum

/-! ### Cassini identities and strict product positivity -/

/-- Cassini's identity for Fibonacci numbers: `f_{n + 1} * f_{n - 1} - f_n^2 = (-1)^n` for
`1 ≤ n`. -/
theorem cassini_fib {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (n + 1) : ℤ) * Nat.fib (n - 1) - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n :=
  Nat.fib_add_one_mul_fib_sub_one_sub_sq hn

/-- Generalized Cassini identity for `seqA`: `a_{n + 1} * a_{n - 1} - a_n^2 = (-1)^n` for
`1 ≤ n`. -/
theorem prop_3_2_i (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (seqA l (n + 1) : ℤ) * seqA l (n - 1) - (seqA l n : ℤ) ^ 2 = (-1) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (seqA l (k + 1 + 2) : ℤ) * seqA l (k + 1) - (seqA l (k + 2) : ℤ) ^ 2
        = ((l : ℤ) * seqA l (k + 2) + seqA l (k + 1)) * seqA l (k + 1) -
            (seqA l (k + 2) : ℤ) * ((l : ℤ) * seqA l (k + 1) + seqA l k) := by
          rw [sq, seqA_add_two l (k + 1), seqA_add_two l k]
          push_cast
          ring
      _ = -((seqA l (k + 2) : ℤ) * seqA l k - (seqA l (k + 1) : ℤ) ^ 2) := by ring
      _ = (-1) ^ (k + 1 + 1) := by
          rw [ih, pow_succ _ (k + 1)]
          ring

/-- Generalized Cassini identity for `seqB`:
`b_{n + 1} * b_{n - 1} - b_n^2 = (-1)^{n - 1} * (l^2 + 4)` for `1 ≤ n`. -/
theorem prop_3_2_ii (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (seqB l (n + 1) : ℤ) * seqB l (n - 1) - (seqB l n : ℤ) ^ 2 =
      (-1) ^ (n - 1) * ((l : ℤ) ^ 2 + 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero =>
    change ((l * seqB l 1 + seqB l 0 : ℕ) : ℤ) * seqB l 0 - (seqB l 1 : ℤ) ^ 2 =
      (-1) ^ 0 * ((l : ℤ) ^ 2 + 4)
    rw [seqB_one, seqB_zero]
    push_cast
    ring
  | succ k ih =>
    calc
      (seqB l (k + 1 + 2) : ℤ) * seqB l (k + 1) - (seqB l (k + 2) : ℤ) ^ 2
        = ((l : ℤ) * seqB l (k + 2) + seqB l (k + 1)) * seqB l (k + 1) -
            (seqB l (k + 2) : ℤ) * ((l : ℤ) * seqB l (k + 1) + seqB l k) := by
          rw [sq, seqB_add_two l (k + 1), seqB_add_two l k]
          push_cast
          ring
      _ = -((seqB l (k + 2) : ℤ) * seqB l k - (seqB l (k + 1) : ℤ) ^ 2) := by ring
      _ = (-1) ^ (k + 1) * ((l : ℤ) ^ 2 + 4) := by
          rw [ih, pow_succ]
          ring

/-- Cassini's identity for Lucas numbers: `l_{n + 1} * l_{n - 1} - l_n^2 = 5 * (-1)^{n - 1}` for
`1 ≤ n`. -/
theorem cassini_lucas {n : ℕ} (hn : 1 ≤ n) :
    (Nat.lucas (n + 1) : ℤ) * Nat.lucas (n - 1) - (Nat.lucas n : ℤ) ^ 2 =
      5 * (-1) ^ (n - 1) := by
  simpa [seqB_one_eq_lucas, mul_comm] using prop_3_2_ii 1 hn

/-- Witness (`l = 1, n = 1`) showing that `b_{n + 1} * b_{n - 1} - b_n^2` equals
`(-1)^{n - 1} * (l^2 + 4)` rather than `(-1)^n * (l^2 + 4)`. -/
theorem prop_3_2_ii_printed_sign_counterexample :
    ∃ l n : ℕ, l ≠ 0 ∧ 1 ≤ n ∧
      (seqB l (n + 1) : ℤ) * seqB l (n - 1) - (seqB l n : ℤ) ^ 2 ≠
        (-1) ^ n * ((l : ℤ) ^ 2 + 4) := by
  refine ⟨1, 1, by decide, by decide, ?_⟩
  decide

private theorem sq_add_two_le_seqB {l n : ℕ} (hl : l ≠ 0) (hn : 2 ≤ n) :
    l ^ 2 + 2 ≤ seqB l n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k using Nat.twoStepInduction with
  | zero =>
    change l ^ 2 + 2 ≤ l * seqB l 1 + seqB l 0
    rw [seqB_one, seqB_zero]
    exact le_of_eq (by ring)
  | one =>
    have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl
    have h3 : seqB l 3 = l * (l ^ 2 + 2) + l := by
      change l * (l * seqB l 1 + seqB l 0) + seqB l 1 = l * (l ^ 2 + 2) + l
      rw [seqB_one, seqB_zero]
      ring
    rw [show 1 + 2 = 3 from rfl, h3]
    have hmul : 1 * (l ^ 2 + 2) ≤ l * (l ^ 2 + 2) := Nat.mul_le_mul_right _ hl1
    omega
  | more k _ ih1 =>
    have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl
    rw [show k + 2 + 2 = (k + 2) + 2 from rfl, seqB_add_two]
    have hmul : 1 * (l ^ 2 + 2) ≤ l * seqB l (k + 1 + 2) :=
      Nat.mul_le_mul hl1 ih1
    omega

/-- For `l ≠ 0` and `1 ≤ n`, `seqB l (n + 1) * seqB l (n - 1)` is strictly positive, proved via the
generalized Cassini identity `prop_3_2_ii`. -/
theorem seqB_mul_pred_pos {l n : ℕ} (hl : l ≠ 0) (hn : 1 ≤ n) :
    0 < seqB l (n + 1) * seqB l (n - 1) := by
  have hcas := prop_3_2_ii l hn
  have hpos_int : (0 : ℤ) < (seqB l (n + 1) : ℤ) * seqB l (n - 1) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Nat.sub_self, pow_zero, one_mul] at hcas ⊢
      nlinarith [sq_nonneg (seqB l 1 : ℤ), sq_nonneg (l : ℤ)]
    · have hbn : (l : ℤ) ^ 2 + 2 ≤ seqB l n := by
        exact_mod_cast sq_add_two_le_seqB hl hn2
      have hbn_sq : ((l : ℤ) ^ 2 + 2) ^ 2 ≤ (seqB l n : ℤ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbn 2
      have hl1 : (1 : ℤ) ≤ l := by exact_mod_cast Nat.pos_of_ne_zero hl
      have hl4 : (1 : ℤ) ≤ (l : ℤ) ^ 4 := one_le_pow₀ hl1
      have hsign : (-1 : ℤ) ≤ (-1 : ℤ) ^ (n - 1) := by
        rcases Nat.even_or_odd (n - 1) with hm | hm
        · rw [Even.neg_one_pow hm]; omega
        · rw [Odd.neg_one_pow hm]
      have hd : (0 : ℤ) ≤ (l : ℤ) ^ 2 + 4 := by positivity
      have hmin : -((l : ℤ) ^ 2 + 4) ≤ (-1 : ℤ) ^ (n - 1) * ((l : ℤ) ^ 2 + 4) := by
        have := mul_le_mul_of_nonneg_right hsign hd
        linarith
      nlinarith
  exact_mod_cast hpos_int

/-! ### Parity and modulo-`4` congruences for `seqB` -/

/-- When `l` is even, `seqB l n` is even for every `n : ℕ`. -/
theorem prop_3_3_i {l : ℕ} (hl : Even l) (n : ℕ) : Even (seqB l n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, rfl⟩
  | one => simpa using hl
  | more n ih0 _ =>
    rw [seqB_add_two]
    exact (hl.mul_right _).add ih0

private theorem seqB_add_three (l n : ℕ) :
    seqB l (n + 3) = (l ^ 2 + 1) * seqB l (n + 1) + l * seqB l n := by
  calc
    seqB l (n + 3) = l * seqB l (n + 2) + seqB l (n + 1) := seqB_add_two l (n + 1)
    _ = l * (l * seqB l (n + 1) + seqB l n) + seqB l (n + 1) := by rw [seqB_add_two]
    _ = (l ^ 2 + 1) * seqB l (n + 1) + l * seqB l n := by ring

/-- When `l` is odd, `seqB l n` is even if and only if `n ≡ 0 [MOD 3]`. -/
theorem prop_3_3_ii {l : ℕ} (hl : Odd l) (n : ℕ) :
    Even (seqB l n) ↔ n ≡ 0 [MOD 3] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [seqB_zero, Nat.ModEq.refl, iff_true]
      exact ⟨1, rfl⟩
    | 1 =>
      simp only [seqB_one, Nat.not_even_iff_odd.mpr hl, false_iff]
      decide
    | 2 =>
      have hodd2 : Odd (seqB l 2) := by
        rw [show (2 : ℕ) = 0 + 2 from rfl, seqB_add_two, seqB_one, seqB_zero]
        rcases hl.mul hl with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      simp only [Nat.not_even_iff_odd.mpr hodd2, false_iff]
      decide
    | m + 3 =>
      have hev_l2 : Even (l ^ 2 + 1) := by
        rcases hl with ⟨k, rfl⟩
        exact ⟨2 * k ^ 2 + 2 * k + 1, by ring⟩
      have hstep : Even (seqB l (m + 3)) ↔ Even (seqB l m) := by
        rw [seqB_add_three, Nat.even_add, iff_true_intro (hev_l2.mul_right _), true_iff,
          Nat.even_mul, iff_false_intro (Nat.not_even_iff_odd.mpr hl), false_or]
      have hmod : (m + 3) ≡ 0 [MOD 3] ↔ m ≡ 0 [MOD 3] := by
        simp [Nat.ModEq]
      rw [hstep, ih m (by omega), hmod]

private theorem seqB_mul_pred_four_decomp {l n : ℕ} (hl : Odd l) (hn : 1 ≤ n)
    (h3 : n ≡ 0 [MOD 3]) :
    ∃ q : ℤ, ((seqB l (n - 1) * seqB l (n + 1) : ℕ) : ℤ) = 4 * q + (-1 : ℤ) ^ (n - 1) := by
  have hcas := prop_3_2_ii l hn
  obtain ⟨u, hu⟩ := (prop_3_3_ii hl n).mpr h3
  obtain ⟨t, ht⟩ := hl
  refine ⟨(u : ℤ) ^ 2 + (-1 : ℤ) ^ (n - 1) * ((t : ℤ) ^ 2 + t + 1), ?_⟩
  have hbn : (seqB l n : ℤ) = 2 * u := by
    rw [hu]
    push_cast
    ring
  have hlz : (l : ℤ) = 2 * t + 1 := by exact_mod_cast ht
  push_cast
  rw [hbn, hlz] at hcas
  linear_combination hcas

/-- When `l` is odd, `1 ≤ n`, and `n ≡ 0 [MOD 6]`, `b_{n - 1} * b_{n + 1} ≡ 3 [MOD 4]`. -/
theorem prop_3_3_iii {l n : ℕ} (hl : Odd l) (hn : 1 ≤ n) (hmod : n ≡ 0 [MOD 6]) :
    seqB l (n - 1) * seqB l (n + 1) ≡ 3 [MOD 4] := by
  have h3 : n ≡ 0 [MOD 3] := hmod.of_dvd (by decide)
  have hodd : Odd (n - 1) := by
    change n % 6 = 0 at hmod
    exact ⟨n / 2 - 1, by omega⟩
  obtain ⟨q, hq⟩ := seqB_mul_pred_four_decomp hl hn h3
  rw [Odd.neg_one_pow hodd] at hq
  have hmodz : ((seqB l (n - 1) * seqB l (n + 1) % 4 : ℕ) : ℤ) = 3 := by
    rw [Int.natCast_emod]
    omega
  change (seqB l (n - 1) * seqB l (n + 1)) % 4 = 3
  exact_mod_cast hmodz

/-- When `l` is odd and `n ≡ 3 [MOD 6]`, `b_{n - 1} * b_{n + 1} ≡ 1 [MOD 4]`. -/
theorem prop_3_3_iv {l n : ℕ} (hl : Odd l) (hmod : n ≡ 3 [MOD 6]) :
    seqB l (n - 1) * seqB l (n + 1) ≡ 1 [MOD 4] := by
  have hn : 1 ≤ n := by
    change n % 6 = 3 at hmod
    omega
  have h3 : n ≡ 0 [MOD 3] := by
    change n % 6 = 3 at hmod
    change n % 3 = 0
    omega
  have heven : Even (n - 1) := by
    change n % 6 = 3 at hmod
    exact ⟨n / 2, by omega⟩
  obtain ⟨q, hq⟩ := seqB_mul_pred_four_decomp hl hn h3
  rw [Even.neg_one_pow heven] at hq
  have hmodz : ((seqB l (n - 1) * seqB l (n + 1) % 4 : ℕ) : ℤ) = 1 := by
    rw [Int.natCast_emod]
    omega
  change (seqB l (n - 1) * seqB l (n + 1)) % 4 = 1
  exact_mod_cast hmodz

/-- Counterexample (`l = 2, n = 6`) showing that `b_{n - 1} * b_{n + 1} ≡ 3 [MOD 4]` fails when `l`
is a nonzero even natural number. -/
theorem prop_3_3_iii_even_counterexample :
    ∃ l n : ℕ, l ≠ 0 ∧ 1 ≤ n ∧ n ≡ 0 [MOD 6] ∧
      ¬ (seqB l (n - 1) * seqB l (n + 1) ≡ 3 [MOD 4]) := by
  refine ⟨2, 6, by decide, by decide, by decide, ?_⟩
  decide

/-- Counterexample (`l = 2, n = 3`) showing that `b_{n - 1} * b_{n + 1} ≡ 1 [MOD 4]` fails when `l`
is a nonzero even natural number. -/
theorem prop_3_3_iv_even_counterexample :
    ∃ l n : ℕ, l ≠ 0 ∧ 1 ≤ n ∧ n ≡ 3 [MOD 6] ∧
      ¬ (seqB l (n - 1) * seqB l (n + 1) ≡ 1 [MOD 4]) := by
  refine ⟨2, 3, by decide, by decide, by decide, ?_⟩
  decide

/-! ### Bilateral `seqAZ`, `(l, 1, p + 2q, q l)`-numbers `seqU`, and `setM3` expansion -/

/-- Bilateral integer extension `(a_k)_{k ∈ ℤ}` of `seqA l` satisfying
`a_{-n} = (-1)^{n + 1} * a_n` for all `n : ℕ`. -/
def seqAZ (l : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (seqA l k.toNat : ℤ) else (-1 : ℤ) ^ ((-k).toNat + 1) * seqA l (-k).toNat

/-- Explicit piecewise definition of `seqAZ`. -/
theorem seqAZ_def (l : ℕ) (k : ℤ) :
    seqAZ l k =
      if 0 ≤ k then (seqA l k.toNat : ℤ) else
        (-1 : ℤ) ^ ((-k).toNat + 1) * seqA l (-k).toNat := by
  rfl

/-- On nonnegative integer casts, `seqAZ l n` equals `seqA l n`. -/
@[simp, grind =]
theorem seqAZ_natCast (l n : ℕ) : seqAZ l n = seqA l n := by
  simp [seqAZ]

/-- Reflection formula `seqAZ l (-n) = (-1)^{n + 1} * seqA l n` for all `n : ℕ`. -/
@[simp, grind =]
theorem seqAZ_neg_natCast (l n : ℕ) : seqAZ l (-(n : ℤ)) = (-1) ^ (n + 1) * seqA l n := by
  cases n with
  | zero => simp [seqAZ]
  | succ m =>
    have hnot : ¬ (0 ≤ -((m + 1 : ℕ) : ℤ)) := by omega
    have hto : (- -((m + 1 : ℕ) : ℤ)).toNat = m + 1 := by omega
    rw [seqAZ_def]
    split_ifs
    rw [hto]

/-- Value `seqAZ l (-1) = 1`. -/
@[simp, grind =]
theorem seqAZ_neg_one (l : ℕ) : seqAZ l (-1) = 1 := by
  simpa using seqAZ_neg_natCast l 1

/-- Bilateral second-order recurrence `seqAZ l (k + 2) = l * seqAZ l (k + 1) + seqAZ l k` over
`ℤ`. -/
theorem seqAZ_add_two (l : ℕ) (k : ℤ) :
    seqAZ l (k + 2) = (l : ℤ) * seqAZ l (k + 1) + seqAZ l k := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2, seqAZ_natCast, seqAZ_natCast, seqAZ_natCast, seqA_add_two]
    push_cast
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    subst hm
    match m with
    | 0 =>
      have h0 : -((0 + 1 : ℕ) : ℤ) + 1 = ((0 : ℕ) : ℤ) := by omega
      have h1 : -((0 + 1 : ℕ) : ℤ) + 2 = ((1 : ℕ) : ℤ) := by omega
      rw [h0, h1, seqAZ_natCast, seqAZ_natCast, seqAZ_neg_natCast]
      simp
    | 1 =>
      have h0 : -((1 + 1 : ℕ) : ℤ) + 1 = -1 := by omega
      have h1 : -((1 + 1 : ℕ) : ℤ) + 2 = ((0 : ℕ) : ℤ) := by omega
      rw [h0, h1, seqAZ_natCast, seqAZ_neg_one, seqAZ_neg_natCast]
      simp [seqA_add_two]
    | r + 2 =>
      have h1 : -((r + 2 + 1 : ℕ) : ℤ) + 1 = -((r + 2 : ℕ) : ℤ) := by push_cast; ring
      have h2 : -((r + 2 + 1 : ℕ) : ℤ) + 2 = -((r + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2, seqAZ_neg_natCast, seqAZ_neg_natCast, seqAZ_neg_natCast,
        seqA_add_two l (r + 1)]
      push_cast
      rw [pow_succ (-1 : ℤ) (r + 3), pow_succ (-1 : ℤ) (r + 2)]
      ring

/-- The two-parameter `(l, 1, p + 2q, q * l)`-sequence `u_n^{p, q} = p * a_{n - 1} + q * b_n` over
`ℤ`. -/
def seqU (l : ℕ) (p q : ℤ) (n : ℕ) : ℤ :=
  p * seqAZ l ((n : ℤ) - 1) + q * seqB l n

/-- Explicit formula for `seqU` in terms of `seqAZ` and `seqB`. -/
theorem seqU_def (l : ℕ) (p q : ℤ) (n : ℕ) :
    seqU l p q n = p * seqAZ l ((n : ℤ) - 1) + q * seqB l n := by
  rfl

/-- Initial value `seqU l p q 0 = p + 2 * q`. -/
@[simp, grind =]
theorem seqU_zero (l : ℕ) (p q : ℤ) : seqU l p q 0 = p + 2 * q := by
  simp [seqU]
  ring

/-- Initial value `seqU l p q 1 = q * l`. -/
@[grind =]
theorem seqU_one (l : ℕ) (p q : ℤ) : seqU l p q 1 = q * l := by
  have h0 : ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) := by omega
  rw [seqU_def, h0, seqAZ_natCast, seqA_zero, seqB_one]
  ring

/-- Successor formula `seqU l p q (n + 1) = p * a_n + q * b_{n + 1}`. -/
@[simp, grind =]
theorem seqU_succ (l : ℕ) (p q : ℤ) (n : ℕ) :
    seqU l p q (n + 1) = p * seqA l n + q * seqB l (n + 1) := by
  have hn : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  rw [seqU_def, hn, seqAZ_natCast]

/-- Second-order recurrence `seqU l p q (n + 2) = l * seqU l p q (n + 1) + seqU l p q n`. -/
@[grind =]
theorem seqU_add_two (l : ℕ) (p q : ℤ) (n : ℕ) :
    seqU l p q (n + 2) = (l : ℤ) * seqU l p q (n + 1) + seqU l p q n := by
  have h2 : ((n + 2 : ℕ) : ℤ) - 1 = (((n : ℤ) - 1) + 2) := by push_cast; ring
  have h1 : ((n + 1 : ℕ) : ℤ) - 1 = (((n : ℤ) - 1) + 1) := by push_cast; ring
  rw [seqU_def, seqU_def, seqU_def, h2, h1, seqAZ_add_two, seqB_add_two]
  push_cast
  ring

/-- Zero-parameter identity `seqU l 0 0 n = 0`. -/
@[simp, grind =]
theorem seqU_zero_zero (l n : ℕ) : seqU l 0 0 n = 0 := by
  simp [seqU_def]

/-- Scalar homogeneity `c * seqU l p q n = seqU l (c * p) (c * q) n` in `(p, q)`. -/
theorem seqU_smul (l : ℕ) (c p q : ℤ) (n : ℕ) :
    c * seqU l p q n = seqU l (c * p) (c * q) n := by
  simp only [seqU_def]
  ring

/-- Additivity `seqU l p q n + seqU l p' q' n = seqU l (p + p') (q + q') n` in `(p, q)`. -/
theorem seqU_add_params (l : ℕ) (p q p' q' : ℤ) (n : ℕ) :
    seqU l p q n + seqU l p' q' n = seqU l (p + p') (q + q') n := by
  simp only [seqU_def]
  ring

/-- Negation `-seqU l p q n = seqU l (-p) (-q) n` in `(p, q)`. -/
theorem seqU_neg_params (l : ℕ) (p q : ℤ) (n : ℕ) :
    -seqU l p q n = seqU l (-p) (-q) n := by
  simp only [seqU_def]
  ring

/-- Linear-combination identity
`c * seqU l p q n + d * seqU l p' q' m = seqU l (c * p) (c * q) n + seqU l (d * p') (d * q') m`. -/
theorem seqU_linear_comb (l : ℕ) (c d p q p' q' : ℤ) (n m : ℕ) :
    c * seqU l p q n + d * seqU l p' q' m =
      seqU l (c * p) (c * q) n + seqU l (d * p') (d * q') m := by
  rw [seqU_smul, seqU_smul]

/-- Shift decomposition expressing `seqU l p q (n + r)` as a `ℤ`-linear combination of
`seqU l p q n` and `seqU l p q (n + 1)` with coefficients `seqU l 1 0 r` and
`seqU l 1 0 (r + 1)`. -/
theorem seqU_add_eq_comb (l : ℕ) (p q : ℤ) (n r : ℕ) :
    seqU l p q (n + r) =
      seqU l p q n * seqU l 1 0 r + seqU l p q (n + 1) * seqU l 1 0 (r + 1) := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more r ih0 ih1 =>
    calc
      seqU l p q (n + (r + 2))
        = (l : ℤ) * seqU l p q (n + (r + 1)) + seqU l p q (n + r) := by
          rw [show n + (r + 2) = (n + r) + 2 by omega, show n + (r + 1) = (n + r) + 1 by omega,
            seqU_add_two]
      _ = seqU l p q n * ((l : ℤ) * seqU l 1 0 (r + 1) + seqU l 1 0 r) +
            seqU l p q (n + 1) * ((l : ℤ) * seqU l 1 0 (r + 2) + seqU l 1 0 (r + 1)) := by
          rw [ih1, ih0]
          ring
      _ = seqU l p q n * seqU l 1 0 (r + 2) + seqU l p q (n + 1) * seqU l 1 0 (r + 3) := by
          rw [← seqU_add_two, ← seqU_add_two]

/-- Over any commutative ring `K`, two consecutive terms `seqU l p q n` and `seqU l p q (n + 1)`
vanish after casting to `K` if and only if the initial values `p + 2 * q` and `q * l` vanish in
`K`. -/
theorem seqU_cast_eq_zero_iff_of_two {K : Type*} [CommRing K] (l : ℕ) (p q : ℤ) (n : ℕ) :
    ((seqU l p q n : K) = 0 ∧ (seqU l p q (n + 1) : K) = 0) ↔
      ((p : K) + 2 * (q : K) = 0 ∧ (q : K) * (l : K) = 0) := by
  induction n with
  | zero =>
    simp only [zero_add, seqU_zero, seqU_one]
    push_cast
    rfl
  | succ n ih =>
    have hrec : (seqU l p q (n + 2) : K) =
        (l : K) * (seqU l p q (n + 1) : K) + (seqU l p q n : K) := by
      have h := congrArg (Int.cast (R := K)) (seqU_add_two l p q n)
      simpa using h
    rw [← ih, hrec]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, mul_zero, zero_add] at h2
      exact ⟨h2, h1⟩
    · rintro ⟨h0, h1⟩
      rw [h0, h1, mul_zero, add_zero]
      exact ⟨rfl, rfl⟩

/-- For `l ≠ 0`, two consecutive terms `seqU l p q n` and `seqU l p q (n + 1)` both equal `0` in
`ℤ` if and only if `p = 0` and `q = 0`. -/
theorem seqU_eq_zero_iff_of_two {l : ℕ} (hl : l ≠ 0) {p q : ℤ} (n : ℕ) :
    seqU l p q n = 0 ∧ seqU l p q (n + 1) = 0 ↔ p = 0 ∧ q = 0 := by
  have h := seqU_cast_eq_zero_iff_of_two (K := ℤ) l p q n
  simp only [Int.cast_id] at h
  rw [h]
  have hlz : (l : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  constructor
  · rintro ⟨hpq, hql⟩
    have hq : q = 0 := (mul_eq_zero.mp hql).resolve_right hlz
    exact ⟨by omega, hq⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Decomposition `p * a_{n + 1} + q * b_n = u_n^{p, q} + u_{n + 1}^{p * l, 0}` valid for all
`n : ℕ`. -/
theorem remark_3_5 (l : ℕ) (p q : ℤ) (n : ℕ) :
    p * (seqA l (n + 1) : ℤ) + q * seqB l n = seqU l p q n + seqU l (p * l) 0 (n + 1) := by
  cases n with
  | zero =>
    simp only [zero_add, seqA_one, seqB_zero, seqU_zero, seqU_one]
    push_cast
    ring
  | succ k =>
    rw [seqU_succ, seqU_succ, seqA_add_two]
    push_cast
    ring

/-- The scalar set `M_3` of finite nonempty sums of `(l^2 + 4) * u_{n_i}^{p_i, q_i}` with
`1 ≤ n_i`. -/
def setM3 (l : ℕ) : Set ℤ :=
  {x : ℤ | ∃ (k : ℕ) (ns : Fin (k + 1) → ℕ) (ps qs : Fin (k + 1) → ℤ),
    (∀ i, 1 ≤ ns i) ∧ x = ∑ i, ((l : ℤ) ^ 2 + 4) * seqU l (ps i) (qs i) (ns i)}

/-- Membership unfolding for `setM3`. -/
theorem setM3_def (l : ℕ) :
    setM3 l = {x : ℤ | ∃ (k : ℕ) (ns : Fin (k + 1) → ℕ) (ps qs : Fin (k + 1) → ℤ),
      (∀ i, 1 ≤ ns i) ∧ x = ∑ i, ((l : ℤ) ^ 2 + 4) * seqU l (ps i) (qs i) (ns i)} := by
  rfl

/-- An integer `x` belongs to `setM3 l` if and only if `(l^2 + 4) ∣ x`. -/
theorem mem_setM3_iff (l : ℕ) (x : ℤ) : x ∈ setM3 l ↔ ((l : ℤ) ^ 2 + 4) ∣ x := by
  constructor
  · rintro ⟨k, ns, ps, qs, _, rfl⟩
    rw [← Finset.mul_sum]
    exact dvd_mul_right _ _
  · rintro ⟨c, rfl⟩
    refine ⟨0, fun _ ↦ 2, fun _ ↦ c, fun _ ↦ 0, fun _ ↦ Nat.le_add_left 1 1, ?_⟩
    simp [seqU_succ]

private theorem seqA_pred_mul_seqB_eq (l : ℕ) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (seqA l (m - 1) : ℤ) * seqB l n =
      seqA l (m + n - 1) + (-1) ^ n * seqAZ l (((m - n : ℕ) : ℤ) - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hn hnm
  cases k with
  | zero =>
    have h := prop_3_1_ii l n' 1
    have hidx1 : n' + 1 + (n' + 1) - 1 = 2 * n' + 1 := by omega
    have hidx2 : ((n' + 1 - (n' + 1) : ℕ) : ℤ) - 1 = -1 := by omega
    rw [add_zero, Nat.add_sub_cancel, hidx1, hidx2, seqAZ_neg_one]
    simpa using h
  | succ k' =>
    have h := prop_3_1_iii l (n' + 1) k'
    have h1 : n' + 1 + (k' + 1) - 1 = (n' + 1) + k' := by omega
    have h2 : n' + 1 + (k' + 1) + (n' + 1) - 1 = 2 * (n' + 1) + k' := by omega
    have h3 : ((n' + 1 + (k' + 1) - (n' + 1) : ℕ) : ℤ) - 1 = (k' : ℤ) := by omega
    rw [h1, h2, h3, seqAZ_natCast]
    exact h

/-- Six-term linear expansion of `((l^2 + 4) * u_n^{p, q}) * ((l^2 + 4) * u_m^{p', q'})` for
`1 ≤ n` and `n ≤ m`. -/
theorem seqU_scaled_mul_expansion (l : ℕ) (p q p' q' : ℤ) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (((l : ℤ) ^ 2 + 4) * seqU l p q n) * (((l : ℤ) ^ 2 + 4) * seqU l p' q' m) =
      ((l : ℤ) ^ 2 + 4) *
        seqU l (((l : ℤ) ^ 2 + 4) * p * q') (((l : ℤ) ^ 2 + 4) * q * q') (m + n) +
      ((l : ℤ) ^ 2 + 4) *
        seqU l ((-1) ^ n * ((l : ℤ) ^ 2 + 4) * p' * q)
          ((-1) ^ n * ((l : ℤ) ^ 2 + 4) * q * q') (m - n) +
      ((l : ℤ) ^ 2 + 4) *
        seqU l ((-1) ^ n * ((l : ℤ) ^ 2 + 4) * p * q') ((-1) ^ n * p * p') (m - n) +
      ((l : ℤ) ^ 2 + 4) *
        seqU l ((-1) ^ n * l * ((l : ℤ) ^ 2 + 4) * p * q') 0 (m - n + 1) +
      ((l : ℤ) ^ 2 + 4) *
        seqU l (((l : ℤ) ^ 2 + 4) * p' * q) (p * p') (m + n - 2) +
      ((l : ℤ) ^ 2 + 4) *
        seqU l (l * ((l : ℤ) ^ 2 + 4) * p' * q) 0 (m + n - 1) := by
  set D : ℤ := (l : ℤ) ^ 2 + 4
  have hun : seqU l p q n = p * seqA l (n - 1) + q * seqB l n := by
    simpa [Nat.sub_add_cancel hn] using seqU_succ l p q (n - 1)
  have hum : seqU l p' q' m = p' * seqA l (m - 1) + q' * seqB l m := by
    have hm1 : 1 ≤ m := hn.trans hnm
    simpa [Nat.sub_add_cancel hm1] using seqU_succ l p' q' (m - 1)
  have hp1 : D * seqA l (n - 1) * seqA l (m - 1) =
      seqB l (m + n - 2) + (-1) ^ n * seqB l (m - n) := by
    have h := prop_3_1_iv_int l (n - 1) (m - n)
    have hm1 : (n - 1) + (m - n) = m - 1 := by omega
    have h2n : 2 * (n - 1) + (m - n) = m + n - 2 := by omega
    have hn1 : (n - 1) + 1 = n := by omega
    rwa [hm1, h2n, hn1] at h
  have hp2 : (seqA l (n - 1) : ℤ) * seqB l m =
      seqA l (m + n - 1) + (-1) ^ n * seqA l (m - n + 1) := by
    have h := prop_3_1_ii l (n - 1) (m - n + 1)
    have hm1 : (n - 1) + (m - n + 1) = m := by omega
    have h2n : 2 * (n - 1) + (m - n + 1) = m + n - 1 := by omega
    have hn1 : (n - 1) + 1 = n := by omega
    rwa [hm1, h2n, hn1] at h
  have hp3 := seqA_pred_mul_seqB_eq l hn hnm
  have hp4 : (seqB l n : ℤ) * seqB l m = seqB l (m + n) + (-1) ^ n * seqB l (m - n) := by
    have h := prop_3_1_i l n (m - n)
    have hm1 : n + (m - n) = m := by omega
    have h2n : 2 * n + (m - n) = m + n := by omega
    rwa [hm1, h2n] at h
  have ht1 : seqU l (D * p * q') (D * q * q') (m + n) =
      D * p * q' * seqA l (m + n - 1) + D * q * q' * seqB l (m + n) := by
    have hmn : (m + n - 1) + 1 = m + n := by omega
    simpa [hmn] using seqU_succ l (D * p * q') (D * q * q') (m + n - 1)
  have ht2 := seqU_def l ((-1) ^ n * D * p' * q) ((-1) ^ n * D * q * q') (m - n)
  have ht34 : ((-1) ^ n * D * p * q') * (seqA l (m - n + 1) : ℤ) +
      ((-1) ^ n * p * p') * seqB l (m - n) =
      seqU l ((-1) ^ n * D * p * q') ((-1) ^ n * p * p') (m - n) +
        seqU l ((-1) ^ n * l * D * p * q') 0 (m - n + 1) := by
    have hr := remark_3_5 l ((-1) ^ n * D * p * q') ((-1) ^ n * p * p') (m - n)
    rw [show (-1) ^ n * D * p * q' * l = (-1) ^ n * l * D * p * q' by ring] at hr
    exact hr
  have ht56 : (D * p' * q) * (seqA l (m + n - 1) : ℤ) + (p * p') * seqB l (m + n - 2) =
      seqU l (D * p' * q) (p * p') (m + n - 2) + seqU l (l * D * p' * q) 0 (m + n - 1) := by
    have hmn : (m + n - 2) + 1 = m + n - 1 := by omega
    have hr := remark_3_5 l (D * p' * q) (p * p') (m + n - 2)
    rw [hmn, show D * p' * q * l = l * D * p' * q by ring] at hr
    exact hr
  rw [hun, hum, ht1, ht2]
  linear_combination
    D * p * p' * hp1 + D ^ 2 * p * q' * hp2 + D ^ 2 * p' * q * hp3 +
      D ^ 2 * q * q' * hp4 + D * ht34 + D * ht56

/-- Witness (`l = 1, n = 2, m = 3, p = 1, q = 0, p' = 0, q' = 1`) showing that the third and fourth
terms in `seqU_scaled_mul_expansion` require the sign `(-1)^n` rather than `(-1)^{n - 1}`. -/
theorem seqU_scaled_mul_line619_sign_counterexample :
    ∃ (l n m : ℕ) (p q p' q' : ℤ),
      l ≠ 0 ∧ 1 ≤ n ∧ n < m ∧
        (((l : ℤ) ^ 2 + 4) * seqU l p q n) * (((l : ℤ) ^ 2 + 4) * seqU l p' q' m) ≠
          ((l : ℤ) ^ 2 + 4) *
            seqU l (((l : ℤ) ^ 2 + 4) * p * q') (((l : ℤ) ^ 2 + 4) * q * q') (m + n) +
          ((l : ℤ) ^ 2 + 4) *
            seqU l ((-1) ^ n * ((l : ℤ) ^ 2 + 4) * p' * q)
              ((-1) ^ n * ((l : ℤ) ^ 2 + 4) * q * q') (m - n) +
          ((l : ℤ) ^ 2 + 4) *
            seqU l ((-1) ^ (n - 1) * ((l : ℤ) ^ 2 + 4) * p * q')
              ((-1) ^ n * p * p') (m - n) +
          ((l : ℤ) ^ 2 + 4) *
            seqU l ((-1) ^ (n - 1) * l * ((l : ℤ) ^ 2 + 4) * p * q') 0 (m - n + 1) +
          ((l : ℤ) ^ 2 + 4) *
            seqU l (((l : ℤ) ^ 2 + 4) * p' * q) (p * p') (m + n - 2) +
          ((l : ℤ) ^ 2 + 4) *
            seqU l (l * ((l : ℤ) ^ 2 + 4) * p' * q) 0 (m + n - 1) := by
  refine ⟨1, 2, 3, 1, 0, 0, 1, by decide, by decide, by decide, ?_⟩
  decide

/-- Zero belongs to `setM3 l`. -/
theorem setM3_zero_mem (l : ℕ) : (0 : ℤ) ∈ setM3 l :=
  (mem_setM3_iff l 0).mpr (dvd_zero _)

/-- `setM3 l` is closed under addition. -/
theorem setM3_add_mem (l : ℕ) {x y : ℤ} (hx : x ∈ setM3 l) (hy : y ∈ setM3 l) :
    x + y ∈ setM3 l :=
  (mem_setM3_iff l _).mpr
    (dvd_add ((mem_setM3_iff l x).mp hx) ((mem_setM3_iff l y).mp hy))

/-- `setM3 l` is closed under negation. -/
theorem setM3_neg_mem (l : ℕ) {x : ℤ} (hx : x ∈ setM3 l) : -x ∈ setM3 l :=
  (mem_setM3_iff l _).mpr (dvd_neg.mpr ((mem_setM3_iff l x).mp hx))

/-- `setM3 l` is closed under multiplication. -/
theorem setM3_mul_mem (l : ℕ) {x y : ℤ} (hx : x ∈ setM3 l) (hy : y ∈ setM3 l) :
    x * y ∈ setM3 l := by
  have hx' := (mem_setM3_iff l x).mp hx
  have hy' := (mem_setM3_iff l y).mp hy
  exact (mem_setM3_iff l _).mpr
    (dvd_trans (dvd_mul_right ((l : ℤ) ^ 2 + 4) ((l : ℤ) ^ 2 + 4)) (mul_dvd_mul hx' hy'))

end Papers.arxiv_1712_01941
