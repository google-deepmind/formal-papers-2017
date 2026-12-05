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

public import Papers.arxiv_1712_01941.Preliminaries
public import Papers.arxiv_1712_01941.Sequences
public import TauCeti.RingTheory.IntegralOrder.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special Quaternion Algebras, `(l, 1, p + 2q, q l)`-Quaternions, and Orders

This module formalizes the quaternion-algebra results of Section 3 of Diana Savin,
*Special numbers, special quaternions and special symbol elements* (`arXiv:1712.01941v1`), under
standard Lean axioms.

First, we establish the splitting and division-algebra classification for rational quaternion
algebras $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$ parameterized by Fibonacci, Lucas, and
metallic-type companion sequences $(a_n)_{n \ge 0}$ (`seqA l`) and $(b_n)_{n \ge 0}$ (`seqB l`),
including a concrete prime-valuation witness for the split family
$\mathbb{H}_{\mathbb{Q}}(-1, b_{n + 1} b_{n - 1})$ at $l = 7, n = 2$.

Second, we introduce the $(l, 1, p + 2q, q l)$-quaternions $U_n^{p, q} \in
\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$ (`quatU α β l p q n`), prove their parameter linearity,
two-generator decomposition over $\mathbb{Z}$, coordinate recurrence relation, and zero
characterization $U_n^{p, q} = 0 \iff p = 0 \wedge q = 0$ for $l \neq 0$.

Third, we analyze the literal set
$$M_1 = \left\{\sum_{i = 1}^n (l^2 + 4) U_{n_i}^{p_i, q_i}\right\} \cup \{1\}$$
(`setM1 α β l`), prove that its non-unital summand set `setS1 α β l` is a free $\mathbb{Z}$-module
of rank $2$, prove that $\mathrm{span}_{\mathbb{Q}}(M_1)$ has dimension $3$ (so no
$\mathbb{Z}$-subalgebra contained in $\mathrm{span}_{\mathbb{Q}}(M_1)$ can be an order), and prove
the sharp necessary and sufficient condition under which the generated $\mathbb{Z}$-subalgebra
$\mathbb{Z}[M_1]$ (`adjoinM1 α β l`) is an order of $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$.

## Main declarations

- `Papers.arxiv_1712_01941.prop_3_4_i`–`Papers.arxiv_1712_01941.prop_3_4_xi`,
  `Papers.arxiv_1712_01941.prop_3_4_vii_seqA`, `Papers.arxiv_1712_01941.prop_3_4_vii_fib`,
  `Papers.arxiv_1712_01941.prop_3_4_vii_seqA_one_counterexample`,
  `Papers.arxiv_1712_01941.prop_3_4_vii_fib_one_counterexample`,
  `Papers.arxiv_1712_01941.prop_3_4_vii_lucas`, `Papers.arxiv_1712_01941.prop_3_4_x_witness`:
  split and division rational quaternion algebras attached to Fibonacci, Lucas, `seqA`, and `seqB`.
- `Papers.arxiv_1712_01941.quatU`, `Papers.arxiv_1712_01941.quatU_linear_comb`,
  `Papers.arxiv_1712_01941.quatU_eq_comb`, `Papers.arxiv_1712_01941.quatU_coord_relation`,
  `Papers.arxiv_1712_01941.remark_3_6`: $(l, 1, p + 2q, q l)$-quaternions, linear and generator
  decompositions, coordinate recurrence, and zero criterion.
- `Papers.arxiv_1712_01941.setS1`, `Papers.arxiv_1712_01941.setM1`,
  `Papers.arxiv_1712_01941.submoduleS1`, `Papers.arxiv_1712_01941.submoduleS1Basis`,
  `Papers.arxiv_1712_01941.finrank_submoduleS1`: literal sets $S_1$ and $M_1$ and rank-$2$ free
  $\mathbb{Z}$-module structure of $S_1$.
- `Papers.arxiv_1712_01941.one_mem_setM1_and_two_notMem_setM1`,
  `Papers.arxiv_1712_01941.finrank_span_rat_setM1`,
  `Papers.arxiv_1712_01941.span_rat_setM1_ne_top`,
  `Papers.arxiv_1712_01941.not_isOrder_of_le_span_setM1`,
  `Papers.arxiv_1712_01941.hamilton_mul_notMem_span_setM1`: counterexamples showing that $M_1$ is
  not additively or multiplicatively closed and spans only a $3$-dimensional $\mathbb{Q}$-subspace.
- `Papers.arxiv_1712_01941.adjoinM1`, `Papers.arxiv_1712_01941.prop_3_8_repaired_iff`,
  `Papers.arxiv_1712_01941.prop_3_8_repaired_int`,
  `Papers.arxiv_1712_01941.prop_3_8_hamilton_isOrder`,
  `Papers.arxiv_1712_01941.prop_3_8_degenerate_not_isOrder`,
  `Papers.arxiv_1712_01941.prop_3_8_nonintegral_not_isOrder`: sharp characterization of when the
  generated $\mathbb{Z}$-subalgebra $\mathbb{Z}[M_1]$ is a $\mathbb{Z}$-order in
  $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$.

## Source correspondence

- `main.tex` (`arXiv:1712.01941v1`), Section 3:
  - Proposition 3.4 (lines 352–418): `prop_3_4_i`–`prop_3_4_xi`, `prop_3_4_vii_seqA`,
    `prop_3_4_vii_fib`, `prop_3_4_vii_seqA_one_counterexample`,
    `prop_3_4_vii_fib_one_counterexample`, `prop_3_4_vii_lucas`, `prop_3_4_x_witness`.
  - $(l, 1, p + 2q, q l)$-quaternions and Remark 3.6 (lines 443–464, 498–501): `quatU`,
    `quatU_def`, `quatU_re`, `quatU_imI`, `quatU_imJ`, `quatU_imK`, `quatU_zero_zero`,
    `quatU_linear_comb`, `quatU_eq_comb`, `quatU_coord_relation`, `remark_3_6`.
  - Proposition 3.8 (lines 530–539): `setS1`, `setM1`, `submoduleS1`, `submoduleS1Basis`,
    `finrank_submoduleS1`, `one_mem_setM1_and_two_notMem_setM1`, `finrank_span_rat_setM1`,
    `span_rat_setM1_ne_top`, `not_isOrder_of_le_span_setM1`, `hamilton_mul_notMem_span_setM1`,
    `adjoinM1`, `prop_3_8_repaired_iff`, `prop_3_8_repaired_int`, `prop_3_8_hamilton_isOrder`,
    `prop_3_8_degenerate_not_isOrder`, `prop_3_8_nonintegral_not_isOrder`.

## Formalization notes

1. **Companion claim in the proof of Proposition 3.4 (vii) (`arXiv:1712.01941v1`, `main.tex` lines
   394–397)**: the proof remarks that $\mathbb{H}_{\mathbb{Q}}(-1, -f_{n + 1} f_{n - 1})$ and
   $\mathbb{H}_{\mathbb{Q}}(-1, -a_{n + 1} a_{n - 1})$ are division algebras for all
   $n \in \mathbb{N}^*$. At $n = 1$, $f_0 = a_0 = 0$, so $-a_2 a_0 = 0$ and
   $\mathbb{H}_{\mathbb{Q}}(-1, 0)$ contains nonzero nilpotent elements ($e_3^2 = 0$;
   `prop_3_4_vii_seqA_one_counterexample`, `prop_3_4_vii_fib_one_counterexample`). For $n \ge 2$
   (and $l \neq 0$), $a_{n + 1} a_{n - 1} > 0$ and both families are division algebras
   (`prop_3_4_vii_seqA`, `prop_3_4_vii_fib`), while for Lucas numbers $l_0 = 2 > 0$ the claim holds
   for all $n \ge 1$ (`prop_3_4_vii_lucas`).
2. **Proposition 3.8 (`arXiv:1712.01941v1`, `main.tex` lines 530–539)**: for any
   $\alpha, \beta \in \mathbb{Q} \setminus \{0\}$ and $l \in \mathbb{N} \setminus \{0\}$, the
   displayed set $M_1 = S_1 \cup \{1\}$ is not closed under addition ($1 \in M_1$ while
   $1 + 1 \notin M_1$, `one_mem_setM1_and_two_notMem_setM1`) or multiplication
   (`hamilton_mul_notMem_span_setM1`). Moreover, every $U_n^{p, q}$ satisfies the linear relation
   $x_4 = l x_3 + x_2$ (`quatU_coord_relation`), so $S_1$ is a free $\mathbb{Z}$-module of rank $2$
   (`finrank_submoduleS1`) and $\mathrm{span}_{\mathbb{Q}}(M_1)$ has dimension $3$ rather than $4$
   (`finrank_span_rat_setM1`, `not_isOrder_of_le_span_setM1`). Passing to the generated
   $\mathbb{Z}$-subalgebra $\mathbb{Z}[M_1]$ (`adjoinM1 α β l`), `prop_3_8_repaired_iff` proves
   that $\mathbb{Z}[M_1]$ is a $\mathbb{Z}$-order in $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$ if
   and only if $l^2 \alpha + \beta \neq 1$ and the three scalar trace/norm combinations
   $(l^2 + 4)^2 (\beta - l^2 \alpha \beta)$,
   $(l^2 + 4)^2 (\alpha + l^2 \beta - (l^2 + 1)^2 \alpha \beta)$, and
   $2 (l^2 + 4)^2 (l \beta - l (l^2 + 1) \alpha \beta)$ belong to $\mathbb{Z}$ (which simplifies to
   $l^2 \alpha + \beta \neq 1$ whenever $\alpha, \beta \in \mathbb{Z}$, `prop_3_8_repaired_int`,
   and fails at $\alpha = 2, \beta = -1, l = 1$, `prop_3_8_degenerate_not_isOrder`, and at
   $\alpha = 1/2, \beta = 1, l = 1$, `prop_3_8_nonintegral_not_isOrder`).
-/

public section

open scoped Quaternion

namespace Papers.arxiv_1712_01941

/-! ### Special rational quaternion algebras (Proposition 3.4) -/

section SpecialQuaternionAlgebras

private lemma seqA_two_mul_add_one_pos (l n : ℕ) : 0 < seqA l (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, seqA_add_two]
    exact Nat.add_pos_right _ ih

/-- For every parameters `l, n : ℕ`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, a_{2n + 1})$ splits. -/
theorem prop_3_4_iii (l n : ℕ) : IsSplitQuaternion ℚ (-1) (seqA l (2 * n + 1) : ℚ) := by
  have hβ : (seqA l (2 * n + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (seqA_two_mul_add_one_pos l n).ne'
  rw [prop_2_5 (by simp) (by norm_num) hβ]
  refine ⟨seqA l n, 1, seqA l (n + 1), Or.inr (Or.inl one_ne_zero), ?_⟩
  have hid := congrArg (Nat.cast (R := ℚ)) (prop_3_1_vi l n)
  push_cast at hid
  linear_combination -hid

/-- For every `n : ℕ`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, f_{2n + 1})$ splits. -/
theorem prop_3_4_i (n : ℕ) : IsSplitQuaternion ℚ (-1) (Nat.fib (2 * n + 1) : ℚ) := by
  simpa only [seqA_one_eq_fib] using prop_3_4_iii 1 n

/-- For every `l, n : ℕ`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, (l^2 + 4) a_{2n + 1})$ splits. -/
theorem prop_3_4_iv (l n : ℕ) :
    IsSplitQuaternion ℚ (-1) (((l : ℚ) ^ 2 + 4) * seqA l (2 * n + 1)) := by
  have ha : (0 : ℚ) < seqA l (2 * n + 1) := by exact_mod_cast seqA_two_mul_add_one_pos l n
  have hβ : ((l : ℚ) ^ 2 + 4) * seqA l (2 * n + 1) ≠ 0 := by positivity
  rw [prop_2_5 (by simp) (by norm_num) hβ]
  refine ⟨seqB l n, 1, seqB l (n + 1), Or.inr (Or.inl one_ne_zero), ?_⟩
  have hid := congrArg (Nat.cast (R := ℚ)) (prop_3_1_vii l n)
  push_cast at hid
  linear_combination -hid

/-- For every `n : ℕ`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, 5 f_{2n + 1})$ splits. -/
theorem prop_3_4_ii (n : ℕ) : IsSplitQuaternion ℚ (-1) (5 * (Nat.fib (2 * n + 1) : ℚ)) := by
  have h5 : ((1 : ℕ) : ℚ) ^ 2 + 4 = 5 := by norm_num
  rw [← h5, ← seqA_one_eq_fib]
  exact prop_3_4_iv 1 n

/-- For every `l : ℕ` and `1 ≤ n`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, a_{2n + 1} a_{2n - 1})$ splits. -/
theorem prop_3_4_vi (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsSplitQuaternion ℚ (-1) ((seqA l (2 * n + 1) : ℚ) * seqA l (2 * n - 1)) := by
  have h2n : 1 ≤ 2 * n := le_trans hn (Nat.le_mul_of_pos_left n (by decide))
  have hcas := congrArg (Int.cast (R := ℚ)) (prop_3_2_i l h2n)
  push_cast at hcas
  have hpow : (-1 : ℚ) ^ (2 * n) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hpow] at hcas
  have hpos : (0 : ℚ) < (seqA l (2 * n + 1) : ℚ) * seqA l (2 * n - 1) := by
    nlinarith [sq_nonneg (seqA l (2 * n) : ℚ)]
  rw [prop_2_5 (by simp) (by norm_num) hpos.ne']
  refine ⟨(-1 : ℚ) ^ n, 1, seqA l (2 * n), Or.inr (Or.inl one_ne_zero), ?_⟩
  have hsq : ((-1 : ℚ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hpow]
  rw [hsq]
  linear_combination hcas

/-- For every `1 ≤ n`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, f_{2n + 1} f_{2n - 1})$ splits. -/
theorem prop_3_4_v {n : ℕ} (hn : 1 ≤ n) :
    IsSplitQuaternion ℚ (-1) ((Nat.fib (2 * n + 1) : ℚ) * Nat.fib (2 * n - 1)) := by
  simpa only [seqA_one_eq_fib] using prop_3_4_vi 1 hn

/-- For every `l ≠ 0` and `1 ≤ n`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, -b_{n + 1} b_{n - 1})$ is a division algebra. -/
theorem prop_3_4_vii {l n : ℕ} (hl : l ≠ 0) (hn : 1 ≤ n) :
    IsDivisionQuaternion ℚ (-1) (-((seqB l (n + 1) : ℚ) * seqB l (n - 1))) := by
  have hpos : (0 : ℚ) < (seqB l (n + 1) : ℚ) * seqB l (n - 1) := by
    exact_mod_cast seqB_mul_pred_pos hl hn
  exact isDivisionQuaternion_of_neg (by norm_num) (neg_lt_zero.mpr hpos)

/-- For every `l ≠ 0` and `2 ≤ n`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, -a_{n + 1} a_{n - 1})$ is a division algebra. -/
theorem prop_3_4_vii_seqA {l n : ℕ} (hl : l ≠ 0) (hn : 2 ≤ n) :
    IsDivisionQuaternion ℚ (-1) (-((seqA l (n + 1) : ℚ) * seqA l (n - 1))) := by
  have hpos_nat : 0 < seqA l (n + 1) * seqA l (n - 1) :=
    Nat.mul_pos (seqA_pos hl (Nat.le_add_left 1 n)) (seqA_pos hl (Nat.le_sub_of_add_le hn))
  have hpos : (0 : ℚ) < (seqA l (n + 1) : ℚ) * seqA l (n - 1) := by exact_mod_cast hpos_nat
  exact isDivisionQuaternion_of_neg (by norm_num) (neg_lt_zero.mpr hpos)

/-- For every `2 ≤ n`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, -f_{n + 1} f_{n - 1})$ is a division algebra. -/
theorem prop_3_4_vii_fib {n : ℕ} (hn : 2 ≤ n) :
    IsDivisionQuaternion ℚ (-1) (-((Nat.fib (n + 1) : ℚ) * Nat.fib (n - 1))) := by
  simpa only [seqA_one_eq_fib] using prop_3_4_vii_seqA one_ne_zero hn

/-- At $n = 1$, $a_0 = 0$ forces $-a_{1 + 1} a_{1 - 1} = 0$, so for every $l \in \mathbb{N}$ the
rational quaternion algebra $\mathbb{H}_{\mathbb{Q}}(-1, -a_{1 + 1} a_{1 - 1})$ has nonzero
nilpotent generator $e_3$ and is not a division algebra. -/
theorem prop_3_4_vii_seqA_one_counterexample (l : ℕ) :
    -((seqA l (1 + 1) : ℚ) * seqA l (1 - 1)) = 0 ∧
      ¬ IsDivisionQuaternion ℚ (-1) (-((seqA l (1 + 1) : ℚ) * seqA l (1 - 1))) := by
  have h0 : -((seqA l (1 + 1) : ℚ) * seqA l (1 - 1)) = 0 := by simp
  refine ⟨h0, ?_⟩
  rw [h0, isDivisionQuaternion_iff_normSq_eq_zero]
  intro hdiv
  have hne : (⟨0, 0, 1, 0⟩ : ℍ[ℚ,(-1 : ℚ),(0 : ℚ)]) ≠ 0 := by
    intro h
    simpa using congrArg QuaternionAlgebra.imJ h
  exact hne (hdiv ⟨0, 0, 1, 0⟩ (by rw [normSq_eq_coords]; norm_num))

/-- At $n = 1$, $f_0 = 0$ forces $-f_{1 + 1} f_{1 - 1} = 0$, so the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, -f_{1 + 1} f_{1 - 1})$ is not a division algebra. -/
theorem prop_3_4_vii_fib_one_counterexample :
    -((Nat.fib (1 + 1) : ℚ) * Nat.fib (1 - 1)) = 0 ∧
      ¬ IsDivisionQuaternion ℚ (-1) (-((Nat.fib (1 + 1) : ℚ) * Nat.fib (1 - 1))) := by
  simpa only [seqA_one_eq_fib] using prop_3_4_vii_seqA_one_counterexample 1

/-- For every `1 ≤ n`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, -l_{n + 1} l_{n - 1})$ attached to the Lucas sequence is a division
algebra. -/
theorem prop_3_4_vii_lucas {n : ℕ} (hn : 1 ≤ n) :
    IsDivisionQuaternion ℚ (-1) (-((Nat.lucas (n + 1) : ℚ) * Nat.lucas (n - 1))) := by
  simpa only [seqB_one_eq_lucas] using prop_3_4_vii one_ne_zero hn

/-- For every `l ≠ 0` and `1 ≤ n`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(1, b_{n + 1} b_{n - 1})$ splits. -/
theorem prop_3_4_viii {l n : ℕ} (hl : l ≠ 0) (hn : 1 ≤ n) :
    IsSplitQuaternion ℚ 1 ((seqB l (n + 1) : ℚ) * seqB l (n - 1)) := by
  have hβ : ((seqB l (n + 1) : ℚ) * seqB l (n - 1)) ≠ 0 := by
    exact_mod_cast (seqB_mul_pred_pos hl hn).ne'
  rw [prop_2_5 (by simp) one_ne_zero hβ]
  set m : ℕ := seqB l (n + 1) * seqB l (n - 1)
  have hparam := congrArg (Int.cast (R := ℚ)) (prop_2_1_parametrization m 1 1)
  push_cast [m] at hparam
  refine ⟨1 - ((seqB l (n + 1) : ℚ) * seqB l (n - 1)), 2,
    1 + ((seqB l (n + 1) : ℚ) * seqB l (n - 1)), Or.inr (Or.inl (by norm_num)), ?_⟩
  linear_combination hparam

/-- When `l` is odd, `1 ≤ n`, and `n ≡ 0 [MOD 6]`, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, b_{n + 1} b_{n - 1})$ is a division algebra. -/
theorem prop_3_4_ix {l n : ℕ} (hl : Odd l) (hn : 1 ≤ n) (hmod : n ≡ 0 [MOD 6]) :
    IsDivisionQuaternion ℚ (-1) ((seqB l (n + 1) : ℚ) * seqB l (n - 1)) := by
  have h3 : (seqB l (n + 1) * seqB l (n - 1)) % 4 = 3 := by
    rw [mul_comm]
    exact prop_3_3_iii hl hn hmod
  simpa only [Nat.cast_mul] using isDivisionQuaternion_rat_neg_one_of_mod_four_eq_three h3

/-- For `l ≠ 0` and `1 ≤ n`, if every prime $p \equiv 3 \pmod{4}$ dividing $b_{n + 1} b_{n - 1}$
has even $p$-adic valuation in $b_{n + 1} b_{n - 1}$, then the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, b_{n + 1} b_{n - 1})$ splits. -/
theorem prop_3_4_x {l n : ℕ} (hl : l ≠ 0) (hn : 1 ≤ n)
    (heven : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ seqB l (n + 1) * seqB l (n - 1) →
      Even (padicValNat p (seqB l (n + 1) * seqB l (n - 1)))) :
    IsSplitQuaternion ℚ (-1) ((seqB l (n + 1) : ℚ) * seqB l (n - 1)) := by
  have hβ : ((seqB l (n + 1) : ℚ) * seqB l (n - 1)) ≠ 0 := by
    exact_mod_cast (seqB_mul_pred_pos hl hn).ne'
  obtain ⟨x₀, z₀, hxz⟩ := (thm_2_2 (seqB l (n + 1) * seqB l (n - 1))).mpr heven
  rw [prop_2_5 (by simp) (by norm_num) hβ]
  refine ⟨x₀, 1, z₀, Or.inr (Or.inl one_ne_zero), ?_⟩
  have hxz_rat := congrArg (Int.cast (R := ℚ)) hxz
  push_cast at hxz_rat
  linear_combination hxz_rat

/-- Concrete non-vacuity witness at `l = 7, n = 2` ($b_3 b_1 = 364 \cdot 7 = 2548 = 42^2 + 28^2$,
divisible by the prime $7 \equiv 3 \pmod{4}$ with valuation $2$) satisfying all hypotheses and the
splitting conclusion for $\mathbb{H}_{\mathbb{Q}}(-1, b_{n + 1} b_{n - 1})$. -/
theorem prop_3_4_x_witness :
    Odd 7 ∧ ¬ (6 ∣ 2) ∧ (7 ∣ seqB 7 3 * seqB 7 1) ∧
      (∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ seqB 7 3 * seqB 7 1 →
        Even (padicValNat p (seqB 7 3 * seqB 7 1))) ∧
      IsSplitQuaternion ℚ (-1) ((seqB 7 3 : ℚ) * seqB 7 1) := by
  have hprod : seqB 7 3 * seqB 7 1 = 2548 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, seqB_add_two, show 1 + 1 = 0 + 2 from rfl, seqB_add_two,
      seqB_one, seqB_zero]
  have heven : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ seqB 7 3 * seqB 7 1 →
      Even (padicValNat p (seqB 7 3 * seqB 7 1)) :=
    (thm_2_2 (seqB 7 3 * seqB 7 1)).mp ⟨42, 28, by rw [hprod]; norm_num⟩
  refine ⟨⟨3, rfl⟩, by decide, ?_, heven, prop_3_4_x (by decide) (by decide : 1 ≤ 2) heven⟩
  rw [hprod]
  decide

/-- For every natural number $n \equiv 7 \pmod{16}$, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-9, f_n)$ splits. -/
theorem prop_3_4_xi {n : ℕ} (hn : n ≡ 7 [MOD 16]) :
    IsSplitQuaternion ℚ (-9) (Nat.fib n : ℚ) := by
  have hn_pos : 0 < n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact absurd hn (by decide)
    · exact Nat.pos_of_ne_zero hn0
  have hβ : (Nat.fib n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr hn_pos).ne'
  obtain ⟨x, y, hxy⟩ := prop_2_3 hn
  rw [prop_2_5 (by simp) (by norm_num) hβ]
  refine ⟨y, 1, x, Or.inr (Or.inl one_ne_zero), ?_⟩
  have hxy_rat := congrArg (Int.cast (R := ℚ)) hxy
  push_cast at hxy_rat
  linear_combination hxy_rat

end SpecialQuaternionAlgebras

/-! ### `(l, 1, p + 2q, q l)`-quaternions `quatU` and Remark 3.6 -/

section QuatU

/-- The $n$-th $(l, 1, p + 2q, q l)$-quaternion
$U_n^{p, q} = u_n^{p, q} + u_{n + 1}^{p, q} e_1 + u_{n + 2}^{p, q} e_2 + u_{n + 3}^{p, q} e_3$ in
$\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$. -/
def quatU (α β : ℚ) (l : ℕ) (p q : ℤ) (n : ℕ) : ℍ[ℚ,α,β] :=
  ⟨seqU l p q n, seqU l p q (n + 1), seqU l p q (n + 2), seqU l p q (n + 3)⟩

/-- Coordinate unfolding of `quatU`. -/
theorem quatU_def (α β : ℚ) (l : ℕ) (p q : ℤ) (n : ℕ) :
    quatU α β l p q n =
      ⟨seqU l p q n, seqU l p q (n + 1), seqU l p q (n + 2), seqU l p q (n + 3)⟩ := by
  rfl

/-- Real coordinate of `quatU`. -/
@[simp, grind =]
theorem quatU_re (α β : ℚ) (l : ℕ) (p q : ℤ) (n : ℕ) :
    (quatU α β l p q n).re = seqU l p q n := by
  rfl

/-- First imaginary coordinate of `quatU`. -/
@[simp, grind =]
theorem quatU_imI (α β : ℚ) (l : ℕ) (p q : ℤ) (n : ℕ) :
    (quatU α β l p q n).imI = seqU l p q (n + 1) := by
  rfl

/-- Second imaginary coordinate of `quatU`. -/
@[simp, grind =]
theorem quatU_imJ (α β : ℚ) (l : ℕ) (p q : ℤ) (n : ℕ) :
    (quatU α β l p q n).imJ = seqU l p q (n + 2) := by
  rfl

/-- Third imaginary coordinate of `quatU`. -/
@[simp, grind =]
theorem quatU_imK (α β : ℚ) (l : ℕ) (p q : ℤ) (n : ℕ) :
    (quatU α β l p q n).imK = seqU l p q (n + 3) := by
  rfl

/-- For `p = q = 0`, `quatU α β l 0 0 n = 0`. -/
@[simp, grind =]
theorem quatU_zero_zero (α β : ℚ) (l n : ℕ) : quatU α β l 0 0 n = 0 := by
  ext <;> simp

private lemma quatU_smul (α β : ℚ) (l : ℕ) (c p q : ℤ) (n : ℕ) :
    c • quatU α β l p q n = quatU α β l (c * p) (c * q) n := by
  ext <;> simp [← seqU_smul] <;> ring

private lemma quatU_add_params (α β : ℚ) (l : ℕ) (p q p' q' : ℤ) (n : ℕ) :
    quatU α β l p q n + quatU α β l p' q' n = quatU α β l (p + p') (q + q') n := by
  ext <;> simp [← seqU_add_params] <;> ring

private lemma quatU_add_two (α β : ℚ) (l : ℕ) (p q : ℤ) (n : ℕ) :
    quatU α β l p q (n + 2) = (l : ℤ) • quatU α β l p q (n + 1) + quatU α β l p q n := by
  have h0 := seqU_add_two l p q n
  have h1 := seqU_add_two l p q (n + 1)
  have h2 := seqU_add_two l p q (n + 2)
  have h3 := seqU_add_two l p q (n + 3)
  ext
  · simpa using congrArg (Int.cast (R := ℚ)) h0
  · simpa [show n + 2 + 1 = n + 1 + 2 by omega] using congrArg (Int.cast (R := ℚ)) h1
  · simpa [show n + 1 + 2 = n + 2 + 1 by omega] using congrArg (Int.cast (R := ℚ)) h2
  · simpa [show n + 2 + 3 = n + 3 + 2 by omega, show n + 1 + 3 = n + 3 + 1 by omega] using
      congrArg (Int.cast (R := ℚ)) h3

/-- Integer linear combinations of `quatU` absorb scalars into the `(p, q)` parameters:
$c U_n^{p, q} + d U_m^{p', q'} = U_n^{c p, c q} + U_m^{d p', d q'}$. -/
theorem quatU_linear_comb (α β : ℚ) (l : ℕ) (c d p q p' q' : ℤ) (n m : ℕ) :
    c • quatU α β l p q n + d • quatU α β l p' q' m =
      quatU α β l (c * p) (c * q) n + quatU α β l (d * p') (d * q') m := by
  rw [quatU_smul, quatU_smul]

/-- Two-generator decomposition expressing any $U_n^{p, q}$ as a $\mathbb{Z}$-linear combination of
$U_0^{1, 0}$ and $U_1^{1, 0}$:
$U_n^{p, q} = u_n^{p, q} U_0^{1, 0} + u_{n + 1}^{p, q} U_1^{1, 0}$. -/
theorem quatU_eq_comb (α β : ℚ) (l : ℕ) (p q : ℤ) (n : ℕ) :
    quatU α β l p q n =
      seqU l p q n • quatU α β l 1 0 0 + seqU l p q (n + 1) • quatU α β l 1 0 1 := by
  have h2 := congrArg (Int.cast (R := ℚ)) (seqU_add_eq_comb l p q n 2)
  have h3 := congrArg (Int.cast (R := ℚ)) (seqU_add_eq_comb l p q n 3)
  ext
  · simp
  · simp
  · simpa using h2
  · simpa using h3

/-- Every $(l, 1, p + 2q, q l)$-quaternion $U_n^{p, q}$ satisfies the coordinate relation
$(U_n^{p, q})_{e_3} = l (U_n^{p, q})_{e_2} + (U_n^{p, q})_{e_1}$. -/
theorem quatU_coord_relation (α β : ℚ) (l : ℕ) (p q : ℤ) (n : ℕ) :
    (quatU α β l p q n).imK =
      (l : ℚ) * (quatU α β l p q n).imJ + (quatU α β l p q n).imI := by
  have h := congrArg (Int.cast (R := ℚ)) (seqU_add_two l p q (n + 1))
  simpa [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] using h

/-- For any $\alpha, \beta \in \mathbb{Q}$, nonzero parameter $l \neq 0$, integers $p, q \in
\mathbb{Z}$, and $n \in \mathbb{N}$, the $(l, 1, p + 2q, q l)$-quaternion $U_n^{p, q}$ vanishes if
and only if $p = 0$ and $q = 0$. -/
theorem remark_3_6 (α β : ℚ) {l : ℕ} (hl : l ≠ 0) (p q : ℤ) (n : ℕ) :
    quatU α β l p q n = 0 ↔ p = 0 ∧ q = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 : (seqU l p q n : ℚ) = 0 := by
      simpa only [quatU_re, QuaternionAlgebra.re_zero] using congrArg QuaternionAlgebra.re h
    have h1 : (seqU l p q (n + 1) : ℚ) = 0 := by
      simpa only [quatU_imI, QuaternionAlgebra.imI_zero] using congrArg QuaternionAlgebra.imI h
    exact (seqU_eq_zero_iff_of_two hl n).mp ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  · rintro ⟨rfl, rfl⟩
    exact quatU_zero_zero α β l n

end QuatU

/-! ### Literal set `setM1`, counterexamples, rank-2 submodule `submoduleS1`, and repaired order -/

section OrderCharacterization

private lemma quatU_one_zero_zero_eq (α β : ℚ) (l : ℕ) :
    quatU α β l 1 0 0 = ⟨1, 0, 1, (l : ℚ)⟩ := by
  ext <;> simp [quatU_def]

private lemma quatU_one_zero_one_eq (α β : ℚ) (l : ℕ) :
    quatU α β l 1 0 1 = ⟨0, 1, (l : ℚ), (l : ℚ) ^ 2 + 1⟩ := by
  ext <;> simp [quatU_def]
  ring

/-- The set $S_1$ of finite nonempty sums $\sum_{i = 1}^n (l^2 + 4) U_{n_i}^{p_i, q_i}$ in
$\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$. -/
def setS1 (α β : ℚ) (l : ℕ) : Set ℍ[ℚ,α,β] :=
  {x | ∃ (k : ℕ) (ns : Fin (k + 1) → ℕ) (ps qs : Fin (k + 1) → ℤ),
    x = ∑ i, ((l : ℤ) ^ 2 + 4) • quatU α β l (ps i) (qs i) (ns i)}

/-- Definitional unfolding of `setS1`. -/
theorem setS1_def (α β : ℚ) (l : ℕ) :
    setS1 α β l =
      {x | ∃ (k : ℕ) (ns : Fin (k + 1) → ℕ) (ps qs : Fin (k + 1) → ℤ),
        x = ∑ i, ((l : ℤ) ^ 2 + 4) • quatU α β l (ps i) (qs i) (ns i)} := by
  rfl

/-- Membership characterization for `setS1`. -/
@[simp, grind =]
theorem mem_setS1_iff (α β : ℚ) (l : ℕ) (x : ℍ[ℚ,α,β]) :
    x ∈ setS1 α β l ↔
      ∃ (k : ℕ) (ns : Fin (k + 1) → ℕ) (ps qs : Fin (k + 1) → ℤ),
        x = ∑ i, ((l : ℤ) ^ 2 + 4) • quatU α β l (ps i) (qs i) (ns i) := by
  rfl

/-- The literal set $M_1 = S_1 \cup \{1\}$ in $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$. -/
def setM1 (α β : ℚ) (l : ℕ) : Set ℍ[ℚ,α,β] :=
  setS1 α β l ∪ {1}

/-- Definitional unfolding of `setM1`. -/
theorem setM1_def (α β : ℚ) (l : ℕ) :
    setM1 α β l = setS1 α β l ∪ {1} := by
  rfl

/-- Membership characterization for `setM1`. -/
@[simp, grind =]
theorem mem_setM1_iff (α β : ℚ) (l : ℕ) (x : ℍ[ℚ,α,β]) :
    x ∈ setM1 α β l ↔ x ∈ setS1 α β l ∨ x = 1 := by
  rfl

/-- The $\mathbb{Z}$-submodule of $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$ spanned by the two
scaled generators $(l^2 + 4) U_0^{1, 0}$ and $(l^2 + 4) U_1^{1, 0}$. -/
def submoduleS1 (α β : ℚ) (l : ℕ) : Submodule ℤ ℍ[ℚ,α,β] :=
  Submodule.span ℤ
    {((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 0, ((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 1}

/-- Definitional unfolding of `submoduleS1`. -/
theorem submoduleS1_def (α β : ℚ) (l : ℕ) :
    submoduleS1 α β l =
      Submodule.span ℤ
        {((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 0, ((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 1} := by
  rfl

/-- Every element of `submoduleS1 α β l` can be written as a two-term sum, so `submoduleS1` and
`setS1` have the exact same underlying set. -/
theorem coe_submoduleS1_eq_setS1 (α β : ℚ) (l : ℕ) :
    (submoduleS1 α β l : Set ℍ[ℚ,α,β]) = setS1 α β l := by
  set D : ℤ := (l : ℤ) ^ 2 + 4
  ext x
  simp only [SetLike.mem_coe, submoduleS1_def]
  constructor
  · intro hx
    rw [Submodule.mem_span_pair] at hx
    obtain ⟨a, b, rfl⟩ := hx
    refine ⟨1, ![0, 1], ![a, b], ![0, 0], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [smul_comm a D, smul_comm b D, quatU_smul α β l a 1 0 0, quatU_smul α β l b 1 0 1]
    simp only [mul_one, mul_zero]
    rfl
  · rintro ⟨k, ns, ps, qs, rfl⟩
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [quatU_eq_comb α β l (ps i) (qs i) (ns i), smul_add,
      smul_comm D (seqU l (ps i) (qs i) (ns i)),
      smul_comm D (seqU l (ps i) (qs i) (ns i + 1))]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- Restricting the summation indices in `setS1 α β l` to positive natural numbers $n_i \ge 1$
defines the exact same set. -/
theorem setS1_eq_pos_indices (α β : ℚ) (l : ℕ) :
    setS1 α β l =
      {x | ∃ (k : ℕ) (ns : Fin (k + 1) → ℕ) (ps qs : Fin (k + 1) → ℤ),
        (∀ i, 1 ≤ ns i) ∧
          x = ∑ i, ((l : ℤ) ^ 2 + 4) • quatU α β l (ps i) (qs i) (ns i)} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨k, ns, ps, qs, _, hsum⟩ ↦ ⟨k, ns, ps, qs, hsum⟩⟩
  rw [← coe_submoduleS1_eq_setS1, SetLike.mem_coe, submoduleS1_def, Submodule.mem_span_pair] at hx
  obtain ⟨a, b, rfl⟩ := hx
  set D : ℤ := (l : ℤ) ^ 2 + 4
  have hu0 : quatU α β l 1 0 0 = quatU α β l 1 0 2 - (l : ℤ) • quatU α β l 1 0 1 := by
    have hrec := quatU_add_two α β l 1 0 0
    exact eq_sub_of_add_eq' hrec.symm
  have ha2 : quatU α β l a 0 2 = a • quatU α β l 1 0 2 := by
    simpa only [mul_one, mul_zero] using (quatU_smul α β l a 1 0 2).symm
  have hb1 : quatU α β l (b - a * (l : ℤ)) 0 1 = (b - a * (l : ℤ)) • quatU α β l 1 0 1 := by
    simpa only [mul_one, mul_zero] using (quatU_smul α β l (b - a * (l : ℤ)) 1 0 1).symm
  refine ⟨1, ![2, 1], ![a, b - a * (l : ℤ)], ![0, 0], ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · rw [Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hu0, ha2, hb1, smul_sub, smul_sub, ← mul_smul a D, ← mul_smul a D,
      ← mul_smul (a * D) (l : ℤ), ← mul_smul b D, ← mul_smul D a,
      ← mul_smul D (b - a * (l : ℤ)), mul_sub, sub_smul,
      show D * a = a * D by ring, show D * b = b * D by ring,
      show D * (a * (l : ℤ)) = a * D * (l : ℤ) by ring]
    abel

private lemma linearIndependent_generators_S1 (α β : ℚ) (l : ℕ) :
    LinearIndependent ℤ
      ![((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 0, ((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hD : ((l : ℚ) ^ 2 + 4) ≠ 0 := by positivity
  have hre := congrArg QuaternionAlgebra.re hg
  have himI := congrArg QuaternionAlgebra.imI hg
  simp only [quatU_one_zero_zero_eq, quatU_one_zero_one_eq, QuaternionAlgebra.re_add,
    QuaternionAlgebra.imI_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero] at hre himI
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
    mul_one, mul_zero, add_zero, zero_add] at hre himI
  fin_cases i
  · have h0 : (g 0 : ℚ) = 0 := (mul_eq_zero.mp hre).resolve_right hD
    exact_mod_cast h0
  · have h1 : (g 1 : ℚ) = 0 := (mul_eq_zero.mp himI).resolve_right hD
    exact_mod_cast h1

/-- Explicit `2`-element $\mathbb{Z}$-basis of `submoduleS1 α β l` given by $(l^2 + 4) U_0^{1, 0}$
and $(l^2 + 4) U_1^{1, 0}$. -/
noncomputable def submoduleS1Basis (α β : ℚ) (l : ℕ) :
    Module.Basis (Fin 2) ℤ (submoduleS1 α β l) :=
  (Module.Basis.span (linearIndependent_generators_S1 α β l)).map
    (LinearEquiv.ofEq _ _ (by
      rw [submoduleS1_def]
      congr 1
      ext z
      simp [or_comm]))

/-- Definitional characterization of `submoduleS1Basis` on basis indices. -/
theorem submoduleS1Basis_def (α β : ℚ) (l : ℕ) (i : Fin 2) :
    (submoduleS1Basis α β l i : ℍ[ℚ,α,β]) =
      ![((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 0, ((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 1] i := by
  simp [submoduleS1Basis]

/-- The $\mathbb{Z}$-submodule `submoduleS1 α β l` is free of rank $2$ over $\mathbb{Z}$. -/
theorem finrank_submoduleS1 (α β : ℚ) (l : ℕ) :
    Module.finrank ℤ (submoduleS1 α β l) = 2 := by
  rw [Module.finrank, rank_eq_card_basis (submoduleS1Basis α β l), Fintype.card_fin]
  simp

/-- The literal set `setM1 α β l` contains $1$ but does not contain $1 + 1 = 2$, so `setM1 α β l`
is not closed under addition for any $\alpha, \beta \in \mathbb{Q}$ and $l \in \mathbb{N}$. -/
theorem one_mem_setM1_and_two_notMem_setM1 (α β : ℚ) (l : ℕ) :
    (1 : ℍ[ℚ,α,β]) ∈ setM1 α β l ∧ (1 + 1 : ℍ[ℚ,α,β]) ∉ setM1 α β l := by
  refine ⟨Or.inr rfl, ?_⟩
  rw [mem_setM1_iff, ← coe_submoduleS1_eq_setS1, SetLike.mem_coe, submoduleS1_def,
    Submodule.mem_span_pair]
  rintro (⟨a, b, hab⟩ | h1)
  · have hre := congrArg QuaternionAlgebra.re hab
    simp only [quatU_one_zero_zero_eq, quatU_one_zero_one_eq, QuaternionAlgebra.re_add,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one] at hre
    simp only [zsmul_eq_mul, mul_one, mul_zero, add_zero] at hre
    have heq_int : a * ((l : ℤ) ^ 2 + 4) = 2 := by
      have hrat : ((a * ((l : ℤ) ^ 2 + 4) : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by
        push_cast at hre ⊢
        linarith
      exact Int.cast_injective hrat
    have hD : (4 : ℤ) ≤ (l : ℤ) ^ 2 + 4 := by nlinarith [sq_nonneg (l : ℤ)]
    rcases le_or_gt a 0 with ha | ha
    · nlinarith
    · have ha1 : 1 ≤ a := by omega
      nlinarith
  · have hre := congrArg QuaternionAlgebra.re h1
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_one] at hre
    norm_num at hre

private def coordRelMap (α β : ℚ) (l : ℕ) : ℍ[ℚ,α,β] →ₗ[ℚ] ℚ :=
  QuaternionAlgebra.imKₗ α 0 β - (l : ℚ) • QuaternionAlgebra.imJₗ α 0 β -
    QuaternionAlgebra.imIₗ α 0 β

private lemma coordRelMap_apply (α β : ℚ) (l : ℕ) (x : ℍ[ℚ,α,β]) :
    coordRelMap α β l x = x.imK - (l : ℚ) * x.imJ - x.imI :=
  rfl

private lemma span_rat_setM1_eq_ker_coordRelMap (α β : ℚ) (l : ℕ) :
    Submodule.span ℚ (setM1 α β l) = LinearMap.ker (coordRelMap α β l) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (hx | rfl)
    · obtain ⟨k, ns, ps, qs, rfl⟩ := hx
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_zsmul, coordRelMap_apply, quatU_coord_relation, sub_sub, add_comm, sub_self,
        zsmul_zero]
    · simp [LinearMap.mem_ker, coordRelMap_apply]
  · intro x hx
    rw [LinearMap.mem_ker, coordRelMap_apply] at hx
    set S := Submodule.span ℚ (setM1 α β l)
    have hD : ((l : ℚ) ^ 2 + 4) ≠ 0 := by positivity
    have h1 : (1 : ℍ[ℚ,α,β]) ∈ S := Submodule.subset_span (Or.inr rfl)
    have hu0 : ((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 0 ∈ S :=
      Submodule.subset_span (Or.inl ⟨0, ![0], ![1], ![0], by simp⟩)
    have hu1 : ((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 1 ∈ S :=
      Submodule.subset_span (Or.inl ⟨0, ![1], ![1], ![0], by simp⟩)
    have hb2_mem : (⟨0, 0, 1, (l : ℚ)⟩ : ℍ[ℚ,α,β]) ∈ S := by
      have heq : (⟨0, 0, 1, (l : ℚ)⟩ : ℍ[ℚ,α,β]) =
          ((l : ℚ) ^ 2 + 4)⁻¹ • (((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 0) - 1 := by
        rw [quatU_one_zero_zero_eq]
        ext <;> simp [zsmul_eq_mul] <;> field_simp [hD]
        ring
      rw [heq]
      exact S.sub_mem (S.smul_mem _ hu0) h1
    have hb1_mem : (⟨0, 1, 0, 1⟩ : ℍ[ℚ,α,β]) ∈ S := by
      have heq : (⟨0, 1, 0, 1⟩ : ℍ[ℚ,α,β]) =
          ((l : ℚ) ^ 2 + 4)⁻¹ • (((l : ℤ) ^ 2 + 4) • quatU α β l 1 0 1) -
            (l : ℚ) • (⟨0, 0, 1, (l : ℚ)⟩ : ℍ[ℚ,α,β]) := by
        rw [quatU_one_zero_one_eq]
        ext <;> simp [zsmul_eq_mul] <;> field_simp [hD] <;> ring
      rw [heq]
      exact S.sub_mem (S.smul_mem _ hu1) (S.smul_mem _ hb2_mem)
    have hx_eq : x = x.re • (1 : ℍ[ℚ,α,β]) + x.imI • (⟨0, 1, 0, 1⟩ : ℍ[ℚ,α,β]) +
        x.imJ • (⟨0, 0, 1, (l : ℚ)⟩ : ℍ[ℚ,α,β]) := by
      ext <;> simp
      linarith
    rw [hx_eq]
    exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ hb1_mem))
      (S.smul_mem _ hb2_mem)

/-- The $\mathbb{Q}$-span of `setM1 α β l` in $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$ has
dimension $3$ for all $\alpha, \beta \in \mathbb{Q}$ and $l \in \mathbb{N}$. -/
theorem finrank_span_rat_setM1 (α β : ℚ) (l : ℕ) :
    Module.finrank ℚ (Submodule.span ℚ (setM1 α β l)) = 3 := by
  rw [span_rat_setM1_eq_ker_coordRelMap]
  let e : LinearMap.ker (coordRelMap α β l) ≃ₗ[ℚ] Fin 3 → ℚ :=
    { toFun := fun x ↦ ![x.1.re, x.1.imI, x.1.imJ]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl
      invFun := fun v ↦ ⟨⟨v 0, v 1, v 2, (l : ℚ) * v 2 + v 1⟩, by
        rw [LinearMap.mem_ker, coordRelMap_apply]
        ring⟩
      left_inv := fun x ↦ by
        have hx : x.1.imK - (l : ℚ) * x.1.imJ - x.1.imI = 0 := x.2
        ext <;> simp
        linarith
      right_inv := fun v ↦ by
        ext i
        fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- The $\mathbb{Q}$-span of `setM1 α β l` is a proper subspace of
$\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$. -/
theorem span_rat_setM1_ne_top (α β : ℚ) (l : ℕ) :
    Submodule.span ℚ (setM1 α β l) ≠ ⊤ := by
  intro htop
  have hmem : (⟨0, 0, 0, 1⟩ : ℍ[ℚ,α,β]) ∈ LinearMap.ker (coordRelMap α β l) := by
    rw [← span_rat_setM1_eq_ker_coordRelMap, htop]
    exact Submodule.mem_top
  rw [LinearMap.mem_ker, coordRelMap_apply] at hmem
  norm_num at hmem

/-- No $\mathbb{Z}$-subalgebra contained in $\mathrm{span}_{\mathbb{Q}}(M_1)$ can be a
$\mathbb{Z}$-order in $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$. -/
theorem not_isOrder_of_le_span_setM1 (α β : ℚ) (l : ℕ) (Λ : Subalgebra ℤ ℍ[ℚ,α,β])
    (hΛ : (Λ : Set ℍ[ℚ,α,β]) ⊆ Submodule.span ℚ (setM1 α β l)) :
    ¬ TauCeti.IntegralOrder.IsOrder ℚ Λ := by
  intro hord
  have hle : Submodule.span ℚ (Λ : Set ℍ[ℚ,α,β]) ≤ Submodule.span ℚ (setM1 α β l) :=
    Submodule.span_le.mpr hΛ
  rw [hord.span_eq_top, top_le_iff] at hle
  exact span_rat_setM1_ne_top α β l hle

/-- In the rational Hamilton quaternion algebra $\mathbb{H}_{\mathbb{Q}}(-1, -1)$ at $l = 1$, there
exist elements $x, y \in M_1$ whose product $x y$ does not even belong to
$\mathrm{span}_{\mathbb{Q}}(M_1)$ (and in particular $x y \notin M_1$). -/
theorem hamilton_mul_notMem_span_setM1 :
    ∃ x y : ℍ[ℚ,(-1),(-1)],
      x ∈ setM1 (-1) (-1) 1 ∧ y ∈ setM1 (-1) (-1) 1 ∧
        x * y ∉ Submodule.span ℚ (setM1 (-1) (-1) 1) := by
  let x : ℍ[ℚ,(-1),(-1)] := ((1 : ℤ) ^ 2 + 4) • quatU (-1) (-1) 1 1 0 0
  let y : ℍ[ℚ,(-1),(-1)] := ((1 : ℤ) ^ 2 + 4) • quatU (-1) (-1) 1 1 0 1
  refine ⟨x, y, Or.inl ⟨0, ![0], ![1], ![0], by simp [x]⟩,
    Or.inl ⟨0, ![1], ![1], ![0], by simp [y]⟩, ?_⟩
  rw [span_rat_setM1_eq_ker_coordRelMap, LinearMap.mem_ker, coordRelMap_apply]
  have hx : x = ⟨5, 0, 5, 5⟩ := by
    dsimp [x]
    rw [quatU_one_zero_zero_eq]
    ext <;> norm_num
  have hy : y = ⟨0, 5, 5, 10⟩ := by
    dsimp [y]
    rw [quatU_one_zero_one_eq]
    ext <;> norm_num
  rw [hx, hy]
  norm_num

/-- The $\mathbb{Z}$-subalgebra $\mathbb{Z}[M_1]$ generated by `setM1 α β l` inside
$\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$. -/
def adjoinM1 (α β : ℚ) (l : ℕ) : Subalgebra ℤ ℍ[ℚ,α,β] :=
  Algebra.adjoin ℤ (setM1 α β l)

/-- Definitional unfolding of `adjoinM1`. -/
theorem adjoinM1_def (α β : ℚ) (l : ℕ) :
    adjoinM1 α β l = Algebra.adjoin ℤ (setM1 α β l) := by
  rfl

/-- Since $1$ belongs to every $\mathbb{Z}$-subalgebra, adjoining `setM1 α β l` over $\mathbb{Z}$
coincides with adjoining `setS1 α β l`. -/
theorem adjoinM1_eq_adjoin_setS1 (α β : ℚ) (l : ℕ) :
    adjoinM1 α β l = Algebra.adjoin ℤ (setS1 α β l) := by
  apply le_antisymm
  · rw [adjoinM1_def, Algebra.adjoin_le_iff]
    rintro x (hx | rfl)
    · exact Algebra.subset_adjoin hx
    · exact one_mem _
  · exact Algebra.adjoin_mono Set.subset_union_left

private def genG1 (α β : ℚ) (l : ℕ) : ℍ[ℚ,α,β] :=
  ⟨0, 0, (l : ℚ) ^ 2 + 4, ((l : ℚ) ^ 2 + 4) * (l : ℚ)⟩

private def genG2 (α β : ℚ) (l : ℕ) : ℍ[ℚ,α,β] :=
  ⟨0, (l : ℚ) ^ 2 + 4, ((l : ℚ) ^ 2 + 4) * (l : ℚ),
    ((l : ℚ) ^ 2 + 4) * ((l : ℚ) ^ 2 + 1)⟩

private lemma adjoinM1_eq_adjoin_genG1_genG2 (α β : ℚ) (l : ℕ) :
    adjoinM1 α β l = Algebra.adjoin ℤ ({genG1 α β l, genG2 α β l} : Set ℍ[ℚ,α,β]) := by
  set D_int : ℤ := (l : ℤ) ^ 2 + 4
  set u₀ : ℍ[ℚ,α,β] := D_int • quatU α β l 1 0 0
  set u₁ : ℍ[ℚ,α,β] := D_int • quatU α β l 1 0 1
  have hu0_eq : u₀ = algebraMap ℤ ℍ[ℚ,α,β] D_int + genG1 α β l := by
    rw [Algebra.algebraMap_eq_smul_one]
    dsimp only [u₀, D_int, genG1]
    rw [quatU_one_zero_zero_eq]
    ext <;> simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
      QuaternionAlgebra.imK_one] <;> simp [zsmul_eq_mul]
  have hu1_eq : u₁ = genG2 α β l := by
    dsimp only [u₁, D_int, genG2]
    rw [quatU_one_zero_one_eq]
    ext <;> simp [zsmul_eq_mul]
    ring
  rw [adjoinM1_eq_adjoin_setS1]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff, ← coe_submoduleS1_eq_setS1]
    change submoduleS1 α β l ≤
      (Algebra.adjoin ℤ ({genG1 α β l, genG2 α β l} : Set ℍ[ℚ,α,β])).toSubmodule
    rw [submoduleS1_def, Submodule.span_le]
    rintro x (rfl | rfl)
    · change u₀ ∈ Algebra.adjoin ℤ ({genG1 α β l, genG2 α β l} : Set ℍ[ℚ,α,β])
      rw [hu0_eq]
      exact add_mem (algebraMap_mem _ D_int) (Algebra.subset_adjoin (Set.mem_insert _ _))
    · change u₁ ∈ Algebra.adjoin ℤ ({genG1 α β l, genG2 α β l} : Set ℍ[ℚ,α,β])
      rw [hu1_eq]
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  · rw [Algebra.adjoin_le_iff]
    rintro x (rfl | rfl)
    · have hu0_mem : u₀ ∈ Algebra.adjoin ℤ (setS1 α β l) :=
        Algebra.subset_adjoin ⟨0, ![0], ![1], ![0], by simp [u₀, D_int]⟩
      have hg1_eq : genG1 α β l = u₀ - algebraMap ℤ ℍ[ℚ,α,β] D_int :=
        eq_sub_of_add_eq' hu0_eq.symm
      rw [hg1_eq]
      exact sub_mem hu0_mem (algebraMap_mem _ D_int)
    · rw [← hu1_eq]
      exact Algebra.subset_adjoin ⟨0, ![1], ![1], ![0], by simp [u₁, D_int]⟩

private lemma genG1_mul_genG1 (α β : ℚ) (l : ℕ) :
    genG1 α β l * genG1 α β l =
      algebraMap ℚ ℍ[ℚ,α,β] (((l : ℚ) ^ 2 + 4) ^ 2 * (β - (l : ℚ) ^ 2 * α * β)) := by
  ext <;> simp [genG1, QuaternionAlgebra.algebraMap_eq] <;> ring

private lemma genG2_mul_genG2 (α β : ℚ) (l : ℕ) :
    genG2 α β l * genG2 α β l =
      algebraMap ℚ ℍ[ℚ,α,β]
        (((l : ℚ) ^ 2 + 4) ^ 2 * (α + (l : ℚ) ^ 2 * β - ((l : ℚ) ^ 2 + 1) ^ 2 * α * β)) := by
  ext <;> simp [genG2, QuaternionAlgebra.algebraMap_eq] <;> ring

private lemma genG1_mul_genG2_eq (α β : ℚ) (l : ℕ) :
    genG1 α β l * genG2 α β l =
      ⟨((l : ℚ) ^ 2 + 4) ^ 2 * ((l : ℚ) * β - (l : ℚ) * ((l : ℚ) ^ 2 + 1) * α * β),
        -((l : ℚ) ^ 2 + 4) ^ 2 * β, -((l : ℚ) ^ 2 + 4) ^ 2 * (l : ℚ) * α,
        -((l : ℚ) ^ 2 + 4) ^ 2⟩ := by
  ext <;> simp [genG1, genG2] <;> ring

private lemma genG1_anticomm_genG2 (α β : ℚ) (l : ℕ) :
    genG1 α β l * genG2 α β l + genG2 α β l * genG1 α β l =
      algebraMap ℚ ℍ[ℚ,α,β]
        (2 * ((l : ℚ) ^ 2 + 4) ^ 2 * ((l : ℚ) * β - (l : ℚ) * ((l : ℚ) ^ 2 + 1) * α * β)) := by
  ext <;> simp [genG1, genG2, QuaternionAlgebra.algebraMap_eq] <;> ring

private lemma mem_range_intCast_of_algebraMap_mem_adjoinM1 {α β s : ℚ} {l : ℕ}
    (hord : TauCeti.IntegralOrder.IsOrder ℚ (adjoinM1 α β l))
    (hs : algebraMap ℚ ℍ[ℚ,α,β] s ∈ adjoinM1 α β l) :
    s ∈ Set.range (Int.cast : ℤ → ℚ) := by
  obtain ⟨p, hp_monic, hp_eval⟩ := hord.isIntegral hs
  have hp_rat : Polynomial.aeval s p = 0 := by
    apply QuaternionAlgebra.algebraMap_injective (c₁ := α) (c₂ := 0) (c₃ := β)
    rw [map_zero]
    change (IsScalarTower.toAlgHom ℤ ℚ ℍ[ℚ,α,β]) (Polynomial.aeval s p) = 0
    rwa [← Polynomial.aeval_algHom_apply]
  have hint : IsIntegral ℤ s := ⟨p, hp_monic, hp_rat⟩
  simpa using (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint

/-- Sharp necessary and sufficient criterion for the generated $\mathbb{Z}$-subalgebra
`adjoinM1 α β l` to be a $\mathbb{Z}$-order in $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$:
`IsOrder ℚ (adjoinM1 α β l)` holds if and only if $l^2 \alpha + \beta \neq 1$ and the three
reduced-norm and reduced-trace scalars of the generators belong to $\mathbb{Z}$. -/
theorem prop_3_8_repaired_iff (α β : ℚ) (l : ℕ) :
    TauCeti.IntegralOrder.IsOrder ℚ (adjoinM1 α β l) ↔
      (l : ℚ) ^ 2 * α + β ≠ 1 ∧
        ((l : ℚ) ^ 2 + 4) ^ 2 * (β - (l : ℚ) ^ 2 * α * β) ∈ Set.range (Int.cast : ℤ → ℚ) ∧
        ((l : ℚ) ^ 2 + 4) ^ 2 * (α + (l : ℚ) ^ 2 * β - ((l : ℚ) ^ 2 + 1) ^ 2 * α * β) ∈
          Set.range (Int.cast : ℤ → ℚ) ∧
        2 * ((l : ℚ) ^ 2 + 4) ^ 2 * ((l : ℚ) * β - (l : ℚ) * ((l : ℚ) ^ 2 + 1) * α * β) ∈
          Set.range (Int.cast : ℤ → ℚ) := by
  set g₁ : ℍ[ℚ,α,β] := genG1 α β l
  set g₂ : ℍ[ℚ,α,β] := genG2 α β l
  have hg1_mem : g₁ ∈ adjoinM1 α β l := by
    rw [adjoinM1_eq_adjoin_genG1_genG2]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  have hg2_mem : g₂ ∈ adjoinM1 α β l := by
    rw [adjoinM1_eq_adjoin_genG1_genG2]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  constructor
  · intro hord
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hdeg
      let P : Subalgebra ℚ ℍ[ℚ,α,β] :=
        { carrier := {x : ℍ[ℚ,α,β] | x.imK = x.imI + (l : ℚ) * x.imJ}
          mul_mem' := by
            intro x y hx hy
            simp only [Set.mem_ofPred_eq] at hx hy ⊢
            simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.imI_mul,
              QuaternionAlgebra.imJ_mul]
            rw [hx, hy]
            linear_combination -(x.imI * y.imJ - x.imJ * y.imI) * hdeg
          one_mem' := by simp
          add_mem' := by
            intro x y hx hy
            simp only [Set.mem_ofPred_eq, QuaternionAlgebra.imK_add, QuaternionAlgebra.imI_add,
              QuaternionAlgebra.imJ_add] at hx hy ⊢
            linarith
          zero_mem' := by simp
          algebraMap_mem' := fun r ↦ by simp [QuaternionAlgebra.algebraMap_eq] }
      have hadj_le : adjoinM1 α β l ≤ P.restrictScalars ℤ := by
        rw [adjoinM1_eq_adjoin_genG1_genG2, Algebra.adjoin_le_iff]
        rintro x (rfl | rfl)
        · change (genG1 α β l).imK = (genG1 α β l).imI + (l : ℚ) * (genG1 α β l).imJ
          simp [genG1]
          ring
        · change (genG2 α β l).imK = (genG2 α β l).imI + (l : ℚ) * (genG2 α β l).imJ
          simp [genG2]
          ring
      have hspan_le : Submodule.span ℚ (adjoinM1 α β l : Set ℍ[ℚ,α,β]) ≤ P.toSubmodule :=
        Submodule.span_le.mpr hadj_le
      rw [hord.span_eq_top, top_le_iff] at hspan_le
      have hk : (⟨0, 0, 0, 1⟩ : ℍ[ℚ,α,β]) ∈ P.toSubmodule := by
        rw [hspan_le]
        exact Submodule.mem_top
      change (1 : ℚ) = 0 + (l : ℚ) * 0 at hk
      norm_num at hk
    · refine mem_range_intCast_of_algebraMap_mem_adjoinM1 hord ?_
      rw [← genG1_mul_genG1]
      exact mul_mem hg1_mem hg1_mem
    · refine mem_range_intCast_of_algebraMap_mem_adjoinM1 hord ?_
      rw [← genG2_mul_genG2]
      exact mul_mem hg2_mem hg2_mem
    · refine mem_range_intCast_of_algebraMap_mem_adjoinM1 hord ?_
      rw [← genG1_anticomm_genG2]
      exact add_mem (mul_mem hg1_mem hg2_mem) (mul_mem hg2_mem hg1_mem)
  · rintro ⟨hdet, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, ⟨s₃, hs₃⟩⟩
    rw [TauCeti.IntegralOrder.isOrder_iff]
    refine ⟨?_, ?_⟩
    · set B : Set ℍ[ℚ,α,β] := {1, g₁, g₂, g₁ * g₂}
      set W : Submodule ℤ ℍ[ℚ,α,β] := Submodule.span ℤ B
      have h1B : (1 : ℍ[ℚ,α,β]) ∈ W := Submodule.subset_span (by simp [B])
      have hg1B : g₁ ∈ W := Submodule.subset_span (by simp [B])
      have hg2B : g₂ ∈ W := Submodule.subset_span (by simp [B])
      have hg3B : g₁ * g₂ ∈ W := Submodule.subset_span (by simp [B])
      have hg1_sq : g₁ * g₁ = s₁ • (1 : ℍ[ℚ,α,β]) := by
        rw [genG1_mul_genG1, ← hs₁]
        ext <;> simp [zsmul_eq_mul]
      have hg2_sq : g₂ * g₂ = s₂ • (1 : ℍ[ℚ,α,β]) := by
        rw [genG2_mul_genG2, ← hs₂]
        ext <;> simp [zsmul_eq_mul]
      have hg21 : g₂ * g₁ = s₃ • (1 : ℍ[ℚ,α,β]) - g₁ * g₂ := by
        apply eq_sub_of_add_eq'
        rw [genG1_anticomm_genG2, ← hs₃]
        ext <;> simp [zsmul_eq_mul]
      have hmul_B : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ W := by
        rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl)
        · simpa using h1B
        · simpa using hg1B
        · simpa using hg2B
        · simpa using hg3B
        · simpa using hg1B
        · rw [hg1_sq]
          exact W.smul_mem s₁ h1B
        · exact hg3B
        · rw [← mul_assoc, hg1_sq, smul_mul_assoc, one_mul]
          exact W.smul_mem s₁ hg2B
        · simpa using hg2B
        · rw [hg21]
          exact W.sub_mem (W.smul_mem s₃ h1B) hg3B
        · rw [hg2_sq]
          exact W.smul_mem s₂ h1B
        · rw [← mul_assoc, hg21, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hg2_sq,
            mul_smul_comm, mul_one]
          exact W.sub_mem (W.smul_mem s₃ hg2B) (W.smul_mem s₂ hg1B)
        · simpa using hg3B
        · rw [mul_assoc, hg21, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, hg1_sq,
            smul_mul_assoc, one_mul]
          exact W.sub_mem (W.smul_mem s₃ hg1B) (W.smul_mem s₁ hg2B)
        · rw [mul_assoc, hg2_sq, mul_smul_comm, mul_one]
          exact W.smul_mem s₂ hg1B
        · have h33 : (g₁ * g₂) * (g₁ * g₂) = s₃ • (g₁ * g₂) - (s₂ * s₁) • (1 : ℍ[ℚ,α,β]) := by
            calc
              (g₁ * g₂) * (g₁ * g₂) = g₁ * ((g₂ * g₁) * g₂) := by simp [mul_assoc]
              _ = g₁ * ((s₃ • (1 : ℍ[ℚ,α,β]) - g₁ * g₂) * g₂) := by rw [hg21]
              _ = s₃ • (g₁ * g₂) - (g₁ * g₁) * (g₂ * g₂) := by
                    rw [sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm,
                      ← mul_assoc g₁ (g₁ * g₂) g₂, ← mul_assoc g₁ g₁ g₂, mul_assoc (g₁ * g₁) g₂ g₂]
              _ = s₃ • (g₁ * g₂) - (s₂ * s₁) • (1 : ℍ[ℚ,α,β]) := by
                    rw [hg1_sq, hg2_sq, smul_mul_smul_comm, mul_one, mul_comm s₁ s₂]
          rw [h33]
          exact W.sub_mem (W.smul_mem s₃ hg3B) (W.smul_mem (s₂ * s₁) h1B)
      have hW_mul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem a ha =>
          intro y hy
          induction hy using Submodule.span_induction with
          | mem b hb => exact hmul_B a ha b hb
          | zero => simp
          | add u v _ _ ihu ihv =>
            rw [mul_add]
            exact W.add_mem ihu ihv
          | smul c u _ ihu =>
            rw [mul_smul_comm]
            exact W.smul_mem c ihu
        | zero =>
          intro _ _
          simp
        | add u v _ _ ihu ihv =>
          intro y hy
          rw [add_mul]
          exact W.add_mem (ihu y hy) (ihv y hy)
        | smul c u _ ihu =>
          intro y hy
          rw [smul_mul_assoc]
          exact W.smul_mem c (ihu y hy)
      let W_alg : Subalgebra ℤ ℍ[ℚ,α,β] :=
        { W with
          one_mem' := h1B
          mul_mem' := fun {x y} hx hy ↦ hW_mul x hx y hy
          algebraMap_mem' := fun r ↦ by
            rw [Algebra.algebraMap_eq_smul_one]
            exact W.smul_mem r h1B }
      have hadj_le_W : (adjoinM1 α β l).toSubmodule ≤ W := by
        change adjoinM1 α β l ≤ W_alg
        rw [adjoinM1_eq_adjoin_genG1_genG2, Algebra.adjoin_le_iff]
        rintro x (rfl | rfl)
        · exact hg1B
        · exact hg2B
      have hB_fin : B.Finite := by simp [B]
      exact Module.Finite.iff_fg.mpr ((Submodule.fg_span hB_fin).of_le hadj_le_W)
    · rw [eq_top_iff]
      intro x _
      set S := Submodule.span ℚ (adjoinM1 α β l : Set ℍ[ℚ,α,β])
      set L : ℚ := (l : ℚ)
      set D : ℚ := L ^ 2 + 4
      have hD : D ≠ 0 := by positivity
      have hΔ : 1 - (L ^ 2 * α + β) ≠ 0 := sub_ne_zero.mpr hdet.symm
      have h1S : (1 : ℍ[ℚ,α,β]) ∈ S := Submodule.subset_span (one_mem _)
      have hv1 : (⟨0, 0, 1, L⟩ : ℍ[ℚ,α,β]) ∈ S := by
        have heq : (⟨0, 0, 1, L⟩ : ℍ[ℚ,α,β]) = D⁻¹ • g₁ := by
          ext <;> simp [g₁, genG1, L, D] <;> field_simp [hD]
        rw [heq]
        exact S.smul_mem _ (Submodule.subset_span hg1_mem)
      have hv2 : (⟨0, 1, L, L ^ 2 + 1⟩ : ℍ[ℚ,α,β]) ∈ S := by
        have heq : (⟨0, 1, L, L ^ 2 + 1⟩ : ℍ[ℚ,α,β]) = D⁻¹ • g₂ := by
          ext <;> simp [g₂, genG2, L, D] <;> field_simp [hD]
        rw [heq]
        exact S.smul_mem _ (Submodule.subset_span hg2_mem)
      have hv3 : (⟨0, β, L * α, 1⟩ : ℍ[ℚ,α,β]) ∈ S := by
        have heq : (⟨0, β, L * α, 1⟩ : ℍ[ℚ,α,β]) =
            (-(D ^ 2)⁻¹) • (g₁ * g₂) +
              (L * β - L * (L ^ 2 + 1) * α * β) • (1 : ℍ[ℚ,α,β]) := by
          rw [genG1_mul_genG2_eq]
          ext <;> simp [L, D] <;> field_simp [hD]
          ring
        rw [heq]
        exact S.add_mem (S.smul_mem _ (Submodule.subset_span (mul_mem hg1_mem hg2_mem)))
          (S.smul_mem _ h1S)
      let c₃ : ℚ := (x.imK - x.imI - L * x.imJ) / (1 - (L ^ 2 * α + β))
      let c₂ : ℚ := x.imI - β * c₃
      let c₁ : ℚ := x.imJ - L * c₂ - L * α * c₃
      have hx_eq : x = x.re • (1 : ℍ[ℚ,α,β]) + c₁ • (⟨0, 0, 1, L⟩ : ℍ[ℚ,α,β]) +
          c₂ • (⟨0, 1, L, L ^ 2 + 1⟩ : ℍ[ℚ,α,β]) +
          c₃ • (⟨0, β, L * α, 1⟩ : ℍ[ℚ,α,β]) := by
        ext <;> simp [c₁, c₂, c₃]
        · ring
        · ring
        · field_simp [hΔ]
          ring
      rw [hx_eq]
      exact S.add_mem
        (S.add_mem (S.add_mem (S.smul_mem _ h1S) (S.smul_mem _ hv1)) (S.smul_mem _ hv2))
        (S.smul_mem _ hv3)

/-- When $\alpha, \beta \in \mathbb{Z}$, the generated $\mathbb{Z}$-subalgebra
`adjoinM1 (α : ℚ) (β : ℚ) l` is a $\mathbb{Z}$-order in $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$ if
and only if $l^2 \alpha + \beta \neq 1$. -/
theorem prop_3_8_repaired_int (α β : ℤ) (l : ℕ) :
    TauCeti.IntegralOrder.IsOrder ℚ (adjoinM1 (α : ℚ) (β : ℚ) l) ↔
      (l : ℤ) ^ 2 * α + β ≠ 1 := by
  rw [prop_3_8_repaired_iff]
  have h1 : (l : ℚ) ^ 2 * (α : ℚ) + (β : ℚ) ≠ 1 ↔ (l : ℤ) ^ 2 * α + β ≠ 1 := by
    constructor <;> intro h heq <;> apply h <;> exact_mod_cast heq
  have h2 : (((l : ℚ) ^ 2 + 4) ^ 2 * ((β : ℚ) - (l : ℚ) ^ 2 * (α : ℚ) * (β : ℚ))) ∈
      Set.range (Int.cast : ℤ → ℚ) :=
    ⟨((l : ℤ) ^ 2 + 4) ^ 2 * (β - (l : ℤ) ^ 2 * α * β), by push_cast; ring⟩
  have h3 : (((l : ℚ) ^ 2 + 4) ^ 2 *
      ((α : ℚ) + (l : ℚ) ^ 2 * (β : ℚ) - ((l : ℚ) ^ 2 + 1) ^ 2 * (α : ℚ) * (β : ℚ))) ∈
      Set.range (Int.cast : ℤ → ℚ) :=
    ⟨((l : ℤ) ^ 2 + 4) ^ 2 * (α + (l : ℤ) ^ 2 * β - ((l : ℤ) ^ 2 + 1) ^ 2 * α * β), by
      push_cast; ring⟩
  have h4 : (2 * ((l : ℚ) ^ 2 + 4) ^ 2 *
      ((l : ℚ) * (β : ℚ) - (l : ℚ) * ((l : ℚ) ^ 2 + 1) * (α : ℚ) * (β : ℚ))) ∈
      Set.range (Int.cast : ℤ → ℚ) :=
    ⟨2 * ((l : ℤ) ^ 2 + 4) ^ 2 * ((l : ℤ) * β - (l : ℤ) * ((l : ℤ) ^ 2 + 1) * α * β), by
      push_cast; ring⟩
  simp [h1, h2, h3, h4]

/-- In the rational Hamilton quaternion algebra $\mathbb{H}_{\mathbb{Q}}(-1, -1)$, the generated
$\mathbb{Z}$-subalgebra `adjoinM1 (-1) (-1) l` is a $\mathbb{Z}$-order for every $l \in
\mathbb{N}$. -/
theorem prop_3_8_hamilton_isOrder (l : ℕ) :
    TauCeti.IntegralOrder.IsOrder ℚ (adjoinM1 (-1) (-1) l) := by
  have h := (prop_3_8_repaired_int (-1) (-1) l).mpr (by nlinarith [sq_nonneg (l : ℤ)])
  rw [show ((-1 : ℤ) : ℚ) = (-1 : ℚ) by norm_num] at h
  exact h

/-- Intended-domain sharpness witness ($\alpha = 2, \beta = -1, l = 1$, where $\alpha, \beta \in
\mathbb{Q} \setminus \{0\}$ and $l \in \mathbb{N} \setminus \{0\}$ satisfy $l^2 \alpha + \beta =
1$): even the generated $\mathbb{Z}$-subalgebra `adjoinM1 2 (-1) 1` fails to be a
$\mathbb{Z}$-order in $\mathbb{H}_{\mathbb{Q}}(2, -1)$. -/
theorem prop_3_8_degenerate_not_isOrder :
    ¬ TauCeti.IntegralOrder.IsOrder ℚ (adjoinM1 2 (-1) 1) := by
  rw [prop_3_8_repaired_iff]
  norm_num

/-- Intended-domain sharpness witness ($\alpha = 1/2, \beta = 1, l = 1$, where $l^2 \alpha + \beta =
3/2 \neq 1$): `adjoinM1 (1 / 2) 1 1` spans $\mathbb{H}_{\mathbb{Q}}(1/2, 1)$ over $\mathbb{Q}$ yet
is not a $\mathbb{Z}$-order because $(1^2 + 4)^2 (\alpha + \beta - 4 \alpha \beta) = -25/2 \notin
\mathbb{Z}$. -/
theorem prop_3_8_nonintegral_not_isOrder :
    ¬ TauCeti.IntegralOrder.IsOrder ℚ (adjoinM1 (1 / 2) 1 1) := by
  rw [prop_3_8_repaired_iff]
  rintro ⟨_, _, ⟨z, hz⟩, _⟩
  have hz' : (2 * z : ℚ) = -25 := by linarith
  have hz_int : 2 * z = -25 := by exact_mod_cast hz'
  omega

end OrderCharacterization

end Papers.arxiv_1712_01941
