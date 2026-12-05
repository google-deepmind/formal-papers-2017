module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.Enumerative.StirlingAsymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Stirling Approximations, Unimodality, and Mode Asymptotics

This module formalizes the analytic and combinatorial properties of factorials and Stirling
numbers of the second kind stated in the chromatic-polynomial section of Makowsky and Zhang,
*On $P$-unique hypergraphs* (`arXiv:1712.07357v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1712_07357.factorial_isEquivalent_stirling`,
  `Papers.arxiv_1712_07357.tendsto_factorial_div_stirling`: Stirling's asymptotic equivalence
  $n! \sim \sqrt{2 \pi n} (n / e)^n$ and the corresponding ratio limit to $1$.
- `Papers.arxiv_1712_07357.stirlingSecond_newton_ineq`,
  `Papers.arxiv_1712_07357.stirlingSecond_strong_logConcave`,
  `Papers.arxiv_1712_07357.stirlingSecond_strict_logConcave`: Newton's inequality, strong
  log-concavity $k S(n, k)^2 \ge (k + 1) S(n, k - 1) S(n, k + 1)$, and strict log-concavity
  $S(n, k)^2 > S(n, k - 1) S(n, k + 1)$ for $1 \le k \le n - 1$.
- `Papers.arxiv_1712_07357.stirlingMode`,
  `Papers.arxiv_1712_07357.stirlingSecond_unimodal`: the canonical mode $K_n$ maximizing
  $S(n, i)$ for $1 \le i \le n$, with strict increase on $[1, K_n]$, $S(n, K_n) \ge S(n, K_n + 1)$,
  and strict decrease on $[K_n + 1, n]$.
- `Papers.arxiv_1712_07357.stirlingMode_isEquivalent`,
  `Papers.arxiv_1712_07357.tendsto_stirlingMode_div`: asymptotic equivalence
  $K_n \sim n / \log n$ as $n \to \infty$.
- `Papers.arxiv_1712_07357.stirlingSecond_le_pow_self`,
  `Papers.arxiv_1712_07357.stirlingSecond_le_pow_mul_exp_pow`,
  `Papers.arxiv_1712_07357.prod_stirlingSecond_add_one_le`: quantitative upper bounds on
  $S(n, k)$ and $\prod_{i=1}^{n} (S(n, i) + 1)$ for chromatic-polynomial counting.

## Source correspondence

Source file: `Zhang-paper.tex` (`arXiv:1712.07357v1`), Section 3:

- Facts 1(i) (lines 434–439): `factorial_isEquivalent_stirling`, `tendsto_factorial_div_stirling`.
- Facts 1(ii) (lines 440–448): `stirlingMode`, `stirlingSecond_strong_logConcave`,
  `stirlingSecond_strict_logConcave`, `stirlingSecond_unimodal`,
  `stirlingSecond_strictMono_up_to_mode`, `stirlingSecond_mode_ge_succ`,
  `stirlingSecond_strictAnti_from_mode_succ`, `stirlingSecond_le_mode`.
- Facts 1(iii) (lines 449–453): `stirlingMode_isEquivalent`, `tendsto_stirlingMode_div`.
- Section 3 Stirling upper bounds (lines 466–500): `stirlingSecond_le_pow`,
  `stirlingSecond_le_pow_self`, `stirlingSecond_le_pow_mul_exp_pow`,
  `prod_stirlingSecond_le_mode_pow`, `prod_stirlingSecond_add_one_le`.
-/

public section

open scoped Asymptotics Finset Topology

namespace Papers.arxiv_1712_07357

/-! ### Fact 1(i): Stirling's asymptotic formula for the factorial -/

/-- The ratio $n! / (\sqrt{2 \pi n} (n / e)^n)$ converges to $1$ as $n \to \infty$. -/
theorem tendsto_factorial_div_stirling :
    Filter.Tendsto
      (fun n : ℕ ↦ (n.factorial : ℝ) / (Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n))
      Filter.atTop (𝓝 1) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq n / Real.sqrt Real.pi)
      Filter.atTop (𝓝 1) := by
    rw [← div_self hpi]
    exact Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
  refine hlim.congr fun n ↦ ?_
  rw [Stirling.stirlingSeq, div_div]
  congr 1
  have hsqrt : Real.sqrt (2 * (n : ℝ)) * Real.sqrt Real.pi = Real.sqrt (2 * Real.pi * n) := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  calc
    Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt Real.pi
        = (Real.sqrt (2 * (n : ℝ)) * Real.sqrt Real.pi) * ((n : ℝ) / Real.exp 1) ^ n := by ring
    _ = Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by rw [hsqrt]

/-- Stirling's asymptotic equivalence for the factorial:
$n! \sim \sqrt{2 \pi n} (n / e)^n$ as $n \to \infty$. -/
theorem factorial_isEquivalent_stirling :
    (fun n : ℕ ↦ (n.factorial : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_factorial_div_stirling

/-! ### Positivity and Newton/strong log-concavity of Stirling numbers of the second kind -/

/-- For all $1 \le k \le n$, the Stirling number of the second kind $S(n, k)$ is strictly
positive. -/
theorem stirlingSecond_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Nat.stirlingSecond_succ_succ]
    rcases eq_or_lt_of_le hkn with htop | hlt
    · have hnj : n = j := by omega
      subst hnj
      rw [Nat.stirlingSecond_self]
      omega
    · have hjn : j + 1 ≤ n := by omega
      have hpos := ih (by omega) hjn
      positivity

/-- Outside the range $1 \le k \le n$ (for $n \ge 1$), $S(n, k) = 0$. -/
theorem stirlingSecond_eq_zero_iff {n k : ℕ} (hn : 1 ≤ n) :
    Nat.stirlingSecond n k = 0 ↔ k = 0 ∨ n < k := by
  constructor
  · intro hz
    by_contra h
    push Not at h
    obtain ⟨hk0, hkn⟩ := h
    exact (stirlingSecond_pos (Nat.pos_of_ne_zero hk0) hkn).ne' hz
  · rintro (rfl | hlt)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact Nat.stirlingSecond_succ_zero m
    · exact Nat.stirlingSecond_eq_zero_of_lt hlt

/-- Normalized Stirling sequence $T(n, k) = k! (n - k)! S(n, k)$ (equal to $0$ for $k > n$),
used to establish Newton's inequalities by elementary algebraic induction. -/
private def stirlingNorm (n k : ℕ) : ℕ :=
  if k ≤ n then k.factorial * (n - k).factorial * Nat.stirlingSecond n k else 0

private lemma stirlingNorm_of_le {n k : ℕ} (hkn : k ≤ n) :
    stirlingNorm n k = k.factorial * (n - k).factorial * Nat.stirlingSecond n k := by
  simp [stirlingNorm, hkn]

private lemma stirlingNorm_of_gt {n k : ℕ} (hgt : n < k) : stirlingNorm n k = 0 := by
  have hnot : ¬k ≤ n := by omega
  simp [stirlingNorm, hnot]

private lemma stirlingNorm_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < stirlingNorm n k := by
  rw [stirlingNorm_of_le hkn]
  have h1 : 0 < k.factorial := Nat.factorial_pos k
  have h2 : 0 < (n - k).factorial := Nat.factorial_pos (n - k)
  have h3 : 0 < Nat.stirlingSecond n k := stirlingSecond_pos hk1 hkn
  positivity

private lemma stirlingNorm_succ_zero (n : ℕ) : stirlingNorm (n + 1) 0 = 0 := by
  simp [stirlingNorm]

private lemma stirlingNorm_recurrence (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    stirlingNorm (n + 1) k = k * ((n + 1 - k) * stirlingNorm n k + stirlingNorm n (k - 1)) := by
  rw [stirlingNorm_of_le hkn]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  have hk_eq : k = j + 1 := by omega
  subst hk_eq
  simp only [Nat.add_sub_cancel]
  rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
  rcases eq_or_lt_of_le hkn with htop | hlt
  · have hnj : n = j := by omega
    subst hnj
    rw [stirlingNorm_of_gt (Nat.lt_succ_self n), stirlingNorm_of_le le_rfl,
      Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp only [Nat.sub_self, mul_zero, zero_add, Nat.factorial_zero, mul_one]
    ring
  · have hjn : j + 1 ≤ n := by omega
    have hjn' : j ≤ n := by omega
    rw [stirlingNorm_of_le hjn, stirlingNorm_of_le hjn', Nat.factorial_succ]
    have hsub1 : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
    have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
    rw [hsub1, hsub2, Nat.factorial_succ]
    ring

/-- Polynomial identity in `ℤ` underlying the inductive step for log-concavity of `stirlingNorm`. -/
private lemma newton_step_int_identity (k m a b c d : ℤ) :
    (k * ((m + 1) * c + b)) ^ 2 -
        (k - 1) * ((m + 2) * b + a) * ((k + 1) * (m * d + c)) =
      (k ^ 2 - 1) * (m * (m + 2) * (c ^ 2 - b * d) + c ^ 2 + m * (b * c - a * d) +
        (b ^ 2 - a * c)) + ((m + 1) * c + b) ^ 2 := by
  ring

/-- Log-concavity of the normalized sequence `stirlingNorm n k`: for every $n \in \mathbb{N}$
and $k \ge 1$, $T(n, k)^2 \ge T(n, k - 1) T(n, k + 1)$. -/
private theorem stirlingNorm_logConcave (n : ℕ) :
    ∀ k : ℕ, 1 ≤ k → stirlingNorm n (k - 1) * stirlingNorm n (k + 1) ≤ stirlingNorm n k ^ 2 := by
  induction n with
  | zero =>
    intro k hk
    rw [stirlingNorm_of_gt (by omega : 0 < k + 1), mul_zero]
    exact Nat.zero_le _
  | succ n ih =>
    intro k hk
    by_cases hkn : k + 1 ≤ n + 1
    · have hk_le_n : k ≤ n := by omega
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [Nat.sub_self, stirlingNorm_succ_zero, zero_mul]
        exact Nat.zero_le _
      · have hk1 : 1 ≤ k - 1 := by omega
        have ih_c := ih k hk
        have ih_b := ih (k - 1) hk1
        have hrec_k := stirlingNorm_recurrence n k hk (by omega)
        have hrec_km1 := stirlingNorm_recurrence n (k - 1) hk1 (by omega)
        have hrec_kp1 := stirlingNorm_recurrence n (k + 1) (by omega) hkn
        set m : ℕ := n - k
        have hm1 : n + 1 - k = m + 1 := by omega
        have hm2 : n + 1 - (k - 1) = m + 2 := by omega
        have hm0 : n + 1 - (k + 1) = m := by omega
        have hksub : k - 1 - 1 = k - 2 := by omega
        have hkp1sub : k + 1 - 1 = k := by omega
        rw [hm1] at hrec_k
        rw [hm2, hksub] at hrec_km1
        rw [hm0, hkp1sub] at hrec_kp1
        let a : ℤ := (stirlingNorm n (k - 2) : ℤ)
        let b : ℤ := (stirlingNorm n (k - 1) : ℤ)
        let c : ℤ := (stirlingNorm n k : ℤ)
        let d : ℤ := (stirlingNorm n (k + 1) : ℤ)
        have hc2 : b * d ≤ c ^ 2 := by
          dsimp [b, c, d]
          exact_mod_cast ih_c
        have hb2 : a * c ≤ b ^ 2 := by
          have hk2_eq : k - 1 + 1 = k := by omega
          rw [hksub, hk2_eq] at ih_b
          dsimp [a, b, c]
          exact_mod_cast ih_b
        have hb_pos : 0 < b := by
          dsimp [b]
          exact Int.ofNat_lt.2 (stirlingNorm_pos (n := n) hk1 (by omega))
        have hc_pos : 0 < c := by
          dsimp [c]
          exact Int.ofNat_lt.2 (stirlingNorm_pos (n := n) hk hk_le_n)
        have hbc_ad : a * d ≤ b * c := by
          have hprod : (a * c) * (b * d) ≤ b ^ 2 * c ^ 2 :=
            mul_le_mul hb2 hc2
              (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (sq_nonneg b)
          have hbc_pos : 0 < b * c := mul_pos hb_pos hc_pos
          have hrew1 : (a * c) * (b * d) = (a * d) * (b * c) := by ring
          have hrew2 : b ^ 2 * c ^ 2 = (b * c) * (b * c) := by ring
          rw [hrew1, hrew2] at hprod
          exact le_of_mul_le_mul_right hprod hbc_pos
        suffices hint :
            (stirlingNorm (n + 1) (k - 1) : ℤ) * (stirlingNorm (n + 1) (k + 1) : ℤ) ≤
              (stirlingNorm (n + 1) k : ℤ) ^ 2 by
          exact_mod_cast hint
        have hkz : (stirlingNorm (n + 1) k : ℤ) = (k : ℤ) * (((m : ℤ) + 1) * c + b) := by
          rw [hrec_k]
          push_cast [b, c]
          ring
        have hkm1z : (stirlingNorm (n + 1) (k - 1) : ℤ) =
            ((k : ℤ) - 1) * (((m : ℤ) + 2) * b + a) := by
          have hkcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [hrec_km1]
          dsimp [a, b]
          push_cast [hkcast]
          ring
        have hkp1z : (stirlingNorm (n + 1) (k + 1) : ℤ) =
            ((k : ℤ) + 1) * ((m : ℤ) * d + c) := by
          rw [hrec_kp1]
          push_cast [c, d]
          ring
        rw [hkz, hkm1z, hkp1z, ← sub_nonneg,
          newton_step_int_identity (k : ℤ) (m : ℤ) a b c d]
        have hk2_nonneg : 0 ≤ (k : ℤ) ^ 2 - 1 := by
          have hk_ge_1 : (1 : ℤ) ≤ (k : ℤ) := by omega
          have h1 : (1 : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hk_ge_1 2
          linarith
        have hm_z : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        have hinner : 0 ≤ (m : ℤ) * ((m : ℤ) + 2) * (c ^ 2 - b * d) + c ^ 2 +
            (m : ℤ) * (b * c - a * d) + (b ^ 2 - a * c) := by
          have t1 : 0 ≤ (m : ℤ) * ((m : ℤ) + 2) * (c ^ 2 - b * d) :=
            mul_nonneg (mul_nonneg hm_z (by linarith)) (sub_nonneg.2 hc2)
          have t2 : 0 ≤ c ^ 2 := sq_nonneg c
          have t3 : 0 ≤ (m : ℤ) * (b * c - a * d) := mul_nonneg hm_z (sub_nonneg.2 hbc_ad)
          have t4 : 0 ≤ b ^ 2 - a * c := sub_nonneg.2 hb2
          linarith
        exact add_nonneg (mul_nonneg hk2_nonneg hinner) (sq_nonneg _)
    · rw [stirlingNorm_of_gt (by omega : n + 1 < k + 1), mul_zero]
      exact Nat.zero_le _

/-- Newton's inequality for Stirling numbers of the second kind: for all $n, k$ with
$1 \le k \le n - 1$,
$$k (n - k) S(n, k)^2 \ge (k + 1) (n - k + 1) S(n, k - 1) S(n, k + 1).$$ -/
theorem stirlingSecond_newton_ineq {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (k + 1) * (n - k + 1) * Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1) ≤
      k * (n - k) * Nat.stirlingSecond n k ^ 2 := by
  have hlog := stirlingNorm_logConcave n k hk
  rw [stirlingNorm_of_le (by omega : k ≤ n), stirlingNorm_of_le (by omega : k - 1 ≤ n),
    stirlingNorm_of_le hkn] at hlog
  set F := (k - 1).factorial * (n - k - 1).factorial
  have hfk : k.factorial = k * (k - 1).factorial := by
    have hk0 : k ≠ 0 := by omega
    exact (Nat.mul_factorial_pred hk0).symm
  have hfkp1 : (k + 1).factorial = (k + 1) * k * (k - 1).factorial := by
    rw [Nat.factorial_succ, hfk]
    ring
  have hfnk : (n - k).factorial = (n - k) * (n - k - 1).factorial := by
    have hnk0 : n - k ≠ 0 := by omega
    exact (Nat.mul_factorial_pred hnk0).symm
  have hfnkm1 : (n - (k - 1)).factorial = (n - k + 1) * (n - k) * (n - k - 1).factorial := by
    have heq : n - (k - 1) = (n - k) + 1 := by omega
    rw [heq, Nat.factorial_succ, hfnk]
    ring
  have hfnkp1 : n - (k + 1) = n - k - 1 := by omega
  have hLHS : (k - 1).factorial * (n - (k - 1)).factorial * Nat.stirlingSecond n (k - 1) *
      ((k + 1).factorial * (n - (k + 1)).factorial * Nat.stirlingSecond n (k + 1)) =
      (F ^ 2 * k * (n - k)) *
        ((k + 1) * (n - k + 1) * Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1)) := by
    rw [hfkp1, hfnkm1, hfnkp1]
    dsimp [F]
    ring
  have hRHS : (k.factorial * (n - k).factorial * Nat.stirlingSecond n k) ^ 2 =
      (F ^ 2 * k * (n - k)) * (k * (n - k) * Nat.stirlingSecond n k ^ 2) := by
    rw [hfk, hfnk]
    dsimp [F]
    ring
  rw [hLHS, hRHS] at hlog
  have hfactor_pos : 0 < F ^ 2 * k * (n - k) := by
    have hF_pos : 0 < F := by positivity
    have hnk_pos : 0 < n - k := by omega
    positivity
  exact Nat.le_of_mul_le_mul_left hlog hfactor_pos

/-- Strong log-concavity of Stirling numbers of the second kind: for all $n \in \mathbb{N}$ and
$k \ge 1$,
$$k S(n, k)^2 \ge (k + 1) S(n, k - 1) S(n, k + 1).$$ -/
theorem stirlingSecond_strong_logConcave (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1) ≤
      k * Nat.stirlingSecond n k ^ 2 := by
  by_cases hkn : k + 1 ≤ n
  · have hnewton := stirlingSecond_newton_ineq hk hkn
    have hnk_pos : 0 < n - k := by omega
    have hle : (n - k) * ((k + 1) * Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1)) ≤
        (n - k) * (k * Nat.stirlingSecond n k ^ 2) := by
      calc
        (n - k) * ((k + 1) * Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1))
            ≤ (n - k + 1) *
                ((k + 1) * Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1)) :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = (k + 1) * (n - k + 1) * Nat.stirlingSecond n (k - 1) *
              Nat.stirlingSecond n (k + 1) := by ring
        _ ≤ k * (n - k) * Nat.stirlingSecond n k ^ 2 := hnewton
        _ = (n - k) * (k * Nat.stirlingSecond n k ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hle hnk_pos
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k + 1), mul_zero]
    exact Nat.zero_le _

/-- Strict log-concavity of Stirling numbers of the second kind across the support: for every
$n \ge 2$ and $1 \le k \le n - 1$,
$$S(n, k)^2 > S(n, k - 1) S(n, k + 1).$$ -/
theorem stirlingSecond_strict_logConcave {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1) <
      Nat.stirlingSecond n k ^ 2 := by
  have hstrong := stirlingSecond_strong_logConcave n hk
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [Nat.sub_self, Nat.stirlingSecond_succ_zero, zero_mul]
    have hpos : 0 < Nat.stirlingSecond (m + 1) 1 := stirlingSecond_pos le_rfl (by omega)
    positivity
  · have hpos1 : 0 < Nat.stirlingSecond n (k - 1) := stirlingSecond_pos (by omega) (by omega)
    have hpos2 : 0 < Nat.stirlingSecond n (k + 1) := stirlingSecond_pos (by omega) hkn
    have hprod_pos : 0 < Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1) :=
      mul_pos hpos1 hpos2
    have hlt : k * (Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1)) <
        k * Nat.stirlingSecond n k ^ 2 := by
      calc
        k * (Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1))
            < (k + 1) * (Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1)) := by
              nlinarith
        _ = (k + 1) * Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1) := by ring
        _ ≤ k * Nat.stirlingSecond n k ^ 2 := hstrong
    exact lt_of_mul_lt_mul_left hlt (Nat.zero_le k)

/-! ### Fact 1(ii): Canonical Stirling mode and unimodality -/

/-- Computable finset of maximizers of $S(n, \cdot)$ on $[1, n]$ for $n \ge 1$. -/
private def stirlingMaxFinset (n : ℕ) (hn : 1 ≤ n) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun k ↦
    (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.2 hn) (Nat.stirlingSecond n) ≤
      Nat.stirlingSecond n k

private lemma stirlingMaxFinset_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (stirlingMaxFinset n hn).Nonempty := by
  obtain ⟨k, hk_mem, hk_max⟩ :=
    (Finset.Icc 1 n).exists_max_image (Nat.stirlingSecond n) (Finset.nonempty_Icc.2 hn)
  refine ⟨k, Finset.mem_filter.2 ⟨hk_mem, ?_⟩⟩
  exact Finset.sup'_le (Finset.nonempty_Icc.2 hn) (Nat.stirlingSecond n) hk_max

/-- The canonical mode $K_n$ of the Stirling numbers of the second kind in row $n$:
for $n \ge 1$, the smallest index $k \in [1, n]$ maximizing $S(n, k)$ (and $0$ at $n = 0$). -/
def stirlingMode (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then
    (stirlingMaxFinset n hn).min' (stirlingMaxFinset_nonempty hn)
  else 0

/-- Defining characterization of `stirlingMode` at $n = 0$. -/
@[simp, grind =]
theorem stirlingMode_zero : stirlingMode 0 = 0 := by
  simp [stirlingMode]

/-- Explicit unfolding of `stirlingMode` for $n \ge 1$. -/
theorem stirlingMode_def {n : ℕ} (hn : 1 ≤ n) :
    stirlingMode n =
      ((Finset.Icc 1 n).filter fun k ↦
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.2 hn) (Nat.stirlingSecond n) ≤
          Nat.stirlingSecond n k).min'
        (by
          obtain ⟨k, hk_mem, hk_max⟩ :=
            (Finset.Icc 1 n).exists_max_image (Nat.stirlingSecond n) (Finset.nonempty_Icc.2 hn)
          exact ⟨k, Finset.mem_filter.2 ⟨hk_mem,
            Finset.sup'_le (Finset.nonempty_Icc.2 hn) (Nat.stirlingSecond n) hk_max⟩⟩) := by
  simp [stirlingMode, stirlingMaxFinset, hn]

/-- For every $n \ge 1$, the Stirling mode $K_n$ satisfies $1 \le K_n \le n$. -/
theorem stirlingMode_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ stirlingMode n ∧ stirlingMode n ≤ n := by
  have hmem : stirlingMode n ∈ stirlingMaxFinset n hn := by
    have heq : stirlingMode n = (stirlingMaxFinset n hn).min' (stirlingMaxFinset_nonempty hn) := by
      simp [stirlingMode, hn]
    rw [heq]
    exact Finset.min'_mem _ _
  exact Finset.mem_Icc.1 (Finset.mem_filter.1 hmem).1

/-- Global maximum property of `stirlingMode n` over $1 \le i \le n$. -/
theorem stirlingSecond_le_mode_of_mem_Icc {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    Nat.stirlingSecond n i ≤ Nat.stirlingSecond n (stirlingMode n) := by
  have hmem : stirlingMode n ∈ stirlingMaxFinset n hn := by
    have heq : stirlingMode n = (stirlingMaxFinset n hn).min' (stirlingMaxFinset_nonempty hn) := by
      simp [stirlingMode, hn]
    rw [heq]
    exact Finset.min'_mem _ _
  have hsup := (Finset.mem_filter.1 hmem).2
  exact le_trans (Finset.le_sup' (Nat.stirlingSecond n) (Finset.mem_Icc.2 ⟨hi1, hin⟩)) hsup

/-- Global maximum property of `stirlingMode n` across all $i \in \mathbb{N}$ for $n \ge 1$. -/
theorem stirlingSecond_le_mode {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    Nat.stirlingSecond n i ≤ Nat.stirlingSecond n (stirlingMode n) := by
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp
  · by_cases hin : i ≤ n
    · exact stirlingSecond_le_mode_of_mem_Icc hn (Nat.pos_of_ne_zero hi0) hin
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < i)]
      exact Nat.zero_le _

/-- Minimality of `stirlingMode n`: for every $1 \le i < K_n$, $S(n, i) < S(n, K_n)$. -/
theorem stirlingSecond_lt_mode_of_lt {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i)
    (hilt : i < stirlingMode n) :
    Nat.stirlingSecond n i < Nat.stirlingSecond n (stirlingMode n) := by
  have hK_le_n : stirlingMode n ≤ n := (stirlingMode_bounds hn).2
  have hin : i ≤ n := by omega
  have hle := stirlingSecond_le_mode_of_mem_Icc hn hi1 hin
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have himem : i ∈ stirlingMaxFinset n hn := by
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi1, hin⟩, ?_⟩
    rw [heq]
    exact Finset.sup'_le (Finset.nonempty_Icc.2 hn) (Nat.stirlingSecond n) fun j hj ↦
      stirlingSecond_le_mode_of_mem_Icc hn (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  have hmin : stirlingMode n ≤ i := by
    have heq2 : stirlingMode n = (stirlingMaxFinset n hn).min' (stirlingMaxFinset_nonempty hn) := by
      simp [stirlingMode, hn]
    rw [heq2]
    exact Finset.min'_le _ i himem
  omega

/-- Once $S(n, k) \ge S(n, k + 1)$ for some $1 \le k \le n - 1$, every subsequent step is strictly
decreasing: $S(n, k + 1) > S(n, k + 2)$ whenever $k + 2 \le n$. -/
private lemma stirlingSecond_strict_dec_step {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    (hstep : Nat.stirlingSecond n (k + 1) ≤ Nat.stirlingSecond n k) :
    Nat.stirlingSecond n (k + 2) < Nat.stirlingSecond n (k + 1) := by
  have hstrict := stirlingSecond_strict_logConcave (n := n) (k := k + 1) (by omega) hkn
  simp only [Nat.add_sub_cancel] at hstrict
  have heq2 : k + 1 + 1 = k + 2 := rfl
  rw [heq2] at hstrict
  by_contra hnot
  push Not at hnot
  have hmul : Nat.stirlingSecond n (k + 1) ^ 2 ≤
      Nat.stirlingSecond n k * Nat.stirlingSecond n (k + 2) := by
    rw [sq]
    exact Nat.mul_le_mul hstep hnot
  exact not_lt_of_ge hmul hstrict

/-- Strict increase of $S(n, i)$ up to `stirlingMode n`: for $1 \le i < j \le K_n$,
$S(n, i) < S(n, j)$. -/
theorem stirlingSecond_strictMono_up_to_mode {n i j : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i)
    (hij : i < j) (hjK : j ≤ stirlingMode n) :
    Nat.stirlingSecond n i < Nat.stirlingSecond n j := by
  have hK_le_n : stirlingMode n ≤ n := (stirlingMode_bounds hn).2
  have step_inc : ∀ m : ℕ, 1 ≤ m → m < stirlingMode n →
      Nat.stirlingSecond n m < Nat.stirlingSecond n (m + 1) := by
    intro m hm1 hmK
    by_contra hnot
    push Not at hnot
    have hdec_all : ∀ t : ℕ, m ≤ t → t + 1 ≤ stirlingMode n →
        Nat.stirlingSecond n (t + 1) ≤ Nat.stirlingSecond n t := by
      intro t hmt htK
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmt
      induction d with
      | zero => simpa using hnot
      | succ d ih =>
        have hdK : m + d + 1 ≤ stirlingMode n := by omega
        have hprev := ih (by omega) hdK
        have hlt := stirlingSecond_strict_dec_step (n := n) (k := m + d) (by omega)
          (by omega : m + d + 2 ≤ n) hprev
        exact le_of_lt hlt
    have hle_mode : Nat.stirlingSecond n (stirlingMode n) ≤ Nat.stirlingSecond n m := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ stirlingMode n)
      have hchain : ∀ s : ℕ, m + s ≤ stirlingMode n →
          Nat.stirlingSecond n (m + s) ≤ Nat.stirlingSecond n m := by
        intro s hs
        induction s with
        | zero => simp
        | succ s ihs =>
          have hstep := hdec_all (m + s) (by omega) (by omega)
          exact le_trans hstep (ihs (by omega))
      simpa [← hd] using hchain d (by omega)
    have hlt_mode := stirlingSecond_lt_mode_of_lt hn hm1 hmK
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  induction d with
  | zero =>
    simpa using step_inc i hi1 (by omega)
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := step_inc (i + 1 + d) (by omega) (by omega)
    have heq : i + 1 + (d + 1) = i + 1 + d + 1 := by omega
    rw [heq]
    exact lt_trans h1 h2

/-- Weak step at `stirlingMode n`: if $K_n + 1 \le n$, then $S(n, K_n + 1) \le S(n, K_n)$. -/
theorem stirlingSecond_mode_ge_succ {n : ℕ} (hn : 1 ≤ n) (hKn : stirlingMode n + 1 ≤ n) :
    Nat.stirlingSecond n (stirlingMode n + 1) ≤ Nat.stirlingSecond n (stirlingMode n) :=
  stirlingSecond_le_mode_of_mem_Icc hn (by omega) hKn

/-- Strict decrease of $S(n, i)$ from $K_n + 1$ onward: for $K_n + 1 \le i < j \le n$,
$S(n, j) < S(n, i)$. -/
theorem stirlingSecond_strictAnti_from_mode_succ {n i j : ℕ} (hn : 1 ≤ n)
    (hiK : stirlingMode n + 1 ≤ i) (hij : i < j) (hjn : j ≤ n) :
    Nat.stirlingSecond n j < Nat.stirlingSecond n i := by
  have hK1 : 1 ≤ stirlingMode n := (stirlingMode_bounds hn).1
  have step_dec : ∀ m : ℕ, stirlingMode n + 1 ≤ m → m + 1 ≤ n →
      Nat.stirlingSecond n (m + 1) < Nat.stirlingSecond n m := by
    intro m hmK hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmK
    induction d with
    | zero =>
      simp only [add_zero] at hmn ⊢
      have hweak := stirlingSecond_mode_ge_succ hn (by omega : stirlingMode n + 1 ≤ n)
      exact stirlingSecond_strict_dec_step hK1 hmn hweak
    | succ d ih =>
      have hprev := ih (by omega) (by omega)
      have hnext := stirlingSecond_strict_dec_step (n := n) (k := stirlingMode n + 1 + d)
        (by omega) (by omega) (le_of_lt hprev)
      have heq1 : stirlingMode n + 1 + (d + 1) = stirlingMode n + 1 + d + 1 := by omega
      have heq2 : stirlingMode n + 1 + d + 1 + 1 = stirlingMode n + 1 + d + 2 := by omega
      rw [heq1, heq2]
      exact hnext
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  induction d with
  | zero =>
    simpa using step_dec i hiK (by omega)
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := step_dec (i + 1 + d) (by omega) (by omega)
    have heq : i + 1 + (d + 1) = i + 1 + d + 1 := by omega
    rw [heq]
    exact lt_trans h2 h1

/-- Complete unimodality statement for Stirling numbers of the second kind:
for every $n \ge 1$, $1 \le K_n \le n$ satisfies
$$S(n, 1) < S(n, 2) < \cdots < S(n, K_n) \ge S(n, K_n + 1) > \cdots > S(n, n),$$
attaining the row maximum at most twice (only possibly at $K_n$ and $K_n + 1$). -/
theorem stirlingSecond_unimodal {n : ℕ} (hn : 1 ≤ n) :
    (1 ≤ stirlingMode n ∧ stirlingMode n ≤ n) ∧
    (∀ i j, 1 ≤ i → i < j → j ≤ stirlingMode n →
      Nat.stirlingSecond n i < Nat.stirlingSecond n j) ∧
    (stirlingMode n + 1 ≤ n →
      Nat.stirlingSecond n (stirlingMode n + 1) ≤ Nat.stirlingSecond n (stirlingMode n)) ∧
    (∀ i j, stirlingMode n + 1 ≤ i → i < j → j ≤ n →
      Nat.stirlingSecond n j < Nat.stirlingSecond n i) ∧
    (∀ i, 1 ≤ i → i ≤ n →
      Nat.stirlingSecond n i ≤ Nat.stirlingSecond n (stirlingMode n)) :=
  ⟨stirlingMode_bounds hn,
   fun _ _ hi1 hij hjK ↦ stirlingSecond_strictMono_up_to_mode hn hi1 hij hjK,
   stirlingSecond_mode_ge_succ hn,
   fun _ _ hiK hij hjn ↦ stirlingSecond_strictAnti_from_mode_succ hn hiK hij hjn,
   fun _ hi1 hin ↦ stirlingSecond_le_mode_of_mem_Icc hn hi1 hin⟩

/-! ### Fact 1(iii): Asymptotic equivalence $K_n \sim n / \log n$ -/

/-- Auxiliary continuous profile $g_n(x) = n \log x - x \log x + x$ bounding $\log S(n, k)$ from
above on $(0, \infty)$. -/
private noncomputable def stirlingProfile (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * Real.log x - x * Real.log x + x

/-- Upper bound $\log S(n, k) \le g_n(k)$ for all $n \in \mathbb{N}$ and $k \ge 1$, derived from
$S(n, k) \le k^n / k!$ and $k^k / k! \le e^k$. -/
private lemma stirlingSecond_le_exp_profile (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (Nat.stirlingSecond n k : ℝ) ≤ Real.exp (stirlingProfile n (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 k.factorial_pos
  have hexp_bound : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
  have h1 : (Nat.stirlingSecond n k : ℝ) ≤ (k : ℝ) ^ n / (k.factorial : ℝ) :=
    Nat.stirlingSecond_le_pow_div_factorial n k
  have hkpow_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
  have hinv_fac : 1 / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hfac_pos hkpow_pos, one_mul]
    exact (div_le_iff₀ hfac_pos).1 hexp_bound
  calc
    (Nat.stirlingSecond n k : ℝ)
        ≤ (k : ℝ) ^ n * (1 / (k.factorial : ℝ)) := by
          rwa [← div_eq_mul_one_div]
    _ ≤ (k : ℝ) ^ n * (Real.exp (k : ℝ) / (k : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hinv_fac (pow_nonneg hk_pos.le n)
    _ = Real.exp (stirlingProfile n (k : ℝ)) := by
          rw [stirlingProfile, sub_add, Real.exp_sub, Real.exp_sub]
          have hkn : Real.exp ((n : ℝ) * Real.log (k : ℝ)) = (k : ℝ) ^ n := by
            rw [Real.exp_nat_mul, Real.exp_log hk_pos]
          have hkk : Real.exp ((k : ℝ) * Real.log (k : ℝ)) = (k : ℝ) ^ k := by
            rw [Real.exp_nat_mul, Real.exp_log hk_pos]
          rw [hkn, hkk]
          field_simp [hkpow_pos.ne']

/-- Monotonicity of `stirlingProfile n` on $(0, y]$ whenever $y \log y \le n$: if $0 < x \le y$
and $y \log y \le n$, then $g_n(x) \le g_n(y)$. -/
private lemma stirlingProfile_mono_left {n : ℕ} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hycrit : y * Real.log y ≤ (n : ℝ)) : stirlingProfile n x ≤ stirlingProfile n y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
  have hdiff : stirlingProfile n y - stirlingProfile n x =
      ((n : ℝ) * (Real.log y - Real.log x) - (y - x) * Real.log y) +
        ((y - x) - x * (Real.log y - Real.log x)) := by
    dsimp [stirlingProfile]
    ring
  have hbound_x : x * (Real.log y - Real.log x) ≤ y - x := by
    have hexp := Real.add_one_le_exp (Real.log (y / x))
    rw [Real.exp_log (div_pos hy hx), Real.log_div hy.ne' hx.ne'] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hx.le
    have hdiv : x * (y / x) = y := mul_div_cancel₀ y hx.ne'
    nlinarith
  have hbound_y : y - x ≤ y * (Real.log y - Real.log x) := by
    have hexp := Real.add_one_le_exp (Real.log (x / y))
    rw [Real.exp_log (div_pos hx hy), Real.log_div hx.ne' hy.ne'] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hy.le
    have hdiv : y * (x / y) = x := mul_div_cancel₀ x hy.ne'
    nlinarith
  have hbracket1 : (y - x) * Real.log y ≤ (n : ℝ) * (Real.log y - Real.log x) := by
    by_cases hlogy : 0 ≤ Real.log y
    · calc
        (y - x) * Real.log y
            ≤ (y * (Real.log y - Real.log x)) * Real.log y :=
              mul_le_mul_of_nonneg_right hbound_y hlogy
        _ = (y * Real.log y) * (Real.log y - Real.log x) := by ring
        _ ≤ (n : ℝ) * (Real.log y - Real.log x) :=
              mul_le_mul_of_nonneg_right hycrit (sub_nonneg.2 hlog_le)
    · push Not at hlogy
      have hneg : (y - x) * Real.log y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hxy) hlogy.le
      have hpos : 0 ≤ (n : ℝ) * (Real.log y - Real.log x) :=
        mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hlog_le)
      linarith
  linarith

/-- Antitonicity of `stirlingProfile n` on $[y_0, \infty)$ whenever $y_0 > 0$ satisfies
$n \le y_0 \log y_0$: if $y_0 \le y$, then $g_n(y) \le g_n(y_0)$. -/
private lemma stirlingProfile_anti_right {n : ℕ} {y₀ y : ℝ} (hy₀ : 0 < y₀)
    (hcrit : (n : ℝ) ≤ y₀ * Real.log y₀) (hy : y₀ ≤ y) :
    stirlingProfile n y ≤ stirlingProfile n y₀ := by
  have hy_pos : 0 < y := lt_of_lt_of_le hy₀ hy
  have hlog_ge : Real.log y₀ ≤ Real.log y := Real.log_le_log hy₀ hy
  have hbound : y - y₀ ≤ y * (Real.log y - Real.log y₀) := by
    have hexp := Real.add_one_le_exp (Real.log (y₀ / y))
    rw [Real.exp_log (div_pos hy₀ hy_pos), Real.log_div hy₀.ne' hy_pos.ne'] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hy_pos.le
    have hdiv : y * (y₀ / y) = y₀ := mul_div_cancel₀ y₀ hy_pos.ne'
    nlinarith
  have hdiff_clean : stirlingProfile n y - stirlingProfile n y₀ =
      ((n : ℝ) * (Real.log y - Real.log y₀) - (y - y₀) * Real.log y₀) +
        ((y - y₀) - y * (Real.log y - Real.log y₀)) := by
    dsimp [stirlingProfile]
    ring
  have hlog_y0_nonneg : 0 ≤ Real.log y₀ := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul_nonneg : 0 ≤ y₀ * Real.log y₀ := le_trans hn0 hcrit
    exact nonneg_of_mul_nonneg_right hmul_nonneg hy₀
  have hupper_step : y₀ * (Real.log y - Real.log y₀) ≤ y - y₀ := by
    have hexp := Real.add_one_le_exp (Real.log (y / y₀))
    rw [Real.exp_log (div_pos hy_pos hy₀), Real.log_div hy_pos.ne' hy₀.ne'] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hy₀.le
    have hdiv : y₀ * (y / y₀) = y := mul_div_cancel₀ y hy₀.ne'
    nlinarith
  have hbracket1 : (n : ℝ) * (Real.log y - Real.log y₀) ≤ (y - y₀) * Real.log y₀ := by
    calc
      (n : ℝ) * (Real.log y - Real.log y₀)
          ≤ (y₀ * Real.log y₀) * (Real.log y - Real.log y₀) :=
            mul_le_mul_of_nonneg_right hcrit (sub_nonneg.2 hlog_ge)
      _ = (y₀ * (Real.log y - Real.log y₀)) * Real.log y₀ := by ring
      _ ≤ (y - y₀) * Real.log y₀ :=
            mul_le_mul_of_nonneg_right hupper_step hlog_y0_nonneg
  linarith

/-- Auxiliary limit $(\log x)^a / x \to 0$ along $\mathbb{N}$ via `Nat.cast`. -/
private lemma tendsto_pow_log_div_nat (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ m / (n : ℝ)) Filter.atTop (𝓝 0) :=
  (Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).comp tendsto_natCast_atTop_atTop
    |>.congr fun n ↦ by simp

/-- Auxiliary limit $\log (\log n) / \log n \to 0$ as $n \to \infty$. -/
private lemma tendsto_log_log_div_log_nat :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ 1 / (1 * x + 0)) Filter.atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (𝓝 0) :=
    h1.congr fun x ↦ by simp
  exact h2.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Auxiliary limit $1 / \log n \to 0$ as $n \to \infty$. -/
private lemma tendsto_one_div_log_nat :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Normalized lower bound for $\log S(n, \lfloor n / \log n \rfloor)$:
for every $\delta > 0$, eventually
$\log S(n, \lfloor n / \log n \rfloor) \ge n \log n - n \log \log n - (1 + \delta) n$. -/
private lemma eventually_lower_bound_log_stirlingSecond_floor {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ Nat.floor ((n : ℝ) / Real.log (n : ℝ)) ∧
      Nat.floor ((n : ℝ) / Real.log (n : ℝ)) ≤ n ∧
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) - (1 + δ) * (n : ℝ) ≤
        Real.log (Nat.stirlingSecond n (Nat.floor ((n : ℝ) / Real.log (n : ℝ))) : ℝ) := by
  have hstirling_ev : ∀ᶠ m : ℕ in Filter.atTop,
      (m.factorial : ℝ) ≤ 2 * (Real.sqrt (2 * Real.pi * m) * (m / Real.exp 1) ^ m) := by
    have hlim := tendsto_factorial_div_stirling
    have hev := (tendsto_order.1 hlim).2 2 (by norm_num)
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with m hm hm1
    have hden_pos : 0 < Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
    exact le_of_lt ((div_lt_iff₀ hden_pos).1 hm)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hstirling_ev
  have hn_div_log : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
    have hzero := tendsto_pow_log_div_nat 1
    have hpos : ∀ᶠ n : ℕ in Filter.atTop, 0 < Real.log (n : ℝ) ^ 1 / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero hpos)
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    simp [pow_one, inv_div]
  have herr : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (Real.log (n : ℝ) / (n : ℝ)) +
        Real.log (4 * Real.sqrt (2 * Real.pi)) / (n : ℝ) +
        Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    have hlog_n : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
        Filter.atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_nat 1
    have hconst_n : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (4 * Real.sqrt (2 * Real.pi)) / (n : ℝ))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((hlog_n.const_mul 2).add hconst_n).add hlog_n
  have hev_err := (tendsto_order.1 herr).2 δ hδ
  have hev_log_ge : ∀ᶠ n : ℕ in Filter.atTop, Real.exp 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 2)
  have hev_ratio_ge : ∀ᶠ n : ℕ in Filter.atTop,
      ((max M₀ 4 : ℕ) : ℝ) + 2 ≤ (n : ℝ) / Real.log (n : ℝ) :=
    hn_div_log.eventually_ge_atTop (((max M₀ 4 : ℕ) : ℝ) + 2)
  filter_upwards [hev_err, hev_log_ge, hev_ratio_ge, Filter.eventually_ge_atTop 10] with
    n herr_n hexp2 hrat hn10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge_two : 2 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hexp2
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set k₀ : ℕ := Nat.floor ((n : ℝ) / Real.log (n : ℝ))
  have hrat_nonneg : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := div_nonneg hn_pos.le hlog_pos.le
  have hk₀_le_rat : (k₀ : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := Nat.floor_le hrat_nonneg
  have hrat_lt_k₀_one : (n : ℝ) / Real.log (n : ℝ) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk₀_ge_max : max M₀ 4 ≤ k₀ := by
    have hkcast : ((max M₀ 4 : ℕ) : ℝ) < (k₀ : ℝ) := by linarith
    exact le_of_lt (Nat.cast_lt.1 hkcast)
  have hk₀_ge_M₀ : M₀ ≤ k₀ := le_trans (le_max_left _ _) hk₀_ge_max
  have hk₀_ge_4 : 4 ≤ k₀ := le_trans (le_max_right _ _) hk₀_ge_max
  have hk₀_ge_1 : 1 ≤ k₀ := by omega
  have hk₀_le_n : k₀ ≤ n := by
    have hkcast : (k₀ : ℝ) ≤ (n : ℝ) := by
      calc
        (k₀ : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := hk₀_le_rat
        _ ≤ (n : ℝ) / 1 := div_le_div_of_nonneg_left hn_pos.le zero_lt_one (by linarith)
        _ = (n : ℝ) := div_one _
    exact Nat.cast_le.1 hkcast
  refine ⟨hk₀_ge_1, hk₀_le_n, ?_⟩
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.2 (by omega)
  have hcomb : (k₀ : ℝ) ^ n - (k₀ : ℝ) * ((k₀ : ℝ) - 1) ^ n ≤
      (k₀.factorial : ℝ) * (Nat.stirlingSecond n k₀ : ℝ) := by
    have hnat := Nat.pow_le_factorial_mul_stirlingSecond_add n k₀
    have hcast : (k₀ : ℝ) ^ n ≤
        (k₀.factorial : ℝ) * (Nat.stirlingSecond n k₀ : ℝ) +
          (k₀ : ℝ) * ((k₀ - 1 : ℕ) : ℝ) ^ n := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hk₀_ge_1, Nat.cast_one] at hcast
    linarith
  have hrem_half : (k₀ : ℝ) * ((k₀ : ℝ) - 1) ^ n ≤ (1 / 2 : ℝ) * (k₀ : ℝ) ^ n := by
    have h1_sub : ((k₀ : ℝ) - 1) / (k₀ : ℝ) ≤ Real.exp (-(1 / (k₀ : ℝ))) := by
      have hexp := Real.add_one_le_exp (-(1 / (k₀ : ℝ)))
      have heq : -(1 / (k₀ : ℝ)) + 1 = ((k₀ : ℝ) - 1) / (k₀ : ℝ) := by
        field_simp [hk₀_pos.ne']
        ring
      linarith
    have hbase_nonneg : 0 ≤ ((k₀ : ℝ) - 1) / (k₀ : ℝ) := by
      have : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge_1
      exact div_nonneg (by linarith) hk₀_pos.le
    have hpow_le : (((k₀ : ℝ) - 1) / (k₀ : ℝ)) ^ n ≤ Real.exp (-((n : ℝ) / (k₀ : ℝ))) := by
      calc
        (((k₀ : ℝ) - 1) / (k₀ : ℝ)) ^ n
            ≤ Real.exp (-(1 / (k₀ : ℝ))) ^ n := pow_le_pow_left₀ hbase_nonneg h1_sub n
        _ = Real.exp ((n : ℝ) * (-(1 / (k₀ : ℝ)))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-((n : ℝ) / (k₀ : ℝ))) := by ring_nf
    have hn_div_k₀ : Real.log (n : ℝ) ≤ (n : ℝ) / (k₀ : ℝ) := by
      rw [le_div_iff₀ hk₀_pos]
      have := (le_div_iff₀ hlog_pos).1 hk₀_le_rat
      linarith
    have hexp_le_inv_n : Real.exp (-((n : ℝ) / (k₀ : ℝ))) ≤ 1 / (n : ℝ) := by
      have hneg : -((n : ℝ) / (k₀ : ℝ)) ≤ -Real.log (n : ℝ) := neg_le_neg hn_div_k₀
      calc
        Real.exp (-((n : ℝ) / (k₀ : ℝ)))
            ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.2 hneg
        _ = (Real.exp (Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = 1 / (n : ℝ) := by rw [Real.exp_log hn_pos, one_div]
    have hk₀_div_n : (k₀ : ℝ) * (1 / (n : ℝ)) ≤ 1 / 2 := by
      have hk₀_n : (k₀ : ℝ) / (n : ℝ) ≤ 1 / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hlog_pos]
        have := (le_div_iff₀ hlog_pos).1 hk₀_le_rat
        linarith
      have hinv2 : 1 / Real.log (n : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hlog_ge_two
      calc
        (k₀ : ℝ) * (1 / (n : ℝ)) = (k₀ : ℝ) / (n : ℝ) := mul_one_div _ _
        _ ≤ 1 / Real.log (n : ℝ) := hk₀_n
        _ ≤ 1 / 2 := hinv2
    have hmul_k0n : (k₀ : ℝ) * (((k₀ : ℝ) - 1) ^ n / (k₀ : ℝ) ^ n) ≤ 1 / 2 := by
      rw [← div_pow]
      calc
        (k₀ : ℝ) * (((k₀ : ℝ) - 1) / (k₀ : ℝ)) ^ n
            ≤ (k₀ : ℝ) * Real.exp (-((n : ℝ) / (k₀ : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow_le hk₀_pos.le
        _ ≤ (k₀ : ℝ) * (1 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp_le_inv_n hk₀_pos.le
        _ ≤ 1 / 2 := hk₀_div_n
    have hk0n_pos : 0 < (k₀ : ℝ) ^ n := pow_pos hk₀_pos n
    have := mul_le_mul_of_nonneg_right hmul_k0n hk0n_pos.le
    have hsimp : (k₀ : ℝ) * (((k₀ : ℝ) - 1) ^ n / (k₀ : ℝ) ^ n) * (k₀ : ℝ) ^ n =
        (k₀ : ℝ) * ((k₀ : ℝ) - 1) ^ n := by
      field_simp [hk0n_pos.ne']
    linarith
  have hfac_S_ge : (1 / 2 : ℝ) * (k₀ : ℝ) ^ n ≤
      (k₀.factorial : ℝ) * (Nat.stirlingSecond n k₀ : ℝ) := by linarith
  have hfac_upper := hM₀ k₀ hk₀_ge_M₀
  have hS_pos : (0 : ℝ) < (Nat.stirlingSecond n k₀ : ℝ) :=
    Nat.cast_pos.2 (stirlingSecond_pos hk₀_ge_1 hk₀_le_n)
  have hS_lower :
      (k₀ : ℝ) ^ n / (4 * Real.sqrt (2 * Real.pi * k₀) * ((k₀ : ℝ) / Real.exp 1) ^ k₀) ≤
        (Nat.stirlingSecond n k₀ : ℝ) := by
    have hden_pos : 0 < 4 * Real.sqrt (2 * Real.pi * k₀) * ((k₀ : ℝ) / Real.exp 1) ^ k₀ := by
      positivity
    rw [div_le_iff₀ hden_pos]
    calc
      (k₀ : ℝ) ^ n = 2 * ((1 / 2 : ℝ) * (k₀ : ℝ) ^ n) := by ring
      _ ≤ 2 * ((k₀.factorial : ℝ) * (Nat.stirlingSecond n k₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hfac_S_ge (by norm_num)
      _ = (2 * (k₀.factorial : ℝ)) * (Nat.stirlingSecond n k₀ : ℝ) := by ring
      _ ≤ (2 * (2 * (Real.sqrt (2 * Real.pi * k₀) * ((k₀ : ℝ) / Real.exp 1) ^ k₀))) *
            (Nat.stirlingSecond n k₀ : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac_upper (by norm_num)) hS_pos.le
      _ = (Nat.stirlingSecond n k₀ : ℝ) *
            (4 * Real.sqrt (2 * Real.pi * k₀) * ((k₀ : ℝ) / Real.exp 1) ^ k₀) := by ring
  have hlhs_pos :
      0 < (k₀ : ℝ) ^ n / (4 * Real.sqrt (2 * Real.pi * k₀) * ((k₀ : ℝ) / Real.exp 1) ^ k₀) := by
    positivity
  have hlog_S := Real.log_le_log hlhs_pos hS_lower
  have hlog_lhs_eq :
      Real.log ((k₀ : ℝ) ^ n /
          (4 * Real.sqrt (2 * Real.pi * k₀) * ((k₀ : ℝ) / Real.exp 1) ^ k₀)) =
        (n : ℝ) * Real.log (k₀ : ℝ) - (k₀ : ℝ) * Real.log (k₀ : ℝ) + (k₀ : ℝ) -
          Real.log (4 * Real.sqrt (2 * Real.pi)) - (1 / 2 : ℝ) * Real.log (k₀ : ℝ) := by
    have hsqrt_split : Real.sqrt (2 * Real.pi * k₀) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (k₀ : ℝ) :=
      Real.sqrt_mul (by positivity) (k₀ : ℝ)
    rw [hsqrt_split, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity),
       ← mul_assoc 4, Real.log_mul (by positivity) (by positivity),
      Real.sqrt_eq_rpow (k₀ : ℝ), Real.log_rpow hk₀_pos,
      Real.log_pow, Real.log_div hk₀_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hlog_k0_diff : Real.log ((n : ℝ) / Real.log (n : ℝ)) - Real.log (k₀ : ℝ) ≤
      1 / (k₀ : ℝ) := by
    have hquot : ((n : ℝ) / Real.log (n : ℝ)) / (k₀ : ℝ) ≤ 1 + 1 / (k₀ : ℝ) := by
      rw [div_le_iff₀ hk₀_pos]
      have : (1 + 1 / (k₀ : ℝ)) * (k₀ : ℝ) = (k₀ : ℝ) + 1 := by
        field_simp [hk₀_pos.ne']
      linarith
    have hexp := Real.add_one_le_exp (1 / (k₀ : ℝ))
    have hle_exp : ((n : ℝ) / Real.log (n : ℝ)) / (k₀ : ℝ) ≤ Real.exp (1 / (k₀ : ℝ)) :=
      by linarith
    have hlog := Real.log_le_log (div_pos (div_pos hn_pos hlog_pos) hk₀_pos) hle_exp
    rwa [Real.log_div (div_pos hn_pos hlog_pos).ne' hk₀_pos.ne', Real.log_exp] at hlog
  have hn_div_k0_upper : (n : ℝ) / (k₀ : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    rw [div_le_iff₀ hk₀_pos]
    have hk0_1 : (k₀ : ℝ) + 1 ≤ 2 * (k₀ : ℝ) := by
      have : (4 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge_4
      linarith
    have hn_lt : (n : ℝ) < ((k₀ : ℝ) + 1) * Real.log (n : ℝ) :=
      (div_lt_iff₀ hlog_pos).1 hrat_lt_k₀_one
    have hmul := mul_le_mul_of_nonneg_right hk0_1 hlog_pos.le
    linarith
  have hk0_xlogx : (k₀ : ℝ) * Real.log (k₀ : ℝ) - (k₀ : ℝ) ≤
      ((n : ℝ) / Real.log (n : ℝ)) * Real.log ((n : ℝ) / Real.log (n : ℝ)) -
        ((n : ℝ) / Real.log (n : ℝ)) + 1 := by
    have hlog_k0_pos : 0 ≤ Real.log (k₀ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hk₀_ge_1)
    have hlog_le : Real.log (k₀ : ℝ) ≤ Real.log ((n : ℝ) / Real.log (n : ℝ)) :=
      Real.log_le_log hk₀_pos hk₀_le_rat
    have hprod_le : (k₀ : ℝ) * Real.log (k₀ : ℝ) ≤
        ((n : ℝ) / Real.log (n : ℝ)) * Real.log ((n : ℝ) / Real.log (n : ℝ)) :=
      mul_le_mul hk₀_le_rat hlog_le hlog_k0_pos hrat_nonneg
    linarith
  have hrat_xlogx :
      ((n : ℝ) / Real.log (n : ℝ)) * Real.log ((n : ℝ) / Real.log (n : ℝ)) -
        ((n : ℝ) / Real.log (n : ℝ)) ≤ (n : ℝ) := by
    rw [Real.log_div hn_pos.ne' hlog_pos.ne']
    have hcancel : ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) = (n : ℝ) :=
      div_mul_cancel₀ (n : ℝ) hlog_pos.ne'
    have hloglog_nonneg : 0 ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_nonneg (by linarith)
    have hsub_term : 0 ≤ ((n : ℝ) / Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ)) :=
      mul_nonneg hrat_nonneg hloglog_nonneg
    nlinarith
  have hn_log_k0 :
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) -
        2 * Real.log (n : ℝ) ≤ (n : ℝ) * Real.log (k₀ : ℝ) := by
    have h1 : (n : ℝ) * (Real.log ((n : ℝ) / Real.log (n : ℝ)) - Real.log (k₀ : ℝ)) ≤
        (n : ℝ) * (1 / (k₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_k0_diff hn_pos.le
    have h2 : (n : ℝ) * (1 / (k₀ : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      rw [mul_one_div]
      exact hn_div_k0_upper
    rw [Real.log_div hn_pos.ne' hlog_pos.ne'] at h1
    linarith
  have hlog_k0_le_log_n : (1 / 2 : ℝ) * Real.log (k₀ : ℝ) + 1 ≤ Real.log (n : ℝ) := by
    have hle : Real.log (k₀ : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hk₀_pos (by exact_mod_cast hk₀_le_n)
    linarith
  have herr_bound :
      2 * Real.log (n : ℝ) + Real.log (4 * Real.sqrt (2 * Real.pi)) + Real.log (n : ℝ) <
        δ * (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right herr_n hn_pos
    have hrew : (2 * (Real.log (n : ℝ) / (n : ℝ)) +
        Real.log (4 * Real.sqrt (2 * Real.pi)) / (n : ℝ) +
        Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) =
        2 * Real.log (n : ℝ) + Real.log (4 * Real.sqrt (2 * Real.pi)) + Real.log (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  rw [hlog_lhs_eq] at hlog_S
  linarith

/-- For any fixed $c > 0$ with $c \ne 1$, the profile $g_n(c n / \log n)$ is eventually strictly
smaller than $n \log n - n \log \log n - (1 + \delta) n$ for $\delta = -(\log c - c + 1) / 2 > 0$.
-/
private lemma eventually_profile_at_scaled_lt {c : ℝ} (hc_pos : 0 < c) (hc_ne : c ≠ 1) :
    ∃ δ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      stirlingProfile n (c * ((n : ℝ) / Real.log (n : ℝ))) <
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          (1 + δ) * (n : ℝ) := by
  have hgap : Real.log c - c + 1 < 0 := by
    have := Real.log_lt_sub_one_of_pos hc_pos hc_ne
    linarith
  set δ : ℝ := -(Real.log c - c + 1) / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith
  refine ⟨δ, hδ_pos, ?_⟩
  have hrem_lim : Filter.Tendsto
      (fun n : ℕ ↦ c * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
        (c - c * Real.log c) * ((1 : ℝ) / Real.log (n : ℝ)))
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_log_log_div_log_nat.const_mul c).add
      (tendsto_one_div_log_nat.const_mul (c - c * Real.log c))
  have hev_rem := (tendsto_order.1 hrem_lim).2 δ hδ_pos
  filter_upwards [hev_rem, Filter.eventually_ge_atTop 4] with n hrem hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt_1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_1
  have hrat_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
  have hexpand :
      stirlingProfile n (c * ((n : ℝ) / Real.log (n : ℝ))) =
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) +
          (Real.log c - c) * (n : ℝ) +
          (n : ℝ) * (c * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
            (c - c * Real.log c) * ((1 : ℝ) / Real.log (n : ℝ))) := by
    rw [stirlingProfile, Real.log_mul hc_pos.ne' hrat_pos.ne',
      Real.log_div hn_pos.ne' hlog_pos.ne']
    field_simp [hlog_pos.ne']
    ring
  have hmul_rem :
      (n : ℝ) * (c * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
        (c - c * Real.log c) * ((1 : ℝ) / Real.log (n : ℝ))) < δ * (n : ℝ) := by
    have := mul_lt_mul_of_pos_left hrem hn_pos
    linarith
  have hkey : (Real.log c - c) * (n : ℝ) + δ * (n : ℝ) = -(1 + δ) * (n : ℝ) := by
    dsimp [δ]
    ring
  linarith

/-- The ratio $K_n / (n / \log n)$ converges to $1$ as $n \to \infty$. -/
theorem tendsto_stirlingMode_div :
    Filter.Tendsto
      (fun n : ℕ ↦ (stirlingMode n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      Filter.atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_lt_ε : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨δ₁, hδ₁_pos, hev_left⟩ :=
    eventually_profile_at_scaled_lt (c := 1 - ε') (by linarith) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hev_right⟩ :=
    eventually_profile_at_scaled_lt (c := 1 + ε') (by linarith) (by linarith)
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hev_floor := eventually_lower_bound_log_stirlingSecond_floor hδ_pos
  have hev_crit : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ≤ ((1 + ε') * ((n : ℝ) / Real.log (n : ℝ))) *
        Real.log ((1 + ε') * ((n : ℝ) / Real.log (n : ℝ))) := by
    have hlim_sub : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        Filter.atTop (𝓝 0) := tendsto_log_log_div_log_nat
    have hev_small := (tendsto_order.1 hlim_sub).2 (ε' / (2 * (1 + ε'))) (by positivity)
    filter_upwards [hev_small, Filter.eventually_ge_atTop 4] with n hsmall hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_gt_1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_1
    have hrat_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
    have hlog_1e_pos : 0 ≤ Real.log (1 + ε') := Real.log_nonneg (by linarith)
    rw [Real.log_mul (by linarith) hrat_pos.ne', Real.log_div hn_pos.ne' hlog_pos.ne']
    have hrew : ((1 + ε') * ((n : ℝ) / Real.log (n : ℝ))) *
        (Real.log (1 + ε') + (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)))) =
        (n : ℝ) * ((1 + ε') * (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) +
          ((1 + ε') * ((n : ℝ) / Real.log (n : ℝ))) * Real.log (1 + ε') := by
      field_simp [hlog_pos.ne']
      ring
    rw [hrew]
    have hextra_nonneg : 0 ≤ ((1 + ε') * ((n : ℝ) / Real.log (n : ℝ))) * Real.log (1 + ε') :=
      mul_nonneg (by positivity) hlog_1e_pos
    have hfactor : 1 ≤ (1 + ε') * (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
      have : (1 + ε') * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) < ε' / 2 := by
        have hmul := mul_lt_mul_of_pos_left hsmall (by linarith : 0 < 1 + ε')
        have hsimp : (1 + ε') * (ε' / (2 * (1 + ε'))) = ε' / 2 := by
          field_simp [(by linarith : (1 : ℝ) + ε' ≠ 0)]
        linarith
      nlinarith
    have hn_le := mul_le_mul_of_nonneg_left hfactor hn_pos.le
    linarith
  have hev_log_gt_2 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ Real.log (n : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 2)] with n hn
    have := Real.log_le_log (Real.exp_pos 2) hn
    rwa [Real.log_exp] at this
  filter_upwards [hev_left, hev_right, hev_floor, hev_crit, hev_log_gt_2,
    Filter.eventually_ge_atTop 4] with n hleft hright hfloor hcrit hlog2 hn4
  obtain ⟨hk₀_1, hk₀_n, hlog_k0_lower⟩ := hfloor
  set k₀ : ℕ := Nat.floor ((n : ℝ) / Real.log (n : ℝ))
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hrat_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
  have hK1 : 1 ≤ stirlingMode n := (stirlingMode_bounds hn1).1
  have hS_k0_pos : (0 : ℝ) < (Nat.stirlingSecond n k₀ : ℝ) :=
    Nat.cast_pos.2 (stirlingSecond_pos hk₀_1 hk₀_n)
  have hS_le_mode : (Nat.stirlingSecond n k₀ : ℝ) ≤ (Nat.stirlingSecond n (stirlingMode n) : ℝ) :=
    Nat.cast_le.2 (stirlingSecond_le_mode hn1 k₀)
  have hprofile_mode_lower :
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) - (1 + δ) * (n : ℝ) ≤
        stirlingProfile n (stirlingMode n : ℝ) := by
    have hupper := stirlingSecond_le_exp_profile n hK1
    have hlog_le := Real.log_le_log hS_k0_pos (le_trans hS_le_mode hupper)
    rw [Real.log_exp] at hlog_le
    exact le_trans hlog_k0_lower hlog_le
  have hgt_left : (1 - ε') * ((n : ℝ) / Real.log (n : ℝ)) < (stirlingMode n : ℝ) := by
    by_contra hle
    push Not at hle
    have hx_pos : 0 < (stirlingMode n : ℝ) := Nat.cast_pos.2 hK1
    have hycrit : ((1 - ε') * ((n : ℝ) / Real.log (n : ℝ))) *
        Real.log ((1 - ε') * ((n : ℝ) / Real.log (n : ℝ))) ≤ (n : ℝ) := by
      have hc1_pos : 0 < 1 - ε' := by linarith
      have hy_nonneg : 0 ≤ (1 - ε') * ((n : ℝ) / Real.log (n : ℝ)) :=
        mul_nonneg hc1_pos.le hrat_pos.le
      have hlog_c1_nonpos : Real.log (1 - ε') ≤ 0 := Real.log_nonpos hc1_pos.le (by linarith)
      have hlog_log_nonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
      have hlog_y_le :
          Real.log ((1 - ε') * ((n : ℝ) / Real.log (n : ℝ))) ≤ Real.log (n : ℝ) := by
        rw [Real.log_mul hc1_pos.ne' hrat_pos.ne', Real.log_div hn_pos.ne' hlog_pos.ne']
        linarith
      calc
        ((1 - ε') * ((n : ℝ) / Real.log (n : ℝ))) *
            Real.log ((1 - ε') * ((n : ℝ) / Real.log (n : ℝ)))
            ≤ ((1 - ε') * ((n : ℝ) / Real.log (n : ℝ))) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_y_le hy_nonneg
        _ = (1 - ε') * (((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ)) := by ring
        _ = (1 - ε') * (n : ℝ) := by rw [div_mul_cancel₀ _ hlog_pos.ne']
        _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
        _ = (n : ℝ) := one_mul _
    have hmono := stirlingProfile_mono_left hx_pos hle hycrit
    have hδ_le : δ ≤ δ₁ := min_le_left _ _
    have hδn : (1 + δ) * (n : ℝ) ≤ (1 + δ₁) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    linarith
  have hlt_right : (stirlingMode n : ℝ) < (1 + ε') * ((n : ℝ) / Real.log (n : ℝ)) := by
    by_contra hge
    push Not at hge
    have hy0_pos : 0 < (1 + ε') * ((n : ℝ) / Real.log (n : ℝ)) := by positivity
    have hanti := stirlingProfile_anti_right hy0_pos hcrit hge
    have hδ_le : δ ≤ δ₂ := min_le_right _ _
    have hδn : (1 + δ) * (n : ℝ) ≤ (1 + δ₂) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := (lt_div_iff₀ hrat_pos).2 hgt_left
    linarith
  · have := (div_lt_iff₀ hrat_pos).2 hlt_right
    linarith

/-- Asymptotic equivalence $K_n \sim n / \log n$ as $n \to \infty$ for the canonical mode of
the Stirling numbers of the second kind. -/
theorem stirlingMode_isEquivalent :
    (fun n : ℕ ↦ (stirlingMode n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_stirlingMode_div

/-! ### Reusable Stirling-second upper bounds for chromatic-polynomial counting -/

/-- Elementary combinatorial upper bound $S(n, k) \le k^n$ for all $n, k \in \mathbb{N}$. -/
theorem stirlingSecond_le_pow (n k : ℕ) : Nat.stirlingSecond n k ≤ k ^ n := by
  calc
    Nat.stirlingSecond n k = 1 * Nat.stirlingSecond n k := (one_mul _).symm
    _ ≤ k.factorial * Nat.stirlingSecond n k :=
          Nat.mul_le_mul_right _ (Nat.factorial_pos k)
    _ ≤ k ^ n := Nat.factorial_mul_stirlingSecond_le_pow n k

/-- Row-uniform elementary upper bound $S(n, k) \le n^n$ for all $n, k \in \mathbb{N}$. -/
theorem stirlingSecond_le_pow_self (n k : ℕ) : Nat.stirlingSecond n k ≤ n ^ n := by
  by_cases hkn : k ≤ n
  · exact le_trans (stirlingSecond_le_pow n k) (Nat.pow_le_pow_left hkn n)
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]
    exact Nat.zero_le _

/-- Real upper bound $S(n, k) \le n^n e^n$ for all $n, k \in \mathbb{N}$, bounding the maximum
Stirling number of the second kind in row $n$. -/
theorem stirlingSecond_le_pow_mul_exp_pow (n k : ℕ) :
    (Nat.stirlingSecond n k : ℝ) ≤ (n : ℝ) ^ n * Real.exp (n : ℝ) := by
  have hbase : (Nat.stirlingSecond n k : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast stirlingSecond_le_pow_self n k
  have hexp_ge_one : (1 : ℝ) ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
  calc
    (Nat.stirlingSecond n k : ℝ) ≤ (n : ℝ) ^ n * 1 := by linarith
    _ ≤ (n : ℝ) ^ n * Real.exp (n : ℝ) :=
          mul_le_mul_of_nonneg_left hexp_ge_one (pow_nonneg (Nat.cast_nonneg n) n)

/-- Product upper bound $\prod_{i=1}^{n} S(n, i) \le S(n, K_n)^n$ for every $n \ge 1$. -/
theorem prod_stirlingSecond_le_mode_pow {n : ℕ} (hn : 1 ≤ n) :
    ∏ i ∈ Finset.Icc 1 n, Nat.stirlingSecond n i ≤
      Nat.stirlingSecond n (stirlingMode n) ^ n := by
  calc
    ∏ i ∈ Finset.Icc 1 n, Nat.stirlingSecond n i
        ≤ ∏ _i ∈ Finset.Icc 1 n, Nat.stirlingSecond n (stirlingMode n) :=
          Finset.prod_le_prod fun i hi ↦
            stirlingSecond_le_mode_of_mem_Icc hn (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
    _ = Nat.stirlingSecond n (stirlingMode n) ^ n := by
          simp [Nat.card_Icc]

/-- Shifted product upper bound $\prod_{i=1}^{n} (S(n, i) + 1) \le (S(n, K_n) + 1)^n \le
(2 n^n)^n$ for every $n \ge 1$, bounding the number of distinct chromatic coefficient tuples
$(b_1(H), \dots, b_n(H))$ with $0 \le b_i(H) \le S(n, i)$. -/
theorem prod_stirlingSecond_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∏ i ∈ Finset.Icc 1 n, (Nat.stirlingSecond n i + 1) ≤ (2 * n ^ n) ^ n := by
  have h1 : ∏ i ∈ Finset.Icc 1 n, (Nat.stirlingSecond n i + 1) ≤
      (Nat.stirlingSecond n (stirlingMode n) + 1) ^ n := by
    calc
      ∏ i ∈ Finset.Icc 1 n, (Nat.stirlingSecond n i + 1)
          ≤ ∏ _i ∈ Finset.Icc 1 n, (Nat.stirlingSecond n (stirlingMode n) + 1) :=
            Finset.prod_le_prod fun i hi ↦
              Nat.add_le_add_right
                (stirlingSecond_le_mode_of_mem_Icc hn
                  (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2) 1
      _ = (Nat.stirlingSecond n (stirlingMode n) + 1) ^ n := by
            simp [Nat.card_Icc]
  have hnn_pos : 1 ≤ n ^ n := Nat.one_le_pow n n hn
  have hmode_bound : Nat.stirlingSecond n (stirlingMode n) + 1 ≤ 2 * n ^ n := by
    have := stirlingSecond_le_pow_self n (stirlingMode n)
    omega
  exact le_trans h1 (Nat.pow_le_pow_left hmode_bound n)

/-! ### Explicit small-row evaluations and non-vacuity witnesses -/

/-- Explicit verification of `stirlingMode` on small rows ($n = 1, 2, 3, 4$), illustrating both
the unique-maximum case ($K_3 = 2$ with $S(3, 1) = 1 < S(3, 2) = 3 > S(3, 3) = 1$ and
$K_4 = 2$ with $S(4, 2) = 7 > S(4, 3) = 6$) and the consecutive-maximum tie ($n = 2$,
$K_2 = 1$ with $S(2, 1) = S(2, 2) = 1$). -/
theorem stirlingMode_small_witnesses :
    stirlingMode 1 = 1 ∧
    stirlingMode 2 = 1 ∧ Nat.stirlingSecond 2 1 = Nat.stirlingSecond 2 2 ∧
    stirlingMode 3 = 2 ∧ Nat.stirlingSecond 3 1 < Nat.stirlingSecond 3 2 ∧
      Nat.stirlingSecond 3 3 < Nat.stirlingSecond 3 2 ∧
    stirlingMode 4 = 2 ∧ Nat.stirlingSecond 4 3 < Nat.stirlingSecond 4 2 := by
  have h1 : stirlingMode 1 = 1 := by
    have hb := stirlingMode_bounds (n := 1) le_rfl
    omega
  have h2 : stirlingMode 2 = 1 := by
    have hb := stirlingMode_bounds (n := 2) (by decide)
    by_contra hne
    have hK2 : stirlingMode 2 = 2 := by omega
    have hlt := stirlingSecond_lt_mode_of_lt (n := 2) (i := 1) (by decide) le_rfl (by omega)
    rw [hK2] at hlt
    exact absurd hlt (by decide)
  have h3 : stirlingMode 3 = 2 := by
    have hb := stirlingMode_bounds (n := 3) (by decide)
    have hge1 := stirlingSecond_le_mode_of_mem_Icc (n := 3) (i := 2) (by decide) (by decide)
      (by decide)
    rcases (by omega : stirlingMode 3 = 1 ∨ stirlingMode 3 = 2 ∨ stirlingMode 3 = 3) with
      hK | hK | hK
    · rw [hK] at hge1
      exact absurd hge1 (by decide)
    · exact hK
    · rw [hK] at hge1
      exact absurd hge1 (by decide)
  have h4 : stirlingMode 4 = 2 := by
    have hb := stirlingMode_bounds (n := 4) (by decide)
    have hge2 := stirlingSecond_le_mode_of_mem_Icc (n := 4) (i := 2) (by decide) (by decide)
      (by decide)
    rcases (by omega :
        stirlingMode 4 = 1 ∨ stirlingMode 4 = 2 ∨ stirlingMode 4 = 3 ∨ stirlingMode 4 = 4) with
      hK | hK | hK | hK
    · rw [hK] at hge2
      exact absurd hge2 (by decide)
    · exact hK
    · rw [hK] at hge2
      exact absurd hge2 (by decide)
    · rw [hK] at hge2
      exact absurd hge2 (by decide)
  exact ⟨h1, h2, by decide, h3, by decide, by decide, h4, by decide⟩

end Papers.arxiv_1712_07357
