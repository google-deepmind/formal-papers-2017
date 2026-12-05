module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "On binomial coefficients
   modulo squares of primes", arXiv:1712.02095 (v2), https://arxiv.org/abs/1712.02095. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_02095.PolynomialAndFirstTheorem

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# The Second and Third Main Congruences (Theorems 1.9 and 1.10)

This module formalizes the remaining definitions and main theorems of Darij Grinberg's *"On
binomial coefficients modulo squares of primes"* (`arXiv:1712.02095v2`, *Integers* 19 (2019),
#A14): `alpha`, `epsilon`, Lemmas 2.22–2.23 (`lem.A1`, `lem.C1`), Theorem 1.9 (`thm.Z2`), Lemmas
2.24–2.27 (`lem.A7`, `lem.A8`, `lem.A9a`, `lem.A9`), and Theorem 1.10 (`thm.Z3`), together with
private non-vacuity checks across all residue classes modulo 3 and sharpness verification for the
oddness assumption.

## Main declarations

* `Papers.arxiv_1712_02095.alpha`: partial sum `α_r = ∑_{n=0}^{r-1} \binom{2n}{n}` (Theorem 1.9
  `thm.Z2`).
* `Papers.arxiv_1712_02095.epsilon`: double sum
  `ε_{r,s} = ∑_{m=0}^{r-1} ∑_{n=0}^{s-1} \binom{n+m}{m}^2` (Theorem 1.10 `thm.Z3`).
* `Papers.arxiv_1712_02095.intChoose_mul_add_two_mul_sub_modEq`: Lemma 2.22 (`lem.A1`).
* `Papers.arxiv_1712_02095.sum_intChoose_mul_add_two_mul_modEq`: Lemma 2.23 (`lem.C1`).
* `Papers.arxiv_1712_02095.sum_centralBinom_mul_modEq_eta_mul_alpha`: Theorem 1.9 (`thm.Z2`).
* `Papers.arxiv_1712_02095.sum_sum_intChoose_sub_mul_modEq`: Lemma 2.24 (`lem.A7`).
* `Papers.arxiv_1712_02095.sum_sum_intChoose_sq_modEq`: Lemma 2.25 (`lem.A8`).
* `Papers.arxiv_1712_02095.prime_dvd_intChoose_add_add`: Lemma 2.26 (`lem.A9a`).
* `Papers.arxiv_1712_02095.sum_sum_intChoose_add_add_sq_modEq`: Lemma 2.27 (`lem.A9`).
* `Papers.arxiv_1712_02095.sum_sum_choose_add_sq_modEq_eta_mul_epsilon`: Theorem 1.10 (`thm.Z3`).

## Source correspondence

Compiled source `azbincong.tex` (`arXiv:1712.02095v2`, under `\excludecomment{verlong}`),
Sections 1.3, 2.6, and 2.7.
-/

@[expose] public section

namespace Papers.arxiv_1712_02095

open Finset Polynomial

/-! ### Auxiliary sums `α_r` and `ε_{r,s}` -/

/-- The partial sum `α_r = ∑_{n=0}^{r-1} \binom{2n}{n}` appearing in Theorem 1.9 (`thm.Z2`). -/
def alpha (r : ℕ) : ℤ :=
  ∑ n ∈ Finset.range r, ((2 * n).choose n : ℤ)

theorem alpha_def (r : ℕ) : alpha r = ∑ n ∈ Finset.range r, ((2 * n).choose n : ℤ) := rfl

@[simp]
theorem alpha_zero : alpha 0 = 0 := by simp [alpha]

@[simp]
theorem alpha_succ (r : ℕ) : alpha (r + 1) = alpha r + ((2 * r).choose r : ℤ) := by
  simp [alpha, Finset.sum_range_succ]

/-- The double sum `ε_{r,s} = ∑_{m=0}^{r-1} ∑_{n=0}^{s-1} \binom{n+m}{m}^2` appearing in
Theorem 1.10 (`thm.Z3`). -/
def epsilon (r s : ℕ) : ℤ :=
  ∑ m ∈ Finset.range r, ∑ n ∈ Finset.range s, ((n + m).choose m : ℤ) ^ 2

theorem epsilon_def (r s : ℕ) :
    epsilon r s = ∑ m ∈ Finset.range r, ∑ n ∈ Finset.range s, ((n + m).choose m : ℤ) ^ 2 :=
  rfl

@[simp]
theorem epsilon_zero_left (s : ℕ) : epsilon 0 s = 0 := by simp [epsilon]

@[simp]
theorem epsilon_zero_right (r : ℕ) : epsilon r 0 = 0 := by simp [epsilon]

private theorem sum_modEq_sum {α : Type*} (s : Finset α) (f g : α → ℤ) (m : ℤ)
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD m]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun x hx => Int.modEq_iff_dvd.mp (h x hx)

private theorem sum_range_mul (r p : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ n ∈ Finset.range (r * p), f n =
      ∑ K ∈ Finset.range r, ∑ l ∈ Finset.range p, f (K * p + l) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun n _ => (n / p, n % p))
    (fun pkl _ => pkl.1 * p + pkl.2)
    (fun n hn => ?_)
    (fun pkl hpkl => ?_)
    (fun n _ => ?_)
    (fun pkl hpkl => ?_)
    (fun n _ => ?_)
  · rw [Finset.mem_range] at hn
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt n hp⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpkl
    rw [Finset.mem_range]
    nlinarith
  · exact Nat.div_add_mod' n p
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpkl
    ext
    · dsimp only
      rw [mul_comm pkl.1 p, Nat.mul_add_div hp, Nat.div_eq_of_lt hpkl.2, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hpkl.2]
  · simp only [Nat.div_add_mod']

/-! ### Proving Theorem 1.9 (Lemmas 2.22–2.23, Theorem 1.9) -/

/-- Lemma 2.22 (`lem.A1`): for `N ∈ ℤ`, `K ∈ ℕ`, prime `p`, and `l ∈ {0, ..., p - 1}`,
`\binom{Np + 2l}{Kp + l} - \binom{N}{K} \binom{2l}{l} ≡
N \binom{N}{K} (\binom{p + 2l}{l} - \binom{2l}{l}) [ZMOD p^2]`. -/
theorem intChoose_mul_add_two_mul_sub_modEq (N : ℤ) (K : ℕ) {p : ℕ} (hp : p.Prime)
    {l : ℕ} (hl : l < p) :
    intChoose (N * (p : ℤ) + (2 * l : ℕ)) ((K * p + l : ℕ) : ℤ) -
        intChoose N (K : ℤ) * ((2 * l).choose l : ℤ) ≡
      N * intChoose N (K : ℤ) * (((p + 2 * l).choose l : ℤ) - ((2 * l).choose l : ℤ))
        [ZMOD (p : ℤ) ^ 2] := by
  have hA1a := intChoose_add_two_mul_eq (N * (p : ℤ)) (K * p) l
  have hbab : intChoose (N * (p : ℤ)) ((K * p : ℕ) : ℤ) ≡
      intChoose N (K : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    have hKcast : ((K * p : ℕ) : ℤ) = (K : ℤ) * (p : ℤ) := by push_cast; ring
    rw [hKcast]
    exact intChoose_babbage_modEq hp N (K : ℤ)
  have hterm0 : intChoose (N * (p : ℤ)) ((K * p : ℕ) : ℤ) * ((2 * l).choose l : ℤ) ≡
      intChoose N (K : ℤ) * ((2 * l).choose l : ℤ) [ZMOD (p : ℤ) ^ 2] :=
    hbab.mul_right _
  have hterms : ∑ i ∈ Finset.Icc 1 l,
      (intChoose (N * (p : ℤ)) ((K * p + i : ℕ) : ℤ) +
        intChoose (N * (p : ℤ)) (((K * p : ℕ) : ℤ) - (i : ℤ))) *
        ((2 * l).choose (l - i) : ℤ) ≡
      ∑ i ∈ Finset.Icc 1 l,
        (N * intChoose N (K : ℤ) * (p.choose i : ℤ)) * ((2 * l).choose (l - i) : ℤ)
        [ZMOD (p : ℤ) ^ 2] := by
    refine sum_modEq_sum (Finset.Icc 1 l) _ _ _ fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hbailey := bailey_add_add_sub_modEq hp N (K : ℤ) hi.1 (lt_of_le_of_lt hi.2 hl)
    have hadd_cast : ((K * p + i : ℕ) : ℤ) = (K : ℤ) * (p : ℤ) + (i : ℤ) := by
      push_cast; ring
    have hsub_cast : ((K * p : ℕ) : ℤ) - (i : ℤ) = (K : ℤ) * (p : ℤ) - (i : ℤ) := by
      push_cast; ring
    rw [← hadd_cast, ← hsub_cast] at hbailey
    exact hbailey.mul_right _
  have hsum_eq : ∑ i ∈ Finset.Icc 1 l,
        (N * intChoose N (K : ℤ) * (p.choose i : ℤ)) * ((2 * l).choose (l - i) : ℤ) =
      N * intChoose N (K : ℤ) * (((p + 2 * l).choose l : ℤ) - ((2 * l).choose l : ℤ)) := by
    rw [← sum_choose_mul_choose_two_mul p l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hA1a]
  have hcomb := hterm0.add hterms
  rw [hsum_eq] at hcomb
  simpa only [add_sub_cancel_left] using
    hcomb.sub_right (intChoose N (K : ℤ) * ((2 * l).choose l : ℤ))

/-- Lemma 2.23 (`lem.C1`): for an odd prime `p`, `N ∈ ℤ`, and `K ∈ ℕ`,
`∑_{l=0}^{p-1} \binom{Np + 2l}{Kp + l} ≡ \binom{N}{K} η_p [ZMOD p^2]`. -/
theorem sum_intChoose_mul_add_two_mul_modEq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (N : ℤ) (K : ℕ) :
    (∑ l ∈ Finset.range p,
      intChoose (N * (p : ℤ) + (2 * l : ℕ)) ((K * p + l : ℕ) : ℤ)) ≡
      intChoose N (K : ℤ) * eta (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hsum_A1 : ∑ l ∈ Finset.range p,
        (intChoose (N * (p : ℤ) + (2 * l : ℕ)) ((K * p + l : ℕ) : ℤ) -
          intChoose N (K : ℤ) * ((2 * l).choose l : ℤ)) ≡
      N * intChoose N (K : ℤ) *
        ∑ l ∈ Finset.range p, (((p + 2 * l).choose l : ℤ) - ((2 * l).choose l : ℤ))
        [ZMOD (p : ℤ) ^ 2] := by
    rw [Finset.mul_sum]
    refine sum_modEq_sum (Finset.range p) _ _ _ fun l hl => ?_
    rw [Finset.mem_range] at hl
    exact intChoose_mul_add_two_mul_sub_modEq N K hp hl
  have hA6 := sum_intChoose_add_two_mul_sub_modEq hp hp_odd 1
  have hA6_cast : ∑ l ∈ Finset.range p, (((p + 2 * l).choose l : ℤ) - ((2 * l).choose l : ℤ)) =
      ∑ l ∈ Finset.range p,
        (intChoose ((1 : ℤ) * (p : ℤ) + (2 * l : ℕ)) (l : ℤ) - ((2 * l).choose l : ℤ)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [one_mul, ← intChoose_natCast (p + 2 * l) l]
    congr 2
  rw [← hA6_cast] at hA6
  have hZ1 := sum_centralBinom_modEq_eta hp hp_odd
  have hzero : N * intChoose N (K : ℤ) *
      ∑ l ∈ Finset.range p, (((p + 2 * l).choose l : ℤ) - ((2 * l).choose l : ℤ)) ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
    simpa only [mul_zero] using hA6.mul_left (N * intChoose N (K : ℤ))
  have hdiff := hsum_A1.trans hzero
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hdiff
  have heq : ∑ l ∈ Finset.range p, intChoose (N * (p : ℤ) + (2 * l : ℕ)) ((K * p + l : ℕ) : ℤ) ≡
      intChoose N (K : ℤ) * ∑ l ∈ Finset.range p, ((2 * l).choose l : ℤ)
      [ZMOD (p : ℤ) ^ 2] := by
    have hadd := hdiff.add_right
      (intChoose N (K : ℤ) * ∑ l ∈ Finset.range p, ((2 * l).choose l : ℤ))
    simpa only [sub_add_cancel, zero_add] using hadd
  exact heq.trans (hZ1.mul_left _)

/-- Theorem 1.9 (`thm.Z2`): for any odd prime `p` and `r ∈ ℕ`,
`∑_{n=0}^{rp-1} \binom{2n}{n} ≡ η_p α_r [ZMOD p^2]`. -/
theorem sum_centralBinom_mul_modEq_eta_mul_alpha {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (r : ℕ) :
    (∑ n ∈ Finset.range (r * p), ((2 * n).choose n : ℤ)) ≡
      eta (p : ℤ) * alpha r [ZMOD (p : ℤ) ^ 2] := by
  rw [sum_range_mul r p hp.pos]
  have houter : ∑ K ∈ Finset.range r, ∑ l ∈ Finset.range p,
        ((2 * (K * p + l)).choose (K * p + l) : ℤ) ≡
      ∑ K ∈ Finset.range r, ((2 * K).choose K : ℤ) * eta (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    refine sum_modEq_sum (Finset.range r) _ _ _ fun K _ => ?_
    have hC1 := sum_intChoose_mul_add_two_mul_modEq hp hp_odd (2 * (K : ℤ)) K
    have hrew_lhs : ∑ l ∈ Finset.range p, ((2 * (K * p + l)).choose (K * p + l) : ℤ) =
        ∑ l ∈ Finset.range p,
          intChoose ((2 * (K : ℤ)) * (p : ℤ) + (2 * l : ℕ)) ((K * p + l : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← intChoose_natCast (2 * (K * p + l)) (K * p + l)]
      congr 1
      push_cast; ring
    have hrew_rhs : intChoose (2 * (K : ℤ)) (K : ℤ) = ((2 * K).choose K : ℤ) := by
      rw [← intChoose_natCast (2 * K) K]
      congr 1
    rw [hrew_lhs]
    rw [hrew_rhs] at hC1
    exact hC1
  have halpha : ∑ K ∈ Finset.range r, ((2 * K).choose K : ℤ) * eta (p : ℤ) =
      eta (p : ℤ) * alpha r := by
    rw [alpha_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => mul_comm _ _
  rwa [halpha] at houter

/-! ### Proving Theorem 1.10 (Lemmas 2.24–2.27, Theorem 1.10) -/

/-- Lemma 2.24 (`lem.A7`): for an odd prime `p`, `N ∈ ℤ`, and `K ∈ ℕ`,
`∑_{l=0}^{p-1} ∑_{m=0}^{l} (\binom{Np + l}{Kp + m} - \binom{N}{K} \binom{l}{m}) \binom{l}{m}
≡ 0 [ZMOD p^2]`. -/
theorem sum_sum_intChoose_sub_mul_modEq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (N : ℤ) (K : ℕ) :
    (∑ l ∈ Finset.range p, ∑ m ∈ Finset.range (l + 1),
      (intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) -
        intChoose N (K : ℤ) * (l.choose m : ℤ)) * (l.choose m : ℤ)) ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
  have hcollapse : ∀ l : ℕ, ∑ m ∈ Finset.range (l + 1),
      (intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) -
        intChoose N (K : ℤ) * (l.choose m : ℤ)) * (l.choose m : ℤ) =
      intChoose (N * (p : ℤ) + (2 * l : ℕ)) ((K * p + l : ℕ) : ℤ) -
        intChoose N (K : ℤ) * ((2 * l).choose l : ℤ) := by
    intro l
    have hsplit : ∑ m ∈ Finset.range (l + 1),
        (intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) -
          intChoose N (K : ℤ) * (l.choose m : ℤ)) * (l.choose m : ℤ) =
        (∑ m ∈ Finset.range (l + 1),
          intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) * (l.choose m : ℤ)) -
          intChoose N (K : ℤ) * ∑ m ∈ Finset.range (l + 1),
            intChoose (l : ℤ) ((0 + m : ℕ) : ℤ) * (l.choose m : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [zero_add, intChoose_natCast]
      ring
    have hv1 := sum_intChoose_add_mul_choose (N * (p : ℤ) + (l : ℤ)) l (K * p)
    have hv2 := sum_intChoose_add_mul_choose (l : ℤ) l 0
    have hsum1 : ∑ m ∈ Finset.range (l + 1),
        intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) * (l.choose m : ℤ) =
        intChoose (N * (p : ℤ) + (2 * l : ℕ)) ((K * p + l : ℕ) : ℤ) := by
      rw [hv1]
      congr 1
      push_cast; ring
    have hsum2 : ∑ m ∈ Finset.range (l + 1),
        intChoose (l : ℤ) ((0 + m : ℕ) : ℤ) * (l.choose m : ℤ) = ((2 * l).choose l : ℤ) := by
      rw [hv2, zero_add, ← intChoose_natCast (2 * l) l]
      congr 1
      push_cast; ring
    rw [hsplit, hsum1, hsum2]
  have hsum_eq : ∑ l ∈ Finset.range p, ∑ m ∈ Finset.range (l + 1),
        (intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) -
          intChoose N (K : ℤ) * (l.choose m : ℤ)) * (l.choose m : ℤ) =
      ∑ l ∈ Finset.range p,
        (intChoose (N * (p : ℤ) + (2 * l : ℕ)) ((K * p + l : ℕ) : ℤ) -
          intChoose N (K : ℤ) * ((2 * l).choose l : ℤ)) :=
    Finset.sum_congr rfl fun l _ => hcollapse l
  rw [hsum_eq]
  have hA1 : ∑ l ∈ Finset.range p,
        (intChoose (N * (p : ℤ) + (2 * l : ℕ)) ((K * p + l : ℕ) : ℤ) -
          intChoose N (K : ℤ) * ((2 * l).choose l : ℤ)) ≡
      N * intChoose N (K : ℤ) *
        ∑ l ∈ Finset.range p, (((p + 2 * l).choose l : ℤ) - ((2 * l).choose l : ℤ))
        [ZMOD (p : ℤ) ^ 2] := by
    rw [Finset.mul_sum]
    refine sum_modEq_sum (Finset.range p) _ _ _ fun l hl => ?_
    rw [Finset.mem_range] at hl
    exact intChoose_mul_add_two_mul_sub_modEq N K hp hl
  have hA6 := sum_intChoose_add_two_mul_sub_modEq hp hp_odd 1
  have hA6_cast : ∑ l ∈ Finset.range p, (((p + 2 * l).choose l : ℤ) - ((2 * l).choose l : ℤ)) =
      ∑ l ∈ Finset.range p,
        (intChoose ((1 : ℤ) * (p : ℤ) + (2 * l : ℕ)) (l : ℤ) - ((2 * l).choose l : ℤ)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [one_mul, ← intChoose_natCast (p + 2 * l) l]
    congr 2
  rw [← hA6_cast] at hA6
  have hzero : N * intChoose N (K : ℤ) *
      ∑ l ∈ Finset.range p, (((p + 2 * l).choose l : ℤ) - ((2 * l).choose l : ℤ)) ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
    simpa only [mul_zero] using hA6.mul_left (N * intChoose N (K : ℤ))
  exact hA1.trans hzero

/-- Lemma 2.25 (`lem.A8`): for an odd prime `p`, `N ∈ ℤ`, and `K ∈ ℕ`,
`∑_{l=0}^{p-1} ∑_{m=0}^{l} \binom{Np + l}{Kp + m}^2 ≡ \binom{N}{K}^2 η_p [ZMOD p^2]`. -/
theorem sum_sum_intChoose_sq_modEq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (N : ℤ) (K : ℕ) :
    (∑ l ∈ Finset.range p, ∑ m ∈ Finset.range (l + 1),
      intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) ^ 2) ≡
      intChoose N (K : ℤ) ^ 2 * eta (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hpt : ∀ l ∈ Finset.range p, ∀ m ∈ Finset.range (l + 1),
      intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) ^ 2 -
        (intChoose N (K : ℤ) * (l.choose m : ℤ)) ^ 2 ≡
      2 * intChoose N (K : ℤ) *
        ((intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) -
          intChoose N (K : ℤ) * (l.choose m : ℤ)) * (l.choose m : ℤ))
        [ZMOD (p : ℤ) ^ 2] := by
    intro l hl m hm
    rw [Finset.mem_range] at hl hm
    have hluc := intChoose_lucas_modEq hp N (K : ℤ) hl (by omega : m < p)
    have hcast : ((K * p + m : ℕ) : ℤ) = (K : ℤ) * (p : ℤ) + (m : ℤ) := by push_cast; ring
    rw [← hcast] at hluc
    have hdvd : (p : ℤ) ∣ intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) -
        intChoose N (K : ℤ) * (l.choose m : ℤ) :=
      Int.modEq_iff_dvd.mp hluc.symm
    have hAab := sq_sub_sq_modEq hdvd
    have heq : 2 * (intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) -
          intChoose N (K : ℤ) * (l.choose m : ℤ)) * (intChoose N (K : ℤ) * (l.choose m : ℤ)) =
        2 * intChoose N (K : ℤ) *
          ((intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) -
            intChoose N (K : ℤ) * (l.choose m : ℤ)) * (l.choose m : ℤ)) := by ring
    rwa [heq] at hAab
  have hdiff : ∑ l ∈ Finset.range p, ∑ m ∈ Finset.range (l + 1),
        (intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) ^ 2 -
          (intChoose N (K : ℤ) * (l.choose m : ℤ)) ^ 2) ≡
      2 * intChoose N (K : ℤ) *
        ∑ l ∈ Finset.range p, ∑ m ∈ Finset.range (l + 1),
          (intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) -
            intChoose N (K : ℤ) * (l.choose m : ℤ)) * (l.choose m : ℤ)
        [ZMOD (p : ℤ) ^ 2] := by
    rw [Finset.mul_sum]
    refine sum_modEq_sum (Finset.range p) _ _ _ fun l hl => ?_
    rw [Finset.mul_sum]
    exact sum_modEq_sum (Finset.range (l + 1)) _ _ _ fun m hm => hpt l hl m hm
  have hA7 := sum_sum_intChoose_sub_mul_modEq hp hp_odd N K
  have hzero : 2 * intChoose N (K : ℤ) *
      ∑ l ∈ Finset.range p, ∑ m ∈ Finset.range (l + 1),
        (intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) -
          intChoose N (K : ℤ) * (l.choose m : ℤ)) * (l.choose m : ℤ) ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
    simpa only [mul_zero] using hA7.mul_left (2 * intChoose N (K : ℤ))
  have hcong0 := hdiff.trans hzero
  simp only [Finset.sum_sub_distrib] at hcong0
  have heq_sq : ∑ l ∈ Finset.range p, ∑ m ∈ Finset.range (l + 1),
        (intChoose N (K : ℤ) * (l.choose m : ℤ)) ^ 2 =
      intChoose N (K : ℤ) ^ 2 * ∑ l ∈ Finset.range p, ((2 * l).choose l : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hv := sum_intChoose_add_mul_choose (l : ℤ) l 0
    have hdiag : ∑ m ∈ Finset.range (l + 1), (l.choose m : ℤ) ^ 2 = ((2 * l).choose l : ℤ) := by
      have hsq : ∑ m ∈ Finset.range (l + 1), (l.choose m : ℤ) ^ 2 =
          ∑ m ∈ Finset.range (l + 1), intChoose (l : ℤ) ((0 + m : ℕ) : ℤ) * (l.choose m : ℤ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [zero_add, intChoose_natCast, sq]
      rw [hsq, hv, zero_add, ← intChoose_natCast (2 * l) l]
      congr 1
      push_cast; ring
    rw [← hdiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [heq_sq] at hcong0
  have hcong1 : ∑ l ∈ Finset.range p, ∑ m ∈ Finset.range (l + 1),
        intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) ^ 2 ≡
      intChoose N (K : ℤ) ^ 2 * ∑ l ∈ Finset.range p, ((2 * l).choose l : ℤ)
      [ZMOD (p : ℤ) ^ 2] := by
    have hadd := hcong0.add_right
      (intChoose N (K : ℤ) ^ 2 * ∑ l ∈ Finset.range p, ((2 * l).choose l : ℤ))
    simpa only [sub_add_cancel, zero_add] using hadd
  exact hcong1.trans ((sum_centralBinom_modEq_eta hp hp_odd).mul_left _)

/-- Lemma 2.26 (`lem.A9a`): for a prime `p`, `N, K ∈ ℤ`, and `u, v ∈ {0, ..., p - 1}` with
`u + v ≥ p`, `p ∣ \binom{Np + u + v}{Kp + u}`. -/
theorem prime_dvd_intChoose_add_add {p : ℕ} (hp : p.Prime) (N K : ℤ) {u v : ℕ}
    (hu : u < p) (hv : v < p) (huv : p ≤ u + v) :
    (p : ℤ) ∣ intChoose (N * (p : ℤ) + (u : ℤ) + (v : ℤ)) (K * (p : ℤ) + (u : ℤ)) := by
  let c : ℕ := u + v - p
  have hc_lt : c < u := by omega
  have hcp : c < p := lt_trans hc_lt hu
  have huc : (c.choose u : ℤ) = 0 := by
    rw [Nat.choose_eq_zero_of_lt hc_lt, Nat.cast_zero]
  have hluc := intChoose_lucas_modEq hp (N + 1) K hcp hu
  have hrew : N * (p : ℤ) + (u : ℤ) + (v : ℤ) = (N + 1) * (p : ℤ) + (c : ℤ) := by
    have hc_cast : (c : ℤ) = (u : ℤ) + (v : ℤ) - (p : ℤ) := by omega
    rw [hc_cast]
    ring
  rw [hrew]
  rw [huc, mul_zero] at hluc
  exact Int.modEq_zero_iff_dvd.mp hluc

/-- Lemma 2.27 (`lem.A9`): for an odd prime `p`, `N ∈ ℤ`, and `K ∈ ℕ`,
`∑_{u=0}^{p-1} ∑_{v=0}^{p-1} \binom{Np + u + v}{Kp + u}^2 ≡ \binom{N}{K}^2 η_p [ZMOD p^2]`. -/
theorem sum_sum_intChoose_add_add_sq_modEq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (N : ℤ) (K : ℕ) :
    (∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p,
      intChoose (N * (p : ℤ) + (u : ℤ) + (v : ℤ)) ((K * p + u : ℕ) : ℤ) ^ 2) ≡
      intChoose N (K : ℤ) ^ 2 * eta (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hinner : ∀ u ∈ Finset.range p,
      ∑ v ∈ Finset.range p,
        intChoose (N * (p : ℤ) + (u : ℤ) + (v : ℤ)) ((K * p + u : ℕ) : ℤ) ^ 2 ≡
      ∑ l ∈ Finset.Ico u p,
        intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + u : ℕ) : ℤ) ^ 2 [ZMOD (p : ℤ) ^ 2] := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hsplit : Finset.range p = Finset.range (p - u) ∪ Finset.Ico (p - u) p := by
      ext v
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (p - u)) (Finset.Ico (p - u) p) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_range] at hv1
      rw [Finset.mem_Ico] at hv2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ v ∈ Finset.Ico (p - u) p,
        intChoose (N * (p : ℤ) + (u : ℤ) + (v : ℤ)) ((K * p + u : ℕ) : ℤ) ^ 2 ≡
        0 [ZMOD (p : ℤ) ^ 2] := by
      rw [Int.modEq_zero_iff_dvd]
      refine Finset.dvd_sum fun v hv => ?_
      rw [Finset.mem_Ico] at hv
      have hd := prime_dvd_intChoose_add_add hp N (K : ℤ) hu hv.2 (by omega)
      have hcast : ((K * p + u : ℕ) : ℤ) = (K : ℤ) * (p : ℤ) + (u : ℤ) := by push_cast; ring
      rw [hcast]
      exact pow_dvd_pow_of_dvd hd 2
    have hhead : ∑ v ∈ Finset.range (p - u),
        intChoose (N * (p : ℤ) + (u : ℤ) + (v : ℤ)) ((K * p + u : ℕ) : ℤ) ^ 2 =
        ∑ l ∈ Finset.Ico u p,
          intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + u : ℕ) : ℤ) ^ 2 := by
      refine Finset.sum_bij' (fun v _ => u + v) (fun l _ => l - u) ?_ ?_ ?_ ?_ ?_
      · intro v hv; rw [Finset.mem_range] at hv; rw [Finset.mem_Ico]; omega
      · intro l hl; rw [Finset.mem_Ico] at hl; rw [Finset.mem_range]; omega
      · intro v _; omega
      · intro l hl; rw [Finset.mem_Ico] at hl; omega
      · intro v _
        push_cast
        ring_nf
    rw [hhead]
    simpa only [add_zero] using (Int.ModEq.refl _).add htail
  have houter : ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p,
        intChoose (N * (p : ℤ) + (u : ℤ) + (v : ℤ)) ((K * p + u : ℕ) : ℤ) ^ 2 ≡
      ∑ u ∈ Finset.range p, ∑ l ∈ Finset.Ico u p,
        intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + u : ℕ) : ℤ) ^ 2 [ZMOD (p : ℤ) ^ 2] :=
    sum_modEq_sum (Finset.range p) _ _ _ hinner
  have hswap : ∑ u ∈ Finset.range p, ∑ l ∈ Finset.Ico u p,
        intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + u : ℕ) : ℤ) ^ 2 =
      ∑ l ∈ Finset.range p, ∑ m ∈ Finset.range (l + 1),
        intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) ^ 2 := by
    calc
      ∑ u ∈ Finset.range p, ∑ l ∈ Finset.Ico u p,
          intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + u : ℕ) : ℤ) ^ 2
        = ∑ ul ∈ (Finset.range p).sigma (fun u => Finset.Ico u p),
            intChoose (N * (p : ℤ) + (ul.2 : ℤ)) ((K * p + ul.1 : ℕ) : ℤ) ^ 2 := by
          rw [Finset.sum_sigma']
      _ = ∑ lm ∈ (Finset.range p).sigma (fun l => Finset.range (l + 1)),
            intChoose (N * (p : ℤ) + (lm.1 : ℤ)) ((K * p + lm.2 : ℕ) : ℤ) ^ 2 := by
          refine Finset.sum_bij'
            (fun ul _ => ⟨ul.2, ul.1⟩)
            (fun lm _ => ⟨lm.2, lm.1⟩)
            ?_ ?_ ?_ ?_ ?_
          · rintro ⟨u, l⟩ hul
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hul ⊢
            exact ⟨hul.2.2, by omega⟩
          · rintro ⟨l, m⟩ hlm
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hlm ⊢
            exact ⟨by omega, by omega, hlm.1⟩
          · rintro ⟨u, l⟩ _; rfl
          · rintro ⟨l, m⟩ _; rfl
          · rintro ⟨u, l⟩ _; rfl
      _ = ∑ l ∈ Finset.range p, ∑ m ∈ Finset.range (l + 1),
            intChoose (N * (p : ℤ) + (l : ℤ)) ((K * p + m : ℕ) : ℤ) ^ 2 := by
          rw [Finset.sum_sigma']
  rw [hswap] at houter
  exact houter.trans (sum_sum_intChoose_sq_modEq hp hp_odd N K)

/-- Theorem 1.10 (`thm.Z3`): for any odd prime `p` and `r, s ∈ ℕ`,
`∑_{n=0}^{rp-1} ∑_{m=0}^{sp-1} \binom{n + m}{m}^2 ≡ η_p ε_{r,s} [ZMOD p^2]`. -/
theorem sum_sum_choose_add_sq_modEq_eta_mul_epsilon {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (r s : ℕ) :
    (∑ n ∈ Finset.range (r * p), ∑ m ∈ Finset.range (s * p), ((n + m).choose m : ℤ) ^ 2) ≡
      eta (p : ℤ) * epsilon r s [ZMOD (p : ℤ) ^ 2] := by
  have heps : epsilon r s =
      ∑ K ∈ Finset.range s, ∑ L ∈ Finset.range r, ((K + L).choose K : ℤ) ^ 2 := by
    rw [epsilon_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Nat.choose_symm_add]
  have hreindex : ∑ n ∈ Finset.range (r * p), ∑ m ∈ Finset.range (s * p),
        ((n + m).choose m : ℤ) ^ 2 =
      ∑ K ∈ Finset.range s, ∑ L ∈ Finset.range r, ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p,
        intChoose (((K + L : ℕ) : ℤ) * (p : ℤ) + (u : ℤ) + (v : ℤ))
          ((K * p + u : ℕ) : ℤ) ^ 2 := by
    have hinner : ∀ n : ℕ, ∑ m ∈ Finset.range (s * p), ((n + m).choose m : ℤ) ^ 2 =
        ∑ K ∈ Finset.range s, ∑ u ∈ Finset.range p,
          ((n + (K * p + u)).choose (K * p + u) : ℤ) ^ 2 := fun n =>
      sum_range_mul s p hp.pos fun m => ((n + m).choose m : ℤ) ^ 2
    simp only [hinner]
    rw [sum_range_mul r p hp.pos]
    calc
      ∑ L ∈ Finset.range r, ∑ v ∈ Finset.range p, ∑ K ∈ Finset.range s, ∑ u ∈ Finset.range p,
          ((L * p + v + (K * p + u)).choose (K * p + u) : ℤ) ^ 2
        = ∑ L ∈ Finset.range r, ∑ K ∈ Finset.range s, ∑ v ∈ Finset.range p, ∑ u ∈ Finset.range p,
            ((L * p + v + (K * p + u)).choose (K * p + u) : ℤ) ^ 2 := by
          refine Finset.sum_congr rfl fun L _ => Finset.sum_comm
      _ = ∑ K ∈ Finset.range s, ∑ L ∈ Finset.range r, ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p,
            ((L * p + v + (K * p + u)).choose (K * p + u) : ℤ) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => Finset.sum_comm
      _ = ∑ K ∈ Finset.range s, ∑ L ∈ Finset.range r, ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p,
            intChoose (((K + L : ℕ) : ℤ) * (p : ℤ) + (u : ℤ) + (v : ℤ))
              ((K * p + u : ℕ) : ℤ) ^ 2 := by
          refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [← intChoose_natCast (L * p + v + (K * p + u)) (K * p + u)]
          congr 2
          push_cast; ring
  rw [hreindex, heps, Finset.mul_sum]
  refine sum_modEq_sum (Finset.range s) _ _ _ fun K _ => ?_
  rw [Finset.mul_sum]
  refine sum_modEq_sum (Finset.range r) _ _ _ fun L _ => ?_
  have hA9 := sum_sum_intChoose_add_add_sq_modEq hp hp_odd ((K + L : ℕ) : ℤ) K
  have hch : intChoose ((K + L : ℕ) : ℤ) (K : ℤ) = ((K + L).choose K : ℤ) :=
    intChoose_natCast (K + L) K
  rw [hch] at hA9
  rw [mul_comm (eta (p : ℤ))]
  exact hA9

/-! ### Non-vacuity and sharpness checks -/

private theorem nonvacuity_Z1_mod_zero :
    (∑ n ∈ Finset.range 3, ((2 * n).choose n : ℤ)) ≡ eta (3 : ℤ) [ZMOD (3 : ℤ) ^ 2] :=
  sum_centralBinom_modEq_eta Nat.prime_three (by decide)

private theorem nonvacuity_Z1_mod_two :
    (∑ n ∈ Finset.range 5, ((2 * n).choose n : ℤ)) ≡ eta (5 : ℤ) [ZMOD (5 : ℤ) ^ 2] :=
  sum_centralBinom_modEq_eta (by decide) (by decide)

private theorem nonvacuity_Z1_mod_one :
    (∑ n ∈ Finset.range 7, ((2 * n).choose n : ℤ)) ≡ eta (7 : ℤ) [ZMOD (7 : ℤ) ^ 2] :=
  sum_centralBinom_modEq_eta (by decide) (by decide)

private theorem nonvacuity_Z2_p5_r2 :
    (∑ n ∈ Finset.range (2 * 5), ((2 * n).choose n : ℤ)) ≡
      eta (5 : ℤ) * alpha 2 [ZMOD (5 : ℤ) ^ 2] :=
  sum_centralBinom_mul_modEq_eta_mul_alpha (by decide) (by decide) 2

private theorem nonvacuity_Z3_p3_r2_s2 :
    (∑ n ∈ Finset.range (2 * 3), ∑ m ∈ Finset.range (2 * 3), ((n + m).choose m : ℤ) ^ 2) ≡
      eta (3 : ℤ) * epsilon 2 2 [ZMOD (3 : ℤ) ^ 2] :=
  sum_sum_choose_add_sq_modEq_eta_mul_epsilon Nat.prime_three (by decide) 2 2

private theorem sharpness_oddness_lemA4_even_prime :
    ¬ ((∑ l ∈ Finset.range 2,
        ((Polynomial.X : ℤ[X]).eval (1 * (2 : ℤ) + (l : ℤ)) -
          (Polynomial.X : ℤ[X]).eval (l : ℤ)) *
          (Polynomial.X : ℤ[X]).eval (l : ℤ)) ≡ 0 [ZMOD (2 : ℤ) ^ 2]) := by
  simp [Finset.sum_range_succ, Int.ModEq]

end Papers.arxiv_1712_02095
