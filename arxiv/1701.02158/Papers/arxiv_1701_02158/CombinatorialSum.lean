module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilmaz Simsek, "Combinatorial applications of the special numbers and polynomials",
arXiv:1701.02158v1 (2017-01-09; published in Filomat 32 (2018), no. 20, 6869–6877,
DOI: 10.2298/FIL1820869S), https://arxiv.org/abs/1701.02158. Original paper copyright (c) 2017
Yilmaz Simsek, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import Papers.arxiv_1701_02158.SpecialNumbers

/-!
# Combinatorial Sum $B(n, k)$, Spivey Evaluations, and Boyadzhiev--Spivey Expansion

This module formalizes Simsek's combinatorial sum $B(n, k) = \sum_{j=0}^{k} \binom{k}{j} j^n$
from Section 1 of Yilmaz Simsek, *"Combinatorial applications of the special numbers and
polynomials"* (`arXiv:1701.02158v1`), including its relation $B(n, k) = k!\, y_1(n, k; 1)$,
Spivey's low-degree evaluations for $B(0, k)$, $B(1, k)$, and $B(2, k)$, and the
Boyadzhiev--Spivey Stirling-number expansion.

## Main declarations

- `Papers.arxiv_1701_02158.combinatorialSumB`, `combinatorialSumB_def`,
  `combinatorialSumB_eq_factorial_mul_y1Num`: definition and relation to `y1Num`.
- `combinatorialSumB_zero`, `two_mul_combinatorialSumB_one`, `combinatorialSumB_one`,
  `four_mul_combinatorialSumB_two`, `combinatorialSumB_two`, `combinatorialSumB_two_rat`:
  Spivey's evaluations.
- `combinatorialSumB_eq_sum_stirlingSecond`: Boyadzhiev--Spivey expansion (Eq. (1.8)).

## Source correspondence

- Eq. (1.7) (`arXiv:1701.02158v1`, Section 1, lines 225–238): `combinatorialSumB`,
  `combinatorialSumB_eq_factorial_mul_y1Num`, `combinatorialSumB_zero`,
  `combinatorialSumB_one`, `combinatorialSumB_two`, `combinatorialSumB_two_rat`.
- Eq. (1.8) (`arXiv:1701.02158v1`, Section 1, lines 240–247):
  `combinatorialSumB_eq_sum_stirlingSecond`.
-/

public section

namespace Papers.arxiv_1701_02158

open Finset

private lemma inv_factorial_mul_factorial_eq_one_cs {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

/-- Simsek's combinatorial sum $B(n, k) = \sum_{j=0}^{k} \binom{k}{j} j^n \in \mathbb{N}$
(Eq. (1.7)). -/
def combinatorialSumB (n k : ℕ) : ℕ :=
  ∑ j ∈ range (k + 1), k.choose j * j ^ n

/-- Unfolding identity for `combinatorialSumB`. -/
theorem combinatorialSumB_def (n k : ℕ) :
    combinatorialSumB n k = ∑ j ∈ range (k + 1), k.choose j * j ^ n :=
  (rfl)

/-- Relation $B(n, k) = k!\, y_1(n, k; 1)$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem combinatorialSumB_eq_factorial_mul_y1Num {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) :
    (combinatorialSumB n k : R) = (k.factorial : R) * y1Num n k (1 : R) := by
  rw [y1Num_eq_sum, ← mul_assoc, mul_comm (k.factorial : R),
    inv_factorial_mul_factorial_eq_one_cs, one_mul, combinatorialSumB_def, Nat.cast_sum]
  refine sum_congr rfl fun j _ ↦ by push_cast; ring

/-- Spivey's evaluation $B(0, k) = 2^k$. -/
@[simp]
theorem combinatorialSumB_zero (k : ℕ) : combinatorialSumB 0 k = 2 ^ k := by
  simp only [combinatorialSumB_def, pow_zero, mul_one]
  simpa [one_add_one_eq_two] using (add_pow (1 : ℕ) 1 k).symm

/-- Cleared evaluation $2 \cdot B(1, k) = k \cdot 2^k$. -/
theorem two_mul_combinatorialSumB_one (k : ℕ) : 2 * combinatorialSumB 1 k = k * 2 ^ k := by
  cases k with
  | zero => simp [combinatorialSumB_def]
  | succ k =>
    have hsum : combinatorialSumB 1 (k + 1) = (k + 1) * 2 ^ k := by
      rw [combinatorialSumB_def, sum_range_succ', Nat.choose_zero_right, pow_one, mul_zero,
        add_zero]
      have hterm : ∀ j ∈ range (k + 1), (k + 1).choose (j + 1) * (j + 1) ^ 1 =
          (k + 1) * k.choose j := fun j _ ↦ by
        have hch := (Nat.add_one_mul_choose_eq k j).symm
        rw [pow_one]
        exact hch
      rw [sum_congr rfl hterm, ← Finset.mul_sum, show ∑ j ∈ range (k + 1), k.choose j = 2 ^ k by
        simpa [one_add_one_eq_two] using (add_pow (1 : ℕ) 1 k).symm]
    rw [hsum, pow_succ']
    ring

/-- Spivey's evaluation $B(1, k) = k \cdot 2^{k - 1}$ (holding in $\mathbb{N}$ for all $k$, since
at $k = 0$ both sides vanish). -/
theorem combinatorialSumB_one (k : ℕ) : combinatorialSumB 1 k = k * 2 ^ (k - 1) := by
  cases k with
  | zero => simp [combinatorialSumB_def]
  | succ k =>
    have h := two_mul_combinatorialSumB_one (k + 1)
    rw [pow_succ', mul_left_comm] at h
    simpa using mul_left_cancel₀ (by norm_num : 2 ≠ 0) h

/-- Cleared evaluation $4 \cdot B(2, k) = k (k + 1) \cdot 2^k$. -/
theorem four_mul_combinatorialSumB_two (k : ℕ) :
    4 * combinatorialSumB 2 k = k * (k + 1) * 2 ^ k := by
  rcases k with _ | _ | k
  · simp [combinatorialSumB_def]
  · simp [combinatorialSumB_def, sum_range_succ]
  · have hsum : combinatorialSumB 2 (k + 2) = (k + 2) * (k + 3) * 2 ^ k := by
      rw [combinatorialSumB_def, sum_range_succ', Nat.choose_zero_right, zero_pow (by norm_num),
        mul_zero, add_zero]
      have hterm : ∀ j ∈ range (k + 2), (k + 2).choose (j + 1) * (j + 1) ^ 2 =
          (k + 2) * ((k + 1).choose j * (j + 1)) := fun j _ ↦ by
        have hch := (Nat.add_one_mul_choose_eq (k + 1) j).symm
        calc
          (k + 2).choose (j + 1) * (j + 1) ^ 2
              = ((k + 2).choose (j + 1) * (j + 1)) * (j + 1) := by ring
          _ = ((k + 2) * (k + 1).choose j) * (j + 1) := by rw [hch]
          _ = (k + 2) * ((k + 1).choose j * (j + 1)) := by ring
      rw [sum_congr rfl hterm, ← Finset.mul_sum]
      have hsplit : ∑ j ∈ range (k + 2), (k + 1).choose j * (j + 1) =
          (∑ j ∈ range (k + 2), (k + 1).choose j * j) +
            ∑ j ∈ range (k + 2), (k + 1).choose j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ by ring
      have h1 : ∑ j ∈ range (k + 2), (k + 1).choose j * j = (k + 1) * 2 ^ k := by
        simpa [combinatorialSumB_def] using combinatorialSumB_one (k + 1)
      have h2 : ∑ j ∈ range (k + 2), (k + 1).choose j = 2 ^ (k + 1) := by
        simpa [one_add_one_eq_two] using (add_pow (1 : ℕ) 1 (k + 1)).symm
      rw [hsplit, h1, h2, pow_succ']
      ring
    rw [hsum, show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring]
    ring

/-- Spivey's evaluation $B(2, k) = k (k + 1) 2^{k - 2}$ over $\mathbb{N}$ for $k \neq 1$. -/
theorem combinatorialSumB_two {k : ℕ} (hk : k ≠ 1) :
    combinatorialSumB 2 k = k * (k + 1) * 2 ^ (k - 2) := by
  rcases k with _ | _ | k
  · simp [combinatorialSumB_def]
  · exact absurd rfl hk
  · have h := four_mul_combinatorialSumB_two (k + 2)
    have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
    rw [hpow] at h
    have h4 : 4 * combinatorialSumB 2 (k + 2) = 4 * ((k + 2) * (k + 3) * 2 ^ k) := by
      linarith
    have hres := mul_left_cancel₀ (by norm_num : 4 ≠ 0) h4
    simpa [Nat.add_assoc] using hres

/-- Rational form of Spivey's evaluation $B(2, k) = k (k + 1) 2^{k - 2}$ valid for all
$k \in \mathbb{N}$ via integer powers. -/
theorem combinatorialSumB_two_rat (k : ℕ) :
    (combinatorialSumB 2 k : ℚ) = (k : ℚ) * ((k : ℚ) + 1) * (2 : ℚ) ^ ((k : ℤ) - 2) := by
  have h := congrArg (Nat.cast (R := ℚ)) (four_mul_combinatorialSumB_two k)
  push_cast at h
  have h2z : (4 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 2) = (2 : ℚ) ^ (k : ℤ) := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    ring_nf
  rw [← zpow_natCast (2 : ℚ) k, ← h2z] at h
  linarith

/-- Boyadzhiev--Spivey expansion (Eq. (1.8)):
$B(m, n) = \sum_{j=0}^{n} \binom{n}{j} j!\, 2^{n - j} S_2(m, j)$. -/
theorem combinatorialSumB_eq_sum_stirlingSecond (m n : ℕ) :
    combinatorialSumB m n =
      ∑ j ∈ range (n + 1), n.choose j * j.factorial * 2 ^ (n - j) * Nat.stirlingSecond m j := by
  have hexp :
      ∑ j ∈ range (n + 1), n.choose j * j.factorial * 2 ^ (n - j) * Nat.stirlingSecond m j =
        ∑ r ∈ range (n + 1), n.choose r * r ^ m := by
    have h1 : ∀ j ∈ range (n + 1),
        n.choose j * j.factorial * 2 ^ (n - j) * Nat.stirlingSecond m j =
          2 ^ (n - j) * n.choose j * (j.factorial * Nat.stirlingSecond m j) := fun j _ ↦ by ring
    rw [sum_congr rfl h1]
    have hpow : ∀ r ∈ range (n + 1),
        r ^ m = ∑ j ∈ range (n + 1), j.factorial * Nat.stirlingSecond m j * r.choose j := by
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial r m]
      simp_rw [Nat.descFactorial_eq_factorial_mul_choose,
        show ∀ j : ℕ, Nat.stirlingSecond m j * (j.factorial * r.choose j) =
          j.factorial * Nat.stirlingSecond m j * r.choose j from fun j ↦ by ring]
      rcases le_total m n with hmn | hnm
      · refine sum_subset (f := fun j ↦ j.factorial * Nat.stirlingSecond m j * r.choose j)
          (range_mono (Nat.succ_le_succ hmn)) fun j _ hjm ↦ ?_
        have hmj : m < j := by simp only [mem_range, not_lt] at hjm; omega
        simp [Nat.stirlingSecond_eq_zero_of_lt hmj]
      · symm
        refine sum_subset (f := fun j ↦ j.factorial * Nat.stirlingSecond m j * r.choose j)
          (range_mono (Nat.succ_le_succ hnm)) fun j _ hjn ↦ ?_
        have hrj : r < j := by simp only [mem_range, not_lt] at hjn; omega
        simp [Nat.choose_eq_zero_of_lt hrj]
    have h2 :
        ∑ j ∈ range (n + 1), 2 ^ (n - j) * n.choose j * (j.factorial * Nat.stirlingSecond m j) =
          ∑ j ∈ range (n + 1), (n.choose j * (j.factorial * Nat.stirlingSecond m j)) *
            ∑ r ∈ range (n + 1), (n - j).choose (n - r) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hbinom : ∑ r ∈ range (n + 1), (n - j).choose (n - r) = 2 ^ (n - j) := by
        have hsplit : range (n + 1) = range j ∪ (range (n + 1) \ range j) :=
          (union_sdiff_of_subset (range_mono (Nat.le_succ_of_le hjn))).symm
        have hlow : ∀ r ∈ range j, (n - j).choose (n - r) = 0 := fun r hr ↦ by
          have hrj : r < j := mem_range.mp hr
          exact Nat.choose_eq_zero_of_lt (by omega)
        have hsub : ∑ r ∈ range (n + 1) \ range j, (n - j).choose (n - r) =
            ∑ s ∈ range (n - j + 1), (n - j).choose s := by
          refine sum_nbij' (fun r ↦ n - r) (fun s ↦ n - s) ?_ ?_ ?_ ?_ ?_
          · intro r hr
            simp only [mem_sdiff, mem_range] at hr ⊢
            omega
          · intro s hs
            simp only [mem_sdiff, mem_range] at hs ⊢
            omega
          · intro r hr
            simp only [mem_sdiff, mem_range] at hr
            omega
          · intro s hs
            rw [mem_range] at hs
            omega
          · intro r hr
            rfl
        rw [hsplit, sum_union disjoint_sdiff_self_right, sum_eq_zero hlow, zero_add, hsub]
        simpa [one_add_one_eq_two] using (add_pow (1 : ℕ) 1 (n - j)).symm
      rw [hbinom]
      ring
    rw [h2]
    have h3 :
        ∑ j ∈ range (n + 1), (n.choose j * (j.factorial * Nat.stirlingSecond m j)) *
            ∑ r ∈ range (n + 1), (n - j).choose (n - r) =
          ∑ r ∈ range (n + 1),
            ∑ j ∈ range (n + 1),
              (j.factorial * Nat.stirlingSecond m j) * (n.choose j * (n - j).choose (n - r)) := by
      simp_rw [Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ ↦ sum_congr rfl fun j _ ↦ by ring
    have h4 : ∀ r ∈ range (n + 1),
        ∑ j ∈ range (n + 1),
            (j.factorial * Nat.stirlingSecond m j) * (n.choose j * (n - j).choose (n - r)) =
          n.choose r * r ^ m := fun r hr ↦ by
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [hpow r hr, Finset.mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have hch : n.choose j * (n - j).choose (n - r) = n.choose r * r.choose j := by
        by_cases hjr : j ≤ r
        · have hsub : n - j - (r - j) = n - r := by omega
          rw [← hsub, Nat.choose_symm (by omega : r - j ≤ n - j)]
          exact (Nat.choose_mul hjr (n := n)).symm
        · have hrj : r < j := by omega
          by_cases hjn : j ≤ n
          · have hlt : n - j < n - r := by omega
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hrj, mul_zero, mul_zero]
          · have hnj : n < j := by omega
            rw [Nat.choose_eq_zero_of_lt hnj, zero_mul, Nat.choose_eq_zero_of_lt hrj, mul_zero]
      rw [hch]
      ring
    rw [h3, sum_congr rfl h4]
  rw [combinatorialSumB_def, hexp]

end Papers.arxiv_1701_02158
