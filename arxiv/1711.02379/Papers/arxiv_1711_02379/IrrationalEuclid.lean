module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Asmaryan, "On the Generation of
   Pythagorean Triples and Representation of Integers as a Difference of Two Squares",
   arXiv:1711.02379 (v1), https://arxiv.org/abs/1711.02379. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1711_02379.Primitive
public import Papers.arxiv_1711_02379.DiffSquares
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Inequalities and Real/Irrational Euclidean Parametrization of Pythagorean Triples

Formalization of the conclusion of Section 4 (relations between $N_p$, $N_r$, and $N_{tr}$, and
the real/irrational Euclidean parametrization covering all triples) of Emil Asmaryan, *On the
Generation of Pythagorean Triples and Representation of Integers as a Difference of Two Squares*
(`arXiv:1711.02379v1`).

## Main declarations

* `Papers.arxiv_1711_02379.card_diffSquaresOf_eq_card_primitive_of_squarefree`,
  `Papers.arxiv_1711_02379.card_diffSquaresOf_eq_card_primitive_of_factorization`,
  `Papers.arxiv_1711_02379.card_primitiveTriplesOfLeg_le_diffSquaresOf`,
  `Papers.arxiv_1711_02379.card_diffSquaresOf_le_triplesOfLeg`:
  equality $N_r = N_p = 2^{\omega(n) - 1}$ for squarefree odd $n > 1$, the general inequality
  chain $N_p \le N_r \le N_{tr}$ for odd $n > 1$, and sharpness witnesses ($n = 3, 9, 15, 45$).
* `Papers.arxiv_1711_02379.oddRealEuclidParams`,
  `Papers.arxiv_1711_02379.oddRealEuclidParams_eq_nat_of_isSquare`,
  `Papers.arxiv_1711_02379.oddRealEuclidParams_irrational_of_not_isSquare`,
  `Papers.arxiv_1711_02379.odd_triple_exists_int_euclid_iff`,
  `Papers.arxiv_1711_02379.odd_all_triples_from_real_euclid`,
  `Papers.arxiv_1711_02379.card_odd_nonSquare_divisors`:
  real/irrational Euclidean parameters for odd $n > 1$, the integer-vs-irrational dichotomy,
  nonprimitivity of non-square-divisor triples, and the $N_{tr} - N_r$ count.
* `Papers.arxiv_1711_02379.evenRealEuclidParams`,
  `Papers.arxiv_1711_02379.evenRealEuclidParams_eq_int_of_isSquare`,
  `Papers.arxiv_1711_02379.evenRealEuclidParams_irrational_of_not_isSquare`,
  `Papers.arxiv_1711_02379.even_triple_mem_int_euclid_iff`,
  `Papers.arxiv_1711_02379.even_all_triples_from_real_euclid`,
  `Papers.arxiv_1711_02379.card_even_nonSquare_divisors`,
  `Papers.arxiv_1711_02379.card_even_nonSquare_divisors_120`:
  real/irrational Euclidean parameters for even $n > 2$, integer-vs-irrational dichotomy, and
  the $n = 120$ example ($16 = 22 - 6$ irrational pairs).

## Source correspondence

* `Emil_Asmaryan.tex`: Section 4 conclusion (squarefree equality
  $N_r = N_p$, general inequalities $N_p \le N_r \le N_{tr}$, odd and even real/irrational
  Euclidean parametrizations, and the $n = 120$ example).
-/

public section

namespace Papers.arxiv_1711_02379

open scoped ArithmeticFunction.omega

/-! ### Private Helpers -/

private lemma dvd_of_sq_dvd_sq_nat {a b : ℕ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  by_cases ha : a = 0; · subst ha; simpa using h
  by_cases hb : b = 0; · subst hb; simp
  rw [← Nat.factorization_le_iff_dvd ha hb]; intro p
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)).mpr h p
  simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle; omega

private lemma sqrt_sq_of_isSquare_nat {d : ℕ} (h : IsSquare d) : Nat.sqrt d ^ 2 = d := by
  obtain ⟨r, rfl⟩ := h.exists_sq; rw [Nat.sqrt_eq']

private lemma real_sqrt_nat_eq_of_isSquare {d : ℕ} (h : IsSquare d) :
    Real.sqrt (d : ℝ) = (Nat.sqrt d : ℝ) := by
  rw [show (d : ℝ) = ((Nat.sqrt d : ℕ) : ℝ) ^ 2 by
    exact_mod_cast (sqrt_sq_of_isSquare_nat h).symm, Real.sqrt_sq (Nat.cast_nonneg _)]

private lemma real_sqrt_nat_pow_four (d : ℕ) : Real.sqrt (d : ℝ) ^ 4 = (d : ℝ) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d)]

private lemma toNat_sq_of_nonneg {a : ℤ} (ha : 0 ≤ a) : (a ^ 2).toNat = a.toNat ^ 2 := by
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg (sq_nonneg a), Nat.cast_pow, Int.toNat_of_nonneg ha]

private lemma card_eq_filter_of_equiv {α : Type*} {s : Finset α}
    {U : Finset ℕ} {p : ℕ → Prop} [DecidablePred p] (e : {d : ℕ // d ∈ U ∧ p d} ≃ s) :
    s.card = (U.filter p).card :=
  Finset.card_bij (fun x hx ↦ (e.symm ⟨x, hx⟩).1)
    (fun x hx ↦ Finset.mem_filter.mpr (e.symm ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
    (fun d hd ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hd
      ⟨(e ⟨d, h1, h2⟩).1, (e ⟨d, h1, h2⟩).2, congrArg Subtype.val (e.left_inv ⟨d, h1, h2⟩)⟩)

private lemma card_filter_lt_not_isSquare {U : Finset ℕ} {b c₁ c₂ : ℕ}
    (hc₁ : c₁ = (U.filter fun d ↦ d < b ∧ IsSquare d).card)
    (hc₂ : c₂ = (U.filter (· < b)).card) :
    (U.filter fun d ↦ d < b ∧ ¬ IsSquare d).card = c₂ - c₁ := by
  set S := U.filter (· < b)
  have h1 : U.filter (fun d ↦ d < b ∧ IsSquare d) = S.filter IsSquare := by
    ext d; simp [S, and_assoc]
  have h2 : U.filter (fun d ↦ d < b ∧ ¬ IsSquare d) = S.filter fun d ↦ ¬ IsSquare d := by
    ext d; simp [S, and_assoc]
  have hdisj : Disjoint (S.filter IsSquare) (S.filter fun d ↦ ¬ IsSquare d) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : S.filter IsSquare ∪ S.filter (fun d ↦ ¬ IsSquare d) = S := by
    ext d; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hsum : (S.filter IsSquare).card + (S.filter fun d ↦ ¬ IsSquare d).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [← h1, ← h2, ← hc₁, ← hc₂] at hsum; omega

private lemma triple_eq_of_cast_real {t u : ℤ × ℤ × ℤ}
    (h : ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2 : ℝ)) = ((u.1 : ℝ), (u.2.1 : ℝ), (u.2.2 : ℝ))) :
    t = u :=
  Prod.ext (Int.cast_injective (α := ℝ) (congrArg Prod.fst h))
    (Prod.ext (Int.cast_injective (α := ℝ) (congrArg (fun x ↦ x.2.1) h))
      (Int.cast_injective (α := ℝ) (congrArg (fun x ↦ x.2.2) h)))

/-! ### Section 1: Inequalities `N_p ≤ N_r ≤ N_tr` and Squarefree Equality (Odd `n > 1`) -/

/-- Every unitary divisor of `m ^ 2` (`m ≠ 0`) is a perfect square. -/
theorem isSquare_of_mem_unitaryDivisors_sq {m d : ℕ} (hm : m ≠ 0)
    (hd : d ∈ unitaryDivisors (m ^ 2)) : IsSquare d := by
  obtain ⟨S, _, rfl⟩ := (mem_unitaryDivisors_sq_iff hm).mp hd
  refine ⟨∏ p ∈ S, p ^ m.factorization p, ?_⟩
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [← pow_add, two_mul]

private lemma squarefree_of_factorization_eq_one {n : ℕ} (hn : n ≠ 0)
    (hs : ∀ p ∈ n.primeFactors, n.factorization p = 1) : Squarefree n := by
  rw [Nat.squarefree_iff_factorization_le_one hn]
  intro p; by_cases hp : p ∈ n.primeFactors
  · exact (hs p hp).le
  · rw [Finsupp.notMem_support_iff.mp hp]; exact zero_le_one

private lemma factorization_eq_one_of_mem_primeFactors_of_squarefree {n p : ℕ}
    (hsqf : Squarefree n) (hp : p ∈ n.primeFactors) : n.factorization p = 1 :=
  Nat.factorization_eq_one_of_squarefree hsqf (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)

private lemma not_isSquare_of_squarefree {n : ℕ} (hn : 1 < n) (hsqf : Squarefree n) :
    ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  have hunit : IsUnit r := hsqf r ⟨1, by rw [hr, mul_one]⟩
  rw [Nat.isUnit_iff] at hunit; rw [hunit, mul_one] at hr; omega

/-- For odd `n > 1` with all prime exponents equal to `1`, `(diffSquaresOf n).card = 2^(ω n - 1)`.
-/
theorem card_diffSquaresOf_of_odd_factorization_eq_one {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hs : ∀ p ∈ n.primeFactors, n.factorization p = 1) :
    (diffSquaresOf n).card = 2 ^ (ω n - 1) := by
  have hnsq := not_isSquare_of_squarefree hn (squarefree_of_factorization_eq_one (by omega) hs)
  rw [card_diffSquaresOf_of_odd_not_isSquare hn hodd hnsq]
  have hprod : (∏ p ∈ n.primeFactors, (n.factorization p + 1)) = 2 ^ ω n := by
    calc ∏ p ∈ n.primeFactors, (n.factorization p + 1)
        = ∏ _p ∈ n.primeFactors, 2 := Finset.prod_congr rfl fun p hp ↦ by rw [hs p hp]
      _ = 2 ^ n.primeFactors.card := Finset.prod_const 2
      _ = 2 ^ ω n := by rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  have hω : 0 < ω n := ArithmeticFunction.cardDistinctFactors_pos.mpr hn
  conv_lhs => rw [hprod, show ω n = (ω n - 1) + 1 by omega, pow_succ,
    Nat.mul_div_cancel _ (by decide)]

/-- For odd `n > 1` with all prime exponents equal to `1`, `N_r = N_p`. -/
theorem card_diffSquaresOf_eq_card_primitive_of_factorization {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hs : ∀ p ∈ n.primeFactors, n.factorization p = 1) :
    (diffSquaresOf n).card = (primitiveTriplesOfLeg n).card := by
  rw [card_diffSquaresOf_of_odd_factorization_eq_one hn hodd hs,
    card_primitiveTriplesOfLeg_of_odd hn hodd]

/-- For squarefree odd `n > 1`, `(diffSquaresOf n).card = 2 ^ (ω n - 1)`. -/
theorem card_diffSquaresOf_of_odd_squarefree {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hsqf : Squarefree n) : (diffSquaresOf n).card = 2 ^ (ω n - 1) :=
  card_diffSquaresOf_of_odd_factorization_eq_one hn hodd fun _ hp ↦
    factorization_eq_one_of_mem_primeFactors_of_squarefree hsqf hp

/-- For squarefree odd `n > 1`, `(diffSquaresOf n).card = (primitiveTriplesOfLeg n).card`. -/
theorem card_diffSquaresOf_eq_card_primitive_of_squarefree {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hsqf : Squarefree n) : (diffSquaresOf n).card = (primitiveTriplesOfLeg n).card := by
  rw [card_diffSquaresOf_of_odd_squarefree hn hodd hsqf, card_primitiveTriplesOfLeg_of_odd hn hodd]

/-- For every odd `n > 1`, `(primitiveTriplesOfLeg n).card ≤ (diffSquaresOf n).card`. -/
theorem card_primitiveTriplesOfLeg_le_diffSquaresOf {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    (primitiveTriplesOfLeg n).card ≤ (diffSquaresOf n).card := by
  rw [card_primitiveTriplesOfLeg_of_odd hn hodd, ← card_unitaryDivisors_sq_filter_lt hn,
    card_eq_filter_of_equiv (oddDiffSquaresEquiv hn hodd)]
  refine Finset.card_le_card fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd ⊢
  exact ⟨mem_divisors_of_mem_unitaryDivisors hd.1, hd.2,
    isSquare_of_mem_unitaryDivisors_sq (by omega) hd.1⟩

/-- For every odd `n > 1`, `(diffSquaresOf n).card ≤ (triplesOfLeg n).card`. -/
theorem card_diffSquaresOf_le_triplesOfLeg {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    (diffSquaresOf n).card ≤ (triplesOfLeg n).card := by
  rw [card_eq_filter_of_equiv (oddDiffSquaresEquiv hn hodd),
    card_eq_filter_of_equiv (oddDivisorTripleEquiv hn hodd)]
  exact Finset.card_le_card fun d hd ↦ by
    rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩

/-- Sharpness witness `n = 3`: `N_p = N_r = N_tr = 1`. -/
theorem card_counts_3 :
    (primitiveTriplesOfLeg 3).card = 1 ∧ (diffSquaresOf 3).card = 1 ∧
      (triplesOfLeg 3).card = 1 := by
  rw [primitiveTriplesOfLeg_def, triplesOfLeg_def, diffSquaresOf_def]
  decide

/-- Sharpness witness `n = 9`: `N_p = N_r = 1 < 2 = N_tr`. -/
theorem card_counts_9 :
    (primitiveTriplesOfLeg 9).card = 1 ∧ (diffSquaresOf 9).card = 1 ∧
      (triplesOfLeg 9).card = 2 := by
  have hpf9 : (9 : ℕ).primeFactors = {3} := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_pow 3 two_ne_zero,
      Nat.prime_three.primeFactors]
  have hfac9 : (9 : ℕ).factorization 3 = 2 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.factorization_pow_self Nat.prime_three]
  exact ⟨by rw [card_primitiveTriplesOfLeg_of_odd (by decide) (by decide),
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hpf9]; decide,
    by rw [card_diffSquaresOf_of_odd_isSquare (by decide) (by decide) ⟨3, by norm_num⟩,
      hpf9, Finset.prod_singleton, hfac9],
    by rw [card_triplesOfLeg_of_odd_factorization (by decide) (by decide),
      hpf9, Finset.prod_singleton, hfac9]⟩

/-- Sharpness witness `n = 15`: squarefree `15 = 3 * 5` with `N_p = N_r = 2 < 4 = N_tr`. -/
theorem card_counts_15 :
    (primitiveTriplesOfLeg 15).card = 2 ∧ (diffSquaresOf 15).card = 2 ∧
      (triplesOfLeg 15).card = 4 := by
  have hpf15 : (15 : ℕ).primeFactors = {3, 5} := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.primeFactors_mul three_ne_zero (by decide),
      Nat.prime_three.primeFactors, (by decide : Nat.Prime 5).primeFactors]; decide
  have hfac15 : (15 : ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 5 1 := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul three_ne_zero (by decide),
      Nat.prime_three.factorization, (by decide : Nat.Prime 5).factorization]
  have hsqf15 : Squarefree 15 := squarefree_of_factorization_eq_one (by decide) fun p hp ↦ by
    rw [hpf15, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [hfac15]; rcases hp with rfl | rfl <;> simp
  have h1 : (primitiveTriplesOfLeg 15).card = 2 := by
    rw [card_primitiveTriplesOfLeg_of_odd (by decide) (by decide),
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hpf15]; decide
  exact ⟨h1, by rw [card_diffSquaresOf_eq_card_primitive_of_squarefree
      (by decide) (by decide) hsqf15, h1],
    by rw [card_triplesOfLeg_of_odd_factorization (by decide) (by decide), hpf15, hfac15,
      Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)]; simp⟩

/-- Sharpness witness `n = 45 = 3 ^ 2 * 5`: `N_p = 2 < 3 = N_r < 7 = N_tr`. -/
theorem card_counts_45 :
    (primitiveTriplesOfLeg 45).card = 2 ∧ (diffSquaresOf 45).card = 3 ∧
      (triplesOfLeg 45).card = 7 := by
  have hpf45 : (45 : ℕ).primeFactors = {3, 5} := by
    rw [show (45 : ℕ) = 3 ^ 2 * 5 by norm_num, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow 3 two_ne_zero, Nat.prime_three.primeFactors,
      (by decide : Nat.Prime 5).primeFactors]; decide
  have hfac45 : (45 : ℕ).factorization = Finsupp.single 3 2 + Finsupp.single 5 1 := by
    rw [show (45 : ℕ) = 3 ^ 2 * 5 by norm_num, Nat.factorization_mul (by decide) (by decide),
      Nat.prime_three.factorization_pow, (by decide : Nat.Prime 5).factorization]
  have hnsq45 : ¬ IsSquare 45 := fun ⟨r, hr⟩ ↦ by
    have : 6 < r := by nlinarith
    have : r < 7 := by nlinarith
    omega
  exact ⟨by rw [card_primitiveTriplesOfLeg_of_odd (by decide) (by decide),
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hpf45]; decide,
    by rw [card_diffSquaresOf_of_odd_not_isSquare (by decide) (by decide) hnsq45, hpf45, hfac45,
      Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)]; simp,
    by rw [card_triplesOfLeg_of_odd_factorization (by decide) (by decide), hpf45, hfac45,
      Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)]; simp⟩

/-! ### Section 2: Real and Irrational Euclidean Parametrization for Odd `n > 1` -/

/-- Real Euclidean parameters `(((n : ℝ) + d) / (2 * √d), ((n : ℝ) - d) / (2 * √d))` for odd leg
`n` and divisor `d`. -/
noncomputable def oddRealEuclidParams (n d : ℕ) : ℝ × ℝ :=
  (((n : ℝ) + d) / (2 * Real.sqrt d), ((n : ℝ) - d) / (2 * Real.sqrt d))

/-- Defining formula for `oddRealEuclidParams`. -/
theorem oddRealEuclidParams_def (n d : ℕ) :
    oddRealEuclidParams n d =
      (((n : ℝ) + d) / (2 * Real.sqrt d), ((n : ℝ) - d) / (2 * Real.sqrt d)) := by rfl

/-- Order `0 < l < k` for `oddRealEuclidParams n d` when `0 < d < n`. -/
theorem oddRealEuclidParams_lt {n d : ℕ} (hd : 0 < d) (hdn : d < n) :
    0 < (oddRealEuclidParams n d).2 ∧
      (oddRealEuclidParams n d).2 < (oddRealEuclidParams n d).1 := by
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hden : 0 < 2 * Real.sqrt d := mul_pos two_pos (Real.sqrt_pos.mpr hd_r)
  have hdn_r : (d : ℝ) < n := Nat.cast_lt.mpr hdn
  rw [oddRealEuclidParams_def]
  exact ⟨div_pos (sub_pos.mpr hdn_r) hden, div_lt_div_of_pos_right (by linarith) hden⟩

/-- Identity `k ^ 2 - l ^ 2 = n` for `oddRealEuclidParams n d` (`0 < d`). -/
theorem oddRealEuclidParams_sq_sub {n d : ℕ} (hd : 0 < d) :
    (oddRealEuclidParams n d).1 ^ 2 - (oddRealEuclidParams n d).2 ^ 2 = (n : ℝ) :=
  odd_diffSquares_real_identity (Nat.cast_pos.mpr hd)

/-- Identity `2 * k * l = (oddTripleOfDivisor n d).2.1` in `ℝ`. -/
theorem oddRealEuclidParams_two_mul {n d : ℕ} (hodd : Odd n) (hd : d ∈ (n ^ 2).divisors)
    (hdn : d < n) :
    2 * (oddRealEuclidParams n d).1 * (oddRealEuclidParams n d).2 =
      ((oddTripleOfDivisor n d).2.1 : ℝ) := by
  have hd_pos := Nat.pos_of_mem_divisors hd
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [← Rat.cast_intCast, (oddTripleOfDivisor_rat hodd hd hdn).1, oddRealEuclidParams_def]
  push_cast; field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Identity `k ^ 2 + l ^ 2 = (oddTripleOfDivisor n d).2.2` in `ℝ`. -/
theorem oddRealEuclidParams_sq_add {n d : ℕ} (hodd : Odd n) (hd : d ∈ (n ^ 2).divisors)
    (hdn : d < n) :
    (oddRealEuclidParams n d).1 ^ 2 + (oddRealEuclidParams n d).2 ^ 2 =
      ((oddTripleOfDivisor n d).2.2 : ℝ) := by
  have hd_pos := Nat.pos_of_mem_divisors hd
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [← Rat.cast_intCast, (oddTripleOfDivisor_rat hodd hd hdn).2, oddRealEuclidParams_def]
  push_cast; field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Pythagorean identity `(2 * k * l) ^ 2 + (k ^ 2 - l ^ 2) ^ 2 = (k ^ 2 + l ^ 2) ^ 2`. -/
theorem oddRealEuclidParams_pythagorean (n d : ℕ) :
    (2 * (oddRealEuclidParams n d).1 * (oddRealEuclidParams n d).2) ^ 2 +
        ((oddRealEuclidParams n d).1 ^ 2 - (oddRealEuclidParams n d).2 ^ 2) ^ 2 =
      ((oddRealEuclidParams n d).1 ^ 2 + (oddRealEuclidParams n d).2 ^ 2) ^ 2 :=
  euclid_sq_identity _ _

/-- Triple equality `(k ^ 2 - l ^ 2, 2 * k * l, k ^ 2 + l ^ 2) = oddTripleOfDivisor n d` in
`ℝ × ℝ × ℝ`. -/
theorem oddRealEuclidParams_triple_eq {n d : ℕ} (hodd : Odd n) (hd : d ∈ (n ^ 2).divisors)
    (hdn : d < n) :
    ((oddRealEuclidParams n d).1 ^ 2 - (oddRealEuclidParams n d).2 ^ 2,
      2 * (oddRealEuclidParams n d).1 * (oddRealEuclidParams n d).2,
      (oddRealEuclidParams n d).1 ^ 2 + (oddRealEuclidParams n d).2 ^ 2) =
      (((oddTripleOfDivisor n d).1 : ℝ), ((oddTripleOfDivisor n d).2.1 : ℝ),
        ((oddTripleOfDivisor n d).2.2 : ℝ)) := by
  have h1 : (oddTripleOfDivisor n d).1 = (n : ℤ) := by rw [oddTripleOfDivisor_def]
  refine Prod.ext ?_ (Prod.ext (oddRealEuclidParams_two_mul hodd hd hdn)
    (oddRealEuclidParams_sq_add hodd hd hdn))
  rw [oddRealEuclidParams_sq_sub (Nat.pos_of_mem_divisors hd), h1, Int.cast_natCast]

/-- For a square divisor `d < n` of `n ^ 2` (odd `n > 1`), `oddRealEuclidParams n d` equals an
integer pair `(k₀, l₀) ∈ diffSquaresOf n`. -/
theorem oddRealEuclidParams_eq_nat_of_isSquare {n d : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hd : d ∈ (n ^ 2).divisors) (hdn : d < n) (hsq : IsSquare d) :
    ∃ k₀ l₀ : ℕ, (k₀, l₀) ∈ diffSquaresOf n ∧
      (oddRealEuclidParams n d).1 = (k₀ : ℝ) ∧ (oddRealEuclidParams n d).2 = (l₀ : ℝ) := by
  have hmem := (oddDiffSquaresEquiv hn hodd ⟨d, hd, hdn, hsq⟩).2
  rw [oddDiffSquaresEquiv_apply] at hmem
  have hreal := odd_diffSquares_real_formulas hn hodd hd hdn hsq
  exact ⟨(n + d) / (2 * Nat.sqrt d), (n - d) / (2 * Nat.sqrt d), hmem, hreal.1.symm, hreal.2.symm⟩

/-- When `d < n` is not a square, both coordinates of `oddRealEuclidParams n d` are irrational. -/
theorem oddRealEuclidParams_irrational_of_not_isSquare {n d : ℕ} (hdn : d < n)
    (hnsq : ¬ IsSquare d) :
    Irrational (oddRealEuclidParams n d).1 ∧ Irrational (oddRealEuclidParams n d).2 := by
  have hsqrt : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr hnsq
  have h1 : (oddRealEuclidParams n d).1 = (((((n : ℚ) + d) / 2 : ℚ) : ℝ) / Real.sqrt d) := by
    rw [oddRealEuclidParams_def]; push_cast; ring
  have h2 : (oddRealEuclidParams n d).2 = (((((n : ℚ) - d) / 2 : ℚ) : ℝ) / Real.sqrt d) := by
    rw [oddRealEuclidParams_def]; push_cast; ring
  have hlt : (d : ℚ) < n := Nat.cast_lt.mpr hdn
  rw [h1, h2, irrational_ratCast_div_iff, irrational_ratCast_div_iff]
  exact ⟨⟨by linarith [show (0 : ℚ) ≤ d from Nat.cast_nonneg d], hsqrt⟩, ⟨by linarith, hsqrt⟩⟩

/-- Irrationality characterization of `oddRealEuclidParams n d` for `d < n`. -/
theorem oddRealEuclidParams_irrational_iff {n d : ℕ} (hdn : d < n) :
    Irrational (oddRealEuclidParams n d).1 ∧ Irrational (oddRealEuclidParams n d).2 ↔
      ¬ IsSquare d := by
  refine ⟨fun ⟨hk, _⟩ hsq ↦ ?_, oddRealEuclidParams_irrational_of_not_isSquare hdn⟩
  have hrat : (oddRealEuclidParams n d).1 = ((((n : ℚ) + d) / (2 * Nat.sqrt d) : ℚ) : ℝ) := by
    rw [oddRealEuclidParams_def, real_sqrt_nat_eq_of_isSquare hsq]; push_cast; ring
  exact hk.ne_rat _ hrat

/-- For odd `n > 1`, `t ∈ triplesOfLeg n` comes from integer Euclid parameters `0 < l < k`
iff its divisor `d < n` of `n ^ 2` is a square. -/
theorem odd_triple_exists_int_euclid_iff {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ triplesOfLeg n) :
    (∃ k l : ℤ, 0 < l ∧ l < k ∧ t = (k ^ 2 - l ^ 2, 2 * k * l, k ^ 2 + l ^ 2)) ↔
      IsSquare ((oddDivisorTripleEquiv hn hodd).symm ⟨t, ht⟩).1 := by
  constructor
  · rintro ⟨k, l, hl, hlk, rfl⟩
    have heq : k ^ 2 + l ^ 2 - 2 * k * l = (k - l) ^ 2 := by ring
    rw [oddDivisorTripleEquiv_symm_apply_val]; dsimp only; rw [heq]
    exact ⟨(k - l).toNat, by rw [toNat_sq_of_nonneg (by omega), sq]⟩
  · intro hsq
    set d := (oddDivisorTripleEquiv hn hodd).symm ⟨t, ht⟩
    obtain ⟨k₀, l₀, hmem, hk_eq, hl_eq⟩ :=
      oddRealEuclidParams_eq_nat_of_isSquare hn hodd d.2.1 d.2.2 hsq
    obtain ⟨hlt, hl_pos, _⟩ := (mem_diffSquaresOf_nat (by omega)).mp hmem; dsimp only at hlt hl_pos
    have ht_eq : t = oddTripleOfDivisor n d.1 := by
      rw [← oddDivisorTripleEquiv_apply hn hodd d]
      exact (congrArg Subtype.val ((oddDivisorTripleEquiv hn hodd).apply_symm_apply ⟨t, ht⟩)).symm
    have htri := oddRealEuclidParams_triple_eq hodd d.2.1 d.2.2
    rw [hk_eq, hl_eq, ← ht_eq] at htri
    exact ⟨k₀, l₀, Int.natCast_pos.mpr hl_pos, by exact_mod_cast hlt,
      triple_eq_of_cast_real (u := ((k₀ : ℤ) ^ 2 - l₀ ^ 2, 2 * (k₀ : ℤ) * l₀,
        (k₀ : ℤ) ^ 2 + l₀ ^ 2)) (by simpa using htri.symm)⟩

/-- Any triple `t ∈ triplesOfLeg n` (odd `n > 1`) whose divisor `d < n` is not a square is
nonprimitive. -/
theorem odd_notMem_primitive_of_not_isSquare {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ triplesOfLeg n)
    (hnsq : ¬ IsSquare ((oddDivisorTripleEquiv hn hodd).symm ⟨t, ht⟩).1) :
    t ∉ primitiveTriplesOfLeg n := by
  intro hprim; set d := (oddDivisorTripleEquiv hn hodd).symm ⟨t, ht⟩
  have ht_eq : t = oddTripleOfDivisor n d.1 := by
    rw [← oddDivisorTripleEquiv_apply hn hodd d]
    exact (congrArg Subtype.val ((oddDivisorTripleEquiv hn hodd).apply_symm_apply ⟨t, ht⟩)).symm
  exact hnsq (isSquare_of_mem_unitaryDivisors_sq (by omega)
    ((oddTripleOfDivisor_mem_primitiveTriplesOfLeg_iff hn hodd d.2.1 d.2.2).mp (ht_eq ▸ hprim)))

/-- Every triple `t ∈ triplesOfLeg n` (odd `n > 1`) is obtained in `ℝ` from Euclid's formula via
`oddRealEuclidParams n d` for a unique divisor `d < n` of `n ^ 2`. -/
theorem odd_all_triples_from_real_euclid {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ triplesOfLeg n) :
    ∃! d : ℕ, d ∈ (n ^ 2).divisors ∧ d < n ∧
      ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2 : ℝ)) =
        ((oddRealEuclidParams n d).1 ^ 2 - (oddRealEuclidParams n d).2 ^ 2,
          2 * (oddRealEuclidParams n d).1 * (oddRealEuclidParams n d).2,
          (oddRealEuclidParams n d).1 ^ 2 + (oddRealEuclidParams n d).2 ^ 2) := by
  let e := oddDivisorTripleEquiv hn hodd; let d0 := e.symm ⟨t, ht⟩
  have ht_eq : t = oddTripleOfDivisor n d0.1 := by
    rw [← oddDivisorTripleEquiv_apply hn hodd d0]
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)).symm
  refine ⟨d0.1, ⟨d0.2.1, d0.2.2, by rw [oddRealEuclidParams_triple_eq hodd d0.2.1 d0.2.2,
    ← ht_eq]⟩, fun d ⟨hd1, hd2, hd_eq⟩ ↦ ?_⟩
  rw [oddRealEuclidParams_triple_eq hodd hd1 hd2] at hd_eq
  have hsub : (⟨d, hd1, hd2⟩ : {d : ℕ // d ∈ (n ^ 2).divisors ∧ d < n}) = d0 := by
    apply e.injective; apply Subtype.ext
    dsimp only [e]
    rw [oddDivisorTripleEquiv_apply, oddDivisorTripleEquiv_apply]
    exact (triple_eq_of_cast_real hd_eq).symm.trans ht_eq
  exact congrArg Subtype.val hsub

/-- For odd `n > 1`, the number of non-square divisors of `n ^ 2` below `n` equals `N_tr - N_r`. -/
theorem card_odd_nonSquare_divisors {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    ((n ^ 2).divisors.filter fun d ↦ d < n ∧ ¬ IsSquare d).card =
      (triplesOfLeg n).card - (diffSquaresOf n).card :=
  card_filter_lt_not_isSquare (card_eq_filter_of_equiv (oddDiffSquaresEquiv hn hodd))
    (card_eq_filter_of_equiv (oddDivisorTripleEquiv hn hodd))

/-! ### Section 3: Real and Irrational Euclidean Parametrization for Even `n > 2` -/

/-- Real Euclidean parameters `((n : ℝ) / (2 * √d), √d)` for even leg `n` and divisor `d`. -/
noncomputable def evenRealEuclidParams (n d : ℕ) : ℝ × ℝ :=
  ((n : ℝ) / (2 * Real.sqrt d), Real.sqrt d)

/-- Defining formula for `evenRealEuclidParams`. -/
theorem evenRealEuclidParams_def (n d : ℕ) :
    evenRealEuclidParams n d = ((n : ℝ) / (2 * Real.sqrt d), Real.sqrt d) := by rfl

/-- Order `0 < l < k` for `evenRealEuclidParams n d` when `Even n`, `0 < d`, and `d < n / 2`. -/
theorem evenRealEuclidParams_lt {n d : ℕ} (heven : Even n) (hd : 0 < d) (hdn : d < n / 2) :
    0 < (evenRealEuclidParams n d).2 ∧
      (evenRealEuclidParams n d).2 < (evenRealEuclidParams n d).1 := by
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2d_r : 2 * (d : ℝ) < n := by exact_mod_cast (by obtain ⟨m, rfl⟩ := heven; omega : 2 * d < n)
  rw [evenRealEuclidParams_def]
  refine ⟨Real.sqrt_pos.mpr hd_r, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  calc Real.sqrt d * (2 * Real.sqrt d) = 2 * (Real.sqrt d) ^ 2 := by ring
    _ = 2 * d := by rw [Real.sq_sqrt hd_r.le]
    _ < n := h2d_r

/-- Identity `2 * k * l = n` for `evenRealEuclidParams n d` (`0 < d`). -/
theorem evenRealEuclidParams_two_mul {n d : ℕ} (hd : 0 < d) :
    2 * (evenRealEuclidParams n d).1 * (evenRealEuclidParams n d).2 = (n : ℝ) := by
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  rw [evenRealEuclidParams_def]; field_simp

/-- Identity `k ^ 2 - l ^ 2 = (evenTripleOfDivisor n d).2.1` in `ℝ`. -/
theorem evenRealEuclidParams_sq_sub {n d : ℕ} (heven : Even n)
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hdn : d < n / 2) :
    (evenRealEuclidParams n d).1 ^ 2 - (evenRealEuclidParams n d).2 ^ 2 =
      ((evenTripleOfDivisor n d).2.1 : ℝ) := by
  have hd_pos := Nat.pos_of_mem_divisors hd
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [← Rat.cast_intCast, (evenTripleOfDivisor_rat heven hd hdn).1, evenRealEuclidParams_def]
  push_cast; field_simp; rw [real_sqrt_nat_pow_four, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Identity `k ^ 2 + l ^ 2 = (evenTripleOfDivisor n d).2.2` in `ℝ`. -/
theorem evenRealEuclidParams_sq_add {n d : ℕ} (heven : Even n)
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hdn : d < n / 2) :
    (evenRealEuclidParams n d).1 ^ 2 + (evenRealEuclidParams n d).2 ^ 2 =
      ((evenTripleOfDivisor n d).2.2 : ℝ) := by
  have hd_pos := Nat.pos_of_mem_divisors hd
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [← Rat.cast_intCast, (evenTripleOfDivisor_rat heven hd hdn).2, evenRealEuclidParams_def]
  push_cast; field_simp; rw [real_sqrt_nat_pow_four, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Pythagorean identity `(2 * k * l) ^ 2 + (k ^ 2 - l ^ 2) ^ 2 = (k ^ 2 + l ^ 2) ^ 2`. -/
theorem evenRealEuclidParams_pythagorean (n d : ℕ) :
    (2 * (evenRealEuclidParams n d).1 * (evenRealEuclidParams n d).2) ^ 2 +
        ((evenRealEuclidParams n d).1 ^ 2 - (evenRealEuclidParams n d).2 ^ 2) ^ 2 =
      ((evenRealEuclidParams n d).1 ^ 2 + (evenRealEuclidParams n d).2 ^ 2) ^ 2 :=
  euclid_sq_identity _ _

/-- Triple equality `(2 * k * l, k ^ 2 - l ^ 2, k ^ 2 + l ^ 2) = evenTripleOfDivisor n d` in
`ℝ × ℝ × ℝ`. -/
theorem evenRealEuclidParams_triple_eq {n d : ℕ} (heven : Even n)
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hdn : d < n / 2) :
    (2 * (evenRealEuclidParams n d).1 * (evenRealEuclidParams n d).2,
      (evenRealEuclidParams n d).1 ^ 2 - (evenRealEuclidParams n d).2 ^ 2,
      (evenRealEuclidParams n d).1 ^ 2 + (evenRealEuclidParams n d).2 ^ 2) =
      (((evenTripleOfDivisor n d).1 : ℝ), ((evenTripleOfDivisor n d).2.1 : ℝ),
        ((evenTripleOfDivisor n d).2.2 : ℝ)) := by
  have h1 : (evenTripleOfDivisor n d).1 = (n : ℤ) := by rw [evenTripleOfDivisor_def]
  refine Prod.ext ?_ (Prod.ext (evenRealEuclidParams_sq_sub heven hd hdn)
    (evenRealEuclidParams_sq_add heven hd hdn))
  rw [evenRealEuclidParams_two_mul (Nat.pos_of_mem_divisors hd), h1, Int.cast_natCast]

private lemma mem_euclidPairsOfLeg_of_isSquare {n d : ℕ} (heven : Even n)
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hdn : d < n / 2) (hsq : IsSquare d) :
    let m := Nat.sqrt d
    0 < m ∧ m ^ 2 = d ∧ m * ((n / 2) / m) = n / 2 ∧
      2 * ((n / 2) / m) * m = n ∧ (((n / 2) / m : ℤ), (m : ℤ)) ∈ euclidPairsOfLeg n := by
  set m := Nat.sqrt d
  have hm_sq : m ^ 2 = d := sqrt_sq_of_isSquare_nat hsq
  have hd_pos := Nat.pos_of_mem_divisors hd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, sq, zero_mul] at hm_sq; omega
  have hm_dvd : m ∣ n / 2 := dvd_of_sq_dvd_sq_nat (hm_sq ▸ Nat.dvd_of_mem_divisors hd)
  set k_nat := (n / 2) / m; have hmk : m * k_nat = n / 2 := Nat.mul_div_cancel' hm_dvd
  have hm_lt_k : m < k_nat := by nlinarith [hm_sq, hmk]
  have hn_eq : 2 * k_nat * m = n := by
    have h2 : 2 * (n / 2) = n := by obtain ⟨r, rfl⟩ := heven; omega
    linarith [hmk, h2]
  have hmem : ((k_nat : ℤ), (m : ℤ)) ∈ euclidPairsOfLeg n := by
    rw [mem_euclidPairsOfLeg]; dsimp only
    exact ⟨Int.natCast_pos.mpr hm_pos, by exact_mod_cast hm_lt_k, by exact_mod_cast hn_eq⟩
  exact ⟨hm_pos, hm_sq, hmk, hn_eq, hmem⟩

/-- When `d < n / 2` is a square divisor of `(n / 2) ^ 2`, `evenRealEuclidParams n d` equals an
integer Euclid pair `(k₀, l₀) ∈ euclidPairsOfLeg n`. -/
theorem evenRealEuclidParams_eq_int_of_isSquare {n d : ℕ} (heven : Even n)
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hdn : d < n / 2) (hsq : IsSquare d) :
    ∃ k₀ l₀ : ℤ, (k₀, l₀) ∈ euclidPairsOfLeg n ∧
      (evenRealEuclidParams n d).1 = (k₀ : ℝ) ∧ (evenRealEuclidParams n d).2 = (l₀ : ℝ) := by
  obtain ⟨hm_pos, hm_sq, _, hn_eq, hmem⟩ := mem_euclidPairsOfLeg_of_isSquare heven hd hdn hsq
  set m := Nat.sqrt d; set k_nat := (n / 2) / m
  have hsqrt_r : Real.sqrt (d : ℝ) = (m : ℝ) := real_sqrt_nat_eq_of_isSquare hsq
  refine ⟨k_nat, m, hmem, ?_, ?_⟩
  · rw [evenRealEuclidParams_def, hsqrt_r]; dsimp only
    rw [div_eq_iff (by positivity)]; push_cast
    exact_mod_cast (by linarith [hn_eq] : n = k_nat * (2 * m))
  · rw [evenRealEuclidParams_def, hsqrt_r]; simp

/-- When `n > 0` and `¬ IsSquare d`, both coordinates of `evenRealEuclidParams n d` are
irrational. -/
theorem evenRealEuclidParams_irrational_of_not_isSquare {n d : ℕ} (hn : 0 < n)
    (hnsq : ¬ IsSquare d) :
    Irrational (evenRealEuclidParams n d).1 ∧ Irrational (evenRealEuclidParams n d).2 := by
  have hsqrt : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr hnsq
  have h1 : (evenRealEuclidParams n d).1 = ((((n : ℚ) / 2 : ℚ) : ℝ) / Real.sqrt d) := by
    rw [evenRealEuclidParams_def]; push_cast; ring
  have hq : (n : ℚ) / 2 ≠ 0 := by
    have : (0 : ℚ) < n := Nat.cast_pos.mpr hn; linarith
  exact ⟨by rw [h1, irrational_ratCast_div_iff]; exact ⟨hq, hsqrt⟩,
    by rw [evenRealEuclidParams_def]; exact hsqrt⟩

/-- Irrationality characterization of `evenRealEuclidParams n d` for `n > 0`. -/
theorem evenRealEuclidParams_irrational_iff {n d : ℕ} (hn : 0 < n) :
    Irrational (evenRealEuclidParams n d).1 ∧ Irrational (evenRealEuclidParams n d).2 ↔
      ¬ IsSquare d := by
  refine ⟨fun ⟨_, hl⟩ hsq ↦ ?_, evenRealEuclidParams_irrational_of_not_isSquare hn⟩
  rw [evenRealEuclidParams_def, real_sqrt_nat_eq_of_isSquare hsq] at hl
  exact hl.ne_rat (Nat.sqrt d : ℚ) (by simp)

/-- For even `n > 2`, `t ∈ triplesOfLeg n` comes from an integer Euclid pair
`(k, l) ∈ euclidPairsOfLeg n` iff its divisor `d < n / 2` of `(n / 2) ^ 2` is a square. -/
theorem even_triple_mem_int_euclid_iff {n : ℕ} (hn : 2 < n) (heven : Even n)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ triplesOfLeg n) :
    (∃ k l : ℤ, (k, l) ∈ euclidPairsOfLeg n ∧
        t = (2 * k * l, k ^ 2 - l ^ 2, k ^ 2 + l ^ 2)) ↔
      IsSquare ((evenDivisorTripleEquiv hn heven).symm ⟨t, ht⟩).1 := by
  constructor
  · rintro ⟨k, l, hkl, rfl⟩
    obtain ⟨hl_pos, _, _⟩ := mem_euclidPairsOfLeg.mp hkl; dsimp only at hl_pos
    have hsub : (k ^ 2 + l ^ 2 - (k ^ 2 - l ^ 2)) / 2 = l ^ 2 := by
      have : k ^ 2 + l ^ 2 - (k ^ 2 - l ^ 2) = 2 * l ^ 2 := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
    rw [evenDivisorTripleEquiv_symm_apply_val]; dsimp only; rw [hsub]
    exact ⟨l.toNat, by rw [toNat_sq_of_nonneg hl_pos.le, sq]⟩
  · intro hsq
    set d := (evenDivisorTripleEquiv hn heven).symm ⟨t, ht⟩
    obtain ⟨k₀, l₀, hmem, hk_eq, hl_eq⟩ :=
      evenRealEuclidParams_eq_int_of_isSquare heven d.2.1 d.2.2 hsq
    have ht_eq : t = evenTripleOfDivisor n d.1 := by
      rw [← evenDivisorTripleEquiv_apply hn heven d]
      exact (congrArg Subtype.val ((evenDivisorTripleEquiv hn heven).apply_symm_apply ⟨t, ht⟩)).symm
    have htri := evenRealEuclidParams_triple_eq heven d.2.1 d.2.2
    rw [hk_eq, hl_eq, ← ht_eq] at htri
    exact ⟨k₀, l₀, hmem, triple_eq_of_cast_real (u := (2 * k₀ * l₀, k₀ ^ 2 - l₀ ^ 2,
      k₀ ^ 2 + l₀ ^ 2)) (by simpa using htri.symm)⟩

/-- Any triple `t ∈ triplesOfLeg n` (even `n > 2`) whose divisor `d < n / 2` is not a square is
nonprimitive. -/
theorem even_notMem_primitive_of_not_isSquare {n : ℕ} (hn : 2 < n) (heven : Even n)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ triplesOfLeg n)
    (hnsq : ¬ IsSquare ((evenDivisorTripleEquiv hn heven).symm ⟨t, ht⟩).1) :
    t ∉ primitiveTriplesOfLeg n := by
  rcases Nat.even_or_odd (n / 2) with hhalf | hhalf
  · intro hprim; set d := (evenDivisorTripleEquiv hn heven).symm ⟨t, ht⟩
    have ht_eq : t = evenTripleOfDivisor n d.1 := by
      rw [← evenDivisorTripleEquiv_apply hn heven d]
      exact (congrArg Subtype.val
        ((evenDivisorTripleEquiv hn heven).apply_symm_apply ⟨t, ht⟩)).symm
    have hhalf_ne : n / 2 ≠ 0 := by obtain ⟨k, rfl⟩ := heven; omega
    exact hnsq (isSquare_of_mem_unitaryDivisors_sq hhalf_ne
      ((evenTripleOfDivisor_mem_primitiveTriplesOfLeg_iff hn heven hhalf
        d.2.1 d.2.2).mp (ht_eq ▸ hprim)))
  · rw [primitiveTriplesOfLeg_eq_empty_of_even_odd_half heven hhalf]; exact Finset.notMem_empty t

/-- Every triple `t ∈ triplesOfLeg n` (even `n > 2`) is obtained in `ℝ` from Euclid's formula via
`evenRealEuclidParams n d` for a unique divisor `d < n / 2` of `(n / 2) ^ 2`. -/
theorem even_all_triples_from_real_euclid {n : ℕ} (hn : 2 < n) (heven : Even n)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ triplesOfLeg n) :
    ∃! d : ℕ, d ∈ ((n / 2) ^ 2).divisors ∧ d < n / 2 ∧
      ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2 : ℝ)) =
        (2 * (evenRealEuclidParams n d).1 * (evenRealEuclidParams n d).2,
          (evenRealEuclidParams n d).1 ^ 2 - (evenRealEuclidParams n d).2 ^ 2,
          (evenRealEuclidParams n d).1 ^ 2 + (evenRealEuclidParams n d).2 ^ 2) := by
  let e := evenDivisorTripleEquiv hn heven; let d0 := e.symm ⟨t, ht⟩
  have ht_eq : t = evenTripleOfDivisor n d0.1 := by
    rw [← evenDivisorTripleEquiv_apply hn heven d0]
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)).symm
  refine ⟨d0.1, ⟨d0.2.1, d0.2.2, by rw [evenRealEuclidParams_triple_eq heven d0.2.1 d0.2.2,
    ← ht_eq]⟩, fun d ⟨hd1, hd2, hd_eq⟩ ↦ ?_⟩
  rw [evenRealEuclidParams_triple_eq heven hd1 hd2] at hd_eq
  have hsub : (⟨d, hd1, hd2⟩ : {d : ℕ // d ∈ ((n / 2) ^ 2).divisors ∧ d < n / 2}) = d0 := by
    apply e.injective; apply Subtype.ext
    dsimp only [e]
    rw [evenDivisorTripleEquiv_apply, evenDivisorTripleEquiv_apply]
    exact (triple_eq_of_cast_real hd_eq).symm.trans ht_eq
  exact congrArg Subtype.val hsub

private lemma euclidPair_mul_eq_half {n : ℕ} (heven : Even n) {p : ℤ × ℤ}
    (hp : p ∈ euclidPairsOfLeg n) :
    0 < p.2 ∧ p.2 < p.1 ∧ p.2.toNat * p.1.toNat = n / 2 := by
  obtain ⟨hl, hlk, heq⟩ := mem_euclidPairsOfLeg.mp hp
  have h2 : 2 * (n / 2) = n := by obtain ⟨r, rfl⟩ := heven; omega
  have hz : (p.2.toNat : ℤ) * (p.1.toNat : ℤ) = ((n / 2 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hl.le, Int.toNat_of_nonneg (by omega : 0 ≤ p.1)]
    linarith [heq, show (2 : ℤ) * ((n / 2 : ℕ) : ℤ) = n by exact_mod_cast h2]
  exact ⟨hl, hlk, by exact_mod_cast hz⟩

/-- Bijection between square divisors `d < n / 2` of `(n / 2) ^ 2` and `euclidPairsOfLeg n`. -/
def evenSqDivisorEuclidEquiv {n : ℕ} (hn : 2 < n) (heven : Even n) :
    {d : ℕ // d ∈ ((n / 2) ^ 2).divisors ∧ d < n / 2 ∧ IsSquare d} ≃ euclidPairsOfLeg n where
  toFun d := ⟨(((n / 2) / Nat.sqrt d.1 : ℕ), (Nat.sqrt d.1 : ℕ)),
    by exact (mem_euclidPairsOfLeg_of_isSquare heven d.2.1 d.2.2.1 d.2.2.2).2.2.2.2⟩
  invFun p :=
    ⟨p.1.2.toNat ^ 2, by
      obtain ⟨hl, hlk, hmul⟩ := euclidPair_mul_eq_half heven p.2
      have hsq_lt : p.1.2.toNat ^ 2 < n / 2 := by
        calc p.1.2.toNat ^ 2 = p.1.2.toNat * p.1.2.toNat := sq _
          _ < p.1.2.toNat * p.1.1.toNat := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          _ = n / 2 := hmul
      refine ⟨Nat.mem_divisors.mpr ⟨?_, pow_ne_zero 2 (by obtain ⟨r, rfl⟩ := heven; omega)⟩,
        hsq_lt, IsSquare.sq _⟩
      rw [← hmul, mul_pow]; exact dvd_mul_right _ _⟩
  left_inv d := by
    apply Subtype.ext; dsimp only; rw [Int.toNat_natCast]
    exact sqrt_sq_of_isSquare_nat d.2.2.2
  right_inv p := by
    apply Subtype.ext
    obtain ⟨hl, hlk, hmul⟩ := euclidPair_mul_eq_half heven p.2
    dsimp only; rw [Nat.sqrt_eq' p.1.2.toNat]
    exact Prod.ext
      (by rw [← hmul, Nat.mul_div_cancel_left _ (by omega), Int.toNat_of_nonneg (by omega)])
      (Int.toNat_of_nonneg hl.le)

/-- Forward evaluation of `evenSqDivisorEuclidEquiv`. -/
@[simp] theorem evenSqDivisorEuclidEquiv_apply {n : ℕ} (hn : 2 < n) (heven : Even n)
    (d : {d : ℕ // d ∈ ((n / 2) ^ 2).divisors ∧ d < n / 2 ∧ IsSquare d}) :
    (evenSqDivisorEuclidEquiv hn heven d : ℤ × ℤ) =
      (((n / 2) / Nat.sqrt d.1 : ℤ), (Nat.sqrt d.1 : ℤ)) := by rfl

/-- Inverse evaluation of `evenSqDivisorEuclidEquiv`. -/
@[simp] theorem evenSqDivisorEuclidEquiv_symm_apply_val {n : ℕ} (hn : 2 < n) (heven : Even n)
    (p : euclidPairsOfLeg n) :
    ((evenSqDivisorEuclidEquiv hn heven).symm p).1 = p.1.2.toNat ^ 2 := by rfl

/-- For even `n > 2`, `(euclidPairsOfLeg n).card` equals the number of square divisors `d < n / 2`
of `(n / 2) ^ 2`. -/
theorem card_euclidPairsOfLeg_eq_card_sq_divisors {n : ℕ} (hn : 2 < n) (heven : Even n) :
    (euclidPairsOfLeg n).card =
      (((n / 2) ^ 2).divisors.filter fun d ↦ d < n / 2 ∧ IsSquare d).card :=
  card_eq_filter_of_equiv (evenSqDivisorEuclidEquiv hn heven)

/-- For even `n > 2`, the number of non-square divisors of `(n / 2) ^ 2` below `n / 2` equals
`(triplesOfLeg n).card - (euclidPairsOfLeg n).card`. -/
theorem card_even_nonSquare_divisors {n : ℕ} (hn : 2 < n) (heven : Even n) :
    (((n / 2) ^ 2).divisors.filter fun d ↦ d < n / 2 ∧ ¬ IsSquare d).card =
      (triplesOfLeg n).card - (euclidPairsOfLeg n).card :=
  card_filter_lt_not_isSquare (card_euclidPairsOfLeg_eq_card_sq_divisors hn heven)
    (card_eq_filter_of_equiv (evenDivisorTripleEquiv hn heven))

/-- For `n = 120`, there are `16 = 22 - 6` non-square divisors of `(120 / 2) ^ 2 = 3600` strictly
below `120 / 2 = 60`. -/
theorem card_even_nonSquare_divisors_120 :
    (((120 / 2) ^ 2).divisors.filter fun d ↦ d < 120 / 2 ∧ ¬ IsSquare d).card = 16 := by
  rw [card_even_nonSquare_divisors (by decide) (by decide),
    card_triplesOfLeg_120, card_euclidPairsOfLeg_120]

/-- Every non-square divisor `d < 60` of `3600 = (120 / 2) ^ 2` produces strictly irrational
`evenRealEuclidParams 120 d`. -/
theorem even_nonSquare_divisors_120_irrational {d : ℕ}
    (hd : d ∈ ((120 / 2) ^ 2).divisors.filter fun d ↦ d < 120 / 2 ∧ ¬ IsSquare d) :
    Irrational (evenRealEuclidParams 120 d).1 ∧ Irrational (evenRealEuclidParams 120 d).2 :=
  evenRealEuclidParams_irrational_of_not_isSquare (by decide) (Finset.mem_filter.mp hd).2.2

end Papers.arxiv_1711_02379

end
