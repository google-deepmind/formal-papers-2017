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

public import Mathlib.NumberTheory.PythagoreanTriples
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Pythagorean Triples with a Given Leg

Formalization of Sections 1 and 2 of Emil Asmaryan, *On the Generation of Pythagorean Triples and
Representation of Integers as a Difference of Two Squares* (`arXiv:1711.02379v1`).

## Main declarations

* `Papers.arxiv_1711_02379.IsPosPrimitive`,
  `Papers.arxiv_1711_02379.triplesOfLeg`, `Papers.arxiv_1711_02379.primitiveTriplesOfLeg`:
  positive primitive predicate and finite sets of positive and primitive Pythagorean triples with
  first leg $n$.
* `Papers.arxiv_1711_02379.euclid_sq_identity`,
  `Papers.arxiv_1711_02379.euclid_isPosPrimitive_iff`: Euclidean identity and primitivity.
* `Papers.arxiv_1711_02379.oddTripleOfDivisor`, `Papers.arxiv_1711_02379.oddDivisorTripleEquiv`,
  `Papers.arxiv_1711_02379.card_triplesOfLeg_of_odd`,
  `Papers.arxiv_1711_02379.card_triplesOfLeg_of_odd_factorization`: odd-leg classification.
* `Papers.arxiv_1711_02379.evenTripleOfDivisor`,
  `Papers.arxiv_1711_02379.evenDivisorTripleEquiv`,
  `Papers.arxiv_1711_02379.card_triplesOfLeg_of_even`,
  `Papers.arxiv_1711_02379.card_triplesOfLeg_of_even_factorization`: even-leg classification.
* `Papers.arxiv_1711_02379.maxDivLt`, `Papers.arxiv_1711_02379.maxDivLt_sq_closest`,
  `Papers.arxiv_1711_02379.le_odd_max_of_mem_triplesOfLeg`,
  `Papers.arxiv_1711_02379.odd_min_le_of_mem_triplesOfLeg`,
  `Papers.arxiv_1711_02379.le_even_max_of_mem_triplesOfLeg`,
  `Papers.arxiv_1711_02379.even_min_le_of_mem_triplesOfLeg`: extremal triple bounds.
* `Papers.arxiv_1711_02379.card_triplesOfLeg_120`,
  `Papers.arxiv_1711_02379.card_primitiveTriplesOfLeg_120`,
  `Papers.arxiv_1711_02379.card_euclidPairsOfLeg_120`: the $n = 120$ example.

## Source correspondence

* `Emil_Asmaryan.tex`: Section 1 (`triplesOfLeg`,
  `primitiveTriplesOfLeg`, `euclid_sq_identity`, `euclid_isPosPrimitive_iff`,
  `isPosPrimitive_even_left_iff_euclid`), Section 2 odd/even cases (`oddTripleOfDivisor`,
  `oddDivisorTripleEquiv`, `card_triplesOfLeg_of_odd*`, `evenTripleOfDivisor`,
  `evenDivisorTripleEquiv`, `card_triplesOfLeg_of_even*`, `half_eq_two_pow_mul_prod_primeFactors`,
  `triplesOfLeg_nonempty`), extremal bounds (`maxDivLt*`, `le_*_max*`, `*_min_le*`), and $n = 120$.
-/

public section

namespace Papers.arxiv_1711_02379

/-! ### Section 1: Carriers, Basic Bounds, and Primitive Triples -/

/-- A Pythagorean triple `(x, y, z)` of integers is positive and primitive if `x > 0`, `y > 0`,
`z > 0`, and `Int.gcd x y = 1`. -/
def IsPosPrimitive (x y z : ℤ) : Prop :=
  PythagoreanTriple x y z ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ Int.gcd x y = 1

/-- Unfolding characterization of `IsPosPrimitive`. -/
theorem isPosPrimitive_iff {x y z : ℤ} :
    IsPosPrimitive x y z ↔ PythagoreanTriple x y z ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ Int.gcd x y = 1 :=
  Iff.rfl

/-- Coprimality `Int.gcd x y = 1` of the legs of a positive primitive Pythagorean triple. -/
theorem IsPosPrimitive.gcd_legs {x y z : ℤ} (h : IsPosPrimitive x y z) : Int.gcd x y = 1 :=
  h.2.2.2.2

private lemma IsPosPrimitive.symm {x y z : ℤ} (h : IsPosPrimitive x y z) :
    IsPosPrimitive y x z :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.1, by rw [Int.gcd_comm]; exact h.2.2.2.2⟩

private lemma IsPosPrimitive.even_odd {x y z : ℤ} (h : IsPosPrimitive x y z) :
    x % 2 = 0 ∧ y % 2 = 1 ∨ x % 2 = 1 ∧ y % 2 = 0 :=
  h.1.even_odd_of_coprime h.2.2.2.2

/-- For a positive Pythagorean triple, `Int.gcd x y = 1` is equivalent to
`Int.gcd (Int.gcd x y : ℤ) z = 1`. -/
theorem isPosPrimitive_iff_gcd_three {x y z : ℤ} :
    IsPosPrimitive x y z ↔
      PythagoreanTriple x y z ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ Int.gcd (Int.gcd x y : ℤ) z = 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simp [h.2.2.2.2]⟩, ?_⟩
  rintro ⟨ht, hx, hy, hz, h3⟩
  have hdvd : Int.gcd x y ∣ z.natAbs := Int.natCast_dvd.mp ht.gcd_dvd
  have heq : Int.gcd (Int.gcd x y : ℤ) z = Int.gcd x y := by
    simpa [Int.gcd_eq_natAbs] using Nat.gcd_eq_left hdvd
  exact ⟨ht, hx, hy, hz, by rwa [heq] at h3⟩

private lemma isPosPrimitive_euclid_even_left {m n : ℤ} (hn : 0 < n) (hnm : n < m)
    (hcop : Int.gcd m n = 1) (hpar : (m + n) % 2 = 1) :
    IsPosPrimitive (2 * m * n) (m ^ 2 - n ^ 2) (m ^ 2 + n ^ 2) := by
  have hpar' : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0 := by omega
  have hcl := PythagoreanTriple.coprime_classification.mpr
    ⟨m, n, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, hcop, hpar'⟩
  exact IsPosPrimitive.symm ⟨hcl.1, by nlinarith, by nlinarith, by nlinarith, hcl.2⟩

private lemma IsPosPrimitive.exists_euclid_of_even_left {x y z : ℤ} (h : IsPosPrimitive x y z)
    (hx : x % 2 = 0) :
    ∃ m n : ℤ, 0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧ (m + n) % 2 = 1 ∧
      x = 2 * m * n ∧ y = m ^ 2 - n ^ 2 ∧ z = m ^ 2 + n ^ 2 := by
  have hy : y % 2 = 1 := by rcases h.even_odd with ⟨_, hy⟩ | ⟨hx', _⟩ <;> omega
  have hs := h.symm
  obtain ⟨m, n, hy_eq, hx_eq, hz_eq, hcop, hpar, hm0⟩ :=
    hs.1.coprime_classification' hs.gcd_legs hy hs.2.2.2.1
  have hm_pos : 0 < m := lt_of_le_of_ne hm0 fun h0 ↦ by subst h0; nlinarith [hs.2.2.1]
  have hn_pos : 0 < n := by nlinarith [hs.2.2.1]
  have hnm : n < m := by nlinarith [hs.2.1]
  have hpar' : (m + n) % 2 = 1 := by rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  exact ⟨m, n, hn_pos, hnm, hcop, hpar', hx_eq, hy_eq, hz_eq⟩

/-- The finite set of all positive integer Pythagorean triples `(n, y, z)` with first leg `n`. -/
def triplesOfLeg (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ({(n : ℤ)} ×ˢ Finset.Icc 1 (n ^ 2 : ℤ) ×ˢ Finset.Icc 1 (n ^ 2 : ℤ)).filter
    fun t ↦ t.1 * t.1 + t.2.1 * t.2.1 = t.2.2 * t.2.2

/-- Defining formula for `triplesOfLeg`. -/
theorem triplesOfLeg_def (n : ℕ) : triplesOfLeg n =
    ({(n : ℤ)} ×ˢ Finset.Icc 1 (n ^ 2 : ℤ) ×ˢ Finset.Icc 1 (n ^ 2 : ℤ)).filter
      fun t ↦ t.1 * t.1 + t.2.1 * t.2.1 = t.2.2 * t.2.2 := by rfl

/-- There are no positive Pythagorean triples with first leg `0`. -/
@[simp] theorem triplesOfLeg_zero : triplesOfLeg 0 = ∅ := by decide

/-- There are no positive Pythagorean triples with first leg `1`. -/
@[simp] theorem triplesOfLeg_one : triplesOfLeg 1 = ∅ := by decide

/-- There are no positive Pythagorean triples with first leg `2`. -/
@[simp] theorem triplesOfLeg_two : triplesOfLeg 2 = ∅ := by decide

private lemma pos_triple_bounds {n : ℕ} (hn : 0 < n) {y z : ℤ} (hy : 0 < y) (hz : 0 < z)
    (ht : PythagoreanTriple (n : ℤ) y z) : y ≤ (n ^ 2 : ℤ) ∧ z ≤ (n ^ 2 : ℤ) := by
  have heq : (z - y) * (z + y) = (n : ℤ) ^ 2 := by
    have hpy : (n : ℤ) * (n : ℤ) + y * y = z * z := ht.eq; linear_combination -hpy
  have hpos_sum : 0 < z + y := by omega
  have hpos_n2 : (0 : ℤ) < (n : ℤ) ^ 2 := by positivity
  have hpos_sub : 0 < z - y := by nlinarith
  have hsum_le : z + y ≤ (n : ℤ) ^ 2 :=
    (le_mul_of_one_le_left hpos_sum.le (by omega)).trans_eq heq
  exact ⟨by omega, by omega⟩

/-- Membership in `triplesOfLeg n` for `0 < n` characterizes positive triples with leg `n`. -/
@[simp] theorem mem_triplesOfLeg {n : ℕ} (hn : 0 < n) {t : ℤ × ℤ × ℤ} :
    t ∈ triplesOfLeg n ↔
      t.1 = (n : ℤ) ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ PythagoreanTriple t.1 t.2.1 t.2.2 := by
  rw [triplesOfLeg_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun ⟨⟨ht1, ⟨hy1, _⟩, ⟨hz1, _⟩⟩, hpy⟩ ↦ ⟨ht1, by omega, by omega, hpy⟩, ?_⟩
  rintro ⟨ht1, hy, hz, hpy⟩
  obtain ⟨hy_le, hz_le⟩ := pos_triple_bounds hn hy hz (by rwa [← ht1])
  exact ⟨⟨ht1, ⟨by omega, hy_le⟩, ⟨by omega, hz_le⟩⟩, hpy.eq⟩

/-- Every positive triple with first leg `n > 2` has remaining elements strictly above `2`. -/
theorem two_lt_legs_of_mem_triplesOfLeg {n : ℕ} (hn : 2 < n) {t : ℤ × ℤ × ℤ}
    (ht : t ∈ triplesOfLeg n) : 2 < t.2.1 ∧ 2 < t.2.2 := by
  obtain ⟨ht1, hy, hz, hpy⟩ := (mem_triplesOfLeg (by omega)).mp ht
  have heq : (t.2.2 - (n : ℤ)) * (t.2.2 + (n : ℤ)) = t.2.1 ^ 2 := by
    have h0 : (n : ℤ) * (n : ℤ) + t.2.1 * t.2.1 = t.2.2 * t.2.2 := by simpa [ht1] using hpy.eq
    linear_combination -h0
  have hlt_nz : (n : ℤ) < t.2.2 := by nlinarith [ht1]
  have hy_gt2 : 2 < t.2.1 := by
    by_contra! hle
    rcases (by omega : t.2.1 = 1 ∨ t.2.1 = 2) with h | h <;> · rw [h] at heq; nlinarith
  exact ⟨hy_gt2, by omega⟩

/-- As a set, `triplesOfLeg n` equals the unbounded set of positive triples with leg `n`. -/
theorem coe_triplesOfLeg {n : ℕ} (hn : 0 < n) : (triplesOfLeg n : Set (ℤ × ℤ × ℤ)) =
    {t : ℤ × ℤ × ℤ |
      t.1 = (n : ℤ) ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ PythagoreanTriple t.1 t.2.1 t.2.2} := by
  ext t; exact mem_triplesOfLeg hn

/-- The finite set of positive primitive Pythagorean triples `(n, y, z)` with first leg `n`. -/
def primitiveTriplesOfLeg (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (triplesOfLeg n).filter fun t ↦ Int.gcd t.1 t.2.1 = 1

/-- Defining formula for `primitiveTriplesOfLeg`. -/
theorem primitiveTriplesOfLeg_def (n : ℕ) :
    primitiveTriplesOfLeg n = (triplesOfLeg n).filter fun t ↦ Int.gcd t.1 t.2.1 = 1 := by rfl

/-- There are no positive primitive Pythagorean triples with first leg `0`. -/
@[simp] theorem primitiveTriplesOfLeg_zero : primitiveTriplesOfLeg 0 = ∅ := by
  rw [primitiveTriplesOfLeg_def, triplesOfLeg_zero, Finset.filter_empty]

/-- There are no positive primitive Pythagorean triples with first leg `1`. -/
@[simp] theorem primitiveTriplesOfLeg_one : primitiveTriplesOfLeg 1 = ∅ := by
  rw [primitiveTriplesOfLeg_def, triplesOfLeg_one, Finset.filter_empty]

/-- There are no positive primitive Pythagorean triples with first leg `2`. -/
@[simp] theorem primitiveTriplesOfLeg_two : primitiveTriplesOfLeg 2 = ∅ := by
  rw [primitiveTriplesOfLeg_def, triplesOfLeg_two, Finset.filter_empty]

/-- `primitiveTriplesOfLeg n` is a subset of `triplesOfLeg n`. -/
theorem primitiveTriplesOfLeg_subset (n : ℕ) : primitiveTriplesOfLeg n ⊆ triplesOfLeg n :=
  Finset.filter_subset _ _

/-- Membership in `primitiveTriplesOfLeg n` for `0 < n`. -/
@[simp] theorem mem_primitiveTriplesOfLeg {n : ℕ} (hn : 0 < n) {t : ℤ × ℤ × ℤ} :
    t ∈ primitiveTriplesOfLeg n ↔
      t.1 = (n : ℤ) ∧ IsPosPrimitive t.1 t.2.1 t.2.2 := by
  rw [primitiveTriplesOfLeg_def, Finset.mem_filter, mem_triplesOfLeg hn, isPosPrimitive_iff]
  exact ⟨fun ⟨⟨ht1, hy, hz, hpy⟩, hgcd⟩ ↦ ⟨ht1, hpy, by omega, hy, hz, hgcd⟩,
    fun ⟨ht1, hpy, _, hy, hz, hgcd⟩ ↦ ⟨⟨ht1, hy, hz, hpy⟩, hgcd⟩⟩

/-- Membership in `primitiveTriplesOfLeg n` via triple coprimality $\gcd(\gcd(x, y), z) = 1$. -/
theorem mem_primitiveTriplesOfLeg_iff_gcd_three {n : ℕ} (hn : 0 < n) {t : ℤ × ℤ × ℤ} :
    t ∈ primitiveTriplesOfLeg n ↔ t.1 = (n : ℤ) ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      PythagoreanTriple t.1 t.2.1 t.2.2 ∧ Int.gcd (Int.gcd t.1 t.2.1 : ℤ) t.2.2 = 1 := by
  rw [mem_primitiveTriplesOfLeg hn, isPosPrimitive_iff_gcd_three]
  exact ⟨fun ⟨ht1, hpy, _, hy, hz, hgcd⟩ ↦ ⟨ht1, hy, hz, hpy, hgcd⟩,
    fun ⟨ht1, hy, hz, hpy, hgcd⟩ ↦ ⟨ht1, hpy, by omega, hy, hz, hgcd⟩⟩

/-! ### Section 2: Euclidean Identity and Primitive Parametrization -/

/-- Algebraic polynomial identity underlying Euclid's parametrization over a commutative ring. -/
theorem euclid_sq_identity {R : Type*} [CommRing R] (k l : R) :
    (2 * k * l) ^ 2 + (k ^ 2 - l ^ 2) ^ 2 = (k ^ 2 + l ^ 2) ^ 2 := by ring

/-- For any integers `k` and `l`, `(2 * k * l, k^2 - l^2, k^2 + l^2)` is a `PythagoreanTriple`. -/
theorem euclid_pythagoreanTriple (k l : ℤ) :
    PythagoreanTriple (2 * k * l) (k ^ 2 - l ^ 2) (k ^ 2 + l ^ 2) := by
  change (2 * k * l) * (2 * k * l) + (k ^ 2 - l ^ 2) * (k ^ 2 - l ^ 2) =
    (k ^ 2 + l ^ 2) * (k ^ 2 + l ^ 2); ring

/-- For `0 < l < k`, Euclid's triple `(2*k*l, k^2 - l^2, k^2 + l^2)` is positive primitive iff
`k` and `l` are coprime and of opposite parity. -/
theorem euclid_isPosPrimitive_iff {k l : ℤ} (hl : 0 < l) (hlk : l < k) :
    IsPosPrimitive (2 * k * l) (k ^ 2 - l ^ 2) (k ^ 2 + l ^ 2) ↔
      Int.gcd k l = 1 ∧ (k + l) % 2 = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hp⟩ ↦ isPosPrimitive_euclid_even_left hl hlk hc hp⟩
  have hgcd := h.gcd_legs
  refine ⟨Nat.eq_one_of_dvd_one (hgcd ▸ Nat.dvd_gcd (Int.natCast_dvd.mp
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.gcd_dvd_left k l) 2) l))
    (Int.natCast_dvd.mp (dvd_sub ((Int.gcd_dvd_left k l).pow two_ne_zero)
      ((Int.gcd_dvd_right k l).pow two_ne_zero)))), ?_⟩
  by_contra hne
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero (show (k + l) % 2 = 0 by omega)
  have h2gcd : 2 ∣ Int.gcd (2 * k * l) (k ^ 2 - l ^ 2) := Int.natCast_dvd.mp
    (Int.dvd_coe_gcd ⟨k * l, by ring⟩ ⟨(k - l) * m, by linear_combination (k - l) * hm⟩)
  rw [hgcd] at h2gcd; omega

/-- Characterization of positive primitive triples with even first leg via Euclid parameters. -/
theorem isPosPrimitive_even_left_iff_euclid {x y z : ℤ} :
    (IsPosPrimitive x y z ∧ x % 2 = 0) ↔
      ∃ k l : ℤ, 0 < l ∧ l < k ∧ Int.gcd k l = 1 ∧ (k + l) % 2 = 1 ∧
        x = 2 * k * l ∧ y = k ^ 2 - l ^ 2 ∧ z = k ^ 2 + l ^ 2 := by
  refine ⟨fun ⟨h, hx⟩ ↦ h.exists_euclid_of_even_left hx, ?_⟩
  rintro ⟨k, l, hl, hlk, hcop, hpar, rfl, rfl, rfl⟩
  refine ⟨isPosPrimitive_euclid_even_left hl hlk hcop hpar, ?_⟩
  rw [mul_assoc]; exact Int.mul_emod_right 2 (k * l)

/-! ### Section 3: Divisor-Square Counting and the Odd-Leg Bijection -/

private lemma card_divisors_sq_eq_two_mul_filter_lt_add_one {m : ℕ} (hm : m ≠ 0) :
    (m ^ 2).divisors.card = 2 * ((m ^ 2).divisors.filter (· < m)).card + 1 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm; have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hlt_gt : ((m ^ 2).divisors.filter (· < m)).card =
      ((m ^ 2).divisors.filter (m < ·)).card := by
    refine Finset.card_bij (fun d _ ↦ m ^ 2 / d) ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      have hd_pos := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hm2)
      have hmul : d * (m ^ 2 / d) = m * m := by rw [Nat.mul_div_cancel' hd.1.1, sq]
      exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hm2⟩, by have := hd.2; nlinarith⟩
    · intro d₁ hd₁ d₂ hd₂ heq; rw [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 := Nat.mul_div_cancel' hd₁.1.1; have h2 := Nat.mul_div_cancel' hd₂.1.1
      have hq : 0 < m ^ 2 / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm2) hd₁.1.1)
        (Nat.pos_of_dvd_of_pos hd₁.1.1 (Nat.pos_of_ne_zero hm2))
      rw [← heq] at h2; exact mul_right_cancel₀ hq.ne' (h1.trans h2.symm)
    · intro e he; rw [Finset.mem_filter, Nat.mem_divisors] at he
      have hd_pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm2) he.1.1)
        (Nat.pos_of_dvd_of_pos he.1.1 (Nat.pos_of_ne_zero hm2))
      have hmul : (m ^ 2 / e) * e = m * m := by rw [Nat.div_mul_cancel he.1.1, sq]
      exact ⟨m ^ 2 / e, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he.1.1, hm2⟩, by have := he.2; nlinarith⟩,
        Nat.div_eq_of_eq_mul_left hd_pos (Nat.mul_div_cancel' he.1.1).symm⟩
  have hunion : (m ^ 2).divisors.erase m =
      (m ^ 2).divisors.filter (· < m) ∪ (m ^ 2).divisors.filter (m < ·) := by
    ext d; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hne, hd⟩ ↦ lt_trichotomy d m |>.elim (fun h ↦ Or.inl ⟨hd, h⟩)
      (fun h ↦ h.elim (fun heq ↦ (hne heq).elim) (fun h ↦ Or.inr ⟨hd, h⟩)),
      fun h ↦ h.elim (fun ⟨hd, hl⟩ ↦ ⟨by omega, hd⟩) (fun ⟨hd, hg⟩ ↦ ⟨by omega, hd⟩)⟩
  have hdisj : Disjoint ((m ^ 2).divisors.filter (· < m)) ((m ^ 2).divisors.filter (m < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
  have herase := Finset.card_erase_add_one (Nat.mem_divisors.mpr ⟨⟨m, sq m⟩, hm2⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hlt_gt] at herase; omega

/-- The square of any nonzero natural number has an odd number of divisors. -/
theorem odd_card_divisors_sq (n : ℕ) (hn : n ≠ 0) : Odd (n ^ 2).divisors.card :=
  ⟨((n ^ 2).divisors.filter (· < n)).card, card_divisors_sq_eq_two_mul_filter_lt_add_one hn⟩

/-- The number of divisors of `m ^ 2` strictly less than `m` equals `(d(m^2) - 1) / 2`. -/
theorem card_divisors_sq_filter_lt {m : ℕ} (hm : m ≠ 0) :
    ((m ^ 2).divisors.filter (· < m)).card = ((m ^ 2).divisors.card - 1) / 2 := by
  have h := card_divisors_sq_eq_two_mul_filter_lt_add_one hm; omega

/-- Prime-factorization formula `d(n^2) = ∏ p ∈ n.primeFactors, (2 * v_p(n) + 1)`. -/
theorem card_divisors_sq_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n ^ 2).divisors.card = ∏ p ∈ n.primeFactors, (2 * n.factorization p + 1) := by
  rw [Nat.card_divisors (pow_ne_zero 2 hn), Nat.primeFactors_pow n two_ne_zero]
  exact Finset.prod_congr rfl fun p _ ↦ by simp [Nat.factorization_pow]

/-- Parity of the remaining elements of a Pythagorean triple with odd first leg `n`. -/
theorem odd_leg_parity {n : ℕ} (hodd : Odd n) {y z : ℤ}
    (ht : PythagoreanTriple (n : ℤ) y z) : y % 2 = 0 ∧ z % 2 = 1 := by
  have hn_mod : (n : ℤ) % 2 = 1 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hy_even : y % 2 = 0 := by
    by_contra hy_ne
    obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero (show ((n : ℤ) - 1) % 2 = 0 by omega)
    obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero (show (y - 1) % 2 = 0 by omega)
    have h4 : (n : ℤ) * (n : ℤ) + y * y = 4 * (a ^ 2 + a + b ^ 2 + b) + 2 := by
      rw [show (n : ℤ) = 2 * a + 1 by linarith, show y = 2 * b + 1 by linarith]; ring
    exact Int.sq_ne_two_mod_four z (by rw [← ht.eq, h4]; omega)
  have hz_sq : z * z % 2 = ((n : ℤ) * (n : ℤ) + y * y) % 2 := congrArg (· % 2) ht.eq.symm
  have hn2 : (n : ℤ) * (n : ℤ) % 2 = 1 := by rw [Int.mul_emod, hn_mod]; decide
  have hy2 : y * y % 2 = 0 := by rw [Int.mul_emod, hy_even]; decide
  rw [Int.add_emod, hn2, hy2] at hz_sq
  rcases Int.emod_two_eq_zero_or_one z with h0 | h1
  · exfalso; rw [Int.mul_emod, h0] at hz_sq; omega
  · exact ⟨hy_even, h1⟩

/-- For a positive triple `(n, y, z)` with odd `n`, `z - y = 2 * m + 1` for some `m : ℕ`. -/
theorem exists_odd_sub_of_odd_leg {n : ℕ} (hodd : Odd n) {y z : ℤ} (hy : 0 < y) (hz : 0 < z)
    (ht : PythagoreanTriple (n : ℤ) y z) : ∃ m : ℕ, z - y = 2 * (m : ℤ) + 1 := by
  obtain ⟨hy_even, hz_odd⟩ := odd_leg_parity hodd ht
  have hn_pos : (0 : ℤ) < (n : ℤ) ^ 2 := by
    have : 0 < n := Nat.pos_of_ne_zero hodd.pos.ne'; positivity
  have hmul : (z - y) * (z + y) = (n : ℤ) ^ 2 := by
    have hpy := ht.eq; linear_combination -hpy
  have hsub_pos : 0 < z - y := by nlinarith
  exact ⟨((z - y - 1) / 2).toNat, by omega⟩

/-- Candidate triple `(n, (n^2 / d - d) / 2, (n^2 / d + d) / 2)` for odd leg `n`, `d ∣ n^2`. -/
def oddTripleOfDivisor (n d : ℕ) : ℤ × ℤ × ℤ :=
  ((n : ℤ), (((n ^ 2 / d - d) / 2 : ℕ) : ℤ), (((n ^ 2 / d + d) / 2 : ℕ) : ℤ))

/-- Defining formula for `oddTripleOfDivisor`. -/
theorem oddTripleOfDivisor_def (n d : ℕ) : oddTripleOfDivisor n d =
    ((n : ℤ), (((n ^ 2 / d - d) / 2 : ℕ) : ℤ), (((n ^ 2 / d + d) / 2 : ℕ) : ℤ)) := by rfl

/-- For odd `n` and `d ∈ (n^2).divisors`, `n^2 / d - d` is even. -/
theorem two_dvd_div_sub_of_odd {n d : ℕ} (hodd : Odd n) (hd : d ∈ (n ^ 2).divisors) :
    2 ∣ n ^ 2 / d - d := by
  have hdvd := Nat.dvd_of_mem_divisors hd
  rcases le_or_gt d (n ^ 2 / d) with _ | hgt
  · exact even_iff_two_dvd.mp
      ((hodd.pow.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)).tsub_odd (hodd.pow.of_dvd_nat hdvd))
  · simp [Nat.sub_eq_zero_of_le hgt.le]

/-- For odd `n` and `d ∈ (n^2).divisors`, `n^2 / d + d` is even. -/
theorem two_dvd_div_add_of_odd {n d : ℕ} (hodd : Odd n) (hd : d ∈ (n ^ 2).divisors) :
    2 ∣ n ^ 2 / d + d :=
  even_iff_two_dvd.mp
    ((hodd.pow.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))).add_odd
      (hodd.pow.of_dvd_nat (Nat.dvd_of_mem_divisors hd)))

private lemma odd_divisor_lt_quot {n d : ℕ} (hd : d ∈ (n ^ 2).divisors) (hdn : d < n) :
    d < n ^ 2 / d := by
  have hmul : d * (n ^ 2 / d) = n * n := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), sq]
  nlinarith

/-- For odd `n` and `d ∈ (n^2).divisors` with `d < n`, `y` is even and `z` is odd. -/
theorem oddTripleOfDivisor_parity {n d : ℕ} (hodd : Odd n) (hd : d ∈ (n ^ 2).divisors)
    (hdn : d < n) :
    (oddTripleOfDivisor n d).2.1 % 2 = 0 ∧ (oddTripleOfDivisor n d).2.2 % 2 = 1 := by
  have hdvd := Nat.dvd_of_mem_divisors hd; have hlt := odd_divisor_lt_quot hd hdn
  have hq_mul : d * (n ^ 2 / d) = n ^ 2 := Nat.mul_div_cancel' hdvd
  have h4 : n ^ 2 % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hodd; have hsq : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  have hmul4 : (d % 4) * ((n ^ 2 / d) % 4) % 4 = 1 := by rw [← Nat.mul_mod, hq_mul, h4]
  have hd2 := Nat.odd_iff.mp (hodd.pow.of_dvd_nat hdvd)
  have hq2 := Nat.odd_iff.mp (hodd.pow.of_dvd_nat (Nat.div_dvd_of_dvd hdvd))
  have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
  have hq4 : (n ^ 2 / d) % 4 = 1 ∨ (n ^ 2 / d) % 4 = 3 := by omega
  have h4_eq : (n ^ 2 / d - d) % 4 = 0 ∧ (n ^ 2 / d + d) % 4 = 2 := by
    rcases hd4 with h1 | h3 <;> rcases hq4 with j1 | j3 <;> simp_all <;> omega
  rw [oddTripleOfDivisor_def]; dsimp only
  exact ⟨by exact_mod_cast (by omega : (n ^ 2 / d - d) / 2 % 2 = 0),
    by exact_mod_cast (by omega : (n ^ 2 / d + d) / 2 % 2 = 1)⟩

/-- For odd `1 < n` and `d ∈ (n^2).divisors` with `d < n`, `oddTripleOfDivisor n d` is in
`triplesOfLeg n`. -/
theorem oddTripleOfDivisor_mem_triplesOfLeg {n d : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hd : d ∈ (n ^ 2).divisors) (hdn : d < n) : oddTripleOfDivisor n d ∈ triplesOfLeg n := by
  have hdvd := Nat.dvd_of_mem_divisors hd; have hlt := odd_divisor_lt_quot hd hdn
  have h2s := two_dvd_div_sub_of_odd hodd hd; have h2a := two_dvd_div_add_of_odd hodd hd
  have hy_z : 2 * (((n ^ 2 / d - d) / 2 : ℕ) : ℤ) = ((n ^ 2 / d : ℕ) : ℤ) - d := by omega
  have hz_z : 2 * (((n ^ 2 / d + d) / 2 : ℕ) : ℤ) = ((n ^ 2 / d : ℕ) : ℤ) + d := by omega
  have hmul_z : (d : ℤ) * ((n ^ 2 / d : ℕ) : ℤ) = (n : ℤ) ^ 2 := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [oddTripleOfDivisor_def, mem_triplesOfLeg (by omega)]
  exact ⟨rfl, Int.natCast_pos.mpr (by omega), Int.natCast_pos.mpr (by omega),
    by change (n : ℤ) * (n : ℤ) + _ * _ = _ * _; nlinarith⟩

/-- Rational formulas for the components of `oddTripleOfDivisor n d`. -/
theorem oddTripleOfDivisor_rat {n d : ℕ} (hodd : Odd n) (hd : d ∈ (n ^ 2).divisors)
    (hdn : d < n) : ((oddTripleOfDivisor n d).2.1 : ℚ) = ((n : ℚ) ^ 2 / d - d) / 2 ∧
      ((oddTripleOfDivisor n d).2.2 : ℚ) = ((n : ℚ) ^ 2 / d + d) / 2 := by
  have hdvd := Nat.dvd_of_mem_divisors hd; have hlt := odd_divisor_lt_quot hd hdn
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have h2s := two_dvd_div_sub_of_odd hodd hd; have h2a := two_dvd_div_add_of_odd hodd hd
  have hq_rat : ((n ^ 2 / d : ℕ) : ℚ) = (n : ℚ) ^ 2 / d := by
    rw [eq_div_iff hd_ne]; exact_mod_cast Nat.div_mul_cancel hdvd
  rw [oddTripleOfDivisor_def]; refine ⟨?_, ?_⟩
  · have hq : (2 : ℚ) * (((n ^ 2 / d - d) / 2 : ℕ) : ℚ) + d = ((n ^ 2 / d : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 2 * ((n ^ 2 / d - d) / 2) + d = n ^ 2 / d)
    simp only [Int.cast_natCast]; rw [← hq_rat]; linarith
  · have hq : (2 : ℚ) * (((n ^ 2 / d + d) / 2 : ℕ) : ℚ) = ((n ^ 2 / d : ℕ) : ℚ) + d := by
      exact_mod_cast (by omega : 2 * ((n ^ 2 / d + d) / 2) = n ^ 2 / d + d)
    simp only [Int.cast_natCast]; rw [← hq_rat]; linarith

private lemma odd_triple_inv_spec {n : ℕ} (hn : 1 < n) {t : triplesOfLeg n} :
    let d := (t.1.2.2 - t.1.2.1).toNat
    d ∈ (n ^ 2).divisors ∧ d < n ∧ n ^ 2 / d = (t.1.2.2 + t.1.2.1).toNat ∧
      (d : ℤ) = t.1.2.2 - t.1.2.1 ∧ ((t.1.2.2 + t.1.2.1).toNat : ℤ) = t.1.2.2 + t.1.2.1 := by
  obtain ⟨ht1, hy, hz, hpy⟩ := (mem_triplesOfLeg (by omega)).mp t.2
  have hmul_z : (t.1.2.2 - t.1.2.1) * (t.1.2.2 + t.1.2.1) = (n : ℤ) ^ 2 := by
    have h0 : (n : ℤ) * (n : ℤ) + t.1.2.1 * t.1.2.1 = t.1.2.2 * t.1.2.2 := by
      simpa [ht1] using hpy.eq
    linear_combination -h0
  have hsub_pos : 0 < t.1.2.2 - t.1.2.1 := by nlinarith
  have hsum_pos : 0 < t.1.2.2 + t.1.2.1 := by omega
  set d := (t.1.2.2 - t.1.2.1).toNat; set q := (t.1.2.2 + t.1.2.1).toNat
  have hd_z : (d : ℤ) = t.1.2.2 - t.1.2.1 := Int.toNat_of_nonneg hsub_pos.le
  have hq_z : (q : ℤ) = t.1.2.2 + t.1.2.1 := Int.toNat_of_nonneg hsum_pos.le
  have hmul : d * q = n ^ 2 := by
    exact_mod_cast (by rw [hd_z, hq_z]; exact hmul_z : (d : ℤ) * (q : ℤ) = (n : ℤ) ^ 2)
  have hd_lt_q : d < q := by omega
  exact ⟨Nat.mem_divisors.mpr ⟨⟨q, hmul.symm⟩, pow_ne_zero 2 (by omega)⟩, by nlinarith,
    Nat.div_eq_of_eq_mul_left (by omega) (by rw [← hmul, mul_comm]), hd_z, hq_z⟩

/-- Explicit bijection between `{d ∣ n^2 // d < n}` and `triplesOfLeg n` for odd `n > 1`. -/
def oddDivisorTripleEquiv {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    {d : ℕ // d ∈ (n ^ 2).divisors ∧ d < n} ≃ triplesOfLeg n where
  toFun d := ⟨oddTripleOfDivisor n d.1,
    by exact oddTripleOfDivisor_mem_triplesOfLeg hn hodd d.2.1 d.2.2⟩
  invFun t := ⟨(t.1.2.2 - t.1.2.1).toNat,
    by have h := odd_triple_inv_spec hn (t := t); exact ⟨h.1, h.2.1⟩⟩
  left_inv d := by
    ext; have h2s := two_dvd_div_sub_of_odd hodd d.2.1
    have h2a := two_dvd_div_add_of_odd hodd d.2.1; have hlt := odd_divisor_lt_quot d.2.1 d.2.2
    dsimp only; rw [oddTripleOfDivisor_def]; dsimp only; omega
  right_inv t := by
    obtain ⟨ht1, _, _, _⟩ := (mem_triplesOfLeg (by omega)).mp t.2
    obtain ⟨_, _, hdiv, hd_z, hq_z⟩ := odd_triple_inv_spec hn (t := t)
    apply Subtype.ext; dsimp only; rw [oddTripleOfDivisor_def]
    refine Prod.ext ht1.symm (Prod.ext ?_ ?_) <;> dsimp only <;> rw [hdiv] <;> omega

/-- Forward evaluation of `oddDivisorTripleEquiv`. -/
@[simp] theorem oddDivisorTripleEquiv_apply {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (d : {d : ℕ // d ∈ (n ^ 2).divisors ∧ d < n}) :
    (oddDivisorTripleEquiv hn hodd d : ℤ × ℤ × ℤ) = oddTripleOfDivisor n d.1 := by rfl

/-- Inverse evaluation of `oddDivisorTripleEquiv`. -/
@[simp] theorem oddDivisorTripleEquiv_symm_apply_val {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (t : triplesOfLeg n) :
    ((oddDivisorTripleEquiv hn hodd).symm t).1 = (t.1.2.2 - t.1.2.1).toNat := by rfl

/-- For odd `n > 1`, `(triplesOfLeg n).card = ((n^2).divisors.card - 1) / 2`. -/
theorem card_triplesOfLeg_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    (triplesOfLeg n).card = ((n ^ 2).divisors.card - 1) / 2 := by
  let e := oddDivisorTripleEquiv hn hodd
  have heq : (triplesOfLeg n).card = ((n ^ 2).divisors.filter (· < n)).card :=
    Finset.card_bij (fun t ht ↦ (e.symm ⟨t, ht⟩).1)
      (fun t ht ↦ Finset.mem_filter.mpr (e.symm ⟨t, ht⟩).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
      (fun d hd ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hd
        ⟨oddTripleOfDivisor n d, (e ⟨d, h1, h2⟩).2, congrArg Subtype.val (e.left_inv ⟨d, h1, h2⟩)⟩)
  rw [heq, card_divisors_sq_filter_lt (by omega)]

/-- Prime-factorization formula for `(triplesOfLeg n).card` when `n > 1` is odd. -/
theorem card_triplesOfLeg_of_odd_factorization {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    (triplesOfLeg n).card = ((∏ p ∈ n.primeFactors, (2 * n.factorization p + 1)) - 1) / 2 := by
  rw [card_triplesOfLeg_of_odd hn hodd, card_divisors_sq_eq_prod (by omega)]

/-! ### Section 4: The Even-Leg Bijection, Factorization Formulas, and Nonemptiness -/

/-- For a Pythagorean triple `(n, y, z)` with even `n`, `z - y` is even. -/
theorem even_leg_sub_emod_two {n : ℕ} (heven : Even n) {y z : ℤ}
    (ht : PythagoreanTriple (n : ℤ) y z) : (z - y) % 2 = 0 := by
  obtain ⟨k, rfl⟩ := heven
  have hmul : (z - y) * (z + y) = 4 * ((k : ℤ) * (k : ℤ)) := by
    have h0 : ((k + k : ℕ) : ℤ) * ((k + k : ℕ) : ℤ) + y * y = z * z := ht.eq
    push_cast at h0; linear_combination -h0
  have h2 : (2 : ℤ) ∣ (z - y) * (z + y) := ⟨2 * (k : ℤ) * (k : ℤ), by linear_combination hmul⟩
  rcases Int.emod_two_eq_zero_or_one (z - y) with h0 | h1
  · exact h0
  · exfalso
    have hprod_odd : ((z - y) * (z + y)) % 2 = 1 := by
      rw [Int.mul_emod, h1, show (z + y) % 2 = 1 by omega]; decide
    omega

/-- For a positive triple `(n, y, z)` with positive even `n`, `z - y = 2 * m` for `0 < m`. -/
theorem exists_even_sub_of_even_leg {n : ℕ} (hn : 0 < n) (heven : Even n) {y z : ℤ}
    (hy : 0 < y) (hz : 0 < z) (ht : PythagoreanTriple (n : ℤ) y z) :
    ∃ m : ℕ, 0 < m ∧ z - y = 2 * (m : ℤ) := by
  have he := even_leg_sub_emod_two heven ht
  have hmul : (z - y) * (z + y) = (n : ℤ) ^ 2 := by
    have h0 := ht.eq; linear_combination -h0
  have hn2_pos : (0 : ℤ) < (n : ℤ) ^ 2 := by positivity
  have hsub_pos : 0 < z - y := by nlinarith
  exact ⟨((z - y) / 2).toNat, by omega, by omega⟩

/-- Candidate triple `(n, (n/2)^2 / d - d, (n/2)^2 / d + d)` for even leg `n` and `d ∣ (n/2)^2`.
-/
def evenTripleOfDivisor (n d : ℕ) : ℤ × ℤ × ℤ :=
  ((n : ℤ), (((n / 2) ^ 2 / d - d : ℕ) : ℤ), (((n / 2) ^ 2 / d + d : ℕ) : ℤ))

/-- Defining formula for `evenTripleOfDivisor`. -/
theorem evenTripleOfDivisor_def (n d : ℕ) : evenTripleOfDivisor n d =
    ((n : ℤ), (((n / 2) ^ 2 / d - d : ℕ) : ℤ), (((n / 2) ^ 2 / d + d : ℕ) : ℤ)) := by rfl

private lemma even_divisor_lt_quot {n d : ℕ} (hd : d ∈ ((n / 2) ^ 2).divisors)
    (hdn : d < n / 2) : d < (n / 2) ^ 2 / d := by
  have hmul : d * ((n / 2) ^ 2 / d) = (n / 2) * (n / 2) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), sq]
  nlinarith

/-- For even `n > 2` and `d ∈ ((n / 2)^2).divisors` with `d < n / 2`, `evenTripleOfDivisor n d`
lies in `triplesOfLeg n`. -/
theorem evenTripleOfDivisor_mem_triplesOfLeg {n d : ℕ} (hn : 2 < n) (heven : Even n)
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hdn : d < n / 2) :
    evenTripleOfDivisor n d ∈ triplesOfLeg n := by
  have hdvd := Nat.dvd_of_mem_divisors hd; have hlt := even_divisor_lt_quot hd hdn
  have hn_eq : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := heven; omega
  have hn_z : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by exact_mod_cast hn_eq.symm
  have hmul_z : (d : ℤ) * (((n / 2) ^ 2 / d : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hsub_z : (((n / 2) ^ 2 / d - d : ℕ) : ℤ) = (((n / 2) ^ 2 / d : ℕ) : ℤ) - d := by omega
  have hadd_z : (((n / 2) ^ 2 / d + d : ℕ) : ℤ) = (((n / 2) ^ 2 / d : ℕ) : ℤ) + d := by omega
  rw [evenTripleOfDivisor_def, mem_triplesOfLeg (by omega)]
  exact ⟨rfl, Int.natCast_pos.mpr (by omega), Int.natCast_pos.mpr (by omega),
    by change (n : ℤ) * (n : ℤ) + _ * _ = _ * _; rw [hn_z, hsub_z, hadd_z]; nlinarith⟩

/-- Rational formulas for the components of `evenTripleOfDivisor n d`. -/
theorem evenTripleOfDivisor_rat {n d : ℕ} (heven : Even n) (hd : d ∈ ((n / 2) ^ 2).divisors)
    (hdn : d < n / 2) : ((evenTripleOfDivisor n d).2.1 : ℚ) = ((n : ℚ) / 2) ^ 2 / d - d ∧
      ((evenTripleOfDivisor n d).2.2 : ℚ) = ((n : ℚ) / 2) ^ 2 / d + d := by
  have hdvd := Nat.dvd_of_mem_divisors hd; have hlt := even_divisor_lt_quot hd hdn
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have hn_eq : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := heven; omega
  have hhalf_rat : ((n / 2 : ℕ) : ℚ) = (n : ℚ) / 2 := by
    have hq : (2 : ℚ) * ((n / 2 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hn_eq
    linarith
  have hq_rat : (((n / 2) ^ 2 / d : ℕ) : ℚ) = ((n : ℚ) / 2) ^ 2 / d := by
    rw [← hhalf_rat, eq_div_iff hd_ne]; exact_mod_cast Nat.div_mul_cancel hdvd
  rw [evenTripleOfDivisor_def]
  refine ⟨?_, by rw [Int.cast_natCast, Nat.cast_add, hq_rat]⟩
  have hq : (((n / 2) ^ 2 / d - d : ℕ) : ℚ) + (d : ℚ) = (((n / 2) ^ 2 / d : ℕ) : ℚ) := by
    exact_mod_cast (by omega : ((n / 2) ^ 2 / d - d : ℕ) + d = (n / 2) ^ 2 / d)
  simp only [Int.cast_natCast]; rw [← hq_rat]; linarith

private lemma even_triple_inv_spec {n : ℕ} (hn : 2 < n) (heven : Even n) {t : triplesOfLeg n} :
    let m := ((t.1.2.2 - t.1.2.1) / 2).toNat; let u := m + t.1.2.1.toNat
    m ∈ ((n / 2) ^ 2).divisors ∧ m < n / 2 ∧ (n / 2) ^ 2 / m = u ∧
      t.1.2.2 - t.1.2.1 = 2 * (m : ℤ) ∧ t.1.2.2 + t.1.2.1 = 2 * (u : ℤ) := by
  obtain ⟨ht1, hy, hz, hpy⟩ := (mem_triplesOfLeg (by omega)).mp t.2
  have hpy' : PythagoreanTriple (n : ℤ) t.1.2.1 t.1.2.2 := by rwa [← ht1]
  obtain ⟨m, hm_pos, hm_eq⟩ := exists_even_sub_of_even_leg (by omega) heven hy hz hpy'
  have hm_toNat : ((t.1.2.2 - t.1.2.1) / 2).toNat = m := by omega
  have hn_eq : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := heven; omega
  set u := m + t.1.2.1.toNat; have hu_eq : t.1.2.2 + t.1.2.1 = 2 * (u : ℤ) := by omega
  have hmul_z : (t.1.2.2 - t.1.2.1) * (t.1.2.2 + t.1.2.1) = (n : ℤ) ^ 2 := by
    have h0 := hpy'.eq; linear_combination -h0
  have hmul : m * u = (n / 2) ^ 2 := by
    have hn_z : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by exact_mod_cast hn_eq.symm
    have h4 : (4 : ℤ) * ((m : ℤ) * (u : ℤ)) = 4 * ((n / 2 : ℕ) : ℤ) ^ 2 := by
      calc (4 : ℤ) * ((m : ℤ) * (u : ℤ)) = (2 * (m : ℤ)) * (2 * (u : ℤ)) := by ring
        _ = (t.1.2.2 - t.1.2.1) * (t.1.2.2 + t.1.2.1) := by rw [← hm_eq, ← hu_eq]
        _ = (n : ℤ) ^ 2 := hmul_z
        _ = 4 * ((n / 2 : ℕ) : ℤ) ^ 2 := by rw [hn_z]; ring
    exact_mod_cast (by linarith : (m : ℤ) * (u : ℤ) = ((n / 2 : ℕ) : ℤ) ^ 2)
  have hmu_lt : m < u := by omega
  rw [hm_toNat]
  exact ⟨Nat.mem_divisors.mpr ⟨⟨u, hmul.symm⟩, pow_ne_zero 2 (by omega)⟩, by nlinarith,
    Nat.div_eq_of_eq_mul_left hm_pos (by rw [← hmul, mul_comm]), hm_eq, hu_eq⟩

/-- Explicit bijection between `{d ∣ (n / 2)^2 // d < n / 2}` and `triplesOfLeg n` for even
`n > 2`. -/
def evenDivisorTripleEquiv {n : ℕ} (hn : 2 < n) (heven : Even n) :
    {d : ℕ // d ∈ ((n / 2) ^ 2).divisors ∧ d < n / 2} ≃ triplesOfLeg n where
  toFun d := ⟨evenTripleOfDivisor n d.1, evenTripleOfDivisor_mem_triplesOfLeg hn heven d.2.1 d.2.2⟩
  invFun t := ⟨((t.1.2.2 - t.1.2.1) / 2).toNat,
    by have h := even_triple_inv_spec hn heven (t := t); exact ⟨h.1, h.2.1⟩⟩
  left_inv d := by
    ext; have hlt := even_divisor_lt_quot d.2.1 d.2.2
    dsimp only; rw [evenTripleOfDivisor_def]; dsimp only; omega
  right_inv t := by
    obtain ⟨ht1, _, _, _⟩ := (mem_triplesOfLeg (by omega)).mp t.2
    obtain ⟨_, _, hdiv, hm_eq, hu_eq⟩ := even_triple_inv_spec hn heven (t := t)
    apply Subtype.ext; dsimp only; rw [evenTripleOfDivisor_def]
    refine Prod.ext ht1.symm (Prod.ext ?_ ?_) <;> dsimp only <;> rw [hdiv] <;> omega

/-- Forward evaluation of `evenDivisorTripleEquiv`. -/
@[simp] theorem evenDivisorTripleEquiv_apply {n : ℕ} (hn : 2 < n) (heven : Even n)
    (d : {d : ℕ // d ∈ ((n / 2) ^ 2).divisors ∧ d < n / 2}) :
    (evenDivisorTripleEquiv hn heven d : ℤ × ℤ × ℤ) = evenTripleOfDivisor n d.1 := by rfl

/-- Inverse evaluation of `evenDivisorTripleEquiv`. -/
@[simp] theorem evenDivisorTripleEquiv_symm_apply_val {n : ℕ} (hn : 2 < n) (heven : Even n)
    (t : triplesOfLeg n) :
    ((evenDivisorTripleEquiv hn heven).symm t).1 = ((t.1.2.2 - t.1.2.1) / 2).toNat := by rfl

/-- For even `n > 2`, `(triplesOfLeg n).card = (((n/2)^2).divisors.card - 1) / 2`. -/
theorem card_triplesOfLeg_of_even {n : ℕ} (hn : 2 < n) (heven : Even n) :
    (triplesOfLeg n).card = (((n / 2) ^ 2).divisors.card - 1) / 2 := by
  let e := evenDivisorTripleEquiv hn heven
  have heq : (triplesOfLeg n).card = (((n / 2) ^ 2).divisors.filter (· < n / 2)).card :=
    Finset.card_bij (fun t ht ↦ (e.symm ⟨t, ht⟩).1)
      (fun t ht ↦ Finset.mem_filter.mpr (e.symm ⟨t, ht⟩).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
      (fun d hd ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hd
        ⟨evenTripleOfDivisor n d, (e ⟨d, h1, h2⟩).2, congrArg Subtype.val (e.left_inv ⟨d, h1, h2⟩)⟩)
  rw [heq, card_divisors_sq_filter_lt (by obtain ⟨k, rfl⟩ := heven; omega)]

private lemma even_half_mul_self {n : ℕ} (hn : 0 < n) (heven : Even n) :
    2 * (n / 2) = n ∧ n / 2 ≠ 0 := by obtain ⟨k, rfl⟩ := heven; omega

private lemma half_primeFactors_erase_two {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (n / 2).primeFactors.erase 2 = n.primeFactors.erase 2 := by
  obtain ⟨hn_eq, hk_ne⟩ := even_half_mul_self hn heven
  ext p; simp only [Finset.mem_erase, Nat.mem_primeFactors, ne_eq]
  refine ⟨fun ⟨hp2, hp, hpk, _⟩ ↦
      ⟨hp2, hp, hpk.trans (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp heven)), hn.ne'⟩,
    fun ⟨hp2, hp, hpn, _⟩ ↦ ⟨hp2, hp, ?_, hk_ne⟩⟩
  rw [← hn_eq] at hpn
  exact Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hp Nat.prime_two).mpr hp2) hpn

private lemma half_factorization_eq {n p : ℕ} (hn : 0 < n) (heven : Even n) (hp2 : p ≠ 2) :
    (n / 2).factorization p = n.factorization p := by
  obtain ⟨hn_eq, hk_ne⟩ := even_half_mul_self hn heven
  conv_rhs => rw [← hn_eq]
  rw [Nat.factorization_mul two_ne_zero hk_ne, Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization Nat.prime_two]
  simp [hp2.symm]

private lemma half_factorization_two {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (n / 2).factorization 2 = n.factorization 2 - 1 := by
  obtain ⟨hn_eq, hk_ne⟩ := even_half_mul_self hn heven
  have hadd : n.factorization 2 = 1 + (n / 2).factorization 2 := by
    conv_lhs => rw [← hn_eq]
    rw [Nat.factorization_mul two_ne_zero hk_ne, Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_same]
  omega

private lemma prod_primeFactors_split_two {m : ℕ} {f : ℕ → ℕ} (h1 : 2 ∉ m.primeFactors → f 2 = 1) :
    ∏ p ∈ m.primeFactors, f p = f 2 * ∏ p ∈ m.primeFactors.erase 2, f p := by
  by_cases h2 : 2 ∈ m.primeFactors
  · exact (Finset.mul_prod_erase m.primeFactors f h2).symm
  · rw [h1 h2, one_mul, Finset.erase_eq_of_notMem h2]

/-- Canonical prime-factorization decomposition of `n / 2` for positive even `n`. -/
theorem half_eq_two_pow_mul_prod_primeFactors {n : ℕ} (hn : 0 < n) (heven : Even n) :
    n / 2 = 2 ^ (n.factorization 2 - 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
  obtain ⟨_, hk_ne⟩ := even_half_mul_self hn heven
  have hprod := Nat.prod_primeFactors_pow_factorization hk_ne
  have hsplit := prod_primeFactors_split_two (m := n / 2) (f := fun p ↦ p ^ (n / 2).factorization p)
    fun h2 ↦ by rw [Finsupp.notMem_support_iff.mp h2, pow_zero]
  rw [hprod, hsplit, half_factorization_two hn heven, half_primeFactors_erase_two hn heven]
  congr 1; exact Finset.prod_congr rfl fun p hp ↦ by
    rw [half_factorization_eq hn heven (Finset.mem_erase.mp hp).1]

/-- Canonical prime-factorization decomposition of `(n / 2)^2` for positive even `n`. -/
theorem sq_half_eq_two_pow_mul_prod_primeFactors {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (n / 2) ^ 2 = 2 ^ (2 * (n.factorization 2 - 1)) *
      ∏ p ∈ n.primeFactors.erase 2, p ^ (2 * n.factorization p) := by
  conv_lhs => rw [half_eq_two_pow_mul_prod_primeFactors hn heven, mul_pow, ← pow_mul, mul_comm _ 2,
    ← Finset.prod_pow]
  congr 1; exact Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm _ 2]

/-- Prime-factorization formula for `(triplesOfLeg n).card` when `n > 2` is even, via `n / 2`. -/
theorem card_triplesOfLeg_of_even_factorization {n : ℕ} (hn : 2 < n) (heven : Even n) :
    (triplesOfLeg n).card =
      ((∏ p ∈ (n / 2).primeFactors, (2 * (n / 2).factorization p + 1)) - 1) / 2 := by
  rw [card_triplesOfLeg_of_even hn heven,
    card_divisors_sq_eq_prod (even_half_mul_self (by omega) heven).2]

/-- Prime-factorization formula for `(triplesOfLeg n).card` when `n > 2` is even, via `n`. -/
theorem card_triplesOfLeg_of_even_factorization_erase_two {n : ℕ} (hn : 2 < n) (heven : Even n) :
    (triplesOfLeg n).card = (((2 * (n.factorization 2 - 1) + 1) *
      ∏ p ∈ n.primeFactors.erase 2, (2 * n.factorization p + 1)) - 1) / 2 := by
  rw [card_triplesOfLeg_of_even_factorization hn heven]
  refine congrArg (fun x ↦ (x - 1) / 2) ?_
  have hsplit := prod_primeFactors_split_two (m := n / 2)
    (f := fun p ↦ 2 * (n / 2).factorization p + 1)
    fun h2 ↦ by rw [Finsupp.notMem_support_iff.mp h2, mul_zero]
  rw [hsplit, half_factorization_two (by omega) heven, half_primeFactors_erase_two (by omega) heven]
  congr 1; exact Finset.prod_congr rfl fun p hp ↦ by
    rw [half_factorization_eq (by omega) heven (Finset.mem_erase.mp hp).1]

/-- Every integer `n > 2` generates at least one positive Pythagorean triple `(n, y, z)`. -/
theorem triplesOfLeg_nonempty {n : ℕ} (hn : 2 < n) : (triplesOfLeg n).Nonempty := by
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨k, rfl⟩ := heven
    exact ⟨evenTripleOfDivisor (k + k) 1, evenTripleOfDivisor_mem_triplesOfLeg hn ⟨k, rfl⟩
      (Nat.one_mem_divisors.mpr (pow_ne_zero 2 (by omega))) (by omega)⟩
  · exact ⟨oddTripleOfDivisor n 1, oddTripleOfDivisor_mem_triplesOfLeg (by omega) hodd
      (Nat.one_mem_divisors.mpr (pow_ne_zero 2 (by omega))) (by omega)⟩

/-! ### Section 5: Maximal and Minimal Triples and the `n = 120` Example -/

/-- The largest divisor of `N` strictly less than `m` (with default `0` if none exists). -/
def maxDivLt (N m : ℕ) : ℕ := (N.divisors.filter (· < m)).sup id

/-- Defining formula for `maxDivLt`. -/
theorem maxDivLt_def (N m : ℕ) : maxDivLt N m = (N.divisors.filter (· < m)).sup id := by rfl

/-- Every divisor of `N` strictly less than `m` is at most `maxDivLt N m`. -/
theorem le_maxDivLt {N m d : ℕ} (hd : d ∈ N.divisors) (hdm : d < m) : d ≤ maxDivLt N m := by
  rw [maxDivLt_def]; exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hd, hdm⟩)

private lemma nat_sup_id_mem {s : Finset ℕ} (hs : s.Nonempty) : s.sup id ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp
    · rw [Finset.sup_insert]; change max a (s.sup id) ∈ insert a s
      rcases max_choice a (s.sup id) with h | h <;> rw [h]
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih hs')

/-- For `m > 1`, `maxDivLt (m^2) m` is a divisor of `m^2` strictly less than `m`. -/
theorem maxDivLt_sq_mem {m : ℕ} (hm : 1 < m) :
    maxDivLt (m ^ 2) m ∈ (m ^ 2).divisors ∧ maxDivLt (m ^ 2) m < m := by
  have h1 : 1 ∈ (m ^ 2).divisors.filter (· < m) :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (pow_ne_zero 2 (by omega)), hm⟩
  rw [maxDivLt_def]; exact Finset.mem_filter.mp (nat_sup_id_mem ⟨1, h1⟩)

/-- For `m > 1`, `maxDivLt (m^2) m` is strictly closer to `m` than every other divisor `d ≠ m`. -/
theorem maxDivLt_sq_closest {m : ℕ} (hm : 1 < m) {d : ℕ} (hd : d ∈ (m ^ 2).divisors)
    (hdm : d ≠ m) (hne : d ≠ maxDivLt (m ^ 2) m) :
    |(maxDivLt (m ^ 2) m : ℤ) - (m : ℤ)| < |(d : ℤ) - (m : ℤ)| := by
  set dmax := maxDivLt (m ^ 2) m; obtain ⟨_, hdmax_lt⟩ := maxDivLt_sq_mem hm
  have habs_dmax : |(dmax : ℤ) - (m : ℤ)| = (m : ℤ) - (dmax : ℤ) := by
    rw [abs_of_neg (by omega)]; ring
  rcases lt_or_gt_of_ne hdm with hlt | hgt
  · have hlt_dmax : d < dmax := lt_of_le_of_ne (le_maxDivLt hd hlt) hne
    have habs_d : |(d : ℤ) - (m : ℤ)| = (m : ℤ) - (d : ℤ) := by rw [abs_of_neg (by omega)]; ring
    rw [habs_dmax, habs_d]; omega
  · have hdvd := Nat.dvd_of_mem_divisors hd; set e := m ^ 2 / d
    have he_mul : e * d = m ^ 2 := Nat.div_mul_cancel hdvd
    have he_mem : e ∈ (m ^ 2).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, pow_ne_zero 2 (by omega)⟩
    have he_lt : e < m := by
      have hmm : e * d = m * m := by rw [he_mul, sq]
      nlinarith
    have he_le := le_maxDivLt he_mem he_lt
    have hgap : m - e < d - m := by
      have he_eq1 : e * (d - m) = m * (m - e) := by
        zify [he_lt.le, hgt.le]
        have : (e : ℤ) * (d : ℤ) = (m : ℤ) * (m : ℤ) := by exact_mod_cast (by rw [he_mul, sq])
        linarith
      exact Nat.lt_of_mul_lt_mul_left
        (by rw [he_eq1]; exact Nat.mul_lt_mul_of_pos_right he_lt (by omega))
    have habs_d : |(d : ℤ) - (m : ℤ)| = (d : ℤ) - (m : ℤ) := by rw [abs_of_pos (by omega)]
    rw [habs_dmax, habs_d]; omega

private lemma sq_div_add_antitone {m d₁ d₂ : ℕ} (hd₁ : d₁ ∈ (m ^ 2).divisors)
    (hd₂ : d₂ ∈ (m ^ 2).divisors) (hle : d₁ ≤ d₂) (hd₂m : d₂ ≤ m) :
    m ^ 2 / d₂ - d₂ ≤ m ^ 2 / d₁ - d₁ ∧ m ^ 2 / d₂ + d₂ ≤ m ^ 2 / d₁ + d₁ := by
  have hd₁_pos := Nat.pos_of_mem_divisors hd₁; have hd₂_pos := Nat.pos_of_mem_divisors hd₂
  have hq₁ : d₁ * (m ^ 2 / d₁) = m ^ 2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
  have hq₂ : d₂ * (m ^ 2 / d₂) = m ^ 2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
  have hq_le : m ^ 2 / d₂ ≤ m ^ 2 / d₁ := Nat.le_of_mul_le_mul_left
    (by have := Nat.mul_le_mul_right (m ^ 2 / d₂) hle; omega) hd₁_pos
  have hprod_z : (d₁ : ℤ) * (d₂ : ℤ) ≤ (m : ℤ) ^ 2 := by
    exact_mod_cast (by nlinarith : d₁ * d₂ ≤ m ^ 2)
  have hz1 : (d₁ : ℤ) * ((m ^ 2 / d₁ : ℕ) : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast hq₁
  have hz2 : (d₂ : ℤ) * ((m ^ 2 / d₂ : ℕ) : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast hq₂
  have hid : ((d₁ : ℤ) * (d₂ : ℤ)) *
      ((((m ^ 2 / d₁ : ℕ) : ℤ) + d₁) - (((m ^ 2 / d₂ : ℕ) : ℤ) + d₂)) =
      ((m : ℤ) ^ 2 - (d₁ : ℤ) * d₂) * ((d₂ : ℤ) - d₁) := by nlinarith
  have hnonneg : 0 ≤ ((m : ℤ) ^ 2 - (d₁ : ℤ) * d₂) * ((d₂ : ℤ) - d₁) :=
    mul_nonneg (by omega) (by omega)
  have hpos : (0 : ℤ) < (d₁ : ℤ) * d₂ := by positivity
  have hdiff : 0 ≤ (((m ^ 2 / d₁ : ℕ) : ℤ) + d₁) - (((m ^ 2 / d₂ : ℕ) : ℤ) + d₂) := by nlinarith
  exact ⟨by omega, by
    exact_mod_cast (by linarith : (((m ^ 2 / d₂ : ℕ) : ℤ) + d₂) ≤ ((m ^ 2 / d₁ : ℕ) : ℤ) + d₁)⟩

private lemma eq_oddTripleOfDivisor {n : ℕ} (hn : 1 < n) (hodd : Odd n) {t : ℤ × ℤ × ℤ}
    (ht : t ∈ triplesOfLeg n) :
    t = oddTripleOfDivisor n ((oddDivisorTripleEquiv hn hodd).symm ⟨t, ht⟩).1 := by
  let e := oddDivisorTripleEquiv hn hodd
  rw [← oddDivisorTripleEquiv_apply hn hodd (e.symm ⟨t, ht⟩)]
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)).symm

private lemma eq_evenTripleOfDivisor {n : ℕ} (hn : 2 < n) (heven : Even n) {t : ℤ × ℤ × ℤ}
    (ht : t ∈ triplesOfLeg n) :
    t = evenTripleOfDivisor n ((evenDivisorTripleEquiv hn heven).symm ⟨t, ht⟩).1 := by
  let e := evenDivisorTripleEquiv hn heven
  rw [← evenDivisorTripleEquiv_apply hn heven (e.symm ⟨t, ht⟩)]
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)).symm

/-- At `d = 1`, `oddTripleOfDivisor n 1` equals `(n, (n^2 - 1)/2, (n^2 + 1)/2)`. -/
theorem oddTripleOfDivisor_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    oddTripleOfDivisor n 1 = ((n : ℤ), ((n : ℤ) ^ 2 - 1) / 2, ((n : ℤ) ^ 2 + 1) / 2) := by
  have hn2_pos : 1 ≤ n ^ 2 := by nlinarith
  have h2s : 2 ∣ n ^ 2 - 1 := by
    simpa using two_dvd_div_sub_of_odd hodd (Nat.one_mem_divisors.mpr (pow_ne_zero 2 (by omega)))
  have h2a : 2 ∣ n ^ 2 + 1 := by
    simpa using two_dvd_div_add_of_odd hodd (Nat.one_mem_divisors.mpr (pow_ne_zero 2 (by omega)))
  rw [oddTripleOfDivisor_def, Nat.div_one, ← Nat.cast_pow n 2]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> omega

/-- For odd `n > 1`, `(n, (n^2 - 1)/2, (n^2 + 1)/2)` lies in `triplesOfLeg n`. -/
theorem odd_max_mem_triplesOfLeg {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    ((n : ℤ), ((n : ℤ) ^ 2 - 1) / 2, ((n : ℤ) ^ 2 + 1) / 2) ∈ triplesOfLeg n := by
  rw [← oddTripleOfDivisor_one hn hodd]
  exact oddTripleOfDivisor_mem_triplesOfLeg hn hodd
    (Nat.one_mem_divisors.mpr (pow_ne_zero 2 (by omega))) hn

/-- For odd `n > 1`, `(n^2 - 1)/2` and `(n^2 + 1)/2` bound `y` and `z` above. -/
theorem le_odd_max_of_mem_triplesOfLeg {n : ℕ} (hn : 1 < n) (hodd : Odd n) {t : ℤ × ℤ × ℤ}
    (ht : t ∈ triplesOfLeg n) :
    t.2.1 ≤ ((n : ℤ) ^ 2 - 1) / 2 ∧ t.2.2 ≤ ((n : ℤ) ^ 2 + 1) / 2 := by
  set d := (oddDivisorTripleEquiv hn hodd).symm ⟨t, ht⟩
  have hteq : t = oddTripleOfDivisor n d.1 := eq_oddTripleOfDivisor hn hodd ht
  obtain ⟨hsub, hadd⟩ := sq_div_add_antitone (Nat.one_mem_divisors.mpr (pow_ne_zero 2 (by omega)))
    d.2.1 (Nat.pos_of_mem_divisors d.2.1) d.2.2.le
  rw [Nat.div_one] at hsub hadd
  have hm1 : ((n : ℤ) ^ 2 - 1) / 2 = (oddTripleOfDivisor n 1).2.1 := by
    rw [oddTripleOfDivisor_one hn hodd]
  have hm2 : ((n : ℤ) ^ 2 + 1) / 2 = (oddTripleOfDivisor n 1).2.2 := by
    rw [oddTripleOfDivisor_one hn hodd]
  rw [hm1, hm2, hteq, oddTripleOfDivisor_def, oddTripleOfDivisor_def, Nat.div_one]
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- For odd `n > 1`, `oddTripleOfDivisor n (maxDivLt (n^2) n)` lies in `triplesOfLeg n`. -/
theorem odd_min_mem_triplesOfLeg {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    oddTripleOfDivisor n (maxDivLt (n ^ 2) n) ∈ triplesOfLeg n :=
  oddTripleOfDivisor_mem_triplesOfLeg hn hodd (maxDivLt_sq_mem hn).1 (maxDivLt_sq_mem hn).2

/-- For odd `n > 1`, `oddTripleOfDivisor n (maxDivLt (n^2) n)` achieves the minimum `y` and `z`. -/
theorem odd_min_le_of_mem_triplesOfLeg {n : ℕ} (hn : 1 < n) (hodd : Odd n) {t : ℤ × ℤ × ℤ}
    (ht : t ∈ triplesOfLeg n) :
    (oddTripleOfDivisor n (maxDivLt (n ^ 2) n)).2.1 ≤ t.2.1 ∧
      (oddTripleOfDivisor n (maxDivLt (n ^ 2) n)).2.2 ≤ t.2.2 := by
  set d := (oddDivisorTripleEquiv hn hodd).symm ⟨t, ht⟩
  have hteq : t = oddTripleOfDivisor n d.1 := eq_oddTripleOfDivisor hn hodd ht
  obtain ⟨hdmax_mem, hdmax_lt⟩ := maxDivLt_sq_mem hn
  obtain ⟨hsub, hadd⟩ := sq_div_add_antitone d.2.1 hdmax_mem (le_maxDivLt d.2.1 d.2.2) hdmax_lt.le
  rw [hteq, oddTripleOfDivisor_def, oddTripleOfDivisor_def]
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- At `d = 1`, `evenTripleOfDivisor n 1` equals `(n, (n/2)^2 - 1, (n/2)^2 + 1)`. -/
theorem evenTripleOfDivisor_one {n : ℕ} (hn : 2 < n) (heven : Even n) :
    evenTripleOfDivisor n 1 = ((n : ℤ), ((n : ℤ) / 2) ^ 2 - 1, ((n : ℤ) / 2) ^ 2 + 1) := by
  obtain ⟨hn_eq, _⟩ := even_half_mul_self (by omega) heven
  have hhalf_z : (n : ℤ) / 2 = ((n / 2 : ℕ) : ℤ) := by omega
  have hsq_pos : 1 ≤ (n / 2) ^ 2 := by nlinarith [show 1 ≤ n / 2 by omega]
  rw [evenTripleOfDivisor_def, Nat.div_one, hhalf_z, ← Nat.cast_pow (n / 2) 2]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> omega

/-- For even `n > 2`, `(n, (n/2)^2 - 1, (n/2)^2 + 1)` lies in `triplesOfLeg n`. -/
theorem even_max_mem_triplesOfLeg {n : ℕ} (hn : 2 < n) (heven : Even n) :
    ((n : ℤ), ((n : ℤ) / 2) ^ 2 - 1, ((n : ℤ) / 2) ^ 2 + 1) ∈ triplesOfLeg n := by
  rw [← evenTripleOfDivisor_one hn heven]
  exact evenTripleOfDivisor_mem_triplesOfLeg hn heven
    (Nat.one_mem_divisors.mpr (pow_ne_zero 2 (even_half_mul_self (by omega) heven).2))
    (by obtain ⟨k, rfl⟩ := heven; omega)

/-- For even `n > 2`, `(n/2)^2 - 1` and `(n/2)^2 + 1` bound `y` and `z` above. -/
theorem le_even_max_of_mem_triplesOfLeg {n : ℕ} (hn : 2 < n) (heven : Even n) {t : ℤ × ℤ × ℤ}
    (ht : t ∈ triplesOfLeg n) :
    t.2.1 ≤ ((n : ℤ) / 2) ^ 2 - 1 ∧ t.2.2 ≤ ((n : ℤ) / 2) ^ 2 + 1 := by
  set d := (evenDivisorTripleEquiv hn heven).symm ⟨t, ht⟩
  have hteq : t = evenTripleOfDivisor n d.1 := eq_evenTripleOfDivisor hn heven ht
  have h1mem : 1 ∈ ((n / 2) ^ 2).divisors :=
    Nat.one_mem_divisors.mpr (pow_ne_zero 2 (even_half_mul_self (by omega) heven).2)
  obtain ⟨hsub, hadd⟩ := sq_div_add_antitone h1mem d.2.1 (Nat.pos_of_mem_divisors d.2.1) d.2.2.le
  rw [Nat.div_one] at hsub hadd
  have hm1 : ((n : ℤ) / 2) ^ 2 - 1 = (evenTripleOfDivisor n 1).2.1 := by
    rw [evenTripleOfDivisor_one hn heven]
  have hm2 : ((n : ℤ) / 2) ^ 2 + 1 = (evenTripleOfDivisor n 1).2.2 := by
    rw [evenTripleOfDivisor_one hn heven]
  rw [hm1, hm2, hteq, evenTripleOfDivisor_def, evenTripleOfDivisor_def, Nat.div_one]
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- For even `n > 2`, `evenTripleOfDivisor n (maxDivLt ((n/2)^2) (n/2))` lies in `triplesOfLeg n`.
-/
theorem even_min_mem_triplesOfLeg {n : ℕ} (hn : 2 < n) (heven : Even n) :
    evenTripleOfDivisor n (maxDivLt ((n / 2) ^ 2) (n / 2)) ∈ triplesOfLeg n := by
  have hhalf_gt : 1 < n / 2 := by obtain ⟨k, rfl⟩ := heven; omega
  exact evenTripleOfDivisor_mem_triplesOfLeg hn heven
    (maxDivLt_sq_mem hhalf_gt).1 (maxDivLt_sq_mem hhalf_gt).2

/-- For even `n > 2`, `evenTripleOfDivisor n (maxDivLt ((n/2)^2) (n/2))` minimizes `y` and `z`. -/
theorem even_min_le_of_mem_triplesOfLeg {n : ℕ} (hn : 2 < n) (heven : Even n) {t : ℤ × ℤ × ℤ}
    (ht : t ∈ triplesOfLeg n) :
    (evenTripleOfDivisor n (maxDivLt ((n / 2) ^ 2) (n / 2))).2.1 ≤ t.2.1 ∧
      (evenTripleOfDivisor n (maxDivLt ((n / 2) ^ 2) (n / 2))).2.2 ≤ t.2.2 := by
  have hhalf_gt : 1 < n / 2 := by obtain ⟨k, rfl⟩ := heven; omega
  set d := (evenDivisorTripleEquiv hn heven).symm ⟨t, ht⟩
  have hteq : t = evenTripleOfDivisor n d.1 := eq_evenTripleOfDivisor hn heven ht
  obtain ⟨hdmax_mem, hdmax_lt⟩ := maxDivLt_sq_mem hhalf_gt
  obtain ⟨hsub, hadd⟩ := sq_div_add_antitone d.2.1 hdmax_mem (le_maxDivLt d.2.1 d.2.2) hdmax_lt.le
  rw [hteq, evenTripleOfDivisor_def, evenTripleOfDivisor_def]
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- For even `n > 2`, `maxDivLt ((n/2)^2) (n/2)` is strictly closer to `n / 2` than every other
divisor `d ≠ n / 2` of `(n/2)^2`. -/
theorem even_maxDivLt_closest {n : ℕ} (hn : 2 < n) (heven : Even n)
    {d : ℕ} (hd : d ∈ ((n / 2) ^ 2).divisors) (hdm : d ≠ n / 2)
    (hne : d ≠ maxDivLt ((n / 2) ^ 2) (n / 2)) :
    |(maxDivLt ((n / 2) ^ 2) (n / 2) : ℤ) - ((n / 2 : ℕ) : ℤ)| <
      |(d : ℤ) - ((n / 2 : ℕ) : ℤ)| :=
  maxDivLt_sq_closest (by obtain ⟨k, rfl⟩ := heven; omega) hd hdm hne

/-- The finite set of integer Euclid pairs `(k, l)` with `0 < l < k` and `2 * k * l = n`. -/
def euclidPairsOfLeg (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n).filter
    fun p ↦ p.2 < p.1 ∧ 2 * p.1 * p.2 = (n : ℤ)

/-- Defining formula for `euclidPairsOfLeg`. -/
theorem euclidPairsOfLeg_def (n : ℕ) : euclidPairsOfLeg n =
    (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n).filter
      fun p ↦ p.2 < p.1 ∧ 2 * p.1 * p.2 = (n : ℤ) := by rfl

/-- Membership in `euclidPairsOfLeg n`. -/
@[simp] theorem mem_euclidPairsOfLeg {n : ℕ} {p : ℤ × ℤ} :
    p ∈ euclidPairsOfLeg n ↔ 0 < p.2 ∧ p.2 < p.1 ∧ 2 * p.1 * p.2 = (n : ℤ) := by
  rw [euclidPairsOfLeg_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨_, _⟩, ⟨hl, _⟩⟩, hlk, heq⟩ ↦ ⟨by omega, hlk, heq⟩, fun ⟨hl, hlk, heq⟩ ↦ ?_⟩
  have hk_le : p.1 ≤ (n : ℤ) := by nlinarith
  exact ⟨⟨⟨by omega, hk_le⟩, ⟨by omega, by omega⟩⟩, hlk, heq⟩

/-- For `n = 120`, `(n / 2)^2 = 3600` has `45` divisors. -/
theorem card_divisors_3600 : (3600 : ℕ).divisors.card = 45 := by
  have h3600 : (3600 : ℕ) = 2 ^ 4 * (3 ^ 2 * 5 ^ 2) := by norm_num
  have hcop1 : Nat.Coprime (2 ^ 4) (3 ^ 2 * 5 ^ 2) := by decide
  have hcop2 : Nat.Coprime (3 ^ 2) (5 ^ 2) := by decide
  rw [h3600, hcop1.card_divisors_mul, hcop2.card_divisors_mul,
    Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow Nat.prime_three,
    Nat.divisors_prime_pow (by decide : Nat.Prime 5)]
  simp

/-- For `n = 120`, there are exactly `22` positive Pythagorean triples with first leg `120`. -/
theorem card_triplesOfLeg_120 : (triplesOfLeg 120).card = 22 := by
  rw [card_triplesOfLeg_of_even (by decide) (by decide)]; norm_num [card_divisors_3600]

private lemma coprime_3600_div_cases {d : ℕ} (hd : d ∣ 3600) (hd_lt : d < 60)
    (hcop : Nat.Coprime d (3600 / d)) : d = 1 ∨ d = 9 ∨ d = 16 ∨ d = 25 := by
  have hmul : d * (3600 / d) = 3600 := Nat.mul_div_cancel' hd
  have hd_pos := Nat.pos_of_dvd_of_pos hd (by decide)
  have split_pp : ∀ {p k : ℕ}, Nat.Prime p → p ^ k ∣ 3600 → p ^ k ∣ d ∨ Nat.Coprime d (p ^ k) :=
    fun {p k} hp hpk ↦ if hpd : p ∣ d then Or.inl (Nat.Coprime.dvd_of_dvd_mul_right
      ((hp.coprime_iff_not_dvd.mpr fun hq ↦ hp.not_dvd_one
        (hcop ▸ Nat.dvd_gcd hpd hq)).pow_left k) (by rwa [← hmul] at hpk))
    else Or.inr ((hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right k)
  rcases split_pp Nat.prime_two (k := 4) (by decide) with h2 | hc2 <;>
    rcases split_pp Nat.prime_three (k := 2) (by decide) with h3 | hc3 <;>
    rcases split_pp (by decide : Nat.Prime 5) (k := 2) (by decide) with h5 | hc5
  · exact absurd (Nat.le_of_dvd hd_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3))
      (by omega)
  · exact absurd (Nat.le_of_dvd hd_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3))
      (by omega)
  · exact absurd (Nat.le_of_dvd hd_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h5))
      (by omega)
  · exact Or.inr (Or.inr (Or.inl (Nat.dvd_antisymm ((hc3.mul_right hc5).dvd_of_dvd_mul_right
      (hd.trans (by decide : 3600 ∣ 2 ^ 4 * (3 ^ 2 * 5 ^ 2)))) h2)))
  · exact absurd (Nat.le_of_dvd hd_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h5))
      (by omega)
  · exact Or.inr (Or.inl (Nat.dvd_antisymm ((hc2.mul_right hc5).dvd_of_dvd_mul_right
      (hd.trans (by decide : 3600 ∣ 3 ^ 2 * (2 ^ 4 * 5 ^ 2)))) h3))
  · exact Or.inr (Or.inr (Or.inr (Nat.dvd_antisymm ((hc2.mul_right hc3).dvd_of_dvd_mul_right
      (hd.trans (by decide : 3600 ∣ 5 ^ 2 * (2 ^ 4 * 3 ^ 2)))) h5)))
  · exact Or.inl (Nat.dvd_one.mp (((hc2.mul_right hc3).mul_right hc5).dvd_of_dvd_mul_right
      (hd.trans (by decide : 3600 ∣ 1 * (2 ^ 4 * 3 ^ 2 * 5 ^ 2)))))

private lemma primitiveTriplesOfLeg_eq_of_eq {n : ℕ} (hn : n = 120) :
    primitiveTriplesOfLeg n =
      {(120, 3599, 3601), (120, 391, 409), (120, 209, 241), (120, 119, 169)} := by
  have hn_gt2 : 2 < n := by omega
  have heven : Even n := by rw [hn]; decide
  have hhalf : n / 2 = 60 := by omega
  have hsq : (n / 2) ^ 2 = 3600 := by rw [hhalf]; norm_num
  have hn_z : (n : ℤ) = 120 := by omega
  ext t; constructor
  · intro ht
    have ht_mem := primitiveTriplesOfLeg_subset n ht
    have ht_prim := ((mem_primitiveTriplesOfLeg (by omega)).mp ht).2
    let e := evenDivisorTripleEquiv hn_gt2 heven; let d := e.symm ⟨t, ht_mem⟩
    have hteq : t = evenTripleOfDivisor n d.1 := by
      rw [← evenDivisorTripleEquiv_apply hn_gt2 heven d]
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨t, ht_mem⟩)).symm
    set m : ℕ := d.1
    have hd_dvd : m ∣ 3600 := by rw [← hsq]; exact Nat.dvd_of_mem_divisors d.2.1
    have hd_lt : m < 60 := by rw [← hhalf]; exact d.2.2
    have hgcd : Nat.gcd 120 (3600 / m - m) = 1 := by
      have hg := ht_prim.gcd_legs; rw [hteq, evenTripleOfDivisor_def, hn_z, hsq] at hg
      simpa [Int.gcd] using hg
    have hcop : Nat.Coprime m (3600 / m) := by
      by_contra hnc; obtain ⟨p, hp, hpm, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow (n := 2)
        (hpm.trans (hd_dvd.trans (by decide : 3600 ∣ 120 ^ 2)))) (Nat.dvd_sub hpq hpm))
    rcases coprime_3600_div_cases hd_dvd hd_lt hcop with h | h | h | h <;>
      rw [hteq, evenTripleOfDivisor_def, hn_z, hsq, h] <;> simp
  · intro ht
    have hmem : ∀ b c : ℤ, 0 < b → 0 < c → (120 : ℤ) * 120 + b * b = c * c →
        Int.gcd 120 b = 1 → (120, b, c) ∈ primitiveTriplesOfLeg n := by
      intro b c hb hc hpy hg; rw [mem_primitiveTriplesOfLeg (by omega)]
      refine ⟨hn_z.symm, ?_, by omega, hb, hc, hg⟩
      change (120 : ℤ) * 120 + b * b = c * c; exact hpy
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hmem 3599 3601 (by decide) (by decide) (by norm_num) (by decide)
    · exact hmem 391 409 (by decide) (by decide) (by norm_num) (by decide)
    · exact hmem 209 241 (by decide) (by decide) (by norm_num) (by decide)
    · exact hmem 119 169 (by decide) (by decide) (by norm_num) (by decide)

/-- Explicit enumeration of the `4` positive primitive Pythagorean triples with leg `120`. -/
theorem primitiveTriplesOfLeg_120 : primitiveTriplesOfLeg 120 =
    {(120, 3599, 3601), (120, 391, 409), (120, 209, 241), (120, 119, 169)} :=
  primitiveTriplesOfLeg_eq_of_eq rfl

/-- For `n = 120`, exactly `4` of the `22` triples are primitive. -/
theorem card_primitiveTriplesOfLeg_120 : (primitiveTriplesOfLeg 120).card = 4 := by
  rw [primitiveTriplesOfLeg_120]; decide

/-- Explicit enumeration of the `6` integer Euclid pairs for `n = 120`. -/
theorem euclidPairsOfLeg_120 :
    euclidPairsOfLeg 120 = {(60, 1), (30, 2), (20, 3), (15, 4), (12, 5), (10, 6)} := by
  ext ⟨k, l⟩; rw [mem_euclidPairsOfLeg]
  constructor
  · rintro ⟨hl, hlk, heq⟩; dsimp only at hl hlk heq; norm_num at heq
    have hl2 : l * l < 60 := by nlinarith
    have hl_le : l ≤ 7 := by nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by linarith, rfl⟩
    · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, rfl⟩))))
    · have hk : (14 : ℤ) * k = 120 := by linarith
      omega
  · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num

/-- The integer Euclid method produces only `6` triples for `n = 120`. -/
theorem card_euclidPairsOfLeg_120 : (euclidPairsOfLeg 120).card = 6 := by
  rw [euclidPairsOfLeg_120]; decide

/-- Explicit enumeration of the `4` coprime opposite-parity Euclid pairs for `n = 120`. -/
theorem primitiveEuclidPairs_120 :
    ((euclidPairsOfLeg 120).filter fun p ↦ Int.gcd p.1 p.2 = 1 ∧ (p.1 + p.2) % 2 = 1) =
      {(60, 1), (20, 3), (15, 4), (12, 5)} := by
  rw [euclidPairsOfLeg_120]; decide

/-- Exactly `4` of the `6` integer Euclid pairs for `n = 120` are coprime of opposite parity. -/
theorem card_primitiveEuclidPairs_120 :
    ((euclidPairsOfLeg 120).filter fun p ↦ Int.gcd p.1 p.2 = 1 ∧ (p.1 + p.2) % 2 = 1).card = 4 := by
  rw [primitiveEuclidPairs_120]; decide

end Papers.arxiv_1711_02379

end
