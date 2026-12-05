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

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1711_02379.Triples

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination

/-!
# Representations of Integers as a Difference of Two Squares

Formalization of Sections 4.1 and 4.2 of Emil Asmaryan, *On the Generation of Pythagorean Triples
and Representation of Integers as a Difference of Two Squares* (`arXiv:1711.02379v1`).

## Main declarations

* `Papers.arxiv_1711_02379.diffSquaresOf`, `Papers.arxiv_1711_02379.diffSquaresNonnegOf`:
  finite sets of representations $n = k^2 - l^2$ with $k, l > 0$ (respectively $k > 0, l \ge 0$).
* `Papers.arxiv_1711_02379.oddDiffSquaresEquiv`,
  `Papers.arxiv_1711_02379.card_diffSquaresOf_of_odd_not_isSquare`,
  `Papers.arxiv_1711_02379.card_diffSquaresOf_of_odd_isSquare`:
  bijection, real formulas, triple bridge, and exact counting formulas for odd $n > 1$.
* `Papers.arxiv_1711_02379.exists_twice_sq_iff_pow_two_mul_odd_sq`,
  `Papers.arxiv_1711_02379.evenDiffSquaresEquiv`,
  `Papers.arxiv_1711_02379.card_even_twice_sq_divisors`,
  `Papers.arxiv_1711_02379.card_diffSquaresOf_of_even_not_isSquare`,
  `Papers.arxiv_1711_02379.card_diffSquaresOf_of_even_isSquare`,
  `Papers.arxiv_1711_02379.diffSquaresOf_eq_empty_of_not_four_dvd`:
  divisor characterization, bijection, real formulas, triple bridge, and exact counting formulas
  for even $n > 0$, including nonexistence when $4 \nmid n$.
* `Papers.arxiv_1711_02379.card_diffSquaresNonnegOf_of_isSquare`,
  `Papers.arxiv_1711_02379.card_diffSquaresNonnegOf_of_not_isSquare`:
  comparison with Nyblom's nonnegative-square count.
* `Papers.arxiv_1711_02379.diffSquaresOf_3465`,
  `Papers.arxiv_1711_02379.oddDiffDivisors_3465`,
  `Papers.arxiv_1711_02379.diffSquaresOf_900`,
  `Papers.arxiv_1711_02379.evenDiffDivisors_900`:
  worked examples for $n = 3465$ and $n = 900$.

## Source correspondence

* `Emil_Asmaryan.tex`: Section 4.1 (odd-integer square-difference
  representations, real-valued formulas, bridge to Pythagorean triples, and $n = 3465$) and Section
  4.2 (even-integer divisor characterization, bijection, real-valued formulas, triple bridge,
  counting formulas, $4 \nmid n$ nonexistence, Nyblom's $l \ge 0$ comparison, and $n = 900$).
-/

public section

namespace Papers.arxiv_1711_02379

/-! ### Section 1: Carriers for Representations as a Difference of Two Squares -/

/-- The finite set of pairs `(k, l)` of positive natural numbers with `k ^ 2 - l ^ 2 = n`. -/
def diffSquaresOf (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 ^ 2 = p.2 ^ 2 + n

/-- Defining formula for `diffSquaresOf`. -/
theorem diffSquaresOf_def (n : ℕ) :
    diffSquaresOf n = (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 ^ 2 = p.2 ^ 2 + n := by
  rfl

/-- There are no pairs `(k, l)` in `diffSquaresOf 0`. -/
@[simp] theorem diffSquaresOf_zero : diffSquaresOf 0 = ∅ := by decide

private lemma pos_diffSquares_bounds {n k l : ℕ} (hn : 0 < n) (hk : 0 < k)
    (heq : (k : ℤ) ^ 2 - (l : ℤ) ^ 2 = (n : ℤ)) : k ≤ n ∧ l ≤ n := by
  have hmul : ((k : ℤ) - l) * ((k : ℤ) + l) = (n : ℤ) := by linear_combination heq
  have hsum_pos : (0 : ℤ) < (k : ℤ) + l := by omega
  have hsub_pos : (0 : ℤ) < (k : ℤ) - l := by nlinarith
  have hsum_le : (k : ℤ) + l ≤ (n : ℤ) :=
    (le_mul_of_one_le_left hsum_pos.le (by omega)).trans_eq hmul
  exact ⟨by omega, by omega⟩

/-- Membership in `diffSquaresOf n` for `0 < n` characterizes positive representations
`k ^ 2 - l ^ 2 = n`. -/
@[simp] theorem mem_diffSquaresOf {n : ℕ} (hn : 0 < n) {p : ℕ × ℕ} :
    p ∈ diffSquaresOf n ↔ 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2 = (n : ℤ) := by
  rw [diffSquaresOf_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨hk1, _⟩, ⟨hl1, _⟩⟩, heq⟩ ↦ ⟨hk1, hl1, by zify at heq; linear_combination heq⟩,
    fun ⟨hk, hl, heq⟩ ↦ let ⟨h1, h2⟩ := pos_diffSquares_bounds hn hk heq
      ⟨⟨⟨hk, h1⟩, ⟨hl, h2⟩⟩, by zify; linear_combination heq⟩⟩

/-- Natural-number characterization of membership in `diffSquaresOf n` for `0 < n`. -/
theorem mem_diffSquaresOf_nat {n : ℕ} (hn : 0 < n) {p : ℕ × ℕ} :
    p ∈ diffSquaresOf n ↔ p.2 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 - p.2 ^ 2 = n := by
  rw [mem_diffSquaresOf hn]
  refine ⟨fun ⟨hk, hl, heq⟩ ↦ let hlt : p.2 < p.1 := by nlinarith
      ⟨hlt, hl, by zify [Nat.pow_le_pow_left hlt.le 2]; exact heq⟩,
    fun ⟨hlt, hl, heq⟩ ↦
      ⟨by omega, hl, by zify [Nat.pow_le_pow_left hlt.le 2] at heq; exact heq⟩⟩

/-- As a set, the image of `diffSquaresOf n` in `ℤ × ℤ` equals the unbounded set of positive
integer solutions `(k, l)` to `k ^ 2 - l ^ 2 = n`. -/
theorem coe_diffSquaresOf {n : ℕ} (hn : 0 < n) :
    (fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ))) '' (diffSquaresOf n : Set (ℕ × ℕ)) =
      {p : ℤ × ℤ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 - p.2 ^ 2 = (n : ℤ)} := by
  ext ⟨k, l⟩
  simp only [Set.mem_image, Finset.mem_coe, mem_diffSquaresOf hn, Set.mem_ofPred_eq, Prod.ext_iff]
  refine ⟨fun ⟨_, ⟨_, _, hab⟩, h1, h2⟩ ↦ ⟨by omega, by omega, by rw [← h1, ← h2]; exact hab⟩,
    fun ⟨hk, hl, heq⟩ ↦ ⟨(k.toNat, l.toNat), ⟨by omega, by omega,
      by rw [Int.toNat_of_nonneg hk.le, Int.toNat_of_nonneg hl.le]; exact heq⟩,
      by omega, by omega⟩⟩

/-- As a set in `ℕ × ℕ`, `diffSquaresOf n` equals the unbounded set of positive natural-number
solutions to `k ^ 2 - l ^ 2 = n`. -/
theorem coe_diffSquaresOf_nat {n : ℕ} (hn : 0 < n) :
    (diffSquaresOf n : Set (ℕ × ℕ)) =
      {p : ℕ × ℕ | p.2 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 - p.2 ^ 2 = n} := by
  ext p; exact mem_diffSquaresOf_nat hn

/-- The finite set of pairs `(k, l)` with `k > 0`, `l ≥ 0`, and `k ^ 2 - l ^ 2 = n`, modeling
Nyblom's nonnegative convention. -/
def diffSquaresNonnegOf (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 0 n).filter fun p ↦ p.1 ^ 2 = p.2 ^ 2 + n

/-- Defining formula for `diffSquaresNonnegOf`. -/
theorem diffSquaresNonnegOf_def (n : ℕ) :
    diffSquaresNonnegOf n =
      (Finset.Icc 1 n ×ˢ Finset.Icc 0 n).filter fun p ↦ p.1 ^ 2 = p.2 ^ 2 + n := by rfl

/-- There are no pairs `(k, l)` in `diffSquaresNonnegOf 0`. -/
@[simp] theorem diffSquaresNonnegOf_zero : diffSquaresNonnegOf 0 = ∅ := by decide

/-- Membership in `diffSquaresNonnegOf n` for `0 < n`. -/
@[simp] theorem mem_diffSquaresNonnegOf {n : ℕ} (hn : 0 < n) {p : ℕ × ℕ} :
    p ∈ diffSquaresNonnegOf n ↔ 0 < p.1 ∧ (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2 = (n : ℤ) := by
  rw [diffSquaresNonnegOf_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨hk1, _⟩, _⟩, heq⟩ ↦ ⟨hk1, by zify at heq; linear_combination heq⟩,
    fun ⟨hk, heq⟩ ↦ let ⟨h1, h2⟩ := pos_diffSquares_bounds hn hk heq
      ⟨⟨⟨hk, h1⟩, ⟨Nat.zero_le _, h2⟩⟩, by zify; linear_combination heq⟩⟩

/-- Every positive-square representation belongs to `diffSquaresNonnegOf n`. -/
theorem diffSquaresOf_subset_diffSquaresNonnegOf (n : ℕ) :
    diffSquaresOf n ⊆ diffSquaresNonnegOf n := by
  intro p hp
  rw [diffSquaresOf_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc] at hp
  rw [diffSquaresNonnegOf_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  exact ⟨⟨hp.1.1, ⟨Nat.zero_le _, hp.1.2.2⟩⟩, hp.2⟩

/-! ### Section 2: Odd Integers as a Difference of Two Squares -/

/-- For odd `n`, any pair `(k, l) ∈ diffSquaresOf n` has opposite parity. -/
theorem odd_diffSquares_parity {n : ℕ} (hodd : Odd n) {k l : ℕ}
    (hkl : (k, l) ∈ diffSquaresOf n) : (k + l) % 2 = 1 := by
  obtain ⟨_, _, heq⟩ := (mem_diffSquaresOf hodd.pos).mp hkl
  have hmul : ((k : ℤ) - l) * ((k : ℤ) + l) = (n : ℤ) := by linear_combination heq
  have hn_mod : (n : ℤ) % 2 = 1 := by obtain ⟨m, rfl⟩ := hodd; omega
  have hmod : (((k : ℤ) - l) * ((k : ℤ) + l)) % 2 = 1 := by rw [hmul, hn_mod]
  rw [Int.mul_emod] at hmod
  rcases Int.emod_two_eq_zero_or_one ((k : ℤ) + l) with h0 | h1
  · rw [h0] at hmod; simp at hmod
  · exact_mod_cast h1

private lemma sqrt_sq_of_isSquare {d : ℕ} (h : IsSquare d) : Nat.sqrt d ^ 2 = d := by
  obtain ⟨r, rfl⟩ := h.exists_sq; rw [Nat.sqrt_eq']

private lemma dvd_of_sq_dvd_sq {a b : ℕ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  by_cases ha : a = 0; · subst ha; simpa using h
  by_cases hb : b = 0; · subst hb; simp
  rw [← Nat.factorization_le_iff_dvd ha hb]; intro p
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)).mpr h p
  simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle; omega

private lemma odd_diffSquares_div_spec {n d : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hd : d ∈ (n ^ 2).divisors) (hdn : d < n) (hsq : IsSquare d) :
    let a := Nat.sqrt d
    0 < a ∧ a ^ 2 = d ∧ a ∣ n ∧ 2 * a ∣ n + d ∧ 2 * a ∣ n - d ∧
      ((n + d) / (2 * a), (n - d) / (2 * a)) ∈ diffSquaresOf n ∧
      ((n + d) / (2 * a) - (n - d) / (2 * a)) ^ 2 = d := by
  set a := Nat.sqrt d; have ha_sq : a ^ 2 = d := sqrt_sq_of_isSquare hsq
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, sq, zero_mul] at ha_sq; omega
  have hdvd_a : a ∣ n := dvd_of_sq_dvd_sq (ha_sq ▸ Nat.dvd_of_mem_divisors hd)
  set q := n / a; have hqn : a * q = n := Nat.mul_div_cancel' hdvd_a
  have ha_lt_q : a < q := by nlinarith [ha_sq, hqn]
  have ha_odd : Odd a := hodd.of_dvd_nat hdvd_a
  have hq_odd : Odd q := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hdvd_a)
  obtain ⟨k0, hk0⟩ := even_iff_two_dvd.mp (hq_odd.add_odd ha_odd)
  obtain ⟨l0, hl0⟩ := even_iff_two_dvd.mp (hq_odd.tsub_odd ha_odd)
  have hadd_eq : n + d = (2 * a) * k0 := by rw [← hqn, ← ha_sq, sq, ← mul_add, hk0]; ring
  have hsub_eq : n - d = (2 * a) * l0 := by
    have hmul : a * (q - a) = n - d := by rw [Nat.mul_sub_left_distrib, hqn, ← sq, ha_sq]
    rw [← hmul, hl0]; ring
  have hk_div : (n + d) / (2 * a) = k0 := Nat.div_eq_of_eq_mul_right (by positivity) hadd_eq
  have hl_div : (n - d) / (2 * a) = l0 := Nat.div_eq_of_eq_mul_right (by positivity) hsub_eq
  have hmem : (k0, l0) ∈ diffSquaresOf n := by
    rw [mem_diffSquaresOf (by omega)]; refine ⟨by omega, by omega, ?_⟩
    have : (k0 : ℤ) - l0 = a := by omega
    have : (k0 : ℤ) + l0 = q := by omega
    have : (a : ℤ) * q = n := by exact_mod_cast hqn
    nlinarith
  refine ⟨ha_pos, ha_sq, hdvd_a, ⟨k0, hadd_eq⟩, ⟨l0, hsub_eq⟩, ?_, ?_⟩
  · rwa [hk_div, hl_div]
  · rw [hk_div, hl_div, show k0 - l0 = a by omega, ha_sq]

private lemma odd_diffSquares_inv_spec {n : ℕ} (hn : 1 < n) {p : diffSquaresOf n} :
    let d := (p.1.1 - p.1.2) ^ 2
    d ∈ (n ^ 2).divisors ∧ d < n ∧ IsSquare d ∧ Nat.sqrt d = p.1.1 - p.1.2 ∧
      (n + d) / (2 * Nat.sqrt d) = p.1.1 ∧ (n - d) / (2 * Nat.sqrt d) = p.1.2 := by
  obtain ⟨hlt, hl_pos, heq⟩ := (mem_diffSquaresOf_nat (by omega)).mp p.2
  set k := p.1.1; set l := p.1.2; set a := k - l; set d := a ^ 2
  have ha_pos : 0 < a := by omega
  have hmul : a * (k + l) = n := by
    dsimp [a]; zify [hlt.le]; zify [Nat.pow_le_pow_left hlt.le 2] at heq; linear_combination heq
  have hd_mem : d ∈ (n ^ 2).divisors := Nat.mem_divisors.mpr
    ⟨by rw [← hmul, mul_pow]; exact dvd_mul_right _ _, pow_ne_zero 2 (by omega)⟩
  have hd_lt : d < n := by
    calc d = a * a := sq a
      _ < a * (k + l) := Nat.mul_lt_mul_of_pos_left (by omega) ha_pos
      _ = n := hmul
  have hsqrt : Nat.sqrt d = a := Nat.sqrt_eq' a
  have hadd : n + d = (2 * a) * k := by
    dsimp [d]; rw [← hmul, sq, ← mul_add, show k + l + a = 2 * k by omega]; ring
  have hsub : n - d = (2 * a) * l := by
    have h1 : a * (2 * l) = a * (k + l) - a * a := by
      rw [← Nat.mul_sub_left_distrib, show k + l - a = 2 * l by omega]
    rw [hmul, ← sq] at h1; dsimp [d]; rw [← h1]; ring
  refine ⟨hd_mem, hd_lt, ⟨a, sq a⟩, hsqrt,
    by rw [hsqrt]; exact Nat.div_eq_of_eq_mul_right (by positivity) hadd,
    by rw [hsqrt]; exact Nat.div_eq_of_eq_mul_right (by positivity) hsub⟩

/-- Explicit bijection between square divisors `d < n` of `n ^ 2` and positive representations
`(k, l) ∈ diffSquaresOf n` for odd `n > 1`. -/
def oddDiffSquaresEquiv {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    {d : ℕ // d ∈ (n ^ 2).divisors ∧ d < n ∧ IsSquare d} ≃ diffSquaresOf n where
  toFun d := ⟨((n + d.1) / (2 * Nat.sqrt d.1), (n - d.1) / (2 * Nat.sqrt d.1)),
    by exact (odd_diffSquares_div_spec hn hodd d.2.1 d.2.2.1 d.2.2.2).2.2.2.2.2.1⟩
  invFun p := ⟨(p.1.1 - p.1.2) ^ 2,
    by have h := odd_diffSquares_inv_spec hn (p := p); exact ⟨h.1, h.2.1, h.2.2.1⟩⟩
  left_inv d := by
    ext; exact (odd_diffSquares_div_spec hn hodd d.2.1 d.2.2.1 d.2.2.2).2.2.2.2.2.2
  right_inv p := by
    apply Subtype.ext; obtain ⟨_, _, _, _, h1, h2⟩ := odd_diffSquares_inv_spec hn (p := p)
    exact Prod.ext h1 h2

/-- Forward evaluation of `oddDiffSquaresEquiv`. -/
@[simp] theorem oddDiffSquaresEquiv_apply {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (d : {d : ℕ // d ∈ (n ^ 2).divisors ∧ d < n ∧ IsSquare d}) :
    (oddDiffSquaresEquiv hn hodd d : ℕ × ℕ) =
      ((n + d.1) / (2 * Nat.sqrt d.1), (n - d.1) / (2 * Nat.sqrt d.1)) := by rfl

/-- Inverse evaluation of `oddDiffSquaresEquiv`. -/
@[simp] theorem oddDiffSquaresEquiv_symm_apply_val {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (p : diffSquaresOf n) :
    ((oddDiffSquaresEquiv hn hodd).symm p).1 = (p.1.1 - p.1.2) ^ 2 := by rfl

/-- Real-valued coordinate formulas for the odd-integer representation via `Real.sqrt`. -/
theorem odd_diffSquares_real_formulas {n d : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hd : d ∈ (n ^ 2).divisors) (hdn : d < n) (hsq : IsSquare d) :
    (((n + d) / (2 * Nat.sqrt d) : ℕ) : ℝ) = ((n : ℝ) + d) / (2 * Real.sqrt d) ∧
      (((n - d) / (2 * Nat.sqrt d) : ℕ) : ℝ) = ((n : ℝ) - d) / (2 * Real.sqrt d) := by
  obtain ⟨_, ha_sq, _, hdvd_add, hdvd_sub, _, _⟩ := odd_diffSquares_div_spec hn hodd hd hdn hsq
  have hsqrt_r : Real.sqrt (d : ℝ) = (Nat.sqrt d : ℝ) := by
    rw [show (d : ℝ) = ((Nat.sqrt d : ℕ) : ℝ) ^ 2 by exact_mod_cast ha_sq.symm,
      Real.sqrt_sq (Nat.cast_nonneg _)]
  have hne : ((2 * Nat.sqrt d : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsqrt_r, show (2 : ℝ) * (Nat.sqrt d : ℝ) = ((2 * Nat.sqrt d : ℕ) : ℝ) by push_cast; rfl]
  refine ⟨by rw [eq_div_iff hne]; exact_mod_cast Nat.div_mul_cancel hdvd_add, by
    rw [eq_div_iff hne]
    have hmul : (((n - d) / (2 * Nat.sqrt d) : ℕ) : ℝ) * ((2 * Nat.sqrt d : ℕ) : ℝ) =
        ((n - d : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd_sub
    rw [Nat.cast_sub hdn.le] at hmul; push_cast at hmul ⊢; exact hmul⟩

/-- Real algebraic identity underlying the odd-integer square-difference formula. -/
theorem odd_diffSquares_real_identity {n d : ℝ} (hd : 0 < d) :
    ((n + d) / (2 * Real.sqrt d)) ^ 2 - ((n - d) / (2 * Real.sqrt d)) ^ 2 = n := by
  have hne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  field_simp; rw [Real.sq_sqrt hd.le]; ring

/-- Specialization of `odd_diffSquares_real_identity` to natural numbers `n` and `d > 0`. -/
theorem odd_diffSquares_real_eq {n d : ℕ} (hd : 0 < d) :
    (n : ℝ) = (((n : ℝ) + d) / (2 * Real.sqrt d)) ^ 2 - (((n : ℝ) - d) / (2 * Real.sqrt d)) ^ 2 :=
  (odd_diffSquares_real_identity (Nat.cast_pos.mpr hd)).symm

/-- Bridge to `Triples.lean`: for `n > 1`, `(n, 2 * k * l, k ^ 2 + l ^ 2)` equals
`oddTripleOfDivisor n ((k - l) ^ 2)`. -/
theorem odd_diffSquares_to_triple {n : ℕ} (hn : 1 < n) {k l : ℕ}
    (hkl : (k, l) ∈ diffSquaresOf n) :
    ((n : ℤ), 2 * (k : ℤ) * l, (k : ℤ) ^ 2 + l ^ 2) = oddTripleOfDivisor n ((k - l) ^ 2) := by
  obtain ⟨hlt, _, heq⟩ := (mem_diffSquaresOf_nat (by omega)).mp hkl
  set a := k - l; set d := a ^ 2
  have hmul : a * (k + l) = n := by
    dsimp [a]; zify [hlt.le]; zify [Nat.pow_le_pow_left hlt.le 2] at heq; linear_combination heq
  have hq : n ^ 2 / d = (k + l) ^ 2 :=
    Nat.div_eq_of_eq_mul_left (pow_pos (by omega : 0 < a) 2) (by dsimp [d]; rw [← hmul]; ring)
  have hsub_id : (k + l) ^ 2 - a ^ 2 = 4 * k * l := by
    dsimp [a]; zify [Nat.pow_le_pow_left (by omega : k - l ≤ k + l) 2, hlt.le]; ring
  have hadd_id : (k + l) ^ 2 + a ^ 2 = 2 * (k ^ 2 + l ^ 2) := by dsimp [a]; zify [hlt.le]; ring
  rw [oddTripleOfDivisor_def,
    show (n ^ 2 / d - d) / 2 = 2 * k * l by
      rw [hq]; dsimp [d]
      rw [hsub_id, show 4 * k * l = 2 * (2 * k * l) by ring, Nat.mul_div_cancel_left _ (by decide)],
    show (n ^ 2 / d + d) / 2 = k ^ 2 + l ^ 2 by
      rw [hq]; dsimp [d]; rw [hadd_id, Nat.mul_div_cancel_left _ (by decide)]]
  push_cast; rfl

/-- Bridge to `Triples.lean`: for odd `n > 1` and `(k, l) ∈ diffSquaresOf n`, the triple
`(n, 2 * k * l, k ^ 2 + l ^ 2)` belongs to `triplesOfLeg n`. -/
theorem odd_diffSquares_mem_triplesOfLeg {n : ℕ} (hn : 1 < n) (hodd : Odd n) {k l : ℕ}
    (hkl : (k, l) ∈ diffSquaresOf n) :
    ((n : ℤ), 2 * (k : ℤ) * l, (k : ℤ) ^ 2 + l ^ 2) ∈ triplesOfLeg n := by
  rw [odd_diffSquares_to_triple hn hkl]
  have hinv := odd_diffSquares_inv_spec hn (p := ⟨(k, l), hkl⟩)
  exact oddTripleOfDivisor_mem_triplesOfLeg hn hodd hinv.1 hinv.2.1

/-- Explicit equation `(k : ℤ) ^ 2 + l ^ 2 = (oddTripleOfDivisor n ((k - l) ^ 2)).2.2`. -/
theorem odd_diffSquares_sum_sq_eq {n : ℕ} (hn : 1 < n) {k l : ℕ}
    (hkl : (k, l) ∈ diffSquaresOf n) :
    (k : ℤ) ^ 2 + l ^ 2 = (oddTripleOfDivisor n ((k - l) ^ 2)).2.2 := by
  have h := congrArg (fun t : ℤ × ℤ × ℤ ↦ t.2.2) (odd_diffSquares_to_triple hn hkl)
  simpa using h

/-- Bijection between square divisors `d < n` of `n ^ 2` and divisors `a` of `n` with
`a ^ 2 < n`. -/
def oddSqDivisorsEquiv {n : ℕ} (hn : 0 < n) :
    {d : ℕ // d ∈ (n ^ 2).divisors ∧ d < n ∧ IsSquare d} ≃
      {a : ℕ // a ∈ n.divisors ∧ a ^ 2 < n} where
  toFun d := ⟨Nat.sqrt d.1, by
    obtain ⟨r, hr⟩ := d.2.2.2.exists_sq
    have hsq : Nat.sqrt d.1 ^ 2 = d.1 := by rw [hr, Nat.sqrt_eq']
    refine ⟨Nat.mem_divisors.mpr ⟨dvd_of_sq_dvd_sq ?_, hn.ne'⟩, by rw [hsq]; exact d.2.2.1⟩
    rw [hsq]; exact Nat.dvd_of_mem_divisors d.2.1⟩
  invFun a := ⟨a.1 ^ 2, by
    exact ⟨Nat.mem_divisors.mpr ⟨pow_dvd_pow_of_dvd (Nat.dvd_of_mem_divisors a.2.1) 2,
      pow_ne_zero 2 hn.ne'⟩, a.2.2, IsSquare.sq a.1⟩⟩
  left_inv d := by
    apply Subtype.ext; change Nat.sqrt d.1 ^ 2 = d.1
    obtain ⟨r, hr⟩ := d.2.2.2.exists_sq; rw [hr, Nat.sqrt_eq']
  right_inv a := Subtype.ext (Nat.sqrt_eq' a.1)

/-- Forward evaluation of `oddSqDivisorsEquiv`. -/
@[simp] theorem oddSqDivisorsEquiv_apply_val {n : ℕ} (hn : 0 < n)
    (d : {d : ℕ // d ∈ (n ^ 2).divisors ∧ d < n ∧ IsSquare d}) :
    (oddSqDivisorsEquiv hn d).1 = Nat.sqrt d.1 := by rfl

/-- Inverse evaluation of `oddSqDivisorsEquiv`. -/
@[simp] theorem oddSqDivisorsEquiv_symm_apply_val {n : ℕ} (hn : 0 < n)
    (a : {a : ℕ // a ∈ n.divisors ∧ a ^ 2 < n}) :
    ((oddSqDivisorsEquiv hn).symm a).1 = a.1 ^ 2 := by rfl

private lemma card_divisors_lt_eq_gt {n : ℕ} (hn : 0 < n) :
    (n.divisors.filter fun a ↦ a ^ 2 < n).card = (n.divisors.filter fun a ↦ n < a ^ 2).card := by
  refine Finset.card_bij (fun a _ ↦ n / a) ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_filter, Nat.mem_divisors] at ha ⊢
    have hmul : a * (n / a) = n := Nat.mul_div_cancel' ha.1.1
    exact ⟨⟨Nat.div_dvd_of_dvd ha.1.1, hn.ne'⟩, by nlinarith [ha.2, hmul]⟩
  · intro a1 ha1 a2 ha2 heq; rw [Finset.mem_filter, Nat.mem_divisors] at ha1 ha2
    have hq : 0 < n / a1 := Nat.div_pos (Nat.le_of_dvd hn ha1.1.1)
      (Nat.pos_of_dvd_of_pos ha1.1.1 hn)
    exact mul_right_cancel₀ hq.ne'
      ((Nat.mul_div_cancel' ha1.1.1).trans (heq ▸ (Nat.mul_div_cancel' ha2.1.1).symm))
  · intro b hb; rw [Finset.mem_filter, Nat.mem_divisors] at hb
    have hq_pos : 0 < n / b :=
      Nat.div_pos (Nat.le_of_dvd hn hb.1.1) (Nat.pos_of_dvd_of_pos hb.1.1 hn)
    have hmul : (n / b) * b = n := Nat.div_mul_cancel hb.1.1
    exact ⟨n / b, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hb.1.1, hn.ne'⟩,
      by nlinarith [hb.2, hmul]⟩,
      Nat.div_eq_of_eq_mul_left hq_pos (Nat.mul_div_cancel' hb.1.1).symm⟩

private lemma divisors_sq_split_card {n s : ℕ} (hn : 0 < n)
    (hs : ∀ a ∈ n.divisors, a ^ 2 = n ↔ a = s) :
    (n.divisors.erase s).card = 2 * (n.divisors.filter fun a ↦ a ^ 2 < n).card := by
  have hunion : n.divisors.erase s =
      (n.divisors.filter fun a ↦ a ^ 2 < n) ∪ (n.divisors.filter fun a ↦ n < a ^ 2) := by
    ext a; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hne, ha⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨ha, hlt⟩ ↦ ⟨fun h0 ↦ by have := (hs a ha).mpr h0; omega, ha⟩)
      (fun ⟨ha, hgt⟩ ↦ ⟨fun h0 ↦ by have := (hs a ha).mpr h0; omega, ha⟩)⟩
    rcases lt_trichotomy (a ^ 2) n with hlt | heq | hgt
    · exact Or.inl ⟨ha, hlt⟩
    · exact absurd ((hs a ha).mp heq) hne
    · exact Or.inr ⟨ha, hgt⟩
  have hdisj : Disjoint (n.divisors.filter fun a ↦ a ^ 2 < n)
      (n.divisors.filter fun a ↦ n < a ^ 2) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← card_divisors_lt_eq_gt hn]; ring

private lemma two_mul_card_divisors_filter_lt_of_not_isSquare {n : ℕ} (hn : 0 < n)
    (hnsq : ¬ IsSquare n) :
    n.divisors.card = 2 * (n.divisors.filter fun a ↦ a ^ 2 < n).card := by
  have hs : ∀ a ∈ n.divisors, a ^ 2 = n ↔ a = 0 := fun a ha ↦
    ⟨fun h ↦ absurd ⟨a, by rw [← h, sq]⟩ hnsq,
      fun h ↦ by subst h; simp only [Nat.mem_divisors, zero_dvd_iff] at ha; omega⟩
  rw [← divisors_sq_split_card hn hs, Finset.erase_eq_self.mpr (by simp [hn.ne'])]

private lemma two_mul_card_divisors_filter_lt_of_isSquare {n : ℕ} (hn : 0 < n) (hsq : IsSquare n) :
    n.divisors.card = 2 * (n.divisors.filter fun a ↦ a ^ 2 < n).card + 1 := by
  have hsq_eq := sqrt_sq_of_isSquare hsq
  have hs : ∀ a ∈ n.divisors, a ^ 2 = n ↔ a = Nat.sqrt n := fun a _ ↦
    ⟨fun h ↦ by nlinarith [hsq_eq], fun h ↦ by rw [h, hsq_eq]⟩
  have hmem : Nat.sqrt n ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨⟨Nat.sqrt n, by rw [← sq, hsq_eq]⟩, hn.ne'⟩
  rw [← divisors_sq_split_card hn hs, Finset.card_erase_add_one hmem]

private lemma card_diffSquaresOf_eq_card_divisors_sq_lt {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    (diffSquaresOf n).card = (n.divisors.filter fun a ↦ a ^ 2 < n).card := by
  let e := (oddSqDivisorsEquiv (by omega)).symm.trans (oddDiffSquaresEquiv hn hodd)
  exact Finset.card_bij (fun p hp ↦ (e.symm ⟨p, hp⟩).1)
    (fun p hp ↦ Finset.mem_filter.mpr (e.symm ⟨p, hp⟩).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
    (fun a ha ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      ⟨(e ⟨a, h1, h2⟩).1, (e ⟨a, h1, h2⟩).2, congrArg Subtype.val (e.left_inv ⟨a, h1, h2⟩)⟩)

/-- For odd nonsquare `n > 1`, `2 * (diffSquaresOf n).card = ∏ p, (v_p(n) + 1)`. -/
theorem two_mul_card_diffSquaresOf_of_odd_not_isSquare {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hnsq : ¬ IsSquare n) :
    2 * (diffSquaresOf n).card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [card_diffSquaresOf_eq_card_divisors_sq_lt hn hodd,
    ← two_mul_card_divisors_filter_lt_of_not_isSquare (by omega) hnsq,
    Nat.card_divisors (by omega)]

/-- Exact counting formula for `diffSquaresOf n` when `n > 1` is odd and nonsquare. -/
theorem card_diffSquaresOf_of_odd_not_isSquare {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hnsq : ¬ IsSquare n) :
    (diffSquaresOf n).card = (∏ p ∈ n.primeFactors, (n.factorization p + 1)) / 2 := by
  have h := two_mul_card_diffSquaresOf_of_odd_not_isSquare hn hodd hnsq; omega

/-- For odd square `n > 1`, `2 * (diffSquaresOf n).card + 1 = ∏ p, (v_p(n) + 1)`. -/
theorem two_mul_card_diffSquaresOf_of_odd_isSquare {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hsq : IsSquare n) :
    2 * (diffSquaresOf n).card + 1 = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [card_diffSquaresOf_eq_card_divisors_sq_lt hn hodd,
    ← two_mul_card_divisors_filter_lt_of_isSquare (by omega) hsq,
    Nat.card_divisors (by omega)]

/-- Exact counting formula for `diffSquaresOf n` when `n > 1` is an odd square. -/
theorem card_diffSquaresOf_of_odd_isSquare {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hsq : IsSquare n) :
    (diffSquaresOf n).card = ((∏ p ∈ n.primeFactors, (n.factorization p + 1)) - 1) / 2 := by
  have h := two_mul_card_diffSquaresOf_of_odd_isSquare hn hodd hsq; omega

/-! ### Section 3: Even Integers as a Difference of Two Squares -/

/-- Characterization of positive integers `d = 2 * m ^ 2` via odd prime-power form
`2 ^ (2 * a + 1) * (2 * b + 1) ^ (2 * c)`. -/
theorem exists_twice_sq_iff_pow_two_mul_odd_sq {d : ℕ} (hd : 0 < d) :
    (∃ m : ℕ, d = 2 * m ^ 2) ↔ ∃ a b c : ℕ, d = 2 ^ (2 * a + 1) * (2 * b + 1) ^ (2 * c) := by
  constructor
  · rintro ⟨m, rfl⟩
    have hm_ne : m ≠ 0 := by intro h0; subst h0; simp at hd
    set a := m.factorization 2; set u := ordCompl[2] m
    have hmul : 2 ^ a * u = m := Nat.ordProj_mul_ordCompl_eq_self m 2
    have hu_not2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hm_ne
    obtain ⟨b, hb⟩ := Nat.odd_iff.mpr (by omega : u % 2 = 1)
    exact ⟨a, b, 1, by rw [← hmul, hb]; ring⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨2 ^ a * (2 * b + 1) ^ c, by ring⟩

/-- Factorization characterization of positive integers `d = 2 * m ^ 2`. -/
theorem exists_twice_sq_iff_factorization {d : ℕ} (hd : 0 < d) :
    (∃ m : ℕ, d = 2 * m ^ 2) ↔ Odd (d.factorization 2) ∧ ∀ p ≠ 2, Even (d.factorization p) := by
  constructor
  · rintro ⟨m, rfl⟩
    have hm_ne : m ≠ 0 := fun h0 ↦ by subst h0; simp at hd
    have hfac : (2 * m ^ 2).factorization = (2 : ℕ).factorization + (m ^ 2).factorization :=
      Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hm_ne)
    refine ⟨?_, fun p hp2 ↦ ?_⟩
    · rw [hfac, Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ⟨m.factorization 2, by ring⟩
    · rw [hfac, Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization Nat.prime_two,
        Finsupp.single_eq_of_ne hp2, zero_add, Nat.factorization_pow, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      exact even_two_mul _
  · rintro ⟨h2, hp⟩
    have h2_pos : d.factorization 2 ≠ 0 := fun h0 ↦ (by decide : ¬ Odd 0) (h0 ▸ h2)
    set q := d / 2
    have hq_mul : 2 * q = d := Nat.mul_div_cancel' (Nat.dvd_of_factorization_pos h2_pos)
    have hq_ne : q ≠ 0 := by omega
    have hq_sq : IsSquare q := by
      rw [Nat.isSquare_iff_even_factorization]; intro p _
      have hadd : d.factorization p = (2 : ℕ).factorization p + q.factorization p := by
        conv_lhs => rw [← hq_mul]
        rw [Nat.factorization_mul two_ne_zero hq_ne, Finsupp.coe_add, Pi.add_apply]
      by_cases hp2 : p = 2
      · subst hp2; rw [Nat.Prime.factorization_self Nat.prime_two] at hadd
        obtain ⟨k, hk⟩ := h2; exact ⟨k, by omega⟩
      · rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hp2, zero_add] at hadd
        rw [← hadd]; exact hp p hp2
    obtain ⟨m, hm⟩ := hq_sq.exists_sq; exact ⟨m, by rw [← hq_mul, hm]⟩

/-- For even `n`, any pair `(k, l) ∈ diffSquaresOf n` has `k % 2 = l % 2` (same parity). -/
theorem even_diffSquares_parity {n : ℕ} (heven : Even n) {k l : ℕ}
    (hkl : (k, l) ∈ diffSquaresOf n) : k % 2 = l % 2 := by
  rw [diffSquaresOf_def, Finset.mem_filter] at hkl
  have heq := congrArg (· % 2) hkl.2; dsimp only at heq; obtain ⟨m, rfl⟩ := heven
  have h1 : k ^ 2 % 2 = k % 2 := by
    rw [sq, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  have h2 : l ^ 2 % 2 = l % 2 := by
    rw [sq, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h]
  rw [Nat.add_mod, show (m + m) % 2 = 0 by omega, add_zero, Nat.mod_mod] at heq; omega

private lemma dvd_of_twice_sq_dvd_sq {m r : ℕ} (h : 2 * m ^ 2 ∣ (2 * r) ^ 2) : m ∣ r := by
  by_cases hm : m = 0; · subst hm; simpa using h
  by_cases hr : r = 0; · subst hr; simp
  have hle : m ^ 2 ∣ 2 * r ^ 2 :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by convert h using 1; ring)
  rw [← Nat.factorization_le_iff_dvd hm hr]; intro p
  have hfp := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hm)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr))).mpr hle p
  rw [Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hr), Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_pow, Nat.factorization_pow] at hfp
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfp
  have h2p : (2 : ℕ).factorization p ≤ 1 := by
    rw [Nat.Prime.factorization Nat.prime_two]; by_cases h : p = 2 <;> simp [h]
  omega

private lemma even_diffSquares_div_spec {n d : ℕ} (hn : 0 < n) (heven : Even n)
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hdn : d < n / 2) (hm : ∃ m : ℕ, d = 2 * m ^ 2) :
    let a := Nat.sqrt (2 * d)
    0 < a ∧ a ^ 2 = 2 * d ∧ 2 * a ∣ n + 2 * d ∧ 2 * a ∣ n - 2 * d ∧
      ((n + 2 * d) / (2 * a), (n - 2 * d) / (2 * a)) ∈ diffSquaresOf n ∧
      ((n + 2 * d) / (2 * a) - (n - 2 * d) / (2 * a)) ^ 2 / 2 = d := by
  obtain ⟨m, rfl⟩ := hm; have hd_pos : 0 < 2 * m ^ 2 := Nat.pos_of_mem_divisors hd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hd_pos
  have hdvd : 2 * m ^ 2 ∣ (n / 2) ^ 2 := Nat.dvd_of_mem_divisors hd
  have h2_half : 2 ∣ n / 2 := Nat.prime_two.dvd_of_dvd_pow (dvd_trans ⟨m ^ 2, rfl⟩ hdvd)
  set r := n / 4; have hr_eq : 2 * r = n / 2 := by omega
  have hmr : m ∣ r := dvd_of_twice_sq_dvd_sq (hr_eq ▸ hdvd)
  set u := r / m; have hu_eq : m * u = r := Nat.mul_div_cancel' hmr
  have hn_eq : n = 4 * m * u := by
    calc n = 2 * (n / 2) := by obtain ⟨k, rfl⟩ := heven; omega
      _ = 4 * r := by rw [← hr_eq]; ring
      _ = 4 * m * u := by rw [← hu_eq]; ring
  have hhalf_eq : n / 2 = 2 * m * u := by
    rw [hn_eq, show 4 * m * u = 2 * (2 * m * u) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hm_lt_u : m < u := by nlinarith [hdn, hhalf_eq]
  have ha_sq : (2 * m) ^ 2 = 2 * (2 * m ^ 2) := by ring
  have hsqrt : Nat.sqrt (2 * (2 * m ^ 2)) = 2 * m := by rw [← ha_sq, Nat.sqrt_eq']
  have hadd_eq : n + 2 * (2 * m ^ 2) = (2 * (2 * m)) * (u + m) := by rw [hn_eq]; ring
  have hsub_eq : n - 2 * (2 * m ^ 2) = (2 * (2 * m)) * (u - m) := by
    have h1 : 4 * m * (u - m) = n - 2 * (2 * m ^ 2) := by
      rw [Nat.mul_sub_left_distrib, ← mul_assoc, ← hn_eq]; ring_nf
    rw [← h1]; ring
  have hk_div : (n + 2 * (2 * m ^ 2)) / (2 * (2 * m)) = u + m :=
    Nat.div_eq_of_eq_mul_right (by positivity) hadd_eq
  have hl_div : (n - 2 * (2 * m ^ 2)) / (2 * (2 * m)) = u - m :=
    Nat.div_eq_of_eq_mul_right (by positivity) hsub_eq
  have hmem : (u + m, u - m) ∈ diffSquaresOf n := by
    rw [mem_diffSquaresOf hn]; refine ⟨by omega, by omega, ?_⟩
    zify [hm_lt_u.le]; rw [hn_eq]; push_cast; ring
  have hback : ((u + m) - (u - m)) ^ 2 / 2 = 2 * m ^ 2 := by
    rw [show (u + m) - (u - m) = 2 * m by omega,
      show (2 * m) ^ 2 = 2 * (2 * m ^ 2) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [hsqrt]; refine ⟨by positivity, ha_sq, ⟨u + m, hadd_eq⟩, ⟨u - m, hsub_eq⟩, ?_, ?_⟩
  · rwa [hk_div, hl_div]
  · rwa [hk_div, hl_div]

private lemma even_diffSquares_coords {n k l : ℕ} (hn : 0 < n) (heven : Even n)
    (hkl : (k, l) ∈ diffSquaresOf n) :
    let m := (k - l) / 2; let u := (k + l) / 2
    0 < m ∧ m < u ∧ k = u + m ∧ l = u - m ∧ k - l = 2 * m ∧
      n = 4 * m * u ∧ n / 2 = 2 * m * u ∧ (k - l) ^ 2 / 2 = 2 * m ^ 2 := by
  obtain ⟨hlt, _, heq⟩ := (mem_diffSquaresOf_nat hn).mp hkl
  have hpar := even_diffSquares_parity heven hkl
  set m := (k - l) / 2; set u := (k + l) / 2
  have hkl_sub : k - l = 2 * m := by omega
  have hkl_add : k + l = 2 * u := by omega
  have hn_eq : n = 4 * m * u := by
    have hz : (k - l) * (k + l) = n := by
      zify [hlt.le]; zify [Nat.pow_le_pow_left hlt.le 2] at heq; linear_combination heq
    rw [hkl_sub, hkl_add] at hz; linarith
  exact ⟨by omega, by omega, by omega, by omega, hkl_sub, hn_eq,
    by rw [hn_eq, show 4 * m * u = 2 * (2 * m * u) by ring, Nat.mul_div_cancel_left _ (by decide)],
    by rw [hkl_sub, show (2 * m) ^ 2 = 2 * (2 * m ^ 2) by ring,
      Nat.mul_div_cancel_left _ (by decide)]⟩

private lemma even_diffSquares_inv_spec {n : ℕ} (hn : 0 < n) (heven : Even n)
    {p : diffSquaresOf n} :
    let d := (p.1.1 - p.1.2) ^ 2 / 2
    d ∈ ((n / 2) ^ 2).divisors ∧ d < n / 2 ∧ (∃ m : ℕ, d = 2 * m ^ 2) ∧
      Nat.sqrt (2 * d) = p.1.1 - p.1.2 ∧
      (n + 2 * d) / (2 * Nat.sqrt (2 * d)) = p.1.1 ∧
      (n - 2 * d) / (2 * Nat.sqrt (2 * d)) = p.1.2 := by
  obtain ⟨hm_pos, hm_lt_u, hk_eq, hl_eq, hkl_sub, hn_eq, hhalf_eq, hd_eq⟩ :=
    even_diffSquares_coords hn heven p.2
  set k := p.1.1; set l := p.1.2; set m := (k - l) / 2; set u := (k + l) / 2
  have hk_ne : n / 2 ≠ 0 := by obtain ⟨k0, rfl⟩ := heven; omega
  have hd_mem : 2 * m ^ 2 ∈ ((n / 2) ^ 2).divisors :=
    Nat.mem_divisors.mpr ⟨by rw [hhalf_eq]; exact ⟨2 * u ^ 2, by ring⟩, pow_ne_zero 2 hk_ne⟩
  have hsqrt : Nat.sqrt (2 * (2 * m ^ 2)) = 2 * m := by
    rw [show 2 * (2 * m ^ 2) = (2 * m) ^ 2 by ring, Nat.sqrt_eq']
  have hadd_eq : n + 2 * (2 * m ^ 2) = (2 * (2 * m)) * k := by rw [hn_eq, hk_eq]; ring
  have hsub_eq : n - 2 * (2 * m ^ 2) = (2 * (2 * m)) * l := by
    have h1 : 4 * m * l = n - 2 * (2 * m ^ 2) := by
      rw [hl_eq, Nat.mul_sub_left_distrib, ← hn_eq]; ring_nf
    rw [← h1]; ring
  rw [hd_eq]
  refine ⟨hd_mem, by rw [hhalf_eq]; nlinarith, ⟨m, rfl⟩, by rw [hsqrt, hkl_sub],
    by rw [hsqrt]; exact Nat.div_eq_of_eq_mul_right (by positivity) hadd_eq,
    by rw [hsqrt]; exact Nat.div_eq_of_eq_mul_right (by positivity) hsub_eq⟩

/-- Explicit bijection between divisors `d < n / 2` of `(n / 2) ^ 2` of the form `2 * m ^ 2` and
positive representations `(k, l) ∈ diffSquaresOf n` for even `n > 0`. -/
def evenDiffSquaresEquiv {n : ℕ} (hn : 0 < n) (heven : Even n) :
    {d : ℕ // d ∈ ((n / 2) ^ 2).divisors ∧ d < n / 2 ∧ ∃ m : ℕ, d = 2 * m ^ 2} ≃
      diffSquaresOf n where
  toFun d := ⟨((n + 2 * d.1) / (2 * Nat.sqrt (2 * d.1)),
      (n - 2 * d.1) / (2 * Nat.sqrt (2 * d.1))),
    by exact (even_diffSquares_div_spec hn heven d.2.1 d.2.2.1 d.2.2.2).2.2.2.2.1⟩
  invFun p := ⟨(p.1.1 - p.1.2) ^ 2 / 2,
    by have h := even_diffSquares_inv_spec hn heven (p := p); exact ⟨h.1, h.2.1, h.2.2.1⟩⟩
  left_inv d := by
    ext; exact (even_diffSquares_div_spec hn heven d.2.1 d.2.2.1 d.2.2.2).2.2.2.2.2
  right_inv p := by
    apply Subtype.ext; obtain ⟨_, _, _, _, h1, h2⟩ := even_diffSquares_inv_spec hn heven (p := p)
    exact Prod.ext h1 h2

/-- Forward evaluation of `evenDiffSquaresEquiv`. -/
@[simp] theorem evenDiffSquaresEquiv_apply {n : ℕ} (hn : 0 < n) (heven : Even n)
    (d : {d : ℕ // d ∈ ((n / 2) ^ 2).divisors ∧ d < n / 2 ∧ ∃ m : ℕ, d = 2 * m ^ 2}) :
    (evenDiffSquaresEquiv hn heven d : ℕ × ℕ) =
      ((n + 2 * d.1) / (2 * Nat.sqrt (2 * d.1)), (n - 2 * d.1) / (2 * Nat.sqrt (2 * d.1))) := by
  rfl

/-- Inverse evaluation of `evenDiffSquaresEquiv`. -/
@[simp] theorem evenDiffSquaresEquiv_symm_apply_val {n : ℕ} (hn : 0 < n) (heven : Even n)
    (p : diffSquaresOf n) :
    ((evenDiffSquaresEquiv hn heven).symm p).1 = (p.1.1 - p.1.2) ^ 2 / 2 := by
  rfl

/-- Real-valued coordinate formulas for the even-integer representation via `Real.sqrt`. -/
theorem even_diffSquares_real_formulas {n d : ℕ} (hn : 0 < n) (heven : Even n)
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hdn : d < n / 2) (hm : ∃ m : ℕ, d = 2 * m ^ 2) :
    (((n + 2 * d) / (2 * Nat.sqrt (2 * d)) : ℕ) : ℝ) =
        ((n : ℝ) + 2 * d) / (2 * Real.sqrt (2 * d)) ∧
      (((n - 2 * d) / (2 * Nat.sqrt (2 * d)) : ℕ) : ℝ) =
        ((n : ℝ) - 2 * d) / (2 * Real.sqrt (2 * d)) := by
  obtain ⟨_, ha_sq, hdvd_add, hdvd_sub, _, _⟩ := even_diffSquares_div_spec hn heven hd hdn hm
  have hsqrt_r : Real.sqrt (2 * (d : ℝ)) = (Nat.sqrt (2 * d) : ℝ) := by
    rw [show (2 : ℝ) * d = ((Nat.sqrt (2 * d) : ℕ) : ℝ) ^ 2 by exact_mod_cast ha_sq.symm,
      Real.sqrt_sq (Nat.cast_nonneg _)]
  have hne : ((2 * Nat.sqrt (2 * d) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsqrt_r, show (2 : ℝ) * (Nat.sqrt (2 * d) : ℝ) = ((2 * Nat.sqrt (2 * d) : ℕ) : ℝ) by
    push_cast; rfl]
  refine ⟨by rw [eq_div_iff hne]; exact_mod_cast Nat.div_mul_cancel hdvd_add, by
    rw [eq_div_iff hne]
    have hmul : (((n - 2 * d) / (2 * Nat.sqrt (2 * d)) : ℕ) : ℝ) *
        ((2 * Nat.sqrt (2 * d) : ℕ) : ℝ) = ((n - 2 * d : ℕ) : ℝ) :=
      by exact_mod_cast Nat.div_mul_cancel hdvd_sub
    rw [Nat.cast_sub (by omega)] at hmul; push_cast at hmul ⊢; exact hmul⟩

/-- Real algebraic identity underlying the even-integer square-difference formula. -/
theorem even_diffSquares_real_identity {n d : ℝ} (hd : 0 < d) :
    ((n + 2 * d) / (2 * Real.sqrt (2 * d))) ^ 2 -
      ((n - 2 * d) / (2 * Real.sqrt (2 * d))) ^ 2 = n := by
  have hne : Real.sqrt (2 * d) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp; rw [Real.sq_sqrt (by positivity)]; ring

/-- Specialization of `even_diffSquares_real_identity` to natural numbers `n` and `d > 0`. -/
theorem even_diffSquares_real_eq {n d : ℕ} (hd : 0 < d) :
    (n : ℝ) = (((n : ℝ) + 2 * d) / (2 * Real.sqrt (2 * d))) ^ 2 -
      (((n : ℝ) - 2 * d) / (2 * Real.sqrt (2 * d))) ^ 2 :=
  (even_diffSquares_real_identity (Nat.cast_pos.mpr hd)).symm

/-- Bridge to `Triples.lean`: for even `n > 2`, `(n, 2 * k * l, k ^ 2 + l ^ 2)` equals
`evenTripleOfDivisor n ((k - l) ^ 2 / 2)`. -/
theorem even_diffSquares_to_triple {n : ℕ} (hn : 2 < n) (heven : Even n) {k l : ℕ}
    (hkl : (k, l) ∈ diffSquaresOf n) :
    ((n : ℤ), 2 * (k : ℤ) * l, (k : ℤ) ^ 2 + l ^ 2) =
      evenTripleOfDivisor n ((k - l) ^ 2 / 2) := by
  obtain ⟨hm_pos, hm_lt_u, hk_eq, hl_eq, _, _, hhalf_eq, hd_eq⟩ :=
    even_diffSquares_coords (by omega) heven hkl
  set m := (k - l) / 2; set u := (k + l) / 2
  have hq : (n / 2) ^ 2 / (2 * m ^ 2) = 2 * u ^ 2 :=
    Nat.div_eq_of_eq_mul_left (by positivity) (by rw [hhalf_eq]; ring)
  have h2_le : 2 * m ^ 2 ≤ 2 * u ^ 2 := by nlinarith
  rw [evenTripleOfDivisor_def, hd_eq, hq,
    show 2 * u ^ 2 - 2 * m ^ 2 = 2 * k * l by rw [hk_eq, hl_eq]; zify [h2_le, hm_lt_u.le]; ring,
    show 2 * u ^ 2 + 2 * m ^ 2 = k ^ 2 + l ^ 2 by rw [hk_eq, hl_eq]; zify [hm_lt_u.le]; ring]
  push_cast; rfl

/-- Bridge to `Triples.lean`: for even `n > 2` and `(k, l) ∈ diffSquaresOf n`, the triple
`(n, 2 * k * l, k ^ 2 + l ^ 2)` belongs to `triplesOfLeg n`. -/
theorem even_diffSquares_mem_triplesOfLeg {n : ℕ} (hn : 2 < n) (heven : Even n) {k l : ℕ}
    (hkl : (k, l) ∈ diffSquaresOf n) :
    ((n : ℤ), 2 * (k : ℤ) * l, (k : ℤ) ^ 2 + l ^ 2) ∈ triplesOfLeg n := by
  rw [even_diffSquares_to_triple hn heven hkl]
  have hinv := even_diffSquares_inv_spec (by omega) heven (p := ⟨(k, l), hkl⟩)
  exact evenTripleOfDivisor_mem_triplesOfLeg hn heven hinv.1 hinv.2.1

private lemma oddPart_props {n : ℕ} (hn : 0 < n) (heven : Even n) :
    let u := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
    n / 2 = 2 ^ ((n / 2).factorization 2) * u ∧ Odd u ∧ u ≠ 0 ∧
      u.divisors.card = ∏ p ∈ n.primeFactors.erase 2, (n.factorization p + 1) := by
  set u := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
  have hk_ne : n / 2 ≠ 0 := by obtain ⟨k, rfl⟩ := heven; omega
  have hn_eq : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := heven; omega
  have hfac2 : (n / 2).factorization 2 = n.factorization 2 - 1 := by
    have hadd : n.factorization 2 = 1 + (n / 2).factorization 2 := by
      conv_lhs => rw [← hn_eq]
      rw [Nat.factorization_mul two_ne_zero hk_ne, Finsupp.coe_add, Pi.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
    omega
  have hhalf := half_eq_two_pow_mul_prod_primeFactors hn heven
  rw [← hfac2] at hhalf
  have hu_ne : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).ne_zero
  have hu_odd : Odd u := Finset.prod_induction _ (fun x ↦ Odd x)
    (fun _ _ ha hb ↦ ha.mul hb) odd_one fun p hp ↦
      ((Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).odd_of_ne_two
        (Finset.mem_erase.mp hp).1).pow
  have hu_ord : u = ordCompl[2] (n / 2) := by
    have h1 := Nat.ordProj_mul_ordCompl_eq_self (n / 2) 2
    conv_rhs at h1 => rw [hhalf]
    exact (mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h1).symm
  have hdiv_u : u.divisors.card = ∏ p ∈ n.primeFactors.erase 2, (n.factorization p + 1) := by
    rw [Nat.card_divisors hu_ne, hu_ord]
    have hsupp : (ordCompl[2] (n / 2)).primeFactors = n.primeFactors.erase 2 := by
      ext p; simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_erase]
      refine ⟨fun ⟨hp, hd, _⟩ ↦ ⟨fun hp2 ↦ ?_, hp,
          hd.trans ((Nat.ordCompl_dvd _ _).trans (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp heven))),
          hn.ne'⟩,
        fun ⟨hp2, hp, hd, _⟩ ↦ ⟨hp, ?_, (Nat.ordCompl_pos 2 hk_ne).ne'⟩⟩
      · subst hp2; exact Nat.not_dvd_ordCompl Nat.prime_two hk_ne hd
      · have hpk : p ∣ n / 2 :=
          ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left (by rwa [hn_eq])
        exact (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right _).dvd_of_dvd_mul_left
          (by rwa [Nat.ordProj_mul_ordCompl_eq_self (n / 2) 2])
    rw [hsupp]; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne hp2]
    conv_rhs => rw [← hn_eq]
    rw [Nat.factorization_mul two_ne_zero hk_ne, Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hp2, zero_add]
  exact ⟨hhalf, hu_odd, hu_ne, hdiv_u⟩

private lemma mem_filter_twice_sq {s : Finset ℕ} {d : ℕ} :
    d ∈ @Finset.filter ℕ (fun d ↦ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _) s ↔
      d ∈ s ∧ ∃ m : ℕ, d = 2 * m ^ 2 :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

private lemma mem_filter_lt_twice_sq {s : Finset ℕ} {b d : ℕ} :
    d ∈ @Finset.filter ℕ (fun d ↦ d < b ∧ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _) s ↔
      d ∈ s ∧ d < b ∧ ∃ m : ℕ, d = 2 * m ^ 2 :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- Exact count of divisors `d` of `(n / 2) ^ 2` of the form `2 * m ^ 2` for even `n > 0`. -/
theorem card_even_twice_sq_divisors {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (@Finset.filter ℕ (fun d ↦ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
        ((n / 2) ^ 2).divisors).card =
      (n / 2).factorization 2 * ∏ p ∈ n.primeFactors.erase 2, (n.factorization p + 1) := by
  set s1 := (n / 2).factorization 2; set u := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
  obtain ⟨hhalf, hu_odd, hu_ne, hdiv_u⟩ := oddPart_props hn heven
  have hk_ne : n / 2 ≠ 0 := by obtain ⟨k, rfl⟩ := heven; omega
  have hsq_half : (n / 2) ^ 2 = 2 ^ (2 * s1) * u ^ 2 := by
    rw [hhalf, mul_pow, ← pow_mul, mul_comm s1 2]
  have hbij : (@Finset.filter ℕ (fun d ↦ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
        ((n / 2) ^ 2).divisors).card = ((Finset.range s1) ×ˢ u.divisors).card := by
    refine Eq.symm (Finset.card_bij (fun p _ ↦ 2 ^ (2 * p.1 + 1) * p.2 ^ 2) ?_ ?_ ?_)
    · rintro ⟨a, b⟩ hp; rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp
      rw [mem_filter_twice_sq, Nat.mem_divisors]
      refine ⟨⟨?_, pow_ne_zero 2 hk_ne⟩, ⟨2 ^ a * b, by ring⟩⟩
      rw [hsq_half]; exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (pow_dvd_pow_of_dvd hp.2.1 2)
    · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at h1 h2
      have hne : ∀ {b : ℕ}, b ∣ u → ¬ 2 ∣ b ^ 2 ∧ b ≠ 0 := fun {b} hdvd ↦
        have ho : Odd b := hu_odd.of_dvd_nat hdvd
        ⟨fun h2 ↦ Nat.not_odd_iff_even.mpr
            (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow h2)) ho,
          fun h0 ↦ (by decide : ¬ Odd 0) (h0 ▸ ho)⟩
      have ⟨hnb1, hb1_ne⟩ := hne h1.2.1; have ⟨hnb2, hb2_ne⟩ := hne h2.2.1
      have h2f := congrArg (fun x ↦ x.factorization 2) heq
      rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero 2 hb1_ne),
        Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero 2 hb2_ne),
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        Nat.factorization_pow_self Nat.prime_two, Nat.factorization_pow_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd hnb1, Nat.factorization_eq_zero_of_not_dvd hnb2] at h2f
      have ha : a1 = a2 := by omega
      subst ha; exact Prod.ext rfl (by nlinarith [mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) heq])
    · intro d hd; rw [mem_filter_twice_sq, Nat.mem_divisors] at hd
      obtain ⟨⟨hd_dvd, _⟩, ⟨m, rfl⟩⟩ := hd
      have hm_ne : m ≠ 0 := fun h0 ↦ by subst h0; simp at hd_dvd; omega
      set a := m.factorization 2; set b := ordCompl[2] m
      have hd_form : 2 * m ^ 2 = 2 ^ (2 * a + 1) * b ^ 2 := by
        rw [← Nat.ordProj_mul_ordCompl_eq_self m 2]; ring
      rw [hd_form, hsq_half] at hd_dvd
      have hcop1 : Nat.Coprime (2 ^ (2 * a + 1)) (u ^ 2) :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h ↦ Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h) hu_odd)).pow_left _).pow_right
          _
      have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
        (hcop1.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hd_dvd))
      have hcop2 : Nat.Coprime (b ^ 2) (2 ^ (2 * s1)) :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_ordCompl Nat.prime_two hm_ne)).symm.pow_left 2).pow_right _
      refine ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Nat.mem_divisors.mpr ⟨dvd_of_sq_dvd_sq
          (hcop2.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left _ _) hd_dvd)), hu_ne⟩⟩,
        hd_form.symm⟩
  rw [hbij, Finset.card_product, Finset.card_range, hdiv_u]

private lemma even_twice_sq_div_compl {n d : ℕ} (hn : 0 < n) (heven : Even n)
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hm : ∃ m : ℕ, d = 2 * m ^ 2) :
    ((n / 2) ^ 2 / d) ∈ ((n / 2) ^ 2).divisors ∧ ∃ u : ℕ, (n / 2) ^ 2 / d = 2 * u ^ 2 := by
  obtain ⟨m, rfl⟩ := hm; have hk_ne : n / 2 ≠ 0 := by obtain ⟨k, rfl⟩ := heven; omega
  have hdvd : 2 * m ^ 2 ∣ (n / 2) ^ 2 := Nat.dvd_of_mem_divisors hd
  have h2_half : 2 ∣ n / 2 := Nat.prime_two.dvd_of_dvd_pow (dvd_trans ⟨m ^ 2, rfl⟩ hdvd)
  set r := n / 4; have hr_eq : 2 * r = n / 2 := by omega
  have hmr : m ∣ r := dvd_of_twice_sq_dvd_sq (hr_eq ▸ hdvd)
  set u := r / m; have hu_eq : m * u = r := Nat.mul_div_cancel' hmr
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun h0 ↦ by have := Nat.pos_of_mem_divisors hd; subst h0; simp at this
  exact ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, pow_ne_zero 2 hk_ne⟩,
    ⟨u, Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← hr_eq, ← hu_eq]; ring)⟩⟩

private lemma half_mem_twice_sq_iff_isSquare {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (n / 2 ∈ ((n / 2) ^ 2).divisors ∧ ∃ m : ℕ, n / 2 = 2 * m ^ 2) ↔ IsSquare n := by
  have hk_ne : n / 2 ≠ 0 := by obtain ⟨k, rfl⟩ := heven; omega
  have hn_eq : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := heven; omega
  constructor
  · rintro ⟨_, m, hm⟩; exact ⟨2 * m, by rw [← hn_eq, hm]; ring⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (by rw [sq]; exact even_iff_two_dvd.mp heven)
    refine ⟨Nat.mem_divisors.mpr ⟨dvd_pow_self _ two_ne_zero, pow_ne_zero 2 hk_ne⟩, ⟨m, ?_⟩⟩
    rw [show 2 * m * (2 * m) = 2 * (2 * m ^ 2) by ring, Nat.mul_div_cancel_left _ (by decide)]

private lemma card_even_twice_sq_lt_eq_gt {n : ℕ} (hn : 0 < n) (heven : Even n) :
    let S := @Finset.filter ℕ (fun d ↦ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
      ((n / 2) ^ 2).divisors
    (S.filter (· < n / 2)).card = (S.filter (n / 2 < ·)).card := by
  set S := @Finset.filter ℕ (fun d ↦ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
    ((n / 2) ^ 2).divisors
  have hk_pos : 0 < n / 2 := by obtain ⟨k, rfl⟩ := heven; omega
  refine Finset.card_bij (fun d _ ↦ (n / 2) ^ 2 / d) ?_ ?_ ?_
  · intro d hd; rw [Finset.mem_filter, mem_filter_twice_sq] at hd ⊢
    obtain ⟨hc1, hc2⟩ := even_twice_sq_div_compl hn heven hd.1.1 hd.1.2
    have hmul : d * ((n / 2) ^ 2 / d) = (n / 2) * (n / 2) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd.1.1), sq]
    exact ⟨⟨hc1, hc2⟩, by nlinarith [hd.2, hmul]⟩
  · intro d1 hd1 d2 hd2 heq; rw [Finset.mem_filter, mem_filter_twice_sq] at hd1 hd2
    have hq : 0 < (n / 2) ^ 2 / d1 := Nat.div_pos
      (Nat.le_of_dvd (pow_pos hk_pos 2) (Nat.dvd_of_mem_divisors hd1.1.1))
      (Nat.pos_of_mem_divisors hd1.1.1)
    exact mul_right_cancel₀ hq.ne' ((Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd1.1.1)).trans
      (heq ▸ (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd2.1.1)).symm))
  · intro e he; rw [Finset.mem_filter, mem_filter_twice_sq] at he
    obtain ⟨hc1, hc2⟩ := even_twice_sq_div_compl hn heven he.1.1 he.1.2
    have he_dvd := Nat.dvd_of_mem_divisors he.1.1
    have hq_pos : 0 < (n / 2) ^ 2 / e :=
      Nat.div_pos (Nat.le_of_dvd (pow_pos hk_pos 2) he_dvd) (Nat.pos_of_mem_divisors he.1.1)
    have hmul : ((n / 2) ^ 2 / e) * e = (n / 2) * (n / 2) := by rw [Nat.div_mul_cancel he_dvd, sq]
    exact ⟨(n / 2) ^ 2 / e, Finset.mem_filter.mpr ⟨mem_filter_twice_sq.mpr ⟨hc1, hc2⟩,
      by nlinarith [he.2, hmul]⟩,
      Nat.div_eq_of_eq_mul_left hq_pos (Nat.mul_div_cancel' he_dvd).symm⟩

private lemma card_diffSquaresOf_even_eq_filter {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (diffSquaresOf n).card =
      ((@Finset.filter ℕ (fun d ↦ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
        ((n / 2) ^ 2).divisors).filter (· < n / 2)).card := by
  let e := evenDiffSquaresEquiv hn heven
  exact Finset.card_bij (fun p hp ↦ (e.symm ⟨p, hp⟩).1)
    (fun p hp ↦ let h2 := (e.symm ⟨p, hp⟩).2
      Finset.mem_filter.mpr ⟨mem_filter_twice_sq.mpr ⟨h2.1, h2.2.2⟩, h2.2.1⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
    (fun d hd ↦ by
      rw [Finset.mem_filter, mem_filter_twice_sq] at hd
      exact ⟨(e ⟨d, hd.1.1, hd.2, hd.1.2⟩).1, (e ⟨d, hd.1.1, hd.2, hd.1.2⟩).2,
        congrArg Subtype.val (e.left_inv ⟨d, hd.1.1, hd.2, hd.1.2⟩)⟩)

private lemma twice_sq_split_card {n : ℕ} (hn : 0 < n) (heven : Even n) :
    let S := @Finset.filter ℕ (fun d ↦ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
      ((n / 2) ^ 2).divisors
    (S.erase (n / 2)).card = 2 * (S.filter (· < n / 2)).card := by
  set S := @Finset.filter ℕ (fun d ↦ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
    ((n / 2) ^ 2).divisors
  have hunion : S.erase (n / 2) = S.filter (· < n / 2) ∪ S.filter (n / 2 < ·) := by
    ext d; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hne, hd⟩ ↦ lt_trichotomy d (n / 2) |>.elim (fun h ↦ Or.inl ⟨hd, h⟩)
        (fun h ↦ h.elim (fun heq ↦ (hne heq).elim) (fun h ↦ Or.inr ⟨hd, h⟩)),
      fun h ↦ h.elim (fun ⟨hd, hlt⟩ ↦ ⟨by omega, hd⟩) (fun ⟨hd, hgt⟩ ↦ ⟨by omega, hd⟩)⟩
  have hdisj : Disjoint (S.filter (· < n / 2)) (S.filter (n / 2 < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
  dsimp only
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← card_even_twice_sq_lt_eq_gt hn heven]
  ring

/-- For even nonsquare `n > 0`, `2 * (diffSquaresOf n).card = s1 * ∏_{p ≠ 2} (v_p(n) + 1)`. -/
theorem two_mul_card_diffSquaresOf_of_even_not_isSquare {n : ℕ} (hn : 0 < n) (heven : Even n)
    (hnsq : ¬ IsSquare n) :
    2 * (diffSquaresOf n).card =
      (n / 2).factorization 2 * ∏ p ∈ n.primeFactors.erase 2, (n.factorization p + 1) := by
  have hnot : n / 2 ∉ @Finset.filter ℕ (fun d ↦ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
      ((n / 2) ^ 2).divisors := fun h ↦
    hnsq ((half_mem_twice_sq_iff_isSquare hn heven).mp (mem_filter_twice_sq.mp h))
  rw [card_diffSquaresOf_even_eq_filter hn heven, ← twice_sq_split_card hn heven,
    Finset.erase_eq_self.mpr hnot]
  exact card_even_twice_sq_divisors hn heven

/-- Exact counting formula for `diffSquaresOf n` when `n > 0` is even and nonsquare. -/
theorem card_diffSquaresOf_of_even_not_isSquare {n : ℕ} (hn : 0 < n) (heven : Even n)
    (hnsq : ¬ IsSquare n) :
    (diffSquaresOf n).card =
      ((n / 2).factorization 2 * ∏ p ∈ n.primeFactors.erase 2, (n.factorization p + 1)) / 2 := by
  have h := two_mul_card_diffSquaresOf_of_even_not_isSquare hn heven hnsq; omega

/-- For even square `n > 0`, `2 * (diffSquaresOf n).card + 1 = s1 * ∏_{p ≠ 2} (v_p(n) + 1)`. -/
theorem two_mul_card_diffSquaresOf_of_even_isSquare {n : ℕ} (hn : 0 < n) (heven : Even n)
    (hsq : IsSquare n) :
    2 * (diffSquaresOf n).card + 1 =
      (n / 2).factorization 2 * ∏ p ∈ n.primeFactors.erase 2, (n.factorization p + 1) := by
  have hmem : n / 2 ∈ @Finset.filter ℕ (fun d ↦ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
      ((n / 2) ^ 2).divisors :=
    mem_filter_twice_sq.mpr ((half_mem_twice_sq_iff_isSquare hn heven).mpr hsq)
  rw [card_diffSquaresOf_even_eq_filter hn heven, ← twice_sq_split_card hn heven,
    Finset.card_erase_add_one hmem]
  exact card_even_twice_sq_divisors hn heven

/-- Exact counting formula for `diffSquaresOf n` when `n > 0` is an even square. -/
theorem card_diffSquaresOf_of_even_isSquare {n : ℕ} (hn : 0 < n) (heven : Even n)
    (hsq : IsSquare n) :
    (diffSquaresOf n).card =
      ((n / 2).factorization 2 *
        ∏ p ∈ n.primeFactors.erase 2, (n.factorization p + 1) - 1) / 2 := by
  have h := two_mul_card_diffSquaresOf_of_even_isSquare hn heven hsq; omega

/-- An even integer not divisible by `4` has no representations as a difference of two squares. -/
theorem diffSquaresOf_eq_empty_of_not_four_dvd {n : ℕ} (heven : Even n) (h4 : ¬ 4 ∣ n) :
    diffSquaresOf n = ∅ := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ h4 (h0 ▸ ⟨0, rfl⟩)
  have hnsq : ¬ IsSquare n := fun ⟨r, hr⟩ ↦ by
    obtain ⟨m, rfl⟩ :=
      Nat.prime_two.dvd_of_dvd_pow (by rw [sq, ← hr]; exact even_iff_two_dvd.mp heven)
    exact h4 ⟨m * m, by rw [hr]; ring⟩
  have hk_odd : Odd (n / 2) := by
    obtain ⟨k, rfl⟩ := heven; rw [Nat.odd_iff]; by_contra h0; exact h4 ⟨k / 2, by omega⟩
  have hfac0 : (n / 2).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h2 ↦
    Nat.not_even_iff_odd.mpr hk_odd (even_iff_two_dvd.mpr h2)
  exact Finset.card_eq_zero.mp (by
    rw [card_diffSquaresOf_of_even_not_isSquare hn_pos heven hnsq, hfac0, zero_mul, Nat.zero_div])

/-- Nyblom comparison for square `n > 0`: `diffSquaresNonnegOf n` inserts `(Nat.sqrt n, 0)`. -/
theorem diffSquaresNonnegOf_eq_insert_of_isSquare {n : ℕ} (hn : 0 < n) (hsq : IsSquare n) :
    diffSquaresNonnegOf n = insert (Nat.sqrt n, 0) (diffSquaresOf n) := by
  have hsqrt_sq : Nat.sqrt n ^ 2 = n := sqrt_sq_of_isSquare hsq
  have hsqrt_z : (Nat.sqrt n : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hsqrt_sq
  have hsqrt_pos : 0 < Nat.sqrt n :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, sq, zero_mul] at hsqrt_sq; omega
  ext ⟨k, l⟩
  simp only [Finset.mem_insert, Prod.mk.injEq, mem_diffSquaresNonnegOf hn, mem_diffSquaresOf hn]
  constructor
  · rintro ⟨hk, heq⟩; rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · left; refine ⟨?_, rfl⟩
      have hk2 : k ^ 2 = Nat.sqrt n ^ 2 := by
        zify; rw [hsqrt_z]; linear_combination (by simpa using heq : (k : ℤ) ^ 2 - (0 : ℤ) ^ 2 = n)
      nlinarith
    · exact Or.inr ⟨hk, hl_pos, heq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hk, _, heq⟩)
    · exact ⟨hsqrt_pos, by rw [hsqrt_z]; ring⟩
    · exact ⟨hk, heq⟩

/-- Nyblom comparison for nonsquare `n > 0`: `diffSquaresNonnegOf n = diffSquaresOf n`. -/
theorem diffSquaresNonnegOf_eq_of_not_isSquare {n : ℕ} (hn : 0 < n) (hnsq : ¬ IsSquare n) :
    diffSquaresNonnegOf n = diffSquaresOf n := by
  ext ⟨k, l⟩; simp only [mem_diffSquaresNonnegOf hn, mem_diffSquaresOf hn]
  refine ⟨fun ⟨hk, heq⟩ ↦ ⟨hk, Nat.pos_of_ne_zero fun hl0 ↦ ?_, heq⟩,
    fun ⟨hk, _, heq⟩ ↦ ⟨hk, heq⟩⟩
  subst hl0; have hk_z : (k : ℤ) ^ 2 = (n : ℤ) := by simpa using heq
  exact hnsq ⟨k, by exact_mod_cast (by simpa [sq] using hk_z.symm : (n : ℤ) = (k : ℤ) * k)⟩

/-- Nyblom cardinality comparison for square `n > 0`: `diffSquaresNonnegOf n` has one extra
representation `(Nat.sqrt n, 0)`. -/
theorem card_diffSquaresNonnegOf_of_isSquare {n : ℕ} (hn : 0 < n) (hsq : IsSquare n) :
    (diffSquaresNonnegOf n).card = (diffSquaresOf n).card + 1 := by
  rw [diffSquaresNonnegOf_eq_insert_of_isSquare hn hsq, Finset.card_insert_of_notMem]
  intro hmem; exact (by decide : ¬ 0 < 0) ((mem_diffSquaresOf hn).mp hmem).2.1

/-- Nyblom cardinality comparison for nonsquare `n > 0`: both sets have equal cardinality. -/
theorem card_diffSquaresNonnegOf_of_not_isSquare {n : ℕ} (hn : 0 < n) (hnsq : ¬ IsSquare n) :
    (diffSquaresNonnegOf n).card = (diffSquaresOf n).card := by
  rw [diffSquaresNonnegOf_eq_of_not_isSquare hn hnsq]

/-! ### Section 4: Worked Examples (`n = 3465` and `n = 900`) -/

private lemma oddDiffDivisors_eq_image {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    ((n ^ 2).divisors.filter fun d ↦ d < n ∧ IsSquare d) =
      (diffSquaresOf n).image (fun p ↦ (p.1 - p.2) ^ 2) := by
  let e := oddDiffSquaresEquiv hn hodd; ext d; simp only [Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨hd1, hd2, hd3⟩ ↦ ⟨(e ⟨d, hd1, hd2, hd3⟩).1, (e ⟨d, hd1, hd2, hd3⟩).2,
      congrArg Subtype.val (e.left_inv ⟨d, hd1, hd2, hd3⟩)⟩,
    fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ let h := (e.symm ⟨p, hp⟩).2; ⟨h.1, h.2.1, h.2.2⟩⟩

private lemma evenDiffDivisors_eq_image {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (@Finset.filter ℕ (fun d ↦ d < n / 2 ∧ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
        ((n / 2) ^ 2).divisors) =
      (diffSquaresOf n).image (fun p ↦ (p.1 - p.2) ^ 2 / 2) := by
  let e := evenDiffSquaresEquiv hn heven
  ext d; simp only [mem_filter_lt_twice_sq, Finset.mem_image]
  exact ⟨fun ⟨hd1, hd2, hd3⟩ ↦ ⟨(e ⟨d, hd1, hd2, hd3⟩).1, (e ⟨d, hd1, hd2, hd3⟩).2,
      congrArg Subtype.val (e.left_inv ⟨d, hd1, hd2, hd3⟩)⟩,
    fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ let h := (e.symm ⟨p, hp⟩).2; ⟨h.1, h.2.1, h.2.2⟩⟩

private lemma card_divisors_3465 : (3465 : ℕ).divisors.card = 24 := by
  rw [show (3465 : ℕ) = 3 ^ 2 * (5 * (7 * 11)) by norm_num,
    (by decide : Nat.Coprime (3 ^ 2) (5 * (7 * 11))).card_divisors_mul,
    (by decide : Nat.Coprime 5 (7 * 11)).card_divisors_mul,
    (by decide : Nat.Coprime 7 11).card_divisors_mul, Nat.divisors_prime_pow Nat.prime_three,
    Nat.Prime.divisors (by decide : Nat.Prime 5), Nat.Prime.divisors (by decide : Nat.Prime 7),
    Nat.Prime.divisors (by decide : Nat.Prime 11)]
  simp

/-- For `n = 3465`, there are `12` positive representations `k ^ 2 - l ^ 2 = 3465`. -/
theorem card_diffSquaresOf_3465 : (diffSquaresOf 3465).card = 12 := by
  have hnsq : ¬ IsSquare 3465 := fun ⟨r, hr⟩ ↦ by
    have : 58 < r := by nlinarith
    have : r < 59 := by nlinarith
    omega
  rw [card_diffSquaresOf_of_odd_not_isSquare (by decide) (by decide) hnsq,
    ← Nat.card_divisors (by decide : 3465 ≠ 0), card_divisors_3465]

/-- Exact enumeration of all `12` positive pairs `(k, l)` with `k ^ 2 - l ^ 2 = 3465`. -/
theorem diffSquaresOf_3465 :
    diffSquaresOf 3465 = {(1733, 1732), (579, 576), (349, 344), (251, 244), (197, 188),
      (163, 152), (123, 108), (93, 72), (69, 36), (67, 32), (61, 16), (59, 4)} := by
  refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_diffSquaresOf_3465]; decide)).symm
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [mem_diffSquaresOf_nat (by decide)]; norm_num

/-- Exact enumeration of the `12` square divisors `d < 3465` of `3465 ^ 2`. -/
theorem oddDiffDivisors_3465 :
    ((3465 ^ 2).divisors.filter fun d ↦ d < 3465 ∧ IsSquare d) =
      {1, 9, 25, 49, 81, 121, 225, 441, 1089, 1225, 2025, 3025} := by
  rw [oddDiffDivisors_eq_image (by decide) (by decide), diffSquaresOf_3465]; decide

private lemma prod_erase_two_900 :
    (900 / 2).factorization 2 *
      ∏ p ∈ (900 : ℕ).primeFactors.erase 2, ((900 : ℕ).factorization p + 1) = 9 := by
  have h450_fac2 : (900 / 2).factorization 2 = 1 := by
    rw [show (900 / 2 : ℕ) = 2 * 225 by norm_num, Nat.factorization_mul two_ne_zero (by decide),
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 225)]
  have h2_900 : (900 : ℕ) = 2 ^ 2 * (3 ^ 2 * 5 ^ 2) := by norm_num
  have hpf900 : (900 : ℕ).primeFactors = {2, 3, 5} := by
    rw [h2_900, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_pow 2 two_ne_zero,
      Nat.primeFactors_pow 3 two_ne_zero, Nat.primeFactors_pow 5 two_ne_zero,
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three,
      Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
    ext p; simp; tauto
  have hfac : ∀ {p : ℕ}, p ∈ ({3, 5} : Finset ℕ) → (900 : ℕ).factorization p = 2 := fun {p} hp ↦ by
    rw [h2_900, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Finsupp.coe_add,
      Pi.add_apply, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_three,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]
    rcases Finset.mem_insert.mp hp with rfl | hp5
    · simp
    · simp [Finset.mem_singleton.mp hp5]
  rw [h450_fac2, one_mul, show (900 : ℕ).primeFactors.erase 2 = {3, 5} by rw [hpf900]; decide,
    Finset.prod_pair (by decide : (3 : ℕ) ≠ 5), hfac (by simp), hfac (by simp)]; norm_num

/-- For `n = 900`, there are `4` positive representations `k ^ 2 - l ^ 2 = 900`. -/
theorem card_diffSquaresOf_900 : (diffSquaresOf 900).card = 4 := by
  rw [card_diffSquaresOf_of_even_isSquare (by decide) (by decide) ⟨30, by norm_num⟩,
    prod_erase_two_900]

/-- Exact enumeration of all `4` positive pairs `(k, l)` with `k ^ 2 - l ^ 2 = 900`. -/
theorem diffSquaresOf_900 :
    diffSquaresOf 900 = {(226, 224), (78, 72), (50, 40), (34, 16)} := by
  refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_diffSquaresOf_900]; decide)).symm
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [mem_diffSquaresOf_nat (by decide)]; norm_num

/-- Exact enumeration of the `4` divisors `d < 450` of `450 ^ 2` of the form `2 * m ^ 2`. -/
theorem evenDiffDivisors_900 :
    (@Finset.filter ℕ (fun d ↦ d < 900 / 2 ∧ ∃ m : ℕ, d = 2 * m ^ 2) (Classical.decPred _)
        ((900 / 2) ^ 2).divisors) = {2, 18, 162, 50} := by
  rw [evenDiffDivisors_eq_image (by decide) (by decide), diffSquaresOf_900]; decide

end Papers.arxiv_1711_02379

end
