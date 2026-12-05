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

public import Papers.arxiv_1711_02379.Triples
public import TauCeti.Data.Nat.ExactDivisor
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.NormNum

/-!
# Counting Primitive Pythagorean Triples with a Given Leg

Formalization of Section 3 of Emil Asmaryan, *On the Generation of Pythagorean Triples and
Representation of Integers as a Difference of Two Squares* (`arXiv:1711.02379v1`).

## Main declarations

* `Papers.arxiv_1711_02379.unitaryDivisors`,
  `Papers.arxiv_1711_02379.mem_unitaryDivisors_sq_iff`,
  `Papers.arxiv_1711_02379.self_notMem_unitaryDivisors_sq`,
  `Papers.arxiv_1711_02379.card_unitaryDivisors_sq_filter_lt`: unitary divisor characterization
  and half-counting for squares $m^2$.
* `Papers.arxiv_1711_02379.oddTripleOfDivisor_mem_primitiveTriplesOfLeg_iff`,
  `Papers.arxiv_1711_02379.oddUnitaryPrimitiveEquiv`,
  `Papers.arxiv_1711_02379.card_primitiveTriplesOfLeg_of_odd`: odd-leg primitive triple bijection
  and count $2^{\omega(n) - 1}$.
* `Papers.arxiv_1711_02379.primitiveTriplesOfLeg_eq_empty_of_even_odd_half`,
  `Papers.arxiv_1711_02379.evenTripleOfDivisor_mem_primitiveTriplesOfLeg_iff`,
  `Papers.arxiv_1711_02379.evenUnitaryPrimitiveEquiv`,
  `Papers.arxiv_1711_02379.card_primitiveTriplesOfLeg_of_even_even_half`,
  `Papers.arxiv_1711_02379.card_primitiveTriplesOfLeg_of_even`,
  `Papers.arxiv_1711_02379.card_primitiveTriplesOfLeg_of_even_rat`: even-leg primitive triple
  bijection, emptiness when $n / 2$ is odd, and combined rational formula
  $2^{\omega(n/2) - 2}(1 + (-1)^{n/2})$.
* `Papers.arxiv_1711_02379.oddTripleOfDivisor_one_mem_primitive`,
  `Papers.arxiv_1711_02379.evenTripleOfDivisor_one_mem_primitive`: primitivity of the $d = 1$
  maximal triple when primitive triples exist.
* `Papers.arxiv_1711_02379.omega_1110`, `Papers.arxiv_1711_02379.card_triplesOfLeg_2220`,
  `Papers.arxiv_1711_02379.card_primitiveTriplesOfLeg_2220`,
  `Papers.arxiv_1711_02379.unitaryDivisors_filter_lt_1110`,
  `Papers.arxiv_1711_02379.primitiveTriplesOfLeg_2220`: the worked $n = 2220$ example.

## Source correspondence

* `Emil_Asmaryan.tex`: Section 3 (`mem_unitaryDivisors_sq_iff`,
  `card_unitaryDivisors_sq_filter_lt`), Subsection 3.1
  (`oddTripleOfDivisor_mem_primitiveTriplesOfLeg_iff`, `oddUnitaryPrimitiveEquiv`,
  `card_primitiveTriplesOfLeg_of_odd`), Subsection 3.2
  (`primitiveTriplesOfLeg_eq_empty_of_even_odd_half`,
  `evenTripleOfDivisor_mem_primitiveTriplesOfLeg_iff`, `evenUnitaryPrimitiveEquiv`,
  `card_primitiveTriplesOfLeg_of_even*`), the $d = 1$ remark (`*_one_mem_primitive`), and the
  $n = 2220$ example (`*_1110`, `*_2220`).
-/

public section

namespace Papers.arxiv_1711_02379

open scoped ArithmeticFunction.omega

/-! ### Subsection 3.0: Unitary Divisors of a Square -/

/-- Finite set of unitary (exact) divisors of `n`: divisors `d ∣ n` with `d.Coprime (n / d)`
(empty when `n = 0`). -/
def unitaryDivisors (n : ℕ) : Finset ℕ := {d ∈ n.divisors | d.Coprime (n / d)}

/-- Defining `Finset.filter` formula for `unitaryDivisors`. -/
theorem unitaryDivisors_def (n : ℕ) :
    unitaryDivisors n = {d ∈ n.divisors | d.Coprime (n / d)} := by rfl

/-- Membership in `unitaryDivisors n` is equivalent to `d ∣ n`, `d.Coprime (n / d)`, and
`n ≠ 0`. -/
theorem mem_unitaryDivisors {n d : ℕ} :
    d ∈ unitaryDivisors n ↔ d ∣ n ∧ d.Coprime (n / d) ∧ n ≠ 0 := by
  rw [unitaryDivisors_def, Finset.mem_filter, Nat.mem_divisors]; tauto

/-- For `n ≠ 0`, `d ∈ unitaryDivisors n` iff `TauCeti.Nat.IsExactDivisor d n`. -/
theorem mem_unitaryDivisors_iff_isExactDivisor {n d : ℕ} (hn : n ≠ 0) :
    d ∈ unitaryDivisors n ↔ TauCeti.Nat.IsExactDivisor d n := by
  rw [mem_unitaryDivisors, TauCeti.Nat.isExactDivisor_iff, and_iff_left hn]

/-- Explicit bijection between `unitaryDivisors n` (`n ≠ 0`) and `n.primeFactors.powerset`,
built via `TauCeti.Nat.ExactDivisor.primeFactorsEquiv`. -/
def unitaryDivisorsEquivPowersetPrimeFactors {n : ℕ} (hn : n ≠ 0) :
    unitaryDivisors n ≃ n.primeFactors.powerset :=
  Equiv.trans ⟨fun d ↦ ⟨d.1, (mem_unitaryDivisors_iff_isExactDivisor hn).mp d.2⟩,
      fun Q ↦ ⟨Q.val, (mem_unitaryDivisors_iff_isExactDivisor hn).mpr Q.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ <|
    (TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm)

/-- The inverse of `unitaryDivisorsEquivPowersetPrimeFactors` sends `S` to
`TauCeti.Nat.prodPrimePow n S.1`. -/
@[simp] theorem coe_unitaryDivisorsEquivPowersetPrimeFactors_symm {n : ℕ} (hn : n ≠ 0)
    (S : n.primeFactors.powerset) :
    ((unitaryDivisorsEquivPowersetPrimeFactors hn).symm S : ℕ) =
      TauCeti.Nat.prodPrimePow n S.1 := by
  simp [unitaryDivisorsEquivPowersetPrimeFactors]

/-- For `n ≠ 0`, `(unitaryDivisors n).card = 2 ^ ω n`. -/
theorem card_unitaryDivisors {n : ℕ} (hn : n ≠ 0) : (unitaryDivisors n).card = 2 ^ ω n := by
  rw [← Fintype.card_coe, Fintype.card_congr (unitaryDivisorsEquivPowersetPrimeFactors hn),
    Fintype.card_coe, Finset.card_powerset,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

/-- Any unitary divisor of `N` is a divisor of `N`. -/
theorem mem_divisors_of_mem_unitaryDivisors {N d : ℕ} (hd : d ∈ unitaryDivisors N) :
    d ∈ N.divisors := by
  rw [mem_unitaryDivisors] at hd
  exact Nat.mem_divisors.mpr ⟨hd.1, hd.2.2⟩

private lemma omega_sq (m : ℕ) : ω (m ^ 2) = ω m := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    Nat.primeFactors_pow m two_ne_zero]

/-- On a subset `S`, `TauCeti.Nat.prodPrimePow (m ^ 2) S` equals `∏ p ∈ S, p ^ (2 * v_p(m))`. -/
theorem prodPrimePow_sq (m : ℕ) (S : Finset ℕ) :
    TauCeti.Nat.prodPrimePow (m ^ 2) S = ∏ p ∈ S, p ^ (2 * m.factorization p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [TauCeti.Nat.prodPrimePow_empty]
  | @insert q S hq ih =>
    rw [TauCeti.Nat.prodPrimePow_insert hq, Finset.prod_insert hq, Nat.factorization_pow, ih]
    rfl

/-- The inverse of `unitaryDivisorsEquivPowersetPrimeFactors` on `m ^ 2` evaluates to
`∏ p ∈ S, p ^ (2 * m.factorization p)`. -/
theorem coe_unitaryDivisorsEquivPowersetPrimeFactors_sq_symm {m : ℕ} (hm : m ≠ 0)
    (S : (m ^ 2).primeFactors.powerset) :
    ((unitaryDivisorsEquivPowersetPrimeFactors (pow_ne_zero 2 hm)).symm S : ℕ) =
      ∏ p ∈ S.1, p ^ (2 * m.factorization p) := by
  rw [coe_unitaryDivisorsEquivPowersetPrimeFactors_symm, prodPrimePow_sq]

/-- For `m ≠ 0`, `d ∈ unitaryDivisors (m ^ 2)` iff `d = ∏ p ∈ S, p ^ (2 * v_p(m))` for some
`S ⊆ m.primeFactors`. -/
theorem mem_unitaryDivisors_sq_iff {m d : ℕ} (hm : m ≠ 0) :
    d ∈ unitaryDivisors (m ^ 2) ↔
      ∃ S ⊆ m.primeFactors, d = ∏ p ∈ S, p ^ (2 * m.factorization p) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  let e := unitaryDivisorsEquivPowersetPrimeFactors hm2
  constructor
  · intro hd
    let S := e ⟨d, hd⟩
    refine ⟨S.1, ?_, ?_⟩
    · rw [← Nat.primeFactors_pow m two_ne_zero]
      exact Finset.mem_powerset.mp S.2
    · calc d = ((e.symm S : unitaryDivisors (m ^ 2)) : ℕ) := by
            exact (congrArg Subtype.val (e.left_inv ⟨d, hd⟩)).symm
        _ = ∏ p ∈ S.1, p ^ (2 * m.factorization p) :=
            coe_unitaryDivisorsEquivPowersetPrimeFactors_sq_symm hm S
  · rintro ⟨S, hS, rfl⟩
    have hS' : S ∈ (m ^ 2).primeFactors.powerset := by
      rw [Finset.mem_powerset, Nat.primeFactors_pow m two_ne_zero]; exact hS
    rw [← coe_unitaryDivisorsEquivPowersetPrimeFactors_sq_symm hm ⟨S, hS'⟩]
    exact (e.symm ⟨S, hS'⟩).2

/-- Factorization characterization of unitary divisors of `m ^ 2` for `m ≠ 0`. -/
theorem mem_unitaryDivisors_sq_iff_factorization {m d : ℕ} (hm : m ≠ 0) :
    d ∈ unitaryDivisors (m ^ 2) ↔
      d ∣ m ^ 2 ∧ ∀ p, d.factorization p = 0 ∨ d.factorization p = 2 * m.factorization p := by
  rw [mem_unitaryDivisors_iff_isExactDivisor (pow_ne_zero 2 hm),
    TauCeti.Nat.isExactDivisor_iff_factorization (pow_ne_zero 2 hm)]
  simp [Nat.factorization_pow]

/-- Explicit `Finset.image` formula for `unitaryDivisors (m ^ 2)` (`m ≠ 0`). -/
theorem unitaryDivisors_sq_eq_image_powerset {m : ℕ} (hm : m ≠ 0) :
    unitaryDivisors (m ^ 2) =
      m.primeFactors.powerset.image fun S ↦ ∏ p ∈ S, p ^ (2 * m.factorization p) := by
  ext d
  rw [mem_unitaryDivisors_sq_iff hm, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, Finset.mem_powerset.mpr hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, Finset.mem_powerset.mp hS, rfl⟩

/-- For `m ≠ 0`, `unitaryDivisors (m ^ 2)` has cardinality `2 ^ ω m`. -/
theorem card_unitaryDivisors_sq {m : ℕ} (hm : m ≠ 0) :
    (unitaryDivisors (m ^ 2)).card = 2 ^ ω m := by
  rw [card_unitaryDivisors (pow_ne_zero 2 hm), omega_sq]

/-- For `1 < m`, `m` itself is not a unitary divisor of `m ^ 2`. -/
theorem self_notMem_unitaryDivisors_sq {m : ℕ} (hm : 1 < m) :
    m ∉ unitaryDivisors (m ^ 2) := by
  intro hmem
  rw [mem_unitaryDivisors, sq, Nat.mul_div_cancel_left m (by omega), Nat.coprime_self] at hmem
  omega

private lemma unitaryDivisors_sq_card_filter_lt_eq_gt {m : ℕ} (hm : m ≠ 0) :
    ((unitaryDivisors (m ^ 2)).filter (· < m)).card =
      ((unitaryDivisors (m ^ 2)).filter (m < ·)).card := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  refine Finset.card_bij (fun d _ ↦ m ^ 2 / d) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter, mem_unitaryDivisors] at hd ⊢
    obtain ⟨⟨hd_dvd, hcop, _⟩, hdm⟩ := hd
    have hmul : d * (m ^ 2 / d) = m * m := by rw [Nat.mul_div_cancel' hd_dvd, sq]
    have hcomp : TauCeti.Nat.IsExactDivisor (m ^ 2 / d) (m ^ 2) :=
      (TauCeti.Nat.IsExactDivisor.div ⟨hd_dvd, hcop⟩ hm2)
    exact ⟨⟨hcomp.dvd, hcomp.coprime, hm2⟩, by nlinarith⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rw [Finset.mem_filter, mem_unitaryDivisors] at hd₁ hd₂
    have h1 := Nat.mul_div_cancel' hd₁.1.1
    have h2 := Nat.mul_div_cancel' hd₂.1.1
    have hq : 0 < m ^ 2 / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm2) hd₁.1.1)
      (Nat.pos_of_dvd_of_pos hd₁.1.1 (Nat.pos_of_ne_zero hm2))
    rw [← heq] at h2
    exact mul_right_cancel₀ hq.ne' (h1.trans h2.symm)
  · intro e he
    rw [Finset.mem_filter, mem_unitaryDivisors] at he
    obtain ⟨⟨he_dvd, hcop, _⟩, hme⟩ := he
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have he_pos := Nat.pos_of_dvd_of_pos he_dvd (Nat.pos_of_ne_zero hm2)
    have hcomp : TauCeti.Nat.IsExactDivisor (m ^ 2 / e) (m ^ 2) :=
      TauCeti.Nat.IsExactDivisor.div ⟨he_dvd, hcop⟩ hm2
    have hmul : (m ^ 2 / e) * e = m * m := by rw [Nat.div_mul_cancel he_dvd, sq]
    refine ⟨m ^ 2 / e, Finset.mem_filter.mpr
      ⟨mem_unitaryDivisors.mpr ⟨hcomp.dvd, hcomp.coprime, hm2⟩, by nlinarith⟩, ?_⟩
    exact Nat.div_div_self he_dvd hm2

/-- For `1 < m`, the number of unitary divisors of `m ^ 2` strictly below `m` is `2 ^ (ω m - 1)`. -/
theorem card_unitaryDivisors_sq_filter_lt {m : ℕ} (hm : 1 < m) :
    ((unitaryDivisors (m ^ 2)).filter (· < m)).card = 2 ^ (ω m - 1) := by
  have hm0 : m ≠ 0 := by omega
  have hnot : m ∉ unitaryDivisors (m ^ 2) := self_notMem_unitaryDivisors_sq hm
  have hunion : unitaryDivisors (m ^ 2) =
      (unitaryDivisors (m ^ 2)).filter (· < m) ∪ (unitaryDivisors (m ^ 2)).filter (m < ·) := by
    ext d; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hd ↦ lt_trichotomy d m |>.elim (fun h ↦ Or.inl ⟨hd, h⟩)
        (fun h ↦ h.elim (fun heq ↦ absurd (heq ▸ hd) hnot) (fun h ↦ Or.inr ⟨hd, h⟩)),
      fun h ↦ h.elim (fun ⟨hd, _⟩ ↦ hd) (fun ⟨hd, _⟩ ↦ hd)⟩
  have hdisj : Disjoint ((unitaryDivisors (m ^ 2)).filter (· < m))
      ((unitaryDivisors (m ^ 2)).filter (m < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
  have hcard : 2 * ((unitaryDivisors (m ^ 2)).filter (· < m)).card = 2 ^ ω m := by
    calc 2 * ((unitaryDivisors (m ^ 2)).filter (· < m)).card
        = ((unitaryDivisors (m ^ 2)).filter (· < m)).card +
            ((unitaryDivisors (m ^ 2)).filter (m < ·)).card := by
          rw [← unitaryDivisors_sq_card_filter_lt_eq_gt hm0, two_mul]
      _ = (unitaryDivisors (m ^ 2)).card := by
          rw [← Finset.card_union_of_disjoint hdisj, ← hunion]
      _ = 2 ^ ω m := card_unitaryDivisors_sq hm0
  have hpos : 0 < ω m := ArithmeticFunction.cardDistinctFactors_pos.mpr hm
  have hpow : 2 ^ ω m = 2 * 2 ^ (ω m - 1) := by
    conv_lhs => rw [show ω m = (ω m - 1) + 1 by omega, pow_succ']
  rw [hpow] at hcard
  omega

/-! ### Subsection 3.1: Primitive Triples for Odd `n > 1` -/

private lemma nat_coprime_odd_leg_iff_unitary {n d : ℕ} (hodd : Odd n)
    (hd : d ∈ (n ^ 2).divisors) (hdn : d < n) :
    Nat.Coprime n ((n ^ 2 / d - d) / 2) ↔ d ∈ unitaryDivisors (n ^ 2) := by
  have hn0 : n ≠ 0 := hodd.pos.ne'
  have hdvd : d ∣ n ^ 2 := Nat.dvd_of_mem_divisors hd
  have hmul : d * (n ^ 2 / d) = n ^ 2 := Nat.mul_div_cancel' hdvd
  have hd_lt_q : d < n ^ 2 / d := by
    have hsq : d * (n ^ 2 / d) = n * n := by rw [hmul, sq]
    nlinarith
  have h2s : 2 ∣ n ^ 2 / d - d := two_dvd_div_sub_of_odd hodd hd
  have hy_mul : 2 * ((n ^ 2 / d - d) / 2) = n ^ 2 / d - d := Nat.mul_div_cancel' h2s
  rw [mem_unitaryDivisors]
  constructor
  · intro hcop
    refine ⟨hdvd, ?_, pow_ne_zero 2 hn0⟩
    by_contra hnc
    obtain ⟨p, hp, hpd, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpn : p ∣ n := hp.dvd_of_dvd_pow (n := 2) (hpd.trans hdvd)
    have hp_ne_two : p ≠ 2 := by
      rintro rfl
      exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hpn) hodd
    have hp_sub : p ∣ 2 * ((n ^ 2 / d - d) / 2) := by
      rw [hy_mul]; exact Nat.dvd_sub hpq hpd
    have hpy : p ∣ (n ^ 2 / d - d) / 2 :=
      ((Nat.coprime_primes hp Nat.prime_two).mpr hp_ne_two).dvd_of_dvd_mul_left hp_sub
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpn hpy)
  · rintro ⟨_, hcop, _⟩
    by_contra hnc
    obtain ⟨p, hp, hpn, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpmul : p ∣ d * (n ^ 2 / d) := by rw [hmul]; exact dvd_pow hpn two_ne_zero
    have hpsub : p ∣ n ^ 2 / d - d := by rw [← hy_mul]; exact dvd_mul_of_dvd_right hpy 2
    have hadd : n ^ 2 / d = (n ^ 2 / d - d) + d := (Nat.sub_add_cancel hd_lt_q.le).symm
    rcases hp.dvd_mul.mp hpmul with hpd | hpq
    · have hpq : p ∣ n ^ 2 / d := hadd ▸ dvd_add hpsub hpd
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpd hpq)
    · have hpd : p ∣ d := by
        have hd_eq : d = n ^ 2 / d - (n ^ 2 / d - d) := by omega
        exact hd_eq ▸ Nat.dvd_sub hpq hpsub
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpd hpq)

/-- For odd `n > 1` and `d ∈ (n ^ 2).divisors` with `d < n`, `oddTripleOfDivisor n d` is
primitive iff `d` is a unitary divisor of `n ^ 2`. -/
theorem oddTripleOfDivisor_mem_primitiveTriplesOfLeg_iff {n d : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hd : d ∈ (n ^ 2).divisors) (hdn : d < n) :
    oddTripleOfDivisor n d ∈ primitiveTriplesOfLeg n ↔ d ∈ unitaryDivisors (n ^ 2) := by
  have hmem : oddTripleOfDivisor n d ∈ triplesOfLeg n :=
    oddTripleOfDivisor_mem_triplesOfLeg hn hodd hd hdn
  rw [primitiveTriplesOfLeg_def, Finset.mem_filter, and_iff_right hmem]
  have hgcd : Int.gcd (oddTripleOfDivisor n d).1 (oddTripleOfDivisor n d).2.1 =
      Nat.gcd n ((n ^ 2 / d - d) / 2) := by
    rw [oddTripleOfDivisor_def]; rfl
  rw [hgcd, ← Nat.coprime_iff_gcd_eq_one]
  exact nat_coprime_odd_leg_iff_unitary hodd hd hdn

/-- Explicit bijection between unitary divisors of `n ^ 2` strictly below `n` and
`primitiveTriplesOfLeg n` for odd `n > 1`. -/
def oddUnitaryPrimitiveEquiv {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    {d : ℕ // d ∈ unitaryDivisors (n ^ 2) ∧ d < n} ≃ primitiveTriplesOfLeg n where
  toFun d := ⟨oddTripleOfDivisor n d.1,
    (oddTripleOfDivisor_mem_primitiveTriplesOfLeg_iff hn hodd
      (mem_divisors_of_mem_unitaryDivisors d.2.1) d.2.2).mpr d.2.1⟩
  invFun t :=
    let e := oddDivisorTripleEquiv hn hodd
    let t' : triplesOfLeg n := ⟨t.1, primitiveTriplesOfLeg_subset n t.2⟩
    let d := e.symm t'
    have hmem : oddTripleOfDivisor n d.1 = t.1 := by
      rw [← oddDivisorTripleEquiv_apply hn hodd d]
      exact congrArg Subtype.val (e.apply_symm_apply t')
    have hd_eq : d.1 = (t.1.2.2 - t.1.2.1).toNat := oddDivisorTripleEquiv_symm_apply_val hn hodd t'
    ⟨(t.1.2.2 - t.1.2.1).toNat,
      hd_eq ▸ (oddTripleOfDivisor_mem_primitiveTriplesOfLeg_iff hn hodd d.2.1 d.2.2).mp
        (hmem ▸ t.2),
      hd_eq ▸ d.2.2⟩
  left_inv d := by
    apply Subtype.ext
    have h := congrArg Subtype.val <| (oddDivisorTripleEquiv hn hodd).symm_apply_apply
      ⟨d.1, mem_divisors_of_mem_unitaryDivisors d.2.1, d.2.2⟩
    simpa only [oddDivisorTripleEquiv_symm_apply_val, oddDivisorTripleEquiv_apply] using h
  right_inv t := by
    apply Subtype.ext
    have h := congrArg Subtype.val <| (oddDivisorTripleEquiv hn hodd).apply_symm_apply
      ⟨t.1, primitiveTriplesOfLeg_subset n t.2⟩
    simpa only [oddDivisorTripleEquiv_apply, oddDivisorTripleEquiv_symm_apply_val] using h

/-- Forward evaluation of `oddUnitaryPrimitiveEquiv`. -/
@[simp] theorem oddUnitaryPrimitiveEquiv_apply {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (d : {d : ℕ // d ∈ unitaryDivisors (n ^ 2) ∧ d < n}) :
    (oddUnitaryPrimitiveEquiv hn hodd d : ℤ × ℤ × ℤ) = oddTripleOfDivisor n d.1 := by rfl

/-- Inverse evaluation of `oddUnitaryPrimitiveEquiv`. -/
@[simp] theorem oddUnitaryPrimitiveEquiv_symm_apply_val {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (t : primitiveTriplesOfLeg n) :
    ((oddUnitaryPrimitiveEquiv hn hodd).symm t).1 = (t.1.2.2 - t.1.2.1).toNat := by rfl

/-- Image characterization of `primitiveTriplesOfLeg n` for odd `n > 1`. -/
theorem primitiveTriplesOfLeg_eq_image_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    primitiveTriplesOfLeg n =
      ((unitaryDivisors (n ^ 2)).filter (· < n)).image (oddTripleOfDivisor n) := by
  let e := oddUnitaryPrimitiveEquiv hn hodd
  ext t; rw [Finset.mem_image]
  constructor
  · intro ht
    let d := e.symm ⟨t, ht⟩
    refine ⟨d.1, Finset.mem_filter.mpr d.2, ?_⟩
    rw [← oddUnitaryPrimitiveEquiv_apply hn hodd d]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
    exact (e ⟨d, hd1, hd2⟩).2

/-- For odd `n > 1`, `(primitiveTriplesOfLeg n).card = 2 ^ (ω n - 1)`. -/
theorem card_primitiveTriplesOfLeg_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    (primitiveTriplesOfLeg n).card = 2 ^ (ω n - 1) := by
  let e := oddUnitaryPrimitiveEquiv hn hodd
  have heq : (primitiveTriplesOfLeg n).card =
      ((unitaryDivisors (n ^ 2)).filter (· < n)).card :=
    Finset.card_bij (fun t ht ↦ (e.symm ⟨t, ht⟩).1)
      (fun t ht ↦ Finset.mem_filter.mpr (e.symm ⟨t, ht⟩).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
      (fun d hd ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hd
        ⟨oddTripleOfDivisor n d, (e ⟨d, h1, h2⟩).2, congrArg Subtype.val (e.left_inv ⟨d, h1, h2⟩)⟩)
  rw [heq, card_unitaryDivisors_sq_filter_lt hn]

/-! ### Subsection 3.2: Primitive Triples for Even `n > 2` -/

private lemma four_dvd_iff_even_half {n : ℕ} (heven : Even n) : 4 ∣ n ↔ Even (n / 2) := by
  obtain ⟨k, rfl⟩ := heven
  have hhalf : (k + k) / 2 = k := by omega
  rw [hhalf, even_iff_two_dvd]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩⟩

private lemma not_four_dvd_iff_odd_half {n : ℕ} (heven : Even n) : ¬ 4 ∣ n ↔ Odd (n / 2) := by
  rw [four_dvd_iff_even_half heven, Nat.not_even_iff_odd]

/-- When `n / 2` is odd, every divisor `d < n / 2` of `(n / 2) ^ 2` yields even `y` and `z` in
`evenTripleOfDivisor n d`. -/
theorem evenTripleOfDivisor_even_of_odd_half {n d : ℕ} (hhalf : Odd (n / 2))
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hdn : d < n / 2) :
    (evenTripleOfDivisor n d).2.1 % 2 = 0 ∧ (evenTripleOfDivisor n d).2.2 % 2 = 0 := by
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hmul : d * ((n / 2) ^ 2 / d) = (n / 2) * (n / 2) := by
    rw [Nat.mul_div_cancel' hdvd, sq]
  have hlt : d < (n / 2) ^ 2 / d := by nlinarith
  have hd_odd : Odd d := hhalf.pow.of_dvd_nat hdvd
  have hq_odd : Odd ((n / 2) ^ 2 / d) := hhalf.pow.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
  have hev_sub : 2 ∣ (n / 2) ^ 2 / d - d := even_iff_two_dvd.mp (hq_odd.tsub_odd hd_odd)
  have hev_add : 2 ∣ (n / 2) ^ 2 / d + d := even_iff_two_dvd.mp (hq_odd.add_odd hd_odd)
  rw [evenTripleOfDivisor_def]
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- An even number `n` with odd `n / 2` (equivalently `¬ 4 ∣ n`) generates no primitive
Pythagorean triples. -/
theorem primitiveTriplesOfLeg_eq_empty_of_even_odd_half {n : ℕ} (heven : Even n)
    (hhalf : Odd (n / 2)) : primitiveTriplesOfLeg n = ∅ := by
  rcases le_or_gt n 2 with hn | hn
  · obtain ⟨k, rfl⟩ := heven
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · simp at hhalf
    · exact primitiveTriplesOfLeg_two
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have hmem := primitiveTriplesOfLeg_subset n ht
    have hprim := ((mem_primitiveTriplesOfLeg (by omega)).mp ht).2
    let e := evenDivisorTripleEquiv hn heven
    let d := e.symm ⟨t, hmem⟩
    have hteq : t = evenTripleOfDivisor n d.1 := by
      rw [← evenDivisorTripleEquiv_apply hn heven d]
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨t, hmem⟩)).symm
    have hty_even := (evenTripleOfDivisor_even_of_odd_half hhalf d.2.1 d.2.2).1
    have hnx_even : (n : ℤ) % 2 = 0 := by obtain ⟨k, rfl⟩ := heven; omega
    have ht1 : t.1 = (n : ℤ) := ((mem_triplesOfLeg (by omega)).mp hmem).1
    have h2gcd : 2 ∣ Int.gcd t.1 t.2.1 := Int.natCast_dvd.mp <|
      Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero (by omega))
        (Int.dvd_of_emod_eq_zero (by rw [hteq]; exact hty_even))
    rw [hprim.gcd_legs] at h2gcd
    omega

/-- When `n` is even and `n / 2` is odd, `(primitiveTriplesOfLeg n).card = 0`. -/
theorem card_primitiveTriplesOfLeg_eq_zero_of_even_odd_half {n : ℕ} (heven : Even n)
    (hhalf : Odd (n / 2)) : (primitiveTriplesOfLeg n).card = 0 := by
  rw [primitiveTriplesOfLeg_eq_empty_of_even_odd_half heven hhalf, Finset.card_empty]

/-- An even number `n` not divisible by `4` generates no primitive Pythagorean triples. -/
theorem primitiveTriplesOfLeg_eq_empty_of_even_not_four_dvd {n : ℕ} (heven : Even n)
    (h4 : ¬ 4 ∣ n) : primitiveTriplesOfLeg n = ∅ :=
  primitiveTriplesOfLeg_eq_empty_of_even_odd_half heven ((not_four_dvd_iff_odd_half heven).mp h4)

/-- When `n` is even and `¬ 4 ∣ n`, `(primitiveTriplesOfLeg n).card = 0`. -/
theorem card_primitiveTriplesOfLeg_eq_zero_of_even_not_four_dvd {n : ℕ} (heven : Even n)
    (h4 : ¬ 4 ∣ n) : (primitiveTriplesOfLeg n).card = 0 := by
  rw [primitiveTriplesOfLeg_eq_empty_of_even_not_four_dvd heven h4, Finset.card_empty]

private lemma nat_coprime_even_leg_iff_unitary {n d : ℕ} (heven : Even n) (hhalf : Even (n / 2))
    (hd : d ∈ ((n / 2) ^ 2).divisors) (hdn : d < n / 2) :
    Nat.Coprime n ((n / 2) ^ 2 / d - d) ↔ d ∈ unitaryDivisors ((n / 2) ^ 2) := by
  set m := n / 2
  have hn_eq : 2 * m = n := by obtain ⟨k, rfl⟩ := heven; omega
  have hm0 : m ≠ 0 := by
    intro hm0
    have hd_pos := Nat.pos_of_mem_divisors hd
    omega
  have hdvd : d ∣ m ^ 2 := Nat.dvd_of_mem_divisors hd
  have hmul : d * (m ^ 2 / d) = m ^ 2 := Nat.mul_div_cancel' hdvd
  have hd_lt_q : d < m ^ 2 / d := by
    have hsq : d * (m ^ 2 / d) = m * m := by rw [hmul, sq]
    nlinarith
  rw [mem_unitaryDivisors]
  constructor
  · intro hcop
    refine ⟨hdvd, ?_, pow_ne_zero 2 hm0⟩
    by_contra hnc
    obtain ⟨p, hp, hpd, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpm : p ∣ m := hp.dvd_of_dvd_pow (n := 2) (hpd.trans hdvd)
    have hpn : p ∣ n := hpm.trans (hn_eq ▸ dvd_mul_left m 2)
    have hpy : p ∣ m ^ 2 / d - d := Nat.dvd_sub hpq hpd
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpn hpy)
  · rintro ⟨_, hcop, _⟩
    by_contra hnc
    obtain ⟨p, hp, hpn, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpm : p ∣ m := by
      rw [← hn_eq] at hpn
      rcases hp.dvd_mul.mp hpn with hp2 | hpm
      · have hp_eq : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
        rw [hp_eq]; exact even_iff_two_dvd.mp hhalf
      · exact hpm
    have hpmul : p ∣ d * (m ^ 2 / d) := by rw [hmul]; exact dvd_pow hpm two_ne_zero
    have hadd : m ^ 2 / d = (m ^ 2 / d - d) + d := (Nat.sub_add_cancel hd_lt_q.le).symm
    rcases hp.dvd_mul.mp hpmul with hpd | hpq
    · have hpq : p ∣ m ^ 2 / d := hadd ▸ dvd_add hpy hpd
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpd hpq)
    · have hpd : p ∣ d := by
        have hd_eq : d = m ^ 2 / d - (m ^ 2 / d - d) := by omega
        exact hd_eq ▸ Nat.dvd_sub hpq hpy
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpd hpq)

/-- For even `n > 2` with `Even (n / 2)` and `d ∈ ((n / 2) ^ 2).divisors` with `d < n / 2`,
`evenTripleOfDivisor n d` is primitive iff `d` is a unitary divisor of `(n / 2) ^ 2`. -/
theorem evenTripleOfDivisor_mem_primitiveTriplesOfLeg_iff {n d : ℕ} (hn : 2 < n)
    (heven : Even n) (hhalf : Even (n / 2)) (hd : d ∈ ((n / 2) ^ 2).divisors)
    (hdn : d < n / 2) :
    evenTripleOfDivisor n d ∈ primitiveTriplesOfLeg n ↔ d ∈ unitaryDivisors ((n / 2) ^ 2) := by
  have hmem : evenTripleOfDivisor n d ∈ triplesOfLeg n :=
    evenTripleOfDivisor_mem_triplesOfLeg hn heven hd hdn
  rw [primitiveTriplesOfLeg_def, Finset.mem_filter, and_iff_right hmem]
  have hgcd : Int.gcd (evenTripleOfDivisor n d).1 (evenTripleOfDivisor n d).2.1 =
      Nat.gcd n ((n / 2) ^ 2 / d - d) := by
    rw [evenTripleOfDivisor_def]; rfl
  rw [hgcd, ← Nat.coprime_iff_gcd_eq_one]
  exact nat_coprime_even_leg_iff_unitary heven hhalf hd hdn

/-- Explicit bijection between unitary divisors of `(n / 2) ^ 2` strictly below `n / 2` and
`primitiveTriplesOfLeg n` for even `n > 2` with `Even (n / 2)`. -/
def evenUnitaryPrimitiveEquiv {n : ℕ} (hn : 2 < n) (heven : Even n) (hhalf : Even (n / 2)) :
    {d : ℕ // d ∈ unitaryDivisors ((n / 2) ^ 2) ∧ d < n / 2} ≃ primitiveTriplesOfLeg n where
  toFun d := ⟨evenTripleOfDivisor n d.1,
    (evenTripleOfDivisor_mem_primitiveTriplesOfLeg_iff hn heven hhalf
      (mem_divisors_of_mem_unitaryDivisors d.2.1) d.2.2).mpr d.2.1⟩
  invFun t :=
    let e := evenDivisorTripleEquiv hn heven
    let t' : triplesOfLeg n := ⟨t.1, primitiveTriplesOfLeg_subset n t.2⟩
    let d := e.symm t'
    have hmem : evenTripleOfDivisor n d.1 = t.1 := by
      rw [← evenDivisorTripleEquiv_apply hn heven d]
      exact congrArg Subtype.val (e.apply_symm_apply t')
    have hd_eq : d.1 = ((t.1.2.2 - t.1.2.1) / 2).toNat :=
      evenDivisorTripleEquiv_symm_apply_val hn heven t'
    ⟨((t.1.2.2 - t.1.2.1) / 2).toNat,
      hd_eq ▸ (evenTripleOfDivisor_mem_primitiveTriplesOfLeg_iff hn heven hhalf d.2.1 d.2.2).mp
        (hmem ▸ t.2),
      hd_eq ▸ d.2.2⟩
  left_inv d := by
    apply Subtype.ext
    have h := congrArg Subtype.val <| (evenDivisorTripleEquiv hn heven).symm_apply_apply
      ⟨d.1, mem_divisors_of_mem_unitaryDivisors d.2.1, d.2.2⟩
    simpa only [evenDivisorTripleEquiv_symm_apply_val, evenDivisorTripleEquiv_apply] using h
  right_inv t := by
    apply Subtype.ext
    have h := congrArg Subtype.val <| (evenDivisorTripleEquiv hn heven).apply_symm_apply
      ⟨t.1, primitiveTriplesOfLeg_subset n t.2⟩
    simpa only [evenDivisorTripleEquiv_apply, evenDivisorTripleEquiv_symm_apply_val] using h

/-- Forward evaluation of `evenUnitaryPrimitiveEquiv`. -/
@[simp] theorem evenUnitaryPrimitiveEquiv_apply {n : ℕ} (hn : 2 < n) (heven : Even n)
    (hhalf : Even (n / 2)) (d : {d : ℕ // d ∈ unitaryDivisors ((n / 2) ^ 2) ∧ d < n / 2}) :
    (evenUnitaryPrimitiveEquiv hn heven hhalf d : ℤ × ℤ × ℤ) = evenTripleOfDivisor n d.1 := by rfl

/-- Inverse evaluation of `evenUnitaryPrimitiveEquiv`. -/
@[simp] theorem evenUnitaryPrimitiveEquiv_symm_apply_val {n : ℕ} (hn : 2 < n) (heven : Even n)
    (hhalf : Even (n / 2)) (t : primitiveTriplesOfLeg n) :
    ((evenUnitaryPrimitiveEquiv hn heven hhalf).symm t).1 = ((t.1.2.2 - t.1.2.1) / 2).toNat := by
  rfl

/-- Image characterization of `primitiveTriplesOfLeg n` for even `n > 2` with `Even (n / 2)`. -/
theorem primitiveTriplesOfLeg_eq_image_even {n : ℕ} (hn : 2 < n) (heven : Even n)
    (hhalf : Even (n / 2)) :
    primitiveTriplesOfLeg n =
      ((unitaryDivisors ((n / 2) ^ 2)).filter (· < n / 2)).image (evenTripleOfDivisor n) := by
  let e := evenUnitaryPrimitiveEquiv hn heven hhalf
  ext t; rw [Finset.mem_image]
  constructor
  · intro ht
    let d := e.symm ⟨t, ht⟩
    refine ⟨d.1, Finset.mem_filter.mpr d.2, ?_⟩
    rw [← evenUnitaryPrimitiveEquiv_apply hn heven hhalf d]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
    exact (e ⟨d, hd1, hd2⟩).2

/-- For even `n > 2` with `Even (n / 2)`, `(primitiveTriplesOfLeg n).card = 2 ^ (ω (n / 2) - 1)`.
-/
theorem card_primitiveTriplesOfLeg_of_even_even_half {n : ℕ} (hn : 2 < n) (heven : Even n)
    (hhalf : Even (n / 2)) :
    (primitiveTriplesOfLeg n).card = 2 ^ (ω (n / 2) - 1) := by
  have hhalf_gt : 1 < n / 2 := by
    obtain ⟨k, rfl⟩ := heven
    obtain ⟨m, hm⟩ := hhalf
    omega
  let e := evenUnitaryPrimitiveEquiv hn heven hhalf
  have heq : (primitiveTriplesOfLeg n).card =
      ((unitaryDivisors ((n / 2) ^ 2)).filter (· < n / 2)).card :=
    Finset.card_bij (fun t ht ↦ (e.symm ⟨t, ht⟩).1)
      (fun t ht ↦ Finset.mem_filter.mpr (e.symm ⟨t, ht⟩).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
      (fun d hd ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hd
        ⟨evenTripleOfDivisor n d, (e ⟨d, h1, h2⟩).2, congrArg Subtype.val (e.left_inv ⟨d, h1, h2⟩)⟩)
  rw [heq, card_unitaryDivisors_sq_filter_lt hhalf_gt]

/-- For even `n > 2`, `(primitiveTriplesOfLeg n).card` equals `2 ^ (ω (n / 2) - 1)` when `4 ∣ n`
(i.e. `Even (n / 2)`) and `0` otherwise. -/
theorem card_primitiveTriplesOfLeg_of_even {n : ℕ} (hn : 2 < n) (heven : Even n) :
    (primitiveTriplesOfLeg n).card = if Even (n / 2) then 2 ^ (ω (n / 2) - 1) else 0 := by
  rcases Nat.even_or_odd (n / 2) with hhalf | hhalf
  · split_ifs
    exact card_primitiveTriplesOfLeg_of_even_even_half hn heven hhalf
  · split_ifs with h
    · exact absurd h (Nat.not_even_iff_odd.mpr hhalf)
    · exact card_primitiveTriplesOfLeg_eq_zero_of_even_odd_half heven hhalf

/-- Combined rational formula for the number of primitive triples generated by even `n > 2`:
`((primitiveTriplesOfLeg n).card : ℚ) = 2 ^ (ω (n / 2) - 2 : ℤ) * (1 + (-1) ^ (n / 2))`. -/
theorem card_primitiveTriplesOfLeg_of_even_rat {n : ℕ} (hn : 2 < n) (heven : Even n) :
    ((primitiveTriplesOfLeg n).card : ℚ) =
      (2 : ℚ) ^ ((ω (n / 2) : ℤ) - 2) * (1 + (-1 : ℚ) ^ (n / 2)) := by
  rcases Nat.even_or_odd (n / 2) with hhalf | hhalf
  · have hhalf_gt : 1 < n / 2 := by
      obtain ⟨k, rfl⟩ := heven
      obtain ⟨m, hm⟩ := hhalf
      omega
    have hω_pos : 0 < ω (n / 2) := ArithmeticFunction.cardDistinctFactors_pos.mpr hhalf_gt
    have hexp : ((ω (n / 2) - 1 : ℕ) : ℤ) = ((ω (n / 2) : ℤ) - 2) + 1 := by omega
    rw [card_primitiveTriplesOfLeg_of_even_even_half hn heven hhalf, hhalf.neg_one_pow]
    push_cast
    rw [← zpow_natCast (2 : ℚ) (ω (n / 2) - 1), hexp, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      zpow_one]
    ring
  · rw [card_primitiveTriplesOfLeg_eq_zero_of_even_odd_half heven hhalf, hhalf.neg_one_pow]
    norm_num

/-- When `4 ∣ n` and `n > 2`, `ω (n / 2) = ω n`, so
`(primitiveTriplesOfLeg n).card = 2 ^ (ω n - 1)`. -/
theorem card_primitiveTriplesOfLeg_of_four_dvd {n : ℕ} (hn : 2 < n) (h4 : 4 ∣ n) :
    (primitiveTriplesOfLeg n).card = 2 ^ (ω n - 1) := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  have hhalf : Even (n / 2) := (four_dvd_iff_even_half heven).mp h4
  have hpf : (n / 2).primeFactors = n.primeFactors := by
    have h2 : 2 ∣ n / 2 := even_iff_two_dvd.mp hhalf
    have hm0 : n / 2 ≠ 0 := by omega
    have hmul : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := heven; omega
    ext p
    conv_rhs => rw [← hmul]
    rw [Nat.primeFactors_mul two_ne_zero hm0, Finset.mem_union,
      Nat.prime_two.primeFactors, Finset.mem_singleton]
    exact ⟨fun hp ↦ Or.inr hp, fun hp ↦ hp.elim
      (fun h ↦ by subst h; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hm0⟩) id⟩
  rw [card_primitiveTriplesOfLeg_of_even_even_half hn heven hhalf,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hpf]

/-! ### Primitivity of the `d = 1` Maximal Triple and the `n = 2220` Example -/

/-- For odd `n > 1`, the `d = 1` triple `oddTripleOfDivisor n 1` is always primitive. -/
theorem oddTripleOfDivisor_one_mem_primitive {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    oddTripleOfDivisor n 1 ∈ primitiveTriplesOfLeg n :=
  (oddTripleOfDivisor_mem_primitiveTriplesOfLeg_iff hn hodd
    (Nat.one_mem_divisors.mpr (pow_ne_zero 2 (by omega))) hn).mpr
    (mem_unitaryDivisors.mpr ⟨one_dvd _, Nat.coprime_one_left _, pow_ne_zero 2 (by omega)⟩)

/-- For odd `n > 1`, the maximal triple `(n, (n^2 - 1)/2, (n^2 + 1)/2)` is primitive. -/
theorem odd_max_mem_primitiveTriplesOfLeg {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    ((n : ℤ), ((n : ℤ) ^ 2 - 1) / 2, ((n : ℤ) ^ 2 + 1) / 2) ∈ primitiveTriplesOfLeg n := by
  rw [← oddTripleOfDivisor_one hn hodd]
  exact oddTripleOfDivisor_one_mem_primitive hn hodd

/-- For even `n > 2` divisible by `4`, the `d = 1` triple `evenTripleOfDivisor n 1` is primitive. -/
theorem evenTripleOfDivisor_one_mem_primitive {n : ℕ} (hn : 2 < n) (h4 : 4 ∣ n) :
    evenTripleOfDivisor n 1 ∈ primitiveTriplesOfLeg n := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  have hhalf : Even (n / 2) := (four_dvd_iff_even_half heven).mp h4
  have hhalf_gt : 1 < n / 2 := by
    obtain ⟨k, rfl⟩ := heven
    obtain ⟨m, hm⟩ := hhalf
    omega
  exact (evenTripleOfDivisor_mem_primitiveTriplesOfLeg_iff hn heven hhalf
    (Nat.one_mem_divisors.mpr (pow_ne_zero 2 (by omega))) hhalf_gt).mpr
    (mem_unitaryDivisors.mpr ⟨one_dvd _, Nat.coprime_one_left _, pow_ne_zero 2 (by omega)⟩)

/-- For even `n > 2` divisible by `4`, the maximal triple `(n, (n/2)^2 - 1, (n/2)^2 + 1)` is
primitive. -/
theorem even_max_mem_primitiveTriplesOfLeg {n : ℕ} (hn : 2 < n) (h4 : 4 ∣ n) :
    ((n : ℤ), ((n : ℤ) / 2) ^ 2 - 1, ((n : ℤ) / 2) ^ 2 + 1) ∈ primitiveTriplesOfLeg n := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  rw [← evenTripleOfDivisor_one hn heven]
  exact evenTripleOfDivisor_one_mem_primitive hn h4

private lemma primeFactors_1110 : (1110 : ℕ).primeFactors = {2, 3, 5, 37} := by
  have hmul : (1110 : ℕ) = 2 * (3 * (5 * 37)) := by norm_num
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := by decide
  have hp37 : Nat.Prime 37 := by decide
  rw [hmul, Nat.primeFactors_mul two_ne_zero (by decide),
    Nat.primeFactors_mul three_ne_zero (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    hp2.primeFactors, hp3.primeFactors, hp5.primeFactors, hp37.primeFactors]
  decide

private lemma factorization_1110 :
    (1110 : ℕ).factorization =
      Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 5 1 + Finsupp.single 37 1 := by
  have hmul : (1110 : ℕ) = 2 * (3 * (5 * 37)) := by norm_num
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := by decide
  have hp37 : Nat.Prime 37 := by decide
  rw [hmul, Nat.factorization_mul two_ne_zero (by decide),
    Nat.factorization_mul three_ne_zero (by decide),
    Nat.factorization_mul (by decide) (by decide),
    hp2.factorization, hp3.factorization, hp5.factorization, hp37.factorization]
  abel

/-- `1110 = 2220 / 2` has exactly `4` distinct prime factors (`2, 3, 5, 37`). -/
theorem omega_1110 : ω 1110 = 4 := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, primeFactors_1110]
  decide

/-- For `n = 2220`, there are `40` positive Pythagorean triples with first leg `2220`. -/
theorem card_triplesOfLeg_2220 : (triplesOfLeg 2220).card = 40 := by
  rw [card_triplesOfLeg_of_even_factorization (by decide) (by decide)]
  have hhalf : 2220 / 2 = 1110 := by decide
  rw [hhalf, primeFactors_1110, factorization_1110]
  have h2 : (2 : ℕ) ∉ ({3, 5, 37} : Finset ℕ) := by decide
  have h3 : (3 : ℕ) ∉ ({5, 37} : Finset ℕ) := by decide
  have h5 : (5 : ℕ) ∉ ({37} : Finset ℕ) := by decide
  rw [Finset.prod_insert h2, Finset.prod_insert h3, Finset.prod_insert h5, Finset.prod_singleton]
  simp

/-- For `n = 2220`, exactly `8` of the `40` triples are primitive. -/
theorem card_primitiveTriplesOfLeg_2220 : (primitiveTriplesOfLeg 2220).card = 8 := by
  rw [card_primitiveTriplesOfLeg_of_even_even_half (by decide) (by decide) (by decide)]
  have hhalf : 2220 / 2 = 1110 := by decide
  rw [hhalf, omega_1110]
  norm_num

/-- The `8` unitary divisors of `(2220 / 2) ^ 2 = 1110 ^ 2` strictly below `1110` are
`1, 4, 9, 25, 36, 100, 225, 900`. -/
theorem unitaryDivisors_filter_lt_1110 :
    ({1, 4, 9, 25, 36, 100, 225, 900} : Finset ℕ) =
      (unitaryDivisors ((2220 / 2) ^ 2)).filter (· < 2220 / 2) := by
  have hhalf : 2220 / 2 = 1110 := by decide
  rw [hhalf, unitaryDivisors_sq_eq_image_powerset (by decide)]
  have himg : ((1110 : ℕ).primeFactors.powerset.image
        fun S ↦ ∏ p ∈ S, p ^ (2 * (1110 : ℕ).factorization p)) =
      ({2, 3, 5, 37} : Finset ℕ).powerset.image fun S ↦ ∏ p ∈ S, p ^ 2 := by
    rw [primeFactors_1110]
    refine Finset.image_congr fun S hS ↦ Finset.prod_congr rfl fun p hp ↦ ?_
    have hpS := Finset.mem_powerset.mp hS hp
    rw [factorization_1110]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl <;> simp
  rw [himg]
  decide

/-- For `n = 2220`, `primitiveTriplesOfLeg 2220` is the image of
`{1, 4, 9, 25, 36, 100, 225, 900}` under `evenTripleOfDivisor 2220`. -/
theorem primitiveTriplesOfLeg_2220_eq_image :
    primitiveTriplesOfLeg 2220 =
      ({1, 4, 9, 25, 36, 100, 225, 900} : Finset ℕ).image (evenTripleOfDivisor 2220) := by
  rw [primitiveTriplesOfLeg_eq_image_even (by decide) (by decide) (by decide),
    ← unitaryDivisors_filter_lt_1110]

/-- Explicit enumeration of all `8` primitive Pythagorean triples with first leg `2220`. -/
theorem primitiveTriplesOfLeg_2220 :
    primitiveTriplesOfLeg 2220 =
      {(2220, 1232099, 1232101), (2220, 308021, 308029), (2220, 136891, 136909),
        (2220, 49259, 49309), (2220, 34189, 34261), (2220, 12221, 12421),
        (2220, 5251, 5701), (2220, 469, 2269)} := by
  rw [primitiveTriplesOfLeg_2220_eq_image]
  simp only [Finset.image_insert, Finset.image_singleton, evenTripleOfDivisor_def]
  decide

end Papers.arxiv_1711_02379

end
