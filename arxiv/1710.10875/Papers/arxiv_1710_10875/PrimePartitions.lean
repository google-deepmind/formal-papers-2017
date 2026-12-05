module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehal Shekatkar, Tian An Wong, "Shifts of
   the prime divisor function of Alladi and Erd\H{o}s", arXiv:1710.10875,
   https://arxiv.org/abs/1710.10875. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.PrimeDivisorSum
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1710_10875.Defs

import PaperLib.NumberTheory.ArithmeticFunction.PrimePartitionAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.IntervalCases

/-!
# Shifts of the Prime Divisor Function of Alladi and Erdős: Prime-Divisor Fibres

This module formalizes the prime-divisor fibre analysis in Section 3.3 (prime-partition bijection,
shifted vs. unshifted fibre comparison, existence of composite solutions, Proposition 3.9, and the
recurrence remark) together with the unshifted fixed-point convergence remark in Section 1 of
Shekatkar and Wong, *Shifts of the prime divisor function of Alladi and Erdős*
(`arXiv:1710.10875v1`).

All results in this module, including `Papers.arxiv_1710_10875.isEquivalent_log_card_shiftedFibre`
(Proposition 3.9, via `ArithmeticFunction.flajolet_sedgewick_primePartitionCount_asymp`), are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1710_10875.fibreBound`, `Papers.arxiv_1710_10875.shiftedFibre`,
  `Papers.arxiv_1710_10875.mem_shiftedFibre`: finite fibre $\{n \ge 1 : B_a(n) = m\}$ with its
  canonical upper bound $\max(2^m, m + |a|)$.
* `Papers.arxiv_1710_10875.equivPrimePartitionOfShiftedFibre`,
  `Papers.arxiv_1710_10875.card_shiftedFibre_zero`: bijection between the unshifted fibre
  $\{n \ge 1 : B(n) = m\}$ and partitions of $m$ into prime parts, giving
  $\#\{n \ge 1 : B(n) = m\} = \kappa(m)$.
* `Papers.arxiv_1710_10875.card_shiftedFibre_add_ite_eq`,
  `Papers.arxiv_1710_10875.abs_card_shiftedFibre_sub_primePartitionCount_le_one`: exact
  shifted-to-unshifted fibre identity and $|\#\{n \ge 1 : B_a(n) = m\} - \kappa(m)| \le 1$, paired
  with the counterexamples `Papers.arxiv_1710_10875.card_shiftedFibre_one_two_ne` and
  `Papers.arxiv_1710_10875.card_shiftedFibre_one_four_ne`.
* `Papers.arxiv_1710_10875.exists_composite_shiftedSumPrimeFactors_eq`: existence of a composite
  solution $n$ to $B_a(n) = m$ for every shift $a \in \mathbb{Z}$ and every $m \ge 4$.
* `Papers.arxiv_1710_10875.isEquivalent_log_card_shiftedFibre`: Proposition 3.9,
  $\log \#\{n \ge 1 : B_a(n) = m\} \sim 2\pi\sqrt{m / (3 \log m)}$ as $m \to \infty$.
* `Papers.arxiv_1710_10875.mul_card_shiftedFibre_zero_eq_sum`,
  `Papers.arxiv_1710_10875.card_shiftedFibre_zero_eq_div_sum`: recurrence for
  $\#\{n \ge 1 : B(n) = m\}$ in terms of $\beta(i)$ ($1 \le i \le m$) with initial values at
  $m = 0, 1$.
* `Papers.arxiv_1710_10875.eventually_fixed_sumPrimeFactors_zero`,
  `Papers.arxiv_1710_10875.eventually_fixed_sumDistinctPrimeFactors_zero`: eventual convergence of
  the unshifted iterates $B_0^k(n)$ and $\beta_0^k(n)$ to fixed points.

## Source correspondence

* Section 1, Introduction (`AlladiErdos.tex`, remark on unshifted iterates):
  `sumPrimeFactors_eq_self_iff_zero_or`, `sumDistinctPrimeFactors_eq_self_iff`,
  `eventually_fixed_sumPrimeFactors_zero`, `eventually_fixed_sumDistinctPrimeFactors_zero`,
  `eventually_fixed_shiftedSumPrimeFactorsNat_zero`,
  `eventually_fixed_shiftedSumDistinctPrimeFactorsNat_zero`.
* Section 3.3, Prime-divisor fibres (`AlladiErdos.tex`, opening paragraphs):
  `fibreBound`, `shiftedFibre`, `equivPrimePartitionOfShiftedFibre`, `card_shiftedFibre_zero`,
  `card_shiftedFibre_add_ite_eq`, `abs_card_shiftedFibre_sub_primePartitionCount_le_one`,
  `card_shiftedFibre_one_two_ne`, `card_shiftedFibre_one_four_ne`,
  `exists_composite_shiftedSumPrimeFactors_eq`.
* Section 3.3, Proposition 3.9 (`AlladiErdos.tex`): `isEquivalent_log_card_shiftedFibre`.
* Section 3.3, Remark on recurrence (`AlladiErdos.tex`): `mul_card_shiftedFibre_zero_eq_sum`,
  `card_shiftedFibre_zero_eq_div_sum`, `card_shiftedFibre_zero_zero`,
  `card_shiftedFibre_zero_one`.

## Statement notes

* Section 3.3 (`AlladiErdos.tex`): the text states that the solutions to $B_a(n) = m$ are given
  precisely by the prime partitions $\kappa(m)$ of $m$, whereas the preceding paragraph notes that
  the prime preimage $m - a$ (when prime) replaces the unshifted prime preimage $m$ (when prime).
  For $a \neq 0$ the fibre cardinality can differ from $\kappa(m)$ by $\pm 1$: for $a = 1$,
  $\#\{n \ge 1 : B_1(n) = 2\} = 0 \neq 1 = \kappa(2)$ (`card_shiftedFibre_one_two_ne`) and
  $\#\{n \ge 1 : B_1(n) = 4\} = 2 \neq 1 = \kappa(4)$ (`card_shiftedFibre_one_four_ne`). The sharp
  identity is proved in `card_shiftedFibre_add_ite_eq`, and the resulting $\pm 1$ bound still
  implies Proposition 3.9 for every $a \in \mathbb{Z}$. Moreover, a composite solution to
  $B_a(n) = m$ exists for all $m \ge 4$ (improving the stated $m \ge 5$).
-/

public section

open ArithmeticFunction Finset Filter
open scoped Asymptotics BigOperators Topology

namespace Papers.arxiv_1710_10875

/-! ### Finite Shifted Fibres and the Prime-Partition Bijection -/

section FibreBasics

/-- Canonical upper bound $\max(2^m, m + |a|)$ on positive integers $n$ satisfying $B_a(n) = m$. -/
def fibreBound (a : ℤ) (m : ℕ) : ℕ :=
  max (2 ^ m) (m + a.natAbs)

/-- Definitional unfolding of `fibreBound`. -/
theorem fibreBound_def (a : ℤ) (m : ℕ) :
    fibreBound a m = max (2 ^ m) (m + a.natAbs) := by rfl

/-- Every positive integer `n` satisfying `B_a(n) = m` is bounded above by `fibreBound a m`. -/
theorem mem_fibre_le_bound {a : ℤ} {m n : ℕ} (hn : 1 ≤ n)
    (h : shiftedSumPrimeFactors a n = (m : ℤ)) : n ≤ fibreBound a m := by
  rw [fibreBound_def]
  by_cases hp : n.Prime
  · rw [shiftedSumPrimeFactors_apply_prime a hp] at h
    have hle : n ≤ m + a.natAbs := by rcases Int.natAbs_eq a with ha | ha <;> omega
    exact le_max_of_le_right hle
  · rw [shiftedSumPrimeFactors_of_not_prime a hp] at h
    have hnat : sumPrimeFactors n = m := by exact_mod_cast h
    have hle : n ≤ 2 ^ m := by
      rw [← hnat]
      exact sumPrimeFactors_le_two_pow_bound hn
    exact le_max_of_le_left hle

/-- The finite fibre $\{n \ge 1 : B_a(n) = m\}$ of the shifted prime divisor function $B_a$. -/
def shiftedFibre (a : ℤ) (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (fibreBound a m)).filter (fun n ↦ shiftedSumPrimeFactors a n = (m : ℤ))

/-- Definitional unfolding of `shiftedFibre`. -/
theorem shiftedFibre_def (a : ℤ) (m : ℕ) :
    shiftedFibre a m =
      (Finset.Icc 1 (fibreBound a m)).filter (fun n ↦ shiftedSumPrimeFactors a n = (m : ℤ)) := by
  rfl

/-- Membership in `shiftedFibre a m` is equivalent to `1 ≤ n` and `B_a(n) = m`. -/
@[simp, grind =]
theorem mem_shiftedFibre {a : ℤ} {m n : ℕ} :
    n ∈ shiftedFibre a m ↔ 1 ≤ n ∧ shiftedSumPrimeFactors a n = (m : ℤ) := by
  rw [shiftedFibre_def, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, h⟩
    exact ⟨h1, h⟩
  · rintro ⟨h1, h⟩
    exact ⟨⟨h1, mem_fibre_le_bound h1 h⟩, h⟩

/-- Membership in the unshifted fibre `shiftedFibre 0 m` is equivalent to `1 ≤ n` and
`B(n) = m`. -/
theorem mem_shiftedFibre_zero {m n : ℕ} :
    n ∈ shiftedFibre 0 m ↔ 1 ≤ n ∧ sumPrimeFactors n = m := by
  simp [mem_shiftedFibre]

/-- Canonical equivalence between the unshifted fibre `{n ≥ 1 | B(n) = m}` and partitions of `m`
into prime parts. -/
noncomputable def equivPrimePartitionOfShiftedFibre (m : ℕ) :
    {n : ℕ // n ∈ shiftedFibre 0 m} ≃ {P : Nat.Partition m // ∀ p ∈ P.parts, p.Prime} :=
  (Equiv.subtypeEquivRight (fun _ ↦ mem_shiftedFibre_zero)).trans (equivPrimePartition m)

/-- The cardinality of the unshifted fibre `shiftedFibre 0 m` equals the prime-part partition
count `κ(m)`. -/
@[simp, grind =]
theorem card_shiftedFibre_zero (m : ℕ) :
    (shiftedFibre 0 m).card = primePartitionCount m := by
  rw [← card_filter_sumPrimeFactors_eq_primePartitionCount m]
  congr 1
  ext n
  rw [mem_shiftedFibre_zero, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h⟩
    exact ⟨⟨h1, by rw [← h]; exact sumPrimeFactors_le_two_pow_bound h1⟩, h⟩
  · rintro ⟨⟨h1, _⟩, h⟩
    exact ⟨h1, h⟩

end FibreBasics

/-! ### Exact Shifted-to-Unshifted Fibre Comparison and Counterexamples -/

section FibreComparison

/-- Decidable characterization of whether `m - a` is a prime natural number. -/
theorem exists_prime_eq_sub_iff (a : ℤ) (m : ℕ) :
    (∃ p : ℕ, p.Prime ∧ (p : ℤ) = (m : ℤ) - a) ↔
      a ≤ (m : ℤ) ∧ ((m : ℤ) - a).toNat.Prime := by
  constructor
  · rintro ⟨p, hp, hpeq⟩
    have hle : a ≤ (m : ℤ) := by omega
    have htoNat : ((m : ℤ) - a).toNat = p := by omega
    exact ⟨hle, htoNat ▸ hp⟩
  · rintro ⟨hle, hp⟩
    refine ⟨((m : ℤ) - a).toNat, hp, ?_⟩
    omega

private lemma filter_not_prime_shiftedFibre (a : ℤ) (m : ℕ) :
    (shiftedFibre a m).filter (fun n ↦ ¬ n.Prime) =
      (shiftedFibre 0 m).filter (fun n ↦ ¬ n.Prime) := by
  ext n
  simp only [Finset.mem_filter, mem_shiftedFibre, shiftedSumPrimeFactors_zero_left]
  constructor
  · rintro ⟨⟨h1, hB⟩, hnp⟩
    rw [shiftedSumPrimeFactors_of_not_prime a hnp] at hB
    exact ⟨⟨h1, hB⟩, hnp⟩
  · rintro ⟨⟨h1, hB⟩, hnp⟩
    rw [shiftedSumPrimeFactors_of_not_prime a hnp]
    exact ⟨⟨h1, hB⟩, hnp⟩

private lemma filter_prime_shiftedFibre_zero (m : ℕ) :
    (shiftedFibre 0 m).filter Nat.Prime = if m.Prime then {m} else ∅ := by
  split_ifs with hm
  · ext n
    simp only [Finset.mem_filter, mem_shiftedFibre_zero, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hB⟩, hp⟩
      rw [sumPrimeFactors_apply_prime hp] at hB
      exact hB
    · rintro rfl
      exact ⟨⟨hm.one_le, sumPrimeFactors_apply_prime hm⟩, hm⟩
  · ext n
    simp only [Finset.mem_filter, mem_shiftedFibre_zero, Finset.notMem_empty, iff_false, not_and]
    intro ⟨_, hB⟩ hp
    rw [sumPrimeFactors_apply_prime hp] at hB
    exact hm (hB ▸ hp)

private lemma card_filter_prime_shiftedFibre_zero (m : ℕ) :
    ((shiftedFibre 0 m).filter Nat.Prime).card = if m.Prime then 1 else 0 := by
  rw [filter_prime_shiftedFibre_zero]
  split_ifs <;> simp

private lemma card_filter_prime_shiftedFibre (a : ℤ) (m : ℕ) :
    ((shiftedFibre a m).filter Nat.Prime).card =
      if a ≤ (m : ℤ) ∧ ((m : ℤ) - a).toNat.Prime then 1 else 0 := by
  split_ifs with hcond
  · obtain ⟨p, hp, hpeq⟩ := (exists_prime_eq_sub_iff a m).mpr hcond
    have hset : (shiftedFibre a m).filter Nat.Prime = {p} := by
      ext n
      simp only [Finset.mem_filter, mem_shiftedFibre, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hB⟩, hn⟩
        rw [shiftedSumPrimeFactors_apply_prime a hn] at hB
        omega
      · rintro rfl
        refine ⟨⟨hp.one_le, ?_⟩, hp⟩
        rw [shiftedSumPrimeFactors_apply_prime a hp]
        omega
    rw [hset, Finset.card_singleton]
  · have hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) = (m : ℤ) - a := by
      rw [exists_prime_eq_sub_iff]; exact hcond
    have hset : (shiftedFibre a m).filter Nat.Prime = ∅ := by
      ext n
      simp only [Finset.mem_filter, mem_shiftedFibre, Finset.notMem_empty, iff_false, not_and]
      intro ⟨_, hB⟩ hn
      rw [shiftedSumPrimeFactors_apply_prime a hn] at hB
      exact hno ⟨n, hn, by omega⟩
    rw [hset, Finset.card_empty]

/-- Exact comparison between the shifted fibre cardinality `#(shiftedFibre a m)` and the
prime-part partition count `κ(m)` for every shift `a : ℤ` and every `m : ℕ`:
`#(shiftedFibre a m) + 1_{m prime} = κ(m) + 1_{m - a is a prime natural number}`. -/
theorem card_shiftedFibre_add_ite_eq (a : ℤ) (m : ℕ) :
    (shiftedFibre a m).card + (if m.Prime then 1 else 0) =
      primePartitionCount m +
        (if a ≤ (m : ℤ) ∧ ((m : ℤ) - a).toNat.Prime then 1 else 0) := by
  have hsplit_a :=
    Finset.card_filter_add_card_filter_not (s := shiftedFibre a m) (p := Nat.Prime)
  have hsplit_0 :=
    Finset.card_filter_add_card_filter_not (s := shiftedFibre 0 m) (p := Nat.Prime)
  rw [filter_not_prime_shiftedFibre a m, card_filter_prime_shiftedFibre a m] at hsplit_a
  rw [card_filter_prime_shiftedFibre_zero m, card_shiftedFibre_zero m] at hsplit_0
  omega

/-- When `m` is not prime and `m - a` is a prime natural number, the shifted fibre has size
`κ(m) + 1`. -/
theorem card_shiftedFibre_eq_primePartitionCount_add_one {a : ℤ} {m : ℕ}
    (hnm : ¬ m.Prime) (hex : ∃ p : ℕ, p.Prime ∧ (p : ℤ) = (m : ℤ) - a) :
    (shiftedFibre a m).card = primePartitionCount m + 1 := by
  have h := card_shiftedFibre_add_ite_eq a m
  have hcond := (exists_prime_eq_sub_iff a m).mp hex
  simpa [hnm, hcond] using h

/-- When `m` is prime and `m - a` is not a prime natural number, the shifted fibre has size
`κ(m) - 1` (written additively as `#(shiftedFibre a m) + 1 = κ(m)`). -/
theorem card_shiftedFibre_add_one_eq_primePartitionCount {a : ℤ} {m : ℕ}
    (hm : m.Prime) (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) = (m : ℤ) - a) :
    (shiftedFibre a m).card + 1 = primePartitionCount m := by
  have h := card_shiftedFibre_add_ite_eq a m
  have hcond : ¬ (a ≤ (m : ℤ) ∧ ((m : ℤ) - a).toNat.Prime) := by
    rwa [← exists_prime_eq_sub_iff]
  simpa [hm, hcond] using h

/-- Lower bound `κ(m) - 1 ≤ #(shiftedFibre a m)` over `ℤ`. -/
theorem primePartitionCount_sub_one_le_card_shiftedFibre (a : ℤ) (m : ℕ) :
    (primePartitionCount m : ℤ) - 1 ≤ ((shiftedFibre a m).card : ℤ) := by
  have h := card_shiftedFibre_add_ite_eq a m
  split_ifs at h <;> omega

/-- Upper bound `#(shiftedFibre a m) ≤ κ(m) + 1` over `ℤ`. -/
theorem card_shiftedFibre_le_primePartitionCount_add_one (a : ℤ) (m : ℕ) :
    ((shiftedFibre a m).card : ℤ) ≤ (primePartitionCount m : ℤ) + 1 := by
  have h := card_shiftedFibre_add_ite_eq a m
  split_ifs at h <;> omega

/-- The shifted fibre cardinality differs from the prime-part partition count `κ(m)` by at most
`1` for every shift `a : ℤ` and every `m : ℕ`. -/
theorem abs_card_shiftedFibre_sub_primePartitionCount_le_one (a : ℤ) (m : ℕ) :
    |((shiftedFibre a m).card : ℤ) - (primePartitionCount m : ℤ)| ≤ 1 := by
  rw [abs_le]
  have hlo := primePartitionCount_sub_one_le_card_shiftedFibre a m
  have hhi := card_shiftedFibre_le_primePartitionCount_add_one a m
  omega

/-- Concrete witness `(a = 1, m = 2)`: the fibre `{n ≥ 1 | B_1(n) = 2}` is empty. -/
theorem card_shiftedFibre_one_two : (shiftedFibre 1 2).card = 0 := by
  have h := card_shiftedFibre_add_one_eq_primePartitionCount (a := 1) (m := 2) Nat.prime_two
    (by rw [exists_prime_eq_sub_iff]; decide)
  rw [primePartitionCount_two] at h
  omega

/-- Counterexample to the unqualified equality `#(shiftedFibre a m) = κ(m)` at `a = 1, m = 2`. -/
theorem card_shiftedFibre_one_two_ne :
    (shiftedFibre 1 2).card ≠ primePartitionCount 2 := by
  rw [card_shiftedFibre_one_two, primePartitionCount_two]
  decide

/-- Concrete witness `(a = 1, m = 4)`: the fibre `{n ≥ 1 | B_1(n) = 4}` has size `2`
(namely `n = 3` and `n = 4`). -/
theorem card_shiftedFibre_one_four : (shiftedFibre 1 4).card = 2 := by
  have h := card_shiftedFibre_eq_primePartitionCount_add_one (a := 1) (m := 4) (by decide)
    ⟨3, Nat.prime_three, by norm_num⟩
  rw [primePartitionCount_four] at h
  exact h

/-- Counterexample to the unqualified equality `#(shiftedFibre a m) = κ(m)` at `a = 1, m = 4`. -/
theorem card_shiftedFibre_one_four_ne :
    (shiftedFibre 1 4).card ≠ primePartitionCount 4 := by
  rw [card_shiftedFibre_one_four, primePartitionCount_four]
  decide

end FibreComparison

/-! ### Composite Solutions for All `m ≥ 4` -/

section CompositeSolutions

/-- For every shift `a : ℤ` and every integer `m ≥ 4`, there exists a composite integer `n`
(`2 ≤ n` and `¬ n.Prime`) satisfying `B_a(n) = m`. -/
theorem exists_composite_shiftedSumPrimeFactors_eq (a : ℤ) {m : ℕ} (hm : 4 ≤ m) :
    ∃ n : ℕ, 2 ≤ n ∧ ¬ n.Prime ∧ shiftedSumPrimeFactors a n = (m : ℤ) := by
  rcases eq_or_lt_of_le hm with rfl | hm5
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [shiftedSumPrimeFactors_of_not_prime a (by decide : ¬ (4 : ℕ).Prime)]
    have h4 : sumPrimeFactors 4 = 4 := (sumPrimeFactors_eq_self_iff (by decide)).mpr (Or.inr rfl)
    exact_mod_cast h4
  · have hsplit :=
      Finset.card_filter_add_card_filter_not (s := shiftedFibre 0 m) (p := Nat.Prime)
    rw [card_filter_prime_shiftedFibre_zero m, card_shiftedFibre_zero m] at hsplit
    have h2 : 2 ≤ primePartitionCount m := two_le_primePartitionCount_of_five_le (by omega)
    have hpos : 0 < ((shiftedFibre 0 m).filter (fun n ↦ ¬ n.Prime)).card := by
      split_ifs at hsplit <;> omega
    obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, mem_shiftedFibre_zero] at hn
    rcases hn with ⟨⟨h1, hB⟩, hnp⟩
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      rw [hn1, sumPrimeFactors_one] at hB
      omega
    refine ⟨n, hn2, hnp, ?_⟩
    rw [shiftedSumPrimeFactors_of_not_prime a hnp, hB]

end CompositeSolutions

/-! ### Proposition 3.9: Logarithmic Fibre Asymptotics -/

section Proposition39

/-- For every shift `a : ℤ`, the logarithmic fibre cardinality satisfies
`log (#{n ≥ 1 | B_a(n) = m}) ~ 2 π √(m / (3 log m))` as `m → ∞`. -/
theorem isEquivalent_log_card_shiftedFibre (a : ℤ) :
    (fun m : ℕ ↦ Real.log ((shiftedFibre a m).card : ℝ)) ~[Filter.atTop]
      (fun m : ℕ ↦ 2 * Real.pi * Real.sqrt ((m : ℝ) / (3 * Real.log (m : ℝ)))) := by
  have hκ_atTop : Tendsto (fun m : ℕ ↦ (primePartitionCount m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_primePartitionCount_atTop
  have hlogκ_atTop : Tendsto (fun m : ℕ ↦ Real.log (primePartitionCount m : ℝ)) atTop atTop :=
    tendsto_log_primePartitionCount_atTop
  have hratio_tendsto :
      Tendsto (fun m : ℕ ↦ ((shiftedFibre a m).card : ℝ) / (primePartitionCount m : ℝ))
        atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((primePartitionCount m : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hκ_atTop
    have hlo_t : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((primePartitionCount m : ℝ))⁻¹)
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have hhi_t : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((primePartitionCount m : ℝ))⁻¹)
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [tendsto_primePartitionCount_atTop.eventually_ge_atTop 1] with m hm
      have hκ_pos : (0 : ℝ) < (primePartitionCount m : ℝ) := by exact_mod_cast hm
      have hlo : (primePartitionCount m : ℝ) - 1 ≤ ((shiftedFibre a m).card : ℝ) := by
        exact_mod_cast primePartitionCount_sub_one_le_card_shiftedFibre a m
      rw [le_div_iff₀ hκ_pos]
      have hmul : (1 - (primePartitionCount m : ℝ)⁻¹) * (primePartitionCount m : ℝ) =
          (primePartitionCount m : ℝ) - 1 := by
        field_simp [hκ_pos.ne']
      linarith
    · filter_upwards [tendsto_primePartitionCount_atTop.eventually_ge_atTop 1] with m hm
      have hκ_pos : (0 : ℝ) < (primePartitionCount m : ℝ) := by exact_mod_cast hm
      have hhi : ((shiftedFibre a m).card : ℝ) ≤ (primePartitionCount m : ℝ) + 1 := by
        exact_mod_cast card_shiftedFibre_le_primePartitionCount_add_one a m
      rw [div_le_iff₀ hκ_pos]
      have hmul : (1 + (primePartitionCount m : ℝ)⁻¹) * (primePartitionCount m : ℝ) =
          (primePartitionCount m : ℝ) + 1 := by
        field_simp [hκ_pos.ne']
      linarith
  have hlog_ratio :
      Tendsto (fun m : ℕ ↦
          Real.log (((shiftedFibre a m).card : ℝ) / (primePartitionCount m : ℝ)))
        atTop (nhds 0) := by
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    simpa [Real.log_one, Function.comp_def] using hcont.tendsto.comp hratio_tendsto
  have hlog_sub :
      Tendsto (fun m : ℕ ↦
          Real.log ((shiftedFibre a m).card : ℝ) - Real.log (primePartitionCount m : ℝ))
        atTop (nhds 0) := by
    refine hlog_ratio.congr' ?_
    filter_upwards [tendsto_primePartitionCount_atTop.eventually_ge_atTop 2] with m hm
    have hκ_pos : (0 : ℝ) < (primePartitionCount m : ℝ) := by
      have : (2 : ℝ) ≤ (primePartitionCount m : ℝ) := by exact_mod_cast hm
      linarith
    have hlo : (primePartitionCount m : ℝ) - 1 ≤ ((shiftedFibre a m).card : ℝ) := by
      exact_mod_cast primePartitionCount_sub_one_le_card_shiftedFibre a m
    have hf_pos : (0 : ℝ) < ((shiftedFibre a m).card : ℝ) := by
      have : (2 : ℝ) ≤ (primePartitionCount m : ℝ) := by exact_mod_cast hm
      linarith
    exact Real.log_div hf_pos.ne' hκ_pos.ne'
  have hlog_div :
      Tendsto (fun m : ℕ ↦
          Real.log ((shiftedFibre a m).card : ℝ) / Real.log (primePartitionCount m : ℝ))
        atTop (nhds 1) := by
    have hinv_log : Tendsto (fun m : ℕ ↦ (Real.log (primePartitionCount m : ℝ))⁻¹)
        atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hlogκ_atTop
    have hquot :
        Tendsto (fun m : ℕ ↦
            (Real.log ((shiftedFibre a m).card : ℝ) - Real.log (primePartitionCount m : ℝ)) *
              (Real.log (primePartitionCount m : ℝ))⁻¹)
          atTop (nhds 0) := by
      simpa using hlog_sub.mul hinv_log
    have hadd :
        Tendsto (fun m : ℕ ↦
            1 + (Real.log ((shiftedFibre a m).card : ℝ) - Real.log (primePartitionCount m : ℝ)) *
              (Real.log (primePartitionCount m : ℝ))⁻¹)
          atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hquot
    refine hadd.congr' ?_
    filter_upwards [hlogκ_atTop.eventually_gt_atTop 0] with m hm
    have hne : Real.log (primePartitionCount m : ℝ) ≠ 0 := hm.ne'
    field_simp [hne]
    ring
  have hlog_ne : ∀ᶠ m : ℕ in atTop, Real.log (primePartitionCount m : ℝ) ≠ 0 := by
    filter_upwards [hlogκ_atTop.eventually_gt_atTop 0] with m hm
    exact hm.ne'
  have hequiv :
      (fun m : ℕ ↦ Real.log ((shiftedFibre a m).card : ℝ)) ~[atTop]
        (fun m : ℕ ↦ Real.log (primePartitionCount m : ℝ)) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hlog_ne).mpr hlog_div
  exact hequiv.trans flajolet_sedgewick_primePartitionCount_asymp

end Proposition39

/-! ### Recurrence for the Unshifted Fibre Cardinality -/

section FibreRecurrence

/-- Initial value at `m = 0`: the unique positive integer with `B(n) = 0` is `n = 1`. -/
theorem card_shiftedFibre_zero_zero : (shiftedFibre 0 0).card = 1 := by
  rw [card_shiftedFibre_zero, primePartitionCount_zero]

/-- Initial value at `m = 1`: no positive integer satisfies `B(n) = 1`. -/
theorem card_shiftedFibre_zero_one : (shiftedFibre 0 1).card = 0 := by
  rw [card_shiftedFibre_zero, primePartitionCount_one]

/-- Natural-number recurrence determining `#(shiftedFibre 0 m)` from the values of `β(i)` for
`1 ≤ i ≤ m`. -/
theorem mul_card_shiftedFibre_zero_eq_sum {m : ℕ} (hm : 1 ≤ m) :
    m * (shiftedFibre 0 m).card = sumDistinctPrimeFactors m +
      ∑ i ∈ Finset.Ico 1 m, (shiftedFibre 0 (m - i)).card * sumDistinctPrimeFactors i := by
  simp only [card_shiftedFibre_zero]
  exact mul_primePartitionCount_eq_sum hm

/-- Real-valued division form of the recurrence for `#(shiftedFibre 0 m)` ($m \ge 1$). -/
theorem card_shiftedFibre_zero_eq_div_sum {m : ℕ} (hm : 1 ≤ m) :
    ((shiftedFibre 0 m).card : ℝ) =
      (1 / (m : ℝ)) * ((sumDistinctPrimeFactors m : ℝ) +
        ∑ i ∈ Finset.Ico 1 m,
          ((shiftedFibre 0 (m - i)).card : ℝ) * (sumDistinctPrimeFactors i : ℝ)) := by
  have hmul : (m : ℝ) * ((shiftedFibre 0 m).card : ℝ) =
      (sumDistinctPrimeFactors m : ℝ) +
        ∑ i ∈ Finset.Ico 1 m,
          ((shiftedFibre 0 (m - i)).card : ℝ) * (sumDistinctPrimeFactors i : ℝ) := by
    exact_mod_cast mul_card_shiftedFibre_zero_eq_sum hm
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [one_div, ← hmul, inv_mul_cancel_left₀ hm_ne]

end FibreRecurrence

/-! ### Eventual Fixed-Point Convergence of Unshifted Iterates -/

section UnshiftedFixedPoints

/-- Complete classification of the fixed points of `B = sumPrimeFactors` on `ℕ`: they are `0`, `4`,
and the prime numbers. -/
theorem sumPrimeFactors_eq_self_iff_zero_or (n : ℕ) :
    sumPrimeFactors n = n ↔ n = 0 ∨ n.Prime ∨ n = 4 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [sumPrimeFactors_eq_self_iff (Nat.pos_of_ne_zero hn0)]
    simp [hn0]

/-- Complete classification of the fixed points of `β = sumDistinctPrimeFactors` on `ℕ`: they are
`0` and the prime numbers. -/
theorem sumDistinctPrimeFactors_eq_self_iff (n : ℕ) :
    sumDistinctPrimeFactors n = n ↔ n = 0 ∨ n.Prime := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · simp
    · simp [Nat.not_prime_one]
  · by_cases hp : n.Prime
    · simp [hp]
    · have hlt : sumDistinctPrimeFactors n < n :=
        sumDistinctPrimeFactors_lt_self_of_composite hn2 hp
      have hne : n ≠ 0 := by omega
      simp [hlt.ne, hne, hp]

/-- Every orbit of the unshifted prime divisor function `B = B_0` eventually reaches a fixed point
(in `{0, 4} ∪ {p | p.Prime}`). -/
theorem eventually_fixed_sumPrimeFactors_zero (n : ℕ) :
    ∃ k : ℕ, sumPrimeFactors (sumPrimeFactors^[k] n) = sumPrimeFactors^[k] n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hp : n.Prime
    · exact ⟨0, by simpa using sumPrimeFactors_apply_prime hp⟩
    · rcases le_or_gt n 4 with hn4 | hn4
      · interval_cases n
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact (hp Nat.prime_two).elim
        · exact (hp Nat.prime_three).elim
        · refine ⟨0, ?_⟩
          simpa using (sumPrimeFactors_eq_self_iff (by decide : 1 ≤ 4)).mpr (Or.inr rfl)
      · have hlt : sumPrimeFactors n < n := sumPrimeFactors_lt_self_of_composite hp hn4
        obtain ⟨k, hk⟩ := ih (sumPrimeFactors n) hlt
        refine ⟨k + 1, ?_⟩
        simpa only [Function.iterate_succ_apply] using hk

/-- Every orbit of the unshifted distinct prime divisor function `β = β_0` eventually reaches a
fixed point (in `{0} ∪ {p | p.Prime}`). -/
theorem eventually_fixed_sumDistinctPrimeFactors_zero (n : ℕ) :
    ∃ k : ℕ, sumDistinctPrimeFactors (sumDistinctPrimeFactors^[k] n) =
      sumDistinctPrimeFactors^[k] n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hp : n.Prime
    · exact ⟨0, by simpa using sumDistinctPrimeFactors_apply_prime hp⟩
    · rcases lt_or_ge n 2 with hn2 | hn2
      · interval_cases n
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      · have hlt : sumDistinctPrimeFactors n < n :=
          sumDistinctPrimeFactors_lt_self_of_composite hn2 hp
        obtain ⟨k, hk⟩ := ih (sumDistinctPrimeFactors n) hlt
        refine ⟨k + 1, ?_⟩
        simpa only [Function.iterate_succ_apply] using hk

/-- Equivalent formulation of `eventually_fixed_sumPrimeFactors_zero` on
`shiftedSumPrimeFactorsNat 0`. -/
theorem eventually_fixed_shiftedSumPrimeFactorsNat_zero (n : ℕ) :
    ∃ k : ℕ, shiftedSumPrimeFactorsNat 0 ((shiftedSumPrimeFactorsNat 0)^[k] n) =
      (shiftedSumPrimeFactorsNat 0)^[k] n := by
  have hfun : shiftedSumPrimeFactorsNat 0 = (sumPrimeFactors : ℕ → ℕ) := by
    ext m
    exact shiftedSumPrimeFactorsNat_zero_left m
  rw [hfun]
  exact eventually_fixed_sumPrimeFactors_zero n

/-- Equivalent formulation of `eventually_fixed_sumDistinctPrimeFactors_zero` on
`shiftedSumDistinctPrimeFactorsNat 0`. -/
theorem eventually_fixed_shiftedSumDistinctPrimeFactorsNat_zero (n : ℕ) :
    ∃ k : ℕ, shiftedSumDistinctPrimeFactorsNat 0 ((shiftedSumDistinctPrimeFactorsNat 0)^[k] n) =
      (shiftedSumDistinctPrimeFactorsNat 0)^[k] n := by
  have hfun : shiftedSumDistinctPrimeFactorsNat 0 = (sumDistinctPrimeFactors : ℕ → ℕ) := by
    ext m
    exact shiftedSumDistinctPrimeFactorsNat_zero_left m
  rw [hfun]
  exact eventually_fixed_sumDistinctPrimeFactors_zero n

end UnshiftedFixedPoints

end Papers.arxiv_1710_10875
