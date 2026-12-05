module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Studies on the Pea
   Pattern Sequence", arXiv:1708.06452 (v9), https://arxiv.org/abs/1708.06452. Original paper
   copyright (c) 2017–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_1708_06452.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.Sym.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Pea Pattern Sequence: Convergence, Length Contraction, and Quotient Word Counts

This module proves that every orbit of the Pea Pattern transformation `𝒫_k` over the base-`k`
alphabet `Fin k` (`2 ≤ k`) is eventually periodic, establishes both the paper's integer-logarithm
bound (`|𝒫_k(x)| ≤ k ⌊log_k |x|⌋ + 2k`) and real-logarithm bound (`|𝒫_k(x)| ≤ k log_k |x| + k`),
proves the linear contraction (`|𝒫_k(x)| ≤ |x| / k + 2k ≤ |x| / k + 3k`) and invariant trapping
thresholds `2 k^2 / (k - 1)` and `α_k = 3 k^2 / (k - 1)`, bounds periodic and fixed point lengths,
evaluates finite search-space cardinalities, and proves the Section 3 anagram quotient class-count
formula `Nat.choose (k + l) l - l - 1`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1708_06452.mul_le_pow` and `log_le_div_sq_add_one`: elementary exponential and
  logarithm inequalities (`Lemma 1` for `2 ≤ k`).
- `Papers.arxiv_1708_06452.length_peaPattern_le_mul_natLog_add`,
  `length_peaPattern_le_mul_logb_add`, `length_peaPattern_mul_le`,
  `length_peaPattern_le_div_add`, and `length_peaPattern_le_div_add_three`: Eq. (1), the sharp
  real-log bound, and Eq. (2) linear contraction.
- `Papers.arxiv_1708_06452.lengthBoundCeil_eq_natCeil`, `alphaBoundCeil_eq_natCeil`,
  `length_peaPattern_lt_of_gt`, `length_peaPattern_le_lengthBoundFloor`,
  `length_iterate_le_max`, `length_iterate_le_max_alphaCeil`, and
  `exists_iterate_length_le_alphaBoundCeil`: strict length decrease, trap invariance, and trapping
  under both `⌊2k^2 / (k - 1)⌋` and `⌈α_k⌉ = ⌈3k^2 / (k - 1)⌉`.
- `Papers.arxiv_1708_06452.wordsOfLength`, `wordsOfLengthUpTo`,
  `peaPattern_eventually_periodic`, and `peaPattern_eventually_mem_periodicPts`: eventual
  periodicity (`Theorem 1`) of every `𝒫_k`-orbit.
- `Papers.arxiv_1708_06452.length_le_lengthBoundFloor_of_isPeriodicPt`,
  `length_le_alphaBoundCeil_of_isPeriodicPt`, `nonemptyWordsUpTo`,
  `card_nonemptyWordsUpTo_eq_div`, `card_nonemptyWordsUpTo_base2`, and
  `card_nonemptyWordsUpTo_base6`: periodic/fixed point length bounds and exact word counts.
- `Papers.arxiv_1708_06452.anagramSetoid`, `nonemptyNonzeroCounts`, `card_nonemptyNonzeroCounts`,
  and `nonemptyNonzeroCounts_equiv_anagramQuotient`: Section 3 anagram equivalence relation,
  quotient invariance of `𝒫_k`, and exact class-count formula `Nat.choose (k + l) l - l - 1`.

## Source correspondence

- `main.tex` (`arXiv:1708.06452v9`), Section 3, lines 43–94
  (Theorem 1, Eq. (1), Lemma 1, Eq. (2), trapping bound `α_k = 3k^2/(k-1)`, search-space counts),
  and lines 157–166 (anagram equivalence classes and class-count formula).
-/

public section

namespace Papers.arxiv_1708_06452

/-! ### Elementary exponential and logarithm inequalities -/

/-- For every base `k ≥ 2` and natural number `d`, `k * d ≤ k ^ d`. -/
lemma mul_le_pow {k : ℕ} (hk : 2 ≤ k) (d : ℕ) : k * d ≤ k ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases d with _ | d
    · simp
    · have hkd : k ≤ k ^ (d + 1) := by
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc k * (d + 1 + 1) = k * (d + 1) + k := by ring
        _ ≤ k ^ (d + 1) + k ^ (d + 1) := Nat.add_le_add ih hkd
        _ = 2 * k ^ (d + 1) := by ring
        _ ≤ k * k ^ (d + 1) := Nat.mul_le_mul_right _ hk
        _ = k ^ (d + 1 + 1) := (pow_succ' k (d + 1)).symm

/-- **Lemma 1** (`arXiv:1708.06452v9`, `main.tex` lines 71–74): for every base `k ≥ 2` and
`r : ℕ`, the integer base-`k` logarithm satisfies `⌊log_k r⌋ ≤ r / k^2 + 1`. -/
lemma log_le_div_sq_add_one {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    (Nat.log k r : ℝ) ≤ (r : ℝ) / (k : ℝ) ^ 2 + 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  by_cases hle : Nat.log k r ≤ 1
  · have h1 : (Nat.log k r : ℝ) ≤ 1 := by exact_mod_cast hle
    have hnonneg : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) ^ 2 := by positivity
    linarith
  · push Not at hle
    obtain ⟨m, hm⟩ : ∃ m, Nat.log k r = m + 2 := ⟨Nat.log k r - 2, by omega⟩
    have hr : r ≠ 0 := by
      intro h0
      rw [h0, Nat.log_zero_right] at hm
      omega
    have hm_pow : m + 1 ≤ k ^ m := by
      calc m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
        _ ≤ k ^ m := Nat.pow_le_pow_left hk m
    have hnat : (m + 1) * k ^ 2 ≤ r := by
      calc (m + 1) * k ^ 2 ≤ k ^ m * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hm_pow
        _ = k ^ (m + 2) := (pow_add k m 2).symm
        _ = k ^ Nat.log k r := by rw [hm]
        _ ≤ r := Nat.pow_log_le_self k hr
    have hreal : ((m : ℝ) + 1) * (k : ℝ) ^ 2 ≤ (r : ℝ) := by
      exact_mod_cast hnat
    have hdiv : (m : ℝ) + 1 ≤ (r : ℝ) / (k : ℝ) ^ 2 :=
      (le_div_iff₀ hk_pos).mpr hreal
    have hcast : (Nat.log k r : ℝ) = (m : ℝ) + 2 := by
      exact_mod_cast hm
    linarith

/-! ### Logarithmic and linear length contraction bounds (Eqs. (1) and (2)) -/

/-- **Equation (1)** (`arXiv:1708.06452v9`, `main.tex` lines 56–58): for every base `k ≥ 2` and
word `x : List (Fin k)`, `|𝒫_k(x)| ≤ k ⌊log_k |x|⌋ + 2k`. -/
theorem length_peaPattern_le_mul_natLog_add {k : ℕ} (hk : 2 ≤ k) (x : List (Fin k)) :
    (peaPattern k x).length ≤ k * Nat.log k x.length + 2 * k := by
  rw [length_peaPattern hk x]
  have hterm : ∀ b ∈ activeDigitSet x, Nat.log k (x.count b) + 2 ≤ Nat.log k x.length + 2 :=
    fun b _ ↦ Nat.add_le_add_right (Nat.log_mono_right List.count_le_length) 2
  calc ∑ b ∈ activeDigitSet x, (Nat.log k (x.count b) + 2)
      ≤ ∑ _b ∈ activeDigitSet x, (Nat.log k x.length + 2) := Finset.sum_le_sum hterm
    _ = (activeDigitSet x).card * (Nat.log k x.length + 2) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k * (Nat.log k x.length + 2) :=
        Nat.mul_le_mul_right _ (card_activeDigitSet_le x)
    _ = k * Nat.log k x.length + 2 * k := by ring

/-- Natural-number linear length contraction: `k * |𝒫_k(x)| ≤ |x| + 2 k^2` for all `2 ≤ k` and
words `x : List (Fin k)`. -/
theorem length_peaPattern_mul_le {k : ℕ} (hk : 2 ≤ k) (x : List (Fin k)) :
    k * (peaPattern k x).length ≤ x.length + 2 * k ^ 2 := by
  rw [length_peaPattern hk x, Finset.mul_sum]
  have hterm : ∀ b ∈ activeDigitSet x,
      k * (Nat.log k (x.count b) + 2) ≤ x.count b + 2 * k := by
    intro b hb
    have hne : x.count b ≠ 0 := mem_activeDigitSet.mp hb
    have hpow : k * Nat.log k (x.count b) ≤ x.count b :=
      (mul_le_pow hk (Nat.log k (x.count b))).trans (Nat.pow_log_le_self k hne)
    calc k * (Nat.log k (x.count b) + 2)
        = k * Nat.log k (x.count b) + 2 * k := by ring
      _ ≤ x.count b + 2 * k := Nat.add_le_add_right hpow (2 * k)
  calc ∑ b ∈ activeDigitSet x, k * (Nat.log k (x.count b) + 2)
      ≤ ∑ b ∈ activeDigitSet x, (x.count b + 2 * k) := Finset.sum_le_sum hterm
    _ = (∑ b ∈ activeDigitSet x, x.count b) + (activeDigitSet x).card * (2 * k) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ = x.length + (activeDigitSet x).card * (2 * k) := by rw [sum_count_activeDigitSet]
    _ ≤ x.length + k * (2 * k) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (2 * k) (card_activeDigitSet_le x)) x.length
    _ = x.length + 2 * k ^ 2 := by ring

/-- Real-valued linear length contraction: `|𝒫_k(x)| ≤ |x| / k + 2k` for all `2 ≤ k` and
words `x : List (Fin k)`. -/
theorem length_peaPattern_le_div_add {k : ℕ} (hk : 2 ≤ k) (x : List (Fin k)) :
    ((peaPattern k x).length : ℝ) ≤ (x.length : ℝ) / k + 2 * k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hreal : (k : ℝ) * ((peaPattern k x).length : ℝ) ≤ (x.length : ℝ) + 2 * (k : ℝ) ^ 2 := by
    exact_mod_cast length_peaPattern_mul_le hk x
  have hdiv : ((peaPattern k x).length : ℝ) ≤ ((x.length : ℝ) + 2 * (k : ℝ) ^ 2) / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by linarith)
  have hsimp : ((x.length : ℝ) + 2 * (k : ℝ) ^ 2) / (k : ℝ) = (x.length : ℝ) / k + 2 * k := by
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
  linarith

/-- **Equation (2)** (`arXiv:1708.06452v9`, `main.tex` lines 62–64): `|𝒫_k(x)| ≤ |x| / k + 3k`
for all `2 ≤ k` and words `x : List (Fin k)`. -/
theorem length_peaPattern_le_div_add_three {k : ℕ} (hk : 2 ≤ k) (x : List (Fin k)) :
    ((peaPattern k x).length : ℝ) ≤ (x.length : ℝ) / k + 3 * k := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  linarith [length_peaPattern_le_div_add hk x]

/-- Sharper real-logarithm upper bound for nonempty words: `|𝒫_k(x)| ≤ k log_k |x| + k` for all
`k ≥ 2` and `x ≠ []`. -/
theorem length_peaPattern_le_mul_logb_add {k : ℕ} (hk : 2 ≤ k)
    {x : List (Fin k)} (hx : x ≠ []) :
    ((peaPattern k x).length : ℝ) ≤ (k : ℝ) * Real.logb k (x.length : ℝ) + k := by
  set S : Finset (Fin k) := activeDigitSet x
  set r : ℕ := S.card
  have hS_ne : S.Nonempty := activeDigitSet_nonempty_iff.mpr hx
  have hr_pos_nat : 0 < r := Finset.card_pos.mpr hS_ne
  have hr_le_len : r ≤ x.length := card_activeDigitSet_le_length x
  have hr_le_k : r ≤ k := card_activeDigitSet_le x
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos_nat
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos_nat
  have hr_le_k_real : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_le_k
  have hr_le_len_real : (r : ℝ) ≤ (x.length : ℝ) := by exact_mod_cast hr_le_len
  have hlen_pos : (0 : ℝ) < (x.length : ℝ) := lt_of_lt_of_le hr_pos hr_le_len_real
  have hnat_log_le : ∀ b ∈ S,
      (Nat.log k (x.count b) : ℝ) ≤ Real.logb k (x.count b : ℝ) := by
    intro b hb
    have hne : x.count b ≠ 0 := mem_activeDigitSet.mp hb
    have hpow : ((k : ℝ) ^ Nat.log k (x.count b)) ≤ (x.count b : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self k hne
    have hpow_pos : (0 : ℝ) < (k : ℝ) ^ Nat.log k (x.count b) := by positivity
    have hle := Real.logb_le_logb_of_le hk_gt1 hpow_pos hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one hk_gt1, mul_one] at hle
  have hjensen :
      ∑ b ∈ S, ((1 : ℝ) / (r : ℝ)) • Real.log (x.count b : ℝ) ≤
        Real.log (∑ b ∈ S, ((1 : ℝ) / (r : ℝ)) • (x.count b : ℝ)) := by
    refine strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun _ _ ↦ by positivity) ?_ ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel hr_pos.ne'
    · intro b hb
      have hne : x.count b ≠ 0 := mem_activeDigitSet.mp hb
      have hpos : (0 : ℝ) < (x.count b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      exact Set.mem_Ioi.mpr hpos
  have hsum_arg :
      ∑ b ∈ S, ((1 : ℝ) / (r : ℝ)) • (x.count b : ℝ) = (x.length : ℝ) / (r : ℝ) := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum]
    have hsum_nat : (∑ b ∈ S, (x.count b : ℝ)) = (x.length : ℝ) := by
      exact_mod_cast sum_count_activeDigitSet x
    rw [hsum_nat, one_div_mul_eq_div]
  have hsum_log :
      ∑ b ∈ S, Real.log (x.count b : ℝ) ≤ (r : ℝ) * Real.log ((x.length : ℝ) / (r : ℝ)) := by
    rw [hsum_arg] at hjensen
    simp_rw [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hr_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hr_pos.ne', one_mul] at hmul
  have hsum_logb :
      ∑ b ∈ S, Real.logb k (x.count b : ℝ) ≤
        (r : ℝ) * Real.logb k (x.length : ℝ) - (r : ℝ) * Real.logb k (r : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hsum_log hlogk_pos.le
    rw [Finset.sum_div] at hdiv
    simp_rw [Real.log_div_log] at hdiv
    rw [mul_div_assoc, Real.log_div_log, Real.logb_div hlen_pos.ne' hr_pos.ne', mul_sub] at hdiv
    exact hdiv
  have hlen_bound :
      ((peaPattern k x).length : ℝ) ≤
        (r : ℝ) * Real.logb k (x.length : ℝ) - (r : ℝ) * Real.logb k (r : ℝ) + 2 * (r : ℝ) := by
    have hlen_eq : ((peaPattern k x).length : ℝ) =
        (∑ b ∈ S, (Nat.log k (x.count b) : ℝ)) + 2 * (r : ℝ) := by
      exact_mod_cast length_peaPattern_eq_sum_add_two_mul_card hk x
    rw [hlen_eq]
    have hstep1 : ∑ b ∈ S, (Nat.log k (x.count b) : ℝ) ≤
        ∑ b ∈ S, Real.logb k (x.count b : ℝ) := Finset.sum_le_sum hnat_log_le
    linarith
  have hlogb_r_le : Real.logb k (r : ℝ) ≤ Real.logb k (x.length : ℝ) :=
    Real.logb_le_logb_of_le hk_gt1 hr_pos hr_le_len_real
  have hmono_diff :
      ((k : ℝ) - (r : ℝ)) * Real.logb k (r : ℝ) ≤
        ((k : ℝ) - (r : ℝ)) * Real.logb k (x.length : ℝ) :=
    mul_le_mul_of_nonneg_left hlogb_r_le (sub_nonneg.mpr hr_le_k_real)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hchord : ((r : ℝ) - 1) / ((k : ℝ) - 1) ≤ Real.logb k (r : ℝ) := by
    set a : ℝ := ((k : ℝ) - (r : ℝ)) / ((k : ℝ) - 1)
    set b : ℝ := ((r : ℝ) - 1) / ((k : ℝ) - 1)
    have ha_nonneg : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr_le_k_real) hkm1_pos.le
    have hb_nonneg : 0 ≤ b := div_nonneg (sub_nonneg.mpr hr_ge1) hkm1_pos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hkm1_pos.ne']
      ring
    have hcomb : a • (1 : ℝ) + b • (k : ℝ) = (r : ℝ) := by
      dsimp only [a, b]
      simp only [smul_eq_mul]
      field_simp [hkm1_pos.ne']
      ring
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < (k : ℝ)))
      ha_nonneg hb_nonneg hab
    rw [hcomb, Real.log_one, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hconc
    have hdiv := div_le_div_of_nonneg_right hconc hlogk_pos.le
    rw [mul_div_assoc, div_self hlogk_pos.ne', mul_one, Real.log_div_log] at hdiv
    exact hdiv
  have hrem_nonneg :
      (0 : ℝ) ≤ (k : ℝ) * (((r : ℝ) - 1) / ((k : ℝ) - 1)) + (k : ℝ) - 2 * (r : ℝ) := by
    have hident :
        (k : ℝ) * (((r : ℝ) - 1) / ((k : ℝ) - 1)) + (k : ℝ) - 2 * (r : ℝ) =
          ((k : ℝ) - (r : ℝ)) * ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
      field_simp [hkm1_pos.ne']
      ring
    rw [hident]
    exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr hr_le_k_real) (sub_nonneg.mpr hk_ge2)) hkm1_pos.le
  have hk_chord :
      (k : ℝ) * (((r : ℝ) - 1) / ((k : ℝ) - 1)) ≤ (k : ℝ) * Real.logb k (r : ℝ) :=
    mul_le_mul_of_nonneg_left hchord (by positivity)
  linarith

/-! ### Strict decrease, invariance, and trapping bounds -/

private lemma div_add_sub_two_eq_natCeil {k m : ℕ} (hk : 2 ≤ k) :
    (m + k - 2) / (k - 1) = ⌈(m : ℝ) / (k - 1)⌉₊ := by
  have hkm1_pos_nat : 0 < k - 1 := by omega
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  apply le_antisymm
  · set c : ℕ := ⌈(m : ℝ) / ((k : ℝ) - 1)⌉₊
    have hc_real : (m : ℝ) / ((k : ℝ) - 1) ≤ (c : ℝ) := Nat.le_ceil _
    have hc_mul_real : (m : ℝ) ≤ (c : ℝ) * ((k : ℝ) - 1) := (div_le_iff₀ hkm1_pos).mp hc_real
    have hc_mul : m ≤ c * (k - 1) := by
      have hc_mul_real' : (m : ℝ) ≤ ((c * (k - 1) : ℕ) : ℝ) := by
        simpa [hkm1_cast] using hc_mul_real
      exact_mod_cast hc_mul_real'
    have hlt : m + k - 2 < (c + 1) * (k - 1) := by
      have h1 : (c + 1) * (k - 1) = c * (k - 1) + (k - 1) := by ring
      omega
    have hdiv_lt : (m + k - 2) / (k - 1) < c + 1 :=
      (Nat.div_lt_iff_lt_mul hkm1_pos_nat).mpr hlt
    omega
  · rw [Nat.ceil_le, div_le_iff₀ hkm1_pos]
    set q : ℕ := (m + k - 2) / (k - 1)
    have hmod_lt : (m + k - 2) % (k - 1) < k - 1 := Nat.mod_lt _ hkm1_pos_nat
    have hdiv_eq : (k - 1) * q + (m + k - 2) % (k - 1) = m + k - 2 :=
      Nat.div_add_mod (m + k - 2) (k - 1)
    have hnat : m ≤ q * (k - 1) := by
      have hmul_comm : (k - 1) * q = q * (k - 1) := mul_comm _ _
      omega
    have hreal : (m : ℝ) ≤ ((q * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [hkm1_cast] using hreal

/-- The natural-number ceiling threshold `lengthBoundCeil k` equals `⌈2 k^2 / (k - 1)⌉₊` for
every base `k ≥ 2`. -/
theorem lengthBoundCeil_eq_natCeil {k : ℕ} (hk : 2 ≤ k) :
    lengthBoundCeil k = ⌈(2 * (k : ℝ) ^ 2) / (k - 1)⌉₊ := by
  rw [lengthBoundCeil_def]
  have h := div_add_sub_two_eq_natCeil (m := 2 * k ^ 2) hk
  push_cast at h
  exact h

/-- The paper's threshold `alphaBoundCeil k` equals `⌈α_k⌉₊ = ⌈3 k^2 / (k - 1)⌉₊` for every
base `k ≥ 2`. -/
theorem alphaBoundCeil_eq_natCeil {k : ℕ} (hk : 2 ≤ k) :
    alphaBoundCeil k = ⌈(3 * (k : ℝ) ^ 2) / (k - 1)⌉₊ := by
  rw [alphaBoundCeil_def]
  have h := div_add_sub_two_eq_natCeil (m := 3 * k ^ 2) hk
  push_cast at h
  exact h

/-- Strict length decrease above the sharp threshold: if `⌊2 k^2 / (k - 1)⌋ < |x|`, then
`|𝒫_k(x)| < |x|`. -/
theorem length_peaPattern_lt_of_gt {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (h : lengthBoundFloor k < x.length) :
    (peaPattern k x).length < x.length := by
  have hgt : 2 * k ^ 2 < (k - 1) * x.length := (lengthBoundFloor_lt_iff hk).mp h
  have hmul : k * (peaPattern k x).length ≤ x.length + 2 * k ^ 2 :=
    length_peaPattern_mul_le hk x
  have hsplit : x.length + (k - 1) * x.length = k * x.length := by
    have hk1 : 1 + (k - 1) = k := by omega
    calc x.length + (k - 1) * x.length = (1 + (k - 1)) * x.length := by ring
      _ = k * x.length := by rw [hk1]
  have hlt : k * (peaPattern k x).length < k * x.length := by omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Invariance of the sharp length trap: if `|x| ≤ ⌊2 k^2 / (k - 1)⌋`, then
`|𝒫_k(x)| ≤ ⌊2 k^2 / (k - 1)⌋`. -/
theorem length_peaPattern_le_lengthBoundFloor {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (h : x.length ≤ lengthBoundFloor k) :
    (peaPattern k x).length ≤ lengthBoundFloor k := by
  rw [le_lengthBoundFloor_iff hk]
  have hx : (k - 1) * x.length ≤ 2 * k ^ 2 := (le_lengthBoundFloor_iff hk).mp h
  have hmul : k * (peaPattern k x).length ≤ x.length + 2 * k ^ 2 :=
    length_peaPattern_mul_le hk x
  have hk_mul : k * ((k - 1) * (peaPattern k x).length) ≤ k * (2 * k ^ 2) := by
    have hk1 : 1 + (k - 1) = k := by omega
    calc k * ((k - 1) * (peaPattern k x).length)
        = (k - 1) * (k * (peaPattern k x).length) := by ring
      _ ≤ (k - 1) * (x.length + 2 * k ^ 2) := Nat.mul_le_mul_left (k - 1) hmul
      _ = (k - 1) * x.length + (k - 1) * (2 * k ^ 2) := by ring
      _ ≤ 2 * k ^ 2 + (k - 1) * (2 * k ^ 2) := Nat.add_le_add_right hx _
      _ = (1 + (k - 1)) * (2 * k ^ 2) := by ring
      _ = k * (2 * k ^ 2) := by rw [hk1]
  exact Nat.le_of_mul_le_mul_left hk_mul (by omega)

/-- Iterated invariance of the sharp length trap: once `|x| ≤ ⌊2 k^2 / (k - 1)⌋`, all subsequent
iterates satisfy `|𝒫_k^[n](x)| ≤ ⌊2 k^2 / (k - 1)⌋`. -/
lemma length_iterate_le_lengthBoundFloor {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (h : x.length ≤ lengthBoundFloor k) (n : ℕ) :
    ((peaPattern k)^[n] x).length ≤ lengthBoundFloor k := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact length_peaPattern_le_lengthBoundFloor hk ih

/-- Uniform length bound along every orbit: `|𝒫_k^[n](x₀)| ≤ max |x₀| ⌊2 k^2 / (k - 1)⌋` for all
`n : ℕ`. -/
theorem length_iterate_le_max {k : ℕ} (hk : 2 ≤ k) (x₀ : List (Fin k)) (n : ℕ) :
    ((peaPattern k)^[n] x₀).length ≤ max x₀.length (lengthBoundFloor k) := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases le_or_gt ((peaPattern k)^[n] x₀).length (lengthBoundFloor k) with hle | hgt
    · exact (length_peaPattern_le_lengthBoundFloor hk hle).trans (le_max_right _ _)
    · exact (Nat.le_of_lt (length_peaPattern_lt_of_gt hk hgt)).trans ih

/-- Ceiling form of the uniform orbit length bound:
`|𝒫_k^[n](x₀)| ≤ max |x₀| ⌈2 k^2 / (k - 1)⌉` for all `n : ℕ`. -/
theorem length_iterate_le_max_ceil {k : ℕ} (hk : 2 ≤ k) (x₀ : List (Fin k)) (n : ℕ) :
    ((peaPattern k)^[n] x₀).length ≤ max x₀.length (lengthBoundCeil k) :=
  (length_iterate_le_max hk x₀ n).trans
    (max_le_max_left x₀.length (lengthBoundFloor_le_lengthBoundCeil hk))

/-- Paper's `⌈α_k⌉` form of the uniform orbit length bound:
`|𝒫_k^[n](x₀)| ≤ max |x₀| ⌈3 k^2 / (k - 1)⌉` for all `n : ℕ`. -/
theorem length_iterate_le_max_alphaCeil {k : ℕ} (hk : 2 ≤ k) (x₀ : List (Fin k)) (n : ℕ) :
    ((peaPattern k)^[n] x₀).length ≤ max x₀.length (alphaBoundCeil k) :=
  (length_iterate_le_max_ceil hk x₀ n).trans
    (max_le_max_left x₀.length (lengthBoundCeil_le_alphaBoundCeil hk))

/-- Every orbit eventually enters and remains in the sharp length trap
`|𝒫_k^[n](x₀)| ≤ ⌊2 k^2 / (k - 1)⌋`. -/
theorem exists_iterate_length_le_lengthBoundFloor {k : ℕ} (hk : 2 ≤ k) (x₀ : List (Fin k)) :
    ∃ N, ∀ n ≥ N, ((peaPattern k)^[n] x₀).length ≤ lengthBoundFloor k := by
  have hentry : ∀ d : ℕ, ∀ x : List (Fin k),
      x.length - lengthBoundFloor k ≤ d →
        ∃ N, ((peaPattern k)^[N] x).length ≤ lengthBoundFloor k := by
    intro d
    induction d with
    | zero =>
      intro x hx
      exact ⟨0, by simpa using (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hx))⟩
    | succ d ih =>
      intro x hx
      rcases le_or_gt x.length (lengthBoundFloor k) with hle | hgt
      · exact ⟨0, hle⟩
      · have hlt : (peaPattern k x).length < x.length := length_peaPattern_lt_of_gt hk hgt
        obtain ⟨N, hN⟩ := ih (peaPattern k x) (by omega)
        refine ⟨N + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        exact hN
  obtain ⟨N, hN⟩ := hentry (x₀.length - lengthBoundFloor k) x₀ le_rfl
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsplit : n = (n - N) + N := by omega
  rw [hsplit, Function.iterate_add_apply]
  exact length_iterate_le_lengthBoundFloor hk hN (n - N)

/-- Ceiling form of eventual trapping: every orbit eventually satisfies
`|𝒫_k^[n](x₀)| ≤ ⌈2 k^2 / (k - 1)⌉`. -/
theorem exists_iterate_length_le_lengthBoundCeil {k : ℕ} (hk : 2 ≤ k) (x₀ : List (Fin k)) :
    ∃ N, ∀ n ≥ N, ((peaPattern k)^[n] x₀).length ≤ lengthBoundCeil k := by
  obtain ⟨N, hN⟩ := exists_iterate_length_le_lengthBoundFloor hk x₀
  exact ⟨N, fun n hn ↦ (hN n hn).trans (lengthBoundFloor_le_lengthBoundCeil hk)⟩

/-- Paper's `⌈α_k⌉` form of eventual trapping: every orbit eventually satisfies
`|𝒫_k^[n](x₀)| ≤ ⌈3 k^2 / (k - 1)⌉`. -/
theorem exists_iterate_length_le_alphaBoundCeil {k : ℕ} (hk : 2 ≤ k) (x₀ : List (Fin k)) :
    ∃ N, ∀ n ≥ N, ((peaPattern k)^[n] x₀).length ≤ alphaBoundCeil k := by
  obtain ⟨N, hN⟩ := exists_iterate_length_le_lengthBoundCeil hk x₀
  exact ⟨N, fun n hn ↦ (hN n hn).trans (lengthBoundCeil_le_alphaBoundCeil hk)⟩

/-! ### Finite word sets and eventual periodicity (`Theorem 1`) -/

/-- The finite set of all words over `Fin k` of exact length `ℓ`. -/
def wordsOfLength (k : ℕ) : ℕ → Finset (List (Fin k))
  | 0 => {[]}
  | ℓ + 1 =>
    Finset.univ.biUnion fun a : Fin k ↦ (wordsOfLength k ℓ).image (a :: ·)

@[simp] lemma mem_wordsOfLength {k ℓ : ℕ} {w : List (Fin k)} :
    w ∈ wordsOfLength k ℓ ↔ w.length = ℓ := by
  induction ℓ generalizing w with
  | zero => simp [wordsOfLength]
  | succ ℓ ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons a ws =>
      simp [wordsOfLength, ih]

lemma card_wordsOfLength (k ℓ : ℕ) : (wordsOfLength k ℓ).card = k ^ ℓ := by
  induction ℓ with
  | zero => simp [wordsOfLength]
  | succ ℓ ih =>
    rw [wordsOfLength, Finset.card_biUnion]
    · have himg : ∀ a : Fin k, ((wordsOfLength k ℓ).image (a :: ·)).card = k ^ ℓ := fun a ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih]
      simp [himg, pow_succ']
    · intro a _ b _ hab
      change Disjoint ((wordsOfLength k ℓ).image (a :: ·)) ((wordsOfLength k ℓ).image (b :: ·))
      rw [Finset.disjoint_left]
      intro w ha hb
      simp only [Finset.mem_image] at ha hb
      obtain ⟨w₁, _, rfl⟩ := ha
      obtain ⟨w₂, _, hcons⟩ := hb
      exact hab (List.cons.inj hcons).1.symm

/-- The finite set of all words over `Fin k` of length at most `L`. -/
def wordsOfLengthUpTo (k L : ℕ) : Finset (List (Fin k)) :=
  (Finset.range (L + 1)).biUnion (wordsOfLength k)

/-- Definitional unfolding of `wordsOfLengthUpTo`. -/
lemma wordsOfLengthUpTo_def (k L : ℕ) :
    wordsOfLengthUpTo k L = (Finset.range (L + 1)).biUnion (wordsOfLength k) := by
  rfl

/-- Membership characterization for `wordsOfLengthUpTo`. -/
@[simp] lemma mem_wordsOfLengthUpTo {k L : ℕ} {w : List (Fin k)} :
    w ∈ wordsOfLengthUpTo k L ↔ w.length ≤ L := by
  simp only [wordsOfLengthUpTo_def, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLength]
  constructor
  · rintro ⟨ℓ, hlt, rfl⟩; omega
  · intro hle; exact ⟨w.length, by omega, rfl⟩

/-- **Theorem 1** (`arXiv:1708.06452v9`, `main.tex` lines 43–70): every orbit of the Pea Pattern
transformation `𝒫_k` (`2 ≤ k`) is eventually periodic: there exist `N` and `p > 0` such that
`𝒫_k^[N](x₀)` is a `p`-periodic point of `𝒫_k`. -/
theorem peaPattern_eventually_periodic {k : ℕ} (hk : 2 ≤ k) (x₀ : List (Fin k)) :
    ∃ N p, 0 < p ∧ Function.IsPeriodicPt (peaPattern k) p ((peaPattern k)^[N] x₀) := by
  set L : ℕ := max x₀.length (lengthBoundFloor k)
  set S : Finset (List (Fin k)) := wordsOfLengthUpTo k L
  have hmaps : ∀ n ∈ Finset.range (S.card + 1), (peaPattern k)^[n] x₀ ∈ S := by
    intro n _
    exact mem_wordsOfLengthUpTo.mpr (length_iterate_le_max hk x₀ n)
  have hcard : S.card < (Finset.range (S.card + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_self S.card
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨i, j - i, by omega, ?_⟩
    change (peaPattern k)^[j - i] ((peaPattern k)^[i] x₀) = (peaPattern k)^[i] x₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq.symm]
  · refine ⟨j, i - j, by omega, ?_⟩
    change (peaPattern k)^[i - j] ((peaPattern k)^[j] x₀) = (peaPattern k)^[j] x₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, heq]

/-- Every orbit of `𝒫_k` (`2 ≤ k`) eventually enters `Function.periodicPts (peaPattern k)`. -/
theorem peaPattern_eventually_mem_periodicPts {k : ℕ} (hk : 2 ≤ k) (x₀ : List (Fin k)) :
    ∃ N, (peaPattern k)^[N] x₀ ∈ Function.periodicPts (peaPattern k) := by
  obtain ⟨N, p, hp, hper⟩ := peaPattern_eventually_periodic hk x₀
  exact ⟨N, p, hp, hper⟩

/-! ### Periodic/fixed point length bounds and search-space enumeration -/

/-- Every periodic point of `𝒫_k` (`2 ≤ k`, positive period `p`) has length at most
`⌊2 k^2 / (k - 1)⌋`. -/
theorem length_le_lengthBoundFloor_of_isPeriodicPt {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p)
    {x : List (Fin k)} (hx : Function.IsPeriodicPt (peaPattern k) p x) :
    x.length ≤ lengthBoundFloor k := by
  obtain ⟨N, hN⟩ := exists_iterate_length_le_lengthBoundFloor hk x
  have hiter : ∀ m : ℕ, (peaPattern k)^[m * p] x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih]
      exact hx.eq
  have hge : N ≤ N * p := Nat.le_mul_of_pos_right N hp
  have hlen := hN (N * p) hge
  rwa [hiter N] at hlen

/-- Every periodic point of `𝒫_k` (`2 ≤ k`, positive period `p`) has length at most
`⌈2 k^2 / (k - 1)⌉`. -/
theorem length_le_lengthBoundCeil_of_isPeriodicPt {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p)
    {x : List (Fin k)} (hx : Function.IsPeriodicPt (peaPattern k) p x) :
    x.length ≤ lengthBoundCeil k :=
  (length_le_lengthBoundFloor_of_isPeriodicPt hk hp hx).trans
    (lengthBoundFloor_le_lengthBoundCeil hk)

/-- Every periodic point of `𝒫_k` (`2 ≤ k`, positive period `p`) has length at most
`⌈α_k⌉ = ⌈3 k^2 / (k - 1)⌉`. -/
theorem length_le_alphaBoundCeil_of_isPeriodicPt {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p)
    {x : List (Fin k)} (hx : Function.IsPeriodicPt (peaPattern k) p x) :
    x.length ≤ alphaBoundCeil k :=
  (length_le_lengthBoundCeil_of_isPeriodicPt hk hp hx).trans
    (lengthBoundCeil_le_alphaBoundCeil hk)

/-- Every fixed point of `𝒫_k` (`2 ≤ k`) has length at most `⌊2 k^2 / (k - 1)⌋`. -/
theorem length_le_lengthBoundFloor_of_isFixedPt {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    x.length ≤ lengthBoundFloor k :=
  length_le_lengthBoundFloor_of_isPeriodicPt hk zero_lt_one (hx.isPeriodicPt 1)

/-- Every fixed point of `𝒫_k` (`2 ≤ k`) has length at most `⌈2 k^2 / (k - 1)⌉`. -/
theorem length_le_lengthBoundCeil_of_isFixedPt {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    x.length ≤ lengthBoundCeil k :=
  (length_le_lengthBoundFloor_of_isFixedPt hk hx).trans
    (lengthBoundFloor_le_lengthBoundCeil hk)

/-- Every fixed point of `𝒫_k` (`2 ≤ k`) has length at most `⌈α_k⌉ = ⌈3 k^2 / (k - 1)⌉`. -/
theorem length_le_alphaBoundCeil_of_isFixedPt {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    x.length ≤ alphaBoundCeil k :=
  (length_le_lengthBoundCeil_of_isFixedPt hk hx).trans
    (lengthBoundCeil_le_alphaBoundCeil hk)

/-- The finite set of all nonempty words over `Fin k` of length at most `B`. -/
def nonemptyWordsUpTo (k B : ℕ) : Finset (List (Fin k)) :=
  (Finset.Icc 1 B).biUnion (wordsOfLength k)

/-- Definitional unfolding of `nonemptyWordsUpTo`. -/
lemma nonemptyWordsUpTo_def (k B : ℕ) :
    nonemptyWordsUpTo k B = (Finset.Icc 1 B).biUnion (wordsOfLength k) := by
  rfl

/-- Membership characterization for `nonemptyWordsUpTo`. -/
@[simp] lemma mem_nonemptyWordsUpTo {k B : ℕ} {w : List (Fin k)} :
    w ∈ nonemptyWordsUpTo k B ↔ 1 ≤ w.length ∧ w.length ≤ B := by
  simp only [nonemptyWordsUpTo_def, Finset.mem_biUnion, Finset.mem_Icc, mem_wordsOfLength]
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩; exact hℓ
  · intro hw; exact ⟨w.length, hw, rfl⟩

/-- Exact sum formula for the number of nonempty base-`k` words of length at most `B`. -/
theorem card_nonemptyWordsUpTo (k B : ℕ) :
    (nonemptyWordsUpTo k B).card = ∑ ℓ ∈ Finset.Icc 1 B, k ^ ℓ := by
  rw [nonemptyWordsUpTo_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ card_wordsOfLength k ℓ
  · intro ℓ₁ _ ℓ₂ _ hne
    change Disjoint (wordsOfLength k ℓ₁) (wordsOfLength k ℓ₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [mem_wordsOfLength] at hw₁ hw₂
    exact hne (hw₁.symm.trans hw₂)

/-- Geometric-sum product identity `(k - 1) * |nonemptyWordsUpTo k B| = k^(B + 1) - k` for all
bases `k ≥ 2` and length bounds `B : ℕ`. -/
theorem mul_card_nonemptyWordsUpTo {k : ℕ} (hk : 2 ≤ k) (B : ℕ) :
    (k - 1) * (nonemptyWordsUpTo k B).card = k ^ (B + 1) - k := by
  rw [card_nonemptyWordsUpTo]
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ B + 1), mul_add, ih]
    have hpow_ge : k ≤ k ^ (B + 1) := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ (B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_le : k ^ (B + 1) ≤ k ^ (B + 1 + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsub : (k - 1) * k ^ (B + 1) = k ^ (B + 1 + 1) - k ^ (B + 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_succ']
    rw [hsub]
    omega

/-- Closed-form count of nonempty base-`k` words of length at most `B`:
`(k^(B + 1) - k) / (k - 1)` for all bases `k ≥ 2`. -/
theorem card_nonemptyWordsUpTo_eq_div {k : ℕ} (hk : 2 ≤ k) (B : ℕ) :
    (nonemptyWordsUpTo k B).card = (k ^ (B + 1) - k) / (k - 1) := by
  rw [← mul_card_nonemptyWordsUpTo hk B, Nat.mul_div_cancel_left _ (by omega)]

/-- In base `k = 2`, the number of nonempty words up to length `⌈2 k^2 / (k - 1)⌉ = 8` is
`510`. -/
theorem card_nonemptyWordsUpTo_base2 :
    (nonemptyWordsUpTo 2 (lengthBoundCeil 2)).card = 510 := by
  rw [card_nonemptyWordsUpTo_eq_div (by omega), lengthBoundCeil_two]
  norm_num

/-- In base `k = 6`, the number of nonempty words up to length `⌈2 k^2 / (k - 1)⌉ = 15` is
`564221981490`. -/
theorem card_nonemptyWordsUpTo_base6 :
    (nonemptyWordsUpTo 6 (lengthBoundCeil 6)).card = 564221981490 := by
  rw [card_nonemptyWordsUpTo_eq_div (by omega), lengthBoundCeil_six]
  norm_num

/-! ### Section 3 Anagram equivalence relation and quotient class count -/

/-- The anagram equivalence relation on `List (Fin k)` (`arXiv:1708.06452v9`, `main.tex`
lines 157–159): `w₁ ~ w₂` iff every base-`k` digit has the same multiplicity in `w₁` and `w₂`. -/
@[expose] def anagramSetoid (k : ℕ) : Setoid (List (Fin k)) where
  r w₁ w₂ := ∀ b : Fin k, w₁.count b = w₂.count b
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h b ↦ (h b).symm
      trans := fun h₁ h₂ b ↦ (h₁ b).trans (h₂ b) }

/-- `𝒫_k` is constant on anagram equivalence classes (`main.tex` line 159). -/
theorem peaPattern_respects_anagram {k : ℕ} {w₁ w₂ : List (Fin k)}
    (h : (anagramSetoid k).r w₁ w₂) :
    peaPattern k w₁ = peaPattern k w₂ :=
  peaPattern_eq_of_count_eq h

/-- Multiplicity vectors `(Fin k → Fin (l + 1))` of length at most `l` containing at least one
nonzero digit (the nonempty nonzero anagram classes up to length `l`, `main.tex` lines 162–166). -/
def nonemptyNonzeroCounts (k l : ℕ) : Finset (Fin k → Fin (l + 1)) :=
  Finset.univ.filter fun c ↦
    ∑ b : Fin k, (c b).val ≤ l ∧ ∃ b : Fin k, b.val ≠ 0 ∧ 0 < (c b).val

@[simp] lemma mem_nonemptyNonzeroCounts {k l : ℕ} {c : Fin k → Fin (l + 1)} :
    c ∈ nonemptyNonzeroCounts k l ↔
      ∑ b : Fin k, (c b).val ≤ l ∧ ∃ b : Fin k, b.val ≠ 0 ∧ 0 < (c b).val := by
  simp [nonemptyNonzeroCounts]

private def boundedCounts (k l : ℕ) : Finset (Fin k → Fin (l + 1)) :=
  Finset.univ.filter fun c ↦ ∑ b : Fin k, (c b).val ≤ l

private def zeroOnlyCounts (k l : ℕ) : Finset (Fin k → Fin (l + 1)) :=
  Finset.univ.image fun m : Fin (l + 1) ↦ fun b : Fin k ↦ if b.val = 0 then m else 0

private lemma multiset_sum_count {α : Type*} [Fintype α] [DecidableEq α] (m : Multiset α) :
    ∑ a : α, m.count a = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hsplit : (∑ a : α, (x ::ₘ s).count a) =
        (∑ a : α, s.count a) + ∑ a : α, if x = a then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Multiset.count_cons]
      by_cases hxa : x = a <;> simp [hxa, eq_comm]
    have h1 : (∑ a : α, if x = a then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    rw [hsplit, ih, h1, Multiset.card_cons]

private lemma card_sum_replicate {k : ℕ} (T : Finset (Fin k)) (f : Fin k → ℕ) :
    (∑ b ∈ T, Multiset.replicate (f b) b.succ).card = ∑ b ∈ T, f b := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, Multiset.card_replicate, ih]

private lemma count_sum_replicate_succ {k : ℕ} (T : Finset (Fin k)) (f : Fin k → ℕ)
    (d : Fin k) :
    (∑ b ∈ T, Multiset.replicate (f b) b.succ).count d.succ = if d ∈ T then f d else 0 := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate, ih]
    by_cases had : d = a
    · subst had
      simp [ha]
    · have hne : a.succ ≠ d.succ := fun h ↦ had (Fin.succ_inj.mp h).symm
      simp [hne, had]

private lemma card_boundedCounts (k l : ℕ) :
    (boundedCounts k l).card = Nat.choose (k + l) l := by
  have hbij : (boundedCounts k l).card = (Finset.univ : Finset (Sym (Fin (k + 1)) l)).card := by
    refine (Finset.card_bij
      (fun (s : Sym (Fin (k + 1)) l) _ ↦
        fun b : Fin k ↦
          ⟨s.1.count b.succ, Nat.lt_succ_of_le ((Multiset.count_le_card b.succ s.1).trans_eq s.2)⟩)
      ?_ ?_ ?_).symm
    · intro s _
      rw [boundedCounts, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have htot := multiset_sum_count s.1
      rw [s.2, Fin.sum_univ_succ] at htot
      dsimp only
      omega
    · intro s₁ _ s₂ _ heq
      apply Subtype.ext
      ext i
      have hsucc : ∀ b : Fin k, s₁.1.count b.succ = s₂.1.count b.succ := fun b ↦
        congrArg Fin.val (congrFun heq b)
      have htot₁ := multiset_sum_count s₁.1
      have htot₂ := multiset_sum_count s₂.1
      rw [s₁.2, Fin.sum_univ_succ] at htot₁
      rw [s₂.2, Fin.sum_univ_succ] at htot₂
      have hsum_eq : ∑ b : Fin k, s₁.1.count b.succ = ∑ b : Fin k, s₂.1.count b.succ :=
        Finset.sum_congr rfl fun b _ ↦ hsucc b
      have h0 : s₁.1.count 0 = s₂.1.count 0 := by omega
      exact Fin.cases h0 hsucc i
    · intro c hc
      rw [boundedCounts, Finset.mem_filter] at hc
      set m : Multiset (Fin (k + 1)) :=
        Multiset.replicate (l - ∑ b : Fin k, (c b).val) (0 : Fin (k + 1)) +
          ∑ b : Fin k, Multiset.replicate (c b).val b.succ
      have hm_card : m.card = l := by
        rw [Multiset.card_add, Multiset.card_replicate, card_sum_replicate]
        have hle := hc.2
        omega
      refine ⟨⟨m, hm_card⟩, Finset.mem_univ _, ?_⟩
      funext d
      apply Fin.ext
      dsimp only [m]
      rw [Multiset.count_add, Multiset.count_replicate,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero d).symm), zero_add,
        count_sum_replicate_succ Finset.univ (fun b ↦ (c b).val) d,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ d) h)]
  rw [hbij, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  have harg : k + 1 + l - 1 = k + l := by omega
  rw [harg]

private lemma card_zeroOnlyCounts {k l : ℕ} (hk : 1 ≤ k) :
    (zeroOnlyCounts k l).card = l + 1 := by
  rw [zeroOnlyCounts, Finset.card_image_of_injective]
  · simp
  · intro m₁ m₂ heq
    have h0 := congrFun heq ⟨0, hk⟩
    simpa using h0

private lemma zeroOnlyCounts_subset_boundedCounts {k l : ℕ} (hk : 1 ≤ k) :
    zeroOnlyCounts k l ⊆ boundedCounts k l := by
  intro c hc
  rw [zeroOnlyCounts, Finset.mem_image] at hc
  obtain ⟨m, _, rfl⟩ := hc
  rw [boundedCounts, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp only [↓reduceIte]; exact Nat.lt_succ_iff.mp m.2
  · intro b _ hb
    have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
    simp [hb0]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma nonemptyNonzeroCounts_eq_sdiff (k l : ℕ) :
    nonemptyNonzeroCounts k l = boundedCounts k l \ zeroOnlyCounts k l := by
  ext c
  rw [mem_nonemptyNonzeroCounts, Finset.mem_sdiff, boundedCounts, Finset.mem_filter,
    zeroOnlyCounts, Finset.mem_image]
  constructor
  · rintro ⟨hle, b, hb0, hbpos⟩
    refine ⟨⟨Finset.mem_univ _, hle⟩, ?_⟩
    rintro ⟨m, _, rfl⟩
    simp [hb0] at hbpos
  · rintro ⟨⟨_, hle⟩, hnot⟩
    refine ⟨hle, ?_⟩
    by_contra hnone
    push Not at hnone
    by_cases hk0 : 0 < k
    · apply hnot
      refine ⟨c ⟨0, hk0⟩, Finset.mem_univ _, ?_⟩
      funext b
      by_cases hb0 : b.val = 0
      · have hbeq : b = ⟨0, hk0⟩ := Fin.ext hb0
        simp [hbeq]
      · simp only [hb0, ↓reduceIte]
        exact (Fin.ext (Nat.eq_zero_of_le_zero (hnone b hb0))).symm
    · apply hnot
      refine ⟨0, Finset.mem_univ _, ?_⟩
      funext b
      exact absurd b.2 (by omega)

/-- **Section 3 Quotient Class Count** (`arXiv:1708.06452v9`, `main.tex` lines 162–163): for every
base `k ≥ 2` and length bound `l : ℕ`, the number of nonempty anagram equivalence classes of length
at most `l` containing at least one nonzero digit is `Nat.choose (k + l) l - l - 1`. -/
theorem card_nonemptyNonzeroCounts {k l : ℕ} (hk : 2 ≤ k) :
    (nonemptyNonzeroCounts k l).card = Nat.choose (k + l) l - l - 1 := by
  rw [nonemptyNonzeroCounts_eq_sdiff, Finset.card_sdiff_of_subset
    (zeroOnlyCounts_subset_boundedCounts (by omega : 1 ≤ k)),
    card_boundedCounts, card_zeroOnlyCounts (by omega : 1 ≤ k)]
  omega

/-- Canonical sorted word representative in `List (Fin k)` for a count vector `c`. -/
@[expose] def anagramRep {k l : ℕ} (c : Fin k → Fin (l + 1)) : List (Fin k) :=
  (List.finRange k).flatMap fun b ↦ List.replicate (c b).val b

private lemma count_flatMap_finRange {k : ℕ} (f : Fin k → ℕ) (d : Fin k) :
    ((List.finRange k).flatMap fun b ↦ List.replicate (f b) b).count d = f d := by
  rw [List.count_flatMap]
  have hfwd : ((List.finRange k).map (List.count d ∘ fun b : Fin k ↦ List.replicate (f b) b)).sum =
      ∑ b : Fin k, (List.replicate (f b) b).count d := by
    have hnodup : (List.finRange k).Nodup := List.nodup_finRange k
    have htoFinset : (List.finRange k).toFinset = Finset.univ := by ext b; simp
    rw [← htoFinset, ← List.sum_toFinset _ hnodup]
    rfl
  rw [hfwd, Finset.sum_eq_single d]
  · simp
  · intro b _ hbd
    simp [List.count_replicate, hbd]
  · intro h
    exact absurd (Finset.mem_univ d) h

@[simp] lemma count_anagramRep {k l : ℕ} (c : Fin k → Fin (l + 1)) (d : Fin k) :
    (anagramRep c).count d = (c d).val :=
  count_flatMap_finRange (fun b ↦ (c b).val) d

lemma length_anagramRep {k l : ℕ} (c : Fin k → Fin (l + 1)) :
    (anagramRep c).length = ∑ b : Fin k, (c b).val := by
  rw [← sum_count_eq_length]
  refine Finset.sum_congr rfl fun b _ ↦ count_anagramRep c b

/-- Explicit equivalence between `nonemptyNonzeroCounts k l` and the quotient of valid nonempty
nonzero-containing words of length at most `l` by the anagram equivalence relation `anagramSetoid k`
(`main.tex` lines 157–166). -/
noncomputable def nonemptyNonzeroCounts_equiv_anagramQuotient (k l : ℕ) :
    {c // c ∈ nonemptyNonzeroCounts k l} ≃
      Quotient (Setoid.comap
        (fun w : {w : List (Fin k) // w.length ≤ l ∧ ∃ b ∈ w, b.val ≠ 0} ↦ w.1)
        (anagramSetoid k)) where
  toFun c := Quotient.mk _ ⟨anagramRep c.1, by
    obtain ⟨hle, b, hb0, hbpos⟩ := mem_nonemptyNonzeroCounts.mp c.2
    refine ⟨(length_anagramRep c.1).trans_le hle, b, ?_, hb0⟩
    rw [← List.count_pos_iff, count_anagramRep]
    exact hbpos⟩
  invFun q := Quotient.liftOn q
    (fun w ↦ ⟨fun b ↦ ⟨w.1.count b, Nat.lt_succ_of_le (List.count_le_length.trans w.2.1)⟩, by
      rw [mem_nonemptyNonzeroCounts]
      refine ⟨?_, ?_⟩
      · simpa [sum_count_eq_length] using w.2.1
      · obtain ⟨b, hbw, hb0⟩ := w.2.2
        exact ⟨b, hb0, List.count_pos_iff.mpr hbw⟩⟩)
    (fun w₁ w₂ h ↦ by
      apply Subtype.ext
      funext b
      exact Fin.ext (h b))
  left_inv c := by
    apply Subtype.ext
    funext b
    exact Fin.ext (count_anagramRep c.1 b)
  right_inv q := by
    refine Quotient.inductionOn q fun w ↦ ?_
    apply Quotient.sound
    intro b
    exact count_anagramRep _ b

end Papers.arxiv_1708_06452
