module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Ndoundam, Stephane Gael R. Ekodeck, "A
   Novel Approach of Pseudorandomly sorted list-based Steganography", arXiv:1703.02451,
   https://arxiv.org/abs/1703.02451. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Char
public import Mathlib.Data.List.Lex
public import Papers.arxiv_1703_02451.Defs
public import Papers.arxiv_1703_02451.FirstApproach
public import Papers.arxiv_1703_02451.SecondApproach

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Embedding Capacity, Proposition 1, and Corollary 1 (`arXiv:1703.02451`, Section 6.3)

This module formalizes Section 6.3 Evaluation (`main.tex`,
lines 421–454), including Proposition 1 (`main.tex:430-435`), the Stirling substitution
(`main.tex:438-445`), Corollary 1 (`main.tex:447-452`), the Hioki capacity comparison
(`main.tex:427`), the `n ≫ l` growth property (`main.tex:32, 747-757`), and a joint non-vacuity
witness on a genuine `StringCoverList`.

## Main definitions

- `totalCoverBits`, `avgStringBitLength`, `avgRowBitLength`, `embeddingCapacity`: bit-level
  cover size and capacity (`main.tex:424`).
- `prop1Capacity`: printed Proposition 1 formula `(m - 1) * (log₂(n!) - 1) / (n * l)`
  (`main.tex:433`).
- `trueStringCapacity`: true string-average capacity `(m - 1) * (log₂(n!) - 1) / (m * n * l)`.
- `stirlingApprox` / `stirlingCapacity`: Stirling substitution from `main.tex:440, 444`.
- `corollary1Capacity`: printed Corollary 1 formula (`main.tex:450`).

## Main results

- `proposition1_repaired_stringAvg` & `proposition1_of_rowAvg`: sharp repairs of Proposition 1
  under string-average (`m * n * l` cover bits) and row-average (`n * l` cover bits) conventions.
- `proposition1_literal_ne_trueCapacity` & `proposition1_literal_exceeds_one`: disproof of the
  literal string-average formula in Proposition 1 (`main.tex:430-435`) for all `n ≥ 3, m ≥ 2,
  l > 0`, showing it overstates capacity by a factor of `m` and can exceed `1`.
- `stirlingCapacity_eq_split`: exact algebraic simplification of `main.tex:444` showing the
  `log₂(√(2πn))` term retains a `1 / n` factor.
- `stirling_log_factorial_bounds` & `prop1Capacity_sub_stirlingCapacity_bounds`: Robbins's
  `0 ≤ log(n!) - log(n^n e^{-n} √(2πn)) ≤ 1 / (12 n)` error bound derived from
  `Mathlib.Analysis.SpecialFunctions.Stirling`, yielding `O(1 / n²)` accuracy and true Stirling
  asymptotic equivalence (`prop1Capacity_isEquivalent_stirlingCapacity`).
- `corollary1_gt_stirlingCapacity`, `corollary1_gt_prop1Capacity`, and
  `corollary1_div_prop1Capacity_tendsto`: disproof of Corollary 1 (`main.tex:447-452`) for all
  `n ≥ 2, m ≥ 2, l > 0`, proving it strictly exceeds both `stirlingCapacity` and `prop1Capacity`
  and has asymptotic ratio `3 / 2 ≠ 1`.
- `joint_nonvacuity_stringCoverList`: concrete non-degenerate `4 × 3` `StringCoverList` witness
  jointly satisfying all standing assumptions and demonstrating round-trip recovery together with
  the Proposition 1, Corollary 1, and literal Step 3.5 discrepancies.
-/

public section

namespace Papers.arxiv_1703_02451

open Asymptotics Filter Topology

/-! ### Bit-Level Cover Size and Capacity Definitions (`main.tex:422-452`) -/

/-- Total number of bits contained in an `n × m` cover list `L` with per-entry bit length
`bitLen`. -/
def totalCoverBits {n m : ℕ} {α : Type*} (bitLen : α → ℕ) (L : CoverList n m α) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin m, bitLen (L i j)

/-- Average bit length of a string in an `n × m` cover list `L` (total bits divided by the
`n * m` entries). -/
noncomputable def avgStringBitLength {n m : ℕ} {α : Type*} (bitLen : α → ℕ)
    (L : CoverList n m α) : ℝ :=
  (totalCoverBits bitLen L : ℝ) / ((n * m : ℕ) : ℝ)

/-- Average bit length of a row (line) in an `n × m` cover list `L` (total bits divided by `n`). -/
noncomputable def avgRowBitLength {n m : ℕ} {α : Type*} (bitLen : α → ℕ)
    (L : CoverList n m α) : ℝ :=
  (totalCoverBits bitLen L : ℝ) / (n : ℝ)

/-- Embedding capacity (`main.tex:145, 424`): ratio of secret message bits to stego cover bits. -/
noncomputable def embeddingCapacity (secretBits coverBits : ℝ) : ℝ :=
  secretBits / coverBits

/-- Discrete maximum secret bit length for the First Approach (`main.tex:195`). -/
def firstApproachMaxBits (n m : ℕ) : ℕ :=
  m * maxBlockBits n

/-- Discrete maximum secret bit length for the Second Approach (`main.tex:298`). -/
def secondApproachMaxBits (n m : ℕ) : ℕ :=
  (m - 1) * maxBlockBits n

/-- Continuous maximum secret bit length for the First Approach (`main.tex:427`):
`m * (log₂(n!) - 1)`. -/
noncomputable def firstApproachContBits (n m : ℕ) : ℝ :=
  (m : ℝ) * (Real.logb 2 (Nat.factorial n) - 1)

/-- Continuous maximum secret bit length for the Second Approach (`main.tex:427`):
`(m - 1) * (log₂(n!) - 1)`. -/
noncomputable def secondApproachContBits (n m : ℕ) : ℝ :=
  ((m : ℝ) - 1) * (Real.logb 2 (Nat.factorial n) - 1)

/-- Printed Proposition 1 capacity expression (`main.tex:433`):
`(m - 1) * (log₂(n!) - 1) / (n * l)`. -/
noncomputable def prop1Capacity (n m : ℕ) (l : ℝ) : ℝ :=
  ((m : ℝ) - 1) * (Real.logb 2 (Nat.factorial n) - 1) / ((n : ℝ) * l)

/-- True string-average Second Approach capacity:
`(m - 1) * (log₂(n!) - 1) / (m * n * l)`. -/
noncomputable def trueStringCapacity (n m : ℕ) (l : ℝ) : ℝ :=
  ((m : ℝ) - 1) * (Real.logb 2 (Nat.factorial n) - 1) / ((m : ℝ) * (n : ℝ) * l)

/-- Stirling's factorial approximation (`main.tex:440`): `n^n * e^{-n} * √(2πn)`. -/
noncomputable def stirlingApprox (n : ℕ) : ℝ :=
  (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (2 * Real.pi * (n : ℝ))

/-- Intermediate Stirling substitution formula (`main.tex:444`):
`(m - 1) * (log₂(n^n e^{-n} √(2πn)) - 1) / (n * l)`. -/
noncomputable def stirlingCapacity (n m : ℕ) (l : ℝ) : ℝ :=
  ((m : ℝ) - 1) * (Real.logb 2 (stirlingApprox n) - 1) / ((n : ℝ) * l)

/-- True string-average Stirling capacity with denominator `m * n * l`. -/
noncomputable def trueStringStirlingCapacity (n m : ℕ) (l : ℝ) : ℝ :=
  ((m : ℝ) - 1) * (Real.logb 2 (stirlingApprox n) - 1) / ((m : ℝ) * (n : ℝ) * l)

/-- Printed Corollary 1 capacity expression (`main.tex:450`):
`(m - 1) * log₂(n * e^{-1} * √(2πn)) / l + (-m + 1) / (n * l)`. -/
noncomputable def corollary1Capacity (n m : ℕ) (l : ℝ) : ℝ :=
  ((m : ℝ) - 1) * Real.logb 2 ((n : ℝ) * Real.exp (-1) * Real.sqrt (2 * Real.pi * (n : ℝ))) / l +
    (-(m : ℝ) + 1) / ((n : ℝ) * l)

/-! ### Proposition 1: Exact Cover Bit-Length, Disproof, and Sharp Repairs (`main.tex:422-436`) -/

/-- Total cover bits of an `n × m` list equal `m * n * avgStringBitLength`. -/
theorem totalCoverBits_eq_mul_avgStringBitLength {n m : ℕ} {α : Type*}
    (hn : 0 < n) (hm : 0 < m) (bitLen : α → ℕ) (L : CoverList n m α) :
    (totalCoverBits bitLen L : ℝ) = (m : ℝ) * (n : ℝ) * avgStringBitLength bitLen L := by
  unfold avgStringBitLength
  have hnm : ((n * m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero hn.ne' hm.ne')
  push_cast
  field_simp [hnm]

/-- Total cover bits of an `n × m` list equal `n * avgRowBitLength`. -/
theorem totalCoverBits_eq_mul_avgRowBitLength {n m : ℕ} {α : Type*}
    (hn : 0 < n) (bitLen : α → ℕ) (L : CoverList n m α) :
    (totalCoverBits bitLen L : ℝ) = (n : ℝ) * avgRowBitLength bitLen L := by
  unfold avgRowBitLength
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn']

/-- Helper: `log₂(n!) ≥ Nat.log 2 (n!)` for all `n`. -/
theorem nat_log_two_factorial_le_logb (n : ℕ) :
    (Nat.log 2 (Nat.factorial n) : ℝ) ≤ Real.logb 2 (Nat.factorial n) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 (Nat.factorial n) ≤ (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.factorial_ne_zero n)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 (Nat.factorial n) := by positivity
  calc
    (Nat.log 2 (Nat.factorial n) : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (Nat.factorial n)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    _ ≤ Real.logb 2 (Nat.factorial n) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hpow

/-- For `n ≥ 3`, `Real.logb 2 (n!) > 2` (since `n! ≥ 6 > 4 = 2²`). -/
theorem two_lt_logb_two_factorial {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) < Real.logb 2 (Nat.factorial n) := by
  have h6 : (6 : ℝ) ≤ (Nat.factorial n : ℝ) := by
    exact_mod_cast le_trans (by decide : 6 ≤ Nat.factorial 3) (Nat.factorial_le hn)
  have h4 : (2 : ℝ) ^ (2 : ℕ) < (Nat.factorial n : ℝ) := by linarith
  calc
    (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    _ < Real.logb 2 (Nat.factorial n) :=
      Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h4

/-- For `n ≥ 2`, the discrete block width `maxBlockBits n = ⌊log₂(n!)⌋ - 1` is bounded above by
`log₂(n!) - 1`. -/
theorem maxBlockBits_le_logb_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (maxBlockBits n : ℝ) ≤ Real.logb 2 (Nat.factorial n) - 1 := by
  have hfac : 2 ≤ Nat.factorial n :=
    le_trans (by decide : 2 ≤ Nat.factorial 2) (Nat.factorial_le hn)
  have hlog1 : 1 ≤ Nat.log 2 (Nat.factorial n) := by
    rw [Nat.le_log_iff_pow_le (by omega) (by omega)]
    simpa using hfac
  have hcast : (maxBlockBits n : ℝ) = (Nat.log 2 (Nat.factorial n) : ℝ) - 1 := by
    unfold maxBlockBits
    rw [Nat.cast_sub hlog1, Nat.cast_one]
  rw [hcast]
  linarith [nat_log_two_factorial_le_logb n]

/-- Discrete Second Approach max bits are bounded by the continuous expression
`secondApproachContBits n m` for `n ≥ 2, m ≥ 1`. -/
theorem secondApproachMaxBits_le_contBits {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (secondApproachMaxBits n m : ℝ) ≤ secondApproachContBits n m := by
  unfold secondApproachMaxBits secondApproachContBits
  rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  exact mul_le_mul_of_nonneg_left (maxBlockBits_le_logb_sub_one hn) hm0

/-- Sharp repair of Proposition 1 (`main.tex:430-435`) under the string-average convention
(`l = avgStringBitLength`): since an `n × m` list holds `n * m` strings of total bit length
`m * n * l`, the exact continuous capacity is `trueStringCapacity n m l` and the discrete payload
capacity is bounded above by `trueStringCapacity n m l`. -/
theorem proposition1_repaired_stringAvg {n m : ℕ} {α : Type*}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (bitLen : α → ℕ) (L : CoverList n m α)
    (hl : 0 < avgStringBitLength bitLen L) :
    embeddingCapacity (secondApproachContBits n m) (totalCoverBits bitLen L) =
      trueStringCapacity n m (avgStringBitLength bitLen L) ∧
    embeddingCapacity (secondApproachMaxBits n m) (totalCoverBits bitLen L) ≤
      trueStringCapacity n m (avgStringBitLength bitLen L) := by
  have htot := totalCoverBits_eq_mul_avgStringBitLength (by omega) hm bitLen L
  have hcont :
      embeddingCapacity (secondApproachContBits n m) (totalCoverBits bitLen L) =
        trueStringCapacity n m (avgStringBitLength bitLen L) := by
    unfold embeddingCapacity secondApproachContBits trueStringCapacity
    rw [htot]
  refine ⟨hcont, ?_⟩
  rw [← hcont]
  unfold embeddingCapacity
  have hcov_pos : (0 : ℝ) < (totalCoverBits bitLen L : ℝ) := by
    rw [htot]
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact div_le_div_of_nonneg_right (secondApproachMaxBits_le_contBits hn hm) hcov_pos.le

/-- Alternative repair of Proposition 1 (`main.tex:430-435`): if `l` denotes the average bit
length of a *row* (line) rather than of an individual string (so cover size is `n * l`, matching
`main.tex:429`), then `prop1Capacity` holds identically. -/
theorem proposition1_of_rowAvg {n m : ℕ} {α : Type*}
    (hn : 0 < n) (bitLen : α → ℕ) (L : CoverList n m α) :
    embeddingCapacity (secondApproachContBits n m) (totalCoverBits bitLen L) =
      prop1Capacity n m (avgRowBitLength bitLen L) := by
  unfold embeddingCapacity secondApproachContBits prop1Capacity
  rw [totalCoverBits_eq_mul_avgRowBitLength hn bitLen L]

/-- Relation between the printed Proposition 1 formula and the true string-average capacity:
`prop1Capacity n m l = m * trueStringCapacity n m l`. -/
theorem prop1Capacity_eq_mul_trueStringCapacity {n m : ℕ} (hm : m ≠ 0) (l : ℝ) :
    prop1Capacity n m l = (m : ℝ) * trueStringCapacity n m l := by
  unfold prop1Capacity trueStringCapacity
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  field_simp [hm']

/-- Disproof of the literal string-average statement of Proposition 1 (`main.tex:430-435`):
for EVERY `n ≥ 3`, `m ≥ 2`, and `l > 0`, the printed formula `prop1Capacity n m l` strictly
exceeds (and hence is unequal to) the true string-average capacity `trueStringCapacity n m l`. -/
theorem proposition1_literal_ne_trueCapacity {n m : ℕ} {l : ℝ}
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hl : 0 < l) :
    trueStringCapacity n m l < prop1Capacity n m l ∧
      trueStringCapacity n m l ≠ prop1Capacity n m l := by
  have hlog : (1 : ℝ) < Real.logb 2 (Nat.factorial n) := by
    linarith [two_lt_logb_two_factorial hn]
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have : (0 : ℝ) < (m : ℝ) := by positivity
  have hpos : 0 < trueStringCapacity n m l := by
    unfold trueStringCapacity
    have hnum : 0 < ((m : ℝ) - 1) * (Real.logb 2 (Nat.factorial n) - 1) := by
      have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have : (0 : ℝ) < Real.logb 2 (Nat.factorial n) - 1 := by linarith
      positivity
    have hden : 0 < (m : ℝ) * (n : ℝ) * l := by positivity
    exact div_pos hnum hden
  have hlt : trueStringCapacity n m l < prop1Capacity n m l := by
    rw [prop1Capacity_eq_mul_trueStringCapacity (by omega)]
    nlinarith
  exact ⟨hlt, ne_of_lt hlt⟩

/-- Because Proposition 1 omits the column factor `m` from the denominator `m * n * l`, for any
`n ≥ 3` and `l > 0` there exists `m ≥ 2` where `prop1Capacity n m l > 1` (exceeding 100% of
cover size). -/
theorem proposition1_literal_exceeds_one {n : ℕ} {l : ℝ} (hn : 3 ≤ n) (hl : 0 < l) :
    ∃ m : ℕ, 2 ≤ m ∧ 1 < prop1Capacity n m l := by
  have hlog : 0 < Real.logb 2 (Nat.factorial n) - 1 := by
    linarith [two_lt_logb_two_factorial hn]
  have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) * l / (Real.logb 2 (Nat.factorial n) - 1))
  refine ⟨k + 2, by omega, ?_⟩
  unfold prop1Capacity
  have hden : 0 < (n : ℝ) * l := by positivity
  rw [one_lt_div hden]
  have hmul : (n : ℝ) * l < (k : ℝ) * (Real.logb 2 (Nat.factorial n) - 1) := by
    exact (div_lt_iff₀ hlog).mp hk
  have hk_lt : (k : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by
    push_cast
    linarith
  have hstep : (k : ℝ) * (Real.logb 2 (Nat.factorial n) - 1) <
      (((k + 2 : ℕ) : ℝ) - 1) * (Real.logb 2 (Nat.factorial n) - 1) :=
    mul_lt_mul_of_pos_right hk_lt hlog
  linarith

/-- Under true cover size `m * n * l`, the First Approach continuous capacity is independent of
the column count `m` (the factor `m` cancels identically). -/
theorem firstApproach_trueStringCapacity_indep_of_m {n m : ℕ} (hm : m ≠ 0) (l : ℝ) :
    firstApproachContBits n m / ((m : ℝ) * (n : ℝ) * l) =
      (Real.logb 2 (Nat.factorial n) - 1) / ((n : ℝ) * l) := by
  unfold firstApproachContBits
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  field_simp [hm']

/-- Comparison with Hioki's single-column permutation capacity (`main.tex:427`): for `n ≥ 3`
and `m ≥ 2`, `m * (log₂(n!) - 1) > log₂(n!)`. -/
theorem hioki_capacity_comparison {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    Real.logb 2 (Nat.factorial n) < firstApproachContBits n m := by
  unfold firstApproachContBits
  have hlog : (2 : ℝ) < Real.logb 2 (Nat.factorial n) := two_lt_logb_two_factorial hn
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

/-! ### Stirling Bounds, Exact Algebraic Split, and Corollary 1 Disproof (`main.tex:438-453`) -/

/-- `stirlingApprox n` is strictly positive for every `n ≥ 1`. -/
theorem stirlingApprox_pos {n : ℕ} (hn : 1 ≤ n) : 0 < stirlingApprox n := by
  unfold stirlingApprox
  have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have : (0 : ℝ) < Real.pi := Real.pi_pos
  positivity

/-- Identity rewriting `stirlingApprox n` in Mathlib's `Stirling` convention. -/
theorem stirlingApprox_eq_sqrt_mul_div_pow (n : ℕ) :
    stirlingApprox n = Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
  unfold stirlingApprox
  rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_mul_inv]
  ring

/-- Exact algebraic expansion of `Real.logb 2 (stirlingApprox n)` for `n ≥ 1`. -/
theorem logb_two_stirlingApprox {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (stirlingApprox n) =
      (n : ℝ) * Real.logb 2 ((n : ℝ) * Real.exp (-1)) +
        Real.logb 2 (Real.sqrt (2 * Real.pi * (n : ℝ))) := by
  unfold stirlingApprox
  have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have : (0 : ℝ) < Real.pi := Real.pi_pos
  have hprod : (n : ℝ) ^ n * Real.exp (-(n : ℝ)) = ((n : ℝ) * Real.exp (-1)) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [hprod, Real.logb_mul (by positivity) (by positivity), Real.logb_pow]

/-- Exact algebraic simplification of `main.tex:444` (the sharp algebraic repair of Corollary 1):
dividing `log₂(n^n e^{-n} √(2πn)) - 1` by `n` yields `log₂(n e⁻¹)` PLUS `(1/n) * log₂(√(2πn))`,
not `log₂(n e⁻¹ √(2πn))`. -/
theorem stirlingCapacity_eq_split {n m : ℕ} {l : ℝ} (hn : 1 ≤ n) (hl : l ≠ 0) :
    stirlingCapacity n m l =
      ((m : ℝ) - 1) * Real.logb 2 ((n : ℝ) * Real.exp (-1)) / l +
      ((m : ℝ) - 1) * Real.logb 2 (Real.sqrt (2 * Real.pi * (n : ℝ))) / ((n : ℝ) * l) +
      (-(m : ℝ) + 1) / ((n : ℝ) * l) := by
  unfold stirlingCapacity
  rw [logb_two_stirlingApprox hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn', hl]
  ring

/-- Corresponding exact algebraic split for the true string-average Stirling capacity (with
denominator `m * n * l`). -/
theorem trueStringStirlingCapacity_eq_split {n m : ℕ} {l : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : l ≠ 0) :
    trueStringStirlingCapacity n m l =
      ((m : ℝ) - 1) * Real.logb 2 ((n : ℝ) * Real.exp (-1)) / ((m : ℝ) * l) +
      ((m : ℝ) - 1) * Real.logb 2 (Real.sqrt (2 * Real.pi * (n : ℝ))) / ((m : ℝ) * (n : ℝ) * l) +
      (-(m : ℝ) + 1) / ((m : ℝ) * (n : ℝ) * l) := by
  unfold trueStringStirlingCapacity
  rw [logb_two_stirlingApprox hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp [hn', hm', hl]
  ring

/-- Exact closed-form discrepancy between Corollary 1's printed formula (`main.tex:450`) and
the Stirling substitution (`main.tex:444`). -/
theorem corollary1Capacity_sub_stirlingCapacity {n m : ℕ} {l : ℝ} (hn : 1 ≤ n) (hl : l ≠ 0) :
    corollary1Capacity n m l - stirlingCapacity n m l =
      ((m : ℝ) - 1) * ((n : ℝ) - 1) *
        Real.logb 2 (Real.sqrt (2 * Real.pi * (n : ℝ))) / ((n : ℝ) * l) := by
  rw [stirlingCapacity_eq_split hn hl]
  unfold corollary1Capacity
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlog :
      Real.logb 2 ((n : ℝ) * Real.exp (-1) * Real.sqrt (2 * Real.pi * (n : ℝ))) =
        Real.logb 2 ((n : ℝ) * Real.exp (-1)) +
          Real.logb 2 (Real.sqrt (2 * Real.pi * (n : ℝ))) :=
    Real.logb_mul (by positivity) (by positivity)
  rw [hlog]
  have hn' : (n : ℝ) ≠ 0 := hn0.ne'
  field_simp [hn', hl]
  ring

/-- Disproof of Corollary 1 (`main.tex:447-452`) against `main.tex:444`: for EVERY `n ≥ 2`,
`m ≥ 2`, and `l > 0`, Corollary 1's printed formula strictly exceeds `stirlingCapacity n m l`. -/
theorem corollary1_gt_stirlingCapacity {n m : ℕ} {l : ℝ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hl : 0 < l) :
    stirlingCapacity n m l < corollary1Capacity n m l ∧
      stirlingCapacity n m l ≠ corollary1Capacity n m l := by
  have hdiff := corollary1Capacity_sub_stirlingCapacity (m := m) (by omega : 1 ≤ n) hl.ne'
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (2 * Real.pi * (n : ℝ)) := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgt1 : (1 : ℝ) < 2 * Real.pi * (n : ℝ) := by nlinarith
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hlog_pos : 0 < Real.logb 2 (Real.sqrt (2 * Real.pi * (n : ℝ))) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) hsqrt_gt1
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have : (0 : ℝ) < (n : ℝ) := by linarith
  have hpos : 0 < corollary1Capacity n m l - stirlingCapacity n m l := by
    rw [hdiff]
    positivity
  exact ⟨by linarith, by linarith⟩

private theorem log_stirlingSeq_sub_log_sqrt_pi_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) =
      Real.log (Nat.factorial n) - Real.log (stirlingApprox n) := by
  have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  rw [Stirling.log_stirlingSeq_formula n, stirlingApprox_eq_sqrt_mul_div_pow n]
  have hsqrt_mul : Real.sqrt (2 * Real.pi * (n : ℝ)) =
      Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_mul hpi.le]
    congr 1
    ring
  rw [hsqrt_mul]
  conv_rhs =>
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt h2n.le, Real.log_pow]
  ring

private theorem log_stirlingSeq_telescope {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + k)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + k : ℕ) : ℝ))
  | 0 => by simp
  | k + 1 => by
    have ih := log_stirlingSeq_telescope hn k
    have hstep := Stirling.log_stirlingSeq_sdiff_le (n + k)
    have hnk : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + k)
    have halg :
        (1 : ℝ) / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + k : ℕ) : ℝ)) - 1 / (12 * ((n + k + 1 : ℕ) : ℝ)) := by
      have hcast : ((n + k + 1 : ℕ) : ℝ) = ((n + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [hnk.ne', (show ((n + k : ℕ) : ℝ) + 1 ≠ 0 by linarith)]
      ring
    have hadd : n + (k + 1) = n + k + 1 := by omega
    rw [hadd]
    linarith

/-- Robbins's quantitative Stirling error bounds for every `n ≥ 1`, derived directly from
`Mathlib.Analysis.SpecialFunctions.Stirling`:
`0 ≤ log(n!) - log(n^n e^{-n} √(2πn)) ≤ 1 / (12 n)`. -/
theorem stirling_log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log (Nat.factorial n) - Real.log (stirlingApprox n) ∧
      Real.log (Nat.factorial n) - Real.log (stirlingApprox n) ≤ 1 / (12 * (n : ℝ)) := by
  rw [← log_stirlingSeq_sub_log_sqrt_pi_eq hn]
  constructor
  · have hle : Real.sqrt Real.pi ≤ Stirling.stirlingSeq n :=
      Stirling.sqrt_pi_le_stirlingSeq (by omega)
    have hlog : Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq n) :=
      Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos) hle
    linarith
  · have hshift : Tendsto (fun k : ℕ ↦ n + k) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun k hk ↦ by omega⟩
    have hlim_lhs :
        Tendsto (fun k : ℕ ↦
          Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + k)))
          atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
      have hseq := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift).log
        (Real.sqrt_pos.mpr Real.pi_pos).ne'
      exact tendsto_const_nhds.sub hseq
    have hlim_rhs :
        Tendsto (fun k : ℕ ↦ 1 / (12 * (n : ℝ)) - 1 / (12 * ((n + k : ℕ) : ℝ)))
          atTop (𝓝 (1 / (12 * (n : ℝ)) - 0)) := by
      have hshift' : Tendsto (fun k : ℕ ↦ ((n + k : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hshift
      have hmul : Tendsto (fun k : ℕ ↦ 12 * ((n + k : ℕ) : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12) hshift'
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (12 * ((n + k : ℕ) : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hmul
      exact tendsto_const_nhds.sub hdiv
    have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall (log_stirlingSeq_telescope hn))
    linarith

/-- Quantitative `O(1 / n²)` accuracy of `stirlingCapacity` relative to `prop1Capacity` for all
`n ≥ 1, m ≥ 1, l > 0`. -/
theorem prop1Capacity_sub_stirlingCapacity_bounds {n m : ℕ} {l : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 0 < l) :
    0 ≤ prop1Capacity n m l - stirlingCapacity n m l ∧
      prop1Capacity n m l - stirlingCapacity n m l ≤
        ((m : ℝ) - 1) / (12 * (n : ℝ) ^ 2 * l * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hrew :
      prop1Capacity n m l - stirlingCapacity n m l =
        ((m : ℝ) - 1) * (Real.log (Nat.factorial n) - Real.log (stirlingApprox n)) /
          ((n : ℝ) * l * Real.log 2) := by
    unfold prop1Capacity stirlingCapacity Real.logb
    field_simp [hn0.ne', hl.ne', hlog2.ne']
    ring
  obtain ⟨hlo, hhi⟩ := stirling_log_factorial_bounds hn
  rw [hrew]
  constructor
  · exact div_nonneg (mul_nonneg hm0 hlo) (by positivity)
  · calc
      ((m : ℝ) - 1) * (Real.log (Nat.factorial n) - Real.log (stirlingApprox n)) /
          ((n : ℝ) * l * Real.log 2)
          ≤ ((m : ℝ) - 1) * (1 / (12 * (n : ℝ))) / ((n : ℝ) * l * Real.log 2) := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hm0) (by positivity)
      _ = ((m : ℝ) - 1) / (12 * (n : ℝ) ^ 2 * l * Real.log 2) := by
            field_simp [hn0.ne', hl.ne', hlog2.ne']

/-- Disproof of Corollary 1 (`main.tex:447-452`) against Proposition 1 (`main.tex:430-435`):
for EVERY `n ≥ 2`, `m ≥ 2`, and `l > 0`, Corollary 1's printed formula strictly exceeds (and
hence never equals) `prop1Capacity n m l`. -/
theorem corollary1_gt_prop1Capacity {n m : ℕ} {l : ℝ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hl : 0 < l) :
    prop1Capacity n m l < corollary1Capacity n m l ∧
      prop1Capacity n m l ≠ corollary1Capacity n m l := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hupper :=
    (prop1Capacity_sub_stirlingCapacity_bounds (n := n) (m := m) (by omega) (by omega) hl).2
  have hgap := corollary1Capacity_sub_stirlingCapacity (m := m) (by omega : 1 ≤ n) hl.ne'
  -- Show `log(√(2πn)) > 1` for `n ≥ 2`, since `2πn ≥ 4π > 12 > 9 > e²` (as `e < 3`).
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsqrt_gt_e : Real.exp 1 < Real.sqrt (2 * Real.pi * (n : ℝ)) := by
    rw [Real.lt_sqrt (Real.exp_pos 1).le]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith [Real.exp_pos 1]
  have hlog_gt1 : (1 : ℝ) < Real.log (Real.sqrt (2 * Real.pi * (n : ℝ))) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (Real.sqrt (2 * Real.pi * (n : ℝ))) :=
        Real.log_lt_log (Real.exp_pos 1) hsqrt_gt_e
  have hstrict :
      ((m : ℝ) - 1) / (12 * (n : ℝ) ^ 2 * l * Real.log 2) <
        ((m : ℝ) - 1) * ((n : ℝ) - 1) *
          Real.logb 2 (Real.sqrt (2 * Real.pi * (n : ℝ))) / ((n : ℝ) * l) := by
    unfold Real.logb
    have hrew_rhs :
        ((m : ℝ) - 1) * ((n : ℝ) - 1) *
          (Real.log (Real.sqrt (2 * Real.pi * (n : ℝ))) / Real.log 2) / ((n : ℝ) * l) =
        ((m : ℝ) - 1) * (12 * (n : ℝ) * ((n : ℝ) - 1) *
          Real.log (Real.sqrt (2 * Real.pi * (n : ℝ)))) /
          (12 * (n : ℝ) ^ 2 * l * Real.log 2) := by
      field_simp [hn0.ne', hl.ne', hlog2.ne']
    rw [hrew_rhs]
    have hden_pos : 0 < 12 * (n : ℝ) ^ 2 * l * Real.log 2 := by positivity
    refine div_lt_div_of_pos_right ?_ hden_pos
    have hcoef : (1 : ℝ) < 12 * (n : ℝ) * ((n : ℝ) - 1) *
        Real.log (Real.sqrt (2 * Real.pi * (n : ℝ))) := by
      have : (24 : ℝ) ≤ 12 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      nlinarith
    nlinarith
  have hlt : prop1Capacity n m l < corollary1Capacity n m l := by linarith
  exact ⟨hlt, ne_of_lt hlt⟩

/-! ### Asymptotic Equivalence & `3 / 2` Divergence Ratio of Corollary 1 -/

private theorem logb_sqrt_eq {b x : ℝ} (hx : 0 ≤ x) :
    Real.logb b (Real.sqrt x) = Real.logb b x / 2 := by
  unfold Real.logb
  rw [Real.log_sqrt hx]
  ring

private theorem tendsto_logb_two_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) =
      fun n : ℕ ↦ Real.log (n : ℝ) / Real.log 2 := rfl
  rw [h]
  exact Filter.Tendsto.atTop_div_const hlog2
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem tendsto_stirlingCapacity_div_lead {m : ℕ} {l : ℝ} (hm : 2 ≤ m) (hl : 0 < l) :
    Tendsto (fun n : ℕ ↦
      stirlingCapacity n m l / (((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l)) atTop (𝓝 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    tendsto_logb_two_nat_atTop
  have h1 : Tendsto (fun n : ℕ ↦ Real.logb 2 (Real.exp (-1)) / Real.logb 2 (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_nat
  have h2 : Tendsto (fun n : ℕ ↦
      Real.logb 2 (Real.sqrt (2 * Real.pi * (n : ℝ))) / ((n : ℝ) * Real.logb 2 (n : ℝ)))
      atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hinv_nlog : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) atTop atTop :=
        Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hlog_nat
      exact tendsto_const_nhds.div_atTop hmul
    have hcomb :
        Tendsto (fun n : ℕ ↦
          (1 / 2 : ℝ) * (Real.logb 2 (2 * Real.pi) * ((1 : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)))) +
          (1 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      have ha := (hinv_nlog.const_mul (Real.logb 2 (2 * Real.pi))).const_mul (1 / 2 : ℝ)
      have hb := hinv_n.const_mul (1 / 2 : ℝ)
      simpa using ha.add hb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < n))
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [logb_sqrt_eq (by positivity), Real.logb_mul (by positivity) hn0.ne']
    field_simp [hn0.ne', hlogn_pos.ne']
  have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ))) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hlog_nat)
  have hsum : Tendsto (fun n : ℕ ↦
      1 + Real.logb 2 (Real.exp (-1)) / Real.logb 2 (n : ℝ) +
      Real.logb 2 (Real.sqrt (2 * Real.pi * (n : ℝ))) / ((n : ℝ) * Real.logb 2 (n : ℝ)) -
      1 / ((n : ℝ) * Real.logb 2 (n : ℝ))) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ)).add h1).add h2).sub h3
    simpa using this
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < n))
  rw [stirlingCapacity_eq_split (by omega : 1 ≤ n) hl.ne',
    Real.logb_mul hn0.ne' (Real.exp_pos (-1)).ne']
  field_simp [hn0.ne', hl.ne', hm1.ne', hlogn_pos.ne']
  ring

private theorem tendsto_prop1Capacity_div_lead {m : ℕ} {l : ℝ} (hm : 2 ≤ m) (hl : 0 < l) :
    Tendsto (fun n : ℕ ↦
      prop1Capacity n m l / (((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l)) atTop (𝓝 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hst := tendsto_stirlingCapacity_div_lead hm hl
  have herr : Tendsto (fun n : ℕ ↦
      (prop1Capacity n m l - stirlingCapacity n m l) /
        (((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n : ℕ ↦
      1 / (12 * (n : ℝ) ^ 2 * Real.log 2 * Real.logb 2 (n : ℝ))) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
        Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < n))
      have hlo :=
        (prop1Capacity_sub_stirlingCapacity_bounds (n := n) (m := m) (by omega) (by omega) hl).1
      exact div_nonneg hlo (by positivity)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
        Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < n))
      have hhi :=
        (prop1Capacity_sub_stirlingCapacity_bounds (n := n) (m := m) (by omega) (by omega) hl).2
      have hdiv := div_le_div_of_nonneg_right hhi (by positivity :
        (0 : ℝ) ≤ ((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l)
      have heq :
          ((m : ℝ) - 1) / (12 * (n : ℝ) ^ 2 * l * Real.log 2) /
            (((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l) =
          1 / (12 * (n : ℝ) ^ 2 * Real.log 2 * Real.logb 2 (n : ℝ)) := by
        field_simp [hn0.ne', hl.ne', hm1.ne', hlog2.ne', hlogn_pos.ne']
      rwa [heq] at hdiv
    · have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun n : ℕ ↦ 12 * (n : ℝ) ^ 2 * Real.log 2) atTop atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12) hsq).atTop_mul_const hlog2
      have hden : Tendsto (fun n : ℕ ↦
          12 * (n : ℝ) ^ 2 * Real.log 2 * Real.logb 2 (n : ℝ)) atTop atTop :=
        Filter.Tendsto.atTop_mul_atTop₀ h1 tendsto_logb_two_nat_atTop
      exact tendsto_const_nhds.div_atTop hden
  have hsum : Tendsto (fun n : ℕ ↦
      stirlingCapacity n m l / (((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l) +
      (prop1Capacity n m l - stirlingCapacity n m l) /
        (((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l)) atTop (𝓝 1) := by
    simpa using hst.add herr
  refine hsum.congr fun n ↦ ?_
  ring

/-- True Stirling asymptotic equivalence (`main.tex:440-444`): for fixed `m ≥ 2` and `l > 0`,
`prop1Capacity n m l ~ stirlingCapacity n m l` as `n → ∞`. -/
theorem prop1Capacity_isEquivalent_stirlingCapacity {m : ℕ} {l : ℝ} (hm : 2 ≤ m) (hl : 0 < l) :
    (fun n : ℕ ↦ prop1Capacity n m l) ~[atTop] (fun n : ℕ ↦ stirlingCapacity n m l) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := (tendsto_prop1Capacity_div_lead hm hl).div
      (tendsto_stirlingCapacity_div_lead hm hl) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < n))
    have hlead_ne : ((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l ≠ 0 := by positivity
    exact div_div_div_cancel_right₀ hlead_ne _ _
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog_ge : (1 : ℝ) < Real.logb 2 (stirlingApprox n) := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hgt2 : (2 : ℝ) < stirlingApprox n := by
        rw [stirlingApprox_eq_sqrt_mul_div_pow]
        have hbase : (1 : ℝ) ≤ (n : ℝ) / Real.exp 1 := by
          rw [one_le_div (Real.exp_pos 1)]
          linarith
        have hpow : (1 : ℝ) ≤ ((n : ℝ) / Real.exp 1) ^ n := one_le_pow₀ hbase
        have hsqrt : (2 : ℝ) < Real.sqrt (2 * Real.pi * (n : ℝ)) := by
          rw [Real.lt_sqrt (by norm_num)]
          nlinarith
        nlinarith
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
        _ < Real.logb 2 (stirlingApprox n) :=
          Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hgt2
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    unfold stirlingCapacity
    have hnum : 0 < ((m : ℝ) - 1) * (Real.logb 2 (stirlingApprox n) - 1) := by
      have : 0 < Real.logb 2 (stirlingApprox n) - 1 := by linarith
      positivity
    exact (div_pos hnum (by positivity)).ne'

/-- Corollary 1 (`main.tex:447-452`) is not even asymptotically equivalent to Proposition 1:
for fixed `m ≥ 2` and `l > 0`, the ratio `corollary1Capacity n m l / prop1Capacity n m l`
converges to `3 / 2 ≠ 1` as `n → ∞`. -/
theorem corollary1_div_prop1Capacity_tendsto {m : ℕ} {l : ℝ} (hm : 2 ≤ m) (hl : 0 < l) :
    Tendsto (fun n : ℕ ↦ corollary1Capacity n m l / prop1Capacity n m l)
      atTop (𝓝 (3 / 2 : ℝ)) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    tendsto_logb_two_nat_atTop
  have hcor_lead :
      Tendsto (fun n : ℕ ↦
        corollary1Capacity n m l / (((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l))
        atTop (𝓝 (3 / 2 : ℝ)) := by
    have hconst : Tendsto (fun n : ℕ ↦
        (Real.logb 2 (Real.exp (-1)) + Real.logb 2 (2 * Real.pi) / 2) / Real.logb 2 (n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_nat
    have htail : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hlog_nat)
    have hsum : Tendsto (fun n : ℕ ↦
        (3 / 2 : ℝ) +
        (Real.logb 2 (Real.exp (-1)) + Real.logb 2 (2 * Real.pi) / 2) / Real.logb 2 (n : ℝ) -
        (1 : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ))) atTop (𝓝 (3 / 2 : ℝ)) := by
      have := (tendsto_const_nhds (x := (3 / 2 : ℝ)).add hconst).sub htail
      simpa using this
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < n))
    unfold corollary1Capacity
    have hlog_arg :
        Real.logb 2 ((n : ℝ) * Real.exp (-1) * Real.sqrt (2 * Real.pi * (n : ℝ))) =
          Real.logb 2 (n : ℝ) + Real.logb 2 (Real.exp (-1)) +
            (Real.logb 2 (2 * Real.pi) + Real.logb 2 (n : ℝ)) / 2 := by
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul hn0.ne' (Real.exp_pos (-1)).ne',
        logb_sqrt_eq (by positivity), Real.logb_mul (by positivity) hn0.ne']
    rw [hlog_arg]
    field_simp [hn0.ne', hl.ne', hm1.ne', hlogn_pos.ne']
    ring
  have hdiv := hcor_lead.div (tendsto_prop1Capacity_div_lead hm hl) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < n))
  have hlead_ne : ((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l ≠ 0 := by positivity
  exact div_div_div_cancel_right₀ hlead_ne _ _

/-- Growth with cover length `n` (`main.tex:32, 747-757`): for fixed `m ≥ 2` and `l > 0`, both
`prop1Capacity n m l` and `trueStringCapacity n m l` diverge to `+∞` as `n → ∞`. -/
theorem capacity_tendsto_atTop {m : ℕ} {l : ℝ} (hm : 2 ≤ m) (hl : 0 < l) :
    Tendsto (fun n : ℕ ↦ prop1Capacity n m l) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ trueStringCapacity n m l) atTop atTop := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hlead : Tendsto (fun n : ℕ ↦ ((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l) atTop atTop :=
    (Filter.Tendsto.const_mul_atTop hm1 tendsto_logb_two_nat_atTop).atTop_div_const hl
  have hprop1 : Tendsto (fun n : ℕ ↦ prop1Capacity n m l) atTop atTop := by
    have hmul := Filter.Tendsto.pos_mul_atTop one_pos (tendsto_prop1Capacity_div_lead hm hl) hlead
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < n))
    have hlead_ne : ((m : ℝ) - 1) * Real.logb 2 (n : ℝ) / l ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hlead_ne
  have htrue : Tendsto (fun n : ℕ ↦ trueStringCapacity n m l) atTop atTop := by
    have h := hprop1.atTop_div_const hm0
    refine h.congr fun n ↦ ?_
    rw [prop1Capacity_eq_mul_trueStringCapacity (by omega), mul_div_cancel_left₀ _ hm0.ne']
  exact ⟨hprop1, htrue⟩

/-- Pigeonhole constraint on distinct fixed-length binary strings: a column of `n` pairwise
distinct `l`-bit strings satisfies `n ≤ 2 ^ l`. Thus fixing `l` while letting `n → ∞` eventually
exceeds the distinct-string regime once `n > 2 ^ l`. -/
theorem distinct_fixedLen_bitstrings_le_two_pow {n l : ℕ}
    {col : Fin n → Fin l → Bool} (hcol : Function.Injective col) :
    n ≤ 2 ^ l := by
  have hcard := Fintype.card_le_of_injective col hcol
  simpa using hcard

/-! ### Joint Non-Vacuity Witness on a Genuine `StringCoverList` -/

/-- Concrete `4 × 3` `StringCoverList` witness with distinct ASCII character strings in every
column. -/
def witnessStringCover : StringCoverList 4 3 :=
  Matrix.of fun i j ↦
    match j.val with
    | 0 => (#["Alice", "Bob", "Carol", "Dave"][i.val]!).toList
    | 1 => (#["100", "200", "300", "400"][i.val]!).toList
    | _ => (#["Mon", "Tue", "Wed", "Thu"][i.val]!).toList

/-- Ambient Cartesian product schema containing `witnessStringCover`, with no pairwise functional
dependency between distinct columns. -/
def witnessSchema : Set (Fin 3 → List Char) :=
  Set.pi Set.univ fun j : Fin 3 ↦
    match j.val with
    | 0 => {"Alice".toList, "Bob".toList, "Carol".toList, "Dave".toList}
    | 1 => {"100".toList, "200".toList, "300".toList, "400".toList}
    | _ => {"Mon".toList, "Tue".toList, "Wed".toList, "Thu".toList}

/-- Unconditional joint non-vacuity witness on a genuine non-degenerate `4 × 3` `StringCoverList`:
simultaneously satisfies `HasDistinctColumns`, schema-level `HasNoPairwiseColumnFD` containing
all rows of `witnessStringCover`, positive string bit length (`8 * length`), exact First
and repaired Second Approach round-trip recovery under a non-trivial row permutation, and
exhibits the literal Step 3.5, Proposition 1, and Corollary 1 discrepancies simultaneously. -/
theorem joint_nonvacuity_stringCoverList :
    let bitLen : List Char → ℕ := fun s ↦ 8 * s.length
    let s1 : List Bool := [true, false, true, true, false, true, false, false, true]
    let s2 : List Bool := [true, false, true, false, true, true]
    let ρ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
    HasDistinctColumns witnessStringCover ∧
    listRowRelation witnessStringCover ⊆ witnessSchema ∧
    HasNoPairwiseColumnFD witnessSchema ∧
    0 < avgStringBitLength bitLen witnessStringCover ∧
    firstApproachRecover (by omega) (firstApproachHide witnessStringCover s1) = s1 ∧
    secondApproachRecover (by omega) (secondApproachHide witnessStringCover s2 ρ) = s2 ∧
    secondApproachRecover (by omega)
      (sortRowsByCol (secondApproachHide witnessStringCover s2 ρ) ⟨2, by omega⟩) = s2 ∧
    secondApproachRecoverLiteralRanks (by omega)
      (secondApproachHideBlocks witnessStringCover (splitMessageBlocks 2 (maxBlockBits 4) s2) ρ) ≠
      List.ofFn (fun j : Fin 2 ↦
        encodeControlBlock (splitMessageBlocks 2 (maxBlockBits 4) s2 j)) ∧
    trueStringCapacity 4 3 (avgStringBitLength bitLen witnessStringCover) ≠
      prop1Capacity 4 3 (avgStringBitLength bitLen witnessStringCover) ∧
    prop1Capacity 4 3 (avgStringBitLength bitLen witnessStringCover) ≠
      corollary1Capacity 4 3 (avgStringBitLength bitLen witnessStringCover) := by
  dsimp only
  have hdist : HasDistinctColumns witnessStringCover := by
    rw [hasDistinctColumns_iff]
    intro j i₁ i₂ hEq
    fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (exfalso; revert hEq; decide)
  have hsub : listRowRelation witnessStringCover ⊆ witnessSchema := by
    intro t ht
    rw [mem_listRowRelation_iff] at ht
    rcases ht with ⟨i, rfl⟩
    intro j _
    fin_cases j <;> fin_cases i <;> simp [witnessStringCover]
  have hnoFD : HasNoPairwiseColumnFD witnessSchema := by
    refine hasNoPairwiseColumnFD_pi _ fun j ↦ ?_
    fin_cases j
    · exact ⟨"Alice".toList, "Bob".toList, by decide, by simp, by simp⟩
    · exact ⟨"100".toList, "200".toList, by decide, by simp, by simp⟩
    · exact ⟨"Mon".toList, "Tue".toList, by decide, by simp, by simp⟩
  have htot_pos : 0 < totalCoverBits (fun s ↦ 8 * s.length) witnessStringCover := by
    unfold totalCoverBits
    have h00 : 0 < 8 * (witnessStringCover 0 0).length := by decide
    have hle : 8 * (witnessStringCover 0 0).length ≤
        ∑ i : Fin 4, ∑ j : Fin 3, 8 * (witnessStringCover i j).length := by
      refine le_trans ?_
        (Finset.single_le_sum
          (f := fun i : Fin 4 ↦ ∑ j : Fin 3, 8 * (witnessStringCover i j).length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))
      exact Finset.single_le_sum (f := fun j : Fin 3 ↦ 8 * (witnessStringCover 0 j).length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    exact lt_of_lt_of_le h00 hle
  have hl_pos : 0 < avgStringBitLength (fun s ↦ 8 * s.length) witnessStringCover := by
    unfold avgStringBitLength
    have : (0 : ℝ) < (totalCoverBits (fun s ↦ 8 * s.length) witnessStringCover : ℝ) := by
      exact_mod_cast htot_pos
    positivity
  refine ⟨hdist, hsub, hnoFD, hl_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact firstApproachRecover_firstApproachHide (by omega) hdist (by decide)
  · exact secondApproachRecover_secondApproachHide (by omega) hdist (by decide) (Equiv.swap 0 3)
  · rw [secondApproachRecover_sortRowsByCol (by omega)
      ((hasDistinctColumns_secondApproachHide hdist _ _).col_injective 0)]
    exact secondApproachRecover_secondApproachHide (by omega) hdist (by decide) (Equiv.swap 0 3)
  · exact secondApproachRecoverLiteral_fails_universally (by omega) (by omega) hdist
      (splitMessageBlocks 2 (maxBlockBits 4) [true, false, true, false, true, true])
      (length_splitMessageBlocks_le 2 (maxBlockBits 4) _) (Equiv.swap 0 3)
  · exact (proposition1_literal_ne_trueCapacity (by omega) (by omega) hl_pos).2
  · exact (corollary1_gt_prop1Capacity (by omega) (by omega) hl_pos).2

end Papers.arxiv_1703_02451
