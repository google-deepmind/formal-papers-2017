module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Axtmann, Sascha Witt, Daniel
   Ferizovic, Peter Sanders, "In-place Parallel Super Scalar Samplesort (IPS$^4$o)",
   arXiv:1705.02257, https://arxiv.org/abs/1705.02257. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Core Definitions for In-Place Parallel Super Scalar Samplesort (IPS$^4$o)

This module defines the shared arithmetic and parameter primitives reused across the submodules of
our formalization of Axtmann, Witt, Ferizovic, and Sanders, *In-place Parallel Super Scalar
Samplesort (IPS$^4$o)* (`arXiv:1705.02257`):

* Ceiling division `ceilDiv` together with its complete natural-number and real-valued arithmetic
  API (used for bucket delimiter rounding, cache-block transfer counts, and parallel recursion
  depth).
* Parallel External Memory (PEM) parameter structure `PEMParams` and its positivity /
  well-formedness predicate `PEMParams.Valid` (`main.tex:448-454`, `main.tex:470-472`).

## Main definitions

* `Papers.arxiv_1705_02257.ceilDiv`: natural-number ceiling division `⌈a / b⌉`.
* `Papers.arxiv_1705_02257.PEMParams`, `PEMParams.Valid`: PEM complexity parameter record and
  validity predicate.
-/

public section

namespace Papers.arxiv_1705_02257

/-! ### Ceiling division -/

/-- Ceiling division `⌈a / b⌉` for natural numbers (returning `0` when `b = 0` or `a = 0`). -/
@[expose] def ceilDiv (a b : ℕ) : ℕ :=
  if b = 0 then 0 else (a + b - 1) / b

/-- Ceiling division vanishes when the numerator is `0`. -/
@[simp] theorem ceilDiv_zero_left (b : ℕ) : ceilDiv 0 b = 0 := by
  unfold ceilDiv
  split_ifs with hb
  · rfl
  · exact Nat.div_eq_of_lt (by omega)

/-- Ceiling division by `1` is the identity. -/
@[simp] theorem ceilDiv_one (a : ℕ) : ceilDiv a 1 = a := by
  unfold ceilDiv
  simp

/-- For positive denominator `b`, `a ≤ ceilDiv a b * b`. -/
theorem le_ceilDiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  simp only [hb0, ↓reduceIte]
  have hmod : (a + b - 1) / b * b + (a + b - 1) % b = a + b - 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt (a + b - 1) hb
  omega

/-- For positive denominator `b`, `ceilDiv a b * b < a + b` whenever `0 < a`. -/
theorem ceilDiv_mul_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ceilDiv a b * b < a + b := by
  unfold ceilDiv
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  simp only [hb0, ↓reduceIte]
  have hmul : (a + b - 1) / b * b ≤ a + b - 1 := Nat.div_mul_le_self (a + b - 1) b
  omega

/-- Ceiling division is monotone in its numerator. -/
theorem ceilDiv_mono_left {a₁ a₂ b : ℕ} (h : a₁ ≤ a₂) : ceilDiv a₁ b ≤ ceilDiv a₂ b := by
  unfold ceilDiv
  split_ifs with hb
  · exact le_rfl
  · exact Nat.div_le_div_right (by omega)

/-- Adding a multiple of `b` to the numerator shifts `ceilDiv` by `q`. -/
theorem ceilDiv_add_mul_right {a q b : ℕ} (hb : 0 < b) :
    ceilDiv (a + q * b) b = ceilDiv a b + q := by
  unfold ceilDiv
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  simp only [hb0, ↓reduceIte]
  have hrew : a + q * b + b - 1 = a + b - 1 + q * b := by omega
  rw [hrew, Nat.add_mul_div_right _ _ hb]

/-- Upper bound `ceilDiv a b ≤ a / b + 1` for positive `b`. -/
theorem ceilDiv_le_div_add_one {a b : ℕ} (hb : 0 < b) : ceilDiv a b ≤ a / b + 1 := by
  unfold ceilDiv
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  simp only [hb0, ↓reduceIte]
  have hle : a + b - 1 ≤ a + b := by omega
  calc
    (a + b - 1) / b ≤ (a + b) / b := Nat.div_le_div_right hle
    _ = a / b + 1 := Nat.add_div_right a hb

/-- Lower bound `a / b ≤ ceilDiv a b` for positive `b`. -/
theorem div_le_ceilDiv {a b : ℕ} (hb : 0 < b) : a / b ≤ ceilDiv a b := by
  unfold ceilDiv
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  simp only [hb0, ↓reduceIte]
  exact Nat.div_le_div_right (by omega)

/-- Subadditivity of ceiling division: `ceilDiv (a + c) b ≤ ceilDiv a b + ceilDiv c b`. -/
theorem ceilDiv_add_le {a c b : ℕ} (hb : 0 < b) :
    ceilDiv (a + c) b ≤ ceilDiv a b + ceilDiv c b := by
  have ha : a ≤ ceilDiv a b * b := le_ceilDiv_mul hb
  have hc : c ≤ ceilDiv c b * b := le_ceilDiv_mul hb
  unfold ceilDiv at ha hc ⊢
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  simp only [hb0, ↓reduceIte] at ha hc ⊢
  have hsum : a + c + b - 1 < ((a + b - 1) / b + (c + b - 1) / b + 1) * b := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hdiv : (a + c + b - 1) / b < (a + b - 1) / b + (c + b - 1) / b + 1 :=
    (Nat.div_lt_iff_lt_mul hb).2 hsum
  omega

/-- Ceiling division is positive whenever `0 < a` and `0 < b`. -/
theorem ceilDiv_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < ceilDiv a b := by
  unfold ceilDiv
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  simp only [hb0, ↓reduceIte]
  exact Nat.div_pos (by omega) hb

/-- Ceiling division satisfies `ceilDiv a b ≤ c ↔ a ≤ c * b` for positive `b`. -/
theorem ceilDiv_le_iff {a b c : ℕ} (hb : 0 < b) : ceilDiv a b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    exact (le_ceilDiv_mul hb).trans (Nat.mul_le_mul_right b h)
  · intro h
    unfold ceilDiv
    have hb0 : b ≠ 0 := Nat.ne_of_gt hb
    simp only [hb0, ↓reduceIte]
    have hlt : a + b - 1 < (c + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hdiv : (a + b - 1) / b < c + 1 := (Nat.div_lt_iff_lt_mul hb).2 hlt
    omega

/-- Real-valued upper bound `(ceilDiv a b : ℝ) ≤ (a : ℝ) / b + 1` for positive `b`. -/
theorem ceilDiv_cast_le {a b : ℕ} (hb : 0 < b) :
    (ceilDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) + 1 := by
  have h1 : (ceilDiv a b : ℝ) ≤ (a / b : ℕ) + 1 := by
    exact_mod_cast ceilDiv_le_div_add_one hb
  have h2 : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.2 hb)]
    exact_mod_cast Nat.div_mul_le_self a b
  linarith

/-! ### Section 4.5 & Appendix B: PEM Parameter Record -/

/-- Parameters for the Parallel External Memory (PEM) analysis of IPS$^4$o
(`main.tex:448-454`, `main.tex:470-472`). -/
@[ext] structure PEMParams where
  /-- Input array size `n`. -/
  n : ℕ
  /-- Number of buckets `k`. -/
  k : ℕ
  /-- Number of threads `t`. -/
  t : ℕ
  /-- Logical buffer block size `b` (in elements). -/
  b : ℕ
  /-- External-memory cache block size `B` (in elements). -/
  B : ℕ
  /-- Private cache size `M` per thread (in elements). -/
  M : ℕ
  /-- Base-case threshold `n₀` (in elements). -/
  n₀ : ℕ
  /-- Oversampling factor `α`. -/
  α : ℕ
  deriving DecidableEq

/-- Positivity / basic well-formedness predicate for `PEMParams`. -/
@[expose] def PEMParams.Valid (p : PEMParams) : Prop :=
  2 ≤ p.k ∧ 1 ≤ p.t ∧ 1 ≤ p.b ∧ 1 ≤ p.B ∧ 1 ≤ p.M ∧ 1 ≤ p.n₀ ∧ p.n₀ ≤ p.n ∧ 1 ≤ p.α

/-- Constructor lemma for `PEMParams.Valid` from component bounds. -/
theorem PEMParams.valid_of_bounds {p : PEMParams}
    (hk : 2 ≤ p.k) (ht : 1 ≤ p.t) (hb : 1 ≤ p.b) (hB : 1 ≤ p.B)
    (hM : 1 ≤ p.M) (hn₀ : 1 ≤ p.n₀) (hle : p.n₀ ≤ p.n) (hα : 1 ≤ p.α) :
    p.Valid :=
  ⟨hk, ht, hb, hB, hM, hn₀, hle, hα⟩

end Papers.arxiv_1705_02257
