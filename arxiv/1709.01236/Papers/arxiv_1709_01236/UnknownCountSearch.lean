module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Song, "Early days following Grover's
   quantum search algorithm", arXiv:1709.01236v1, https://arxiv.org/abs/1709.01236v1. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_01236.GroverMultiple
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Search with an Unknown Number of Marked Items

This module formalizes Subsection 2.1 (Lemma 1, Algorithm 2, Theorem 2, and Remark 3 at
`main.tex:540-546`) of Fang Song, *"Early days following Grover's quantum search algorithm"*
(`arXiv:1709.01236v1`).

## Main definitions

* `Papers.arxiv_1709_01236.avgGroverSuccessProb`: average success probability `P_m` over
  uniform `k ∈ {0, …, m - 1}` (Lemma 1).
* `Papers.arxiv_1709_01236.avgGroverSuccessProbFromOne`: average success probability over
  uniform `k ∈ {1, …, m}` (Algorithm 2).
* `Papers.arxiv_1709_01236.criticalPoint`: critical threshold `m^* = 1 / sin(2 θ_a)`.
* `Papers.arxiv_1709_01236.uncappedSchedule`, `cappedSchedule`, `roundRange`,
  `roundSuccessProb`, `survivalProb`, `haltProb`, `expectedTotalIters`,
  `expectedWorstCaseIters`: exact stochastic model of the BBHT exponential-backoff loop.

## Main results

* `avgGroverSuccessProb_eq`, `avgGroverSuccessProb_ge_quarter`: Lemma 1
  (`P_m = 1/2 - sin(4 m θ_a) / (4 m sin(2 θ_a))`, and `P_m ≥ 1/4` for `m ≥ m^*`), reusing
  `Cslib.Quantum.sum_sin_sq_div` and `Cslib.Quantum.le_sum_sin_sq`.
* `avgGroverSuccessProbFromOne_ge_quarter`: `{1, …, m}` variant of Lemma 1 for
  `1 ≤ a ≤ 2^n / 2`.
* `randomGrover_cslib_bridge`: 1:1 bridge to `Cslib.Quantum.randomGrover_search` on `N = 2^n`.
* `criticalPoint_eq`, `criticalPoint_lt_sqrt_div`: `m^* = N / (2 √((N - a) a)) < √(N / a)`.
* `haltProb_hasSum_one`: almost-sure termination of the BBHT loop for every `λ > 1`.
* `expectedTotalIters_hasSum_haltProb`: equality of the survival-weighted expectation and
  halting-round expectation `∑_ℓ (∑_{j ≤ ℓ} μ_j) Pr[halt = ℓ]`.
* `unknownSearch_expectedIters_le`: Theorem 2 and Remark 3 (`main.tex:540`)
  for all `1 < λ < 4 / 3` and both uncapped and BBHT-capped schedules.
* `unknownSearch_sixFifths_expectedIters_le`: specialization to `λ = 6 / 5`, proving expected
  iterations `≤ 9 m^* < 9 √(2^n / a)` (and worst-case per-round `≤ 18 m^*`).
* `literalWhileLoop_failureProb_pos`, `literalProbBound_counterexample`: witnesses documenting
  the two source discrepancies in Algorithm 2 (`while m ≤ √N`) and the proof step
  `Pr[L = ℓ] ≤ (3/4)^{ℓ - 1} · (1/4)` (`main.tex:468, 514`).
-/

public section

namespace Papers.arxiv_1709_01236

open Finset Filter Real Topology Cslib Cslib.BitString Cslib.Quantum

/-! ### Lemma 1: random iteration count (`main.tex:435-447`) -/

/-- Average success probability `P_m = (1 / m) ∑_{k=0}^{m-1} γ_k` when `k` is chosen uniformly
from `{0, …, m - 1}` (`main.tex:436-442`). -/
noncomputable def avgGroverSuccessProb {n : ℕ} (f : BooleanFunction n) (m : ℕ) : ℝ :=
  (∑ k ∈ Finset.range m, groverSuccessProb f k) / m

/-- Average success probability is nonnegative. -/
theorem avgGroverSuccessProb_nonneg {n : ℕ} (f : BooleanFunction n) (m : ℕ) :
    0 ≤ avgGroverSuccessProb f m := by
  unfold avgGroverSuccessProb
  apply div_nonneg _ (Nat.cast_nonneg m)
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [groverSuccessProb_eq_sin_sq]
  exact sq_nonneg _

/-- Average success probability is at most `1`. -/
theorem avgGroverSuccessProb_le_one {n : ℕ} (f : BooleanFunction n) (m : ℕ) :
    avgGroverSuccessProb f m ≤ 1 := by
  unfold avgGroverSuccessProb
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hm)]
    calc
      ∑ k ∈ Finset.range m, groverSuccessProb f k
          ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [groverSuccessProb_eq_sin_sq]
            nlinarith [Real.sin_sq_add_cos_sq ((2 * (k : ℝ) + 1) * groverAngle f),
              sq_nonneg (Real.cos ((2 * (k : ℝ) + 1) * groverAngle f))]
      _ = m := by simp

/-- **Lemma 1 (Part 1)** (`main.tex:441`): for `m > 0` and `0 < a < 2^n`,
`P_m = 1/2 - sin(4 m θ_a) / (4 m sin(2 θ_a))`, directly invoking `Cslib.Quantum.sum_sin_sq_div`. -/
theorem avgGroverSuccessProb_eq {n : ℕ} {f : BooleanFunction n} {m : ℕ} (hm : 0 < m)
    (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n) :
    avgGroverSuccessProb f m =
      1 / 2 - Real.sin (4 * m * groverAngle f) / (4 * m * Real.sin (2 * groverAngle f)) := by
  simp only [avgGroverSuccessProb, groverSuccessProb_eq_sin_sq]
  exact Cslib.Quantum.sum_sin_sq_div (groverAngle f) hm (sin_two_mul_groverAngle_pos ha hb).ne'

/-- **Lemma 1 (Part 2)** (`main.tex:444-445`): for `0 < a < 2^n`, whenever
`m ≥ 1 / sin(2 θ_a)`, the average success probability satisfies `P_m ≥ 1 / 4`, reusing
`Cslib.Quantum.le_sum_sin_sq`. -/
theorem avgGroverSuccessProb_ge_quarter {n : ℕ} {f : BooleanFunction n} {m : ℕ}
    (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n)
    (hm : 1 / Real.sin (2 * groverAngle f) ≤ m) :
    1 / 4 ≤ avgGroverSuccessProb f m := by
  have hsin : 0 < Real.sin (2 * groverAngle f) := sin_two_mul_groverAngle_pos ha hb
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (one_div_pos.mpr hsin) hm
  have hle := Cslib.Quantum.le_sum_sin_sq (groverAngle f) m hsin
  simp only [avgGroverSuccessProb, groverSuccessProb_eq_sin_sq]
  rw [le_div_iff₀ hm_pos]
  have h1 : 1 / (4 * Real.sin (2 * groverAngle f)) ≤ (m : ℝ) / 4 := by
    have hmul : 1 ≤ (m : ℝ) * Real.sin (2 * groverAngle f) := (div_le_iff₀ hsin).mp hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Average success probability over `k ∈ {1, …, m}` as written in Step 3 of Algorithm 2
(`main.tex:470`). -/
noncomputable def avgGroverSuccessProbFromOne {n : ℕ} (f : BooleanFunction n) (m : ℕ) : ℝ :=
  (∑ k ∈ Finset.range m, groverSuccessProb f (k + 1)) / m

/-- Exact closed form for `avgGroverSuccessProbFromOne`:
`(1 / m) ∑_{k=1}^m sin²((2k+1) θ_a) = 1/2 - (sin((4m+4) θ_a) - sin(4 θ_a)) / (4 m sin(2 θ_a))`. -/
theorem avgGroverSuccessProbFromOne_eq {n : ℕ} {f : BooleanFunction n} {m : ℕ} (hm : 0 < m)
    (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n) :
    avgGroverSuccessProbFromOne f m =
      1 / 2 - (Real.sin ((4 * m + 4) * groverAngle f) - Real.sin (4 * groverAngle f)) /
        (4 * m * Real.sin (2 * groverAngle f)) := by
  set θ := groverAngle f
  have hsin : 0 < Real.sin (2 * θ) := sin_two_mul_groverAngle_pos ha hb
  have hsum_succ :
      ∑ k ∈ Finset.range (m + 1), Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 =
        Real.sin θ ^ 2 + ∑ k ∈ Finset.range m, Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have htot := Cslib.Quantum.sum_sin_sq_div θ (Nat.succ_pos m) hsin.ne'
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hsum_val :
      ∑ k ∈ Finset.range (m + 1), Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 =
        ((m + 1 : ℕ) : ℝ) / 2 - Real.sin (4 * ((m + 1 : ℕ) : ℝ) * θ) / (4 * Real.sin (2 * θ)) := by
    have hmul := congrArg (· * ((m + 1 : ℕ) : ℝ)) htot
    rw [div_mul_cancel₀ _ hm1_ne] at hmul
    rw [hmul]
    have hne : Real.sin (2 * θ) ≠ 0 := hsin.ne'
    field_simp
  have hsin_sq : Real.sin θ ^ 2 = 1 / 2 - Real.cos (2 * θ) / 2 := by
    have h := Real.cos_two_mul' θ
    have hpyth := Real.sin_sq_add_cos_sq θ
    linarith
  have hsin4 : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul]
  have harg : 4 * ((m + 1 : ℕ) : ℝ) * θ = (4 * (m : ℝ) + 4) * θ := by push_cast; ring
  have hsum1 :
      ∑ k ∈ Finset.range m, Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) ^ 2 =
        (m : ℝ) / 2 - (Real.sin ((4 * (m : ℝ) + 4) * θ) - Real.sin (4 * θ)) /
          (4 * Real.sin (2 * θ)) := by
    have h1 :
        ∑ k ∈ Finset.range m, Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) ^ 2 =
          (((m + 1 : ℕ) : ℝ) / 2 -
            Real.sin ((4 * (m : ℝ) + 4) * θ) / (4 * Real.sin (2 * θ))) -
            (1 / 2 - Real.cos (2 * θ) / 2) := by
      rw [← harg]
      linarith
    rw [h1, hsin4]
    have hne : Real.sin (2 * θ) ≠ 0 := hsin.ne'
    push_cast
    field_simp
    ring
  simp only [avgGroverSuccessProbFromOne, groverSuccessProb_eq_sin_sq]
  rw [hsum1]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hne : Real.sin (2 * θ) ≠ 0 := hsin.ne'
  field_simp

/-- The `{1, …, m}` sampling variant (`main.tex:470`) also satisfies `P'_m ≥ 1 / 4` whenever
`1 ≤ a ≤ 2^n / 2` and `m ≥ 1 / sin(2 θ_a)`. -/
theorem avgGroverSuccessProbFromOne_ge_quarter {n : ℕ} {f : BooleanFunction n} {m : ℕ}
    (ha : 0 < markedCount f) (hle : 2 * markedCount f ≤ 2 ^ n)
    (hm : 1 / Real.sin (2 * groverAngle f) ≤ m) :
    1 / 4 ≤ avgGroverSuccessProbFromOne f m := by
  have hb : markedCount f < 2 ^ n := by omega
  have hsin : 0 < Real.sin (2 * groverAngle f) := sin_two_mul_groverAngle_pos ha hb
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (one_div_pos.mpr hsin) hm
    exact_mod_cast this
  rw [avgGroverSuccessProbFromOne_eq hm_pos ha hb]
  -- Under `a ≤ 2^n / 2`, we have `0 ≤ θ_a ≤ π / 4`, hence `4 θ_a ∈ [0, π]` and `sin(4 θ_a) ≥ 0`.
  have hθ_nonneg : 0 ≤ groverAngle f := (groverAngle_pos ha).le
  have hθ_le : groverAngle f ≤ Real.pi / 4 := by
    have hsin_le : Real.sin (groverAngle f) ≤ Real.sin (Real.pi / 4) := by
      rw [sin_groverAngle, Real.sin_pi_div_four]
      have hhalf : (markedCount f : ℝ) / 2 ^ n ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (2 * markedCount f : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hle
        linarith
      have hsq : Real.sqrt ((markedCount f : ℝ) / 2 ^ n) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
        linarith
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
    by_contra hgt
    push Not at hgt
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (groverAngle_le_pi_div_two f) hgt
    linarith
  have hsin4_nonneg : 0 ≤ Real.sin (4 * groverAngle f) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hnum_le : Real.sin ((4 * m + 4) * groverAngle f) - Real.sin (4 * groverAngle f) ≤ 1 := by
    linarith [Real.sin_le_one ((4 * (m : ℝ) + 4) * groverAngle f)]
  have hden_ge : 4 ≤ 4 * (m : ℝ) * Real.sin (2 * groverAngle f) := by
    have h1 : 1 ≤ (m : ℝ) * Real.sin (2 * groverAngle f) := (div_le_iff₀ hsin).mp hm
    linarith
  have hfrac_le :
      (Real.sin ((4 * (m : ℝ) + 4) * groverAngle f) - Real.sin (4 * groverAngle f)) /
          (4 * (m : ℝ) * Real.sin (2 * groverAngle f)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- Bridge to `Cslib.Quantum.randomGrover_search` for `N = 2^n`. -/
theorem randomGrover_cslib_bridge (n : ℕ) :
    ‖Cslib.Quantum.randomGroverInit (2 ^ n) (Nat.sqrt (2 ^ n) + 1)‖ = 1 ∧
      (Nat.sqrt (2 ^ n) : ℝ) ≤ Real.sqrt (2 ^ n : ℕ) ∧
      ∀ x : Fin (2 ^ n) → Bool, (∃ i, x i = true) →
        1 / 4 ≤ ∑ i with x i = true,
          Cslib.Quantum.regProb
            (Cslib.Quantum.run (Cslib.Quantum.randomGrover (2 ^ n) (Nat.sqrt (2 ^ n) + 1))
              (Cslib.Quantum.randomGroverInit (2 ^ n) (Nat.sqrt (2 ^ n) + 1)) x
              (Nat.sqrt (2 ^ n))) i :=
  Cslib.Quantum.randomGrover_search (by positivity)

/-! ### Critical threshold `m^*` and BBHT expected iteration bound (Theorem 2) -/

/-- The critical threshold `m^* = 1 / sin(2 θ_a)` (`main.tex:489`). -/
noncomputable def criticalPoint {n : ℕ} (f : BooleanFunction n) : ℝ :=
  1 / Real.sin (2 * groverAngle f)

/-- `m^* ≥ 1` whenever `0 < a < 2^n`. -/
theorem criticalPoint_ge_one {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n) :
    1 ≤ criticalPoint f := by
  have hsin := sin_two_mul_groverAngle_pos ha hb
  rw [criticalPoint, one_le_div hsin]
  exact Real.sin_le_one _

/-- Exact algebraic form (`main.tex:491-492`):
`m^* = N / (2 √((N - a) a))`. -/
theorem criticalPoint_eq {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n) :
    criticalPoint f =
      (2 ^ n : ℝ) / (2 * Real.sqrt (((2 ^ n : ℝ) - markedCount f) * markedCount f)) := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have ha' : (0 : ℝ) < markedCount f := Nat.cast_pos.mpr ha
  have hsub : (0 : ℝ) < (2 ^ n : ℝ) - markedCount f := by
    have : (markedCount f : ℝ) < 2 ^ n := by exact_mod_cast hb
    linarith
  rw [criticalPoint, Real.sin_two_mul, sin_groverAngle, cos_groverAngle]
  have h1 : (1 : ℝ) - (markedCount f : ℝ) / 2 ^ n = ((2 ^ n : ℝ) - markedCount f) / 2 ^ n := by
    field_simp
  rw [h1, Real.sqrt_div' _ hN.le, Real.sqrt_div' _ hN.le, Real.sqrt_mul hsub.le]
  have hsN : Real.sqrt (2 ^ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hsa : Real.sqrt (markedCount f) ≠ 0 := (Real.sqrt_pos.mpr ha').ne'
  have hss : Real.sqrt ((2 ^ n : ℝ) - markedCount f) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
  have hsqN : Real.sqrt (2 ^ n : ℝ) ^ 2 = 2 ^ n := Real.sq_sqrt hN.le
  field_simp
  nlinarith

/-- Sharp upper bound on `m^*` (`main.tex:492-493`): for `1 ≤ a ≤ 2^n / 2`,
`m^* ≤ √(2^n / a) / √2 < √(2^n / a)`. -/
theorem criticalPoint_lt_sqrt_div {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) (hle : 2 * markedCount f ≤ 2 ^ n) :
    criticalPoint f ≤ Real.sqrt ((2 ^ n : ℝ) / markedCount f) / Real.sqrt 2 ∧
      criticalPoint f < Real.sqrt ((2 ^ n : ℝ) / markedCount f) := by
  have hb : markedCount f < 2 ^ n := by omega
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have ha' : (0 : ℝ) < markedCount f := Nat.cast_pos.mpr ha
  have hhalf : (2 ^ n : ℝ) / 2 ≤ (2 ^ n : ℝ) - markedCount f := by
    have : (2 * markedCount f : ℝ) ≤ 2 ^ n := by exact_mod_cast hle
    linarith
  have hden_ge :
      Real.sqrt ((2 ^ n : ℝ) * markedCount f) * Real.sqrt 2 ≤
        2 * Real.sqrt (((2 ^ n : ℝ) - markedCount f) * markedCount f) := by
    have h1 : (2 ^ n : ℝ) * markedCount f * 2 ≤
        4 * (((2 ^ n : ℝ) - markedCount f) * markedCount f) := by nlinarith
    have hsq : (Real.sqrt ((2 ^ n : ℝ) * markedCount f) * Real.sqrt 2) ^ 2 ≤
        (2 * Real.sqrt (((2 ^ n : ℝ) - markedCount f) * markedCount f)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by nlinarith)]
      linarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hbound : criticalPoint f ≤ Real.sqrt ((2 ^ n : ℝ) / markedCount f) / Real.sqrt 2 := by
    rw [criticalPoint_eq ha hb]
    have hrew :
        Real.sqrt ((2 ^ n : ℝ) / markedCount f) / Real.sqrt 2 =
          (2 ^ n : ℝ) / (Real.sqrt ((2 ^ n : ℝ) * markedCount f) * Real.sqrt 2) := by
      rw [Real.sqrt_div hN.le, Real.sqrt_mul hN.le]
      have hsN : Real.sqrt (2 ^ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
      have hsa : Real.sqrt (markedCount f) ≠ 0 := (Real.sqrt_pos.mpr ha').ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsqN : Real.sqrt (2 ^ n : ℝ) ^ 2 = 2 ^ n := Real.sq_sqrt hN.le
      field_simp
      nlinarith
    rw [hrew]
    exact div_le_div_of_nonneg_left hN.le (by positivity) hden_ge
  refine ⟨hbound, lt_of_le_of_lt hbound ?_⟩
  have hpos : 0 < Real.sqrt ((2 ^ n : ℝ) / markedCount f) :=
    Real.sqrt_pos.mpr (div_pos hN ha')
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact div_lt_self hpos h1lt

/-- Uncapped exponential-backoff schedule `m_j = λ^j` (0-indexed; matches `main.tex:504`). -/
def uncappedSchedule (lam : ℝ) (j : ℕ) : ℝ := lam ^ j

/-- BBHT-capped exponential-backoff schedule `m_j = min(λ^j, √(2^n))` (matches [BBHT96]). -/
noncomputable def cappedSchedule (n : ℕ) (lam : ℝ) (j : ℕ) : ℝ :=
  min (lam ^ j) (Real.sqrt (2 ^ n : ℝ))

/-- Integer sampling range `M_j = ⌈m_j⌉` used in round `j`. -/
noncomputable def roundRange (sched : ℕ → ℝ) (j : ℕ) : ℕ := ⌈sched j⌉₊

/-- Single-round success probability `p_j = P_{M_j}` in round `j`. -/
noncomputable def roundSuccessProb {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) (j : ℕ) : ℝ :=
  avgGroverSuccessProb f (roundRange sched j)

/-- Survival probability `S_j = ∏_{i < j} (1 - p_i)` that the algorithm reaches round `j`. -/
noncomputable def survivalProb {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (1 - roundSuccessProb f sched i)

/-- Probability `S_j · p_j` that the algorithm halts with a marked item in round `j`. -/
noncomputable def haltProb {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) (j : ℕ) : ℝ :=
  survivalProb f sched j * roundSuccessProb f sched j

/-- Expected number of Grover iterations `(M_j - 1) / 2` in round `j` when `k` is uniform in
`{0, …, M_j - 1}`. -/
noncomputable def roundExpectedIters (sched : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((roundRange sched j : ℝ) - 1) / 2

/-- Maximum number of Grover iterations `M_j - 1` in round `j` for `k ∈ {0, …, M_j - 1}`. -/
noncomputable def roundMaxIters (sched : ℕ → ℝ) (j : ℕ) : ℝ :=
  (roundRange sched j : ℝ) - 1

/-- Total expected number of Grover iterations `∑'_{j=0}^∞ S_j · ((M_j - 1) / 2)`. -/
noncomputable def expectedTotalIters {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, survivalProb f sched j * roundExpectedIters sched j

/-- Total expected worst-case-per-round iterations `∑'_{j=0}^∞ S_j · (M_j - 1)`. -/
noncomputable def expectedWorstCaseIters {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, survivalProb f sched j * roundMaxIters sched j

private theorem roundSuccessProb_nonneg {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) (j : ℕ) :
    0 ≤ roundSuccessProb f sched j :=
  avgGroverSuccessProb_nonneg f (roundRange sched j)

private theorem roundSuccessProb_le_one {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) (j : ℕ) :
    roundSuccessProb f sched j ≤ 1 :=
  avgGroverSuccessProb_le_one f (roundRange sched j)

private theorem survivalProb_nonneg {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) (j : ℕ) :
    0 ≤ survivalProb f sched j :=
  Finset.prod_nonneg fun i _ ↦ by linarith [roundSuccessProb_le_one f sched i]

private theorem survivalProb_le_one {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) (j : ℕ) :
    survivalProb f sched j ≤ 1 := by
  induction j with
  | zero => simp [survivalProb]
  | succ j ih =>
    rw [survivalProb, Finset.prod_range_succ]
    have hnn : 0 ≤ survivalProb f sched j := survivalProb_nonneg f sched j
    have h1 : 0 ≤ 1 - roundSuccessProb f sched j := by linarith [roundSuccessProb_le_one f sched j]
    have h2 : 1 - roundSuccessProb f sched j ≤ 1 := by linarith [roundSuccessProb_nonneg f sched j]
    change survivalProb f sched j * (1 - roundSuccessProb f sched j) ≤ 1
    nlinarith

private theorem survivalProb_succ {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) (j : ℕ) :
    survivalProb f sched (j + 1) = survivalProb f sched j - haltProb f sched j := by
  rw [survivalProb, Finset.prod_range_succ, haltProb]
  change survivalProb f sched j * (1 - roundSuccessProb f sched j) = _
  ring

private theorem sum_haltProb_range {n : ℕ} (f : BooleanFunction n) (sched : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.range K, haltProb f sched j = 1 - survivalProb f sched K := by
  induction K with
  | zero => simp [survivalProb]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, survivalProb_succ]
    ring

private theorem exists_threshold_pow {lam m : ℝ} (hlam : 1 < lam) (hm : 1 ≤ m) :
    ∃ t : ℕ, m ≤ lam ^ t ∧ lam ^ t ≤ lam * m := by
  classical
  have hex : ∃ k : ℕ, m ≤ lam ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt m hlam
    exact ⟨k, hk.le⟩
  let t := Nat.find hex
  have ht : m ≤ lam ^ t := Nat.find_spec hex
  refine ⟨t, ht, ?_⟩
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · rw [ht0, pow_zero]
    nlinarith
  · have hprev : lam ^ (t - 1) < m := by
      by_contra hge
      push Not at hge
      have := Nat.find_min hex (Nat.sub_lt htpos Nat.zero_lt_one)
      exact this hge
    have hpow : lam ^ t = lam * lam ^ (t - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel htpos]
    rw [hpow]
    nlinarith

private theorem roundMaxIters_nonneg {sched : ℕ → ℝ} {j : ℕ} (h1 : 1 ≤ sched j) :
    0 ≤ roundMaxIters sched j := by
  unfold roundMaxIters roundRange
  have hge : (1 : ℝ) ≤ (⌈sched j⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
  linarith

private theorem roundMaxIters_le_sched {sched : ℕ → ℝ} {j : ℕ} (h1 : 1 ≤ sched j) :
    roundMaxIters sched j ≤ sched j := by
  unfold roundMaxIters roundRange
  have hlt : (⌈sched j⌉₊ : ℝ) < sched j + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

private theorem survivalProb_shift_le {n : ℕ} {f : BooleanFunction n} {sched : ℕ → ℝ}
    (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n)
    {t : ℕ} (hthresh : ∀ j, t ≤ j → criticalPoint f ≤ sched j) (r : ℕ) :
    survivalProb f sched (t + r) ≤ (3 / 4 : ℝ) ^ r := by
  induction r with
  | zero =>
    simpa using survivalProb_le_one f sched t
  | succ r ih =>
    have hge : criticalPoint f ≤ (roundRange sched (t + r) : ℝ) :=
      (hthresh (t + r) (Nat.le_add_right t r)).trans (Nat.le_ceil _)
    have hp : 1 / 4 ≤ roundSuccessProb f sched (t + r) :=
      avgGroverSuccessProb_ge_quarter ha hb hge
    have hstep : 1 - roundSuccessProb f sched (t + r) ≤ 3 / 4 := by linarith
    rw [← Nat.add_assoc, survivalProb, Finset.prod_range_succ, pow_succ]
    change survivalProb f sched (t + r) * (1 - roundSuccessProb f sched (t + r)) ≤ _
    exact mul_le_mul ih hstep (by linarith [roundSuccessProb_le_one f sched (t + r)])
      (by positivity)

/-- **Almost-sure termination**: for any schedule `sched` with `1 ≤ sched j` reaching `m^*`
eventually (including both `uncappedSchedule` and `cappedSchedule` for any `λ > 1`), the
halting probabilities sum to `1`. -/
theorem haltProb_hasSum_one {n : ℕ} {f : BooleanFunction n} {sched : ℕ → ℝ} {lam : ℝ}
    (hlam : 1 < lam) (ha : 0 < markedCount f) (hb : markedCount f < 2 ^ n)
    (hthresh : ∀ j, criticalPoint f ≤ lam ^ j → criticalPoint f ≤ sched j) :
    HasSum (haltProb f sched) 1 := by
  obtain ⟨t, ht_ge, _⟩ := exists_threshold_pow hlam (criticalPoint_ge_one ha hb)
  have hsched_t : ∀ j, t ≤ j → criticalPoint f ≤ sched j := fun j hj ↦
    hthresh j (ht_ge.trans (pow_le_pow_right₀ hlam.le hj))
  have hhalt_nn : ∀ j, 0 ≤ haltProb f sched j := fun j ↦
    mul_nonneg (survivalProb_nonneg f sched j) (roundSuccessProb_nonneg f sched j)
  rw [hasSum_iff_tendsto_nat_of_nonneg hhalt_nn]
  simp_rw [sum_haltProb_range]
  have hS_zero : Tendsto (survivalProb f sched) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat t]
    refine squeeze_zero (fun r ↦ survivalProb_nonneg f sched (r + t))
      (fun r ↦ by simpa [add_comm] using survivalProb_shift_le ha hb hsched_t r)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  simpa using tendsto_const_nhds.sub hS_zero

/-- **Theorem 2 and Remark 3 (`main.tex:483-546`)**: for any growth factor
`1 < λ < 4 / 3`, any `f` with `1 ≤ a ≤ 2^n / 2`, and any schedule bounded by `λ^j` that crosses
`m^*` once `λ^j ≥ m^*` (covering both the uncapped schedule `λ^j` and the BBHT-capped schedule
`min(λ^j, √N)`), the expected number of Grover iterations is finite and bounded by
`(1 / 2) * (λ / (λ - 1) + λ / (1 - 3 λ / 4)) * m^* < C(λ) √(2^n / a)`, and the worst-case
per-round expectation is at most `(λ / (λ - 1) + λ / (1 - 3 λ / 4)) * m^*`. -/
theorem unknownSearch_expectedIters_le {n : ℕ} {f : BooleanFunction n} {sched : ℕ → ℝ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam2 : lam < 4 / 3)
    (ha : 0 < markedCount f) (hle : 2 * markedCount f ≤ 2 ^ n)
    (h1 : ∀ j, 1 ≤ sched j) (hub : ∀ j, sched j ≤ lam ^ j)
    (hthresh : ∀ j, criticalPoint f ≤ lam ^ j → criticalPoint f ≤ sched j) :
    Summable (fun j ↦ survivalProb f sched j * roundExpectedIters sched j) ∧
      expectedWorstCaseIters f sched ≤
        (lam / (lam - 1) + lam / (1 - 3 * lam / 4)) * criticalPoint f ∧
      expectedTotalIters f sched ≤
        (1 / 2) * (lam / (lam - 1) + lam / (1 - 3 * lam / 4)) * criticalPoint f ∧
      expectedTotalIters f sched <
        (1 / 2) * (lam / (lam - 1) + lam / (1 - 3 * lam / 4)) *
          Real.sqrt ((2 ^ n : ℝ) / markedCount f) := by
  have hb : markedCount f < 2 ^ n := by omega
  set mstar := criticalPoint f
  have hmstar_ge : 1 ≤ mstar := criticalPoint_ge_one ha hb
  obtain ⟨t, ht_ge, ht_le⟩ := exists_threshold_pow hlam1 hmstar_ge
  have hsched_t : ∀ j, t ≤ j → mstar ≤ sched j := fun j hj ↦
    hthresh j (ht_ge.trans (pow_le_pow_right₀ hlam1.le hj))
  let g : ℕ → ℝ := fun j ↦ survivalProb f sched j * roundMaxIters sched j
  have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦
    mul_nonneg (survivalProb_nonneg f sched j) (roundMaxIters_nonneg (h1 j))
  -- Tail domination for `j = r + t`.
  set r0 : ℝ := 3 * lam / 4
  have hr0_nonneg : 0 ≤ r0 := by dsimp only [r0]; linarith
  have hr0_lt : r0 < 1 := by dsimp only [r0]; linarith
  have htail_le (r : ℕ) : g (r + t) ≤ (lam * mstar) * r0 ^ r := by
    have hS : survivalProb f sched (r + t) ≤ (3 / 4 : ℝ) ^ r := by
      simpa [add_comm] using survivalProb_shift_le ha hb hsched_t r
    have hM : roundMaxIters sched (r + t) ≤ lam * mstar * lam ^ r := by
      calc
        roundMaxIters sched (r + t) ≤ sched (r + t) := roundMaxIters_le_sched (h1 (r + t))
        _ ≤ lam ^ (r + t) := hub (r + t)
        _ = lam ^ t * lam ^ r := by rw [pow_add, mul_comm]
        _ ≤ (lam * mstar) * lam ^ r := by gcongr
    have hmul : g (r + t) ≤ (3 / 4 : ℝ) ^ r * (lam * mstar * lam ^ r) :=
      mul_le_mul hS hM (roundMaxIters_nonneg (h1 (r + t))) (by positivity)
    calc
      g (r + t) ≤ (3 / 4 : ℝ) ^ r * (lam * mstar * lam ^ r) := hmul
      _ = (lam * mstar) * ((3 / 4 : ℝ) * lam) ^ r := by rw [mul_pow]; ring
      _ = (lam * mstar) * r0 ^ r := by congr 2; ring
  have hdom_hasSum : HasSum (fun r : ℕ ↦ (lam * mstar) * r0 ^ r) ((lam * mstar) * (1 - r0)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0_nonneg hr0_lt).mul_left (lam * mstar)
  have htail_summable : Summable (fun r : ℕ ↦ g (r + t)) :=
    Summable.of_nonneg_of_le (fun r ↦ hg_nonneg (r + t)) htail_le hdom_hasSum.summable
  have hg_summable : Summable g := (summable_nat_add_iff t).mp htail_summable
  -- Prefix sum bound: `∑_{j < t} g j ≤ (λ / (λ - 1)) * m^*`.
  have hprefix_le : ∑ j ∈ Finset.range t, g j ≤ (lam / (lam - 1)) * mstar := by
    have hgeom : ∑ j ∈ Finset.range t, lam ^ j = (lam ^ t - 1) / (lam - 1) := by
      have hne : lam - 1 ≠ 0 := by linarith
      have := geom_sum_mul lam t
      field_simp
      linarith
    calc
      ∑ j ∈ Finset.range t, g j
          ≤ ∑ j ∈ Finset.range t, lam ^ j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hS : survivalProb f sched j ≤ 1 := survivalProb_le_one f sched j
            have hM : roundMaxIters sched j ≤ lam ^ j :=
              (roundMaxIters_le_sched (h1 j)).trans (hub j)
            calc
              survivalProb f sched j * roundMaxIters sched j
                  ≤ 1 * lam ^ j := mul_le_mul hS hM (roundMaxIters_nonneg (h1 j)) zero_le_one
              _ = lam ^ j := one_mul _
      _ = (lam ^ t - 1) / (lam - 1) := hgeom
      _ ≤ (lam * mstar) / (lam - 1) := by
            gcongr
            linarith
      _ = (lam / (lam - 1)) * mstar := by ring
  -- Tail sum bound: `∑' r, g (r + t) ≤ (λ / (1 - 3 λ / 4)) * m^*`.
  have htail_sum_le : (∑' r : ℕ, g (r + t)) ≤ (lam / (1 - 3 * lam / 4)) * mstar := by
    calc
      ∑' r : ℕ, g (r + t) ≤ ∑' r : ℕ, (lam * mstar) * r0 ^ r :=
        htail_summable.tsum_le_tsum htail_le hdom_hasSum.summable
      _ = (lam * mstar) * (1 - r0)⁻¹ := hdom_hasSum.tsum_eq
      _ = (lam / (1 - 3 * lam / 4)) * mstar := by
        dsimp only [r0]
        rw [div_eq_mul_inv]
        ring
  have hsplit : ∑' j : ℕ, g j = (∑ j ∈ Finset.range t, g j) + ∑' r : ℕ, g (r + t) :=
    (hg_summable.sum_add_tsum_nat_add t).symm
  have hworst : expectedWorstCaseIters f sched ≤
      (lam / (lam - 1) + lam / (1 - 3 * lam / 4)) * mstar := by
    change ∑' j : ℕ, g j ≤ _
    rw [hsplit]
    linarith
  have hhalf_eq : (fun j ↦ survivalProb f sched j * roundExpectedIters sched j) =
      fun j ↦ (1 / 2 : ℝ) * g j := by
    funext j
    simp only [g, roundExpectedIters, roundMaxIters]
    ring
  have hsumm_half : Summable (fun j ↦ survivalProb f sched j * roundExpectedIters sched j) := by
    rw [hhalf_eq]
    exact hg_summable.mul_left (1 / 2 : ℝ)
  have htot_eq : expectedTotalIters f sched = (1 / 2 : ℝ) * expectedWorstCaseIters f sched := by
    unfold expectedTotalIters expectedWorstCaseIters
    rw [hhalf_eq, tsum_mul_left]
  have htot_le :
      expectedTotalIters f sched ≤
        (1 / 2) * (lam / (lam - 1) + lam / (1 - 3 * lam / 4)) * mstar := by
    rw [htot_eq]
    linarith
  have hconst_pos : 0 < (1 / 2 : ℝ) * (lam / (lam - 1) + lam / (1 - 3 * lam / 4)) := by
    have h1' : 0 < lam / (lam - 1) := div_pos (by linarith) (by linarith)
    have h2' : 0 < lam / (1 - 3 * lam / 4) := div_pos (by linarith) (by linarith)
    linarith
  have htot_lt :
      expectedTotalIters f sched <
        (1 / 2) * (lam / (lam - 1) + lam / (1 - 3 * lam / 4)) *
          Real.sqrt ((2 ^ n : ℝ) / markedCount f) :=
    lt_of_le_of_lt htot_le
      (mul_lt_mul_of_pos_left (criticalPoint_lt_sqrt_div ha hle).2 hconst_pos)
  exact ⟨hsumm_half, hworst, htot_le, htot_lt⟩

/-- **Halting-time expectation identity** (`main.tex:518`):
`∑_{ℓ=0}^∞ (∑_{j=0}^ℓ μ_j) · Pr[halt = ℓ] = expectedTotalIters f sched`. -/
theorem expectedTotalIters_hasSum_haltProb {n : ℕ} {f : BooleanFunction n} {sched : ℕ → ℝ}
    {lam : ℝ} (hlam1 : 1 < lam) (hlam2 : lam < 4 / 3)
    (ha : 0 < markedCount f) (hle : 2 * markedCount f ≤ 2 ^ n)
    (h1 : ∀ j, 1 ≤ sched j) (hub : ∀ j, sched j ≤ lam ^ j)
    (hthresh : ∀ j, criticalPoint f ≤ lam ^ j → criticalPoint f ≤ sched j) :
    HasSum
      (fun l : ℕ ↦ (∑ j ∈ Finset.range (l + 1), roundExpectedIters sched j) * haltProb f sched l)
      (expectedTotalIters f sched) := by
  have hb : markedCount f < 2 ^ n := by omega
  have hmain := unknownSearch_expectedIters_le hlam1 hlam2 ha hle h1 hub hthresh
  have hsumm : Summable (fun j ↦ survivalProb f sched j * roundExpectedIters sched j) := hmain.1
  have hterm_nonneg : ∀ l : ℕ,
      0 ≤ (∑ j ∈ Finset.range (l + 1), roundExpectedIters sched j) * haltProb f sched l := by
    intro l
    refine mul_nonneg (Finset.sum_nonneg fun j _ ↦ ?_)
      (mul_nonneg (survivalProb_nonneg f sched l)
        (avgGroverSuccessProb_nonneg f (roundRange sched l)))
    have := roundMaxIters_nonneg (h1 j)
    unfold roundExpectedIters roundMaxIters at *
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nonneg]
  -- Abel summation identity on `Finset.range K`.
  have habel (K : ℕ) :
      ∑ l ∈ Finset.range K,
          (∑ j ∈ Finset.range (l + 1), roundExpectedIters sched j) * haltProb f sched l =
        (∑ j ∈ Finset.range K, survivalProb f sched j * roundExpectedIters sched j) -
          survivalProb f sched K * ∑ j ∈ Finset.range K, roundExpectedIters sched j := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
        survivalProb_succ]
      ring
  simp_rw [habel]
  -- Show the boundary term `S_K * ∑_{j < K} μ_j → 0` as `K → ∞`.
  obtain ⟨t, ht_ge, _⟩ := exists_threshold_pow hlam1 (criticalPoint_ge_one ha hb)
  have hsched_t : ∀ j, t ≤ j → criticalPoint f ≤ sched j := fun j hj ↦
    hthresh j (ht_ge.trans (pow_le_pow_right₀ hlam1.le hj))
  have hbdry_zero :
      Tendsto (fun K ↦ survivalProb f sched K * ∑ j ∈ Finset.range K, roundExpectedIters sched j)
        atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat t]
    set r0 : ℝ := 3 * lam / 4
    have hnonneg (r : ℕ) :
        0 ≤ survivalProb f sched (r + t) *
          ∑ j ∈ Finset.range (r + t), roundExpectedIters sched j :=
      mul_nonneg (survivalProb_nonneg f sched (r + t))
        (Finset.sum_nonneg fun j _ ↦ by
          have := roundMaxIters_nonneg (h1 j)
          unfold roundExpectedIters roundMaxIters at *
          linarith)
    have hdom (r : ℕ) :
        survivalProb f sched (r + t) * ∑ j ∈ Finset.range (r + t), roundExpectedIters sched j ≤
          (lam ^ t / (lam - 1)) * r0 ^ r := by
      have hS : survivalProb f sched (r + t) ≤ (3 / 4 : ℝ) ^ r := by
        simpa [add_comm] using survivalProb_shift_le ha hb hsched_t r
      have hsum_le : ∑ j ∈ Finset.range (r + t), roundExpectedIters sched j ≤
          lam ^ (r + t) / (lam - 1) := by
        have hgeom : ∑ j ∈ Finset.range (r + t), lam ^ j = (lam ^ (r + t) - 1) / (lam - 1) := by
          have hne : lam - 1 ≠ 0 := by linarith
          have := geom_sum_mul lam (r + t)
          field_simp
          linarith
        calc
          ∑ j ∈ Finset.range (r + t), roundExpectedIters sched j
              ≤ ∑ j ∈ Finset.range (r + t), lam ^ j := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hM : roundMaxIters sched j ≤ lam ^ j :=
                  (roundMaxIters_le_sched (h1 j)).trans (hub j)
                have hM0 : 0 ≤ roundMaxIters sched j := roundMaxIters_nonneg (h1 j)
                unfold roundExpectedIters roundMaxIters at *
                linarith
          _ = (lam ^ (r + t) - 1) / (lam - 1) := hgeom
          _ ≤ lam ^ (r + t) / (lam - 1) := by gcongr; linarith
      calc
        survivalProb f sched (r + t) * ∑ j ∈ Finset.range (r + t), roundExpectedIters sched j
            ≤ (3 / 4 : ℝ) ^ r * (lam ^ (r + t) / (lam - 1)) :=
              mul_le_mul hS hsum_le
                (Finset.sum_nonneg fun j _ ↦ by
                  have := roundMaxIters_nonneg (h1 j)
                  unfold roundExpectedIters roundMaxIters at *
                  linarith)
                (by positivity)
        _ = (lam ^ t / (lam - 1)) * r0 ^ r := by
              rw [pow_add]
              have hr0_pow : r0 ^ r = (3 / 4 : ℝ) ^ r * lam ^ r := by
                rw [← mul_pow]
                congr 1
                dsimp only [r0]
                ring
              rw [hr0_pow]
              ring
    have hr0_nn : 0 ≤ r0 := by dsimp only [r0]; linarith
    have hr0_lt1 : r0 < 1 := by dsimp only [r0]; linarith
    have hr0_tendsto : Tendsto (fun r : ℕ ↦ (lam ^ t / (lam - 1)) * r0 ^ r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0_nn hr0_lt1).const_mul
        (lam ^ t / (lam - 1))
    exact squeeze_zero hnonneg hdom hr0_tendsto
  have hmain_tendsto := hsumm.hasSum.tendsto_sum_nat
  simpa [expectedTotalIters] using hmain_tendsto.sub hbdry_zero

/-- **Specialization of Theorem 2 to `λ = 6 / 5`** (`main.tex:462, 536-537`):
for both the uncapped schedule `(6 / 5)^j` and the BBHT-capped schedule `min((6 / 5)^j, √(2^n))`,
if `1 ≤ a ≤ 2^n / 2`, the expected number of Grover iterations is at most `9 m^* < 9 √(2^n / a)`
(and worst-case per-round expectation is at most `18 m^*`). -/
theorem unknownSearch_sixFifths_expectedIters_le {n : ℕ} {f : BooleanFunction n}
    (ha : 0 < markedCount f) (hle : 2 * markedCount f ≤ 2 ^ n) :
    expectedTotalIters f (uncappedSchedule (6 / 5)) ≤ 9 * criticalPoint f ∧
      expectedTotalIters f (uncappedSchedule (6 / 5)) <
        9 * Real.sqrt ((2 ^ n : ℝ) / markedCount f) ∧
      expectedTotalIters f (cappedSchedule n (6 / 5)) ≤ 9 * criticalPoint f ∧
      expectedTotalIters f (cappedSchedule n (6 / 5)) <
        9 * Real.sqrt ((2 ^ n : ℝ) / markedCount f) := by
  have hconst :
      (1 / 2 : ℝ) * ((6 / 5 : ℝ) / (6 / 5 - 1) + (6 / 5) / (1 - 3 * (6 / 5) / 4)) = 9 := by
    norm_num
  have huncap := unknownSearch_expectedIters_le (f := f) (sched := uncappedSchedule (6 / 5))
    (lam := 6 / 5) (by norm_num) (by norm_num) ha hle
    (fun j ↦ one_le_pow₀ (by norm_num))
    (fun _ ↦ le_rfl)
    (fun _ h ↦ h)
  have hcap := unknownSearch_expectedIters_le (f := f) (sched := cappedSchedule n (6 / 5))
    (lam := 6 / 5) (by norm_num) (by norm_num) ha hle
    (fun j ↦ le_min (one_le_pow₀ (by norm_num))
      (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_two_pow)))
    (fun j ↦ min_le_left _ _)
    (fun j hj ↦ le_min hj (by
      have hlt := (criticalPoint_lt_sqrt_div ha hle).2
      have hle_sqrt : Real.sqrt ((2 ^ n : ℝ) / markedCount f) ≤ Real.sqrt (2 ^ n : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact div_le_self (by positivity) (by exact_mod_cast ha)
      exact hlt.le.trans hle_sqrt))
  rw [hconst] at huncap hcap
  exact ⟨huncap.2.2.1, huncap.2.2.2, hcap.2.2.1, hcap.2.2.2⟩

/-! ### Source-discrepancy witnesses and non-vacuity witness -/

/-- **Counterexample to the literal `while m ≤ √N` termination condition (`main.tex:468`)**:
at `n = 1` (`N = 2`, `a = 1`, `λ = 6 / 5`), `m_2 = (6 / 5)^2 = 36 / 25 > √2`, so a loop that
exits once `m > √N` executes only two rounds (`j = 0, 1`, each with `P_1 = P_2 = 1 / 2`) and
fails to find the marked item with probability `1 / 4 > 0`. -/
theorem literalWhileLoop_failureProb_pos :
    let f : BooleanFunction 1 := fun x ↦ x 0
    markedCount f = 1 ∧
      Real.sqrt (2 ^ 1 : ℝ) < uncappedSchedule (6 / 5) 2 ∧
      survivalProb f (uncappedSchedule (6 / 5)) 2 = 1 / 4 := by
  intro f
  have hcount : markedCount f = 1 := by
    rw [markedCount_eq_card_filter]
    decide
  have hθ : groverAngle f = Real.pi / 4 := by
    rw [groverAngle_eq_arcsin, hcount]
    have hq : ((1 : ℕ) : ℝ) / (2 ^ 1 : ℝ) = (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hq, Real.sqrt_sq (by positivity), ← Real.sin_pi_div_four,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hgamma (k : ℕ) : groverSuccessProb f k = 1 / 2 := by
    rw [groverSuccessProb_eq_sin_sq, hθ, Real.sin_sq_eq_half_sub]
    have hcos : Real.cos (2 * ((2 * (k : ℝ) + 1) * (Real.pi / 4))) = 0 := by
      rw [show 2 * ((2 * (k : ℝ) + 1) * (Real.pi / 4)) = (k : ℝ) * Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    linarith
  have hm0 : roundRange (uncappedSchedule (6 / 5)) 0 = 1 := by
    simp [roundRange, uncappedSchedule]
  have hm1 : roundRange (uncappedSchedule (6 / 5)) 1 = 2 := by
    rw [roundRange, uncappedSchedule, pow_one]
    exact (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
  have hp0 : roundSuccessProb f (uncappedSchedule (6 / 5)) 0 = 1 / 2 := by
    rw [roundSuccessProb, hm0, avgGroverSuccessProb]
    simp [hgamma]
  have hp1 : roundSuccessProb f (uncappedSchedule (6 / 5)) 1 = 1 / 2 := by
    rw [roundSuccessProb, hm1, avgGroverSuccessProb, Finset.sum_range_succ, Finset.sum_range_one,
      hgamma 0, hgamma 1]
    norm_num
  have hsurv : survivalProb f (uncappedSchedule (6 / 5)) 2 = 1 / 4 := by
    rw [survivalProb, Finset.prod_range_succ, Finset.prod_range_one, hp0, hp1]
    norm_num
  have hgt : Real.sqrt (2 ^ 1 : ℝ) < uncappedSchedule (6 / 5) 2 := by
    rw [uncappedSchedule, Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hcount, hgt, hsurv⟩

/-- **Counterexample to the intermediate proof inequality `Pr[L = ℓ] ≤ (3/4)^{ℓ - 1} · (1/4)`**
(`main.tex:514`): at `n = 1` (`N = 2`, `a = 1`, `m^* = 1`), the first post-threshold round halts
with probability `1 / 2 > (3 / 4)^0 · (1 / 4) = 1 / 4`. -/
theorem literalProbBound_counterexample :
    let f : BooleanFunction 1 := fun x ↦ x 0
    criticalPoint f = 1 ∧
      haltProb f (uncappedSchedule (6 / 5)) 0 = 1 / 2 ∧
      (3 / 4 : ℝ) ^ 0 * (1 / 4 : ℝ) < haltProb f (uncappedSchedule (6 / 5)) 0 := by
  intro f
  have hcount : markedCount f = 1 := by
    rw [markedCount_eq_card_filter]
    decide
  have hθ : groverAngle f = Real.pi / 4 := by
    rw [groverAngle_eq_arcsin, hcount]
    have hq : ((1 : ℕ) : ℝ) / (2 ^ 1 : ℝ) = (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hq, Real.sqrt_sq (by positivity), ← Real.sin_pi_div_four,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hmstar : criticalPoint f = 1 := by
    rw [criticalPoint, hθ, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have hhalt : haltProb f (uncappedSchedule (6 / 5)) 0 = 1 / 2 := by
    rw [haltProb, survivalProb, Finset.prod_range_zero, one_mul, roundSuccessProb, roundRange,
      uncappedSchedule, pow_zero, Nat.ceil_one, avgGroverSuccessProb, Finset.sum_range_one,
      groverSuccessProb_eq_sin_sq, hθ]
    norm_num [Real.sin_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hmstar, hhalt, by rw [hhalt]; norm_num⟩

/-- Non-degenerate witness for Subsection 2.1 (`n = 3`, `N = 8`, `a = 2`, `λ = 6 / 5`):
inhabits `unknownSearch_sixFifths_expectedIters_le` with `criticalPoint f = 2 / √3` and
`expectedTotalIters < 18`. -/
theorem unknownSearch_nonvacuity_witness :
    let f : BooleanFunction 3 := fun x ↦ decide (x 0 = false ∧ x 1 = false)
    0 < markedCount f ∧
      2 * markedCount f ≤ 2 ^ 3 ∧
      expectedTotalIters f (cappedSchedule 3 (6 / 5)) < 18 := by
  intro f
  have hcount : markedCount f = 2 := by
    rw [markedCount_eq_card_filter]
    decide
  have ha : 0 < markedCount f := by omega
  have hle : 2 * markedCount f ≤ 2 ^ 3 := by omega
  have hmain := (unknownSearch_sixFifths_expectedIters_le ha hle).2.2.2
  have hsqrt : Real.sqrt ((2 ^ 3 : ℝ) / markedCount f) = 2 := by
    rw [hcount]
    have : ((2 ^ 3 : ℝ) / (2 : ℕ)) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hmain
  exact ⟨ha, hle, by linarith⟩

end Papers.arxiv_1709_01236
