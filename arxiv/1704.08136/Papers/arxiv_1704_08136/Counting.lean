module

public import PaperLib.Combinatorics.LatinSquare.Asymptotics
public import Papers.arxiv_1704_08136.CountingBounds

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Asymptotics of the Number of Sudoku Squares

Formalization of Section 5 of Mohammad Mahdian and Ebadollah S. Mahmoodian, *Sudoku Rectangle
Completion* (`arXiv:1704.08136v1`): base-case Sudoku counts, explicit finite Stirling bounds
derived from Equations (1) and (2) (`Papers.arxiv_1704_08136.CountingBounds`) via Theorems B and C
(`RegularMatching`), Theorem 5 (`Sud(n)^{1/n²} ~ e⁻³ n` with `n = k²`), and Corollary 1 on the
asymptotic fraction of Latin squares of order `n = k²` that are Sudoku squares.

## Main declarations

- `Papers.arxiv_1704_08136.sudokuSquareCount_pos`,
  `Papers.arxiv_1704_08136.sudokuSquareCount_zero`,
  `Papers.arxiv_1704_08136.sudokuSquareCount_one`,
  `Papers.arxiv_1704_08136.sudokuSquareCount_two`: positivity and exact base cases for
  `sudokuSquareCount`.
- `Papers.arxiv_1704_08136.exp_neg_three_mul_sq_pow_le_sudokuSquareCount`: explicit finite lower
  bound `(e⁻³ * k²) ^ ((k²)²) ≤ Sud(k²)` for `k ≥ 1`.
- `Papers.arxiv_1704_08136.sudokuSquareCount_le_rpow_harmonic_mul`: explicit finite upper bound
  `Sud(k²) ≤ (e * k) ^ (2 * k³ * (1 + harmonic k)) * (e⁻³ * k²) ^ ((k²)²)` for `k ≥ 1`.
- `Papers.arxiv_1704_08136.sudokuSquareCount_rpow_isEquivalent`: Theorem 5,
  `Sud(k²)^{1 / (k²)²} ~ e⁻³ * k²` as `k → ∞`.
- `Papers.arxiv_1704_08136.tendsto_sudokuSquareCount_div_latinSquareCount_rpow`,
  `Papers.arxiv_1704_08136.sudokuSquareCount_div_latinSquareCount_eq_exp_neg_one_add`: Corollary 1
  comparing `sudokuSquareCount k` with `LatinSquare.count (k ^ 2)`.

## Source correspondence

Corresponds to Section 5 of `main.tex` (`arXiv:1704.08136v1`):
- Theorem B (Egorychev–Falikman / van der Waerden lower bound):
  `SimpleGraph.IsBipartiteWith.factorial_mul_div_pow_le_perfectMatchingCount`,
  `SimpleGraph.factorial_mul_div_pow_le_minBipartitePerfectMatchings` (imported from
  `PaperLib.Combinatorics.MatchingEnumeration.RegularMatching`).
- Theorem C (Brégman–Minc upper bound):
  `SimpleGraph.IsBipartiteWith.perfectMatchingCount_le_factorial_rpow`,
  `SimpleGraph.maxBipartitePerfectMatchings_le_factorial_rpow` (imported from
  `PaperLib.Combinatorics.MatchingEnumeration.RegularMatching`).
- Equation (1):
  `Papers.arxiv_1704_08136.prod_minBipartitePerfectMatchings_le_sudokuSquareCount`
  (in `Papers.arxiv_1704_08136.CountingBounds`).
- Equation (2):
  `Papers.arxiv_1704_08136.sudokuSquareCount_le_prod_maxBipartitePerfectMatchings`
  (in `Papers.arxiv_1704_08136.CountingBounds`).
- Theorem 5: `Papers.arxiv_1704_08136.sudokuSquareCount_rpow_isEquivalent`.
- Corollary 1 (`(1/e + o(1))^{n²}` fraction of Latin squares):
  `Papers.arxiv_1704_08136.tendsto_sudokuSquareCount_div_latinSquareCount_rpow`,
  `Papers.arxiv_1704_08136.sudokuSquareCount_div_latinSquareCount_eq_exp_neg_one_add`.
-/

@[expose] public section

open Matrix
open scoped Asymptotics Finset Topology

namespace Papers.arxiv_1704_08136

section BaseCases

/-- For every `k : ℕ`, there exists at least one `k² × k²` Sudoku square. -/
theorem sudokuSquareCount_pos (k : ℕ) : 0 < sudokuSquareCount k := by
  rw [sudokuSquareCount_def]
  exact lt_of_lt_of_le (Nat.factorial_pos (k ^ 2)) (factorial_sq_le_card_sudokuMatrixFinSqFinset k)

/-- There is a unique `0 × 0` Sudoku square (`k = 0`). -/
@[simp]
theorem sudokuSquareCount_zero : sudokuSquareCount 0 = 1 := by
  rw [sudokuSquareCount_def, card_sudokuMatrixFinSqFinset_zero]

/-- There is a unique `1 × 1` Sudoku square (`k = 1`). -/
@[simp]
theorem sudokuSquareCount_one : sudokuSquareCount 1 = 1 := by
  rw [sudokuSquareCount_def, card_sudokuMatrixFinSqFinset_one]

/-- There are exactly `288` flat `4 × 4` Sudoku squares (`k = 2`). -/
theorem sudokuSquareCount_two : sudokuSquareCount 2 = 288 := by
  rw [sudokuSquareCount_def, card_sudokuMatrixFinSqFinset_two]

end BaseCases

section AsymptoticBounds

private lemma div_exp_pow_le_factorial_aux (d : ℕ) :
    ((d : ℝ) / Real.exp 1) ^ d ≤ (d.factorial : ℝ) := by
  rcases d with _ | m
  · simp
  · have hpi : (1 : ℝ) ≤ 2 * Real.pi * ((m + 1 : ℕ) : ℝ) := by
      have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) := by
      simpa using Real.sqrt_le_sqrt hpi
    calc
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)
          = 1 * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := (one_mul _).symm
      _ ≤ Real.sqrt (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) *
            (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by gcongr
      _ ≤ ((m + 1).factorial : ℝ) := Stirling.le_factorial_stirling (m + 1)

private lemma factorial_le_exp_mul_sqrt_mul_div_exp_pow {d : ℕ} (hd : 1 ≤ d) :
    (d.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt d * ((d : ℝ) / Real.exp 1) ^ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd)
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  have hden : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  rw [div_le_iff₀ hden] at hanti
  refine hanti.trans_eq ?_
  rw [Real.sqrt_mul zero_le_two]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs2]

private lemma prod_Icc_cast_eq_factorial (k : ℕ) :
    ∏ d ∈ Finset.Icc 1 k, (d : ℝ) = (k.factorial : ℝ) := by
  have hIcc : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := rfl
  rw [hIcc, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]

private lemma prod_Icc_rev_eq {α : Type*} [CommMonoid α] (k : ℕ) (f : ℕ → α) :
    ∏ l ∈ Finset.Icc 1 k, f (k + 1 - l) = ∏ d ∈ Finset.Icc 1 k, f d := by
  refine Finset.prod_bij (fun l _ ↦ k + 1 - l) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
  · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_Icc] at hl₁ hl₂; omega
  · intro d hd
    rw [Finset.mem_Icc] at hd
    exact ⟨k + 1 - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma k_sq_sub_eq_mul {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) :
    k ^ 2 - k * (l - 1) = k * (k + 1 - l) := by
  rw [sq, ← Nat.mul_sub]
  congr 1
  omega

/-- Explicit finite lower bound on `sudokuSquareCount k`: for every `k ≥ 1`,
`(e⁻³ * k²) ^ ((k²)²) ≤ Sud(k²)`. -/
theorem exp_neg_three_mul_sq_pow_le_sudokuSquareCount {k : ℕ} (hk : 1 ≤ k) :
    (Real.exp (-3) * (k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2) ≤ (sudokuSquareCount k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_fac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hstage1_term : ∀ d ∈ Finset.Icc 1 k,
      ((((k ^ 2).factorial : ℝ) * ((d : ℝ) / (k : ℝ)) ^ (k ^ 2)) / (k.factorial : ℝ) ^ k) ^ k ≤
        ((SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k * d) : ℝ) /
          (k.factorial : ℝ) ^ k) ^ k := by
    intro d hd
    have hdk : d ≤ k := (Finset.mem_Icc.mp hd).2
    have hkd : k * d ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left k hdk
    have hvdw := SimpleGraph.factorial_mul_div_pow_le_minBipartitePerfectMatchings hkd
    have hratio : ((k * d : ℕ) : ℝ) / ((k ^ 2 : ℕ) : ℝ) = (d : ℝ) / (k : ℝ) := by
      push_cast; field_simp [hk_pos.ne']
    rw [hratio] at hvdw
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hvdw (by positivity)) k
  have hstage1_prod :
      ((k : ℝ) / Real.exp 1) ^ ((k ^ 2) ^ 2) ≤
        ∏ l ∈ Finset.Icc 1 k,
          ((SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) /
            (k.factorial : ℝ) ^ k) ^ k := by
    have hrew : ∏ l ∈ Finset.Icc 1 k,
          ((SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) /
            (k.factorial : ℝ) ^ k) ^ k =
        ∏ d ∈ Finset.Icc 1 k,
          ((SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k * d) : ℝ) /
            (k.factorial : ℝ) ^ k) ^ k := by
      have hcongr : ∏ l ∈ Finset.Icc 1 k,
            ((SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) /
              (k.factorial : ℝ) ^ k) ^ k =
          ∏ l ∈ Finset.Icc 1 k,
            ((SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k * (k + 1 - l)) : ℝ) /
              (k.factorial : ℝ) ^ k) ^ k := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
        rw [k_sq_sub_eq_mul hl1 hlk]
      rw [hcongr, prod_Icc_rev_eq k (fun d ↦
        ((SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k * d) : ℝ) /
          (k.factorial : ℝ) ^ k) ^ k)]
    rw [hrew]
    have hprod_le := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hstage1_term
    have hprod_id :
        ∏ d ∈ Finset.Icc 1 k,
            ((((k ^ 2).factorial : ℝ) * ((d : ℝ) / (k : ℝ)) ^ (k ^ 2)) /
              (k.factorial : ℝ) ^ k) ^ k =
          ((k ^ 2).factorial : ℝ) ^ (k ^ 2) / (k : ℝ) ^ ((k ^ 2) ^ 2) := by
      simp_rw [div_pow, mul_pow, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib,
        Finset.prod_const, Finset.prod_const, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      have hprod_d : ∏ d ∈ Finset.Icc 1 k, ((d : ℝ) ^ (k ^ 2)) ^ k =
          ((k.factorial : ℝ) ^ (k ^ 2)) ^ k := by
        simp_rw [← pow_mul]
        rw [Finset.prod_pow, prod_Icc_cast_eq_factorial, pow_mul]
      have hpow_fac : (((k.factorial : ℝ) ^ k) ^ k) ^ k =
          ((k.factorial : ℝ) ^ (k ^ 2)) ^ k := by
        simp_rw [← pow_mul]; ring
      have hpow_k : (((k : ℝ) ^ (k ^ 2)) ^ k) ^ k = (k : ℝ) ^ ((k ^ 2) ^ 2) := by
        simp_rw [← pow_mul]; ring
      have hfac_sq : (((k ^ 2).factorial : ℝ) ^ k) ^ k = ((k ^ 2).factorial : ℝ) ^ (k ^ 2) := by
        rw [← pow_mul, sq]
      rw [hprod_d, hpow_fac, hpow_k, hfac_sq]
      field_simp [hk_fac_pos.ne', hk_pos.ne']
    have hst : ((k : ℝ) / Real.exp 1) ^ ((k ^ 2) ^ 2) ≤
        ((k ^ 2).factorial : ℝ) ^ (k ^ 2) / (k : ℝ) ^ ((k ^ 2) ^ 2) := by
      have hst_n := pow_le_pow_left₀ (by positivity) (div_exp_pow_le_factorial_aux (k ^ 2)) (k ^ 2)
      rw [← pow_mul, ← sq (k ^ 2)] at hst_n
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) hst_n
      rw [← mul_pow]
      congr 1
      push_cast
      ring
    exact hst.trans (hprod_id ▸ hprod_le)
  have hstage2_term : ∀ r ∈ Finset.Icc 1 k,
      ((k ^ 2).factorial : ℝ) * ((r : ℝ) / ((k ^ 2 : ℕ) : ℝ)) ^ (k ^ 2) ≤
        (SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r : ℝ) := fun r hr ↦ by
    have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
    have hrn : r ≤ k ^ 2 := le_trans hrk (by rw [sq]; exact Nat.le_mul_of_pos_left k hk)
    exact SimpleGraph.factorial_mul_div_pow_le_minBipartitePerfectMatchings hrn
  have hstage2_prod :
      ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2) ≤
        (∏ r ∈ Finset.Icc 1 k,
          (SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k := by
    have hprod_le :
        (∏ r ∈ Finset.Icc 1 k,
            ((k ^ 2).factorial : ℝ) * ((r : ℝ) / ((k ^ 2 : ℕ) : ℝ)) ^ (k ^ 2)) ^ k ≤
          (∏ r ∈ Finset.Icc 1 k,
            (SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k :=
      pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ by positivity)
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hstage2_term) k
    have hprod_id :
        (∏ r ∈ Finset.Icc 1 k,
            ((k ^ 2).factorial : ℝ) * ((r : ℝ) / ((k ^ 2 : ℕ) : ℝ)) ^ (k ^ 2)) ^ k =
          (((k ^ 2).factorial : ℝ) ^ (k ^ 2) * (k.factorial : ℝ) ^ (k * k ^ 2)) /
            ((k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2) := by
      simp_rw [div_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
        Finset.prod_div_distrib, Finset.prod_pow, prod_Icc_cast_eq_factorial,
        Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, mul_div_assoc', div_pow, mul_pow]
      have hpow_fac_n : (((k ^ 2).factorial : ℝ) ^ k) ^ k = ((k ^ 2).factorial : ℝ) ^ (k ^ 2) := by
        rw [← pow_mul, sq]
      have hpow_fac_k : ((k.factorial : ℝ) ^ (k ^ 2)) ^ k = (k.factorial : ℝ) ^ (k * k ^ 2) := by
        rw [← pow_mul, mul_comm]
      have hpow_den : ((((k ^ 2 : ℕ) : ℝ) ^ (k ^ 2)) ^ k) ^ k = ((k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2) := by
        push_cast; simp_rw [← pow_mul]; congr 1; ring
      rw [hpow_fac_n, hpow_fac_k, hpow_den]
    have hst : ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2) ≤
        (((k ^ 2).factorial : ℝ) ^ (k ^ 2) * (k.factorial : ℝ) ^ (k * k ^ 2)) /
          ((k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2) := by
      have hst_n := pow_le_pow_left₀ (by positivity) (div_exp_pow_le_factorial_aux (k ^ 2)) (k ^ 2)
      have hst_k := pow_le_pow_left₀ (by positivity) (div_exp_pow_le_factorial_aux k) (k * k ^ 2)
      rw [← pow_mul, ← sq (k ^ 2)] at hst_n
      rw [← pow_mul, show k * (k * k ^ 2) = (k ^ 2) ^ 2 by ring] at hst_k
      have hmul := mul_le_mul hst_n hst_k (by positivity) (by positivity)
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) hmul
      rw [← mul_pow, ← mul_pow]
      congr 1
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      push_cast
      rw [hexp2]
      field_simp [(Real.exp_pos 1).ne']
    exact hst.trans (hprod_id ▸ hprod_le)
  have hcombine :
      (Real.exp (-3) * (k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2) =
        ((k : ℝ) / Real.exp 1) ^ ((k ^ 2) ^ 2) * ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2) := by
    rw [← mul_pow]
    congr 1
    rw [div_mul_div_comm, ← sq, ← Real.exp_add, show (1 : ℝ) + 2 = 3 by norm_num,
      div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  calc
    (Real.exp (-3) * (k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2)
      = ((k : ℝ) / Real.exp 1) ^ ((k ^ 2) ^ 2) * ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2) :=
          hcombine
    _ ≤ (∏ l ∈ Finset.Icc 1 k,
            ((SimpleGraph.minBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) /
              (k.factorial : ℝ) ^ k) ^ k) *
          (∏ r ∈ Finset.Icc 1 k,
            (SimpleGraph.minBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k :=
        mul_le_mul hstage1_prod hstage2_prod (by positivity) (by positivity)
    _ ≤ (sudokuSquareCount k : ℝ) := prod_minBipartitePerfectMatchings_le_sudokuSquareCount k

/-- Explicit Brégman–Minc / Stirling finite upper bound on `sudokuSquareCount k`: for every `k ≥ 1`,
`Sud(k²) ≤ (e * k) ^ (2 * k³ * (1 + harmonic k)) * (e⁻³ * k²) ^ ((k²)²)`. -/
theorem sudokuSquareCount_le_rpow_harmonic_mul {k : ℕ} (hk : 1 ≤ k) :
    (sudokuSquareCount k : ℝ) ≤
      (Real.exp 1 * (k : ℝ)) ^ (2 * ((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ))) *
        (Real.exp (-3) * (k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let C : ℝ := Real.exp 1 * (k : ℝ)
  have hC_pos : 0 < C := by positivity
  have hH_nonneg : (0 : ℝ) ≤ (harmonic k : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hfac_bound : ∀ {d : ℕ}, 1 ≤ d → d ≤ k ^ 2 →
      (d.factorial : ℝ) ≤ C * ((d : ℝ) / Real.exp 1) ^ d := by
    intro d hd1 hdn
    refine (factorial_le_exp_mul_sqrt_mul_div_exp_pow hd1).trans ?_
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ (k : ℝ) := by
      have hd_le : (d : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hdn
      simpa [Real.sqrt_sq hk_pos.le] using Real.sqrt_le_sqrt hd_le
    dsimp only [C]
    gcongr
  have hprod_C : ∀ (e : ℝ),
      ∏ d ∈ Finset.Icc 1 k, C ^ (e / (d : ℝ)) = C ^ (e * (harmonic k : ℝ)) := fun e ↦ by
    have hsum : ∑ d ∈ Finset.Icc 1 k, e / (d : ℝ) = e * (harmonic k : ℝ) := by
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum,
        Rat.cast_inv, Rat.cast_natCast]
    rw [← hsum]
    induction Finset.Icc 1 k using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hC_pos]
  have hstage1_ub :
      ∏ l ∈ Finset.Icc 1 k,
          ((SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) /
            (k.factorial : ℝ) ^ k) ^ k ≤
        C ^ (((k : ℝ) ^ 2) * (harmonic k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ ((k ^ 2) ^ 2) := by
    have hrew : ∏ l ∈ Finset.Icc 1 k,
          ((SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) /
            (k.factorial : ℝ) ^ k) ^ k =
        ∏ d ∈ Finset.Icc 1 k,
          ((SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k * d) : ℝ) /
            (k.factorial : ℝ) ^ k) ^ k := by
      have hcongr : ∏ l ∈ Finset.Icc 1 k,
            ((SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) /
              (k.factorial : ℝ) ^ k) ^ k =
          ∏ l ∈ Finset.Icc 1 k,
            ((SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k * (k + 1 - l)) : ℝ) /
              (k.factorial : ℝ) ^ k) ^ k := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
        rw [k_sq_sub_eq_mul hl1 hlk]
      rw [hcongr, prod_Icc_rev_eq k (fun d ↦
        ((SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k * d) : ℝ) /
          (k.factorial : ℝ) ^ k) ^ k)]
    rw [hrew]
    have hterm : ∀ d ∈ Finset.Icc 1 k,
        ((SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k * d) : ℝ) /
          (k.factorial : ℝ) ^ k) ^ k ≤
        C ^ (((k : ℝ) ^ 2) / (d : ℝ)) *
          ((((k * d : ℕ) : ℝ) / Real.exp 1) ^ (k * k ^ 2) / ((k.factorial : ℝ) ^ k) ^ k) := by
      intro d hd
      obtain ⟨hd1, hdk⟩ := Finset.mem_Icc.mp hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hkd1 : 1 ≤ k * d := Nat.mul_pos hk hd1
      have hkd_le : k * d ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left k hdk
      have hbm := SimpleGraph.maxBipartitePerfectMatchings_le_factorial_rpow hkd1 hkd_le
      have hst := hfac_bound hkd1 hkd_le
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hst
        (by positivity : (0 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) / ((k * d : ℕ) : ℝ))
      have hbm' := hbm.trans hrpow
      have hpow_k := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by positivity))
        (div_le_div_of_nonneg_right hbm' (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ) ^ k)) k
      refine hpow_k.trans_eq ?_
      rw [div_pow, ← Real.rpow_natCast (_ ^ _ : ℝ) k, ← Real.rpow_mul (by positivity)]
      have hexp_eq : (((k ^ 2 : ℕ) : ℝ) / ((k * d : ℕ) : ℝ)) * (k : ℝ) =
          ((k : ℝ) ^ 2) / (d : ℝ) := by
        push_cast; field_simp [hk_pos.ne', hd_pos.ne']
      rw [hexp_eq, Real.mul_rpow hC_pos.le (by positivity),
        ← Real.rpow_natCast (((k * d : ℕ) : ℝ) / Real.exp 1) (k * d),
        ← Real.rpow_mul (by positivity)]
      have hexp2_eq : ((k * d : ℕ) : ℝ) * (((k : ℝ) ^ 2) / (d : ℝ)) = ((k * k ^ 2 : ℕ) : ℝ) := by
        push_cast; field_simp [hd_pos.ne']
      rw [hexp2_eq, Real.rpow_natCast, mul_div_assoc']
    have hprod_le := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_mul_distrib, hprod_C ((k : ℝ) ^ 2), Finset.prod_div_distrib,
      Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hnum_eq :
        ∏ d ∈ Finset.Icc 1 k, (((k * d : ℕ) : ℝ) / Real.exp 1) ^ (k * k ^ 2) =
          ((k : ℝ) / Real.exp 1) ^ ((k ^ 2) ^ 2) * (k.factorial : ℝ) ^ (k * k ^ 2) := by
      have hfac_term : ∀ d : ℕ,
          (((k * d : ℕ) : ℝ) / Real.exp 1) ^ (k * k ^ 2) =
            ((k : ℝ) / Real.exp 1) ^ (k * k ^ 2) * (d : ℝ) ^ (k * k ^ 2) := fun d ↦ by
        push_cast; rw [mul_div_right_comm, mul_pow]
      simp_rw [hfac_term]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
        Finset.prod_pow, prod_Icc_cast_eq_factorial, ← pow_mul]
      rw [show k * k ^ 2 * k = (k ^ 2) ^ 2 by ring]
    have hden_eq : (((k.factorial : ℝ) ^ k) ^ k) ^ k = (k.factorial : ℝ) ^ (k * k ^ 2) := by
      simp_rw [← pow_mul]; congr 1; ring
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [hnum_eq, hden_eq, mul_div_cancel_right₀ _ (by positivity)]
  have hstage2_ub :
      (∏ r ∈ Finset.Icc 1 k,
          (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k ≤
        C ^ (((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ))) * ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2) := by
    have hterm : ∀ r ∈ Finset.Icc 1 k,
        (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r : ℝ) ^ k ≤
          C ^ (((k : ℝ) ^ 3) / (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ (k * k ^ 2) := fun r hr ↦ by
      obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hrn : r ≤ k ^ 2 := le_trans hrk (by rw [sq]; exact Nat.le_mul_of_pos_left k hk)
      have hbm := SimpleGraph.maxBipartitePerfectMatchings_le_factorial_rpow hr1 hrn
      have hst := hfac_bound hr1 hrn
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hst
        (by positivity : (0 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) / (r : ℝ))
      have hpow_k := pow_le_pow_left₀ (Nat.cast_nonneg _) (hbm.trans hrpow) k
      refine hpow_k.trans_eq ?_
      rw [← Real.rpow_natCast (_ ^ _ : ℝ) k, ← Real.rpow_mul (by positivity)]
      have hexp1 : (((k ^ 2 : ℕ) : ℝ) / (r : ℝ)) * (k : ℝ) = ((k : ℝ) ^ 3) / (r : ℝ) := by
        push_cast; field_simp [hr_pos.ne']
      rw [hexp1, Real.mul_rpow hC_pos.le (by positivity),
        ← Real.rpow_natCast ((r : ℝ) / Real.exp 1) r, ← Real.rpow_mul (by positivity)]
      have hexp2 : (r : ℝ) * (((k : ℝ) ^ 3) / (r : ℝ)) = ((k * k ^ 2 : ℕ) : ℝ) := by
        push_cast; field_simp [hr_pos.ne']
      rw [hexp2, Real.rpow_natCast]
    have hprod_le :
        (∏ r ∈ Finset.Icc 1 k,
            (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k ≤
          ∏ r ∈ Finset.Icc 1 k,
            (C ^ (((k : ℝ) ^ 3) / (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ (k * k ^ 2)) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
    have hprod_eq :
        ∏ r ∈ Finset.Icc 1 k,
            (C ^ (((k : ℝ) ^ 3) / (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ (k * k ^ 2)) =
          C ^ (((k : ℝ) ^ 3) * (harmonic k : ℝ)) *
            ((k.factorial : ℝ) / Real.exp 1 ^ k) ^ (k * k ^ 2) := by
      rw [Finset.prod_mul_distrib, hprod_C ((k : ℝ) ^ 3),
        Finset.prod_pow, Finset.prod_div_distrib, prod_Icc_cast_eq_factorial,
        Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hfac_k : (k.factorial : ℝ) / Real.exp 1 ^ k ≤ C * ((k : ℝ) / Real.exp 2) ^ k := by
      have hst_k := hfac_bound hk (by rw [sq]; exact Nat.le_mul_of_pos_left k hk)
      refine (div_le_div_of_nonneg_right hst_k (by positivity)).trans_eq ?_
      rw [mul_div_assoc, ← div_pow, div_div, ← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num]
    have hfac_pow := pow_le_pow_left₀ (by positivity) hfac_k (k * k ^ 2)
    have hpow_eq : (C * ((k : ℝ) / Real.exp 2) ^ k) ^ (k * k ^ 2) =
        C ^ ((k : ℝ) ^ 3) * ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2) := by
      rw [mul_pow, ← Real.rpow_natCast C (k * k ^ 2), ← pow_mul]
      have h1 : ((k * k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 3 := by push_cast; ring
      have h2 : k * (k * k ^ 2) = (k ^ 2) ^ 2 := by ring
      rw [h1, h2]
    calc
      (∏ r ∈ Finset.Icc 1 k,
          (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k
        ≤ C ^ (((k : ℝ) ^ 3) * (harmonic k : ℝ)) *
            ((k.factorial : ℝ) / Real.exp 1 ^ k) ^ (k * k ^ 2) := hprod_eq ▸ hprod_le
      _ ≤ C ^ (((k : ℝ) ^ 3) * (harmonic k : ℝ)) *
            (C ^ ((k : ℝ) ^ 3) * ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hpow_eq ▸ hfac_pow) (by positivity)
      _ = C ^ (((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ))) *
            ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_add hC_pos,
            show (k : ℝ) ^ 3 * (harmonic k : ℝ) + (k : ℝ) ^ 3 =
              (k : ℝ) ^ 3 * (1 + (harmonic k : ℝ)) by ring]
  have hC_ge_one : (1 : ℝ) ≤ C := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_le_mul_of_one_le_of_one_le he1 hk1
  have hexp_le :
      ((k : ℝ) ^ 2) * (harmonic k : ℝ) + ((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ)) ≤
        2 * ((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow_le : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
    have hterm1 : (k : ℝ) ^ 2 * (harmonic k : ℝ) ≤ (k : ℝ) ^ 3 * (1 + (harmonic k : ℝ)) := by
      nlinarith
    linarith
  have hC_rpow_le :
      C ^ (((k : ℝ) ^ 2) * (harmonic k : ℝ) + ((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ))) ≤
        C ^ (2 * ((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hC_ge_one hexp_le
  have hcombine :
      ((k : ℝ) / Real.exp 1) ^ ((k ^ 2) ^ 2) * ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2) =
        (Real.exp (-3) * (k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2) := by
    rw [← mul_pow]
    congr 1
    rw [div_mul_div_comm, ← sq, ← Real.exp_add, show (1 : ℝ) + 2 = 3 by norm_num,
      div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  calc
    (sudokuSquareCount k : ℝ)
      ≤ (∏ l ∈ Finset.Icc 1 k,
            ((SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) (k ^ 2 - k * (l - 1)) : ℝ) /
              (k.factorial : ℝ) ^ k) ^ k) *
          (∏ r ∈ Finset.Icc 1 k,
            (SimpleGraph.maxBipartitePerfectMatchings (k ^ 2) r : ℝ)) ^ k :=
        sudokuSquareCount_le_prod_maxBipartitePerfectMatchings k
    _ ≤ (C ^ (((k : ℝ) ^ 2) * (harmonic k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ ((k ^ 2) ^ 2)) *
          (C ^ (((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ))) * ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2)) :=
        mul_le_mul hstage1_ub hstage2_ub (by positivity) (by positivity)
    _ = (C ^ (((k : ℝ) ^ 2) * (harmonic k : ℝ)) * C ^ (((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ)))) *
          (((k : ℝ) / Real.exp 1) ^ ((k ^ 2) ^ 2) * ((k : ℝ) / Real.exp 2) ^ ((k ^ 2) ^ 2)) := by
        ring
    _ = C ^ (((k : ℝ) ^ 2) * (harmonic k : ℝ) + ((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ))) *
          (Real.exp (-3) * (k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2) := by
        rw [← Real.rpow_add hC_pos, hcombine]
    _ ≤ C ^ (2 * ((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ))) *
          (Real.exp (-3) * (k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_right hC_rpow_le (by positivity)

private lemma tendsto_two_harmonic_log_mul_div_atTop :
    Filter.Tendsto
      (fun k : ℕ ↦ (2 * (1 + (harmonic k : ℝ)) / (k : ℝ)) * Real.log (Real.exp 1 * (k : ℝ)))
      Filter.atTop (𝓝 0) := by
  have hlog1 : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) Filter.atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      |>.congr (fun k ↦ by simp)
  have hlog_sqrt : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / Real.sqrt k)
      Filter.atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    exact (h0.comp tendsto_natCast_atTop_atTop).congr fun k ↦ by simp [Real.sqrt_eq_rpow]
  have hlog2 : Filter.Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ)) ^ 2 / (k : ℝ))
      Filter.atTop (𝓝 0) := by
    have hsq : Filter.Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ) / Real.sqrt k) ^ 2)
        Filter.atTop (𝓝 ((0 : ℝ) ^ 2)) := hlog_sqrt.pow 2
    rw [zero_pow two_ne_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k _
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hinv : Filter.Tendsto (fun k : ℕ ↦ (4 : ℝ) / (k : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto
      (fun k : ℕ ↦ (4 : ℝ) / (k : ℝ) + 6 * (Real.log (k : ℝ) / (k : ℝ)) +
        2 * ((Real.log (k : ℝ)) ^ 2 / (k : ℝ)))
      Filter.atTop (𝓝 0) := by
    simpa using (hinv.add (hlog1.const_mul 6)).add (hlog2.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hH : (0 : ℝ) ≤ (harmonic k : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hlog_pos : 0 ≤ Real.log (Real.exp 1 * (k : ℝ)) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr hk).ne', Real.log_exp]
      have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
      linarith
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hH_le : (harmonic k : ℝ) ≤ 1 + Real.log k := harmonic_le_one_add_log k
    have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    have hlog_eq : Real.log (Real.exp 1 * (k : ℝ)) = 1 + Real.log k := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr hk).ne', Real.log_exp]
    rw [hlog_eq]
    have h1 : 2 * (1 + (harmonic k : ℝ)) ≤ 2 * (2 + Real.log k) := by linarith
    have hmul : 2 * (1 + (harmonic k : ℝ)) * (1 + Real.log k) ≤
        2 * (2 + Real.log k) * (1 + Real.log k) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have hdiv : (2 * (1 + (harmonic k : ℝ)) / (k : ℝ)) * (1 + Real.log k) ≤
        (2 * (2 + Real.log k) * (1 + Real.log k)) / (k : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg k)
    refine hdiv.trans_eq ?_
    ring

/-- **Theorem 5**: the number `Sud(n)` of Sudoku squares of order `n = k²`
satisfies `Sud(k²)^{1 / (k²)²} ~ e⁻³ k²` as `k → ∞`. -/
theorem sudokuSquareCount_rpow_isEquivalent :
    (fun k : ℕ ↦ (sudokuSquareCount k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) ^ 2) ^ 2)) ~[Filter.atTop]
      fun k : ℕ ↦ Real.exp (-3) * (k : ℝ) ^ 2 := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have htop : Filter.Tendsto
      (fun k : ℕ ↦ (Real.exp 1 * (k : ℝ)) ^ (2 * (1 + (harmonic k : ℝ)) / (k : ℝ)))
      Filter.atTop (𝓝 1) := by
    have hexp : Filter.Tendsto
        (fun k : ℕ ↦ Real.exp ((2 * (1 + (harmonic k : ℝ)) / (k : ℝ)) *
          Real.log (Real.exp 1 * (k : ℝ))))
        Filter.atTop (𝓝 (Real.exp 0)) :=
      Real.continuous_exp.tendsto 0 |>.comp tendsto_two_harmonic_log_mul_div_atTop
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hpos : 0 < Real.exp 1 * (k : ℝ) := mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr hk)
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have ha_pos : 0 < Real.exp (-3) * (k : ℝ) ^ 2 :=
      mul_pos (Real.exp_pos (-3)) (sq_pos_of_pos hk_pos)
    have hlow := Real.rpow_le_rpow (by positivity)
      (exp_neg_three_mul_sq_pow_le_sudokuSquareCount hk)
      (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) ^ 2) ^ 2)
    have ha_rpow :
        ((Real.exp (-3) * (k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2)) ^ ((1 : ℝ) / ((k : ℝ) ^ 2) ^ 2) =
          Real.exp (-3) * (k : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (Real.exp (-3) * (k : ℝ) ^ 2) ((k ^ 2) ^ 2),
        ← Real.rpow_mul ha_pos.le, Nat.cast_pow, Nat.cast_pow,
        mul_one_div_cancel (pow_ne_zero 2 (pow_ne_zero 2 hk_pos.ne')), Real.rpow_one]
    rw [ha_rpow] at hlow
    exact (one_le_div ha_pos).mpr hlow
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have ha_pos : 0 < Real.exp (-3) * (k : ℝ) ^ 2 :=
      mul_pos (Real.exp_pos (-3)) (sq_pos_of_pos hk_pos)
    have hC_pos : 0 < Real.exp 1 * (k : ℝ) := mul_pos (Real.exp_pos 1) hk_pos
    have hup := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (sudokuSquareCount_le_rpow_harmonic_mul hk)
      (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) ^ 2) ^ 2)
    have hrhs :
        ((Real.exp 1 * (k : ℝ)) ^ (2 * ((k : ℝ) ^ 3) * (1 + (harmonic k : ℝ))) *
          (Real.exp (-3) * (k : ℝ) ^ 2) ^ ((k ^ 2) ^ 2)) ^ ((1 : ℝ) / ((k : ℝ) ^ 2) ^ 2) =
        (Real.exp 1 * (k : ℝ)) ^ (2 * (1 + (harmonic k : ℝ)) / (k : ℝ)) *
          (Real.exp (-3) * (k : ℝ) ^ 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC_pos.le,
        ← Real.rpow_natCast (Real.exp (-3) * (k : ℝ) ^ 2) ((k ^ 2) ^ 2),
        ← Real.rpow_mul ha_pos.le, Nat.cast_pow, Nat.cast_pow,
        mul_one_div_cancel (pow_ne_zero 2 (pow_ne_zero 2 hk_pos.ne')), Real.rpow_one]
      congr 2
      field_simp [hk_pos.ne']
    rw [hrhs] at hup
    exact (div_le_iff₀ ha_pos).mpr hup

/-- **Corollary 1 (root-limit form)**: the `(k²)²`-th root of the fraction of order-`k²` Latin
squares that are Sudoku squares converges to `e⁻¹` as `k → ∞`. -/
theorem tendsto_sudokuSquareCount_div_latinSquareCount_rpow :
    Filter.Tendsto
      (fun k : ℕ ↦
        ((sudokuSquareCount k : ℝ) / (LatinSquare.count (k ^ 2) : ℝ)) ^
          ((1 : ℝ) / ((k : ℝ) ^ 2) ^ 2))
      Filter.atTop (𝓝 (Real.exp (-1))) := by
  have hlatin_sq :
      (fun k : ℕ ↦ (LatinSquare.count (k ^ 2) : ℝ) ^ ((1 : ℝ) / ((k : ℝ) ^ 2) ^ 2)) ~[Filter.atTop]
        fun k : ℕ ↦ Real.exp (-2) * (k : ℝ) ^ 2 := by
    have hpow_atTop : Filter.Tendsto (fun k : ℕ ↦ k ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun a ha ↦ le_trans ha (Nat.le_self_pow (by decide) a)⟩
    have hcomp := LatinSquare.count_rpow_isEquivalent.comp_tendsto hpow_atTop
    simpa [Function.comp_def, Nat.cast_pow] using hcomp
  have hdiv := sudokuSquareCount_rpow_isEquivalent.div hlatin_sq
  have hg : Filter.Tendsto
      (fun k : ℕ ↦ (Real.exp (-3) * (k : ℝ) ^ 2) / (Real.exp (-2) * (k : ℝ) ^ 2))
      Filter.atTop (𝓝 (Real.exp (-1))) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hexp_ratio : Real.exp (-3) / Real.exp (-2) = Real.exp (-1) := by
      rw [← Real.exp_sub]; norm_num
    exact (mul_div_mul_right _ _ (pow_ne_zero 2 hk_pos.ne') |>.trans hexp_ratio).symm
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦
        ((sudokuSquareCount k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) ^ 2) ^ 2)) /
          ((LatinSquare.count (k ^ 2) : ℝ) ^ ((1 : ℝ) / ((k : ℝ) ^ 2) ^ 2)))
      Filter.atTop (𝓝 (Real.exp (-1))) :=
    hdiv.symm.tendsto_nhds hg
  refine hlim.congr fun k ↦ ?_
  exact (Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) _).symm

/-- **Corollary 1**: the fraction of order-`n` Latin squares (`n = k²`) that are Sudoku squares is
`(1 / e + o(1)) ^ (n²)` as `k → ∞`. -/
theorem sudokuSquareCount_div_latinSquareCount_eq_exp_neg_one_add :
    ∃ φ : ℕ → ℝ, Filter.Tendsto φ Filter.atTop (𝓝 0) ∧
      ∀ᶠ k in Filter.atTop,
        (sudokuSquareCount k : ℝ) / (LatinSquare.count (k ^ 2) : ℝ) =
          (Real.exp (-1) + φ k) ^ ((k ^ 2) ^ 2) := by
  let φ : ℕ → ℝ := fun k ↦
    ((sudokuSquareCount k : ℝ) / (LatinSquare.count (k ^ 2) : ℝ)) ^
      ((1 : ℝ) / ((k : ℝ) ^ 2) ^ 2) - Real.exp (-1)
  refine ⟨φ, ?_, ?_⟩
  · simpa [φ] using tendsto_sudokuSquareCount_div_latinSquareCount_rpow.sub_const (Real.exp (-1))
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hnonneg : 0 ≤ (sudokuSquareCount k : ℝ) / (LatinSquare.count (k ^ 2) : ℝ) := by positivity
    dsimp only [φ]
    rw [add_sub_cancel, ← Real.rpow_natCast _ ((k ^ 2) ^ 2), ← Real.rpow_mul hnonneg,
      Nat.cast_pow, Nat.cast_pow,
      one_div_mul_cancel (pow_ne_zero 2 (pow_ne_zero 2 hk_pos.ne')), Real.rpow_one]

end AsymptoticBounds

end Papers.arxiv_1704_08136
