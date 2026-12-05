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

public import Papers.arxiv_1710_10875.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues

/-!
# Local Densities and Uniform Tail Bounds for `B_a(n) - β_a(n)`

This module formalizes Corollary 2.2 and the repaired density assertion of Proposition 2.1(c) from
Section 2 (`\label{order}`) of Shekatkar and Wong, *Shifts of the prime divisor function of Alladi
and Erdős* (`arXiv:1710.10875v1`), under standard Lean axioms.

## Source correspondence

* Section 2, Corollary 2.2 (`AlladiErdos.tex`, lines 152–168):
  `card_shiftedSumPrimeFactors_sub_eq_isBigO`, `card_shiftedSumPrimeFactors_sub_ge_le`.
* Section 2, repaired Proposition 2.1(c) (`AlladiErdos.tex`, line 137):
  `exists_pos_density_shiftedSumPrimeFactors_sub`.
-/

public section

open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction ArithmeticFunction.Moebius Asymptotics BigOperators Topology

namespace Papers.arxiv_1710_10875

/-! ### Elementary Counting and Telescoping Helpers -/

private lemma floor_div_natCast {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine le_antisymm ((Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_floor ?_))
    (Nat.le_floor ((le_div_iff₀ hd0).mpr ?_))
  · have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hx hd0.le)) hd0.le
    rw [div_mul_cancel₀ _ hd0.ne'] at h1; exact_mod_cast h1
  · have h1 : ((⌊x⌋₊ / d * d : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
    push_cast at h1; exact h1.trans (Nat.floor_le hx)

private lemma card_filter_Icc_dvd (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card = N / d := by
  rw [show N / d = (Finset.Icc 1 (N / d)).card by simp]
  symm
  refine Finset.card_bij (fun q _ ↦ d * q) (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun n hn ↦ ?_)
  · rw [mem_Icc] at hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hq.1,
      (Nat.mul_le_mul_left d hq.2).trans (Nat.mul_div_le N d)⟩, dvd_mul_right d q⟩
  · exact Nat.mul_left_cancel (by omega : 0 < d) h
  · rw [mem_filter, mem_Icc] at hn
    obtain ⟨q, rfl⟩ := hn.2
    refine ⟨q, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
      (by simpa [mul_comm] using hn.1.2)⟩, rfl⟩
    by_contra hq0; have hq : q = 0 := by omega
    subst hq; simp at hn

private lemma sum_Icc_telescoping (f : ℕ → ℝ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B + 1) :
    ∑ m ∈ Finset.Icc A B, (f (m - 1) - f m) = f (A - 1) - f B := by
  obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le' hAB
  induction d generalizing B with
  | zero =>
    have hB : B = A - 1 := by omega
    subst hB; rw [Finset.Icc_eq_empty_of_lt (by omega), sum_empty, sub_self]
  | succ d ih =>
    rcases eq_or_lt_of_le hAB with hB | hlt
    · have hB' : B = A - 1 := by omega
      subst hB'; rw [Finset.Icc_eq_empty_of_lt (by omega), sum_empty, sub_self]
    · obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
      have hins : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), ih (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]; ring

private lemma sum_Icc_inv_mul_pred_le (A B : ℕ) (hA : 2 ≤ A) :
    ∑ m ∈ Finset.Icc A B, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / ((A - 1 : ℕ) : ℝ) := by
  by_cases hAB : A ≤ B + 1
  · have heq : ∑ m ∈ Finset.Icc A B, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
        ∑ m ∈ Finset.Icc A B, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
      sum_congr rfl fun m hm ↦ by
        have hm2 : 2 ≤ m := hA.trans (mem_Icc.mp hm).1
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm1 : (m : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
          linarith
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp [hm0, hm1]; ring
    rw [heq, sum_Icc_telescoping (fun k : ℕ ↦ 1 / (k : ℝ)) (by omega) hAB]
    have hB0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty_of_lt (by omega), sum_empty]; positivity

private lemma sum_Icc_inv_sq_le_of_two_le {m M : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc m M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) := by
  refine (sum_le_sum fun k hk ↦ ?_).trans (sum_Icc_inv_mul_pred_le m M hm)
  have hk2 : 2 ≤ k := hm.trans (mem_Icc.mp hk).1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos hkpos hkm1) (by nlinarith)

private lemma sum_Icc_inv_sq_le {m M : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc m M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (m : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · by_cases hM : M = 0
    · subst hM; norm_num
    · have hsp : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp)]
      have ht := sum_Icc_inv_sq_le_of_two_le (m := 2) (M := M) (by decide)
      norm_num at ht ⊢; linarith
  · refine (sum_Icc_inv_sq_le_of_two_le hm2).trans ?_
    have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [div_le_div_iff₀ hm1 hm0, one_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith

private lemma sum_Icc_inv_mul_sqrt_le (M : ℕ) :
    ∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / ((v : ℝ) * Real.sqrt (v : ℝ)) ≤ 3 := by
  by_cases hM : M = 0
  · subst hM; norm_num
  have hsp : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext v; simp only [mem_Icc, mem_insert]; omega
  rw [hsp, sum_insert (by simp), Nat.cast_one, Real.sqrt_one, mul_one, div_one]
  have htail : ∑ v ∈ Finset.Icc 2 M, (1 : ℝ) / ((v : ℝ) * Real.sqrt (v : ℝ)) ≤
      ∑ v ∈ Finset.Icc 2 M, (2 / Real.sqrt ((v - 1 : ℕ) : ℝ) - 2 / Real.sqrt (v : ℝ)) := by
    refine sum_le_sum fun v hv ↦ ?_
    have hv2 : 2 ≤ v := (mem_Icc.mp hv).1
    set a := Real.sqrt ((v - 1 : ℕ) : ℝ)
    set b := Real.sqrt (v : ℝ)
    have ha0 : 0 < a := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < v - 1))
    have hb0 : 0 < b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < v))
    have ha2 : a ^ 2 = ((v - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hb2 : b ^ 2 = (v : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hdiff : b ^ 2 - a ^ 2 = 1 := by
      rw [hb2, ha2, Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one]; ring
    have hba : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le v 1)
    have hid : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
      have h1 : (b - a) * (b + a) = 1 := by nlinarith
      field_simp [ha0.ne', hb0.ne', (by positivity : b + a ≠ 0)]; nlinarith
    rw [hid]
    have hden : a * b * (b + a) ≤ 2 * ((v : ℝ) * b) := by
      have h1 : a * b * (b + a) ≤ b * b * (b + b) := by nlinarith
      have h2 : b * b * (b + b) = 2 * (b ^ 2 * b) := by ring
      rw [hb2] at h2; linarith
    have hlhs : (1 : ℝ) / ((v : ℝ) * b) = 2 / (2 * ((v : ℝ) * b)) := by ring
    rw [hlhs]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have htel := sum_Icc_telescoping (fun k : ℕ ↦ 2 / Real.sqrt (k : ℝ)) (by decide)
    (by omega : 2 ≤ M + 1)
  have hnonneg : 0 ≤ 2 / Real.sqrt (M : ℝ) := by positivity
  rw [show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_one, Real.sqrt_one, div_one] at htel
  linarith

/-! ### Möbius Sieve and Squarefree Coprime Densities -/

private noncomputable def sqrtPart (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, p ^ (q.factorization p / 2)

private lemma sum_moebius_divisors_eq_ite (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun (f : ArithmeticFunction ℤ) ↦ (f m : ℝ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  simpa using h

private lemma sum_moebius_sq_dvd_eq_ite {q M : ℕ} (hq1 : 1 ≤ q) (hqM : q ≤ M) :
    ∑ d ∈ Finset.Icc 1 (Nat.sqrt M), (if d ^ 2 ∣ q then (μ d : ℝ) else 0) =
      if Squarefree q then 1 else 0 := by
  set S := sqrtPart q
  have hS0 : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hSfac : ∀ p : ℕ, S.factorization p = q.factorization p / 2 := fun p ↦ by
    dsimp only [S, sqrtPart]
    rw [Nat.factorization_prod_apply fun r hr ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero]
    by_cases hp : p ∈ q.primeFactors
    · rw [Finset.sum_eq_single p (fun r hr hrp ↦ by simp [Nat.factorization_pow,
        (Nat.prime_of_mem_primeFactors hr).factorization, hrp]) (fun h ↦ (h hp).elim)]
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
    · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization q ▸ hp), Nat.zero_div]
      exact Finset.sum_eq_zero fun r hr ↦ by
        simp [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hr).factorization,
          show r ≠ p from fun h ↦ hp (h ▸ hr)]
  have hd_iff : ∀ d : ℕ, d ^ 2 ∣ q ↔ d ∣ S := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [show q ≠ 0 by omega, hS0]
    · rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) (by omega),
        ← Nat.factorization_le_iff_dvd hd0 hS0]
      refine forall_congr' fun p ↦ ?_
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hSfac p]; omega
  have hsum : ∑ d ∈ Finset.Icc 1 (Nat.sqrt M), (if d ^ 2 ∣ q then (μ d : ℝ) else 0) =
      ∑ d ∈ S.divisors, (μ d : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors, hd_iff]
      refine ⟨fun ⟨_, h⟩ ↦ ⟨h, hS0⟩, fun ⟨h, _⟩ ↦ ⟨⟨Nat.pos_of_ne_zero fun h0 ↦
        hS0 (zero_dvd_iff.mp (h0 ▸ h)), Nat.le_sqrt'.mpr ((Nat.le_of_dvd hq1
        ((hd_iff d).mpr h)).trans hqM)⟩, h⟩⟩) (fun _ _ ↦ rfl)
  rw [hsum, sum_moebius_divisors_eq_ite S]
  have hS1 : S = 1 ↔ Squarefree q := by
    rw [Nat.squarefree_iff_factorization_le_one (by omega : q ≠ 0)]
    refine ⟨fun h p ↦ ?_, fun h ↦ Nat.eq_of_factorization_eq hS0 one_ne_zero fun p ↦ ?_⟩
    · have hp0 : S.factorization p = 0 := by rw [h, Nat.factorization_one]; simp
      rw [hSfac p] at hp0; omega
    · have hle1 := h p
      rw [hSfac p, Nat.factorization_one]; simp; omega
  simp [hS1]

private lemma sum_moebius_divisors_dvd_eq_ite {s q : ℕ} (hs : 1 ≤ s) :
    ∑ e ∈ s.divisors, (if e ∣ q then (μ e : ℝ) else 0) = if s.Coprime q then 1 else 0 := by
  have hgcd : 1 ≤ Nat.gcd s q := Nat.gcd_pos_of_pos_left q hs
  have hsum : ∑ e ∈ s.divisors, (if e ∣ q then (μ e : ℝ) else 0) =
      ∑ e ∈ (Nat.gcd s q).divisors, (μ e : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext e; simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hes, _⟩, heq⟩ ↦ ⟨⟨hes, heq⟩, by omega⟩,
        fun ⟨⟨hes, heq⟩, _⟩ ↦ ⟨⟨hes, by omega⟩, heq⟩⟩) (fun _ _ ↦ rfl)
  simp [hsum, sum_moebius_divisors_eq_ite, Nat.coprime_iff_gcd_eq_one]

private noncomputable def squarefreeCoprimeDensityTerm (s d : ℕ) : ℝ :=
  ∑ e ∈ s.divisors, (μ d * μ e : ℝ) / (Nat.lcm (d ^ 2) e : ℝ)

private noncomputable def squarefreeCoprimeDensity (s : ℕ) : ℝ :=
  ∑' d : ℕ, squarefreeCoprimeDensityTerm s d

private lemma abs_moebius_mul_moebius_le_one (d e : ℕ) : |(μ d * μ e : ℝ)| ≤ 1 := by
  have hd : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have he : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
  rw [abs_mul]
  calc |(μ d : ℝ)| * |(μ e : ℝ)| ≤ 1 * 1 := mul_le_mul hd he (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma abs_squarefreeCoprimeDensityTerm_le (s d : ℕ) :
    |squarefreeCoprimeDensityTerm s d| ≤ (s.divisors.card : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [squarefreeCoprimeDensityTerm]
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ e ∈ s.divisors, |(μ d * μ e : ℝ) / (Nat.lcm (d ^ 2) e : ℝ)|
      ≤ ∑ _e ∈ s.divisors, (1 : ℝ) / (d : ℝ) ^ 2 := sum_le_sum fun e he ↦ ?_
    _ = (s.divisors.card : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have he0 : e ≠ 0 := fun h0 ↦
    (Nat.mem_divisors.mp he).2 (zero_dvd_iff.mp (h0 ▸ (Nat.mem_divisors.mp he).1))
  have hlcm : d ^ 2 ≤ Nat.lcm (d ^ 2) e :=
    Nat.le_of_dvd (Nat.lcm_pos (pow_pos hd1 2) (Nat.pos_of_ne_zero he0)) (Nat.dvd_lcm_left _ _)
  have hlcm_nn : (0 : ℝ) ≤ (Nat.lcm (d ^ 2) e : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_nonneg hlcm_nn]
  exact div_le_div₀ zero_le_one (abs_moebius_mul_moebius_le_one d e)
    (by exact_mod_cast pow_pos hd1 2) (by exact_mod_cast hlcm)

private lemma summable_squarefreeCoprimeDensityTerm (s : ℕ) :
    Summable (squarefreeCoprimeDensityTerm s) :=
  Summable.of_norm_bounded (hasSum_zeta_two.summable.mul_left _) fun d ↦ by
    simpa [Real.norm_eq_abs] using abs_squarefreeCoprimeDensityTerm_le s d

private lemma abs_card_squarefree_coprime_sub_le {s : ℕ} (hs : 1 ≤ s) {Y : ℝ} (hY : 1 ≤ Y) :
    |(((Finset.Icc 1 ⌊Y⌋₊).filter (fun q ↦ Squarefree q ∧ s.Coprime q)).card : ℝ) -
        squarefreeCoprimeDensity s * Y| ≤ 3 * (s.divisors.card : ℝ) * Real.sqrt Y := by
  set M := ⌊Y⌋₊; set R := Nat.sqrt M
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (Nat.floor_pos.mpr hY)
  have hR1 : 1 ≤ R := Nat.sqrt_pos.mpr hM1
  have hY0 : 0 ≤ Y := by linarith
  have hQ_id : (((Finset.Icc 1 M).filter (fun q ↦ Squarefree q ∧ s.Coprime q)).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ s.divisors,
        (μ d * μ e : ℝ) * ((M / Nat.lcm (d ^ 2) e : ℕ) : ℝ) := by
    have hcard : (((Finset.Icc 1 M).filter (fun q ↦ Squarefree q ∧ s.Coprime q)).card : ℝ) =
        ∑ q ∈ Finset.Icc 1 M, if Squarefree q ∧ s.Coprime q then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpt : ∀ q ∈ Finset.Icc 1 M,
        (if Squarefree q ∧ s.Coprime q then (1 : ℝ) else 0) =
          ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ s.divisors,
            (μ d * μ e : ℝ) * (if Nat.lcm (d ^ 2) e ∣ q then (1 : ℝ) else 0) := fun q hq ↦ by
      have hprod := congrArg₂ (· * ·)
        (sum_moebius_sq_dvd_eq_ite (mem_Icc.mp hq).1 (mem_Icc.mp hq).2)
        (sum_moebius_divisors_dvd_eq_ite (q := q) hs)
      have hlhs : (if Squarefree q then (1 : ℝ) else 0) * (if s.Coprime q then (1 : ℝ) else 0) =
          if Squarefree q ∧ s.Coprime q then (1 : ℝ) else 0 := by split_ifs <;> simp_all
      rw [hlhs] at hprod; rw [← hprod, Finset.sum_mul]
      refine sum_congr rfl fun d _ ↦ ?_; rw [Finset.mul_sum]
      refine sum_congr rfl fun e _ ↦ ?_
      by_cases hdq : d ^ 2 ∣ q <;> by_cases heq : e ∣ q <;> simp [Nat.lcm_dvd_iff, hdq, heq]
    rw [hcard, Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine sum_congr rfl fun d hd ↦ ?_; rw [Finset.sum_comm]
    refine sum_congr rfl fun e he ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one,
      card_filter_Icc_dvd M (Nat.lcm (d ^ 2) e) (Nat.lcm_pos (pow_pos (mem_Icc.mp hd).1 2)
        (Nat.pos_of_mem_divisors he))]
  set S_trunc : ℝ := ∑ d ∈ Finset.Icc 1 R, squarefreeCoprimeDensityTerm s d * Y
  have htrunc_err : |(((Finset.Icc 1 M).filter (fun q ↦ Squarefree q ∧ s.Coprime q)).card : ℝ) -
      S_trunc| ≤ (s.divisors.card : ℝ) * Real.sqrt Y := by
    rw [hQ_id]
    have hS_eq : S_trunc = ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ s.divisors,
        (μ d * μ e : ℝ) * (Y / (Nat.lcm (d ^ 2) e : ℝ)) :=
      sum_congr rfl fun d _ ↦ by
        dsimp only [squarefreeCoprimeDensityTerm]; rw [Finset.sum_mul]
        exact sum_congr rfl fun e _ ↦ by ring
    rw [hS_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 R, |∑ e ∈ s.divisors, (μ d * μ e : ℝ) *
            ((M / Nat.lcm (d ^ 2) e : ℕ) : ℝ) -
          ∑ e ∈ s.divisors, (μ d * μ e : ℝ) * (Y / (Nat.lcm (d ^ 2) e : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 R, (s.divisors.card : ℝ) := sum_le_sum fun d hd ↦ ?_
      _ = (R : ℝ) * (s.divisors.card : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (s.divisors.card : ℝ) * Real.sqrt Y := by
          rw [mul_comm]; gcongr
          exact Real.le_sqrt_of_sq_le
            ((by exact_mod_cast Nat.sqrt_le' M : (R : ℝ) ^ 2 ≤ (M : ℝ)).trans (Nat.floor_le hY0))
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e ∈ s.divisors, |(μ d * μ e : ℝ) * ((M / Nat.lcm (d ^ 2) e : ℕ) : ℝ) -
          (μ d * μ e : ℝ) * (Y / (Nat.lcm (d ^ 2) e : ℝ))|
        ≤ ∑ _e ∈ s.divisors, (1 : ℝ) := sum_le_sum fun e he ↦ ?_
      _ = (s.divisors.card : ℝ) := by simp
    have hlcm1 : 1 ≤ Nat.lcm (d ^ 2) e :=
      Nat.lcm_pos (pow_pos (mem_Icc.mp hd).1 2) (Nat.pos_of_mem_divisors he)
    have hfl : (⌊Y / (Nat.lcm (d ^ 2) e : ℝ)⌋₊ : ℝ) = ((M / Nat.lcm (d ^ 2) e : ℕ) : ℝ) := by
      exact_mod_cast floor_div_natCast hY0 hlcm1
    have hdiff : |((M / Nat.lcm (d ^ 2) e : ℕ) : ℝ) - Y / (Nat.lcm (d ^ 2) e : ℝ)| ≤ 1 := by
      rw [← hfl]
      have hlo := Nat.sub_one_lt_floor (Y / (Nat.lcm (d ^ 2) e : ℝ))
      have hhi := Nat.floor_le (div_nonneg hY0 (Nat.cast_nonneg (Nat.lcm (d ^ 2) e)))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmu := abs_moebius_mul_moebius_le_one d e
    rw [← mul_sub, abs_mul]
    calc |(μ d * μ e : ℝ)| *
          |((M / Nat.lcm (d ^ 2) e : ℕ) : ℝ) - Y / (Nat.lcm (d ^ 2) e : ℝ)|
        ≤ 1 * 1 := mul_le_mul hmu hdiff (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have htail_err : |S_trunc - squarefreeCoprimeDensity s * Y| ≤
      2 * (s.divisors.card : ℝ) * Real.sqrt Y := by
    have hts := (summable_squarefreeCoprimeDensityTerm s).sum_add_tsum_nat_add (R + 1)
    have hrange : ∑ d ∈ Finset.range (R + 1), squarefreeCoprimeDensityTerm s d =
        ∑ d ∈ Finset.Icc 1 R, squarefreeCoprimeDensityTerm s d := by
      have h0 : Finset.range (R + 1) = insert 0 (Finset.Icc 1 R) := by
        ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp)]; simp [squarefreeCoprimeDensityTerm]
    rw [hrange] at hts
    rw [show S_trunc - squarefreeCoprimeDensity s * Y =
        -Y * ∑' k : ℕ, squarefreeCoprimeDensityTerm s (k + (R + 1)) by
      dsimp only [S_trunc, squarefreeCoprimeDensity]; rw [← hts, ← Finset.sum_mul]; ring,
      abs_mul, abs_neg, abs_of_nonneg hY0]
    have hts_sum : Summable (fun k : ℕ ↦ squarefreeCoprimeDensityTerm s (k + (R + 1))) :=
      (summable_nat_add_iff (R + 1)).mpr (summable_squarefreeCoprimeDensityTerm s)
    have hinv_sum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (R + 1) : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff (R + 1)).mpr hasSum_zeta_two.summable
    have htail_1 : ∑' k : ℕ, (1 : ℝ) / ((k + (R + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / (R : ℝ) := by
      refine le_of_tendsto hinv_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun K ↦ ?_)
      have heq : ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + (R + 1) : ℕ) : ℝ) ^ 2 =
          ∑ d ∈ Finset.Icc (R + 1) (R + K), (1 : ℝ) / (d : ℝ) ^ 2 :=
        Finset.sum_bij (fun k _ ↦ k + (R + 1)) (fun k hk ↦ mem_Icc.mpr ⟨by omega, by
          rw [mem_range] at hk; omega⟩) (fun _ _ _ _ h ↦ by omega)
          (fun d hd ↦ ⟨d - (R + 1), mem_range.mpr (by rw [mem_Icc] at hd; omega),
            by rw [mem_Icc] at hd; omega⟩) (fun _ _ ↦ rfl)
      rw [heq]
      simpa [Nat.add_sub_cancel] using
        sum_Icc_inv_sq_le_of_two_le (m := R + 1) (M := R + K) (by omega)
    have hts_abs : |∑' k : ℕ, squarefreeCoprimeDensityTerm s (k + (R + 1))| ≤
        (s.divisors.card : ℝ) * (1 / (R : ℝ)) := by
      calc |∑' k : ℕ, squarefreeCoprimeDensityTerm s (k + (R + 1))|
          ≤ ∑' k : ℕ, |squarefreeCoprimeDensityTerm s (k + (R + 1))| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hts_sum.norm
        _ ≤ ∑' k : ℕ, (s.divisors.card : ℝ) * ((1 : ℝ) / ((k + (R + 1) : ℕ) : ℝ) ^ 2) :=
            hts_sum.abs.tsum_le_tsum (fun k ↦ abs_squarefreeCoprimeDensityTerm_le s _)
              (hinv_sum.mul_left _)
        _ = (s.divisors.card : ℝ) * ∑' k : ℕ, (1 : ℝ) / ((k + (R + 1) : ℕ) : ℝ) ^ 2 :=
            tsum_mul_left
        _ ≤ (s.divisors.card : ℝ) * (1 / (R : ℝ)) := by gcongr
    have hR_lb : Real.sqrt Y ≤ 2 * (R : ℝ) := by
      have hYR : Y < ((R : ℝ) + 1) ^ 2 := by
        have hMlt : M + 1 ≤ (R + 1) ^ 2 := Nat.lt_succ_sqrt' M
        have hMltR : ((M + 1 : ℕ) : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hMlt
        push_cast at hMltR; linarith [Nat.lt_floor_add_one Y]
      have hsqlt : Real.sqrt Y < (R : ℝ) + 1 :=
        (Real.sqrt_lt' (by positivity)).mpr hYR
      have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    have hinv_R : 1 / (R : ℝ) ≤ 2 / Real.sqrt Y := by
      rw [div_le_div_iff₀ hRpos (Real.sqrt_pos.mpr (by linarith))]; linarith
    calc Y * |∑' k : ℕ, squarefreeCoprimeDensityTerm s (k + (R + 1))|
        ≤ Y * ((s.divisors.card : ℝ) * (1 / (R : ℝ))) := by gcongr
      _ ≤ Y * ((s.divisors.card : ℝ) * (2 / Real.sqrt Y)) := by gcongr
      _ = 2 * (s.divisors.card : ℝ) * Real.sqrt Y := by
          have hsq0 : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
          calc Y * ((s.divisors.card : ℝ) * (2 / Real.sqrt Y))
              = 2 * (s.divisors.card : ℝ) * (Real.sqrt Y * Real.sqrt Y / Real.sqrt Y) := by
                rw [Real.mul_self_sqrt hY0]; ring
            _ = 2 * (s.divisors.card : ℝ) * Real.sqrt Y := by rw [mul_div_cancel_right₀ _ hsq0]
  have htri := abs_sub_le
    (((Finset.Icc 1 M).filter (fun q ↦ Squarefree q ∧ s.Coprime q)).card : ℝ)
    S_trunc (squarefreeCoprimeDensity s * Y)
  linarith

private lemma card_squarefree_coprime_prog_lower {s K : ℕ} (hs : 1 ≤ s) (hK : 1 ≤ K) :
    (3 / 4 : ℝ) * (K : ℝ) - Real.sqrt ((36 * s * K + 1 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (36 * s * K + 1)).filter
        (fun q ↦ Squarefree q ∧ s.Coprime q)).card : ℝ) := by
  set B := 36 * s * K + 1; set R := Nat.sqrt B
  set bad := (Finset.Icc 1 K).filter (fun k ↦ ¬ Squarefree (36 * s * k + 1))
  set primes := (Finset.Icc 5 R).filter (fun p ↦ p.Prime ∧ ¬ p ∣ s)
  have hbad_sub : bad ⊆ primes.biUnion
      (fun p ↦ (Finset.Icc 1 K).filter (fun k ↦ p ^ 2 ∣ 36 * s * k + 1)) := by
    intro k hk; rw [mem_filter, mem_Icc] at hk
    have hnot := hk.2; rw [Nat.squarefree_iff_prime_squarefree] at hnot; push Not at hnot
    obtain ⟨p, hp, hp2⟩ := hnot; rw [← sq] at hp2
    have hpdvd : p ∣ 36 * s * k + 1 := dvd_trans (dvd_pow_self p (by decide)) hp2
    have hp2ne : p ≠ 2 := by
      rintro rfl; have := (Nat.dvd_add_right ⟨18 * s * k, by ring⟩).mp hpdvd; omega
    have hp3ne : p ≠ 3 := by
      rintro rfl; have := (Nat.dvd_add_right ⟨12 * s * k, by ring⟩).mp hpdvd; omega
    have hp4ne : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    have hps : ¬ p ∣ s := fun hd ↦ hp.not_dvd_one ((Nat.dvd_add_right
      (hd.mul_left 36 |>.mul_right k)).mp hpdvd)
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hkK : k ≤ K := hk.1.2
    have hpR : p ≤ R := Nat.le_sqrt'.mpr ((Nat.le_of_dvd (Nat.succ_pos _) hp2).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left (36 * s) hkK) 1))
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp5, hpR⟩, hp, hps⟩,
      mem_filter.mpr ⟨mem_Icc.mpr hk.1, hp2⟩⟩
  have hbad_card : ∀ p ∈ primes,
      ((Finset.Icc 1 K).filter (fun k ↦ p ^ 2 ∣ 36 * s * k + 1)).card ≤ K / p ^ 2 + 1 := by
    intro p hp; rw [mem_filter] at hp
    have hpr := hp.2.1; have hp_pos : 0 < p ^ 2 := pow_pos hpr.pos 2
    have hcop_p36s : p.Coprime (36 * s) := hpr.coprime_iff_not_dvd.mpr fun hd ↦ by
      have hd' : p ∣ 2 ^ 2 * 3 ^ 2 * s := by rwa [show 2 ^ 2 * 3 ^ 2 * s = 36 * s by ring]
      rcases hpr.dvd_mul.mp hd' with h1 | h2
      · rcases hpr.dvd_mul.mp h1 with h2d | h3d
        · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h2d)
          have := (mem_Icc.mp hp.1).1; omega
        · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp (hpr.dvd_of_dvd_pow h3d)
          have := (mem_Icc.mp hp.1).1; omega
      · exact hp.2.2 h2
    have hcop : (p ^ 2).Coprime (36 * s) := hcop_p36s.pow_left 2
    rw [← Finset.card_range (K / p ^ 2 + 1)]
    refine Finset.card_le_card_of_injOn (fun k ↦ (k - 1) / p ^ 2) ?_ ?_
    · intro k hk; rw [mem_coe, mem_filter, mem_Icc] at hk
      exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right ((Nat.sub_le k 1).trans hk.1.2))))
    · intro k₁ hk₁ k₂ hk₂ heq; rw [mem_coe, mem_filter, mem_Icc] at hk₁ hk₂
      wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
      · exact (this hk₂ hk₁ heq.symm (le_of_not_ge hle)).symm
      have hdvd_diff : p ^ 2 ∣ 36 * s * (k₂ - k₁) :=
        (Nat.dvd_add_right hk₁.2).mp (by rw [show 36 * s * k₁ + 1 + 36 * s * (k₂ - k₁) =
          36 * s * k₂ + 1 by zify [hle]; ring]; exact hk₂.2)
      have hdvd_k : p ^ 2 ∣ k₂ - k₁ := hcop.dvd_of_dvd_mul_left hdvd_diff
      set q := (k₁ - 1) / p ^ 2
      have hlo : q * p ^ 2 ≤ k₁ - 1 := by
        simpa [mul_comm] using Nat.div_mul_le_self (k₁ - 1) (p ^ 2)
      have hhi : k₂ - 1 < (q + 1) * p ^ 2 := by
        dsimp only at heq
        have hdm := Nat.div_add_mod (k₂ - 1) (p ^ 2)
        have hml := Nat.mod_lt (k₂ - 1) hp_pos
        rw [← heq, mul_comm] at hdm
        change q * p ^ 2 + (k₂ - 1) % p ^ 2 = k₂ - 1 at hdm
        nlinarith
      have hlt_diff : k₂ - k₁ < p ^ 2 := by
        have hk1_1 := hk₁.1.1
        have hk2_1 : 1 ≤ k₂ := by omega
        zify [hle, hk1_1, hk2_1] at hlo hhi ⊢
        linarith
      have hzero : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_k hlt_diff
      omega
  have hbad_le_R : (bad.card : ℝ) ≤ (1 / 4 : ℝ) * (K : ℝ) + Real.sqrt (B : ℝ) := by
    have hnat : bad.card ≤ ∑ p ∈ primes, (K / p ^ 2 + 1) :=
      (Finset.card_le_card hbad_sub).trans (Finset.card_biUnion_le.trans (sum_le_sum hbad_card))
    have hreal : (bad.card : ℝ) ≤ ∑ p ∈ primes, ((K : ℝ) / (p : ℝ) ^ 2 + 1) := by
      refine (by exact_mod_cast hnat : (bad.card : ℝ) ≤
        ∑ p ∈ primes, ((K / p ^ 2 + 1 : ℕ) : ℝ)).trans (sum_le_sum fun p hp ↦ ?_)
      push_cast
      have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast pow_pos (mem_filter.mp hp).2.1.pos 2
      gcongr; rw [le_div_iff₀ hp0]; exact_mod_cast Nat.div_mul_le_self K (p ^ 2)
    have hsub : primes ⊆ Finset.Icc 5 R := Finset.filter_subset _ _
    have hpc : (primes.card : ℝ) ≤ (R : ℝ) := by
      have : primes.card ≤ (Finset.Icc 5 R).card := Finset.card_le_card hsub
      have hcc : (Finset.Icc 5 R).card ≤ R := by rw [Nat.card_Icc]; omega
      exact_mod_cast this.trans hcc
    have hsum_sub : ∑ p ∈ primes, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ Finset.Icc 5 R, (1 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    calc (bad.card : ℝ) ≤ ∑ p ∈ primes, ((K : ℝ) / (p : ℝ) ^ 2 + 1) := hreal
      _ = (K : ℝ) * (∑ p ∈ primes, (1 : ℝ) / (p : ℝ) ^ 2) + (primes.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; simp [div_eq_mul_inv]
      _ ≤ (K : ℝ) * (∑ p ∈ Finset.Icc 5 R, (1 : ℝ) / (p : ℝ) ^ 2) + (R : ℝ) := by gcongr
      _ ≤ (K : ℝ) * (1 / 4 : ℝ) + Real.sqrt (B : ℝ) := by
          gcongr
          · simpa using sum_Icc_inv_sq_le_of_two_le (m := 5) (M := R) (by decide)
          · exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' B)
      _ = (1 / 4 : ℝ) * (K : ℝ) + Real.sqrt (B : ℝ) := by ring
  have hgood_inj : ((Finset.Icc 1 K) \ bad).card ≤
      ((Finset.Icc 1 B).filter (fun q ↦ Squarefree q ∧ s.Coprime q)).card := by
    refine Finset.card_le_card_of_injOn (fun k ↦ 36 * s * k + 1) ?_ ?_
    · intro k hk; rw [mem_coe, Finset.mem_sdiff, mem_filter, mem_Icc] at hk
      have hsf : Squarefree (36 * s * k + 1) := by by_contra h; exact hk.2 ⟨hk.1, h⟩
      have hcop : s.Coprime (36 * s * k + 1) := Nat.coprime_of_dvd fun p hp hps hpd ↦
        hp.not_dvd_one ((Nat.dvd_add_right (hps.mul_left 36 |>.mul_right k)).mp hpd)
      have hleB : 36 * s * k + 1 ≤ B :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (36 * s) hk.1.2) 1
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _, hleB⟩, hsf, hcop⟩)
    · intro k₁ _ k₂ _ heq; dsimp only at heq
      exact Nat.mul_left_cancel (by omega : 0 < 36 * s) (Nat.add_right_cancel heq)
  have hsdiff : (((Finset.Icc 1 K) \ bad).card : ℝ) = (K : ℝ) - (bad.card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : bad ⊆ Finset.Icc 1 K)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2 : (((Finset.Icc 1 K) \ bad).card : ℝ) + (bad.card : ℝ) = (K : ℝ) := by
      exact_mod_cast h1
    linarith
  have hgood_r : (((Finset.Icc 1 K) \ bad).card : ℝ) ≤
      (((Finset.Icc 1 B).filter (fun q ↦ Squarefree q ∧ s.Coprime q)).card : ℝ) := by
    exact_mod_cast hgood_inj
  linarith

private lemma squarefreeCoprimeDensity_pos {s : ℕ} (hs : 1 ≤ s) :
    0 < squarefreeCoprimeDensity s := by
  set D : ℕ := 3 * s.divisors.card + 1
  set K : ℕ := 16 * D ^ 2 * (36 * s + 1)
  set B : ℕ := 36 * s * K + 1
  have hD1 : 1 ≤ D := by omega
  have hK1 : 1 ≤ K := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hD1 2)) (by omega)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr (by omega)
  have herr := abs_card_squarefree_coprime_sub_le hs hB1
  rw [Nat.floor_natCast] at herr
  have hlow := card_squarefree_coprime_prog_lower hs hK1
  have hsq_le : (D : ℝ) * Real.sqrt (B : ℝ) ≤ (K : ℝ) / 4 := by
    have hBK : B ≤ (36 * s + 1) * K := by dsimp only [B]; nlinarith
    have hsq_r : (D : ℝ) ^ 2 * (B : ℝ) ≤ ((K : ℝ) / 4) ^ 2 := by
      have h1 : (D : ℝ) ^ 2 * (B : ℝ) ≤ (D : ℝ) ^ 2 * (((36 * s + 1 : ℕ) : ℝ) * (K : ℝ)) := by
        gcongr; exact_mod_cast hBK
      have h2 : (D : ℝ) ^ 2 * (((36 * s + 1 : ℕ) : ℝ) * (K : ℝ)) = ((K : ℝ) / 4) ^ 2 := by
        dsimp only [K]; push_cast; ring
      linarith
    exact Real.le_sqrt_of_sq_le (by
      calc ((D : ℝ) * Real.sqrt (B : ℝ)) ^ 2
            = (D : ℝ) ^ 2 * (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) := by ring
        _ = (D : ℝ) ^ 2 * (B : ℝ) := by rw [Real.mul_self_sqrt (by linarith)]
        _ ≤ ((K : ℝ) / 4) ^ 2 := hsq_r) |>.trans_eq (Real.sqrt_sq (by positivity))
  have hprod_pos : 0 < squarefreeCoprimeDensity s * (B : ℝ) := by
    have hD_eq : (D : ℝ) = 3 * (s.divisors.card : ℝ) + 1 := by dsimp only [D]; push_cast; ring
    have hD_sqrt : (3 * (s.divisors.card : ℝ) + 1) * Real.sqrt (B : ℝ) ≤ (K : ℝ) / 4 := by
      rw [← hD_eq]; exact hsq_le
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have herr2 := (abs_le.mp herr).2
    have hlow' : (3 / 4 : ℝ) * (K : ℝ) - Real.sqrt (B : ℝ) ≤
        (((Finset.Icc 1 B).filter (fun q ↦ Squarefree q ∧ s.Coprime q)).card : ℝ) := hlow
    linarith
  exact pos_of_mul_pos_left hprod_pos (by positivity)

/-! ### Corollary 2.2 and Repaired Proposition 2.1(c) -/

/-- **Corollary 2.2, Part 1** (`AlladiErdos.tex:158-162`): for every shift `a : ℤ` and `N : ℕ`,
there exists a local density `d_N ≥ 0` (with `d_N > 0` whenever `N ≠ 1`) such that
`#{n ≤ x : B_a(n) - β_a(n) = N} = d_N * x + O(x^(1/2) log x)` as `x → ∞`. -/
theorem card_shiftedSumPrimeFactors_sub_eq_isBigO (a : ℤ) (N : ℕ) :
    ∃ d_N : ℝ, 0 ≤ d_N ∧ (N ≠ 1 → 0 < d_N) ∧
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
          shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n = (N : ℤ))).card : ℝ) -
        d_N * x) =O[Filter.atTop] (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.log x) := by
  set S_N := ArithmeticFunction.squarefullDiffFinset N
  set d_N : ℝ := ∑ s ∈ S_N, squarefreeCoprimeDensity s / (s : ℝ)
  have hpos_s : ∀ s ∈ S_N, 0 < squarefreeCoprimeDensity s := fun s hs ↦
    squarefreeCoprimeDensity_pos (ArithmeticFunction.mem_squarefullDiffFinset.mp hs).1.one_le
  have hd_nn : 0 ≤ d_N := Finset.sum_nonneg fun s hs ↦
    div_nonneg (hpos_s s hs).le (Nat.cast_nonneg s)
  have hd_pos : N ≠ 1 → 0 < d_N := fun hN1 ↦ by
    obtain ⟨s₀, hs₀, hdiff⟩ := ArithmeticFunction.exists_isSquarefull_sumPrimeFactors_sub_eq hN1
    have hs₀_mem : s₀ ∈ S_N := ArithmeticFunction.mem_squarefullDiffFinset.mpr ⟨hs₀, hdiff⟩
    have hle := Finset.single_le_sum (f := fun s ↦ squarefreeCoprimeDensity s / (s : ℝ))
      (fun s hs ↦ div_nonneg (hpos_s s hs).le (Nat.cast_nonneg s)) hs₀_mem
    have hs₀pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs₀.one_le
    linarith [div_pos (hpos_s s₀ hs₀_mem) hs₀pos]
  refine ⟨d_N, hd_nn, hd_pos, Asymptotics.isBigO_iff.mpr
    ⟨∑ s ∈ S_N, (3 * (s.divisors.card : ℝ) + squarefreeCoprimeDensity s), ?_⟩⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have h1log : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hcard_eq : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n = (N : ℤ))).card : ℝ) =
      ∑ s ∈ S_N, (((Finset.Icc 1 (⌊x⌋₊ / s)).filter
        (fun q ↦ Squarefree q ∧ s.Coprime q)).card : ℝ) := by
    have hnat : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
          shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n = (N : ℤ))).card =
        ∑ s ∈ S_N, ((Finset.Icc 1 (⌊x⌋₊ / s)).filter
          (fun q ↦ Squarefree q ∧ s.Coprime q)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Nat.squarefullPart)
        (s := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
          shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n = (N : ℤ)))
        (t := S_N) fun n hn ↦ by
          rw [Finset.mem_coe, mem_filter, mem_Icc] at hn
          rw [Finset.mem_coe, ArithmeticFunction.mem_squarefullDiffFinset]
          have hsub := hn.2
          rw [shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors,
            ← Int.ofNat_sub (sumDistinctPrimeFactors_le_sumPrimeFactors n)] at hsub
          have hNnat : sumPrimeFactors n - sumDistinctPrimeFactors n = N := by exact_mod_cast hsub
          rw [ArithmeticFunction.sumPrimeFactors_sub_sumDistinctPrimeFactors_eq_squarefullPart]
            at hNnat
          exact ⟨Nat.isSquarefull_squarefullPart hn.1.1, hNnat⟩
      rw [hfib]; refine sum_congr rfl fun s hs ↦ ?_
      have hs_sf := (ArithmeticFunction.mem_squarefullDiffFinset.mp hs).1
      have hNdiff := (ArithmeticFunction.mem_squarefullDiffFinset.mp hs).2
      refine Finset.card_bij (fun n _ ↦ n.squarefreeCofactor) (fun n hn ↦ ?_)
        (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) (fun q hq ↦ ?_)
      · rw [mem_filter, mem_filter, mem_Icc] at hn
        have hn1 := hn.1.1.1
        have hmul : s * n.squarefreeCofactor = n :=
          hn.2 ▸ Nat.squarefullPart_mul_squarefreeCofactor n
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero
          (Nat.squarefree_squarefreeCofactor hn1).ne_zero,
          (Nat.le_div_iff_mul_le hs_sf.one_le).mpr
            (by rw [mul_comm, hmul]; exact hn.1.1.2)⟩,
          Nat.squarefree_squarefreeCofactor hn1,
          hn.2 ▸ Nat.coprime_squarefullPart_squarefreeCofactor hn1⟩
      · rw [mem_filter] at hn₁ hn₂
        rw [← Nat.squarefullPart_mul_squarefreeCofactor n₁,
          ← Nat.squarefullPart_mul_squarefreeCofactor n₂, hn₁.2, hn₂.2, heq]
      · rw [mem_filter, mem_Icc] at hq
        refine ⟨s * q, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hs_sf.one_le hq.1.1,
          (Nat.mul_le_mul_left s hq.1.2).trans (Nat.mul_div_le _ _)⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors,
            ← Int.ofNat_sub (sumDistinctPrimeFactors_le_sumPrimeFactors _),
            ArithmeticFunction.sumPrimeFactors_sub_sumDistinctPrimeFactors_mul_of_coprime hq.2.2,
            hNdiff, (ArithmeticFunction.sumPrimeFactors_sub_sumDistinctPrimeFactors_eq_zero_iff
              hq.1.1).mpr hq.2.1, add_zero]
        · exact (Nat.eq_squarefullPart_and_squarefreeCofactor_of_mul_eq hs_sf
            hq.2.1 hq.2.2 rfl).1.symm
        · exact (Nat.eq_squarefullPart_and_squarefreeCofactor_of_mul_eq hs_sf
            hq.2.1 hq.2.2 rfl).2.symm
    exact_mod_cast hnat
  have hd_eq : d_N * x = ∑ s ∈ S_N, squarefreeCoprimeDensity s * (x / (s : ℝ)) := by
    dsimp only [d_N]; rw [Finset.sum_mul]; refine sum_congr rfl fun s hs ↦ ?_
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (ArithmeticFunction.mem_squarefullDiffFinset.mp hs).1.ne_zero
    field_simp [hs0]
  rw [hcard_eq, hd_eq, ← Finset.sum_sub_distrib, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0 _) (by linarith))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine sum_le_sum fun s hs ↦ ?_
  have hs1 := (ArithmeticFunction.mem_squarefullDiffFinset.mp hs).1.one_le
  have hs1r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hcs_nn : 0 ≤ squarefreeCoprimeDensity s := (hpos_s s hs).le
  rw [← floor_div_natCast hx0 hs1]
  have hterm : |(((Finset.Icc 1 ⌊x / (s : ℝ)⌋₊).filter
        (fun q ↦ Squarefree q ∧ s.Coprime q)).card : ℝ) -
      squarefreeCoprimeDensity s * (x / (s : ℝ))| ≤
      (3 * (s.divisors.card : ℝ) + squarefreeCoprimeDensity s) * Real.sqrt x := by
    by_cases hxs : 1 ≤ x / (s : ℝ)
    · have herr := abs_card_squarefree_coprime_sub_le hs1 hxs
      have hsq := Real.sqrt_le_sqrt (div_le_self hx0 hs1r)
      have hnn : 0 ≤ squarefreeCoprimeDensity s * Real.sqrt x :=
        mul_nonneg hcs_nn (Real.sqrt_nonneg x)
      calc _ ≤ 3 * (s.divisors.card : ℝ) * Real.sqrt (x / (s : ℝ)) := herr
        _ ≤ 3 * (s.divisors.card : ℝ) * Real.sqrt x := by gcongr
        _ ≤ (3 * (s.divisors.card : ℝ) + squarefreeCoprimeDensity s) * Real.sqrt x := by
            linarith [show (3 * (s.divisors.card : ℝ) + squarefreeCoprimeDensity s) *
              Real.sqrt x = 3 * (s.divisors.card : ℝ) * Real.sqrt x +
              squarefreeCoprimeDensity s * Real.sqrt x by ring]
    · push Not at hxs
      rw [Nat.floor_eq_zero.mpr hxs, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1),
        Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg hcs_nn (div_nonneg hx0 hs_pos.le))]
      have h1 : x / (s : ℝ) ≤ Real.sqrt x := by
        have h2 : 1 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
        linarith
      calc squarefreeCoprimeDensity s * (x / (s : ℝ))
          ≤ squarefreeCoprimeDensity s * Real.sqrt x := mul_le_mul_of_nonneg_left h1 hcs_nn
        _ ≤ (3 * (s.divisors.card : ℝ) + squarefreeCoprimeDensity s) * Real.sqrt x := by
            have : 0 ≤ 3 * (s.divisors.card : ℝ) * Real.sqrt x := by positivity
            linarith [show (3 * (s.divisors.card : ℝ) + squarefreeCoprimeDensity s) *
              Real.sqrt x = 3 * (s.divisors.card : ℝ) * Real.sqrt x +
              squarefreeCoprimeDensity s * Real.sqrt x by ring]
  refine hterm.trans ?_; rw [← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.sqrt_nonneg x) h1log)
    (add_nonneg (by positivity) hcs_nn)

/-- **Repaired Proposition 2.1(c)** (`AlladiErdos.tex:137`): for every integer shift `a` and every
natural number `N ≠ 1`, the fibre `{n : ℕ | B_a(n) - β_a(n) = N}` has strictly positive asymptotic
natural density `d_N > 0`. -/
theorem exists_pos_density_shiftedSumPrimeFactors_sub (a : ℤ) {N : ℕ} (hN : N ≠ 1) :
    ∃ d_N : ℝ, 0 < d_N ∧
      ProbabilityTheory.HasAsymptoticDensity
        {n : ℕ | shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n = (N : ℤ)}
        d_N := by
  obtain ⟨d_N, _, hd_pos, hbigO⟩ := card_shiftedSumPrimeFactors_sub_eq_isBigO a N
  set B : Set ℕ :=
    {n : ℕ | shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n = (N : ℤ)}
  refine ⟨d_N, hd_pos hN, ProbabilityTheory.hasAsymptoticDensity_iff.mpr ?_⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hbigO.comp_tendsto tendsto_natCast_atTop_atTop)
  have hdiv_tend : Filter.Tendsto (fun K : ℕ ↦ ((K : ℝ) ^ (1 / 2 : ℝ) * Real.log (K : ℝ)) / (K : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := ((isLittleO_log_rpow_rpow_atTop (1 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hsq : (K : ℝ) = (K : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hKpos]; norm_num
    have h12 : (K : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hKpos _).ne'
    calc
      (((fun x ↦ Real.log x ^ (1 : ℝ) / x ^ (1 / 2 : ℝ)) ∘ Nat.cast) K)
        = Real.log (K : ℝ) / (K : ℝ) ^ (1 / 2 : ℝ) := by rw [Function.comp_apply, Real.rpow_one]
      _ = ((K : ℝ) ^ (1 / 2 : ℝ) * Real.log (K : ℝ)) /
            ((K : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ)) :=
          (mul_div_mul_left _ _ h12).symm
      _ = ((K : ℝ) ^ (1 / 2 : ℝ) * Real.log (K : ℝ)) / (K : ℝ) := by rw [← hsq]
  have hinv_tend : Filter.Tendsto (fun K : ℕ ↦ (1 : ℝ) / (K : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbound_tend : Filter.Tendsto (fun K : ℕ ↦
      (1 : ℝ) / (K : ℝ) + C * (((K : ℝ) ^ (1 / 2 : ℝ) * Real.log (K : ℝ)) / (K : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using hinv_tend.add (hdiv_tend.const_mul C)
  have hsub : Filter.Tendsto (fun K : ℕ ↦ ProbabilityTheory.natInitialDensity B K - d_N)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hbound_tend
    filter_upwards [hC, eventually_ge_atTop 2] with K hKC hK2
    classical
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hlogK : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
    simp only [Function.comp_apply, Nat.floor_natCast, Real.norm_eq_abs] at hKC ⊢
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hKpos.le _) hlogK)] at hKC
    rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter]
    set S_r := (Finset.range K).filter (· ∈ B)
    set S_i := (Finset.Icc 1 K).filter (fun n ↦
      shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n = (N : ℤ))
    have hsub1 : S_r ⊆ insert 0 S_i := fun n hn ↦ by
      simp only [S_r, S_i, mem_filter, mem_range, mem_insert, mem_Icc, B, Set.mem_ofPred_eq] at hn ⊢
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
    have hsub2 : S_i ⊆ insert K S_r := fun n hn ↦ by
      simp only [S_r, S_i, mem_filter, mem_range, mem_insert, mem_Icc, B, Set.mem_ofPred_eq] at hn ⊢
      rcases eq_or_lt_of_le hn.1.2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hn.2⟩
    have hcard_diff : |(S_r.card : ℝ) - (S_i.card : ℝ)| ≤ 1 := by
      have h1 : (S_r.card : ℝ) ≤ (S_i.card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub1).trans (Finset.card_insert_le _ _)
      have h2 : (S_i.card : ℝ) ≤ (S_r.card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsplit : (S_r.card : ℝ) / (K : ℝ) - d_N =
        ((S_r.card : ℝ) - (S_i.card : ℝ)) / (K : ℝ) +
          ((S_i.card : ℝ) - d_N * (K : ℝ)) / (K : ℝ) := by field_simp [hKpos.ne']; ring
    rw [hsplit]
    calc |((S_r.card : ℝ) - (S_i.card : ℝ)) / (K : ℝ) +
            ((S_i.card : ℝ) - d_N * (K : ℝ)) / (K : ℝ)|
        ≤ |((S_r.card : ℝ) - (S_i.card : ℝ)) / (K : ℝ)| +
            |((S_i.card : ℝ) - d_N * (K : ℝ)) / (K : ℝ)| := abs_add_le _ _
      _ = |(S_r.card : ℝ) - (S_i.card : ℝ)| / (K : ℝ) +
            |(S_i.card : ℝ) - d_N * (K : ℝ)| / (K : ℝ) := by
            rw [abs_div, abs_div, abs_of_pos hKpos]
      _ ≤ 1 / (K : ℝ) + C * (((K : ℝ) ^ (1 / 2 : ℝ) * Real.log (K : ℝ)) / (K : ℝ)) := by
            rw [← mul_div_assoc]
            exact add_le_add (div_le_div_of_nonneg_right hcard_diff hKpos.le)
              (div_le_div_of_nonneg_right hKC hKpos.le)
  simpa only [zero_add, sub_add_cancel] using hsub.add (tendsto_const_nhds (x := d_N))

/-- **Corollary 2.2, Part 2** (`AlladiErdos.tex:163-167`): uniformly over all shifts `a : ℤ`, all
`N ≥ 1`, and all `x ≥ 0`, `#{n ≤ x : B_a(n) - β_a(n) ≥ N} ≤ C * (x / N)`. -/
theorem card_shiftedSumPrimeFactors_sub_ge_le :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ, ∀ N : ℕ, 1 ≤ N → ∀ x : ℝ, 0 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        (N : ℤ) ≤ shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n)).card : ℝ) ≤
        C * (x / (N : ℝ)) := by
  refine ⟨9, by norm_num, fun a N hN x hx ↦ ?_⟩
  set M := ⌊x⌋₊
  set A := (Finset.Icc 1 M).filter (fun n ↦
    (N : ℤ) ≤ shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n)
  let mv : ℕ → ℕ := fun v ↦ max 1 ⌈(2 * (N : ℝ)) / (3 * ((v : ℝ) * Real.sqrt (v : ℝ)))⌉₊
  have hA_sub : A ⊆ (Finset.Icc 1 M).biUnion (fun v ↦
      (Finset.Icc (mv v) M).biUnion (fun u ↦
        (Finset.Icc 1 (M / (u ^ 2 * v ^ 3))).image (fun q ↦ u ^ 2 * v ^ 3 * q))) := by
    intro n hn; rw [mem_filter, mem_Icc] at hn
    have hn1 := hn.1.1; have hnM := hn.1.2; have hdiff := hn.2
    rw [shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors,
      ← Int.ofNat_sub (sumDistinctPrimeFactors_le_sumPrimeFactors n)] at hdiff
    have hNle : N ≤ sumPrimeFactors n - sumDistinctPrimeFactors n := by exact_mod_cast hdiff
    set s := n.squarefullPart; set q := n.squarefreeCofactor
    have hs := Nat.isSquarefull_squarefullPart hn1
    have hmul : s * q = n := Nat.squarefullPart_mul_squarefreeCofactor n
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Nat.squarefree_squarefreeCofactor hn1).ne_zero
    have hN_sq : 4 * N ^ 2 ≤ 9 * s := by
      rw [ArithmeticFunction.sumPrimeFactors_sub_sumDistinctPrimeFactors_eq_squarefullPart] at hNle
      exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hNle 2)).trans
        (ArithmeticFunction.four_mul_sq_sumPrimeFactors_sub_le_of_isSquarefull hs)
    obtain ⟨u, v, hu1, hv1, hsv⟩ := Nat.exists_sq_mul_cube_of_isSquarefull hs
    have hN_sq' : 4 * N ^ 2 ≤ 9 * (u ^ 2 * v ^ 3) := hsv ▸ hN_sq
    have hmul' : u ^ 2 * v ^ 3 * q = n := hsv ▸ hmul
    have huM : u ≤ M := by
      have : u ≤ u ^ 2 * v ^ 3 * q := by nlinarith [Nat.one_le_pow 2 u hu1, Nat.one_le_pow 3 v hv1]
      omega
    have hvM : v ≤ M := by
      have : v ≤ u ^ 2 * v ^ 3 * q :=
        (Nat.le_self_pow (by decide) v).trans ((Nat.le_mul_of_pos_left _ (pow_pos hu1 2)).trans
          (Nat.le_mul_of_pos_right _ hq1))
      omega
    have hmv_u : mv v ≤ u := by
      dsimp only [mv]; refine max_le hu1 (Nat.ceil_le.mpr ?_)
      have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
      have hden : 0 < 3 * ((v : ℝ) * Real.sqrt (v : ℝ)) := by positivity
      rw [div_le_iff₀ hden]
      have hnr : 4 * (N : ℝ) ^ 2 ≤ 9 * ((u : ℝ) ^ 2 * (v : ℝ) ^ 3) := by exact_mod_cast hN_sq'
      have hvv : ((v : ℝ) * Real.sqrt (v : ℝ)) ^ 2 = (v : ℝ) ^ 3 := by
        calc ((v : ℝ) * Real.sqrt (v : ℝ)) ^ 2
            = (v : ℝ) ^ 2 * (Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ)) := by ring
          _ = (v : ℝ) ^ 2 * (v : ℝ) := by rw [Real.mul_self_sqrt hv0.le]
          _ = (v : ℝ) ^ 3 := by ring
      rw [← hvv] at hnr
      have hsq_le : (2 * (N : ℝ)) ^ 2 ≤ ((u : ℝ) * (3 * ((v : ℝ) * Real.sqrt (v : ℝ)))) ^ 2 := by
        linarith
      nlinarith [show 0 ≤ (u : ℝ) * (3 * ((v : ℝ) * Real.sqrt (v : ℝ))) by positivity]
    have hq_le : q ≤ M / (u ^ 2 * v ^ 3) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos (pow_pos hu1 2) (pow_pos hv1 3))).mpr
        (by rw [mul_comm, hmul']; exact hnM)
    exact mem_biUnion.mpr ⟨v, mem_Icc.mpr ⟨hv1, hvM⟩, mem_biUnion.mpr
      ⟨u, mem_Icc.mpr ⟨hmv_u, huM⟩, mem_image.mpr ⟨q, mem_Icc.mpr ⟨hq1, hq_le⟩, hmul'⟩⟩⟩
  have hcard_nat : A.card ≤ ∑ v ∈ Finset.Icc 1 M, ∑ u ∈ Finset.Icc (mv v) M,
      (M / (u ^ 2 * v ^ 3)) :=
    (Finset.card_le_card hA_sub).trans (Finset.card_biUnion_le.trans (sum_le_sum fun v _ ↦
      Finset.card_biUnion_le.trans (sum_le_sum fun u _ ↦ Finset.card_image_le.trans (by simp))))
  have hcard_r : (A.card : ℝ) ≤ ∑ v ∈ Finset.Icc 1 M, ∑ u ∈ Finset.Icc (mv v) M,
      x / ((u : ℝ) ^ 2 * (v : ℝ) ^ 3) := by
    refine (by exact_mod_cast hcard_nat : (A.card : ℝ) ≤
      ∑ v ∈ Finset.Icc 1 M, ∑ u ∈ Finset.Icc (mv v) M, ((M / (u ^ 2 * v ^ 3) : ℕ) : ℝ)).trans
      (sum_le_sum fun v hv ↦ sum_le_sum fun u hu ↦ ?_)
    have hv1 := (mem_Icc.mp hv).1
    have hu1 : 1 ≤ u := (le_max_left _ _).trans (mem_Icc.mp hu).1
    have hden : 0 < (u : ℝ) ^ 2 * (v : ℝ) ^ 3 := by
      exact_mod_cast Nat.mul_pos (pow_pos hu1 2) (pow_pos hv1 3)
    rw [le_div_iff₀ hden]
    have h1 : ((M / (u ^ 2 * v ^ 3) : ℕ) : ℝ) * ((u ^ 2 * v ^ 3 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self M (u ^ 2 * v ^ 3)
    push_cast at h1; exact h1.trans (Nat.floor_le hx)
  calc (A.card : ℝ) ≤ ∑ v ∈ Finset.Icc 1 M,
        (x / (v : ℝ) ^ 3) * ∑ u ∈ Finset.Icc (mv v) M, (1 : ℝ) / (u : ℝ) ^ 2 := by
        refine hcard_r.trans_eq (sum_congr rfl fun v _ ↦ ?_)
        rw [Finset.mul_sum]; exact sum_congr rfl fun u _ ↦ by ring
    _ ≤ ∑ v ∈ Finset.Icc 1 M, (x / (v : ℝ) ^ 3) * (2 / (mv v : ℝ)) :=
        sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
          (sum_Icc_inv_sq_le (le_max_left _ _)) (by positivity)
    _ ≤ ∑ v ∈ Finset.Icc 1 M,
          (x / (v : ℝ) ^ 3) * (3 * ((v : ℝ) * Real.sqrt (v : ℝ)) / (N : ℝ)) := by
        refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hmv1 : 1 ≤ mv v := le_max_left 1 _
        have hmv0 : (0 : ℝ) < (mv v : ℝ) := by exact_mod_cast hmv1
        have hden : 0 < 3 * ((v : ℝ) * Real.sqrt (v : ℝ)) := by
          have : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (mem_Icc.mp hv).1
          positivity
        have hceil_nat : ⌈(2 * (N : ℝ)) / (3 * ((v : ℝ) * Real.sqrt (v : ℝ)))⌉₊ ≤ mv v :=
          le_max_right 1 _
        have hceil : (2 * (N : ℝ)) / (3 * ((v : ℝ) * Real.sqrt (v : ℝ))) ≤ (mv v : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hceil_nat)
        have hcross := (div_le_iff₀ hden).mp hceil
        rw [div_le_div_iff₀ hmv0 hN0]; linarith
    _ = 3 * (x / (N : ℝ)) * ∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / ((v : ℝ) * Real.sqrt (v : ℝ)) := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun v hv ↦ ?_
        have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hv).1; omega)
        have hsq : Real.sqrt (v : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr (by exact_mod_cast (mem_Icc.mp hv).1)).ne'
        have hvv : (v : ℝ) ^ 3 =
            ((v : ℝ) * Real.sqrt (v : ℝ)) * ((v : ℝ) * Real.sqrt (v : ℝ)) := by
          calc (v : ℝ) ^ 3 = (v : ℝ) ^ 2 * (v : ℝ) := by ring
            _ = (v : ℝ) ^ 2 * (Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ)) := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg v)]
            _ = ((v : ℝ) * Real.sqrt (v : ℝ)) * ((v : ℝ) * Real.sqrt (v : ℝ)) := by ring
        rw [hvv]; field_simp [hv0, hsq]
    _ ≤ 3 * (x / (N : ℝ)) * 3 :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_mul_sqrt_le M) (by positivity)
    _ = 9 * (x / (N : ℝ)) := by ring

end Papers.arxiv_1710_10875
