module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody D. Murray and R. Ryan Williams, "On the
   (Non) NP-Hardness of Computing Circuit Complexity", toc-v013a004, DOI:
   https://doi.org/10.4086/toc.2017.v013a004. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v013a004.Defs
public import Papers.toc_v013a004.LogTimeAC0Compile
public import Papers.toc_v013a004.LogTimeAC0Hardness
public import CslibFrontier.Computability.Complexity.Classes.BPP
import Papers.toc_v013a004.AC0HardnessAux
import Papers.toc_v013a004.AC0ToNC0
import Papers.toc_v013a004.DepthThreeAndAjtai
import Papers.toc_v013a004.SubstringAndEncodings
import CslibFrontier.Computability.Circuit.Boolean.AltFormula
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Complexity.Classes.BPP.WorstCaseHardness
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.MCSP.NP
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consequences of `AC0`-Hardness of `MCSP` (Section 4.2, Theorems 4.4 and 1.8)

This module proves the circuit lower bound and derandomization consequences of uniform `AC0`
`NP`-hardness of `MCSP` from Section 4.2 of Murray and Williams (2017):

* **Theorem 4.4**: If `MCSP` is `NP`-hard under `P`-uniform `AC0` reductions, then there exists
  `δ > 0` such that `E ⊄ i.o.-SIZE(2 ^ (δ n))`, and consequently `P = BPP` (via
  Impagliazzo–Wigderson).
* **Theorem 1.8**: If `MCSP` is `NP`-hard under logtime-uniform `AC0` reductions, then
  `NP ⊄ P/poly`, `E ⊄ i.o.-SIZE(2 ^ (δ n))` for some `δ > 0`, and `P = BPP`.

## Main results

* `Papers.«toc-v013a004».theorem_4_4_puniform_ac0_hardness`: Theorem 4.4.
* `Papers.«toc-v013a004».theorem_1_8_logtime_ac0_hardness`: Theorem 1.8.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP
open Turing Turing.MultiTapeTM Filter Polynomial

/-! ### Part 4: Elementary Real-Analysis Growth Bounds -/

private theorem eventually_poly_le_two_rpow_rpow (C A : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, (C : ℝ) * (n : ℝ) ^ A ≤ (2 : ℝ) ^ ((n : ℝ) ^ α) := by
  set k : ℕ := ⌈α⁻¹⌉₊ + 1
  have hk_ge : α⁻¹ ≤ (k : ℝ) := by
    have := Nat.le_ceil α⁻¹; exact this.trans (by exact_mod_cast Nat.le_succ _)
  set m : ℕ := A * k + 1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set T₀ : ℝ := max 1 ((C : ℝ) * (m.factorial : ℝ) / (Real.log 2) ^ m + 1)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine Filter.eventually_atTop.2 ⟨⌈T₀ ^ (α⁻¹)⌉₊ + 1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hT0_le_n : T₀ ^ (α⁻¹) ≤ (n : ℝ) := by
    have h1 : T₀ ^ (α⁻¹) ≤ (⌈T₀ ^ (α⁻¹)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈T₀ ^ (α⁻¹)⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈T₀ ^ (α⁻¹)⌉₊ ≤ n)
    exact h1.trans h2
  set t : ℝ := (n : ℝ) ^ α
  have ht_ge : T₀ ≤ t := by
    have hpow := Real.rpow_le_rpow (by positivity) hT0_le_n hα.le
    rw [← Real.rpow_mul hT₀_pos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one] at hpow
    exact hpow
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht_ge
  have hn_le_tk : (n : ℝ) ≤ t ^ k := by
    have h1 : (n : ℝ) = t ^ (α⁻¹) := by
      rw [← Real.rpow_mul hn_pos.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hk_ge
  have hnA_le : (n : ℝ) ^ A ≤ t ^ (A * k) := by
    calc (n : ℝ) ^ A ≤ (t ^ k) ^ A := pow_le_pow_left₀ hn_pos.le hn_le_tk A
      _ = t ^ (A * k) := by rw [← pow_mul, mul_comm]
  have hexp : (Real.log 2 * t) ^ m / (m.factorial : ℝ) ≤ (2 : ℝ) ^ t := by
    have h1 := Real.pow_div_factorial_le_exp (Real.log 2 * t) (by positivity) m
    rwa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hC_le_t : (C : ℝ) * (m.factorial : ℝ) / (Real.log 2) ^ m ≤ t := by
    have := (le_max_right 1 _).trans ht_ge; linarith
  have hCt : (C : ℝ) ≤ (Real.log 2) ^ m / (m.factorial : ℝ) * t := by
    rw [div_le_iff₀ (pow_pos hlog2 m)] at hC_le_t
    rw [div_mul_eq_mul_div, le_div_iff₀ hmfac_pos]
    linarith
  have hpow_m : (Real.log 2 * t) ^ m = (Real.log 2) ^ m * (t ^ (A * k) * t) := by
    rw [mul_pow, show m = A * k + 1 from rfl, pow_succ, pow_succ]
  calc (C : ℝ) * (n : ℝ) ^ A
      ≤ ((Real.log 2) ^ m / (m.factorial : ℝ) * t) * t ^ (A * k) :=
        mul_le_mul hCt hnA_le (by positivity) (by positivity)
    _ = (Real.log 2 * t) ^ m / (m.factorial : ℝ) := by rw [hpow_m]; ring
    _ ≤ (2 : ℝ) ^ t := hexp

private theorem eventually_two_rpow_one_third_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊ : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (ε * (n : ℝ) ^ (((3 - 1 : ℕ) : ℝ)⁻¹)) := by
  refine Filter.eventually_atTop.2 ⟨⌈(ε⁻¹) ^ 6⌉₊ + 1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hfl : ((⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊ : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ)) := Nat.floor_le (by positivity)
  refine hfl.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have h1 : (ε⁻¹) ^ 6 ≤ (n : ℝ) := by
    have ha : (ε⁻¹) ^ 6 ≤ (⌈(ε⁻¹) ^ 6⌉₊ : ℝ) := Nat.le_ceil _
    have hb : (⌈(ε⁻¹) ^ 6⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈(ε⁻¹) ^ 6⌉₊ ≤ n)
    exact ha.trans hb
  have h2 : ε⁻¹ ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    exact hpow
  have h3 : (1 : ℝ) ≤ ε * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2 hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at this
  have hsplit : (n : ℝ) ^ (((3 - 1 : ℕ) : ℝ)⁻¹) =
      (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    congr 1; norm_num
  rw [hsplit]
  have hpos3 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  nlinarith

private theorem exists_poly_le_pow_ac0 (p : Polynomial ℕ) :
    ∃ C_p N₀ : ℕ, 1 ≤ C_p ∧ 2 ≤ N₀ ∧ ∀ N, N₀ ≤ N → p.eval N + 1 ≤ N ^ C_p := by
  set S_c := ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j
  have hbound : ∃ C : ℕ, ∀ N : ℕ, 1 ≤ N → p.eval N + 1 ≤ C * N ^ p.natDegree := by
    refine ⟨(p.natDegree + 1) * (S_c + 1) + 1, fun N hN => ?_⟩
    have hp_le : p.eval N ≤ (p.natDegree + 1) * (S_c + 1) * N ^ p.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * N ^ i
          ≤ ∑ _i ∈ Finset.range (p.natDegree + 1), (S_c + 1) * N ^ p.natDegree := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hc : p.coeff i ≤ S_c + 1 :=
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans (Nat.le_succ _)
            exact Nat.mul_le_mul hc (Nat.pow_le_pow_right hN hi')
        _ = (p.natDegree + 1) * ((S_c + 1) * N ^ p.natDegree) := by simp
        _ = (p.natDegree + 1) * (S_c + 1) * N ^ p.natDegree := by ring
    have h1 : 1 ≤ N ^ p.natDegree := Nat.one_le_pow _ _ hN
    nlinarith
  obtain ⟨C, hC⟩ := hbound
  refine ⟨p.natDegree + 1, max 2 C, by omega, le_max_left _ _, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 C).trans hN
  have hNC : C ≤ N := (le_max_right 2 C).trans hN
  calc p.eval N + 1 ≤ C * N ^ p.natDegree := hC N (by omega)
    _ ≤ N * N ^ p.natDegree := Nat.mul_le_mul_right _ hNC
    _ = N ^ (p.natDegree + 1) := (pow_succ' N p.natDegree).symm

/-! ### Part 5: Theorems 4.4 and 1.8 -/

/-- Conjoining a single depth-2 CNF `F_even` into every disjunct of a depth-3 OR-AND-OR formula. -/
private theorem eval_map_append_depth_three {n : ℕ} (F_even : AltFormula n 2)
    (G : AltFormula n 3) (x : BitString n) :
    AltFormula.eval (d := 3) .or (G.map fun f => F_even ++ f) x =
      (AltFormula.eval .and F_even x && AltFormula.eval .or G x) := by
  induction G with
  | nil => simp [AltFormula.eval]
  | cons f fs ih =>
    simp only [List.map_cons, AltFormula.eval, List.any_cons, List.all_append] at ih ⊢
    cases hfe : AltFormula.eval .and F_even x
    · simp only [AltFormula.eval] at hfe
      simp only [hfe, Bool.false_and, Bool.false_or] at ih ⊢
      exact ih
    · simp only [AltFormula.eval] at hfe
      simp only [hfe, Bool.true_and] at ih ⊢
      rw [ih]

private theorem size_map_append_depth_three_le {n : ℕ} (F_even : AltFormula n 2)
    (G : AltFormula n 3) :
    AltFormula.size (d := 3) (G.map fun f => F_even ++ f) ≤
      (AltFormula.size F_even + 1) * AltFormula.size G := by
  have hstep : ∀ f : AltFormula n 2,
      AltFormula.size (F_even ++ f) ≤ AltFormula.size F_even + AltFormula.size f := by
    intro f
    simp only [AltFormula.size, List.map_append, List.sum_append]
    omega
  have hsum : ((G.map fun f => F_even ++ f).map AltFormula.size).sum ≤
      G.length * AltFormula.size F_even + (G.map AltFormula.size).sum := by
    induction G with
    | nil => simp
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hf := hstep f
      have : (fs.length + 1) * AltFormula.size F_even =
          fs.length * AltFormula.size F_even + AltFormula.size F_even := by ring
      omega
  have hlen_le : G.length ≤ (G.map AltFormula.size).sum := by
    clear hsum
    induction G with
    | nil => simp
    | cons f fs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hf1 : 1 ≤ AltFormula.size f := by
        change 1 ≤ 1 + (f.map AltFormula.size).sum
        omega
      exact (Nat.add_le_add ih hf1).trans_eq (Nat.add_comm _ _)
  change 1 + ((G.map fun f => F_even ++ f).map AltFormula.size).sum ≤
    (AltFormula.size F_even + 1) * (1 + (G.map AltFormula.size).sum)
  nlinarith only [hsum, hlen_le]

/-- Parity is preserved when inserting fixed `false` bits at coordinates in `S ⊆ Fin N`. -/
private theorem parity_embed_fixed_false {N : ℕ} (S : Finset (Fin N)) (e : Fin (N - S.card) ≃ ↥Sᶜ)
    (y : BitString (N - S.card)) :
    List.ofFn (fun i : Fin N => if hi : i ∈ S then false else y (e.symm ⟨i, by simpa using hi⟩)) ∈
      PARITY ↔ PARITY.slice (N - S.card) y = true := by
  classical
  let x : BitString N := fun i => if hi : i ∈ S then false else y (e.symm ⟨i, by simpa using hi⟩)
  have h1 : List.ofFn x ∈ PARITY ↔
      (Finset.univ.filter fun i : Fin N => x i = true).card % 2 = 1 := by
    rw [mem_PARITY_iff_foldl_bne, foldl_bne_ofFn_eq_odd_card_filter, decide_eq_true_eq]
  have h2 : PARITY.slice (N - S.card) y = true ↔
      (Finset.univ.filter fun j : Fin (N - S.card) => y j = true).card % 2 = 1 := by
    rw [Language.slice_eq_true_iff, mem_PARITY_iff_foldl_bne, foldl_bne_ofFn_eq_odd_card_filter,
      decide_eq_true_eq]
  rw [h1, h2]
  have hcard : (Finset.univ.filter fun i : Fin N => x i = true).card =
      (Finset.univ.filter fun j : Fin (N - S.card) => y j = true).card := by
    refine Finset.card_bij (fun i hi => e.symm ⟨i, by
        have hx := (Finset.mem_filter.1 hi).2
        simp only [x] at hx
        by_contra hmem
        have : i ∈ S := by simpa using hmem
        simp [this] at hx⟩) ?_ ?_ ?_
    · intro i hi
      have hx := (Finset.mem_filter.1 hi).2
      have hnot : i ∉ S := by
        intro hmem; simp [x, hmem] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [x, hnot] using hx
    · intro i₁ _ i₂ _ h
      have h1 := e.symm.injective h
      exact congrArg Subtype.val h1
    · intro j hj
      have hy := (Finset.mem_filter.1 hj).2
      have hnot : (e j).1 ∉ S := Finset.mem_compl.1 (e j).2
      refine ⟨(e j).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [x, hnot, hy]
      · simp
  rw [hcard]

/-- Algebraic upper bound proving the depth-3 `PARITY` circuit constructed in Theorem 4.4 has size
at most `⌊2 ^ (n ^ (1 / 3))⌋₊`. -/
private theorem ac0_parity_circuit_size_le
    {d C_p K M N n m₀ k₀ cSize fEvenSize gSize g0Size : ℕ} {δ : ℝ}
    (hCp : 1 ≤ C_p) (hK1 : 1 ≤ K) (hδ_def : δ = 1 / (8 * (K : ℝ))) (hδ : 0 < δ)
    (hn5 : 5 ^ 12 ≤ n) (hN_eq : N = 2 ^ (M / K)) (hN_le_2n : N ≤ 2 * n)
    (h2m0_le : 2 ^ m₀ ≤ (2 * n) ^ C_p)
    (hk0_le_floor : k₀ ≤ ⌊(2 : ℝ) ^ (δ * (M : ℝ))⌋₊ + 2)
    (hfEven_sz : fEvenSize ≤ 1 + 2 ^ m₀ * (2 ^ (2 ^ d) + 1))
    (hg0_sz : g0Size ≤ 1 + (5 * (m₀ + k₀ + 1) ^ 2) ^ (k₀ + 1) *
      (1 + 2 ^ m₀ * max (2 ^ (2 ^ d) + 1) 2))
    (hg_sz : gSize ≤ (fEvenSize + 1) * g0Size)
    (hc_sz : cSize = gSize + n)
    (hpoly1 : ((125 * 2 ^ (2 * C_p) : ℕ) : ℝ) * (n : ℝ) ^ (2 * C_p) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ (1 / 8 : ℝ)))
    (hpoly2 : ((16 * (2 ^ (2 ^ d) + 3) ^ 2 * 2 ^ (2 * C_p) : ℕ) : ℝ) *
      (n : ℝ) ^ (2 * C_p + 2) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / 8 : ℝ))) :
    cSize ≤ ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊ := by
  refine Nat.le_floor ?_
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hN_r : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hN_le_2n
  set q : ℕ := M / K
  have hk0_r : (k₀ : ℝ) + 1 ≤ 4 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hM_le : (M : ℝ) ≤ (K : ℝ) * ((q : ℝ) + 1) := by
      have hdiv : M < (M / K) * K + K := Nat.lt_div_mul_add hK1
      have hmul : K * (q + 1) = (M / K) * K + K := by dsimp only [q]; ring
      exact_mod_cast (show M ≤ K * (q + 1) by omega)
    have hδM : δ * (M : ℝ) ≤ 1 / 8 * ((q : ℝ) + 1) := by
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      have : δ * (M : ℝ) ≤ δ * ((K : ℝ) * ((q : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hM_le hδ.le
      refine this.trans_eq ?_
      rw [hδ_def]; field_simp
    have h2q : ((2 : ℝ) ^ (q : ℝ)) = (N : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hN_eq.symm
    have hfl : ((⌊(2 : ℝ) ^ (δ * (M : ℝ))⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (δ * (M : ℝ)) :=
      Nat.floor_le (by positivity)
    have hk0_cast : (k₀ : ℝ) ≤ ((⌊(2 : ℝ) ^ (δ * (M : ℝ))⌋₊ : ℕ) : ℝ) + 2 := by
      exact_mod_cast hk0_le_floor
    have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
      have hpow4 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
      have h1 := Real.rpow_le_rpow (by norm_num) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1; exact h1
    have htight : (2 : ℝ) ^ (δ * (M : ℝ)) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc (2 : ℝ) ^ (δ * (M : ℝ))
          ≤ (2 : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
            have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδM
            rw [← h2q]
            refine h.trans_eq ?_
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by norm_num)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by
            have h1 := Real.rpow_le_rpow (by positivity) hN_r (by norm_num : (0 : ℝ) ≤ 1 / 8)
            rw [Real.mul_rpow (by norm_num) hn_pos.le] at h1
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; norm_num
        _ ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h214 (by positivity)
    have hn18_ge : (3 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 64 ≤ n by omega)
      have hpow8 : (3 / 2 : ℝ) ^ (8 : ℕ) ≤ (n : ℝ) := by norm_num; linarith
      have h1 := Real.rpow_le_rpow (by positivity) hpow8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1; exact h1
    linarith
  have hm0_le : m₀ ≤ (2 * n) ^ C_p := (Nat.lt_two_pow_self.le).trans h2m0_le
  have hk0_le_n : k₀ + 1 ≤ 4 * n := by
    have h1 : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num : (1 / 8 : ℝ) ≤ 1)
    have : (k₀ + 1 : ℝ) ≤ 4 * (n : ℝ) := by linarith
    exact_mod_cast this
  have hbase_le : (5 * (m₀ + k₀ + 1) ^ 2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / 8 : ℝ)) := by
    have h1 : m₀ + k₀ + 1 ≤ 5 * (2 * n) ^ C_p := by
      have hn_le_pow : n ≤ (2 * n) ^ C_p :=
        (by omega : n ≤ 2 * n).trans (Nat.le_self_pow (by omega) (2 * n))
      omega
    have h2 : 5 * (m₀ + k₀ + 1) ^ 2 ≤ 125 * 2 ^ (2 * C_p) * n ^ (2 * C_p) := by
      calc 5 * (m₀ + k₀ + 1) ^ 2
          ≤ 5 * (5 * (2 * n) ^ C_p) ^ 2 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left h1 2)
        _ = 125 * (2 ^ C_p * n ^ C_p) ^ 2 := by rw [Nat.mul_pow]; ring
        _ = 125 * 2 ^ (2 * C_p) * n ^ (2 * C_p) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm C_p 2]; ring
    have h2r : (5 * (m₀ + k₀ + 1) ^ 2 : ℝ) ≤
        ((125 * 2 ^ (2 * C_p) : ℕ) : ℝ) * (n : ℝ) ^ (2 * C_p) := by exact_mod_cast h2
    exact h2r.trans hpoly1
  have hpref_le : (((fEvenSize + 1) *
      (1 + 2 ^ m₀ * max (2 ^ (2 ^ d) + 1) 2 + 1) + n : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ (1 / 8 : ℝ)) := by
    set S_q := 2 ^ (2 ^ d) + 1
    have hmax_le : max S_q 2 ≤ S_q + 2 := max_le (Nat.le_add_right _ _) (Nat.le_add_left 2 S_q)
    have hFe_le : fEvenSize + 1 ≤ 2 * (S_q + 2) * (2 * n) ^ C_p := by
      have h1 : 1 ≤ (2 * n) ^ C_p := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hGfac_le : 1 + 2 ^ m₀ * max S_q 2 + 1 ≤ 3 * (S_q + 2) * (2 * n) ^ C_p := by
      have h1 : 1 ≤ (2 * n) ^ C_p := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ m₀ * max S_q 2 ≤ (2 * n) ^ C_p * (S_q + 2) :=
        Nat.mul_le_mul h2m0_le hmax_le
      nlinarith
    have hprod_le : (fEvenSize + 1) * (1 + 2 ^ m₀ * max S_q 2 + 1) + n ≤
        16 * (S_q + 2) ^ 2 * 2 ^ (2 * C_p) * n ^ (2 * C_p + 2) := by
      have h1 : (fEvenSize + 1) * (1 + 2 ^ m₀ * max S_q 2 + 1) ≤
          6 * (S_q + 2) ^ 2 * (2 * n) ^ (2 * C_p) := by
        calc (fEvenSize + 1) * (1 + 2 ^ m₀ * max S_q 2 + 1)
            ≤ (2 * (S_q + 2) * (2 * n) ^ C_p) * (3 * (S_q + 2) * (2 * n) ^ C_p) :=
              Nat.mul_le_mul hFe_le hGfac_le
          _ = 6 * (S_q + 2) ^ 2 * ((2 * n) ^ C_p * (2 * n) ^ C_p) := by ring
          _ = 6 * (S_q + 2) ^ 2 * (2 * n) ^ (2 * C_p) := by rw [← pow_add, ← two_mul]
      have h2 : (2 * n) ^ (2 * C_p) = 2 ^ (2 * C_p) * n ^ (2 * C_p) := mul_pow 2 n (2 * C_p)
      have h3 : n ^ (2 * C_p) ≤ n ^ (2 * C_p + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : n ≤ n ^ (2 * C_p + 2) := Nat.le_self_pow (by omega) n
      have h5 : 1 ≤ (S_q + 2) ^ 2 * 2 ^ (2 * C_p) :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
      rw [h2] at h1; nlinarith
    have hpr_r : (((fEvenSize + 1) * (1 + 2 ^ m₀ * max (2 ^ (2 ^ d) + 1) 2 + 1) + n : ℕ) : ℝ) ≤
        ((16 * (2 ^ (2 ^ d) + 3) ^ 2 * 2 ^ (2 * C_p) : ℕ) : ℝ) * (n : ℝ) ^ (2 * C_p + 2) := by
      exact_mod_cast hprod_le
    exact hpr_r.trans hpoly2
  have hsz_nat : cSize ≤
      ((fEvenSize + 1) * (1 + 2 ^ m₀ * max (2 ^ (2 ^ d) + 1) 2 + 1) + n) *
        (5 * (m₀ + k₀ + 1) ^ 2) ^ (k₀ + 1) := by
    have hpow_pos : 1 ≤ (5 * (m₀ + k₀ + 1) ^ 2) ^ (k₀ + 1) :=
      Nat.one_le_pow _ _ (by positivity)
    have hG0_le : g0Size ≤
        (5 * (m₀ + k₀ + 1) ^ 2) ^ (k₀ + 1) * (1 + 2 ^ m₀ * max (2 ^ (2 ^ d) + 1) 2 + 1) := by
      nlinarith
    rw [hc_sz]; nlinarith
  have hsz_r : (cSize : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ (1 / 8 : ℝ)) *
        ((2 : ℝ) ^ ((n : ℝ) ^ (1 / 8 : ℝ))) ^ (k₀ + 1) := by
    have h1 : (cSize : ℝ) ≤
        (((fEvenSize + 1) * (1 + 2 ^ m₀ * max (2 ^ (2 ^ d) + 1) 2 + 1) + n : ℕ) : ℝ) *
          (5 * (m₀ + k₀ + 1) ^ 2 : ℝ) ^ (k₀ + 1) := by exact_mod_cast hsz_nat
    exact h1.trans (mul_le_mul hpref_le (pow_le_pow_left₀ (by positivity) hbase_le _)
      (by positivity) (by positivity))
  refine hsz_r.trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hexp_le : (n : ℝ) ^ (1 / 8 : ℝ) + (n : ℝ) ^ (1 / 8 : ℝ) * ((k₀ + 1 : ℕ) : ℝ) ≤
      5 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h14 : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have h18_le_14 : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
    have hk0_cast : ((k₀ + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hk0_r
    have hmul : (n : ℝ) ^ (1 / 8 : ℝ) * ((k₀ + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc (n : ℝ) ^ (1 / 8 : ℝ) * ((k₀ + 1 : ℕ) : ℝ)
          ≤ (n : ℝ) ^ (1 / 8 : ℝ) * (4 * (n : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hk0_cast (by positivity)
        _ = 4 * ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
        _ = 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [h14]
    linarith
  have h5_le : 5 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hn5r : (5 : ℝ) ^ (12 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have h5_rpow : (5 : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
      have hpow := Real.rpow_le_rpow (by positivity) hn5r (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow; exact hpow
    have hsplit : (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 / 12 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right h5_rpow (by positivity)
  exact hexp_le.trans h5_le

/-- **Theorem 4.4** (Murray and Williams, Section 4.2): If `MCSP` is `NP`-hard under `P`-uniform
`AC0` reductions, then there exists `δ > 0` such that `E ⊄ i.o.-SIZE(2 ^ (δ n))`, and consequently
`P = BPP`. -/
theorem theorem_4_4_puniform_ac0_hardness
    (hHard : PUniformAC0Hard (@NP) MCSP.encInstance MCSP) :
    (∃ δ : ℝ, 0 < δ ∧
      ¬ (E encBits ⊆ IOSize fun n => ⌊(2 : ℝ) ^ (δ * (n : ℝ))⌋₊)) ∧
    (∀ {α : Type} (enc : α ↪ List Bool), P enc = BPP enc) := by
  classical
  have hE_lower : ∃ δ : ℝ, 0 < δ ∧
      ¬ (E encBits ⊆ IOSize fun n => ⌊(2 : ℝ) ^ (δ * (n : ℝ))⌋₊) := by
    have hAC0 : PUniformAC0Reducible encBits MCSP.encInstance PARITY MCSP :=
      hHard encBits PARITY PARITY_mem_NP
    obtain ⟨d, outLen, C, p, hgen, hbounds, hcorr⟩ :=
      pUniformNC0Reducible_parity_of_pUniformAC0Reducible MCSP.encInstance hAC0
    obtain ⟨C_p, N₀, hCp, hN₀, hp_le⟩ := exists_poly_le_pow_ac0 p
    set K : ℕ := C_p + 2
    have hK1 : 1 ≤ K := by omega
    set δ : ℝ := 1 / (8 * (K : ℝ))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun hsub => ?_⟩
    set L_T : Language Bool :=
      {y : List Bool | zeroImgBit K (fun n => encodeUnboundedCircuit (C n)) (y, 2 ^ y.length) =
        true}
    have hLT_mem_E : (L_T : Set (List Bool)) ∈ E encBits :=
      zeroImgLang_mem_E K (fun n => encodeUnboundedCircuit (C n)) hgen
    have hLT_io : L_T ∈ IOSize fun M => ⌊(2 : ℝ) ^ (δ * (M : ℝ))⌋₊ := hsub hLT_mem_E
    -- Extract a contradiction with Håstad's infinitely-often depth-3 lower bound for `PARITY`
    have hcontra := not_frequently_subexp_ac0_parity 3 (by norm_num)
      (fun n => ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊) eventually_two_rpow_one_third_le
    apply hcontra
    rw [Filter.frequently_atTop]
    intro B
    -- Eventual growth bounds on `n` to ensure the depth-3 circuit size fits below `2 ^ (n ^ (1/3))`
    have hpoly1 := eventually_poly_le_two_rpow_rpow (125 * 2 ^ (2 * C_p)) (2 * C_p)
      (α := 1 / 8) (by norm_num)
    have hpoly2 := eventually_poly_le_two_rpow_rpow
      (16 * (2 ^ (2 ^ d) + 3) ^ 2 * 2 ^ (2 * C_p)) (2 * C_p + 2) (α := 1 / 8) (by norm_num)
    obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 hpoly1
    obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 hpoly2
    -- Also need `2 ^ d * (3 * C_p * (M / K) + 6) ≤ N / 2` for large `M`, i.e., linear in `M` vs
    -- `2^(M/K)`
    have hlog_bd : ∃ q₀ : ℕ, ∀ q ≥ q₀, 2 ^ d * (3 * C_p * q + 12) + 4 ≤ 2 ^ q / 2 := by
      have hlin := eventually_poly_le_two_rpow_rpow (2 * (2 ^ d * (3 * C_p + 12) + 4)) 1
        (α := 1) (by norm_num)
      obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.1 hlin
      refine ⟨max q₀ 4, fun q hq => ?_⟩
      have h1 := hq₀ q ((le_max_left _ _).trans hq)
      have hq4 : 4 ≤ q := (le_max_right _ _).trans hq
      simp only [pow_one, Real.rpow_one] at h1
      have hnat : 2 * (2 ^ d * (3 * C_p + 12) + 4) * q ≤ 2 ^ q := by exact_mod_cast h1
      have hstep : 2 * (2 ^ d * (3 * C_p * q + 12) + 4) ≤ 2 * (2 ^ d * (3 * C_p + 12) + 4) * q := by
        have hq1 : 1 ≤ q := by omega
        have hd1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hmul_le : 2 ^ d * (3 * C_p * q + 12) + 4 ≤ (2 ^ d * (3 * C_p + 12) + 4) * q := by
          have : 3 * C_p * q + 12 ≤ (3 * C_p + 12) * q := by nlinarith
          have : 2 ^ d * (3 * C_p * q + 12) ≤ 2 ^ d * ((3 * C_p + 12) * q) :=
            Nat.mul_le_mul_left _ this
          nlinarith
        linarith
      omega
    obtain ⟨q₀, hq₀⟩ := hlog_bd
    -- Threshold `M₀` such that `N = 2 ^ (M / K)` beats `5^12`, `N₀`, `2 * max B (max n₁ n₂)`, etc.
    obtain ⟨n_min, hn_min_5, hn_min_B, hn_min_n1, hn_min_n2, hn_min_N0, hn_min_q0⟩ :
        ∃ m : ℕ, 5 ^ 12 ≤ m ∧ B ≤ m ∧ n₁ ≤ m ∧ n₂ ≤ m ∧ N₀ ≤ m ∧ 2 ^ q₀ ≤ m :=
      ⟨max (5 ^ 12) (max B (max n₁ (max n₂ (max N₀ (2 ^ q₀))))),
        le_max_left _ _,
        (le_max_left _ _).trans (le_max_right _ _),
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
        (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))),
        (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
        (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))⟩
    obtain ⟨M, hM_ge, hM_comp⟩ :=
      Filter.frequently_atTop.1 hLT_io (K * (Nat.log 2 (2 * n_min) + q₀ + 16))
    obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, q = M / K := ⟨M / K, rfl⟩
    obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 2 ^ q := ⟨2 ^ q, rfl⟩
    have hq_ge : Nat.log 2 (2 * n_min) + q₀ + 16 ≤ q := by
      rw [hq_eq]
      exact (Nat.le_div_iff_mul_le hK1).2 (by rw [mul_comm]; exact hM_ge)
    have hq_ge_q0 : q₀ ≤ q := by omega
    have hN_ge_2nmin : 2 * n_min ≤ N := by
      rw [hN_eq]
      have h1 : 2 * n_min < 2 ^ (Nat.log 2 (2 * n_min) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : 2 ^ (Nat.log 2 (2 * n_min) + 1) ≤ 2 ^ q :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hN_ge_N0 : N₀ ≤ N := by omega
    have hbdN := hbounds N
    have hout_le : outLen N + 1 ≤ N ^ C_p :=
      (Nat.add_le_add_right hbdN.2.2.2 1).trans (hp_le N hN_ge_N0)
    have hlogL_le : Nat.log 2 (outLen N) ≤ C_p * q := by
      by_cases h0 : outLen N = 0
      · simp [h0]
      · refine Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow h0 ?_)
        calc outLen N < N ^ C_p := by omega
          _ = (2 ^ q) ^ C_p := by rw [hN_eq]
          _ = 2 ^ (q * C_p) := by rw [← pow_mul]
          _ = 2 ^ (C_p * q) := by rw [mul_comm]
          _ < 2 ^ (C_p * q + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    -- Apply automatic range validity on `C N`
    have hN_valid : 2 ^ d * (Nat.log 2 (outLen N) + 2) < N := by
      have hqbd := hq₀ q hq_ge_q0
      have hlin_q : Nat.log 2 (outLen N) + 2 ≤ 3 * C_p * q + 12 := by
        linarith only [hlogL_le]
      have h1 : 2 ^ d * (Nat.log 2 (outLen N) + 2) ≤ 2 ^ d * (3 * C_p * q + 12) :=
        Nat.mul_le_mul_left _ hlin_q
      calc 2 ^ d * (Nat.log 2 (outLen N) + 2)
          ≤ 2 ^ d * (3 * C_p * q + 12) := h1
        _ < 2 ^ q := by omega
        _ = N := hN_eq.symm
    have hcorrN : ∀ x : BitString N, List.ofFn x ∈ PARITY ↔
        List.ofFn ((C N).eval Unbounded.interpretation x) ∈ MCSP.encInstance '' MCSP := by
      intro x
      have h := hcorr (List.ofFn x)
      have hgen : ∀ (m : ℕ) (hm : m = N) (a : List Bool) (ha : a = List.ofFn x),
          List.ofFn ((C m).eval Unbounded.interpretation (BitString.ofList m a)) =
            List.ofFn ((C N).eval Unbounded.interpretation x) := by
        intro m hm a ha; subst hm; subst ha
        congr 2; funext i; simp [BitString.ofList, List.getD_eq_getElem?_getD]
      rw [hgen (encBits (List.ofFn x)).length (by simp) (encBits (List.ofFn x)) rfl] at h
      exact h
    obtain ⟨inst₀, hw₀_eq, hinst₀_not⟩ :=
      nc0_zero_valid_mcsp (C N) hbdN.2.1 hbdN.1 hcorrN hN_valid
    obtain ⟨m₀, hm₀_eq⟩ : ∃ m : ℕ, m = inst₀.arity := ⟨inst₀.arity, rfl⟩
    obtain ⟨k₀, hk₀_eq⟩ : ∃ k : ℕ, k = inst₀.threshold := ⟨inst₀.threshold, rfl⟩
    have h2m0_lt : 2 * 2 ^ m₀ < outLen N := by
      have hlen : 2 * 2 ^ m₀ + 1 ≤ (MCSP.encInstance inst₀).length := by
        simp only [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn,
          hm₀_eq]
        omega
      have heq_len := congrArg List.length hw₀_eq
      simp only [List.length_ofFn] at heq_len
      omega
    have hm0_le_log : m₀ ≤ Nat.log 2 (outLen N) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    -- Bound `k₀` using `complexity (L_T.slice M) ≤ ⌊2 ^ (δ * M)⌋₊`
    have hm0_M : m₀ + 1 ≤ M := by
      have h1 : m₀ ≤ C_p * q := hm0_le_log.trans hlogL_le
      have h2 : K * q ≤ M := by rw [hq_eq]; exact Nat.mul_div_le M K
      have h3 : 1 ≤ q := by omega
      have : C_p * q + 1 ≤ K * q := by dsimp only [K]; nlinarith only [h3]
      omega
    have hslice_eq : L_T.slice M = fun x : BitString M =>
        (List.ofFn ((C N).eval Unbounded.interpretation fun _ => false)).getD
          (BitString.equivFin M x).val false := by
      funext x
      have h := zeroImgBit_slice (K := K) (C := C) x
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
      change zeroImgBit K (fun n => encodeUnboundedCircuit (C n))
        (List.ofFn x, 2 ^ (List.ofFn x).length) = true ↔ _
      rw [List.length_ofFn, h, ← hq_eq, ← hN_eq]
    have hk0_lt_cc : k₀ < complexity interpretation (single inst₀.function) := by
      rw [hk₀_eq]
      by_contra hle; push Not at hle
      exact hinst₀_not hle
    have hcc_le_slice : complexity interpretation (single inst₀.function) ≤
        complexity interpretation (single (L_T.slice M)) + 2 := by
      rw [hslice_eq]
      exact complexity_inst0_le_slice_add_two (hm₀_eq ▸ hm0_M) _ inst₀ rfl hw₀_eq
    have hk0_le_floor : k₀ ≤ ⌊(2 : ℝ) ^ (δ * (M : ℝ))⌋₊ + 2 := by
      dsimp only at hM_comp; omega
    -- Also bound `k₀.bits.length ≤ 2 * m₀ + 3` from truth-table upper bound
    have hcc_triv : complexity interpretation (single inst₀.function) ≤
        2 ^ m₀ * (2 * m₀ + 3) + 1 :=
      hm₀_eq ▸ complexity_le_two_pow_mul_add_one inst₀.function
    have hlin_pow : ∀ a : ℕ, 2 * a + 3 < 2 ^ (a + 2) := by
      intro a
      induction a with
      | zero => decide
      | succ a ih =>
        rw [show a + 1 + 2 = (a + 2) + 1 by omega, pow_succ]
        have : 4 ≤ 2 ^ (a + 2) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    have hk0_lt_pow : k₀ < 2 ^ (2 * m₀ + 3) := by
      have h1 : 2 ^ m₀ * (2 * m₀ + 3) + 1 ≤ 2 ^ m₀ * 2 ^ (m₀ + 2) := by
        have hlt := hlin_pow m₀
        have hpos : 1 ≤ 2 ^ m₀ := Nat.one_le_two_pow
        nlinarith only [hlt, hpos]
      have h2 : 2 ^ m₀ * 2 ^ (m₀ + 2) = 2 ^ (2 * m₀ + 2) := by
        rw [← pow_add]; congr 1; omega
      have h3 : 2 ^ (2 * m₀ + 2) < 2 ^ (2 * m₀ + 3) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have hk0_bits_len : k₀.bits.length ≤ 2 * m₀ + 3 := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.2 hk0_lt_pow
    -- Naturalize `C N`: fix `S_nat` of size `≤ 2 ^ d * (3 * m₀ + 4) ≤ N / 2` to `false`
    have hout_eq_len : outLen N = 2 * 2 ^ m₀ + 1 + k₀.bits.length := by
      have h := congrArg List.length hw₀_eq
      simp only [List.length_ofFn, MCSP.encInstance_apply, length_encPair, encBits_apply,
        encNat_apply, ← hm₀_eq, ← hk₀_eq] at h
      exact h
    obtain ⟨J_nat, hJnat_eq⟩ : ∃ J : Finset (Fin (outLen N)),
        J = ((Finset.range (m₀ + 1)).attach.image fun m =>
          ⟨2 * 2 ^ m.1, by
            have hm : m.1 ≤ m₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 m.2)
            exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hm)).trans_lt
              h2m0_lt⟩) ∪
        ((Finset.range k₀.bits.length).attach.image fun t =>
          ⟨2 * 2 ^ m₀ + 1 + t.1, by
            have ht : t.1 < k₀.bits.length := Finset.mem_range.1 t.2
            omega⟩) := ⟨_, rfl⟩
    have hJnat_card : J_nat.card ≤ 3 * m₀ + 4 := by
      rw [hJnat_eq]
      calc (((Finset.range (m₀ + 1)).attach.image _) ∪
              ((Finset.range k₀.bits.length).attach.image _)).card
          ≤ ((Finset.range (m₀ + 1)).attach.image _).card +
              ((Finset.range k₀.bits.length).attach.image _).card := Finset.card_union_le _ _
        _ ≤ (Finset.range (m₀ + 1)).attach.card + (Finset.range k₀.bits.length).attach.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = m₀ + 1 + k₀.bits.length := by simp
        _ ≤ 3 * m₀ + 4 := by omega
    obtain ⟨S_nat, hSnat_eq⟩ : ∃ S : Finset (Fin N), S = J_nat.biUnion (outDeps (C N)) := ⟨_, rfl⟩
    have hSnat_card : S_nat.card ≤ N / 2 := by
      have h1 : S_nat.card ≤ 2 ^ d * (3 * m₀ + 4) := by
        rw [hSnat_eq]
        calc (J_nat.biUnion (outDeps (C N))).card
            ≤ ∑ j ∈ J_nat, (outDeps (C N) j).card := Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ J_nat, 2 ^ d :=
              Finset.sum_le_sum fun j _ => outDeps_card_le (C N) hbdN.2.1 hbdN.1 j
          _ = J_nat.card * 2 ^ d := by simp
          _ ≤ (3 * m₀ + 4) * 2 ^ d := Nat.mul_le_mul_right _ hJnat_card
          _ = 2 ^ d * (3 * m₀ + 4) := mul_comm _ _
      have h2 : 3 * m₀ + 4 ≤ 3 * C_p * q + 12 := by
        have hml := hm0_le_log.trans hlogL_le; linarith only [hml]
      have h3 := hq₀ q hq_ge_q0
      have h4 : 2 ^ d * (3 * m₀ + 4) ≤ 2 ^ d * (3 * C_p * q + 12) := Nat.mul_le_mul_left _ h2
      calc S_nat.card
          ≤ 2 ^ d * (3 * m₀ + 4) := h1
        _ ≤ 2 ^ d * (3 * C_p * q + 12) := h4
        _ ≤ 2 ^ q / 2 := by omega
        _ = N / 2 := by rw [hN_eq]
    -- Surviving `n := N - S_nat.card` coordinates with `N / 2 ≤ n ≤ N`
    obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = N - S_nat.card := ⟨N - S_nat.card, rfl⟩
    have hn_ge_half : N / 2 ≤ n := by omega
    have hn_ge_nmin : n_min ≤ n := by omega
    have hn_le_N : n ≤ N := by omega
    have hN_le_2n : N ≤ 2 * n := by omega
    have hn_ge_B : B ≤ n := hn_min_B.trans hn_ge_nmin
    let e_free : Fin n ≃ ↥S_natᶜ :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, ← hn_eq])).symm
    let embed : BitString n → BitString N := fun y i =>
      if hi : i ∈ S_nat then false else y (e_free.symm ⟨i, by simpa using hi⟩)
    have h0_len : (MCSP.encInstance inst₀).length = outLen N := by
      simpa [List.length_ofFn] using (congrArg List.length hw₀_eq).symm
    -- Agreement of `C N (embed y)` with `MCSP.encInstance inst₀` on `J_nat`
    have hagree_J : ∀ (y : BitString n) (j : Fin (outLen N)), j ∈ J_nat →
        (C N).eval Unbounded.interpretation (embed y) j =
          (MCSP.encInstance inst₀)[j.val]'(by rw [h0_len]; exact j.isLt) := by
      intro y j hj
      have h1 : (C N).eval Unbounded.interpretation (embed y) j =
          (C N).eval Unbounded.interpretation (fun _ => false) j := by
        apply eval_congr_of_outDeps (C N) j
        intro i hi
        have hiS : i ∈ S_nat := by rw [hSnat_eq]; exact Finset.mem_biUnion.2 ⟨j, hj, hi⟩
        simp [embed, hiS]
      rw [h1]
      have h2 := congrArg (fun l => l[j.val]?) hw₀_eq
      rw [List.getElem?_ofFn, dite_eq_left j.isLt,
        List.getElem?_eq_getElem (by rw [h0_len]; exact j.isLt)] at h2
      exact Option.some.inj h2
    -- Equivalence: `PARITY.slice n y = true ↔ (even frame bits true) ∧ (stringCC (table y) ≤ k₀)`
    have hidx_odd : ∀ j : Fin (2 ^ m₀), 2 * j.val + 1 < outLen N := fun j =>
      lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt j.isLt))) h2m0_lt
    have hidx_even : ∀ j : Fin (2 ^ m₀), 2 * j.val < outLen N := fun j =>
      lt_trans (Nat.mul_lt_mul_of_pos_left j.isLt zero_lt_two) h2m0_lt
    let tableY : BitString n → List Bool := fun y =>
      List.ofFn fun j : Fin (2 ^ m₀) =>
        (C N).eval Unbounded.interpretation (embed y) ⟨2 * j.val + 1, hidx_odd j⟩
    have htableY_len : ∀ y, (tableY y).length = 2 ^ m₀ := fun _ => List.length_ofFn
    have hclog_table : m₀ = Nat.clog 2 (2 ^ m₀) := by
      rw [Nat.clog_pow 2 m₀ (by norm_num : 1 < 2)]
    have hparity_iff : ∀ y : BitString n,
        PARITY.slice n y = true ↔
          (∀ k : Fin (2 ^ m₀),
            (C N).eval Unbounded.interpretation (embed y) ⟨2 * k.val, hidx_even k⟩ = true) ∧
          stringCC (tableY y) ≤ k₀ := by
      intro y
      have hpe' : List.ofFn (embed y) ∈ PARITY ↔ PARITY.slice n y = true := by
        have hgen : ∀ (n' : ℕ) (hn' : n' = N - S_nat.card) (e' : Fin n' ≃ ↥S_natᶜ)
            (y' : BitString n'),
            List.ofFn (fun i : Fin N =>
              if hi : i ∈ S_nat then false else y' (e'.symm ⟨i, by simpa using hi⟩)) ∈ PARITY ↔
              PARITY.slice n' y' = true := by
          intro n' hn'; subst hn'; intro e' y'
          exact parity_embed_fixed_false S_nat e' y'
        exact hgen n hn_eq e_free y
      rw [← hpe', hcorrN (embed y)]
      constructor
      · rintro ⟨inst, hinst_mem, hinst_eq⟩
        have hinst_len : (MCSP.encInstance inst).length = outLen N := by
          rw [hinst_eq, List.length_ofFn]
        have harity_eq : inst.arity = m₀ := by
          rcases lt_trichotomy inst.arity m₀ with hlt | heq | hgt
          · have hj_lt : 2 * 2 ^ inst.arity < outLen N := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt.le; omega
            have hmemJ : (⟨2 * 2 ^ inst.arity, hj_lt⟩ : Fin (outLen N)) ∈ J_nat := by
              rw [hJnat_eq]
              exact Finset.mem_union_left _ (Finset.mem_image.2
                ⟨⟨inst.arity, Finset.mem_range.2 (by omega)⟩, Finset.mem_attach _ _, rfl⟩)
            have h1 := hagree_J y _ hmemJ
            rw [getElem_encInstance_even inst₀
              (Nat.pow_lt_pow_right (by norm_num) (hm₀_eq ▸ hlt))] at h1
            have h2 := congrArg (fun l => l[2 * 2 ^ inst.arity]?) hinst_eq
            rw [List.getElem?_eq_getElem (by rw [hinst_len]; exact hj_lt),
              List.getElem?_ofFn, dite_eq_left hj_lt, getElem_encInstance_sep inst, h1] at h2
            cases h2
          · exact heq
          · have hmemJ : (⟨2 * 2 ^ m₀, h2m0_lt⟩ : Fin (outLen N)) ∈ J_nat := by
              rw [hJnat_eq]
              exact Finset.mem_union_left _ (Finset.mem_image.2
                ⟨⟨m₀, Finset.mem_range.2 (Nat.lt_succ_self m₀)⟩, Finset.mem_attach _ _, rfl⟩)
            have h1 := hagree_J y _ hmemJ
            have hsep : (MCSP.encInstance inst₀)[2 * 2 ^ m₀]'(by rw [h0_len]; exact h2m0_lt) =
                false := by
              have := getElem_encInstance_sep inst₀
              simpa [← hm₀_eq] using this
            rw [hsep] at h1
            have h2 := congrArg (fun l => l[2 * 2 ^ m₀]?) hinst_eq
            rw [List.getElem?_eq_getElem (by rw [hinst_len]; exact h2m0_lt),
              List.getElem?_ofFn, dite_eq_left h2m0_lt,
              getElem_encInstance_even inst (Nat.pow_lt_pow_right (by norm_num) hgt), h1] at h2
            cases h2
        have hth_eq : inst.threshold = k₀ := by
          have hbits : inst.threshold.bits = k₀.bits := by
            apply List.ext_getElem
            · have h1 := congrArg List.length (drop_encInstance_eq_bits inst)
              simp only [List.length_drop, hinst_len, harity_eq] at h1
              omega
            · intro t ht1 ht2
              have hj_lt : 2 * 2 ^ m₀ + 1 + t < outLen N := by omega
              have hmemJ : (⟨2 * 2 ^ m₀ + 1 + t, hj_lt⟩ : Fin (outLen N)) ∈ J_nat := by
                rw [hJnat_eq]
                exact Finset.mem_union_right _ (Finset.mem_image.2
                  ⟨⟨t, Finset.mem_range.2 ht2⟩, Finset.mem_attach _ _, rfl⟩)
              have hag := hagree_J y _ hmemJ
              have hinst_bit := congrArg (fun l => l[2 * 2 ^ m₀ + 1 + t]?) hinst_eq
              rw [List.getElem?_ofFn, dite_eq_left hj_lt, hag,
                List.getElem?_eq_getElem (by rw [hinst_len]; exact hj_lt)] at hinst_bit
              have h1 := Option.some.inj hinst_bit
              have hd1 := congrArg (fun l => l[t]?) (drop_encInstance_eq_bits inst)
              have hd0 := congrArg (fun l => l[t]?) (drop_encInstance_eq_bits inst₀)
              rw [List.getElem?_drop, harity_eq,
                List.getElem?_eq_getElem (by rw [hinst_len]; exact hj_lt),
                List.getElem?_eq_getElem ht1] at hd1
              rw [List.getElem?_drop, ← hm₀_eq, ← hk₀_eq,
                List.getElem?_eq_getElem (by rw [h0_len]; exact hj_lt),
                List.getElem?_eq_getElem ht2] at hd0
              exact (Option.some.inj hd1).symm.trans (h1.trans (Option.some.inj hd0))
          exact encNat.injective (by simpa [encNat_apply] using hbits)
        refine ⟨fun k => ?_, ?_⟩
        · have hk_lt : 2 * k.val < outLen N := by omega
          have h2 := congrArg (fun l => l[2 * k.val]?) hinst_eq
          rw [List.getElem?_ofFn, dite_eq_left hk_lt,
            List.getElem?_eq_getElem (by rw [hinst_len]; exact hk_lt),
            getElem_encInstance_even inst (by rw [harity_eq]; exact k.isLt)] at h2
          exact (Option.some.inj h2).symm
        · have hcc_inst : complexity interpretation (single inst.function) ≤ k₀ := by
            rw [← hth_eq]; exact hinst_mem
          obtain ⟨E, hE_comp, hE_sz⟩ := complexity_le_iff.1 hcc_inst
          have hlen_eq : inst.arity = Nat.clog 2 (tableY y).length := by
            rw [harity_eq, htableY_len y, Nat.clog_pow 2 m₀ (by norm_num : 1 < 2)]
          refine complexity_le_iff.2 ⟨hlen_eq ▸ E, Circuit.computes_single_iff.2 fun z => ?_, ?_⟩
          · have hcast_ev : ∀ {a b : ℕ} (h : a = b) (D : Circuit Boolean.signature a 1)
                (u : BitString b), (h ▸ D).eval interpretation u 0 =
                  D.eval interpretation (h.symm ▸ u) 0 := by
              intro a b h; subst h; intro _ _; rfl
            rw [hcast_ev hlen_eq E z, Circuit.computes_single_iff.1 hE_comp]
            set idx : ℕ := (BitString.equivFin inst.arity (hlen_eq.symm ▸ z)).val
            have hz_idx : idx = (BitString.equivFin (Nat.clog 2 (tableY y).length) z).val := by
              have hgen : ∀ {a b : ℕ} (h : a = b) (u : BitString b),
                  (BitString.equivFin a (h.symm ▸ u)).val = (BitString.equivFin b u).val := by
                intro a b h; subst h; intro _; rfl
              exact hgen hlen_eq z
            have hlt_inst : idx < 2 ^ inst.arity := (BitString.equivFin _ _).isLt
            have hlt_m0 : idx < 2 ^ m₀ := harity_eq ▸ hlt_inst
            have hlt_out : 2 * idx + 1 < outLen N := by omega
            have h2 := congrArg (fun l => l[2 * idx + 1]?) hinst_eq
            rw [List.getElem?_ofFn, dite_eq_left hlt_out,
              List.getElem?_eq_getElem (by rw [hinst_len]; exact hlt_out),
              getElem_encInstance_odd inst hlt_inst] at h2
            have h3 := Option.some.inj h2
            change inst.table (BitString.equivFin inst.arity (hlen_eq.symm ▸ z)) =
              padFunction (tableY y) z
            rw [show inst.table (BitString.equivFin inst.arity (hlen_eq.symm ▸ z)) =
                inst.table ⟨idx, hlt_inst⟩ from rfl, h3]
            simp only [padFunction_eval]
            rw [← hz_idx, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [htableY_len y]; exact hlt_m0),
              Option.getD_some]
            simp [tableY]
          · have hcast_sz : ∀ {a b : ℕ} (h : a = b) (D : Circuit Boolean.signature a 1),
                (h ▸ D).size = D.size := by intro a b h; subst h; intro _; rfl
            rw [hcast_sz hlen_eq E]; exact hE_sz
      · rintro ⟨heven, hcc⟩
        let tbl : BitString (2 ^ m₀) := fun j =>
          (C N).eval Unbounded.interpretation (embed y) ⟨2 * j.val + 1, by omega⟩
        let inst : MCSP.Instance := ⟨m₀, tbl, k₀⟩
        refine ⟨inst, ?_, ?_⟩
        · obtain ⟨E, hE_comp, hE_sz⟩ := complexity_le_iff.1 hcc
          have hlen_eq : Nat.clog 2 (tableY y).length = m₀ := by
            rw [htableY_len y, Nat.clog_pow 2 m₀ (by norm_num : 1 < 2)]
          refine complexity_le_iff.2 ⟨(hlen_eq ▸ E : Circuit signature m₀ 1),
            Circuit.computes_single_iff.2 fun z => ?_, ?_⟩
          · have hcast_ev : ∀ {a b : ℕ} (h : a = b) (D : Circuit Boolean.signature a 1)
                (u : BitString b), (h ▸ D).eval interpretation u 0 =
                  D.eval interpretation (h.symm ▸ u) 0 := by
              intro a b h; subst h; intro _ _; rfl
            rw [hcast_ev hlen_eq E z, Circuit.computes_single_iff.1 hE_comp]
            have hz_idx :
                (BitString.equivFin (Nat.clog 2 (tableY y).length) (hlen_eq.symm ▸ z)).val =
                (BitString.equivFin m₀ z).val := by
              have hgen : ∀ {a b : ℕ} (h : a = b) (u : BitString b),
                  (BitString.equivFin a (h.symm ▸ u)).val = (BitString.equivFin b u).val := by
                intro a b h; subst h; intro _; rfl
              exact hgen hlen_eq z
            simp only [padFunction_eval]
            have hlt_y : (BitString.equivFin m₀ z).val < (tableY y).length := by
              rw [htableY_len y]; exact (BitString.equivFin m₀ z).isLt
            rw [hz_idx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_y,
              Option.getD_some]
            simp [tableY, inst, MCSP.Instance.function, tbl]
          · have hcast_sz : ∀ {a b : ℕ} (h : a = b) (D : Circuit Boolean.signature a 1),
                (h ▸ D).size = D.size := by intro a b h; subst h; intro _; rfl
            rw [hcast_sz hlen_eq E]; exact hE_sz
        · apply List.ext_getElem
          · simp only [MCSP.encInstance_apply, length_encPair, encBits_apply, List.length_ofFn,
              encNat_apply, inst]
            omega
          · intro pos hp1 hp2
            simp only [List.length_ofFn] at hp2
            simp only [MCSP.encInstance_apply, encPair_apply, encBits_apply, encNat_apply, inst,
              List.getElem_ofFn]
            by_cases hltF : pos < 2 * 2 ^ m₀ + 1
            · rw [List.getElem_append_left (by rw [length_frame, List.length_ofFn]; omega),
                getElem_frame]
              by_cases hlt2 : pos < 2 * 2 ^ m₀
              · have hlt2' : pos < 2 * (List.ofFn tbl).length := by simp; omega
                simp only [hlt2', ↓reduceDIte]
                by_cases hev : pos % 2 = 0
                · simp only [hev, ↓reduceIte]
                  have hpos_eq : pos = 2 * (pos / 2) := by omega
                  have h1 := heven ⟨pos / 2, by omega⟩
                  simpa [← hpos_eq] using h1.symm
                · simp only [hev, ↓reduceIte, List.getElem_ofFn, tbl]
                  congr 1; apply Fin.ext; dsimp only; omega
              · have hlt2' : ¬ pos < 2 * (List.ofFn tbl).length := by simp; omega
                simp only [hlt2', ↓reduceDIte]
                have hpos_eq : pos = 2 * 2 ^ m₀ := by omega
                have hmemJ : (⟨2 * 2 ^ m₀, h2m0_lt⟩ : Fin (outLen N)) ∈ J_nat := by
                  rw [hJnat_eq]
                  exact Finset.mem_union_left _ (Finset.mem_image.2
                    ⟨⟨m₀, Finset.mem_range.2 (Nat.lt_succ_self m₀)⟩, Finset.mem_attach _ _, rfl⟩)
                have hag := hagree_J y ⟨2 * 2 ^ m₀, h2m0_lt⟩ hmemJ
                have hsep : (MCSP.encInstance inst₀)[2 * 2 ^ m₀]'(by rw [h0_len]; exact h2m0_lt) =
                    false := by
                  have := getElem_encInstance_sep inst₀
                  simpa [← hm₀_eq] using this
                rw [hsep] at hag
                simpa [hpos_eq] using hag.symm
            · rw [List.getElem_append_right (by rw [length_frame, List.length_ofFn]; omega)]
              have hfl : (frame (List.ofFn tbl)).length = 2 * 2 ^ m₀ + 1 := by
                rw [length_frame, List.length_ofFn]
              set t := pos - (2 * 2 ^ m₀ + 1)
              have ht_lt : t < k₀.bits.length := by omega
              have hmemJ : (⟨2 * 2 ^ m₀ + 1 + t, by omega⟩ : Fin (outLen N)) ∈ J_nat := by
                rw [hJnat_eq]
                exact Finset.mem_union_right _ (Finset.mem_image.2
                  ⟨⟨t, Finset.mem_range.2 ht_lt⟩, Finset.mem_attach _ _, rfl⟩)
              have hag := hagree_J y ⟨2 * 2 ^ m₀ + 1 + t, by omega⟩ hmemJ
              have hd0 := congrArg (fun l => l[t]?) (drop_encInstance_eq_bits inst₀)
              rw [List.getElem?_drop, ← hm₀_eq, ← hk₀_eq,
                List.getElem?_eq_getElem (by rw [h0_len]; omega),
                List.getElem?_eq_getElem ht_lt] at hd0
              have hbit_eq : (C N).eval Unbounded.interpretation (embed y)
                  ⟨2 * 2 ^ m₀ + 1 + t, by omega⟩ = k₀.bits[t]'ht_lt :=
                hag.trans (Option.some.inj hd0)
              have hpos_eq : (⟨pos, hp2⟩ : Fin (outLen N)) = ⟨2 * 2 ^ m₀ + 1 + t, by omega⟩ :=
                Fin.ext (by dsimp only [t]; omega)
              have hidx_eq : pos - (frame (List.ofFn tbl)).length = t := by rw [hfl]
              rw [hpos_eq, hbit_eq]
              simp only [hidx_eq]
    -- Build depth-2 CNF for every output bit of `C N (embed y)`
    have hbit_cnf : ∀ (j : Fin (outLen N)) (b : Bool),
        ∃ F : AltFormula n 2, AltFormula.size F ≤ 2 ^ (2 ^ d) + 1 ∧
          ∀ y : BitString n,
            AltFormula.eval .and F y =
              decide ((C N).eval Unbounded.interpretation (embed y) j = b) := by
      intro j b
      let S_j : Finset (Fin n) := Finset.univ.filter fun u => (e_free u).1 ∈ outDeps (C N) j
      have hSj_card : S_j.card ≤ 2 ^ d := by
        have hinj : S_j.card ≤ (outDeps (C N) j).card := by
          refine Finset.card_le_card_of_injOn (fun u => (e_free u).1)
            (fun u hu => (Finset.mem_filter.1 hu).2)
            (fun u₁ _ u₂ _ h => e_free.injective (Subtype.ext h))
        exact hinj.trans (outDeps_card_le (C N) hbdN.2.1 hbdN.1 j)
      refine exists_cnf_of_junta _ S_j hSj_card fun y₁ y₂ h => ?_
      have hev : (C N).eval Unbounded.interpretation (embed y₁) j =
          (C N).eval Unbounded.interpretation (embed y₂) j := by
        apply eval_congr_of_outDeps (C N) j
        intro i hi
        by_cases hiS : i ∈ S_nat
        · simp [embed, hiS]
        · simp only [embed, hiS, ↓reduceDIte]
          apply h
          simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact hi
      rw [hev]
    -- Depth-2 CNF `F_even` for `∀ k < 2 ^ m₀, C N (embed y)[2 * k] = true`
    have heven_cnf : ∃ F_even : AltFormula n 2,
        AltFormula.size F_even ≤ 1 + 2 ^ m₀ * (2 ^ (2 ^ d) + 1) ∧
        ∀ y : BitString n, AltFormula.eval .and F_even y =
          decide (∀ k : Fin (2 ^ m₀),
            (C N).eval Unbounded.interpretation (embed y) ⟨2 * k.val, by omega⟩ = true) := by
      choose f_k hf_sz hf_ev using fun k : Fin (2 ^ m₀) => hbit_cnf ⟨2 * k.val, by omega⟩ true
      refine ⟨AltFormula.merge f_k, ?_, fun y => ?_⟩
      · calc AltFormula.size (AltFormula.merge f_k)
            ≤ 1 + ∑ k : Fin (2 ^ m₀), AltFormula.size (f_k k) := AltFormula.size_merge_le f_k
          _ ≤ 1 + ∑ _k : Fin (2 ^ m₀), (2 ^ (2 ^ d) + 1) := by gcongr; exact hf_sz _
          _ = 1 + 2 ^ m₀ * (2 ^ (2 ^ d) + 1) := by simp
      · rw [Bool.eq_iff_iff, AltFormula.eval_merge_and, decide_eq_true_eq]
        simp only [hf_ev, decide_eq_true_eq]
    obtain ⟨F_even, hFeven_sz, hFeven_ev⟩ := heven_cnf
    -- Depth-3 OR-AND-OR formula `G₀` for `stringCC (tableY y) ≤ k₀`
    obtain ⟨G₀, hG₀_sz, hG₀_ev⟩ := exists_depth_three_stringCC_le (k := k₀)
      (S_q := 2 ^ (2 ^ d) + 1) tableY htableY_len hclog_table fun i b => by
        obtain ⟨F, hFsz, hFev⟩ := hbit_cnf ⟨2 * i.val + 1, by omega⟩ b
        refine ⟨F, hFsz, fun y => ?_⟩
        rw [hFev y]
        congr 1
        simp [tableY, List.getD_eq_getElem?_getD, i.isLt]
    -- Combine `F_even` and `G₀` into a depth-3 `AltFormula n 3` computing `PARITY.slice n`
    let G : AltFormula n 3 := G₀.map fun f => F_even ++ f
    have hG_ev : ∀ y : BitString n, AltFormula.eval .or G y = PARITY.slice n y := by
      intro y
      rw [eval_map_append_depth_three, hFeven_ev, hG₀_ev, Bool.eq_iff_iff, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq]
      exact (hparity_iff y).symm
    obtain ⟨C_par, hCpar_comp, hCpar_dep, -, hCpar_sz⟩ := AltFormula.exists_circuit .or G
    have hCpar_par : C_par.Computes Unbounded.interpretation (single (PARITY.slice n)) := by
      refine Circuit.computes_single_iff.2 fun y => ?_
      rw [Circuit.computes_single_iff.1 hCpar_comp y, hG_ev y]
    -- Prove `C_par.size ≤ ⌊2 ^ (n ^ (1 / 3))⌋₊` via factored helper
    have h2m0_le : 2 ^ m₀ ≤ (2 * n) ^ C_p := by
      calc 2 ^ m₀ ≤ outLen N := by omega
        _ ≤ N ^ C_p := by omega
        _ ≤ (2 * n) ^ C_p := Nat.pow_le_pow_left hN_le_2n C_p
    have hCpar_le : C_par.size ≤ ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊ :=
      ac0_parity_circuit_size_le hCp hK1 rfl hδ
        (hn_min_5.trans hn_ge_nmin) (by rw [hN_eq, hq_eq]) hN_le_2n h2m0_le hk0_le_floor
        hFeven_sz hG₀_sz (size_map_append_depth_three_le F_even G₀) hCpar_sz
        (hn₁ n (hn_min_n1.trans hn_ge_nmin))
        (hn₂ n (hn_min_n2.trans hn_ge_nmin))
    exact ⟨n, hn_ge_B, C_par, hCpar_par, hCpar_dep, hCpar_le⟩
  refine ⟨hE_lower, fun {α} enc => ?_⟩
  obtain ⟨δ, hδ, hnot⟩ := hE_lower
  have ⟨L, hL_E, hL_notIO⟩ : ∃ L : Language Bool, (L : Set (List Bool)) ∈ E encBits ∧
      L ∉ IOSize fun n => ⌊(2 : ℝ) ^ (δ * (n : ℝ))⌋₊ := by
    by_contra h
    push Not at h
    exact hnot h
  have hL_hard : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (δ * (n : ℝ)) ≤
        (complexity interpretation (single (Language.slice L n)) : ℝ) := by
    have hlt := notMem_IOSize_iff.1 hL_notIO
    filter_upwards [hlt] with n hn
    have h1 : (2 : ℝ) ^ (δ * (n : ℝ)) < ((⌊(2 : ℝ) ^ (δ * (n : ℝ))⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : ((⌊(2 : ℝ) ^ (δ * (n : ℝ))⌋₊ : ℕ) : ℝ) + 1 ≤
        (complexity interpretation (single (Language.slice L n)) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hn
    exact h1.le.trans h2
  exact P_eq_BPP_of_eventually_two_pow_le_complexity hL_E hδ hL_hard enc

/-- **Theorem 1.8** (Murray and Williams, Sections 1 and 4.2): If `MCSP` is `NP`-hard under
logtime-uniform `AC0` reductions, then `NP ⊄ P/poly`, `E ⊄ i.o.-SIZE(2 ^ (δ n))` for some `δ > 0`,
and `P = BPP`. -/
theorem theorem_1_8_logtime_ac0_hardness
    (hHard : LogTimeUniformAC0Hard (@NP) MCSP.encInstance MCSP) :
    ¬ (NP encBits ⊆ PPolyOn encBits) ∧
    (∃ δ : ℝ, 0 < δ ∧
      ¬ (E encBits ⊆ IOSize fun n => ⌊(2 : ℝ) ^ (δ * (n : ℝ))⌋₊)) ∧
    (∀ {α : Type} (enc : α ↪ List Bool), P enc = BPP enc) := by
  obtain ⟨hE, hPBPP⟩ := theorem_4_4_puniform_ac0_hardness hHard.toPUniformAC0Hard
  refine ⟨fun hNP => ?_, hE, hPBPP⟩
  have hNEXP : NEXP encBits ⊆ PPolyOn encBits :=
    theorem_4_3_logtime_ac0_collapse hHard hNP encBits
  obtain ⟨δ, hδ, hnot⟩ := hE
  apply hnot
  intro L hL_E
  have hL_PPoly : L ∈ PPoly :=
    mem_PPolyOn_encBits_iff.1 (hNEXP (EXP_subset_NEXP (E_subset_EXP hL_E)))
  obtain ⟨C, s, hs, hC⟩ := mem_PPoly_iff_exists_circuits.1 hL_PPoly
  obtain ⟨c, e, hce⟩ := polynomiallyBounded_iff_le.1 hs
  have hev : ∀ᶠ n : ℕ in atTop,
      complexity interpretation (single (Language.slice L n)) ≤
        ⌊(2 : ℝ) ^ (δ * (n : ℝ))⌋₊ := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    set m : ℕ := e + 1
    have hmfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    set B₀ : ℕ := ⌈((c * 2 ^ e : ℕ) : ℝ) * (m.factorial : ℝ) / (Real.log 2 * δ) ^ m⌉₊ + 2
    refine Filter.eventually_atTop.2 ⟨B₀, fun n hn => ?_⟩
    refine Nat.le_floor ?_
    have hcc_le : complexity interpretation (single (Language.slice L n)) ≤ c * (n + 1) ^ e :=
      (complexity_le_of_computes (C n) (hC n).2).trans ((hC n).1.trans (hce n))
    have hn1 : 1 ≤ n := by omega
    have hadd_le : (n + 1) ^ e ≤ 2 ^ e * n ^ e := by
      calc (n + 1) ^ e ≤ (2 * n) ^ e := Nat.pow_le_pow_left (by omega) e
        _ = 2 ^ e * n ^ e := mul_pow 2 n e
    have hcc_r : (complexity interpretation (single (Language.slice L n)) : ℝ) ≤
        ((c * 2 ^ e : ℕ) : ℝ) * (n : ℝ) ^ e := by
      have : complexity interpretation (single (Language.slice L n)) ≤ (c * 2 ^ e) * n ^ e := by
        calc complexity interpretation (single (Language.slice L n)) ≤ c * (n + 1) ^ e := hcc_le
          _ ≤ c * (2 ^ e * n ^ e) := Nat.mul_le_mul_left c hadd_le
          _ = c * 2 ^ e * n ^ e := by ring
      exact_mod_cast this
    have hexp := Real.pow_div_factorial_le_exp (Real.log 2 * (δ * (n : ℝ))) (by positivity) m
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp
    have hB_le : ((c * 2 ^ e : ℕ) : ℝ) * (m.factorial : ℝ) / (Real.log 2 * δ) ^ m ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil (((c * 2 ^ e : ℕ) : ℝ) * (m.factorial : ℝ) / (Real.log 2 * δ) ^ m)
      have h2 : (⌈((c * 2 ^ e : ℕ) : ℝ) * (m.factorial : ℝ) / (Real.log 2 * δ) ^ m⌉₊ : ℝ) ≤
          (n : ℝ) := by
        exact_mod_cast (show ⌈((c * 2 ^ e : ℕ) : ℝ) * (m.factorial : ℝ) /
            (Real.log 2 * δ) ^ m⌉₊ ≤ n by dsimp only [B₀] at hn; omega)
      exact h1.trans h2
    have hC_le : ((c * 2 ^ e : ℕ) : ℝ) ≤ (Real.log 2 * δ) ^ m / (m.factorial : ℝ) * (n : ℝ) := by
      rw [div_le_iff₀ (pow_pos (mul_pos hlog2 hδ) m)] at hB_le
      rw [div_mul_eq_mul_div, le_div_iff₀ hmfac]
      linarith
    have hpow_m : (Real.log 2 * (δ * (n : ℝ))) ^ m =
        (Real.log 2 * δ) ^ m * ((n : ℝ) ^ e * (n : ℝ)) := by
      rw [show Real.log 2 * (δ * (n : ℝ)) = (Real.log 2 * δ) * (n : ℝ) by ring,
        mul_pow, show m = e + 1 from rfl, pow_succ, pow_succ]
    calc (complexity interpretation (single (Language.slice L n)) : ℝ)
        ≤ ((c * 2 ^ e : ℕ) : ℝ) * (n : ℝ) ^ e := hcc_r
      _ ≤ ((Real.log 2 * δ) ^ m / (m.factorial : ℝ) * (n : ℝ)) * (n : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (Real.log 2 * (δ * (n : ℝ))) ^ m / (m.factorial : ℝ) := by rw [hpow_m]; ring
      _ ≤ (2 : ℝ) ^ (δ * (n : ℝ)) := hexp
  exact hev.frequently

end Papers.toc_v013a004
