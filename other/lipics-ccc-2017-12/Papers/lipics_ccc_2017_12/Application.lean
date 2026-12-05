/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Pritish Kamath, Toniann Pitassi,
   Thomas Watson, "Query-to-Communication Lifting for P^{NP}", lipics-ccc-2017-12, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.12. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2017_12.Defs
public import Papers.lipics_ccc_2017_12.DecisionLists
public import Papers.lipics_ccc_2017_12.Lifting
public import Papers.lipics_ccc_2017_12.ProductUpperBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Application: Failure of the Product Method for `P^NP` (Theorem 3)

This module combines the `DL` lifting theorem (`Papers.«lipics-ccc-2017-12».Lifting`), the `∀·US`
decision-list lower bound (`lemma19_dldt_uniqueRowOne`), and the Section 4.2 product-distribution
upper bound (`product_method_upper_uniqueRowOne`) to prove Theorem 3 of Göös, Kamath, Pitassi, and
Watson (CCC 2017): the Impagliazzo–Williams product method fails exponentially badly even for total
boolean functions `F : {0, 1}^N × {0, 1}^N → {0, 1}`.

We also record unconditional non-degenerate witness theorems confirming that our paper-local
structures (`ProductDist`, `IsBlockwiseDense`) and lifting complexity bounds are inhabited on
non-trivial intended-domain objects.

## Main results

* `Papers.«lipics-ccc-2017-12».theorem3_product_method_failure`:
  Theorem 3 with explicit quadratic polylog upper bound `C · (log₂ N)²` and polynomial lower bound
  `P^{NPcc}(F) ≥ N^α` for all sufficiently large `N`.
* `Papers.«lipics-ccc-2017-12».theorem3_product_method_failure_polylog`:
  Theorem 3 in the exact paper form `log₂(1 / μ(R)) ≤ (log₂ N)^3` and `P^{NPcc}(F) ≥ N^(1/20)`.
* `Papers.«lipics-ccc-2017-12».witness_productDist_nondeg`,
  `Papers.«lipics-ccc-2017-12».witness_isBlockwiseDense_nondeg`,
  `Papers.«lipics-ccc-2017-12».witness_lifting_nondeg`:
  unconditional non-degenerate witnesses.
-/

public section

namespace Papers.lipics_ccc_2017_12

open Finset
open PaperLib

private theorem floor_tenth_bounds {N : ℕ} (hN : 2 ^ 10 ≤ N) :
    let s := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 10))
    2 ≤ s ∧ s ^ 10 ≤ N ∧ (N : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (s : ℝ) := by
  intro s
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_lt_of_le (by norm_num) hN
    exact_mod_cast this
  have hNge : (2 : ℝ) ^ (10 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrpow_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 : ((2 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by positivity) hNge (by norm_num)
    have _ : ((2 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hs2 : 2 ≤ s := Nat.le_floor hrpow_ge2
  have hs_le : (s : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hs10_r : ((s ^ 10 : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    calc (s : ℝ) ^ (10 : ℕ)
        ≤ ((N : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 10
      _ = ((N : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℝ) := (Real.rpow_natCast _ 10).symm
      _ = (N : ℝ) ^ (((1 : ℝ) / 10) * 10) := (Real.rpow_mul hNpos.le _ _).symm
      _ = (N : ℝ) := by norm_num
  have hs10 : s ^ 10 ≤ N := by exact_mod_cast hs10_r
  have hlt : (N : ℝ) ^ ((1 : ℝ) / 10) < (s : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have _ : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hhalf : (N : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (s : ℝ) := by linarith
  exact ⟨hs2, hs10, hhalf⟩

private theorem pnpcc_lifted_uniqueRowOne_ge {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlift : ∀ (n : ℕ), 2 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
      c₁ * (dldt f : ℝ) * Real.logb 2 n ≤ (dlcc (liftedFun (m := n ^ 4) f) : ℝ))
    {s : ℕ} (hs : 2 ≤ s) :
    c₁ * (s : ℝ) ≤ (pnpcc (liftedFun (m := (s * s) ^ 4) (uniqueRowOne s)) : ℝ) := by
  set n := s * s
  have hn2 : 2 ≤ n := by
    calc 2 ≤ 2 * 2 := by norm_num
      _ ≤ s * s := Nat.mul_le_mul hs hs
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
    have : 4 ≤ n := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ s * s := Nat.mul_le_mul hs hs
    exact_mod_cast this
  have hlog : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  have hdldt : (s : ℝ) ≤ (dldt (uniqueRowOne s) : ℝ) := by
    exact_mod_cast lemma19_dldt_uniqueRowOne s (by omega)
  have hdl : c₁ * (dldt (uniqueRowOne s) : ℝ) * Real.logb 2 (n : ℝ) ≤
      (dlcc (liftedFun (m := n ^ 4) (uniqueRowOne s)) : ℝ) :=
    hlift n hn2 (uniqueRowOne s)
  have hfact5 : (dlcc (liftedFun (m := n ^ 4) (uniqueRowOne s)) : ℝ) ≤
      2 * (pnpcc (liftedFun (m := n ^ 4) (uniqueRowOne s)) : ℝ) := by
    exact_mod_cast dlcc_le_two_mul_pnpcc (liftedFun (m := n ^ 4) (uniqueRowOne s))
  have _ : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have h1 : 2 * (c₁ * (s : ℝ)) ≤ c₁ * (dldt (uniqueRowOne s) : ℝ) * Real.logb 2 (n : ℝ) := by
    calc 2 * (c₁ * (s : ℝ))
        = (c₁ * (s : ℝ)) * 2 := by ring
      _ ≤ (c₁ * (dldt (uniqueRowOne s) : ℝ)) * Real.logb 2 (n : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hdldt hc₁.le
          · exact hlog
          · norm_num
          · exact mul_nonneg hc₁.le (Nat.cast_nonneg _)
  linarith

/-- **Theorem 3 (Göös–Kamath–Pitassi–Watson, CCC 2017)**: For all sufficiently large input
lengths `N`, there exists a total boolean function `F : {0, 1}^N × {0, 1}^N → {0, 1}` with
polynomial `P^NP` communication complexity `P^{NPcc}(F) ≥ N^(1/20)` such that for every product
distribution `μ` over `{0, 1}^N × {0, 1}^N`, there is a monochromatic rectangle `A × B` satisfying
`log₂(1 / μ(A × B)) ≤ C · (log₂ N)²`. -/
theorem theorem3_product_method_failure :
    ∃ (N₀ : ℕ) (α C : ℝ), 0 < α ∧ 0 < C ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∃ F : (Fin N → Bool) → (Fin N → Bool) → Bool,
        (N : ℝ) ^ α ≤ (pnpcc F : ℝ) ∧
        ∀ μ : ProductDist (Fin N → Bool) (Fin N → Bool),
          ∃ (A B : Set (Fin N → Bool)),
            PaperLib.Communication.IsMonochromaticRectangle F A B ∧
            0 < μ.rectWeight A B ∧
            Real.logb 2 (1 / μ.rectWeight A B) ≤ C * (Real.logb 2 N) ^ 2 := by
  obtain ⟨c₁, _, hc₁, _, hlift⟩ := theorem6_lifting_dl
  obtain ⟨C, hC, hupper⟩ := product_method_upper_uniqueRowOne
  set B₀ : ℕ := Nat.ceil ((2 / c₁) ^ (20 : ℕ)) + 1
  set N₀ : ℕ := max (2 ^ 10) B₀
  refine ⟨N₀, (1 : ℝ) / 20, C, by norm_num, hC, fun N hN => ?_⟩
  have hN10 : 2 ^ 10 ≤ N := le_trans (le_max_left _ _) hN
  have hNB₀ : B₀ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_lt_of_le (by norm_num) hN10
    exact_mod_cast this
  obtain ⟨hs2, hs10, hshalf⟩ := floor_tenth_bounds hN10
  set s : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 10))
  set n : ℕ := s * s
  set m : ℕ := n ^ 4
  have hm1 : 1 ≤ m := by
    have hn1 : 1 ≤ n := by
      calc 1 ≤ 2 * 2 := by norm_num
        _ ≤ s * s := Nat.mul_le_mul hs2 hs2
    exact Nat.one_le_pow 4 n hn1
  have hnm : n * m ≤ N := by
    have heq : n * m = s ^ 10 := by
      dsimp only [n, m]; ring
    rw [heq]; exact hs10
  obtain ⟨πA, πB, hπA, hπB⟩ := exists_bitstring_decoders (n := n) (m := m) (N := N) hm1 hnm
  let F₀ := liftedFun (m := m) (uniqueRowOne s)
  let F : (Fin N → Bool) → (Fin N → Bool) → Bool := fun a b => F₀ (πA a) (πB b)
  refine ⟨F, ?_, fun μ => ?_⟩
  · have hcomap : (pnpcc F₀ : ℝ) ≤ (pnpcc F : ℝ) := by
      exact_mod_cast pnpcc_le_pnpcc_comap F₀ hπA hπB
    have hlow : c₁ * (s : ℝ) ≤ (pnpcc F₀ : ℝ) :=
      pnpcc_lifted_uniqueRowOne_ge hc₁ (fun k hk f => (hlift k hk f).1) hs2
    have hNge_pow : (2 / c₁) ^ (20 : ℕ) ≤ (N : ℝ) := by
      have h1 : (2 / c₁) ^ (20 : ℕ) ≤ (Nat.ceil ((2 / c₁) ^ (20 : ℕ)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((2 / c₁) ^ (20 : ℕ)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 / c₁) ^ (20 : ℕ)) ≤ N)
      linarith
    have h2c_le : 2 / c₁ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
      have h1 : ((2 / c₁) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) :=
        Real.rpow_le_rpow (by positivity) hNge_pow (by norm_num)
      have h2 : ((2 / c₁) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) = 2 / c₁ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hsplit : (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) =
        (N : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have hpow_le : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ c₁ * ((N : ℝ) ^ ((1 : ℝ) / 10) / 2) := by
      have hmul : (2 / c₁) * (N : ℝ) ^ ((1 : ℝ) / 20) ≤
          (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_right h2c_le (Real.rpow_nonneg hNpos.le _)
      rw [hsplit] at hmul
      have hmul2 : c₁ / 2 * ((2 / c₁) * (N : ℝ) ^ ((1 : ℝ) / 20)) ≤
          c₁ / 2 * (N : ℝ) ^ ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      have hsimp1 : c₁ / 2 * ((2 / c₁) * (N : ℝ) ^ ((1 : ℝ) / 20)) =
          (N : ℝ) ^ ((1 : ℝ) / 20) := by
        field_simp
      have _ : c₁ / 2 * (N : ℝ) ^ ((1 : ℝ) / 10) =
          c₁ * ((N : ℝ) ^ ((1 : ℝ) / 10) / 2) := by ring
      linarith
    have hcs : c₁ * ((N : ℝ) ^ ((1 : ℝ) / 10) / 2) ≤ c₁ * (s : ℝ) :=
      mul_le_mul_of_nonneg_left hshalf hc₁.le
    linarith
  · let μ' := μ.pushforward πA πB
    obtain ⟨A', B', hmono', hpos', hlog'⟩ := hupper s hs2 μ'
    refine ⟨πA ⁻¹' A', πB ⁻¹' B', isMonochromaticRectangle_preimage hmono' πA πB, ?_, ?_⟩
    · rwa [μ.rectWeight_preimage_eq_pushforward πA πB A' B']
    · rw [μ.rectWeight_preimage_eq_pushforward πA πB A' B']
      have hsN : (s : ℝ) ≤ (N : ℝ) := by
        have : s ≤ N := le_trans (Nat.le_self_pow (by norm_num : 10 ≠ 0) s) hs10
        exact_mod_cast this
      have hspos : (0 : ℝ) < (s : ℝ) := by
        have : 0 < s := by omega
        exact_mod_cast this
      have hlogs_nonneg : 0 ≤ Real.logb 2 (s : ℝ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ s))
      have hlogs_le : Real.logb 2 (s : ℝ) ≤ Real.logb 2 (N : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two hspos hsN
      have hsq : (Real.logb 2 (s : ℝ)) ^ 2 ≤ (Real.logb 2 (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogs_nonneg hlogs_le 2
      exact hlog'.trans (mul_le_mul_of_nonneg_left hsq hC.le)

/-- **Theorem 3 (polylog exponent form)**: For all sufficiently large `N`, there exists a total
boolean function `F : {0, 1}^N × {0, 1}^N → {0, 1}` with `P^{NPcc}(F) ≥ N^α` (`α > 0`) such that
every product distribution `μ` admits a monochromatic rectangle `A × B` with
`log₂(1 / μ(A × B)) ≤ (log₂ N)^3`. -/
theorem theorem3_product_method_failure_polylog :
    ∃ (N₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∃ F : (Fin N → Bool) → (Fin N → Bool) → Bool,
        (N : ℝ) ^ α ≤ (pnpcc F : ℝ) ∧
        ∀ μ : ProductDist (Fin N → Bool) (Fin N → Bool),
          ∃ (A B : Set (Fin N → Bool)),
            PaperLib.Communication.IsMonochromaticRectangle F A B ∧
            0 < μ.rectWeight A B ∧
            Real.logb 2 (1 / μ.rectWeight A B) ≤ (Real.logb 2 N) ^ (3 : ℕ) := by
  obtain ⟨N₀, α, C, hα, _hC, hmain⟩ := theorem3_product_method_failure
  set K : ℕ := max 2 (Nat.ceil C)
  refine ⟨max N₀ (2 ^ K), α, hα, fun N hN => ?_⟩
  have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNK : 2 ^ K ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨F, hlow, hup⟩ := hmain N hN₀
  refine ⟨F, hlow, fun μ => ?_⟩
  obtain ⟨A, B, hmono, hpos, hlog⟩ := hup μ
  refine ⟨A, B, hmono, hpos, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos K) hNK
    exact_mod_cast this
  have hC_le_log : C ≤ Real.logb 2 (N : ℝ) := by
    have hCK : C ≤ (K : ℝ) := le_trans (Nat.le_ceil C) (by exact_mod_cast le_max_right 2 _)
    have hK_le : (K : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hNpos, Real.rpow_natCast]
      exact_mod_cast hNK
    linarith
  have hlog_sq : C * (Real.logb 2 (N : ℝ)) ^ 2 ≤ (Real.logb 2 (N : ℝ)) ^ (3 : ℕ) := by
    have h1 := mul_le_mul_of_nonneg_right hC_le_log (sq_nonneg (Real.logb 2 (N : ℝ)))
    calc C * (Real.logb 2 (N : ℝ)) ^ 2
        ≤ Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 := h1
      _ = (Real.logb 2 (N : ℝ)) ^ (3 : ℕ) := by ring
  exact hlog.trans hlog_sq

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Unconditional non-degenerate witness for `ProductDist`: the uniform product distribution on
`{0, 1}^2 × {0, 1}^2` gives weight `1 / 4` to the non-trivial rectangle where the first bit on
each side is `true`. -/
theorem witness_productDist_nondeg :
    ∃ (μ : ProductDist (Fin 2 → Bool) (Fin 2 → Bool))
      (A B : Set (Fin 2 → Bool)),
      0 < μ.rectWeight A B ∧ μ.rectWeight A B < 1 := by
  let μ : ProductDist (Fin 2 → Bool) (Fin 2 → Bool) :=
    { left := fun _ => (1 : ℝ) / 4
      right := fun _ => (1 : ℝ) / 4
      left_nonneg := fun _ => by norm_num
      right_nonneg := fun _ => by norm_num
      left_sum := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        norm_num
      right_sum := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        norm_num }
  let A : Set (Fin 2 → Bool) := {x | x 0 = true}
  have hcard : (Finset.univ.filter (fun x : Fin 2 → Bool => x 0 = true)).card = 2 := by decide
  have hA : μ.leftWeight A = (1 : ℝ) / 2 := by
    rw [μ.leftWeight_eq_sum A, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [A, Set.mem_ofPred_eq]
    rw [hcard]
    norm_num
  have hR : μ.rightWeight A = (1 : ℝ) / 2 := by
    rw [μ.rightWeight_eq_sum A, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [A, Set.mem_ofPred_eq]
    rw [hcard]
    norm_num
  refine ⟨μ, A, A, ?_, ?_⟩
  · rw [μ.rectWeight_eq_mul, hA, hR]
    norm_num
  · rw [μ.rectWeight_eq_mul, hA, hR]
    norm_num

/-- Unconditional non-degenerate witness for `IsBlockwiseDense`: the full space `[16]^2` is
`0.9`-dense and has cardinality `256 > 1`. -/
theorem witness_isBlockwiseDense_nondeg :
    ∃ A : Finset (Fin 2 → Fin 16), 1 < A.card ∧ IsBlockwiseDense (0.9 : ℝ) A := by
  refine ⟨Finset.univ, ?_, Finset.univ_nonempty, ?_⟩
  · simp
  · refine Cslib.Communication.Lifting.isDense_univ (by positivity) ?_ Finset.univ
    have h1 : ((16 : ℕ) : ℝ) ^ (0.9 : ℝ) ≤ ((16 : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa using h1

/-- Unconditional non-degenerate witness for the query and communication complexity models:
`uniqueRowOne 2` on `{0, 1}^4` is non-constant with `DL^dt ≥ 2`, `P^{NPdt} ≥ 2`, and its lifted
function on `IND_{16}^4` has `P^{NPcc} ≥ 1` and `DL^cc ≥ 1`. -/
theorem witness_lifting_nondeg :
    2 ≤ dldt (uniqueRowOne 2) ∧
    2 ≤ pnpdt (uniqueRowOne 2) ∧
    1 ≤ dlcc (liftedFun (m := 16) (uniqueRowOne 2)) ∧
    1 ≤ pnpcc (liftedFun (m := 16) (uniqueRowOne 2)) := by
  have hdldt : 2 ≤ dldt (uniqueRowOne 2) := lemma19_dldt_uniqueRowOne 2 (by norm_num)
  have hpnpdt : 2 ≤ pnpdt (uniqueRowOne 2) := le_trans hdldt (dldt_le_pnpdt (uniqueRowOne 2))
  have hdlcc : 1 ≤ dlcc (liftedFun (m := 16) (uniqueRowOne 2)) := by
    by_contra hlt
    have h0 : dlcc (liftedFun (m := 16) (uniqueRowOne 2)) = 0 := by omega
    have hdl := hasRectangleDLOn_dlcc (liftedFun (m := 16) (uniqueRowOne 2))
    rw [h0] at hdl
    obtain ⟨L, hLe⟩ := (hasRectangleDLOn_iff _ _ _).1 hdl
    let x₀ : Fin 4 → Fin 16 := fun _ => 0
    let y₀ : Fin 4 → Fin 16 → Bool := fun _ _ => false
    let y₁ : Fin 4 → Fin 16 → Bool := fun i _ => decide (i = 0 ∨ i = 2)
    have hidx : L.firstIdx x₀ y₀ = L.firstIdx x₀ y₁ := Fin.ext (by omega)
    have heq : liftedFun (m := 16) (uniqueRowOne 2) x₀ y₀ =
        liftedFun (m := 16) (uniqueRowOne 2) x₀ y₁ := by
      rw [← hLe x₀ y₀ (Set.mem_univ _), ← hLe x₀ y₁ (Set.mem_univ _),
        RectangleDL.eval_eq_label_firstIdx, RectangleDL.eval_eq_label_firstIdx, hidx]
    have hfalse : liftedFun (m := 16) (uniqueRowOne 2) x₀ y₀ = false := by decide
    have htrue : liftedFun (m := 16) (uniqueRowOne 2) x₀ y₁ = true := by decide
    rw [hfalse, htrue] at heq
    exact Bool.false_ne_true heq
  have hpnpcc : 1 ≤ pnpcc (liftedFun (m := 16) (uniqueRowOne 2)) := by
    have := dlcc_le_two_mul_pnpcc (liftedFun (m := 16) (uniqueRowOne 2))
    omega
  exact ⟨hdldt, hpnpdt, hdlcc, hpnpcc⟩

end Papers.lipics_ccc_2017_12
