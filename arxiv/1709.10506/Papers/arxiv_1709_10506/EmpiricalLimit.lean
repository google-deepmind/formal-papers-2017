module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1709_10506.EmpiricalConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Almost-Sure Convergence of Local Empirical Averages for Finite Starts

Formalizes (under standard Lean axioms) Corollary 6.1 (`\label{cor:totti}`) and Lemma 6.2
(`\label{lema:rfunclema}`) of `arXiv:1709.10506`:

1. **Block oscillation and Cauchy property (`Corollary 6.1`)**:
   - `claim_oscillation_empiricalMeasure_uniform`: uniform `4 / n^4` tail bound on the
     oscillation of `P̂_m ψ` across `{n, ..., n^2}` for `p ∈ [p₀, 1]`.
   - `ae_cauchySeq_empiricalMeasure_of_isFiniteBGRW`: almost-sure Cauchyness of `{P̂_n ψ}_{n ∈ ℕ}`
     via Borel–Cantelli and dyadic telescoping `m^{2^j}`.
2. **Deterministic constant limit (`Lemma 6.2`)**:
   - `limitLocalAvg`: canonical constant `ℳ_p ψ` (the almost-sure empirical limit starting from
     `rootTreeClass`, or `0` when no such constant exists).
   - `ae_empiricalMeasure_tendsto_limitLocalAvg_of_isFiniteBGRW` and
     `ae_empiricalMeasure_tendsto_limitLocalAvg_dirac_of_isFiniteTree`: for any bounded `r`-local
     function `ψ` and any finite initial rooted tree, `P̂_n ψ → ℳ_p ψ` almost surely.

## Source correspondence

- `finiteinfinite.tex` (`arXiv:1709.10506`, §6.2 & §6.6,
  lines 101–102, 646–799): Corollary 6.1 (`\label{cor:totti}`),
  Lemma 6.2 (`\label{lema:rfunclema}`).
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Pointwise-in-`n` Ray Concentration and Block Oscillation Claim (`Corollary 6.1`) -/

private lemma exists_u_mul_pow_le_exp_mul {m : ℕ} (hm : 1 ≤ m) {A γ : ℝ} (hγ : 0 < γ) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → A * u ^ m ≤ Real.exp (γ * u) := by
  let A' : ℝ := max A 1
  have hA' : 1 ≤ A' := le_max_right A 1
  let K : ℝ := 2 * (m : ℝ) / γ
  have hK : 0 < K := by positivity
  let B : ℝ := A' * K ^ m
  have hB : 0 < B := by positivity
  let M : ℝ := max B 1
  have hM : 1 ≤ M := le_max_right B 1
  refine ⟨max 1 ((2 / γ) * Real.log M), le_max_left _ _, fun u hu ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu_nn : 0 ≤ u := by linarith
  have hu_log : (2 / γ) * Real.log M ≤ u := (le_max_right _ _).trans hu
  have hlogM_le : Real.log M ≤ (γ / 2) * u := by
    have hmul := mul_le_mul_of_nonneg_left hu_log (by positivity : 0 ≤ γ / 2)
    have heq : (γ / 2) * ((2 / γ) * Real.log M) = Real.log M := by field_simp [hγ.ne']
    linarith
  have hM_exp : M ≤ Real.exp ((γ / 2) * u) := by
    rw [← Real.exp_log (by positivity : 0 < M)]
    exact Real.exp_le_exp.mpr hlogM_le
  let y : ℝ := (γ / 2) * u / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hy_nn : 0 ≤ y := by positivity
  have hy_exp : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hy_pow : y ^ m ≤ Real.exp ((γ / 2) * u) := by
    calc y ^ m ≤ (Real.exp y) ^ m := pow_le_pow_left₀ hy_nn hy_exp m
      _ = Real.exp ((m : ℝ) * y) := (Real.exp_nat_mul y m).symm
      _ = Real.exp ((γ / 2) * u) := by
          congr 1; dsimp only [y]; field_simp [hm_pos.ne']
  have hy_eq : K * y = u := by dsimp only [K, y]; field_simp [hγ.ne', hm_pos.ne']
  have hu_pow : u ^ m ≤ K ^ m * Real.exp ((γ / 2) * u) := by
    calc u ^ m = (K * y) ^ m := by rw [hy_eq]
      _ = K ^ m * y ^ m := mul_pow K y m
      _ ≤ K ^ m * Real.exp ((γ / 2) * u) := mul_le_mul_of_nonneg_left hy_pow (by positivity)
  have hA_le : A ≤ A' := le_max_left A 1
  have hB_le : B ≤ M := le_max_left B 1
  calc A * u ^ m ≤ A' * u ^ m := mul_le_mul_of_nonneg_right hA_le (pow_nonneg hu_nn m)
    _ ≤ A' * (K ^ m * Real.exp ((γ / 2) * u)) := mul_le_mul_of_nonneg_left hu_pow (by positivity)
    _ = B * Real.exp ((γ / 2) * u) := by dsimp only [B]; ring
    _ ≤ M * Real.exp ((γ / 2) * u) := mul_le_mul_of_nonneg_right hB_le (Real.exp_pos _).le
    _ ≤ Real.exp ((γ / 2) * u) * Real.exp ((γ / 2) * u) :=
        mul_le_mul_of_nonneg_right hM_exp (Real.exp_pos _).le
    _ = Real.exp (γ * u) := by rw [← Real.exp_add]; congr 1; ring

private lemma measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    (P : Measure α) (s : Finset ι) (A : ι → Set α) :
    P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma exists_meErrBound_le_threshold {p₀ C α C₁ β₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1)
    (hα : 0 < α) (hC₁ : 0 < C₁) (hβ₁ : 0 < β₁)
    (hray : ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 → ∀ (r n : ℕ), rayHitProb p r n ≤ C₁ * Real.exp (-β₁ * r))
    (s₀ : BGRWState) (r₀ : ℕ) :
    ∃ u₁ : ℝ, 1 ≤ u₁ ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 → ∀ {n m : ℕ}, 16 ≤ n → n ≤ m →
      u₁ ≤ Real.log (n : ℝ) →
        let u := Real.log (n : ℝ)
        let q := Nat.sqrt n + 1
        let c₀ := Real.log (2 / p₀)
        let r := Nat.floor (u / (8 * c₀))
        let ε := 1 / (6 * u)
        r₀ ≤ r ∧ 1 ≤ q ∧ q < m ∧ 0 < ε ∧
          ε + 2 * (q : ℝ) / (m : ℝ) + meErrBound C α p s₀ r q ≤ 1 / (2 * u) := by
  let c₀ : ℝ := Real.log (2 / p₀)
  have hc₀_ge : Real.log 2 ≤ c₀ := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hp₀]; linarith)
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (Real.log_pos one_lt_two) hc₀_ge
  let γ₁ : ℝ := β₁ / (8 * c₀)
  have hγ₁ : 0 < γ₁ := by positivity
  let A₁ : ℝ := 72 * (4 * C₁ * Real.exp β₁)
  obtain ⟨ua, hua, hdom₁⟩ := exists_u_mul_pow_le_exp_mul (m := 1) le_rfl (A := A₁) hγ₁
  obtain ⟨ub, hub, hdom₂⟩ := exists_u_mul_pow_le_exp_mul (m := 1) le_rfl (A := (24 : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨uc, huc, hdom₃⟩ := exists_u_mul_pow_le_exp_mul (m := 1) le_rfl (A := (18 : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 2)
  let K₁ : ℝ := 19 / (2 * α)
  let K₂ : ℝ := (Real.log (4 + (s₀.verts.ncard : ℝ)) + 17 * Real.log 2 +
    α * (s₀.maxDeg : ℝ) * |Real.log C|) / α + 1
  let Kr : ℝ := 1 / (8 * c₀)
  let A_me : ℝ := 18 * (Kr * (K₁ + K₂))
  obtain ⟨ud, hud, hdom₄⟩ := exists_u_mul_pow_le_exp_mul (m := 3) (by omega) (A := A_me)
    (by norm_num : (0 : ℝ) < 1 / 4)
  let u_thr : ℝ := max (max (max ua ub) (max uc ud)) (max 1 (8 * c₀ * ((r₀ + 1 : ℕ) : ℝ)))
  refine ⟨u_thr, (le_max_left 1 _).trans (le_max_right _ _),
    fun {p} hp_ge hp1 {n m} hn16 hnm hu_ge ↦ ?_⟩
  have hp0 : 0 < p := hp₀.trans_le hp_ge
  let u : ℝ := Real.log (n : ℝ)
  let q : ℕ := Nat.sqrt n + 1
  let r : ℕ := Nat.floor (u / (8 * c₀))
  let ε : ℝ := 1 / (6 * u)
  have hu1 : 1 ≤ u := ((le_max_left 1 _).trans (le_max_right _ _)).trans hu_ge
  have hu_pos : 0 < u := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_u : Real.exp u = (n : ℝ) := Real.exp_log hn_pos
  have hexp_half : Real.exp (u / 2) = Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (Real.exp_pos (u / 2)).le, ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (u / 2) = u by ring, hexp_u]
  have hq_ge1 : 1 ≤ q := by omega
  have hq_lt_n : q < n := by
    have hsq_ge : 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hsq_le : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h1 : Nat.sqrt n + 1 < Nat.sqrt n * Nat.sqrt n := by nlinarith
    omega
  have hqm : q < m := lt_of_lt_of_le hq_lt_n hnm
  have hq_le_exp : (q : ℝ) ≤ 2 * Real.exp (u / 2) := by
    rw [hexp_half]
    have hsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    have h1_le : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ^ 2 ≤ n))
    dsimp only [q]
    push_cast
    linarith
  have hn_lt_q2 : (n : ℝ) < (q : ℝ) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have hq_inv_le_exp : 1 / (q : ℝ) ≤ Real.exp (-u / 2) := by
    rw [show -u / 2 = -(u / 2) by ring, Real.exp_neg, hexp_half, ← one_div]
    have hsqrt_lt : Real.sqrt (n : ℝ) < (q : ℝ) := (Real.sqrt_lt' (by positivity)).mpr hn_lt_q2
    exact (one_div_le_one_div (by positivity) (Real.sqrt_pos.mpr hn_pos)).mpr hsqrt_lt.le
  have hr_ge : r₀ + 1 ≤ r := Nat.le_floor <| by
    rw [le_div_iff₀ (by positivity)]
    have h5 := ((le_max_right (1 : ℝ) _).trans (le_max_right _ _)).trans hu_ge
    linarith
  have hr0_le : r₀ ≤ r := by omega
  have hr_le : (r : ℝ) ≤ Kr * u :=
    (Nat.floor_le (div_nonneg hu_pos.le (by positivity))).trans_eq (by dsimp only [Kr]; ring)
  have h2p_exp : (2 / p) ^ (2 * r) ≤ Real.exp (u / 4) := by
    have hpow_le : (2 / p) ^ (2 * r) ≤ (2 / p₀) ^ (2 * r) :=
      pow_le_pow_left₀ (by positivity) (by gcongr) (2 * r)
    have h2p0_eq : 2 / p₀ = Real.exp c₀ := (Real.exp_log (by positivity)).symm
    rw [h2p0_eq, ← Real.exp_nat_mul] at hpow_le
    refine hpow_le.trans (Real.exp_le_exp.mpr ?_)
    have hf : (r : ℝ) ≤ u / (8 * c₀) := Nat.floor_le (div_nonneg hu_pos.le (by positivity))
    have h1 : (r : ℝ) * c₀ ≤ u / 8 := by
      have := mul_le_mul_of_nonneg_right hf hc₀_pos.le
      have heq : (u / (8 * c₀)) * c₀ = u / 8 := by field_simp [hc₀_pos.ne']
      linarith
    push_cast
    linarith
  have h_two_q_m : 2 * (q : ℝ) / (m : ℝ) ≤ 1 / (6 * u) := by
    have hm_ge_n : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hub_le : ub ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans hu_ge))
    have h24 : 24 * u ≤ Real.exp (u / 2) := by
      have := hdom₂ u hub_le
      rw [pow_one, show (1 / 2 : ℝ) * u = u / 2 by ring] at this
      exact this
    have hexp_sub : Real.exp (u / 2) / Real.exp u = (Real.exp (u / 2))⁻¹ := by
      have : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      have hne : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]
    calc 2 * (q : ℝ) / (m : ℝ)
        ≤ 2 * (q : ℝ) / (n : ℝ) := div_le_div_of_nonneg_left (by positivity) hn_pos hm_ge_n
      _ ≤ 2 * (2 * Real.exp (u / 2)) / Real.exp u := by
          rw [hexp_u]
          exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      _ = 4 * (Real.exp (u / 2))⁻¹ := by
          rw [show 2 * (2 * Real.exp (u / 2)) / Real.exp u =
            4 * (Real.exp (u / 2) / Real.exp u) by ring, hexp_sub]
      _ ≤ 4 * (24 * u)⁻¹ := by gcongr
      _ = 1 / (6 * u) := by field_simp [hu_pos.ne']; ring
  have h_ray_term : 4 * rayHitProb p r q ≤ 1 / (18 * u) := by
    have hua_le : ua ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans hu_ge))
    have hdom := hdom₁ u hua_le
    rw [pow_one] at hdom
    have hfloor_gt : u / (8 * c₀) - 1 < (r : ℝ) := by
      have hlt := Nat.lt_floor_add_one (u / (8 * c₀))
      change u / (8 * c₀) < (r : ℝ) + 1 at hlt
      linarith
    have hhit := hray hp_ge hp1 r q
    have hexp_bd : Real.exp (-β₁ * (r : ℝ)) ≤ Real.exp β₁ * Real.exp (-γ₁ * u) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : -β₁ * (r : ℝ) ≤ -β₁ * (u / (8 * c₀) - 1) := by
        have := mul_le_mul_of_nonneg_left hfloor_gt.le hβ₁.le
        linarith
      have h2 : -β₁ * (u / (8 * c₀) - 1) = β₁ + (-γ₁ * u) := by dsimp only [γ₁]; ring
      nlinarith [hβ₁]
    calc 4 * rayHitProb p r q
        ≤ 4 * (C₁ * Real.exp (-β₁ * (r : ℝ))) := mul_le_mul_of_nonneg_left hhit (by norm_num)
      _ ≤ (4 * C₁ * Real.exp β₁) * Real.exp (-γ₁ * u) := by
          have := mul_le_mul_of_nonneg_left hexp_bd (by positivity : 0 ≤ 4 * C₁)
          linarith
      _ = (A₁ / 72) * (Real.exp (γ₁ * u))⁻¹ := by
          dsimp only [A₁]
          rw [show -γ₁ * u = -(γ₁ * u) by ring, Real.exp_neg]
          ring
      _ ≤ (A₁ / 72) * (A₁ * u)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
          simpa [pow_one] using hdom
      _ = 1 / (72 * u) := by
          have hA₁_ne : A₁ ≠ 0 := by dsimp only [A₁]; positivity
          field_simp [hA₁_ne, hu_pos.ne']
      _ ≤ 1 / (18 * u) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h_q_inv_term : 1 / (q : ℝ) ≤ 1 / (18 * u) := by
    have huc_le : uc ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans hu_ge))
    have h18 := hdom₃ u huc_le
    rw [pow_one] at h18
    calc 1 / (q : ℝ) ≤ Real.exp (-u / 2) := hq_inv_le_exp
      _ = (Real.exp ((1 / 2 : ℝ) * u))⁻¹ := by
          rw [show -u / 2 = -((1 / 2 : ℝ) * u) by ring, Real.exp_neg]
      _ ≤ (18 * u)⁻¹ := inv_anti₀ (by positivity) h18
      _ = 1 / (18 * u) := (one_div _).symm
  have h_mid_term : ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) *
      (⌈(Real.log (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) + 17 * Real.log (q : ℝ) +
        α * (s₀.maxDeg : ℝ) * Real.log C) / α⌉₊ : ℝ) ≤ 1 / (18 * u) := by
    have hlog_2q : Real.log (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) ≤
        Real.log (4 + (s₀.verts.ncard : ℝ)) + u := by
      have hsum_le : 2 * (q : ℝ) + (s₀.verts.ncard : ℝ) ≤
          (4 + (s₀.verts.ncard : ℝ)) * Real.exp u := by
        have hexp_half_le : Real.exp (u / 2) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
        have h1_le_exp : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu_pos.le
        have h2q : 2 * (q : ℝ) ≤ 4 * Real.exp u := by linarith
        have hV : (s₀.verts.ncard : ℝ) ≤ (s₀.verts.ncard : ℝ) * Real.exp u :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) h1_le_exp
        nlinarith
      calc Real.log (2 * (q : ℝ) + (s₀.verts.ncard : ℝ))
          ≤ Real.log ((4 + (s₀.verts.ncard : ℝ)) * Real.exp u) :=
            Real.log_le_log (by positivity) hsum_le
        _ = Real.log (4 + (s₀.verts.ncard : ℝ)) + Real.log (Real.exp u) :=
            Real.log_mul (by positivity) (Real.exp_pos _).ne'
        _ = Real.log (4 + (s₀.verts.ncard : ℝ)) + u := by rw [Real.log_exp]
    have hlog_q : Real.log (q : ℝ) ≤ Real.log 2 + u / 2 := by
      calc Real.log (q : ℝ) ≤ Real.log (2 * Real.exp (u / 2)) :=
            Real.log_le_log (by positivity) hq_le_exp
        _ = Real.log 2 + Real.log (Real.exp (u / 2)) :=
            Real.log_mul (by norm_num) (Real.exp_pos _).ne'
        _ = Real.log 2 + u / 2 := by rw [Real.log_exp]
    let Y : ℝ := (Real.log (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) + 17 * Real.log (q : ℝ) +
      α * (s₀.maxDeg : ℝ) * Real.log C) / α
    have hY_le : Y ≤ K₁ * u + (K₂ - 1) := by
      have hC_term : α * (s₀.maxDeg : ℝ) * Real.log C ≤ α * (s₀.maxDeg : ℝ) * |Real.log C| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have hnum : Real.log (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) + 17 * Real.log (q : ℝ) +
          α * (s₀.maxDeg : ℝ) * Real.log C ≤
          (19 / 2) * u + (Real.log (4 + (s₀.verts.ncard : ℝ)) + 17 * Real.log 2 +
            α * (s₀.maxDeg : ℝ) * |Real.log C|) := by
        linarith
      dsimp only [Y, K₁, K₂]
      refine (div_le_div_of_nonneg_right hnum hα.le).trans_eq ?_
      field_simp [hα.ne']
      ring
    have hceil_le : (⌈Y⌉₊ : ℝ) ≤ K₁ * u + K₂ := by
      have hK_nn : 0 ≤ K₁ * u + K₂ := by
        have hnc : (0 : ℝ) ≤ (s₀.verts.ncard : ℝ) := Nat.cast_nonneg s₀.verts.ncard
        have : 0 ≤ Real.log (4 + (s₀.verts.ncard : ℝ)) := Real.log_nonneg (by linarith)
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        dsimp only [K₁, K₂]
        positivity
      by_cases hY0 : 0 ≤ Y
      · exact (Nat.ceil_lt_add_one hY0).le.trans (by linarith)
      · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hY0), Nat.cast_zero]
        exact hK_nn
    have hcoeff : (r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r)) ≤
        Kr * u * Real.exp (-u / 4) := by
      have heq_mul : (r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r)) =
          (r : ℝ) * (2 / p) ^ (2 * r) * (1 / (q : ℝ)) := by
        rw [div_pow]
        field_simp [(by positivity : (q : ℝ) ≠ 0), hp0.ne']
      rw [heq_mul]
      have hprod1 : (r : ℝ) * (2 / p) ^ (2 * r) ≤ (Kr * u) * Real.exp (u / 4) :=
        mul_le_mul hr_le h2p_exp (by positivity) (by dsimp only [Kr]; positivity)
      have hprod2 := mul_le_mul hprod1 hq_inv_le_exp (by positivity)
        (by dsimp only [Kr]; positivity)
      refine hprod2.trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hud_le : ud ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans hu_ge))
    have hdom4 := hdom₄ u hud_le
    have hK_poly : K₁ * u + K₂ ≤ (K₁ + K₂) * u := by
      have hK₂_nn : 0 ≤ K₂ := by
        have hnc : (0 : ℝ) ≤ (s₀.verts.ncard : ℝ) := Nat.cast_nonneg s₀.verts.ncard
        have : 0 ≤ Real.log (4 + (s₀.verts.ncard : ℝ)) := Real.log_nonneg (by linarith)
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        dsimp only [K₂]
        positivity
      have hK₂_u : K₂ ≤ K₂ * u := le_mul_of_one_le_right hK₂_nn hu1
      linarith
    change ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (⌈Y⌉₊ : ℝ) ≤ 1 / (18 * u)
    calc ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (⌈Y⌉₊ : ℝ)
        ≤ (Kr * u * Real.exp (-u / 4)) * (K₁ * u + K₂) :=
          mul_le_mul hcoeff hceil_le (Nat.cast_nonneg _) (by positivity)
      _ ≤ (Kr * u * Real.exp (-u / 4)) * ((K₁ + K₂) * u) :=
          mul_le_mul_of_nonneg_left hK_poly (by positivity)
      _ = (A_me / 18) * (u ^ 2 * Real.exp (-u / 4)) := by dsimp only [A_me]; ring
      _ = (A_me * u ^ 3) * (18 * u * Real.exp (u / 4))⁻¹ := by
          rw [show -u / 4 = -(u / 4) by ring, Real.exp_neg]
          field_simp [(Real.exp_pos (u / 4)).ne', hu_pos.ne']
      _ ≤ Real.exp ((1 / 4 : ℝ) * u) * (18 * u * Real.exp (u / 4))⁻¹ :=
          mul_le_mul_of_nonneg_right hdom4 (by positivity)
      _ = 1 / (18 * u) := by
          rw [show (1 / 4 : ℝ) * u = u / 4 by ring]
          field_simp [(Real.exp_pos (u / 4)).ne', hu_pos.ne']
  have hme_le : meErrBound C α p s₀ r q ≤ 1 / (6 * u) := by
    rw [meErrBound_def]
    have htri : 1 / (18 * u) + 1 / (18 * u) + 1 / (18 * u) = 1 / (6 * u) := by
      field_simp [hu_pos.ne']; ring
    linarith
  have htri2 : 1 / (6 * u) + 1 / (6 * u) + 1 / (6 * u) = 1 / (2 * u) := by
    field_simp [hu_pos.ne']; ring
  refine ⟨hr0_le, hq_ge1, hqm, by positivity, ?_⟩
  change ε + 2 * (q : ℝ) / (m : ℝ) + meErrBound C α p s₀ r q ≤ 1 / (2 * u)
  linarith

private lemma exists_azuma_tail_le_threshold :
    ∃ u₂ : ℝ, 1 ≤ u₂ ∧ ∀ {n m : ℕ}, 16 ≤ n → n ≤ m → u₂ ≤ Real.log (n : ℝ) →
      let u := Real.log (n : ℝ)
      let q := Nat.sqrt n + 1
      let ε := 1 / (6 * u)
      2 * Real.exp (-ε ^ 2 * ((m / q : ℕ) : ℝ) / 32) + 1 / (q : ℝ) ^ 16 ≤ 2 / (n : ℝ) ^ 8 := by
  let A_az : ℝ := 4608 * (8 + Real.log 2)
  obtain ⟨u₅, hu₅, hdom₅⟩ := exists_u_mul_pow_le_exp_mul (m := 3) (by omega) (A := A_az)
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨u₅, hu₅, fun {n m} hn16 hnm hu_ge ↦ ?_⟩
  let u := Real.log (n : ℝ)
  let q := Nat.sqrt n + 1
  let ε := 1 / (6 * u)
  have hu1 : 1 ≤ u := hu₅.trans hu_ge
  have hu_pos : 0 < u := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_ge1 : 1 ≤ q := by omega
  have hexp_u : Real.exp u = (n : ℝ) := Real.exp_log hn_pos
  have hexp_half : Real.exp (u / 2) = Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (Real.exp_pos (u / 2)).le, ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (u / 2) = u by ring, hexp_u]
  have hq_le_exp : (q : ℝ) ≤ 2 * Real.exp (u / 2) := by
    rw [hexp_half]
    have hsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    have h1_le : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ^ 2 ≤ n))
    dsimp only [q]
    push_cast
    linarith
  have hn_lt_q2 : (n : ℝ) < (q : ℝ) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have hq16_inv : 1 / (q : ℝ) ^ 16 ≤ 1 / (n : ℝ) ^ 8 := by
    have hpow : (n : ℝ) ^ 8 ≤ (q : ℝ) ^ 16 := by
      calc (n : ℝ) ^ 8 ≤ ((q : ℝ) ^ 2) ^ 8 := pow_le_pow_left₀ hn_pos.le hn_lt_q2.le 8
        _ = (q : ℝ) ^ 16 := by ring
    exact one_div_le_one_div_of_le (pow_pos hn_pos 8) hpow
  have hdiv_ge : Real.exp (u / 2) / 4 ≤ ((m / q : ℕ) : ℝ) := by
    have hnq_le : n / q ≤ m / q := Nat.div_le_div_right hnm
    have h1 : (n : ℝ) < ((n / q + 1 : ℕ) : ℝ) * (q : ℝ) := by
      have hlt : n < (n / q + 1) * q := by
        have hd := Nat.div_add_mod n q
        have hm := Nat.mod_lt n hq_ge1
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / q) q]
        omega
      exact_mod_cast hlt
    have hdiv_n : (n : ℝ) / (q : ℝ) - 1 < ((n / q : ℕ) : ℝ) := by
      have h1' : (n : ℝ) < (((n / q : ℕ) : ℝ) + 1) * (q : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using h1
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (q : ℝ))).mpr h1'
      linarith
    have hsq4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hn16)
    have hn_q_ge : Real.sqrt (n : ℝ) / 2 ≤ (n : ℝ) / (q : ℝ) := by
      have hq_r : (q : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by rwa [← hexp_half]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc Real.sqrt (n : ℝ) * (q : ℝ)
          ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hq_r (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = (n : ℝ) * 2 := by ring
    have hm_r : ((n / q : ℕ) : ℝ) ≤ ((m / q : ℕ) : ℝ) := by exact_mod_cast hnq_le
    rw [hexp_half]
    linarith
  have hexp_ge : 8 * u + Real.log 2 ≤ ε ^ 2 * ((m / q : ℕ) : ℝ) / 32 := by
    have hdom5 := hdom₅ u hu_ge
    have h8 : (8 * u + Real.log 2) * (4608 * u ^ 2) ≤ Real.exp (u / 2) := by
      have hlin_u : 8 * u + Real.log 2 ≤ (8 + Real.log 2) * u := by
        have hlog_le : Real.log 2 ≤ Real.log 2 * u :=
          le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hu1
        linarith
      calc (8 * u + Real.log 2) * (4608 * u ^ 2)
          ≤ ((8 + Real.log 2) * u) * (4608 * u ^ 2) :=
            mul_le_mul_of_nonneg_right hlin_u (by positivity)
        _ = A_az * u ^ 3 := by dsimp only [A_az]; ring
        _ ≤ Real.exp ((1 / 2 : ℝ) * u) := hdom5
        _ = Real.exp (u / 2) := by ring_nf
    have hmul : (8 * u + Real.log 2) ≤ Real.exp (u / 2) / (4608 * u ^ 2) :=
      (le_div_iff₀ (by positivity : 0 < 4608 * u ^ 2)).mpr h8
    calc 8 * u + Real.log 2
        ≤ Real.exp (u / 2) / (4608 * u ^ 2) := hmul
      _ = (1152 * u ^ 2)⁻¹ * (Real.exp (u / 2) / 4) := by ring
      _ ≤ (1152 * u ^ 2)⁻¹ * ((m / q : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
      _ = ε ^ 2 * ((m / q : ℕ) : ℝ) / 32 := by
          dsimp only [ε]; field_simp [hu_pos.ne']; ring
  have hpow_n8 : 1 / (n : ℝ) ^ 8 = Real.exp (-8 * u) := by
    rw [← hexp_u, ← Real.exp_nat_mul]
    push_cast
    rw [show -8 * u = -(8 * u) by ring, Real.exp_neg, one_div]
  have h_azuma_le : 2 * Real.exp (-ε ^ 2 * ((m / q : ℕ) : ℝ) / 32) ≤ 1 / (n : ℝ) ^ 8 := by
    calc 2 * Real.exp (-ε ^ 2 * ((m / q : ℕ) : ℝ) / 32)
        = Real.exp (Real.log 2) * Real.exp (-ε ^ 2 * ((m / q : ℕ) : ℝ) / 32) := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 2 + (-ε ^ 2 * ((m / q : ℕ) : ℝ) / 32)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-8 * u) := Real.exp_le_exp.mpr (by linarith only [hexp_ge])
      _ = 1 / (n : ℝ) ^ 8 := hpow_n8.symm
  calc 2 * Real.exp (-ε ^ 2 * ((m / q : ℕ) : ℝ) / 32) + 1 / (q : ℝ) ^ 16
      ≤ 1 / (n : ℝ) ^ 8 + 1 / (n : ℝ) ^ 8 := add_le_add h_azuma_le hq16_inv
    _ = 2 / (n : ℝ) ^ 8 := by ring

private lemma exists_empiricalMeasure_pointwise_ray_le {p₀ : ℝ} (hp₀ : 0 < p₀) (s₀ : BGRWState)
    (hs₀ : IsFiniteBGRW s₀) (r₀ : ℕ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ {ψ : RootedTreeClass → ℝ}, IsRLocal r₀ ψ → (∀ x, |ψ x| ≤ 1) →
        ∀ {n m : ℕ}, n₀ ≤ n → n ≤ m →
          (treeBGRWLaw (Measure.dirac s₀.toTreeClass) p).real
              {ω | 1 / (2 * Real.log (n : ℝ)) <
                |∫ x, ψ x ∂(empiricalMeasure m ω : Measure RootedTreeClass) -
                  ∫ η, (∫ x, ψ x ∂(empiricalMeasure (Nat.sqrt n + 1) η :
                    Measure RootedTreeClass))
                    ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)|} ≤
            2 / (n : ℝ) ^ 8 := by
  by_cases hp₁ : p₀ ≤ 1
  · obtain ⟨C, α, _, hα, hconc⟩ := exists_empiricalMeasure_concentration_uniform hp₀
    obtain ⟨C₁, β₁, hC₁, hβ₁, hray⟩ := rayHitProb_le_exp_uniform hp₀ hp₁
    obtain ⟨u₁, _, hme⟩ := exists_meErrBound_le_threshold hp₀ hp₁ hα hC₁ hβ₁ hray s₀ r₀
    obtain ⟨u₂, _, haz⟩ := exists_azuma_tail_le_threshold
    let u₀ : ℝ := max u₁ u₂
    let n₀ : ℕ := max 16 (Nat.ceil (Real.exp u₀) + 1)
    refine ⟨n₀, by omega, fun {p} hp_ge hp1 {ψ} hψ hB {n m} hnn₀ hnm ↦ ?_⟩
    have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hnn₀
    have hn_gt_exp : Real.exp u₀ < (n : ℝ) := by
      have hceil : Real.exp u₀ ≤ (Nat.ceil (Real.exp u₀) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (Real.exp u₀) + 1 ≤ n := le_trans (le_max_right _ _) hnn₀
      have : ((Nat.ceil (Real.exp u₀) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      push_cast at this
      linarith
    have hu_ge : u₀ ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp u₀]
      exact Real.log_le_log (Real.exp_pos _) hn_gt_exp.le
    obtain ⟨hr0_le, hq_ge1, hqm, hε, hthresh⟩ :=
      hme hp_ge hp1 hn16 hnm ((le_max_left u₁ u₂).trans hu_ge)
    have htail := haz hn16 hnm ((le_max_right u₁ u₂).trans hu_ge)
    set q : ℕ := Nat.sqrt n + 1
    set r : ℕ := Nat.floor (Real.log (n : ℝ) / (8 * Real.log (2 / p₀)))
    set ε : ℝ := 1 / (6 * Real.log (n : ℝ))
    have hψr : IsRLocal r ψ := hψ.mono hr0_le
    have hsub_ev :
        {ω : ℕ → RootedTreeClass | 1 / (2 * Real.log (n : ℝ)) <
          |∫ x, ψ x ∂(empiricalMeasure m ω : Measure RootedTreeClass) -
            ∫ η, (∫ x, ψ x ∂(empiricalMeasure q η : Measure RootedTreeClass))
              ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)|} ⊆
        {ω : ℕ → RootedTreeClass | ε + 2 * (q : ℝ) / (m : ℝ) + meErrBound C α p s₀ r q ≤
          |∫ x, ψ x ∂(empiricalMeasure m ω : Measure RootedTreeClass) -
            ∫ η, (∫ x, ψ x ∂(empiricalMeasure q η : Measure RootedTreeClass))
              ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)|} :=
      fun _ hω ↦ hthresh.trans (le_of_lt hω)
    calc (treeBGRWLaw (Measure.dirac s₀.toTreeClass) p).real
          {ω | 1 / (2 * Real.log (n : ℝ)) <
            |∫ x, ψ x ∂(empiricalMeasure m ω : Measure RootedTreeClass) -
              ∫ η, (∫ x, ψ x ∂(empiricalMeasure q η : Measure RootedTreeClass))
                ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)|}
        ≤ (treeBGRWLaw (Measure.dirac s₀.toTreeClass) p).real
            {ω | ε + 2 * (q : ℝ) / (m : ℝ) + meErrBound C α p s₀ r q ≤
              |∫ x, ψ x ∂(empiricalMeasure m ω : Measure RootedTreeClass) -
                ∫ η, (∫ x, ψ x ∂(empiricalMeasure q η : Measure RootedTreeClass))
                  ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)|} :=
          measureReal_mono hsub_ev (measure_ne_top _ _)
      _ ≤ 2 * Real.exp (-ε ^ 2 * ((m / q : ℕ) : ℝ) / 32) + 1 / (q : ℝ) ^ 16 :=
          hconc hp_ge hp1 s₀ hs₀ r hψr hB hε hq_ge1 hqm
      _ ≤ 2 / (n : ℝ) ^ 8 := htail
  · exact ⟨2, le_rfl, fun {p} hp_ge hp1 ↦ absurd (hp_ge.trans hp1) hp₁⟩

/-- **Corollary 6.1 Claim (`arXiv:1709.10506`, `finiteinfinite.tex:111-114`)**: uniform
`4 / n ^ 4` bound on the block oscillation of `P̂_m ψ` across `{n, ..., n^2}` for `p ∈ [p₀, 1]`. -/
theorem claim_oscillation_empiricalMeasure_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (s₀ : BGRWState)
    (hs₀ : IsFiniteBGRW s₀) (r₀ : ℕ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ {ψ : RootedTreeClass → ℝ}, IsRLocal r₀ ψ → (∀ x, |ψ x| ≤ 1) →
        ∀ {n : ℕ}, n₀ ≤ n →
          (treeBGRWLaw (Measure.dirac s₀.toTreeClass) p).real
              {ω | ∃ m ∈ Finset.Icc n (n ^ 2), ∃ m' ∈ Finset.Icc n (n ^ 2),
                c / Real.log (n : ℝ) <
                  |∫ x, ψ x ∂(empiricalMeasure m ω : Measure RootedTreeClass) -
                    ∫ x, ψ x ∂(empiricalMeasure m' ω : Measure RootedTreeClass)|} ≤
            4 / (n : ℝ) ^ 4 := by
  obtain ⟨n₀, hn₀, hpt⟩ := exists_empiricalMeasure_pointwise_ray_le hp₀ s₀ hs₀ r₀
  refine ⟨n₀, hn₀, 1, one_pos, fun {p} hp_ge hp1 {ψ} hψ hB {n} hnn₀ ↦ ?_⟩
  let P := treeBGRWLaw (Measure.dirac s₀.toTreeClass) p
  let I : Finset ℕ := Finset.Icc n (n ^ 2)
  let rayAvgQ : ℝ := ∫ η, (∫ x, ψ x ∂(empiricalMeasure (Nat.sqrt n + 1) η :
    Measure RootedTreeClass)) ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)
  let B_m (m : ℕ) : Set (ℕ → RootedTreeClass) := {ω | 1 / (2 * Real.log (n : ℝ)) <
    |∫ x, ψ x ∂(empiricalMeasure m ω : Measure RootedTreeClass) - rayAvgQ|}
  let E (mm : ℕ × ℕ) : Set (ℕ → RootedTreeClass) := {ω | 1 / Real.log (n : ℝ) <
    |∫ x, ψ x ∂(empiricalMeasure mm.1 ω : Measure RootedTreeClass) -
      ∫ x, ψ x ∂(empiricalMeasure mm.2 ω : Measure RootedTreeClass)|}
  have heq_set :
      {ω : ℕ → RootedTreeClass | ∃ m ∈ I, ∃ m' ∈ I, 1 / Real.log (n : ℝ) <
        |∫ x, ψ x ∂(empiricalMeasure m ω : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure m' ω : Measure RootedTreeClass)|} =
        ⋃ mm ∈ (I ×ˢ I), E mm := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_product, exists_prop, E]
    exact ⟨fun ⟨m, hm, m', hm', hlt⟩ ↦ ⟨(m, m'), ⟨hm, hm'⟩, hlt⟩,
      fun ⟨⟨m, m'⟩, ⟨hm, hm'⟩, hlt⟩ ↦ ⟨m, hm, m', hm', hlt⟩⟩
  have hpair_le : ∀ mm ∈ (I ×ˢ I), P.real (E mm) ≤ 4 / (n : ℝ) ^ 8 := fun mm hmm ↦ by
    obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hmm
    have hm1_ge : n ≤ mm.1 := (Finset.mem_Icc.mp hm1).1
    have hm2_ge : n ≤ mm.2 := (Finset.mem_Icc.mp hm2).1
    have hsub : E mm ⊆ B_m mm.1 ∪ B_m mm.2 := fun ω hω ↦ by
      by_contra hnot
      simp only [mem_union, not_or, B_m, mem_ofPred_eq, not_lt] at hnot
      have htri := abs_sub_le
        (∫ x, ψ x ∂(empiricalMeasure mm.1 ω : Measure RootedTreeClass))
        rayAvgQ
        (∫ x, ψ x ∂(empiricalMeasure mm.2 ω : Measure RootedTreeClass))
      rw [abs_sub_comm rayAvgQ] at htri
      have hsum : 1 / (2 * Real.log (n : ℝ)) + 1 / (2 * Real.log (n : ℝ)) =
          1 / Real.log (n : ℝ) := by
        have hlog0 : Real.log (n : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
        field_simp [hlog0]
        ring
      change 1 / Real.log (n : ℝ) < _ at hω
      linarith
    have h1 := hpt hp_ge hp1 hψ hB hnn₀ hm1_ge
    have h2 := hpt hp_ge hp1 hψ hB hnn₀ hm2_ge
    calc P.real (E mm) ≤ P.real (B_m mm.1 ∪ B_m mm.2) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real (B_m mm.1) + P.real (B_m mm.2) := measureReal_union_le _ _
      _ ≤ 2 / (n : ℝ) ^ 8 + 2 / (n : ℝ) ^ 8 := add_le_add h1 h2
      _ = 4 / (n : ℝ) ^ 8 := by ring
  have hcard : ((I ×ˢ I).card : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hn1 : 1 ≤ n := by omega
    have hI_le : I.card ≤ n ^ 2 := by
      rw [Nat.card_Icc]
      omega
    have hprod_le : (I ×ˢ I).card ≤ n ^ 4 := by
      rw [Finset.card_product]
      calc I.card * I.card ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul hI_le hI_le
        _ = n ^ 4 := by ring
    exact_mod_cast hprod_le
  have hsum_le : ∑ mm ∈ (I ×ˢ I), P.real (E mm) ≤ ((I ×ˢ I).card : ℝ) * (4 / (n : ℝ) ^ 8) := by
    calc ∑ mm ∈ (I ×ˢ I), P.real (E mm)
        ≤ ∑ _ ∈ (I ×ˢ I), (4 / (n : ℝ) ^ 8) := Finset.sum_le_sum hpair_le
      _ = ((I ×ˢ I).card : ℝ) * (4 / (n : ℝ) ^ 8) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [heq_set]
  calc P.real (⋃ mm ∈ (I ×ˢ I), E mm)
      ≤ ∑ mm ∈ (I ×ˢ I), P.real (E mm) := measureReal_biUnion_finset_le P _ _
    _ ≤ ((I ×ˢ I).card : ℝ) * (4 / (n : ℝ) ^ 8) := hsum_le
    _ ≤ (n : ℝ) ^ 4 * (4 / (n : ℝ) ^ 8) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 / (n : ℝ) ^ 4 := by field_simp [hn_pos.ne']

/-- **Corollary 6.1 (`arXiv:1709.10506`, `\label{cor:totti}`)**: for every `0 < p ≤ 1`, finite
initial BGRW state `s₀`, and bounded `r`-local function `ψ`, the empirical averages `{P̂_n ψ}`
form a Cauchy sequence `ℙ_{s₀, p}`-almost surely. -/
theorem ae_cauchySeq_empiricalMeasure_of_isFiniteBGRW {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {s₀ : BGRWState} (hs₀ : IsFiniteBGRW s₀) (r : ℕ) {ψ : RootedTreeClass → ℝ}
    (hψ : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac s₀.toTreeClass) p),
      CauchySeq fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) := by
  let M : ℝ := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let ψ' : RootedTreeClass → ℝ := fun x ↦ ψ x / M
  have hψ' : IsRLocal r ψ' := fun x ↦ by dsimp only [ψ']; rw [hψ x]
  have hB' : ∀ x, |ψ' x| ≤ 1 := fun x ↦ by
    dsimp only [ψ']
    rw [abs_div, abs_of_pos hM, div_le_one hM]
    exact (hB x).trans (le_max_left B 1)
  obtain ⟨n₀, hn₀, c, hc, hclaim⟩ := claim_oscillation_empiricalMeasure_uniform hp0 s₀ hs₀ r
  let P := treeBGRWLaw (Measure.dirac s₀.toTreeClass) p
  let A : ℕ → Set (ℕ → RootedTreeClass) := fun n ↦
    if n₀ ≤ n then
      {ω | ∃ m ∈ Finset.Icc n (n ^ 2), ∃ m' ∈ Finset.Icc n (n ^ 2),
        c / Real.log (n : ℝ) <
          |∫ x, ψ' x ∂(empiricalMeasure m ω : Measure RootedTreeClass) -
            ∫ x, ψ' x ∂(empiricalMeasure m' ω : Measure RootedTreeClass)|}
    else ∅
  have hsum4 : Summable (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ) ^ 4) :=
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)).mul_left 4).congr fun n ↦ by ring
  have htsum_ne : (∑' n : ℕ, P (A n)) ≠ ⊤ := by
    let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (4 / (n : ℝ) ^ 4)
    have hpt : ∀ n : ℕ, P (A n) ≤ g n := fun n ↦ by
      by_cases hnn₀ : n₀ ≤ n
      · have hreal : P.real (A n) ≤ 4 / (n : ℝ) ^ 4 := by
          simpa [A, hnn₀] using hclaim le_rfl hp1 hψ' hB' hnn₀
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (A n))]
        exact ENNReal.ofReal_le_ofReal hreal
      · simp [A, hnn₀, g]
    exact ne_top_of_le_ne_top hsum4.tsum_ofReal_ne_top (tsum_le_tsum hpt)
  filter_upwards [ae_eventually_notMem htsum_ne] with ω hω
  have hω_osc : ∃ N₀ : ℕ, n₀ ≤ N₀ ∧ ∀ n ≥ N₀, ∀ m ∈ Finset.Icc n (n ^ 2),
      ∀ m' ∈ Finset.Icc n (n ^ 2),
        |∫ x, ψ' x ∂(empiricalMeasure m ω : Measure RootedTreeClass) -
          ∫ x, ψ' x ∂(empiricalMeasure m' ω : Measure RootedTreeClass)| ≤
            c / Real.log (n : ℝ) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    refine ⟨max N n₀, le_max_right N n₀, fun n hn m hm m' hm' ↦ ?_⟩
    have hnn₀ : n₀ ≤ n := (le_max_right N n₀).trans hn
    have hnot : ω ∉ A n := hN n ((le_max_left N n₀).trans hn)
    simp only [A, hnn₀, ↓reduceIte, mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    exact hnot m hm m' hm'
  obtain ⟨N₀, hN₀, hosc⟩ := hω_osc
  let emp' : ℕ → ℝ := fun n ↦ ∫ x, ψ' x ∂(empiricalMeasure n ω : Measure RootedTreeClass)
  have hcauchy' : CauchySeq emp' := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hlog_inv : Tendsto (fun n : ℕ ↦ 2 * c / Real.log (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := 2 * c)).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlog_inv.eventually (gt_mem_nhds hδ))
    let N := max (max N₀ N₁) 2
    refine ⟨N, fun m hm m' hm' ↦ ?_⟩
    have htri_ord : ∀ {a b : ℕ}, N ≤ a → a ≤ b → |emp' a - emp' b| < δ := by
      intro a b ha hab
      have ha2 : 2 ≤ a := (le_max_right _ 2).trans ha
      have haN₀ : N₀ ≤ a := (le_max_left _ _).trans ((le_max_left _ 2).trans ha)
      have haN₁ : N₁ ≤ a := (le_max_right _ _).trans ((le_max_left _ 2).trans ha)
      have hex_k : ∃ k : ℕ, b ≤ a ^ (2 ^ (k + 1)) := by
        have h_ge : ∀ k : ℕ, 2 * (k + 1) ≤ 2 ^ (k + 1) := fun k ↦ by
          induction k with
          | zero => norm_num
          | succ k ih =>
            calc 2 * (k + 1 + 1) ≤ 2 ^ (k + 1) + 2 := by omega
              _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := by
                  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                  rw [pow_succ]; omega
              _ = 2 ^ (k + 1 + 1) := by ring
        have hpow_ge : b ≤ a ^ (2 ^ (b + 1)) := by
          have hb2 : b ≤ 2 ^ (b + 1) := by have := h_ge b; omega
          have h2a : 2 ^ (2 ^ (b + 1)) ≤ a ^ (2 ^ (b + 1)) := Nat.pow_le_pow_left ha2 _
          have hbig : 2 ^ (b + 1) < 2 ^ (2 ^ (b + 1)) := Nat.lt_pow_self (by norm_num)
          exact (hb2.trans hbig.le).trans h2a
        exact ⟨b, hpow_ge⟩
      let k₀ := Nat.find hex_k
      have hk₀_le : a ^ (2 ^ k₀) ≤ b := by
        rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
        · simpa [hk0] using hab
        · have hk_lt : k₀ - 1 < k₀ := by omega
          have hnot := Nat.find_min hex_k hk_lt
          have hsub : k₀ - 1 + 1 = k₀ := Nat.sub_add_cancel hkpos
          rw [hsub] at hnot
          exact (not_le.mp hnot).le
      have hk₀_sq : b ≤ (a ^ (2 ^ k₀)) ^ 2 := by
        have hspec := Nat.find_spec hex_k
        refine hspec.trans_eq ?_
        rw [pow_succ, pow_mul]
      have ha_pow_ge : ∀ j : ℕ, a ≤ a ^ (2 ^ j) := fun j ↦
        Nat.le_self_pow (pow_ne_zero j (by norm_num)) a
      have hstep : ∀ j : ℕ, j < k₀ →
          |emp' (a ^ (2 ^ j)) - emp' (a ^ (2 ^ (j + 1)))| ≤
            c / ((2 ^ j : ℝ) * Real.log (a : ℝ)) := fun j _ ↦ by
        let m_j := a ^ (2 ^ j)
        have hm_j_ge : N₀ ≤ m_j := haN₀.trans (ha_pow_ge j)
        have hmem1 : m_j ∈ Finset.Icc m_j (m_j ^ 2) :=
          Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_self_pow (by norm_num) m_j⟩
        have hm_next : a ^ (2 ^ (j + 1)) = m_j ^ 2 := by
          dsimp only [m_j]
          rw [pow_succ, pow_mul]
        have hmem2 : a ^ (2 ^ (j + 1)) ∈ Finset.Icc m_j (m_j ^ 2) := by
          rw [hm_next]
          exact Finset.mem_Icc.mpr ⟨Nat.le_self_pow (by norm_num) m_j, le_rfl⟩
        have hbd := hosc m_j hm_j_ge m_j hmem1 (a ^ (2 ^ (j + 1))) hmem2
        have hlog_eq : Real.log ((m_j : ℕ) : ℝ) = (2 ^ j : ℝ) * Real.log (a : ℝ) := by
          dsimp only [m_j]
          push_cast
          rw [Real.log_pow]
          push_cast
          rfl
        rwa [hlog_eq] at hbd
      have hlast : |emp' (a ^ (2 ^ k₀)) - emp' b| ≤
          c / ((2 ^ k₀ : ℝ) * Real.log (a : ℝ)) := by
        let m_k := a ^ (2 ^ k₀)
        have hm_k_ge : N₀ ≤ m_k := haN₀.trans (ha_pow_ge k₀)
        have hmem1 : m_k ∈ Finset.Icc m_k (m_k ^ 2) :=
          Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_self_pow (by norm_num) m_k⟩
        have hmem2 : b ∈ Finset.Icc m_k (m_k ^ 2) :=
          Finset.mem_Icc.mpr ⟨hk₀_le, hk₀_sq⟩
        have hbd := hosc m_k hm_k_ge m_k hmem1 b hmem2
        have hlog_eq : Real.log ((m_k : ℕ) : ℝ) = (2 ^ k₀ : ℝ) * Real.log (a : ℝ) := by
          dsimp only [m_k]
          push_cast
          rw [Real.log_pow]
          push_cast
          rfl
        rwa [hlog_eq] at hbd
      have htel : |emp' a - emp' b| ≤
          ∑ j ∈ Finset.range (k₀ + 1), c / ((2 ^ j : ℝ) * Real.log (a : ℝ)) := by
        have hdiff_tel : emp' a - emp' b =
            (∑ j ∈ Finset.range k₀, (emp' (a ^ (2 ^ j)) - emp' (a ^ (2 ^ (j + 1))))) +
              (emp' (a ^ (2 ^ k₀)) - emp' b) := by
          have hsum_t :
              ∑ j ∈ Finset.range k₀, (emp' (a ^ (2 ^ j)) - emp' (a ^ (2 ^ (j + 1)))) =
                emp' (a ^ (2 ^ 0)) - emp' (a ^ (2 ^ k₀)) :=
            Finset.sum_range_sub' (fun j ↦ emp' (a ^ (2 ^ j))) k₀
          rw [hsum_t, pow_zero, pow_one]
          ring
        calc |emp' a - emp' b|
            ≤ |∑ j ∈ Finset.range k₀, (emp' (a ^ (2 ^ j)) - emp' (a ^ (2 ^ (j + 1))))| +
                |emp' (a ^ (2 ^ k₀)) - emp' b| := by
              rw [hdiff_tel]; exact abs_add_le _ _
          _ ≤ (∑ j ∈ Finset.range k₀, |emp' (a ^ (2 ^ j)) - emp' (a ^ (2 ^ (j + 1)))|) +
                |emp' (a ^ (2 ^ k₀)) - emp' b| :=
              add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
          _ ≤ (∑ j ∈ Finset.range k₀, c / ((2 ^ j : ℝ) * Real.log (a : ℝ))) +
                c / ((2 ^ k₀ : ℝ) * Real.log (a : ℝ)) :=
              add_le_add (Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_range.mp hj)) hlast
          _ = ∑ j ∈ Finset.range (k₀ + 1), c / ((2 ^ j : ℝ) * Real.log (a : ℝ)) :=
              (Finset.sum_range_succ _ k₀).symm
      have hgeom : ∑ j ∈ Finset.range (k₀ + 1), ((1 / 2 : ℝ) ^ j) < 2 := by
        have hgs : ∑ j ∈ Finset.range (k₀ + 1), ((1 / 2 : ℝ) ^ j) =
            2 * (1 - (1 / 2 : ℝ) ^ (k₀ + 1)) := by
          have := geom_sum_mul (1 / 2 : ℝ) (k₀ + 1)
          linarith
        have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k₀ + 1) := by positivity
        linarith
      have hlog_a : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
      have hsum_eq : ∑ j ∈ Finset.range (k₀ + 1), c / ((2 ^ j : ℝ) * Real.log (a : ℝ)) =
          (c / Real.log (a : ℝ)) * ∑ j ∈ Finset.range (k₀ + 1), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_div, inv_pow, div_eq_mul_inv, mul_inv]
        ring
      have hbound_a : 2 * c / Real.log (a : ℝ) < δ := by
        simpa using hN₁ a haN₁
      calc |emp' a - emp' b|
          ≤ (c / Real.log (a : ℝ)) * ∑ j ∈ Finset.range (k₀ + 1), (1 / 2 : ℝ) ^ j := by
            rwa [hsum_eq] at htel
        _ < (c / Real.log (a : ℝ)) * 2 :=
            mul_lt_mul_of_pos_left hgeom (div_pos hc hlog_a)
        _ = 2 * c / Real.log (a : ℝ) := by ring
        _ < δ := hbound_a
    rw [Real.dist_eq]
    rcases le_total m m' with hmm' | hm'm
    · exact htri_ord hm hmm'
    · rw [abs_sub_comm]
      exact htri_ord hm' hm'm
  have hemp_eq : ∀ n : ℕ,
      ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) = M * emp' n := fun n ↦ by
    dsimp only [emp', ψ']
    rw [empiricalMeasure_integral, empiricalMeasure_integral]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.mul_sum]
    have hM_ne : M ≠ 0 := hM.ne'
    field_simp [hM_ne]
  have hfun_eq : (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass)) =
      fun n : ℕ ↦ M * emp' n := funext hemp_eq
  rw [hfun_eq]
  have hlip : LipschitzWith ⟨M, hM.le⟩ (fun x : ℝ ↦ M * x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ le_of_eq (by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hM]; rfl)
  exact hlip.uniformContinuous.comp_cauchySeq hcauchy'

/-! ### 2. Deterministic Constant Empirical Limit (`Lemma 6.2`) -/

/-- Canonical almost-sure empirical limit `ℳ_p ψ` starting from the single-vertex finite tree
`rootTreeClass` (`0` when no such limit exists). -/
noncomputable def limitLocalAvg (p : ℝ) (ψ : RootedTreeClass → ℝ) : ℝ := by
  classical
  exact if h : ∃ c : ℝ, ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac rootTreeClass) p),
      Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 c) then
    h.choose
  else 0

/-- Definitional expansion of `limitLocalAvg`. -/
theorem limitLocalAvg_def (p : ℝ) (ψ : RootedTreeClass → ℝ) :
    limitLocalAvg p ψ =
      @dite _ (∃ c : ℝ, ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac rootTreeClass) p),
          Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
            atTop (𝓝 c))
        (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  classical
  rfl

/-- Uniqueness: any constant `c` to which `P̂_n ψ` converges `ℙ_{[•, o], p}`-a.s. equals
`limitLocalAvg p ψ`. -/
theorem eq_limitLocalAvg_of_ae_tendsto_rootTreeClass {p : ℝ} {ψ : RootedTreeClass → ℝ} {c : ℝ}
    (hc : ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac rootTreeClass) p),
      Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 c)) :
    c = limitLocalAvg p ψ := by
  classical
  have hex : ∃ c' : ℝ, ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac rootTreeClass) p),
      Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 c') := ⟨c, hc⟩
  have heq : limitLocalAvg p ψ = hex.choose := by
    rw [limitLocalAvg_def]
    exact dite_eq_left hex
  rw [heq]
  have hae : ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac rootTreeClass) p), c = hex.choose := by
    filter_upwards [hc, hex.choose_spec] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  exact (hae.exists).choose_spec

/-- **Lemma 6.2 (`arXiv:1709.10506`, `\label{lema:rfunclema}`)** on `BGRWState`: for `0 < p ≤ 1`,
any finite initial state `s₀`, and any bounded `r`-local function `ψ`, the empirical averages
`P̂_n ψ` converge `ℙ_{s₀, p}`-almost surely to the deterministic constant `limitLocalAvg p ψ`. -/
theorem ae_empiricalMeasure_tendsto_limitLocalAvg_of_isFiniteBGRW {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {s₀ : BGRWState} (hs₀ : IsFiniteBGRW s₀) (r : ℕ) {ψ : RootedTreeClass → ℝ}
    (hψ : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac s₀.toTreeClass) p),
      Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 (limitLocalAvg p ψ)) := by
  let M : ℝ := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let ψ' : RootedTreeClass → ℝ := fun x ↦ ψ x / M
  have hψ' : IsRLocal r ψ' := fun x ↦ by dsimp only [ψ']; rw [hψ x]
  have hB' : ∀ x, |ψ' x| ≤ 1 := fun x ↦ by
    dsimp only [ψ']
    rw [abs_div, abs_of_pos hM, div_le_one hM]
    exact (hB x).trans (le_max_left B 1)
  let s₁ : BGRWState := pathBGRWState 0
  have hs₁ : IsFiniteBGRW s₁ := isFiniteBGRW_pathBGRWState 0
  have hs₁_tree : s₁.toTreeClass = rootTreeClass := by
    dsimp only [s₁]
    rw [pathBGRWState_toTreeClass 0]
    have hb := (isFiniteTree_pathTreeClass 0).treeBall_eq_self (treeHeight_pathTreeClass 0).le
    rw [treeBall_zero] at hb
    exact hb.symm
  let P₁ := treeBGRWLaw (Measure.dirac s₀.toTreeClass) p
  let P₂ := treeBGRWLaw (Measure.dirac rootTreeClass) p
  obtain ⟨n₁, _, hpt₁⟩ := exists_empiricalMeasure_pointwise_ray_le hp0 s₀ hs₀ r
  obtain ⟨n₂, _, hpt₂⟩ := exists_empiricalMeasure_pointwise_ray_le hp0 s₁ hs₁ r
  let N := max n₁ n₂
  let E : ℕ → Set ((ℕ → RootedTreeClass) × (ℕ → RootedTreeClass)) := fun n ↦
    if max N 2 ≤ n then
      {q | 1 / Real.log (n : ℝ) <
        |∫ x, ψ' x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ' x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|}
    else ∅
  have hsum8 : Summable (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ) ^ 8) :=
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 8)).mul_left 4).congr fun n ↦ by ring
  have htsum_ne : (∑' n : ℕ, (P₁.prod P₂) (E n)) ≠ ⊤ := by
    let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (4 / (n : ℝ) ^ 8)
    have hpt : ∀ n : ℕ, (P₁.prod P₂) (E n) ≤ g n := fun n ↦ by
      by_cases hn : max N 2 ≤ n
      · let rayAvgQ : ℝ := ∫ η, (∫ x, ψ' x ∂(empiricalMeasure (Nat.sqrt n + 1) η :
          Measure RootedTreeClass)) ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)
        let B₁ : Set (ℕ → RootedTreeClass) := {ω | 1 / (2 * Real.log (n : ℝ)) <
          |∫ x, ψ' x ∂(empiricalMeasure n ω : Measure RootedTreeClass) - rayAvgQ|}
        let B₂ : Set (ℕ → RootedTreeClass) := {ω | 1 / (2 * Real.log (n : ℝ)) <
          |∫ x, ψ' x ∂(empiricalMeasure n ω : Measure RootedTreeClass) - rayAvgQ|}
        have hsub : E n ⊆ (Prod.fst ⁻¹' B₁) ∪ (Prod.snd ⁻¹' B₂) := fun q hq ↦ by
          by_contra hnot
          simp only [E, hn, ↓reduceIte, mem_union, mem_preimage, not_or, B₁, B₂, mem_ofPred_eq,
            not_lt] at hq hnot ⊢
          have htri := abs_sub_le
            (∫ x, ψ' x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass))
            rayAvgQ
            (∫ x, ψ' x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass))
          rw [abs_sub_comm rayAvgQ] at htri
          have hsum : 1 / (2 * Real.log (n : ℝ)) + 1 / (2 * Real.log (n : ℝ)) =
              1 / Real.log (n : ℝ) := by
            have hlog0 : Real.log (n : ℝ) ≠ 0 :=
              (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
            field_simp [hlog0]
            ring
          linarith
        have hb1 : P₁.real B₁ ≤ 2 / (n : ℝ) ^ 8 :=
          hpt₁ le_rfl hp1 hψ' hB' (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
            le_rfl
        have hb2 : P₂.real B₂ ≤ 2 / (n : ℝ) ^ 8 := by
          have hraw := hpt₂ le_rfl hp1 hψ' hB'
            (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)) le_rfl
          rw [hs₁_tree] at hraw
          exact hraw
        have h1 : (P₁.prod P₂).real (Prod.fst ⁻¹' B₁) = P₁.real B₁ := by
          have hpre : (Prod.fst : (ℕ → RootedTreeClass) × (ℕ → RootedTreeClass) → _) ⁻¹' B₁ =
              B₁ ×ˢ (Set.univ : Set (ℕ → RootedTreeClass)) := by ext; simp
          rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one]
          rfl
        have h2 : (P₁.prod P₂).real (Prod.snd ⁻¹' B₂) = P₂.real B₂ := by
          have hpre : (Prod.snd : (ℕ → RootedTreeClass) × (ℕ → RootedTreeClass) → _) ⁻¹' B₂ =
              (Set.univ : Set (ℕ → RootedTreeClass)) ×ˢ B₂ := by ext; simp
          rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, one_mul]
          rfl
        have hreal : (P₁.prod P₂).real (E n) ≤ 4 / (n : ℝ) ^ 8 := by
          calc (P₁.prod P₂).real (E n)
              ≤ (P₁.prod P₂).real ((Prod.fst ⁻¹' B₁) ∪ (Prod.snd ⁻¹' B₂)) :=
                measureReal_mono hsub (measure_ne_top _ _)
            _ ≤ (P₁.prod P₂).real (Prod.fst ⁻¹' B₁) + (P₁.prod P₂).real (Prod.snd ⁻¹' B₂) :=
                measureReal_union_le _ _
            _ = P₁.real B₁ + P₂.real B₂ := by rw [h1, h2]
            _ ≤ 2 / (n : ℝ) ^ 8 + 2 / (n : ℝ) ^ 8 := add_le_add hb1 hb2
            _ = 4 / (n : ℝ) ^ 8 := by ring
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ (E n))]
        exact ENNReal.ofReal_le_ofReal hreal
      · have hn' : ¬(N ≤ n ∧ 2 ≤ n) := by simpa using hn
        simp [E, hn', g]
    exact ne_top_of_le_ne_top hsum8.tsum_ofReal_ne_top (tsum_le_tsum hpt)
  have hae_prod : ∀ᵐ q ∂(P₁.prod P₂),
      Tendsto (fun n : ℕ ↦
        |∫ x, ψ' x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ' x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0) := by
    filter_upwards [ae_eventually_notMem htsum_ne] with q hq
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hq
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
    filter_upwards [eventually_ge_atTop (max M₀ (max N 2))] with n hn
    have hnot : q ∉ E n := hM₀ n (le_trans (le_max_left _ _) hn)
    have hn_ge : max N 2 ≤ n := le_trans (le_max_right _ _) hn
    simp only [E, hn_ge, ↓reduceIte, mem_ofPred_eq, not_lt] at hnot
    simpa [Real.norm_eq_abs, abs_abs] using hnot
  have hae_cauchy₁ : ∀ᵐ ω₁ ∂P₁,
      CauchySeq fun n : ℕ ↦ ∫ x, ψ' x ∂(empiricalMeasure n ω₁ : Measure RootedTreeClass) :=
    ae_cauchySeq_empiricalMeasure_of_isFiniteBGRW hp0 hp1 hs₀ r hψ' hB'
  have hae_cauchy₂ : ∀ᵐ ω₂ ∂P₂,
      CauchySeq fun n : ℕ ↦ ∫ x, ψ' x ∂(empiricalMeasure n ω₂ : Measure RootedTreeClass) := by
    simpa [P₂, hs₁_tree] using ae_cauchySeq_empiricalMeasure_of_isFiniteBGRW hp0 hp1 hs₁ r hψ' hB'
  have hae_fub₁ : ∀ᵐ ω₁ ∂P₁, ∀ᵐ ω₂ ∂P₂,
      Tendsto (fun n : ℕ ↦
        |∫ x, ψ' x ∂(empiricalMeasure n ω₁ : Measure RootedTreeClass) -
          ∫ x, ψ' x ∂(empiricalMeasure n ω₂ : Measure RootedTreeClass)|) atTop (𝓝 0) :=
    Measure.ae_ae_of_ae_prod hae_prod
  obtain ⟨ω₁₀, hω₁_cauchy, hω₁_diff⟩ := (hae_cauchy₁.and hae_fub₁).exists
  obtain ⟨c', hc'⟩ := cauchySeq_tendsto_of_complete hω₁_cauchy
  have hae₂_c' : ∀ᵐ ω₂ ∂P₂,
      Tendsto (fun n : ℕ ↦ ∫ x, ψ' x ∂(empiricalMeasure n ω₂ : Measure RootedTreeClass))
        atTop (𝓝 c') := by
    filter_upwards [hω₁_diff] with ω₂ hdiff
    have hd0 : Tendsto (fun n : ℕ ↦
        ∫ x, ψ' x ∂(empiricalMeasure n ω₂ : Measure RootedTreeClass) -
          ∫ x, ψ' x ∂(empiricalMeasure n ω₁₀ : Measure RootedTreeClass)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs, abs_sub_comm] using hdiff)
    simpa using hd0.add hc'
  have hae₂_psi : ∀ᵐ ω₂ ∂P₂,
      Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω₂ : Measure RootedTreeClass))
        atTop (𝓝 (M * c')) := by
    filter_upwards [hae₂_c'] with ω₂ hω₂
    have hemp_mul : ∀ n : ℕ,
        ∫ x, ψ x ∂(empiricalMeasure n ω₂ : Measure RootedTreeClass) =
          M * ∫ x, ψ' x ∂(empiricalMeasure n ω₂ : Measure RootedTreeClass) := fun n ↦ by
      rw [empiricalMeasure_integral, empiricalMeasure_integral]
      simp_rw [ψ', div_eq_mul_inv, ← Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.mul_sum]
      field_simp [hM.ne']
    have hfun : (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω₂ : Measure RootedTreeClass)) =
        fun n : ℕ ↦ M * ∫ x, ψ' x ∂(empiricalMeasure n ω₂ : Measure RootedTreeClass) :=
      funext hemp_mul
    rw [hfun]
    exact hω₂.const_mul M
  have hlimit_eq : M * c' = limitLocalAvg p ψ :=
    eq_limitLocalAvg_of_ae_tendsto_rootTreeClass hae₂_psi
  have hae_prod_swap : ∀ᵐ q ∂(P₂.prod P₁),
      Tendsto (fun n : ℕ ↦
        |∫ x, ψ' x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ' x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0) := by
    let S : Set ((ℕ → RootedTreeClass) × (ℕ → RootedTreeClass)) := {q |
      Tendsto (fun n : ℕ ↦
        |∫ x, ψ' x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ' x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0)}
    have hswap : (P₂.prod P₁) = (P₁.prod P₂).map Prod.swap := (Measure.prod_swap).symm
    rw [hswap]
    have hm_set : MeasurableSet S :=
      measurableSet_tendsto_fun (fun n ↦ continuous_abs.measurable.comp
        (((measurable_integral_empiricalMeasure n hψ'.measurable).comp measurable_fst).sub
          ((measurable_integral_empiricalMeasure n hψ'.measurable).comp measurable_snd)))
        measurable_const
    change ∀ᵐ q ∂((P₁.prod P₂).map Prod.swap), q ∈ S
    rw [ae_iff, show {a | ¬ a ∈ S} = Sᶜ from rfl, Measure.map_apply measurable_swap hm_set.compl]
    have hpre : Prod.swap ⁻¹' Sᶜ = Sᶜ := by
      ext q
      simp [S, abs_sub_comm]
    rw [hpre]
    exact ae_iff.mp hae_prod
  have hae_fub₂ : ∀ᵐ ω₂ ∂P₂, ∀ᵐ ω₁ ∂P₁,
      Tendsto (fun n : ℕ ↦
        |∫ x, ψ' x ∂(empiricalMeasure n ω₂ : Measure RootedTreeClass) -
          ∫ x, ψ' x ∂(empiricalMeasure n ω₁ : Measure RootedTreeClass)|) atTop (𝓝 0) :=
    Measure.ae_ae_of_ae_prod hae_prod_swap
  obtain ⟨ω₂₀, hω₂_c', hω₂_diff⟩ := (hae₂_c'.and hae_fub₂).exists
  filter_upwards [hω₂_diff] with ω₁ hdiff
  have hd0 : Tendsto (fun n : ℕ ↦
      ∫ x, ψ' x ∂(empiricalMeasure n ω₁ : Measure RootedTreeClass) -
        ∫ x, ψ' x ∂(empiricalMeasure n ω₂₀ : Measure RootedTreeClass)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs, abs_sub_comm] using hdiff)
  have hω₁_c' : Tendsto (fun n : ℕ ↦
      ∫ x, ψ' x ∂(empiricalMeasure n ω₁ : Measure RootedTreeClass)) atTop (𝓝 c') := by
    simpa using hd0.add hω₂_c'
  have hemp_mul : ∀ n : ℕ,
      ∫ x, ψ x ∂(empiricalMeasure n ω₁ : Measure RootedTreeClass) =
        M * ∫ x, ψ' x ∂(empiricalMeasure n ω₁ : Measure RootedTreeClass) := fun n ↦ by
    rw [empiricalMeasure_integral, empiricalMeasure_integral]
    simp_rw [ψ', div_eq_mul_inv, ← Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.mul_sum]
    field_simp [hM.ne']
  have hfun : (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω₁ : Measure RootedTreeClass)) =
      fun n : ℕ ↦ M * ∫ x, ψ' x ∂(empiricalMeasure n ω₁ : Measure RootedTreeClass) :=
    funext hemp_mul
  rw [hfun, ← hlimit_eq]
  exact hω₁_c'.const_mul M

/-- **Lemma 6.2 (`arXiv:1709.10506`, `\label{lema:rfunclema}`)** on `RootedTreeClass`: for any
`0 < p ≤ 1`, finite rooted tree `x₀`, and bounded `r`-local function `ψ`,
`P̂_n ψ → limitLocalAvg p ψ` holds `ℙ_{x₀, p}`-almost surely. -/
theorem ae_empiricalMeasure_tendsto_limitLocalAvg_dirac_of_isFiniteTree {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {x₀ : RootedTreeClass} (hx₀ : IsFiniteTree x₀) (r : ℕ)
    {ψ : RootedTreeClass → ℝ} (hψ : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac x₀) p),
      Tendsto (fun n : ℕ ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 (limitLocalAvg p ψ)) := by
  let s₀ := repBGRWState x₀
  have hs₀ : IsFiniteBGRW s₀ := (isFiniteTree_toTreeClass_iff s₀).mp (by simp [s₀, hx₀])
  simpa [s₀, repBGRWState_toTreeClass] using
    ae_empiricalMeasure_tendsto_limitLocalAvg_of_isFiniteBGRW hp0 hp1 hs₀ r hψ hB

end Papers.arxiv_1709_10506
