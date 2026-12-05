/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guantie Deng, Haichou Li, Tao Qian, "Hardy
   Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational Approximation",
   arXiv:1711.04918v1, https://arxiv.org/abs/1711.04918. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Cocompact.Density
public import PaperLib.Topology.ContinuousMap.StoneWeierstrass.Approximation
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_1711_04918.Defs
public import Papers.arxiv_1711_04918.RationalTubeHardy

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Rational Approximation in $L^p(\mathbb{R}^n)$ and Octant Decomposition (Lemmas 3.2 and 3.3)

This module formalizes the two core rational-approximation results of Section 3 of
Guan-Tie Deng, Hai-Chou Li, and Tao Qian, *"Hardy Space Decompositions of $L^p(\mathbb{R}^n)$
for $0<p<1$ with Rational Approximation"* (`arXiv:1711.04918v1`):

1. `lemma_3_2` (**Lemma 3.2**): for $0 < p < 1$, every $f \in L^p(\mathbb{R}^n)$ admits a series
   expansion $f = \sum_{k=0}^\infty R_k$ in $L^p(\mathbb{R}^n)$ with $R_k \in \mathcal{A}$
   (`rationalApproxClass n`) and $\sum_{k=0}^\infty \|R_k\|_p^p \le (1 + \varepsilon) \|f\|_p^p$,
   proved via compactly supported continuous approximation and the locally compact
   Stone–Weierstrass theorem on $C_0(\mathbb{R}^n, \mathbb{C})$.
2. `lemma_3_3` (**Lemma 3.3**): every rational function $R \in L^p(\mathbb{R}^n) \cap \mathcal{A}$
   ($0 < p < 1$) splits into $2^n$ rational Hardy functions $F_\sigma \in H^p(T_{\Gamma_\sigma})$
   whose boundary limits sum to $R$ almost everywhere and satisfy
   $\sum_\sigma \|F_\sigma\|_{H^p}^p \le C_{np} \|R\|_p^p$.

All declarations are isolated inside `namespace Papers.arxiv_1711_04918`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped CompactlySupported ENNReal NNReal Real ZeroAtInfty

namespace Papers.arxiv_1711_04918

section Lemma32

private lemma one_le_of_mem_rationalApproxClass {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    {l : Fin n → ℕ} (hdeg : ∀ j : Fin n, mvDegInVar j P < 2 * l j) (j : Fin n) :
    1 ≤ l j := by
  have h := hdeg j; omega

private lemma pow_eq_zero_of_ne_zero {w : ℂ} {k : ℕ} (hk : k ≠ 0) (h : w ^ k = 0) : w = 0 := by
  induction k with
  | zero => exact absurd rfl hk
  | succ k ih =>
    rw [pow_succ] at h; rcases mul_eq_zero.mp h with h0 | hw
    · by_cases hk0 : k = 0
      · subst hk0; simp at h0
      · exact ih hk0 h0
    · exact hw

private lemma rationalApproxDenom_eq_zero_iff {n : ℕ} {l : Fin n → ℕ}
    (hl : ∀ j : Fin n, 1 ≤ l j) (z : Fin n → ℂ) :
    rationalApproxDenom l z = 0 ↔ ∃ j : Fin n, 1 + z j ^ 2 = 0 := by
  rw [rationalApproxDenom_def, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, pow_eq_zero_of_ne_zero (by have := hl j; omega) hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, by rw [hj, zero_pow (by have := hl j; omega)]⟩⟩

private lemma zero_mem_rationalApproxClass (n : ℕ) :
    (0 : (Fin n → ℂ) → ℂ) ∈ rationalApproxClass n :=
  ⟨0, fun _ ↦ 1, fun j ↦ by simp [mvDegInVar_def, MvPolynomial.degreeOf_zero], fun _ ↦ by simp⟩

private lemma smul_mem_rationalApproxClass {n : ℕ} (c : ℂ) {R : (Fin n → ℂ) → ℂ}
    (hR : R ∈ rationalApproxClass n) : c • R ∈ rationalApproxClass n := by
  obtain ⟨P, l, hdeg, hval⟩ := hR
  refine ⟨MvPolynomial.C c * P, l, fun j ↦ (MvPolynomial.degreeOf_mul_le j _ _).trans_lt ?_,
    fun z ↦ by simp [hval z, mul_div_assoc]⟩
  simpa [mvDegInVar_def, MvPolynomial.degreeOf_C] using hdeg j

private lemma degreeOf_prod_one_add_X_sq_pow {n : ℕ} (e : Fin n → ℕ) (j : Fin n) :
    (∏ k : Fin n, (1 + MvPolynomial.X k ^ 2 : MvPolynomial (Fin n) ℂ) ^ e k).degreeOf j ≤
      2 * e j := by
  refine (MvPolynomial.degreeOf_prod_le j _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      (by rw [Finset.sum_ite_eq Finset.univ j (fun _ ↦ 2 * e j)]; simp))
  have hb : (1 + MvPolynomial.X k ^ 2 : MvPolynomial (Fin n) ℂ).degreeOf j ≤
      if k = j then 2 else 0 := by
    refine (MvPolynomial.degreeOf_add_le j 1 (MvPolynomial.X k ^ 2)).trans ?_
    rw [MvPolynomial.degreeOf_one, zero_max]
    by_cases hkj : k = j
    · subst hkj; simp [MvPolynomial.degreeOf_X_self_pow]
    · simp [hkj, MvPolynomial.degreeOf_X_pow_of_ne 2 (Ne.symm hkj)]
  calc ((1 + MvPolynomial.X k ^ 2 : MvPolynomial (Fin n) ℂ) ^ e k).degreeOf j
        ≤ e k * (1 + MvPolynomial.X k ^ 2 : MvPolynomial (Fin n) ℂ).degreeOf j :=
          MvPolynomial.degreeOf_pow_le j _ _
    _ ≤ e k * (if k = j then 2 else 0) := Nat.mul_le_mul_left _ hb
    _ ≤ if j = k then 2 * e j else 0 := by by_cases hkj : k = j <;> simp [hkj, mul_comm]

private lemma add_mem_rationalApproxClass {n : ℕ} {R₁ R₂ : (Fin n → ℂ) → ℂ}
    (h₁ : R₁ ∈ rationalApproxClass n) (h₂ : R₂ ∈ rationalApproxClass n) :
    R₁ + R₂ ∈ rationalApproxClass n := by
  obtain ⟨P₁, l₁, hdeg₁, hval₁⟩ := h₁; obtain ⟨P₂, l₂, hdeg₂, hval₂⟩ := h₂
  let l : Fin n → ℕ := fun j ↦ max (l₁ j) (l₂ j)
  let D : (Fin n → ℕ) → MvPolynomial (Fin n) ℂ := fun la ↦
    ∏ k : Fin n, (1 + MvPolynomial.X k ^ 2) ^ (l k - la k)
  have hb : ∀ (Pa : MvPolynomial (Fin n) ℂ) (la : Fin n → ℕ),
      (∀ j, mvDegInVar j Pa < 2 * la j) → (∀ j, la j ≤ l j) →
      ∀ j, (Pa * D la).degreeOf j < 2 * l j := fun Pa la hdega hla j ↦ by
    have h1 : (D la).degreeOf j ≤ 2 * (l j - la j) :=
      degreeOf_prod_one_add_X_sq_pow (fun k ↦ l k - la k) j
    have h2 := hdega j; have h3 := hla j; rw [mvDegInVar_def] at h2
    exact (MvPolynomial.degreeOf_mul_le j _ _).trans_lt (by omega)
  refine ⟨P₁ * D l₁ + P₂ * D l₂, l, fun j ↦ (MvPolynomial.degreeOf_add_le j _ _).trans_lt
    (max_lt (hb P₁ l₁ hdeg₁ (fun k ↦ le_max_left _ _) j)
      (hb P₂ l₂ hdeg₂ (fun k ↦ le_max_right _ _) j)), fun z ↦ ?_⟩
  have hterm : ∀ (Pa : MvPolynomial (Fin n) ℂ) (la : Fin n → ℕ)
      (hdega : ∀ j, mvDegInVar j Pa < 2 * la j) (hla : ∀ j, la j ≤ l j),
      MvPolynomial.eval z Pa / rationalApproxDenom la z =
        MvPolynomial.eval z (Pa * D la) / rationalApproxDenom l z := by
    intro Pa la hdega hla
    have hden_eq : rationalApproxDenom l z =
        rationalApproxDenom la z * MvPolynomial.eval z (D la) := by
      simp only [rationalApproxDenom_def, D, map_prod, map_pow, map_add, map_one,
        MvPolynomial.eval_X, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_add, Nat.add_sub_of_le (hla k)]
    rw [map_mul, hden_eq]
    by_cases hd0 : MvPolynomial.eval z (D la) = 0
    · have hden0 : rationalApproxDenom la z = 0 := by
        rw [rationalApproxDenom_eq_zero_iff (one_le_of_mem_rationalApproxClass hdega)]
        simp only [D, map_prod, map_pow, map_add, map_one, MvPolynomial.eval_X,
          Finset.prod_eq_zero_iff] at hd0
        obtain ⟨k, _, hk⟩ := hd0
        exact ⟨k, pow_eq_zero_of_ne_zero (fun h0 ↦ by simp [h0] at hk) hk⟩
      simp [hd0, hden0]
    · exact (mul_div_mul_right _ _ hd0).symm
  simp only [Pi.add_apply, hval₁ z, hval₂ z, map_add, add_div]
  rw [hterm P₁ l₁ hdeg₁ (fun k ↦ le_max_left _ _),
    hterm P₂ l₂ hdeg₂ (fun k ↦ le_max_right _ _)]

private lemma sub_mem_rationalApproxClass {n : ℕ} {R₁ R₂ : (Fin n → ℂ) → ℂ}
    (h₁ : R₁ ∈ rationalApproxClass n) (h₂ : R₂ ∈ rationalApproxClass n) :
    R₁ - R₂ ∈ rationalApproxClass n := by
  rw [sub_eq_add_neg, show -R₂ = (-1 : ℂ) • R₂ by ext z; simp]
  exact add_mem_rationalApproxClass h₁ (smul_mem_rationalApproxClass (-1) h₂)

private lemma mul_mem_rationalApproxClass {n : ℕ} {R₁ R₂ : (Fin n → ℂ) → ℂ}
    (h₁ : R₁ ∈ rationalApproxClass n) (h₂ : R₂ ∈ rationalApproxClass n) :
    R₁ * R₂ ∈ rationalApproxClass n := by
  obtain ⟨P₁, l₁, hdeg₁, hval₁⟩ := h₁; obtain ⟨P₂, l₂, hdeg₂, hval₂⟩ := h₂
  refine ⟨P₁ * P₂, fun j ↦ l₁ j + l₂ j, fun j ↦
    (MvPolynomial.degreeOf_mul_le j _ _).trans_lt
      (by dsimp only; have := hdeg₁ j; have := hdeg₂ j; rw [mvDegInVar_def] at *; omega),
    fun z ↦ ?_⟩
  simp only [Pi.mul_apply, hval₁ z, hval₂ z, map_mul, div_mul_div_comm, rationalApproxDenom_def,
    ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ (pow_add (1 + z j ^ 2) (l₁ j) (l₂ j)).symm

private lemma norm_prod_inv_one_add_sq_le (n : ℕ) (x : Fin n → ℝ) :
    ‖∏ j : Fin n, ((1 + (x j : ℂ) ^ 2)⁻¹)‖ ≤ (1 + ‖x‖ ^ 2)⁻¹ := by
  have h1 : 1 + ∑ j : Fin n, x j ^ 2 ≤ ∏ j : Fin n, (1 + x j ^ 2) := by
    classical
    refine Finset.induction_on Finset.univ (by simp) fun {a s} ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs_nn : 0 ≤ ∑ j ∈ s, x j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (x a)]
  have h2 : ‖x‖ ^ 2 ≤ ∑ j : Fin n, x j ^ 2 := by
    have hle : ‖x‖ ≤ Real.sqrt (∑ j : Fin n, x j ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    calc ‖x‖ ^ 2 ≤ Real.sqrt (∑ j : Fin n, x j ^ 2) ^ 2 :=
          pow_le_pow_left₀ (_root_.norm_nonneg _) hle 2
      _ = ∑ j : Fin n, x j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnorm_eq : ‖∏ j : Fin n, ((1 + (x j : ℂ) ^ 2)⁻¹)‖ =
      (∏ j : Fin n, (1 + x j ^ 2))⁻¹ := by
    rw [norm_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_inv]; congr 1
    rw [show (1 + (x j : ℂ) ^ 2) = ((1 + x j ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
  rw [hnorm_eq]; exact inv_anti₀ (by positivity) (by linarith)

private lemma tendsto_cocompact_of_norm_bound {n : ℕ} {f : (Fin n → ℝ) → ℂ} {b : ℝ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hbound : ∀ x : Fin n → ℝ, ‖f x‖ ≤ b ‖x‖) :
    Tendsto f (cocompact (Fin n → ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hb ε hε)
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 (max R 0), isCompact_closedBall _ _,
    fun x hx ↦ ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hbx := hR ‖x‖ ((le_max_left R 0).trans hx.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((_root_.norm_nonneg (f x)).trans (hbound x))] at hbx
  change dist ‖f x‖ 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (_root_.norm_nonneg (f x))]
  exact (hbound x).trans_lt hbx

private noncomputable def basisZero (n : ℕ) : C₀(Fin n → ℝ, ℂ) where
  toFun x := ∏ j : Fin n, (1 + (x j : ℂ) ^ 2)⁻¹
  continuous_toFun := by
    classical
    suffices ∀ s : Finset (Fin n),
        Continuous fun x : Fin n → ℝ ↦ ∏ j ∈ s, (1 + (x j : ℂ) ^ 2)⁻¹ from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      have ha_c : Continuous fun x : Fin n → ℝ ↦ (1 + (x a : ℂ) ^ 2)⁻¹ :=
        (continuous_const.fun_add
          ((Complex.continuous_ofReal.comp (continuous_apply a)).fun_pow 2)).inv₀
          fun x ↦ by
            dsimp only [Function.comp_def]
            exact_mod_cast (show (0 : ℝ) < 1 + x a ^ 2 by positivity).ne'
      exact ha_c.fun_mul ih
  zero_at_infty' := tendsto_cocompact_of_norm_bound
    (tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))
    (norm_prod_inv_one_add_sq_le n)

private noncomputable def basisCoord (n : ℕ) (j₀ : Fin n) : C₀(Fin n → ℝ, ℂ) where
  toFun x := (x j₀ : ℂ) * basisZero n x
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    have h1 : Tendsto (fun r : ℝ ↦ r * (1 + r ^ 2)⁻¹) atTop (𝓝 0) := by
      have hev : (fun r : ℝ ↦ r * (1 + r ^ 2)⁻¹) =ᶠ[atTop] fun r : ℝ ↦ (r⁻¹ + r)⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        calc r * (1 + r ^ 2)⁻¹
              = (r * (1 + r ^ 2)⁻¹) * ((r⁻¹ + r) * (r⁻¹ + r)⁻¹) := by
                  rw [mul_inv_cancel₀ (by positivity), mul_one]
          _ = ((r * (r⁻¹ + r)) * (1 + r ^ 2)⁻¹) * (r⁻¹ + r)⁻¹ := by ring
          _ = ((1 + r ^ 2) * (1 + r ^ 2)⁻¹) * (r⁻¹ + r)⁻¹ := by
                congr 2; field_simp [hr.ne']
          _ = (r⁻¹ + r)⁻¹ := by rw [mul_inv_cancel₀ (by positivity), one_mul]
      rw [tendsto_congr' hev]
      exact tendsto_inv_atTop_zero.comp (tendsto_inv_atTop_zero.add_atTop tendsto_id)
    refine tendsto_cocompact_of_norm_bound h1 fun x ↦ ?_
    dsimp only [basisZero, ZeroAtInftyContinuousMap.coe_mk]
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (norm_le_pi_norm x j₀) (norm_prod_inv_one_add_sq_le n x)
      (_root_.norm_nonneg _) (_root_.norm_nonneg _)

private noncomputable def ratApproxSubalgebra (n : ℕ) :
    NonUnitalStarSubalgebra ℂ C₀(Fin n → ℝ, ℂ) where
  carrier := {f : C₀(Fin n → ℝ, ℂ) | ∃ R ∈ rationalApproxClass n,
    ∀ x : Fin n → ℝ, f x = R (fun j ↦ (x j : ℂ))}
  mul_mem' := fun ⟨R₁, hR₁, hf₁⟩ ⟨R₂, hR₂, hg₂⟩ ↦
    ⟨R₁ * R₂, mul_mem_rationalApproxClass hR₁ hR₂, fun x ↦ by simp [hf₁ x, hg₂ x]⟩
  zero_mem' := ⟨0, zero_mem_rationalApproxClass n, fun _ ↦ rfl⟩
  add_mem' := fun ⟨R₁, hR₁, hf₁⟩ ⟨R₂, hR₂, hg₂⟩ ↦
    ⟨R₁ + R₂, add_mem_rationalApproxClass hR₁ hR₂, fun x ↦ by simp [hf₁ x, hg₂ x]⟩
  smul_mem' c := fun ⟨R, hR, hf₁⟩ ↦
    ⟨c • R, smul_mem_rationalApproxClass c hR, fun x ↦ by simp [hf₁ x]⟩
  star_mem' {f} hf := by
    obtain ⟨P, l, hdeg, hval⟩ := hf.choose_spec.1
    let P_star : MvPolynomial (Fin n) ℂ := P.map (starRingEnd ℂ)
    refine ⟨fun z ↦ MvPolynomial.eval z P_star / rationalApproxDenom l z,
      ⟨P_star, l, fun j ↦ by
        have hj := hdeg j
        rw [mvDegInVar_def] at hj ⊢
        dsimp only [P_star]
        rw [MvPolynomial.degreeOf_def] at hj ⊢
        exact (Multiset.count_le_of_le j MvPolynomial.degrees_map_le).trans_lt hj,
        fun _ ↦ rfl⟩, fun x ↦ ?_⟩
    change star (f x) = _; rw [hf.choose_spec.2 x, hval _, star_div₀]; congr 1
    · dsimp only [P_star]
      rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
      simp only [star_sum, star_mul, star_prod, star_pow, Complex.star_def, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
    · simp only [rationalApproxDenom_def, star_prod, star_pow, star_add, star_one,
        Complex.star_def, Complex.conj_ofReal]

private lemma dense_ratApproxSubalgebra (n : ℕ) :
    Dense (ratApproxSubalgebra n : Set C₀(Fin n → ℝ, ℂ)) := by
  have h0_mem : basisZero n ∈ ratApproxSubalgebra n :=
    ⟨fun z ↦ MvPolynomial.eval z 1 / rationalApproxDenom (fun _ ↦ 1) z,
      ⟨1, fun _ ↦ 1, fun j ↦ by simp [mvDegInVar_def, MvPolynomial.degreeOf_one], fun _ ↦ rfl⟩,
      fun x ↦ by simp [basisZero, rationalApproxDenom_def]⟩
  have h1_mem : ∀ j₀ : Fin n, basisCoord n j₀ ∈ ratApproxSubalgebra n := fun j₀ ↦
    ⟨fun z ↦ MvPolynomial.eval z (MvPolynomial.X j₀) / rationalApproxDenom (fun _ ↦ 1) z,
      ⟨MvPolynomial.X j₀, fun _ ↦ 1, fun j ↦ by
        by_cases hjj : j = j₀
        · subst hjj; simp [mvDegInVar_def]
        · simp [mvDegInVar_def, MvPolynomial.degreeOf_X_of_ne hjj], fun _ ↦ rfl⟩,
      fun x ↦ by simp [basisCoord, basisZero, rationalApproxDenom_def, div_eq_mul_inv]⟩
  have h0_ne : ∀ x : Fin n → ℝ, basisZero n x ≠ 0 := fun x ↦ by
    dsimp only [basisZero, ZeroAtInftyContinuousMap.coe_mk]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      inv_ne_zero (by exact_mod_cast (show (0 : ℝ) < 1 + x j ^ 2 by positivity).ne')
  have htop : (ratApproxSubalgebra n).topologicalClosure = ⊤ := by
    refine ZeroAtInftyContinuousMap.nonUnitalStarSubalgebra_topologicalClosure_eq_top _
      (fun x y hxy ↦ ?_) (fun x ↦ ⟨basisZero n, h0_mem, h0_ne x⟩)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    by_cases h0 : basisZero n x = basisZero n y
    · refine ⟨basisCoord n j₀, h1_mem j₀, fun heq ↦ ?_⟩
      simp only [basisCoord, ZeroAtInftyContinuousMap.coe_mk, h0] at heq
      exact hj₀ (Complex.ofReal_injective (mul_right_cancel₀ (h0_ne y) heq))
    · exact ⟨basisZero n, h0_mem, h0⟩
  rw [dense_iff_closure_eq]; exact congrArg SetLike.coe htop

private lemma integrable_prod_inv_one_add_sq (n : ℕ) :
    Integrable (fun x : Fin n → ℝ ↦ ∏ j : Fin n, (1 + x j ^ 2)⁻¹) volume ∧
      ∫ x : Fin n → ℝ, ∏ j : Fin n, (1 + x j ^ 2)⁻¹ = Real.pi ^ n := by
  have hint1 : Integrable (fun x : Fin n → ℝ ↦ (Complex.cayleyWeightNN x : ℝ)) volume := by
    simpa only [smul_eq_mul, mul_one] using
      (Complex.integrable_polydiscTorusMeasure_iff (n := n) (g := fun _ ↦ (1 : ℝ))).mp
        (integrable_const 1)
  have heq : (fun x : Fin n → ℝ ↦ ∏ j : Fin n, (1 + x j ^ 2)⁻¹) =
      fun x : Fin n → ℝ ↦ Real.pi ^ n * (Complex.cayleyWeightNN x : ℝ) := funext fun x ↦ by
    rw [Complex.cayleyWeightNN_apply,
      show Real.pi ^ n = ∏ _ : Fin n, Real.pi by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      field_simp [Real.pi_ne_zero, (show (0 : ℝ) < 1 + x j ^ 2 by positivity).ne']
  rw [heq]; refine ⟨hint1.const_mul _, ?_⟩; rw [integral_const_mul]
  have h1 := Complex.integral_polydiscTorusMeasure_eq (n := n) (g := fun _ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1; rw [← h1, mul_one]

private lemma lp_norm_nonneg {n : ℕ} {p : ℝ}
    (u : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) : 0 ≤ ‖u‖ := by
  rw [Lp.norm_def]; exact ENNReal.toReal_nonneg

private lemma integrable_lp_norm_rpow {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (u : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :
    Integrable (fun x : Fin n → ℝ ↦ ‖(u : (Fin n → ℝ) → ℂ) x‖ ^ p) volume := by
  simpa only [ENNReal.toReal_ofReal hp0.le] using
    (Lp.memLp u).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top

private lemma lp_norm_rpow_eq_integral {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (u : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :
    ‖u‖ ^ p = ∫ x : Fin n → ℝ, ‖(u : (Fin n → ℝ) → ℂ) x‖ ^ p := by
  have hint := integrable_lp_norm_rpow hp0 u
  have hlint : ∫⁻ x : Fin n → ℝ, ‖(u : (Fin n → ℝ) → ℂ) x‖ₑ ^ p =
      ENNReal.ofReal (∫ x : Fin n → ℝ, ‖(u : (Fin n → ℝ) → ℂ) x‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
  have hnn : 0 ≤ ∫ x : Fin n → ℝ, ‖(u : (Fin n → ℝ) → ℂ) x‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p
  rw [Lp.norm_def, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable u), eLpNorm', ENNReal.toReal_ofReal hp0.le, hlint,
    ENNReal.ofReal_rpow_of_nonneg hnn (one_div_nonneg.mpr hp0.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
    one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma lp_norm_add_rpow_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (u v : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :
    ‖u + v‖ ^ p ≤ ‖u‖ ^ p + ‖v‖ ^ p := by
  have hu := integrable_lp_norm_rpow hp0 u; have hv := integrable_lp_norm_rpow hp0 v
  rw [lp_norm_rpow_eq_integral hp0, lp_norm_rpow_eq_integral hp0, lp_norm_rpow_eq_integral hp0,
    ← integral_add hu hv]
  refine integral_mono_ae (integrable_lp_norm_rpow hp0 (u + v)) (hu.add hv) ?_
  filter_upwards [Lp.coeFn_add u v] with x hx
  rw [hx, Pi.add_apply]
  exact (Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_add_le _ _) hp0.le).trans
    (Real.rpow_add_le_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _) hp0.le hp1.le)

private lemma differentiable_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [differentiable_const]
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul (differentiable_apply i)

private lemma exists_rationalApprox_lp_lt {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (Q : (Fin n → ℂ) → ℂ)
      (Q_lp : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))),
      Q ∈ rationalApproxClass n ∧
      ((Q_lp : (Fin n → ℝ) → ℂ) =ᵐ[volume] fun x ↦ Q (fun j ↦ (x j : ℂ))) ∧
      ‖Q_lp - f‖ ^ p < ε₀ := by
  have hq_pos : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp0
  have hq_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let δ : ℝ≥0∞ := ENNReal.ofReal ((ε₀ / 2) ^ (1 / p))
  have hδ : δ ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos hε₀) _)).ne'
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hq_top hδ
  let l_tilde : ℕ := ⌊1 / p⌋₊ + 1
  have hl_p : 1 < (l_tilde : ℝ) * p := by
    have hlt : 1 / p < (l_tilde : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (1 / p)
    calc (1 : ℝ) = (1 / p) * p := by field_simp [hp0.ne']
      _ < (l_tilde : ℝ) * p := mul_lt_mul_of_pos_right hlt hp0
  let g₁ : C₀(Fin n → ℝ, ℂ) :=
    (⟨⟨fun x ↦ g x * ∏ j : Fin n, (1 + (x j : ℂ) ^ 2) ^ l_tilde, by fun_prop⟩,
      hg_supp.mul_right⟩ : C_c(Fin n → ℝ, ℂ)).toZeroAtInfty
  let η : ℝ := (ε₀ / (4 * Real.pi ^ n)) ^ (1 / p)
  have hη : 0 < η := Real.rpow_pos_of_pos (div_pos hε₀ (by positivity)) _
  obtain ⟨r, hr_dist, R, hR_class, hr_eq⟩ :=
    Metric.dense_iff.mp (dense_ratApproxSubalgebra n) g₁ η hη
  rw [Metric.mem_ball, dist_eq_norm] at hr_dist
  let Q : (Fin n → ℂ) → ℂ := fun z ↦ R z / ∏ j : Fin n, (1 + z j ^ 2) ^ l_tilde
  have hQ_class : Q ∈ rationalApproxClass n := by
    obtain ⟨P, l, hdeg, hval⟩ := hR_class
    refine ⟨P, fun j ↦ l j + l_tilde,
      fun j ↦ by dsimp only; have := hdeg j; rw [mvDegInVar_def] at *; omega, fun z ↦ ?_⟩
    simp only [Q, hval z, div_div, rationalApproxDenom_def, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ (pow_add (1 + z j ^ 2) (l j) l_tilde).symm
  obtain ⟨hint_prod, hint_val⟩ := integrable_prod_inv_one_add_sq n
  have hQg_pt : ∀ x : Fin n → ℝ,
      ‖Q (fun j ↦ (x j : ℂ)) - g x‖ ^ p ≤ η ^ p * ∏ j : Fin n, (1 + x j ^ 2)⁻¹ := fun x ↦ by
    let D : ℝ := ∏ j : Fin n, (1 + x j ^ 2) ^ l_tilde
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ pow_pos (by positivity) l_tilde
    have hD_c : (∏ j : Fin n, (1 + (x j : ℂ) ^ 2) ^ l_tilde) = (D : ℂ) := by
      change (∏ j : Fin n, (1 + (x j : ℂ) ^ 2) ^ l_tilde) =
        ((∏ j : Fin n, (1 + x j ^ 2) ^ l_tilde : ℝ) : ℂ); push_cast; rfl
    have hdiff_eq : Q (fun j ↦ (x j : ℂ)) - g x = (r x - g₁ x) / (D : ℂ) := by
      have hDc_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
      simp only [Q, hr_eq x, g₁, CompactlySupportedContinuousMap.toZeroAtInfty_apply,
        CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, hD_c]
      field_simp [hDc_ne]
    have hnorm_le : ‖Q (fun j ↦ (x j : ℂ)) - g x‖ ≤ η * D⁻¹ := by
      rw [hdiff_eq, norm_div, Complex.norm_of_nonneg hD_pos.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        ((ZeroAtInftyContinuousMap.norm_coe_le_norm (r - g₁) x).trans hr_dist.le)
        (inv_nonneg.mpr hD_pos.le)
    calc ‖Q (fun j ↦ (x j : ℂ)) - g x‖ ^ p ≤ (η * D⁻¹) ^ p :=
          Real.rpow_le_rpow (_root_.norm_nonneg _) hnorm_le hp0.le
      _ = η ^ p * (D⁻¹) ^ p := Real.mul_rpow hη.le (inv_nonneg.mpr hD_pos.le)
      _ ≤ η ^ p * ∏ j : Fin n, (1 + x j ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hη.le p)
          change ((∏ j : Fin n, (1 + x j ^ 2) ^ l_tilde)⁻¹) ^ p ≤ _
          rw [← Finset.prod_inv_distrib,
            ← Real.finsetProd_rpow Finset.univ _ fun _ _ ↦ inv_nonneg.mpr (by positivity)]
          refine Finset.prod_le_prod₀
            (fun _ _ ↦ Real.rpow_nonneg (inv_nonneg.mpr (by positivity)) p) fun j _ ↦ ?_
          rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_neg_one (1 + x j ^ 2), ← Real.rpow_neg (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (x j)]) (by linarith)
  have hQ_cont : Continuous (fun x : Fin n → ℝ ↦ Q (fun j ↦ (x j : ℂ))) := by
    obtain ⟨P, l, _, hval⟩ := hQ_class
    rw [show (fun x : Fin n → ℝ ↦ Q (fun j ↦ (x j : ℂ))) = fun x : Fin n → ℝ ↦
        MvPolynomial.eval (fun j ↦ (x j : ℂ)) P / rationalApproxDenom l (fun j ↦ (x j : ℂ))
      from funext fun x ↦ hval _]
    refine Continuous.div ((differentiable_mvPolynomial_eval P).continuous.comp
      (continuous_pi fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)))
      (by simp_rw [rationalApproxDenom_def]; fun_prop) fun x ↦ rationalApproxDenom_real_ne_zero l x
  have hint_Qg : Integrable (fun x : Fin n → ℝ ↦ ‖Q (fun j ↦ (x j : ℂ)) - g x‖ ^ p) volume :=
    (hint_prod.const_mul (η ^ p)).mono'
      (((hQ_cont.sub hg_cont).norm).rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]; exact hQg_pt x)
  have hQg_memLp : MemLp (fun x : Fin n → ℝ ↦ Q (fun j ↦ (x j : ℂ)) - g x)
      (ENNReal.ofReal p) volume :=
    (integrable_norm_rpow_iff ((hQ_cont.sub hg_cont).aestronglyMeasurable) hq_pos.ne' hq_top).mp
      (by simpa only [Pi.sub_apply, ENNReal.toReal_ofReal hp0.le] using hint_Qg)
  have hQ_memLp : MemLp (fun x : Fin n → ℝ ↦ Q (fun j ↦ (x j : ℂ)))
      (ENNReal.ofReal p) volume := by
    convert hQg_memLp.add hg_mem using 1; ext x; simp
  let Q_lp := hQ_memLp.toLp (fun x : Fin n → ℝ ↦ Q (fun j ↦ (x j : ℂ)))
  let g_lp := hg_mem.toLp g
  have hQg_norm : ‖Q_lp - g_lp‖ ^ p ≤ ε₀ / 4 := by
    rw [lp_norm_rpow_eq_integral hp0, integral_congr_ae (by
      filter_upwards [Lp.coeFn_sub Q_lp g_lp, MemLp.coeFn_toLp hQ_memLp,
        MemLp.coeFn_toLp hg_mem] with x h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3])]
    calc ∫ x : Fin n → ℝ, ‖Q (fun j ↦ (x j : ℂ)) - g x‖ ^ p
          ≤ ∫ x : Fin n → ℝ, η ^ p * ∏ j : Fin n, (1 + x j ^ 2)⁻¹ :=
            integral_mono hint_Qg (hint_prod.const_mul _) hQg_pt
      _ = η ^ p * Real.pi ^ n := by rw [integral_const_mul, hint_val]
      _ = ε₀ / 4 := by
            dsimp [η]; rw [← Real.rpow_mul (div_nonneg hε₀.le (by positivity)),
              one_div_mul_cancel hp0.ne', Real.rpow_one]
            field_simp [pow_ne_zero n Real.pi_ne_zero]
  have hgf_norm : ‖g_lp - f‖ ^ p ≤ ε₀ / 2 := by
    have hint_fg : Integrable (fun x : Fin n → ℝ ↦ ‖(f : (Fin n → ℝ) → ℂ) x - g x‖ ^ p) volume := by
      simpa only [Pi.sub_apply, ENNReal.toReal_ofReal hp0.le] using
        ((Lp.memLp f).sub hg_mem).integrable_norm_rpow hq_pos.ne' hq_top
    rw [lp_norm_rpow_eq_integral hp0, integral_congr_ae (by
      filter_upwards [Lp.coeFn_sub g_lp f, MemLp.coeFn_toLp hg_mem] with x h1 h2
      rw [h1, Pi.sub_apply, h2, norm_sub_rev])]
    have hlint_le : ∫⁻ x : Fin n → ℝ, ‖(f : (Fin n → ℝ) → ℂ) x - g x‖ₑ ^ p ≤
        ENNReal.ofReal (ε₀ / 2) := by
      rw [eLpNorm_eq_eLpNorm' hq_pos.ne' hq_top ((Lp.memLp f).sub hg_mem).aestronglyMeasurable,
        eLpNorm', ENNReal.toReal_ofReal hp0.le] at hg_dist
      have hpow := ENNReal.rpow_le_rpow hg_dist hp0.le
      dsimp only [δ] at hpow; simp only [Pi.sub_apply] at hpow
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (half_pos hε₀).le (1 / p)) hp0.le,
        ← Real.rpow_mul (half_pos hε₀).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
        at hpow
      exact hpow
    have hlint_eq : (∫⁻ x : Fin n → ℝ, ‖(f : (Fin n → ℝ) → ℂ) x - g x‖ₑ ^ p) =
        ENNReal.ofReal (∫ x : Fin n → ℝ, ‖(f : (Fin n → ℝ) → ℂ) x - g x‖ ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_fg
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
    rw [hlint_eq] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε₀).le).mp hlint_le
  refine ⟨Q, Q_lp, hQ_class, MemLp.coeFn_toLp hQ_memLp, ?_⟩
  calc ‖Q_lp - f‖ ^ p = ‖(Q_lp - g_lp) + (g_lp - f)‖ ^ p := by congr 1; abel_nf
    _ ≤ ‖Q_lp - g_lp‖ ^ p + ‖g_lp - f‖ ^ p := lp_norm_add_rpow_le hp0 hp1 _ _
    _ ≤ ε₀ / 4 + ε₀ / 2 := add_le_add hQg_norm hgf_norm
    _ < ε₀ := by linarith

/-- **Lemma 3.2** (Deng–Li–Qian): for `0 < p < 1`, any `f ∈ L^p(ℝ^n)` admits a series expansion
`f = ∑_{k=0}^∞ R_k` in `L^p(ℝ^n)` with `R_k ∈ 𝒜` (`rationalApproxClass n`) and
`∑_{k=0}^∞ ‖R_k‖_p^p ≤ (1 + ε) ‖f‖_p^p`. -/
theorem lemma_3_2 {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℕ → (Fin n → ℂ) → ℂ)
      (R_lp : ℕ → Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))),
      (∀ k : ℕ, R k ∈ rationalApproxClass n) ∧
      (∀ k : ℕ, (R_lp k : (Fin n → ℝ) → ℂ) =ᵐ[volume] fun x ↦ R k (fun j ↦ (x j : ℂ))) ∧
      Summable (fun k : ℕ ↦ ‖R_lp k‖ ^ p) ∧
      (∑' k : ℕ, ‖R_lp k‖ ^ p ≤ (1 + ε) * ‖f‖ ^ p) ∧
      Tendsto (fun m : ℕ ↦ ‖f - ∑ k ∈ Finset.range m, R_lp k‖) atTop (𝓝 0) := by
  by_cases hf0 : ‖f‖ = 0
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ zero_mem_rationalApproxClass n,
      fun _ ↦ Lp.coeFn_zero _ _ _, by simp [Real.zero_rpow hp0.ne'],
      by simp [hf0, Real.zero_rpow hp0.ne'], by simp [hf0]⟩
  · have hfnorm_pos : 0 < ‖f‖ := lt_of_le_of_ne (lp_norm_nonneg f) (Ne.symm hf0)
    let ε_seq : ℕ → ℝ := fun k ↦ ‖f‖ ^ p * ε / (4 : ℝ) ^ (k + 3)
    have hε_seq_pos : ∀ k : ℕ, 0 < ε_seq k := fun k ↦ by dsimp [ε_seq]; positivity
    have hchoose : ∀ k : ℕ, ∃ (Q : (Fin n → ℂ) → ℂ)
        (Q_lp : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))),
        Q ∈ rationalApproxClass n ∧
        ((Q_lp : (Fin n → ℝ) → ℂ) =ᵐ[volume] fun x ↦ Q (fun j ↦ (x j : ℂ))) ∧
        ‖Q_lp - f‖ ^ p < ε_seq k := fun k ↦ exists_rationalApprox_lp_lt hp0 hp1 f (hε_seq_pos k)
    let Q : ℕ → (Fin n → ℂ) → ℂ := fun k ↦ (hchoose k).choose
    let Q_lp : ℕ → Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)) :=
      fun k ↦ (hchoose k).choose_spec.choose
    have hQ_class : ∀ k : ℕ, Q k ∈ rationalApproxClass n := fun k ↦
      (hchoose k).choose_spec.choose_spec.1
    have hQ_ae : ∀ k : ℕ, (Q_lp k : (Fin n → ℝ) → ℂ) =ᵐ[volume] fun x ↦ Q k (fun j ↦ (x j : ℂ)) :=
      fun k ↦ (hchoose k).choose_spec.choose_spec.2.1
    have hQ_lt : ∀ k : ℕ, ‖Q_lp k - f‖ ^ p < ε_seq k := fun k ↦
      (hchoose k).choose_spec.choose_spec.2.2
    let R : ℕ → (Fin n → ℂ) → ℂ := fun k ↦ Nat.rec (Q 0) (fun k _ ↦ Q (k + 1) - Q k) k
    let R_lp : ℕ → Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)) := fun k ↦
      Nat.rec (Q_lp 0) (fun k _ ↦ Q_lp (k + 1) - Q_lp k) k
    have hR0_bound : ‖R_lp 0‖ ^ p ≤ ‖f‖ ^ p * (1 + ε / 64) := by
      calc ‖R_lp 0‖ ^ p = ‖(Q_lp 0 - f) + f‖ ^ p := by congr 1; simp [R_lp]
        _ ≤ ‖Q_lp 0 - f‖ ^ p + ‖f‖ ^ p := lp_norm_add_rpow_le hp0 hp1 _ _
        _ ≤ ε_seq 0 + ‖f‖ ^ p := add_le_add (hQ_lt 0).le le_rfl
        _ = ‖f‖ ^ p * (1 + ε / 64) := by dsimp [ε_seq]; norm_num; ring
    have hRk_bound : ∀ k : ℕ, ‖R_lp (k + 1)‖ ^ p ≤ (‖f‖ ^ p * ε / 32) * (1 / 4 : ℝ) ^ k :=
      fun k ↦ by
        have h2 : ‖f - Q_lp k‖ ^ p < ε_seq k := by rw [← Lp.norm_neg, neg_sub]; exact hQ_lt k
        let c : ℝ := ‖f‖ ^ p * ε * ((4 : ℝ) ^ k)⁻¹
        have hc_nn : 0 ≤ c := by positivity
        have h12 : ε_seq (k + 1) + ε_seq k ≤ (‖f‖ ^ p * ε / 32) * (1 / 4 : ℝ) ^ k := by
          have h1 : ε_seq (k + 1) = (1 / 256 : ℝ) * c := by
            dsimp [ε_seq, c]; rw [show k + 1 + 3 = k + 4 by omega, pow_add]; ring
          have h2' : ε_seq k = (1 / 64 : ℝ) * c := by dsimp [ε_seq, c]; rw [pow_add]; ring
          rw [h1, h2', show (1 / 4 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ by rw [one_div, inv_pow]]
          calc (1 / 256 : ℝ) * c + (1 / 64 : ℝ) * c = (5 / 256 : ℝ) * c := by ring
            _ ≤ (1 / 32 : ℝ) * c := mul_le_mul_of_nonneg_right (by norm_num) hc_nn
            _ = (‖f‖ ^ p * ε / 32) * ((4 : ℝ) ^ k)⁻¹ := by dsimp [c]; ring
        calc ‖R_lp (k + 1)‖ ^ p = ‖(Q_lp (k + 1) - f) + (f - Q_lp k)‖ ^ p := by congr 1; simp [R_lp]
          _ ≤ ‖Q_lp (k + 1) - f‖ ^ p + ‖f - Q_lp k‖ ^ p := lp_norm_add_rpow_le hp0 hp1 _ _
          _ ≤ ε_seq (k + 1) + ε_seq k := add_le_add (hQ_lt (k + 1)).le h2.le
          _ ≤ (‖f‖ ^ p * ε / 32) * (1 / 4 : ℝ) ^ k := h12
    have hgeom_sum : Summable (fun k : ℕ ↦ (‖f‖ ^ p * ε / 32) * (1 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_succ : Summable (fun k : ℕ ↦ ‖R_lp (k + 1)‖ ^ p) :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (lp_norm_nonneg _) p) hRk_bound hgeom_sum
    have hsum_all : Summable (fun k : ℕ ↦ ‖R_lp k‖ ^ p) := (summable_nat_add_iff 1).mp hsum_succ
    have hsum_le : ∑' k : ℕ, ‖R_lp k‖ ^ p ≤ (1 + ε) * ‖f‖ ^ p := by
      rw [hsum_all.tsum_eq_zero_add]
      have htsum_succ := hsum_succ.tsum_le_tsum hRk_bound hgeom_sum
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum_succ
      have hfp_nn : 0 ≤ ‖f‖ ^ p * ε := by positivity
      calc ‖R_lp 0‖ ^ p + ∑' k : ℕ, ‖R_lp (k + 1)‖ ^ p
            ≤ ‖f‖ ^ p * (1 + ε / 64) +
                (‖f‖ ^ p * ε / 32) * (1 - 1 / 4 : ℝ)⁻¹ := add_le_add hR0_bound htsum_succ
        _ = ‖f‖ ^ p + (11 / 192 : ℝ) * (‖f‖ ^ p * ε) := by ring
        _ ≤ ‖f‖ ^ p + 1 * (‖f‖ ^ p * ε) := by gcongr; norm_num
        _ = (1 + ε) * ‖f‖ ^ p := by ring
    have hpart_sum : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), R_lp k = Q_lp m := fun m ↦ by
      induction m with
      | zero => simp [R_lp]
      | succ m ih => rw [Finset.sum_range_succ, ih]; simp [R_lp]
    refine ⟨R, R_lp, fun k ↦ by cases k <;> simp [R, hQ_class, sub_mem_rationalApproxClass],
      fun k ↦ by
        cases k with
        | zero => exact hQ_ae 0
        | succ k =>
          filter_upwards [Lp.coeFn_sub (Q_lp (k + 1)) (Q_lp k), hQ_ae (k + 1), hQ_ae k] with
            x h1 h2 h3; simp only [R_lp, R, h1, h2, h3, Pi.sub_apply],
      hsum_all, hsum_le, ?_⟩
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hlim_eps : Tendsto (fun m : ℕ ↦ (ε_seq m) ^ (1 / p)) atTop (𝓝 0) := by
      rw [← Real.zero_rpow (one_div_ne_zero hp0.ne')]
      refine ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).tendsto 0).comp ?_
      exact tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
          (tendsto_add_atTop_nat 3))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_eps δ hδ
    refine ⟨N + 1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hpart_sum k, Real.dist_eq, sub_zero, abs_of_nonneg (lp_norm_nonneg _),
      ← Lp.norm_neg, neg_sub]
    have hlt_p : ‖Q_lp k - f‖ < (ε_seq k) ^ (1 / p) := by
      calc ‖Q_lp k - f‖ = (‖Q_lp k - f‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (lp_norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ < (ε_seq k) ^ (1 / p) := Real.rpow_lt_rpow
            (Real.rpow_nonneg (lp_norm_nonneg _) p) (hQ_lt k) (one_div_pos.mpr hp0)
    have hN' := hN k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hε_seq_pos k).le _)] at hN'
    exact hlt_p.trans hN'

end Lemma32

section Lemma33

private lemma add_I_ne_zero_of_im_nonneg' {z : ℂ} (hz : 0 ≤ z.im) : Complex.I + z ≠ 0 := by
  intro h; have him := congrArg Complex.im h; simp at him; linarith

private lemma enorm_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, eNorm_mul, ih]

private lemma ennreal_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a s ha ih => simp [Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

private lemma lintegral_finset_sum_aemeas {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma ae_coord_notMem_of_finite {n : ℕ} (k : Fin n) {S : Set ℝ} (hS : S.Finite) :
    ∀ᵐ x : Fin n → ℝ ∂volume, x k ∉ S := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) k
  have hek_mp : MeasurePreserving ek volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) k
  have hsub : {x : Fin (n' + 1) → ℝ | x k ∈ S} ⊆ ek ⁻¹' (S ×ˢ Set.univ) := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx; simp [ek, hx]
  refine compl_mem_ae_iff.mpr (measure_mono_null hsub ?_)
  rw [hek_mp.measure_preimage ((hS.measurableSet.prod MeasurableSet.univ).nullMeasurableSet),
    Measure.prod_prod, hS.measure_zero volume, zero_mul]

private lemma eval_aeval_X {n : ℕ} (q : ℂ[X]) (k : Fin n) (z : Fin n → ℂ) :
    MvPolynomial.eval z (Polynomial.aeval (MvPolynomial.X k) q) = q.eval (z k) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial m c => simp [Polynomial.aeval_monomial]

private noncomputable def octantFactor (m : ℕ) (b : Bool) (φ_k : ℝ) (ξ : ℂ) : ℂ :=
  if b then
    Complex.cayleyUHP ξ ^ m / (Complex.cayleyUHP ξ ^ m - Complex.exp (Complex.I * (φ_k : ℂ)))
  else
    (Complex.cayleyUHP ξ ^ m)⁻¹ /
      ((Complex.cayleyUHP ξ ^ m)⁻¹ - (Complex.exp (Complex.I * (φ_k : ℂ)))⁻¹)

private noncomputable def rOctParam {n : ℕ} (R : (Fin n → ℂ) → ℂ) (m : ℕ) (φ : Fin n → ℝ)
    (σ : Fin n → Bool) (z : Fin n → ℂ) : ℂ :=
  (∏ k : Fin n, octantFactor m (σ k) (φ k) (z k)) * R z

private lemma octantFactor_true_add_false (m : ℕ) (φ_k : ℝ) {ξ : ℂ}
    (hw : Complex.cayleyUHP ξ ^ m ≠ 0)
    (hne : Complex.cayleyUHP ξ ^ m ≠ Complex.exp (Complex.I * (φ_k : ℂ))) :
    octantFactor m true φ_k ξ + octantFactor m false φ_k ξ = 1 := by
  simp only [octantFactor, ↓reduceIte, Bool.false_eq_true]
  set w := Complex.cayleyUHP ξ ^ m; set e := Complex.exp (Complex.I * (φ_k : ℂ))
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hsub : w - e ≠ 0 := sub_ne_zero.mpr hne
  have hinv_ne : w⁻¹ - e⁻¹ ≠ 0 := fun h0 ↦ hne (inv_injective (sub_eq_zero.mp h0))
  have h1 : w / (w - e) = 1 + e / (w - e) := by field_simp [hsub]; ring
  have h2 : w⁻¹ / (w⁻¹ - e⁻¹) = -e / (w - e) := by
    rw [div_eq_div_iff hinv_ne hsub]; field_simp [hw, he]; ring
  rw [h1, h2]; ring

private lemma ae_sum_rOctParam_eq {n : ℕ} (R : (Fin n → ℂ) → ℂ) {m : ℕ} (hm : 1 ≤ m)
    (φ : Fin n → ℝ) :
    ∀ᵐ x : Fin n → ℝ ∂volume,
      ∑ σ : Fin n → Bool, rOctParam R m φ σ (fun j ↦ (x j : ℂ)) = R (fun j ↦ (x j : ℂ)) := by
  have hcoord : ∀ k : Fin n, ∀ᵐ x : Fin n → ℝ ∂volume,
      Complex.cayleyUHP (x k : ℂ) ^ m ≠ 0 ∧
      Complex.cayleyUHP (x k : ℂ) ^ m ≠ Complex.exp (Complex.I * (φ k : ℂ)) := fun k ↦ by
    let P_rot : ℂ[X] := Polynomial.X ^ m - Polynomial.C (Complex.exp (Complex.I * (φ k : ℂ)))
    have hP_ne : P_rot ≠ 0 := fun h0 ↦ by
      have hc := congr_arg (fun Q : ℂ[X] ↦ Q.coeff m) h0
      simp [P_rot, Polynomial.coeff_X_pow, Polynomial.coeff_C, Nat.pos_iff_ne_zero.mp hm] at hc
    let bad_r : Set ℝ :=
      {t : ℝ | Complex.cayleyUHP (t : ℂ) ^ m = Complex.exp (Complex.I * (φ k : ℂ))}
    have hbad_fin : bad_r.Finite := by
      refine Set.Finite.of_finite_image (f := fun t : ℝ ↦ Complex.cayleyUHP (t : ℂ))
        ((Finset.finite_toSet P_rot.roots.toFinset).subset ?_) ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr (by
          simp [P_rot, show Complex.cayleyUHP (t : ℂ) ^ m = _ from ht]))
      · intro t₁ _ t₂ _ heq; dsimp only at heq
        have h1 := add_I_ne_zero_of_im_nonneg' (z := (t₁ : ℂ)) (by simp)
        have h2 := add_I_ne_zero_of_im_nonneg' (z := (t₂ : ℂ)) (by simp)
        rw [Complex.cayleyUHP_def, Complex.cayleyUHP_def, div_eq_div_iff h1 h2] at heq
        have hsub : (2 * Complex.I) * ((t₂ : ℂ) - (t₁ : ℂ)) = 0 := by linear_combination heq
        exact (Complex.ofReal_injective (sub_eq_zero.mp
          ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)))).symm
    filter_upwards [ae_coord_notMem_of_finite k hbad_fin] with x hx
    exact ⟨pow_ne_zero m (by
      rw [Complex.cayleyUHP_ofReal_eq_circleChar]; exact Complex.exp_ne_zero _), hx⟩
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  simp only [rOctParam, ← Finset.sum_mul]
  have hprod : ∑ σ : Fin n → Bool, ∏ k : Fin n, octantFactor m (σ k) (φ k) (x k : ℂ) = 1 := by
    rw [← Fintype.prod_sum (fun k (b : Bool) ↦ octantFactor m b (φ k) (x k : ℂ))]
    exact Finset.prod_eq_one fun k _ ↦ by
      rw [Fintype.sum_bool]; exact octantFactor_true_add_false m (φ k) (hx k).1 (hx k).2
  rw [hprod, one_mul]

private lemma norm_exp_I_mul_ofReal (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    zero_add, mul_one, add_zero]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma norm_octantFactor_ofReal (m : ℕ) (b : Bool) (φ_k x_k : ℝ) :
    ‖octantFactor m b φ_k (x_k : ℂ)‖ =
      ‖1 - Complex.exp (Complex.I * ((φ_k - (m : ℝ) * (2 * Real.arctan x_k) : ℝ) : ℂ))‖⁻¹ := by
  let α : ℝ := 2 * Real.arctan x_k
  have hcay : Complex.cayleyUHP (x_k : ℂ) ^ m = Complex.exp (Complex.I * ((m : ℝ) * α : ℂ)) := by
    rw [Complex.cayleyUHP_ofReal_eq_circleChar, PolydiscHardyCore.circleChar_coe_real,
      ← Complex.exp_nat_mul]
    congr 1; dsimp [α]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  set w := Complex.exp (Complex.I * ((m : ℝ) * α : ℂ))
  set e := Complex.exp (Complex.I * (φ_k : ℂ))
  have hw_norm : ‖w‖ = 1 := by
    simpa [w, Complex.ofReal_mul] using norm_exp_I_mul_ofReal ((m : ℝ) * α)
  have he_norm : ‖e‖ = 1 := norm_exp_I_mul_ofReal φ_k
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _; have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hexp_diff : Complex.exp (Complex.I * ((φ_k - (m : ℝ) * α : ℝ) : ℂ)) = e * w⁻¹ := by
    rw [show Complex.I * ((φ_k - (m : ℝ) * α : ℝ) : ℂ) =
      Complex.I * (φ_k : ℂ) - Complex.I * ((m : ℝ) * α : ℂ) by push_cast; ring,
      Complex.exp_sub, div_eq_mul_inv]
  have h_alg2 : w - e = w * (1 - Complex.exp (Complex.I * ((φ_k - (m : ℝ) * α : ℝ) : ℂ))) := by
    have h1 : w * (e * w⁻¹) = e := by rw [mul_comm e, ← mul_assoc, mul_inv_cancel₀ hw_ne, one_mul]
    rw [hexp_diff]; linear_combination h1
  cases b
  · simp only [octantFactor, Bool.false_eq_true, ↓reduceIte, hcay, norm_div, norm_inv,
      hw_norm, inv_one, one_div]; congr 1
    have h_alg : w⁻¹ - e⁻¹ = -(w⁻¹ * e⁻¹) * (w - e) := by field_simp [hw_ne, he_ne]; ring
    rw [h_alg, h_alg2, norm_mul, norm_mul, norm_neg, norm_mul, norm_inv, norm_inv,
      hw_norm, he_norm]; ring
  · simp only [octantFactor, ↓reduceIte, hcay, norm_div, hw_norm, one_div]; congr 1
    rw [h_alg2, norm_mul, hw_norm, one_mul]

private lemma lintegral_Ioo_inv_one_sub_exp_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : ℝ) :
    (∫⁻ t : ℝ in Ioo (-Real.pi) Real.pi,
      ‖1 - Complex.exp (Complex.I * ((t - c : ℝ) : ℂ))‖ₑ ^ (-p)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - p) * Real.pi / (1 - p)) := by
  let g : ℝ → ℝ := fun u ↦ ‖1 - Complex.exp (Complex.I * (u : ℂ))‖ ^ (-p)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    dsimp [g]; congr 2
    rw [show Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ) =
      (u : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, mul_comm]
  have hnorm_u : ∀ u : ℝ,
      ‖1 - Complex.exp (Complex.I * (u : ℂ))‖ = 2 * |Real.sin (u / 2)| := fun u ↦ by
    have hsq : ‖1 - Complex.exp (Complex.I * (u : ℂ))‖ ^ 2 = (2 * |Real.sin (u / 2)|) ^ 2 := by
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, one_re, one_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]
      have h1 : (1 - Real.cos u) ^ 2 + Real.sin u ^ 2 = 2 - 2 * Real.cos u := by
        nlinarith [Real.cos_sq_add_sin_sq u]
      have hcos : Real.cos u = Real.cos (u / 2) ^ 2 - Real.sin (u / 2) ^ 2 := by
        simpa [two_mul] using Real.cos_two_mul' (u / 2)
      have hcs := Real.cos_sq_add_sin_sq (u / 2)
      rw [mul_pow, sq_abs]; nlinarith
    nlinarith [_root_.norm_nonneg (1 - Complex.exp (Complex.I * (u : ℂ))),
      abs_nonneg (Real.sin (u / 2))]
  have hbound_pos : ∀ u : ℝ, 0 < u → u ≤ Real.pi →
      g u ≤ (2 / Real.pi) ^ (-p) * u ^ (-p) := fun u hu0 huπ ↦ by
    dsimp [g]
    rw [hnorm_u u, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)),
      ← Real.mul_rpow (by positivity) hu0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [Real.mul_le_sin (by linarith : 0 ≤ u / 2) (by linarith : u / 2 ≤ Real.pi / 2)])
      (by linarith)
  have hint_rpow_pos : IntervalIntegrable (fun u : ℝ ↦ (2 / Real.pi) ^ (-p) * u ^ (-p))
      volume 0 Real.pi :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -p)).const_mul _
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u ↦ by
    dsimp [g]; rw [hnorm_u (-u), hnorm_u u, neg_div, Real.sin_neg, abs_neg]
  have hint_g_pos : IntervalIntegrable g volume 0 Real.pi := by
    refine hint_rpow_pos.mono_fun' ?_ ?_
    · have hcont_on : ContinuousOn g (Ioc 0 Real.pi) :=
        ((continuous_const.sub (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).norm.continuousOn).rpow_const
          fun u hu ↦ Or.inl <| by
            have hu1 := hu.1; have hu2 := hu.2; have hpi := Real.pi_pos
            dsimp
            rw [hnorm_u u, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))]
            have hsin_le := Real.mul_le_sin (by linarith : 0 ≤ u / 2)
              (by linarith : u / 2 ≤ Real.pi / 2)
            exact ne_of_gt (mul_pos zero_lt_two (lt_of_lt_of_le (by positivity) hsin_le))
      rw [uIoc_of_le Real.pi_pos.le]; exact hcont_on.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [uIoc_of_le Real.pi_pos.le] at hu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
      exact hbound_pos u hu.1 hu.2
  have hint_g_neg : IntervalIntegrable g volume (-Real.pi) 0 := by
    have h : IntervalIntegrable (fun u ↦ g (0 - u)) volume (0 - 0) (0 - Real.pi) :=
      hint_g_pos.comp_sub_left 0
    simp only [zero_sub] at h
    have hsym : IntervalIntegrable (fun u ↦ g (-u)) volume (-Real.pi) 0 := by
      simpa only [neg_zero] using h.symm
    exact hsym.congr fun u _ ↦ hg_even u
  have hg_per_shift : Function.Periodic (fun t : ℝ ↦ g (t - c)) (2 * Real.pi) := fun t ↦ by
    dsimp only; rw [show t + 2 * Real.pi - c = (t - c) + 2 * Real.pi by ring, hg_per]
  have hint_g_shift : IntervalIntegrable (fun t : ℝ ↦ g (t - c)) volume (-Real.pi) Real.pi := by
    have h2 : IntervalIntegrable (fun t : ℝ ↦ g (t - c)) volume (-Real.pi + c)
        ((-Real.pi + c) + 2 * Real.pi) := by
      have h1 := (hint_g_neg.trans hint_g_pos).comp_sub_right c
      rwa [show Real.pi + c = (-Real.pi + c) + 2 * Real.pi by ring] at h1
    exact hg_per_shift.intervalIntegrable (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2
      (-Real.pi) Real.pi
  have h_ii : ∫ t in (-Real.pi)..Real.pi, g (t - c) ≤
      (2 : ℝ) ^ (1 - p) * Real.pi / (1 - p) := by
    rw [intervalIntegral.integral_comp_sub_right g c]
    have h1 := hg_per.intervalIntegral_add_eq (-Real.pi - c) (-Real.pi)
    rw [show -Real.pi - c + 2 * Real.pi = Real.pi - c by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals hint_g_neg hint_g_pos,
      show ∫ u in (-Real.pi)..0, g u = ∫ u in (0 : ℝ)..Real.pi, g u by
        simpa [hg_even] using intervalIntegral.integral_comp_neg g (a := -Real.pi) (b := 0),
      ← two_mul]
    have hpos_le : ∫ u in (0 : ℝ)..Real.pi, g u ≤
        (2 / Real.pi) ^ (-p) * (Real.pi ^ (1 - p) / (1 - p)) := by
      calc ∫ u in (0 : ℝ)..Real.pi, g u
            ≤ ∫ u in (0 : ℝ)..Real.pi, (2 / Real.pi) ^ (-p) * u ^ (-p) := by
              refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le hint_g_pos
                hint_rpow_pos ?_
              change ∀ᵐ u ∂volume.restrict (Icc 0 Real.pi),
                g u ≤ (2 / Real.pi) ^ (-p) * u ^ (-p)
              rw [ae_restrict_iff' measurableSet_Icc]
              refine Eventually.of_forall fun u hu ↦ ?_
              rcases eq_or_lt_of_le hu.1 with rfl | hu0
              · dsimp [g]; simp [Real.zero_rpow (by linarith : -p ≠ 0)]
              · exact hbound_pos u hu0 hu.2
        _ = (2 / Real.pi) ^ (-p) * ∫ u in (0 : ℝ)..Real.pi, u ^ (-p) :=
              intervalIntegral.integral_const_mul _ _
        _ = (2 / Real.pi) ^ (-p) * (Real.pi ^ (1 - p) / (1 - p)) := by
              rw [integral_rpow (Or.inl (by linarith : -1 < -p)),
                Real.zero_rpow (by linarith : -p + 1 ≠ 0), sub_zero]; ring_nf
    calc 2 * ∫ u in (0 : ℝ)..Real.pi, g u
          ≤ 2 * ((2 / Real.pi) ^ (-p) * (Real.pi ^ (1 - p) / (1 - p))) :=
            mul_le_mul_of_nonneg_left hpos_le zero_le_two
      _ = (2 : ℝ) ^ (1 - p) * Real.pi / (1 - p) := by
            rw [Real.div_rpow zero_le_two Real.pi_pos.le,
              Real.rpow_sub zero_lt_two, Real.rpow_one, Real.rpow_sub Real.pi_pos, Real.rpow_one,
              Real.rpow_neg zero_le_two, Real.rpow_neg Real.pi_pos.le]
            have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
            have hpip : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos p).ne'
            have h1p : 1 - p ≠ 0 := by linarith
            field_simp [h2p, hpip, h1p, Real.pi_ne_zero]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at h_ii
  have hint_ioo : IntegrableOn (fun t : ℝ ↦ g (t - c)) (Ioo (-Real.pi) Real.pi) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith [Real.pi_pos])).mp hint_g_shift
  have hlint_eq : (∫⁻ t : ℝ in Ioo (-Real.pi) Real.pi,
      ‖1 - Complex.exp (Complex.I * ((t - c : ℝ) : ℂ))‖ₑ ^ (-p)) =
      ENNReal.ofReal (∫ t in Ioo (-Real.pi) Real.pi, g (t - c)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_ioo
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
    refine lintegral_congr_ae ?_
    have hnull : volume (Set.range fun k : ℤ ↦ c + (k : ℝ) * (2 * Real.pi)) = 0 :=
      (Set.countable_range _).measure_zero volume
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with t ht
    have hpos_norm : 0 < ‖1 - Complex.exp (Complex.I * ((t - c : ℝ) : ℂ))‖ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ht ?_)
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq.symm
      refine ⟨k, ?_⟩
      have him := congrArg Complex.im hk
      simp [Complex.re_ofNat, Complex.im_ofNat] at him; linarith
    dsimp [g]; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_norm]
  rw [hlint_eq]; exact ENNReal.ofReal_le_ofReal h_ii

private lemma lintegral_rOctParam_angle_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (R : (Fin n → ℂ) → ℂ) (m : ℕ) (σ : Fin n → Bool) (x : Fin n → ℝ) :
    (∫⁻ φ : Fin n → ℝ, ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p
      ∂(Measure.pi fun _ : Fin n ↦ volume.restrict (Ioo (-Real.pi) Real.pi))) ≤
      ENNReal.ofReal ((((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n) *
        ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p := by
  let μ1 : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
  have hμ1_univ : μ1 Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    simp only [μ1, Measure.restrict_apply_univ, Real.volume_Ioo]; congr 1; ring
  have hfin1 : IsFiniteMeasure μ1 := ⟨by rw [hμ1_univ]; exact ENNReal.ofReal_lt_top⟩
  have hrew : ∀ φ : Fin n → ℝ,
      ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p ≤
        (∏ k : Fin n, ‖1 - Complex.exp (Complex.I *
          ((φ k - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ₑ ^ (-p)) *
          ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p := fun φ ↦ by
    dsimp only [rOctParam]
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, enorm_finset_prod,
      ennreal_finset_prod_rpow _ _ hp0.le]
    refine mul_le_mul' (Finset.prod_le_prod fun k _ ↦ ?_) le_rfl
    by_cases h0 : ‖1 - Complex.exp (Complex.I *
        ((φ k - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ = 0
    · rw [← ofReal_norm, norm_octantFactor_ofReal, h0, inv_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hp0]
      exact bot_le
    · have hpos : 0 < ‖1 - Complex.exp (Complex.I *
          ((φ k - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ :=
        lt_of_le_of_ne (_root_.norm_nonneg _) (Ne.symm h0)
      rw [← ofReal_norm, norm_octantFactor_ofReal, ENNReal.ofReal_inv_of_pos hpos,
        ENNReal.inv_rpow, ← ENNReal.rpow_neg, ofReal_norm]
  calc (∫⁻ φ : Fin n → ℝ, ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p
        ∂(Measure.pi fun _ : Fin n ↦ volume.restrict (Ioo (-Real.pi) Real.pi)))
      ≤ ∫⁻ φ : Fin n → ℝ,
          (∏ k : Fin n, ‖1 - Complex.exp (Complex.I *
            ((φ k - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ₑ ^ (-p)) *
            ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p
          ∂(Measure.pi fun _ : Fin n ↦ volume.restrict (Ioo (-Real.pi) Real.pi)) :=
        lintegral_mono hrew
    _ = (∫⁻ φ : Fin n → ℝ, ∏ k : Fin n, ‖1 - Complex.exp (Complex.I *
          ((φ k - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ₑ ^ (-p)
          ∂Measure.pi fun _ : Fin n ↦ μ1) * ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p :=
        lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top)
    _ = (∏ k : Fin n, ∫⁻ t : ℝ, ‖1 - Complex.exp (Complex.I *
          ((t - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ₑ ^ (-p) ∂μ1) *
          ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p := by
        congr 1
        exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin n ↦ μ1)
          (f := fun k t ↦ ‖1 - Complex.exp (Complex.I *
            ((t - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ₑ ^ (-p)) fun k ↦
          ((continuous_const.sub (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).comp
            (continuous_id.sub continuous_const)).eNorm.measurable.pow_const (-p)
    _ ≤ (∏ _ : Fin n, ENNReal.ofReal (((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p))) *
          ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p :=
        mul_le_mul' (Finset.prod_le_prod fun k _ ↦
          lintegral_Ioo_inv_one_sub_exp_rpow_le hp0 hp1 _) le_rfl
    _ = ENNReal.ofReal ((((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n) *
          ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow
          (div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) Real.pi_pos.le)
            (sub_pos.mpr hp1).le)]

private lemma measurable_rOctParam_enorm_rpow {n : ℕ} {p : ℝ}
    {R : (Fin n → ℂ) → ℂ} (hR_meas : Measurable R) (m : ℕ) (φ : Fin n → ℝ) (σ : Fin n → Bool) :
    Measurable (fun x : Fin n → ℝ ↦ ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p) := by
  unfold rOctParam octantFactor
  refine ((Finset.measurable_prod Finset.univ fun k _ ↦ ?_).mul
    (hR_meas.comp (measurable_pi_iff.mpr fun j ↦
      Complex.measurable_ofReal.comp (measurable_pi_apply j)))).eNorm.pow_const p
  have hcay_m : Measurable (fun x : Fin n → ℝ ↦ Complex.cayleyUHP ((x k : ℂ)) ^ m) :=
    (((measurable_const.sub measurable_id).div (measurable_const.add measurable_id)).comp
      (Complex.measurable_ofReal.comp (measurable_pi_apply k))).pow_const m
  cases hσ : σ k <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hcay_m.inv.div (hcay_m.inv.sub measurable_const)
  · exact hcay_m.div (hcay_m.sub measurable_const)

private lemma integrable_rOctParam_of_lintegral_le {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    {R : (Fin n → ℂ) → ℂ} (hR_meas : Measurable R) (m : ℕ) (φ : Fin n → ℝ) {C_tot : ℝ}
    (hC_nn : 0 ≤ C_tot)
    (hφ_le : (∫⁻ x : Fin n → ℝ, ∑ σ : Fin n → Bool,
      ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p) ≤ ENNReal.ofReal C_tot) :
    (∀ σ : Fin n → Bool,
      Integrable (fun x : Fin n → ℝ ↦ ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ ^ p) volume) ∧
    ∑ σ : Fin n → Bool, ∫ x : Fin n → ℝ, ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ ^ p ≤
      C_tot := by
  have hmeas_σ : ∀ σ : Fin n → Bool,
      Measurable (fun x : Fin n → ℝ ↦ ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p) :=
    measurable_rOctParam_enorm_rpow hR_meas m φ
  have hint_σ : ∀ σ : Fin n → Bool,
      Integrable (fun x : Fin n → ℝ ↦ ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ ^ p) volume :=
    fun σ ↦ by
      have hm_σ : AEStronglyMeasurable
          (fun x : Fin n → ℝ ↦ ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ ^ p) volume := by
        rw [show (fun x : Fin n → ℝ ↦ ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ ^ p) =
            fun x : Fin n → ℝ ↦ (‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p).toReal from
          funext fun x ↦ by
            rw [← ofReal_norm, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (_root_.norm_nonneg _)]]
        exact (hmeas_σ σ).ennreal_toReal.aestronglyMeasurable
      refine ⟨hm_σ, ?_⟩
      dsimp [HasFiniteIntegral]
      have hlen : (∫⁻ x : Fin n → ℝ, ‖‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ ^ p‖ₑ) =
          ∫⁻ x : Fin n → ℝ, ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p :=
        lintegral_congr fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p),
            ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
      rw [hlen]
      exact ((lintegral_mono fun x ↦ Finset.single_le_sum (fun _ _ ↦ (bot_le : (0 : ℝ≥0∞) ≤ _))
        (Finset.mem_univ σ)).trans hφ_le).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_σ, ?_⟩
  have hlint_sum : (∫⁻ x : Fin n → ℝ, ∑ σ : Fin n → Bool,
      ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p) =
      ∑ σ : Fin n → Bool, ∫⁻ x : Fin n → ℝ,
        ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p :=
    lintegral_finset_sum_aemeas Finset.univ fun σ _ ↦ (hmeas_σ σ).aemeasurable
  have hsum_lint : ENNReal.ofReal
      (∑ σ : Fin n → Bool, ∫ x : Fin n → ℝ, ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ ^ p) =
      ∫⁻ x : Fin n → ℝ, ∑ σ : Fin n → Bool, ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p, hlint_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_σ σ)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
  exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp (hsum_lint.trans_le hφ_le)

private lemma exists_angle_sum_rOctParam_integral_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {R : (Fin n → ℂ) → ℂ} (hR_meas : Measurable R)
    (hint : Integrable (fun x : Fin n → ℝ ↦ ‖R (fun j ↦ (x j : ℂ))‖ ^ p) volume) (m : ℕ) :
    ∃ φ : Fin n → ℝ, (∀ k : Fin n, φ k ∈ Ioo (-Real.pi) Real.pi) ∧
      (∀ σ : Fin n → Bool,
        Integrable (fun x : Fin n → ℝ ↦ ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ ^ p) volume) ∧
      ∑ σ : Fin n → Bool, ∫ x : Fin n → ℝ, ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ ^ p ≤
        decompConstC n p * ∫ x : Fin n → ℝ, ‖R (fun j ↦ (x j : ℂ))‖ ^ p := by
  let I : Set ℝ := Ioo (-Real.pi) Real.pi
  let box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ I
  let μ1 : Measure ℝ := volume.restrict I
  let μφ : Measure (Fin n → ℝ) := volume.restrict box
  have hμ1_univ : μ1 Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    simp only [μ1, Measure.restrict_apply_univ, I, Real.volume_Ioo]; congr 1; ring
  have hfin1 : IsFiniteMeasure μ1 := ⟨by rw [hμ1_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμφ_pi : μφ = Measure.pi fun _ : Fin n ↦ μ1 := by
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin n ↦ I) = Measure.pi fun _ : Fin n ↦ volume.restrict I
    rw [Measure.restrict_pi_pi]
  have hμφ_univ : μφ Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ n) := by
    rw [hμφ_pi, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hμ1_univ, ← ENNReal.ofReal_pow (by positivity)]
  have hmeas_σ : ∀ σ : Fin n → Bool, Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ‖rOctParam R m q.1 σ (fun j ↦ (q.2 j : ℂ))‖ₑ ^ p) := fun σ ↦ by
    unfold rOctParam octantFactor
    refine ((Finset.measurable_prod Finset.univ fun k _ ↦ ?_).mul
      (hR_meas.comp (measurable_pi_iff.mpr fun j ↦
        Complex.measurable_ofReal.comp
          ((measurable_pi_apply j).comp measurable_snd)))).eNorm.pow_const p
    have hcay_m : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
        Complex.cayleyUHP ((q.2 k : ℂ)) ^ m) :=
      (((measurable_const.sub measurable_id).div (measurable_const.add measurable_id)).comp
        (Complex.measurable_ofReal.comp ((measurable_pi_apply k).comp measurable_snd))).pow_const m
    have hexp_m : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
        Complex.exp (Complex.I * (q.1 k : ℂ))) :=
      Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp ((measurable_pi_apply k).comp measurable_fst)))
    cases hσ : σ k <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hcay_m.inv.div (hcay_m.inv.sub hexp_m.inv)
    · exact hcay_m.div (hcay_m.sub hexp_m)
  let G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun q ↦
    ∑ σ : Fin n → Bool, ‖rOctParam R m q.1 σ (fun j ↦ (q.2 j : ℂ))‖ₑ ^ p
  have hG_meas : Measurable G := Finset.measurable_sum Finset.univ fun σ _ ↦ hmeas_σ σ
  let C_tot : ℝ := decompConstC n p * (∫ x : Fin n → ℝ, ‖R (fun j ↦ (x j : ℂ))‖ ^ p)
  have hC_nn : 0 ≤ C_tot := mul_nonneg (decompConstC_pos n hp1).le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
  have hton :
      (∫⁻ φ : Fin n → ℝ, ∫⁻ x : Fin n → ℝ, G (φ, x) ∂volume ∂μφ) ≤ ENNReal.ofReal C_tot := by
    rw [lintegral_lintegral_swap hG_meas.aemeasurable]
    have hinner : ∀ x : Fin n → ℝ, (∫⁻ φ : Fin n → ℝ, G (φ, x) ∂μφ) ≤
        ENNReal.ofReal (decompConstC n p) * ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p := fun x ↦ by
      dsimp only [G]
      rw [lintegral_finset_sum_aemeas Finset.univ
        (f := fun σ φ ↦ ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p) fun σ _ ↦
        ((hmeas_σ σ).comp (measurable_id.prodMk measurable_const)).aemeasurable]
      calc ∑ σ : Fin n → Bool,
              ∫⁻ φ : Fin n → ℝ, ‖rOctParam R m φ σ (fun j ↦ (x j : ℂ))‖ₑ ^ p ∂μφ
            ≤ ∑ _ : Fin n → Bool,
                ENNReal.ofReal ((((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n) *
                  ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              rw [hμφ_pi]; exact lintegral_rOctParam_angle_le hp0 hp1 R m σ x
        _ = ENNReal.ofReal (decompConstC n p) * ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, decompConstC_def,
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
                ENNReal.ofReal_ofNat]; push_cast; rfl
    have hint_lint : (∫⁻ x : Fin n → ℝ, ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p) =
        ENNReal.ofReal (∫ x : Fin n → ℝ, ‖R (fun j ↦ (x j : ℂ))‖ ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
    calc ∫⁻ y : Fin n → ℝ, ∫⁻ x : Fin n → ℝ, G (x, y) ∂μφ
          ≤ ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (decompConstC n p) * ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p :=
            lintegral_mono hinner
      _ = ENNReal.ofReal (decompConstC n p) * ∫⁻ x : Fin n → ℝ, ‖R (fun j ↦ (x j : ℂ))‖ₑ ^ p :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal C_tot := by
            rw [hint_lint, ← ENNReal.ofReal_mul (decompConstC_pos n hp1).le]
  have hex_φ : ∃ φ ∈ box, (∫⁻ x : Fin n → ℝ, G (φ, x)) ≤ ENNReal.ofReal C_tot := by
    by_contra hall; push Not at hall
    by_cases hC0 : C_tot = 0
    · rw [hC0, ENNReal.ofReal_zero] at hton hall
      have h0 : (∫⁻ φ : Fin n → ℝ, ∫⁻ x : Fin n → ℝ, G (φ, x) ∂volume ∂μφ) = 0 :=
        le_antisymm hton bot_le
      have hae0 : (fun φ : Fin n → ℝ ↦ ∫⁻ x : Fin n → ℝ, G (φ, x)) =ᵐ[μφ] 0 :=
        (lintegral_eq_zero_iff' hG_meas.lintegral_prod_right'.aemeasurable).mp h0
      have hae_box : ∀ᵐ φ : Fin n → ℝ ∂volume, φ ∈ box → ∫⁻ x : Fin n → ℝ, G (φ, x) = 0 :=
        (ae_restrict_iff' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).mp hae0
      have hsub_box : box ⊆ {φ : Fin n → ℝ | ¬ (φ ∈ box → ∫⁻ x : Fin n → ℝ, G (φ, x) = 0)} :=
        fun φ hφ himp ↦ (hall φ hφ).ne' (himp hφ)
      have hbox_null : volume box = 0 := measure_mono_null hsub_box (ae_iff.mp hae_box)
      have hbox_pos : μφ Set.univ ≠ 0 := by
        rw [hμφ_univ]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      exact hbox_pos (by dsimp [μφ]; rw [Measure.restrict_apply_univ]; exact hbox_null)
    · have hC_pos : 0 < C_tot := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h0box : (0 : Fin 0 → ℝ) ∈ box := by simp [box]
        have hbox_u : box = Set.univ := Set.eq_univ_of_forall fun _ ↦ by simp [box]
        have hv0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
          change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
          rw [Measure.pi_univ]; simp
        rw [lintegral_unique] at hton; rw [lintegral_unique] at hton
        simp only [μφ, hbox_u, Measure.restrict_univ, hv0, mul_one] at hton
        have hall0 := hall 0 h0box
        rw [lintegral_unique, hv0, mul_one] at hall0
        rw [Subsingleton.elim (0 : Fin 0 → ℝ) default] at hall0
        exact not_lt_of_ge hton hall0
      · have hG_int_meas : Measurable (fun φ : Fin n → ℝ ↦ ∫⁻ x : Fin n → ℝ, G (φ, x) ∂volume) :=
          hG_meas.lintegral_prod_right'
        have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μφ)
          hG_int_meas.aemeasurable (ENNReal.ofReal C_tot)
        have hS_meas : MeasurableSet
            {φ : Fin n → ℝ | ENNReal.ofReal C_tot ≤ ∫⁻ x : Fin n → ℝ, G (φ, x)} :=
          measurableSet_le measurable_const hG_int_meas
        have hbox_meas : μφ Set.univ ≤
            μφ {φ : Fin n → ℝ | ENNReal.ofReal C_tot ≤ ∫⁻ x : Fin n → ℝ, G (φ, x)} := by
          dsimp [μφ]; rw [Measure.restrict_apply_univ, Measure.restrict_apply hS_meas]
          exact measure_mono fun φ hφ ↦ ⟨(hall φ hφ).le, hφ⟩
        have hle1 : ENNReal.ofReal C_tot * μφ Set.univ ≤ ENNReal.ofReal C_tot :=
          (mul_le_mul_of_nonneg_left hbox_meas (by simp)).trans (hmarkov.trans hton)
        rw [hμφ_univ, ← ENNReal.ofReal_mul hC_nn, ENNReal.ofReal_le_ofReal_iff hC_nn] at hle1
        have hgt1 : 1 < (2 * Real.pi) ^ n := one_lt_pow₀ (by linarith [Real.two_le_pi]) hn.ne'
        nlinarith
  obtain ⟨φ, hφ_box, hφ_le⟩ := hex_φ
  obtain ⟨hint_σ, hsum_le⟩ := integrable_rOctParam_of_lintegral_le hp0 hR_meas m φ hC_nn hφ_le
  exact ⟨φ, fun k ↦ hφ_box k (Set.mem_univ k), hint_σ, hsum_le⟩

private lemma rOctParam_rational_and_holomorphic {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) (l : Fin n → ℕ)
    (hl1 : ∀ k : Fin n, 1 ≤ l k) {m : ℕ} (hlm : ∀ k : Fin n, l k < m)
    (φ : Fin n → ℝ) (σ : Fin n → Bool) :
    ∃ (P_σ : MvPolynomial (Fin n) ℂ) (Q_σ : Fin n → ℂ[X]),
      (∀ k : Fin n, Q_σ k ≠ 0) ∧
      (∀ z : Fin n → ℂ,
        rOctParam (fun w ↦ MvPolynomial.eval w P / rationalApproxDenom l w) m φ σ z =
          MvPolynomial.eval z P_σ / ∏ k : Fin n, (Q_σ k).eval (z k)) ∧
      DifferentiableOn ℂ
        (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P_σ / ∏ k : Fin n, (Q_σ k).eval (z k))
        (Complex.imagTubeDomain (Complex.octantCone σ)) := by
  let num1 : Fin n → ℂ[X] := fun k ↦
    Polynomial.C ((-1 : ℂ) ^ l k) *
      (if σ k then (Polynomial.C Complex.I - Polynomial.X) ^ (m - l k)
       else (Polynomial.C Complex.I + Polynomial.X) ^ (m - l k))
  let den1 : Fin n → ℂ[X] := fun k ↦
    if σ k then
      (Polynomial.C Complex.I + Polynomial.X) ^ l k *
        ((Polynomial.C Complex.I - Polynomial.X) ^ m -
          Polynomial.C (Complex.exp (Complex.I * (φ k : ℂ))) *
            (Polynomial.C Complex.I + Polynomial.X) ^ m)
    else
      (Polynomial.C Complex.I - Polynomial.X) ^ l k *
        ((Polynomial.C Complex.I + Polynomial.X) ^ m -
          Polynomial.C ((Complex.exp (Complex.I * (φ k : ℂ)))⁻¹) *
            (Polynomial.C Complex.I - Polynomial.X) ^ m)
  let P_σ : MvPolynomial (Fin n) ℂ :=
    P * ∏ k : Fin n, Polynomial.aeval (MvPolynomial.X k) (num1 k)
  have hden_ne_uhp : ∀ (k : Fin n) (w : ℂ),
      0 < Complex.octantSign (σ k) * w.im → (den1 k).eval w ≠ 0 := by
    intro k w hw h0
    have hm1 : 1 ≤ m := le_trans (hl1 k) (hlm k).le
    have hlk_ne : l k ≠ 0 := by have := hl1 k; omega
    cases hσ : σ k
    · simp only [hσ, Complex.octantSign_false, neg_one_mul, Left.neg_pos_iff] at hw
      have hneg_im : 0 < (-w).im := by simp [hw]
      have hIw := add_I_ne_zero_of_im_nonneg' hneg_im.le
      have hIsub : Complex.I - w ≠ 0 := by simpa [sub_eq_add_neg] using hIw
      simp only [den1, hσ, Bool.false_eq_true, ↓reduceIte, eval_mul, eval_pow, eval_sub, eval_add,
        eval_C, eval_X, mul_eq_zero] at h0
      rcases h0 with hIw0 | hdiff0
      · exact hIsub (pow_eq_zero_of_ne_zero hlk_ne hIw0)
      · have hcay_eq : Complex.cayleyUHP (-w) ^ m = (Complex.exp (Complex.I * (φ k : ℂ)))⁻¹ := by
          have hc : Complex.cayleyUHP (-w) = (Complex.I + w) / (Complex.I - w) := by
            simp only [Complex.cayleyUHP_def, sub_neg_eq_add, ← sub_eq_add_neg]
          rw [hc, div_pow, div_eq_iff (pow_ne_zero m hIsub)]; exact sub_eq_zero.mp hdiff0
        have hnorm1 : ‖Complex.cayleyUHP (-w)‖ ^ m = 1 := by
          rw [← norm_pow, hcay_eq, norm_inv, norm_exp_I_mul_ofReal, inv_one]
        have hpow_lt := pow_lt_one₀ (_root_.norm_nonneg _)
          ((Complex.norm_cayleyUHP_lt_one_iff hIw).mpr hneg_im) (by omega : m ≠ 0)
        linarith
    · simp only [hσ, Complex.octantSign_true, one_mul] at hw
      have hIw := add_I_ne_zero_of_im_nonneg' hw.le
      simp only [den1, hσ, ↓reduceIte, eval_mul, eval_pow, eval_sub, eval_add,
        eval_C, eval_X, mul_eq_zero] at h0
      rcases h0 with hIw0 | hdiff0
      · exact hIw (pow_eq_zero_of_ne_zero hlk_ne hIw0)
      · have hcay_eq : Complex.cayleyUHP w ^ m = Complex.exp (Complex.I * (φ k : ℂ)) := by
          rw [Complex.cayleyUHP_def, div_pow, div_eq_iff (pow_ne_zero m hIw)]
          exact sub_eq_zero.mp hdiff0
        have hnorm1 : ‖Complex.cayleyUHP w‖ ^ m = 1 := by
          rw [← norm_pow, hcay_eq, norm_exp_I_mul_ofReal]
        have hpow_lt := pow_lt_one₀ (_root_.norm_nonneg _)
          ((Complex.norm_cayleyUHP_lt_one_iff hIw).mpr hw) (by omega : m ≠ 0)
        linarith
  have hden_ne : ∀ k : Fin n, den1 k ≠ 0 := fun k h0 ↦
    hden_ne_uhp k ((Complex.octantSign (σ k) : ℂ) * Complex.I)
      (by simp [Complex.octantSign_ne_zero]) (by simp [h0])
  refine ⟨P_σ, den1, hden_ne, fun z ↦ ?_, ?_⟩
  · have hcoord : ∀ k : Fin n,
        octantFactor m (σ k) (φ k) (z k) / (1 + z k ^ 2) ^ l k =
          (num1 k).eval (z k) / (den1 k).eval (z k) := fun k ↦ by
      have hsq : 1 + z k ^ 2 = -((Complex.I - z k) * (Complex.I + z k)) := by
        ring_nf; rw [Complex.I_sq]; ring
      have hlk_ne : l k ≠ 0 := by have := hl1 k; omega
      have hml_ne : m - l k ≠ 0 := by have := hlm k; omega
      by_cases hIsub : Complex.I - z k = 0
      · rw [show (1 + z k ^ 2) ^ l k = 0 by rw [hsq, hIsub, zero_mul, neg_zero, zero_pow hlk_ne],
          div_zero]
        cases hσ : σ k <;> simp [den1, num1, hσ, hIsub, zero_pow hlk_ne, zero_pow hml_ne]
      · by_cases hIadd : Complex.I + z k = 0
        · rw [show (1 + z k ^ 2) ^ l k = 0 by rw [hsq, hIadd, mul_zero, neg_zero, zero_pow hlk_ne],
            div_zero]
          cases hσ : σ k <;> simp [den1, num1, hσ, hIadd, zero_pow hlk_ne, zero_pow hml_ne]
        · set a := Complex.I - z k; set b := Complex.I + z k
          set e := Complex.exp (Complex.I * (φ k : ℂ))
          have ha_pow : a ^ m = a ^ (m - l k) * a ^ l k := by
            rw [← pow_add, Nat.sub_add_cancel (hlm k).le]
          have hb_pow : b ^ m = b ^ (m - l k) * b ^ l k := by
            rw [← pow_add, Nat.sub_add_cancel (hlm k).le]
          have hsign_ne : (-1 : ℂ) ^ l k ≠ 0 := pow_ne_zero _ (by norm_num)
          have hsq1 : ((-1 : ℂ) ^ l k) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
          cases hσ : σ k
          · simp only [octantFactor, num1, den1, hσ, Bool.false_eq_true, ↓reduceIte,
              eval_pow, eval_mul, eval_sub, eval_add, eval_C, eval_X,
              Complex.cayleyUHP_def, hsq]
            rw [neg_eq_neg_one_mul (a * b), mul_pow (-1 : ℂ) (a * b), mul_pow a b]
            change ((a / b) ^ m)⁻¹ / (((a / b) ^ m)⁻¹ - e⁻¹) /
              ((-1 : ℂ) ^ l k * (a ^ l k * b ^ l k)) =
              (-1 : ℂ) ^ l k * b ^ (m - l k) / (a ^ l k * (b ^ m - e⁻¹ * a ^ m))
            rw [div_pow, inv_div, hb_pow]
            by_cases hden0 : b ^ (m - l k) * b ^ l k - e⁻¹ * a ^ m = 0
            · simp [sub_eq_zero.mp hden0, pow_ne_zero m hIsub]
            · have h1 : (b ^ (m - l k) * b ^ l k) / a ^ m - e⁻¹ ≠ 0 := fun h0 ↦ hden0 <| by
                have h2 := congr_arg (· * a ^ m) h0
                simpa [sub_mul, div_mul_cancel₀ _ (pow_ne_zero m hIsub)] using h2
              field_simp [pow_ne_zero m hIsub, pow_ne_zero (l k) hIsub,
                pow_ne_zero (l k) hIadd, hsign_ne, h1, hden0]
              simp [hsq1, one_div]
          · simp only [octantFactor, num1, den1, hσ, ↓reduceIte,
              eval_pow, eval_mul, eval_sub, eval_add, eval_C, eval_X,
              Complex.cayleyUHP_def, hsq]
            rw [neg_eq_neg_one_mul (a * b), mul_pow (-1 : ℂ) (a * b), mul_pow a b]
            change (a / b) ^ m / ((a / b) ^ m - e) /
              ((-1 : ℂ) ^ l k * (a ^ l k * b ^ l k)) =
              (-1 : ℂ) ^ l k * a ^ (m - l k) / (b ^ l k * (a ^ m - e * b ^ m))
            rw [div_pow, ha_pow]
            by_cases hden0 : a ^ (m - l k) * a ^ l k - e * b ^ m = 0
            · simp [sub_eq_zero.mp hden0, pow_ne_zero m hIadd]
            · have h1 : (a ^ (m - l k) * a ^ l k) / b ^ m - e ≠ 0 := fun h0 ↦ hden0 <| by
                have h2 := congr_arg (· * b ^ m) h0
                simpa [sub_mul, div_mul_cancel₀ _ (pow_ne_zero m hIadd)] using h2
              field_simp [pow_ne_zero m hIadd, pow_ne_zero (l k) hIsub,
                pow_ne_zero (l k) hIadd, hsign_ne, h1, hden0]
              simp [hsq1, one_div]
    simp only [rOctParam, P_σ, rationalApproxDenom_def, map_mul, map_prod, eval_aeval_X]
    calc (∏ k : Fin n, octantFactor m (σ k) (φ k) (z k)) *
          (MvPolynomial.eval z P / ∏ j : Fin n, (1 + z j ^ 2) ^ l j)
          = MvPolynomial.eval z P *
              ((∏ k : Fin n, octantFactor m (σ k) (φ k) (z k)) /
                ∏ j : Fin n, (1 + z j ^ 2) ^ l j) := by ring
      _ = MvPolynomial.eval z P *
              ∏ k : Fin n, (octantFactor m (σ k) (φ k) (z k) / (1 + z k ^ 2) ^ l k) := by
            rw [← Finset.prod_div_distrib]
      _ = (MvPolynomial.eval z P * ∏ x : Fin n, (num1 x).eval (z x)) /
              ∏ k : Fin n, (den1 k).eval (z k) := by
            rw [Finset.prod_congr rfl fun k _ ↦ hcoord k, Finset.prod_div_distrib]; ring
  · have hprod_diff : Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ k : Fin n, (den1 k).eval (z k)) := by
      classical
      suffices ∀ s : Finset (Fin n),
          Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ k ∈ s, (den1 k).eval (z k)) from
        this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp [differentiable_const]
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((den1 a).differentiable.comp (differentiable_apply a)).fun_mul ih
    intro z hz
    have hnum_at : DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P_σ) z :=
      differentiable_mvPolynomial_eval P_σ z
    have hden_at :
        DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ ∏ k : Fin n, (den1 k).eval (z k)) z :=
      hprod_diff z
    simp_rw [div_eq_mul_inv]
    refine (hnum_at.fun_mul (hden_at.fun_inv fun hprod0 ↦ ?_)).differentiableWithinAt
    obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact hden_ne_uhp k (z k)
      (Complex.mem_octantCone_iff.mp ((Complex.mem_imagTubeDomain_iff (z := z)).mp hz) k) hk0

/-- **Lemma 3.3** (Deng–Li–Qian): every rational function `R ∈ L^p(ℝ^n) ∩ 𝒜` (`0 < p < 1`)
decomposes into `2^n` rational Hardy functions `F_σ ∈ H^p(T_{\Gamma_σ})` whose boundary limits
sum to `R` almost everywhere and satisfy `∑_σ ‖F_σ‖_{H^p}^p ≤ C_{np} ‖R‖_p^p`. -/
theorem lemma_3_3 {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {R : (Fin n → ℂ) → ℂ} (hR : R ∈ rationalApproxClass n)
    (hint : Integrable (fun x : Fin n → ℝ ↦ ‖R (fun j ↦ (x j : ℂ))‖ ^ p) volume) :
    ∃ (R_oct : (Fin n → Bool) → (Fin n → ℂ) → ℂ)
      (F_oct : ∀ σ : Fin n → Bool, Complex.TubeHardy p (Complex.octantCone σ)),
      (∀ σ : Fin n → Bool, ∃ (P_σ : MvPolynomial (Fin n) ℂ) (Q_σ : Fin n → ℂ[X]),
        (∀ k : Fin n, Q_σ k ≠ 0) ∧
        (∀ z : Fin n → ℂ,
          R_oct σ z = MvPolynomial.eval z P_σ / ∏ k : Fin n, (Q_σ k).eval (z k)) ∧
        (∀ z ∈ Complex.imagTubeDomain (Complex.octantCone σ), F_oct σ z = R_oct σ z)) ∧
      (∀ᵐ x : Fin n → ℝ ∂volume,
        ∑ σ : Fin n → Bool, R_oct σ (fun j ↦ (x j : ℂ)) = R (fun j ↦ (x j : ℂ))) ∧
      (∀ᵐ x : Fin n → ℝ ∂volume,
        ∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryValue σ (F_oct σ) x =
          R (fun j ↦ (x j : ℂ))) ∧
      (∑ σ : Fin n → Bool, ‖F_oct σ‖ ^ p ≤
        decompConstC n p * ∫ x : Fin n → ℝ, ‖R (fun j ↦ (x j : ℂ))‖ ^ p) := by
  have : Fact (0 < p) := ⟨hp0⟩
  obtain ⟨P, l, hdeg, hval⟩ := hR
  have hl1 : ∀ k : Fin n, 1 ≤ l k := one_le_of_mem_rationalApproxClass hdeg
  let m : ℕ := Finset.univ.sup l + n + 1
  have hlm : ∀ k : Fin n, l k < m := fun k ↦ by
    have hle : l k ≤ Finset.univ.sup l := Finset.le_sup (Finset.mem_univ k); omega
  have hm1 : 1 ≤ m := by omega
  have hR_meas : Measurable R := by
    rw [show R = fun z : Fin n → ℂ ↦ MvPolynomial.eval z P / rationalApproxDenom l z from
      funext hval]
    refine (differentiable_mvPolynomial_eval P).continuous.measurable.div ?_
    rw [show rationalApproxDenom l = fun z : Fin n → ℂ ↦ ∏ j : Fin n, (1 + z j ^ 2) ^ l j from
      funext fun z ↦ rationalApproxDenom_def l z]
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      ((measurable_const.add ((measurable_pi_apply k).pow_const 2)).pow_const (l k))
  obtain ⟨φ, _, hint_σ, hφ_int_le⟩ := exists_angle_sum_rOctParam_integral_le hp0 hp1 hR_meas hint m
  let R_oct : (Fin n → Bool) → (Fin n → ℂ) → ℂ := fun σ z ↦ rOctParam R m φ σ z
  have hrat_data : ∀ σ : Fin n → Bool,
      ∃ (P_σ : MvPolynomial (Fin n) ℂ) (Q_σ : Fin n → ℂ[X]),
        (∀ k : Fin n, Q_σ k ≠ 0) ∧
        (∀ z : Fin n → ℂ,
          R_oct σ z = MvPolynomial.eval z P_σ / ∏ k : Fin n, (Q_σ k).eval (z k)) ∧
        DifferentiableOn ℂ
          (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P_σ / ∏ k : Fin n, (Q_σ k).eval (z k))
          (Complex.imagTubeDomain (Complex.octantCone σ)) := fun σ ↦ by
    obtain ⟨P_σ, Q_σ, hQ_σ, heq_σ, hhol_σ⟩ := rOctParam_rational_and_holomorphic P l hl1 hlm φ σ
    refine ⟨P_σ, Q_σ, hQ_σ, fun z ↦ ?_, hhol_σ⟩
    have hR_eq := hval z; simp only [R_oct, rOctParam, hR_eq]; exact heq_σ z
  let P_σ : (Fin n → Bool) → MvPolynomial (Fin n) ℂ := fun σ ↦ (hrat_data σ).choose
  let Q_σ : (Fin n → Bool) → Fin n → ℂ[X] := fun σ ↦ (hrat_data σ).choose_spec.choose
  have hQ_σ : ∀ σ k, Q_σ σ k ≠ 0 := fun σ ↦ (hrat_data σ).choose_spec.choose_spec.1
  have heq_σ : ∀ σ z, R_oct σ z =
      MvPolynomial.eval z (P_σ σ) / ∏ k : Fin n, (Q_σ σ k).eval (z k) :=
    fun σ ↦ (hrat_data σ).choose_spec.choose_spec.2.1
  have hth_σ : ∀ σ : Fin n → Bool, Complex.IsTubeHardy p (Complex.octantCone σ) (R_oct σ) :=
    fun σ ↦ by
      have hhol_σ : DifferentiableOn ℂ
          (fun z : Fin n → ℂ ↦ MvPolynomial.eval z (P_σ σ) / ∏ k : Fin n, (Q_σ σ k).eval (z k))
          (Complex.imagTubeDomain (Complex.octantCone σ)) :=
        (hrat_data σ).choose_spec.choose_spec.2.2
      have hint_rat : Integrable
          (fun x : Fin n → ℝ ↦
            ‖MvPolynomial.eval (fun k ↦ (x k : ℂ)) (P_σ σ) /
              ∏ k : Fin n, (Q_σ σ k).eval (x k : ℂ)‖ ^ p) volume :=
        (hint_σ σ).congr (Eventually.of_forall fun x ↦ by dsimp only; rw [← heq_σ σ])
      exact (corollary_3_1 hp0 hp1 σ (P_σ σ) (Q_σ σ) (hQ_σ σ) hhol_σ hint_rat).congr_imagTubeDomain
        fun z _ ↦ (heq_σ σ z).symm
  let F_oct : ∀ σ : Fin n → Bool, Complex.TubeHardy p (Complex.octantCone σ) :=
    fun σ ↦ Complex.TubeHardy.mkOfIsTubeHardy (R_oct σ) (hth_σ σ)
  have hbv_ae : ∀ σ : Fin n → Bool,
      Complex.TubeHardy.tubeBoundaryValue σ (F_oct σ) =ᵐ[volume]
        fun x : Fin n → ℝ ↦ R_oct σ (fun j ↦ (x j : ℂ)) := fun σ ↦ by
    have hcont_ae : ∀ᵐ x : Fin n → ℝ ∂volume, ContinuousAt (R_oct σ) (fun j ↦ (x j : ℂ)) := by
      have hfin_k : ∀ k : Fin n, ∀ᵐ x : Fin n → ℝ ∂volume, (Q_σ σ k).eval (x k : ℂ) ≠ 0 := fun k ↦
        ae_coord_notMem_of_finite k (S := {r : ℝ | (Q_σ σ k).eval (r : ℂ) = 0})
          (((Finset.finite_toSet _).image (fun a : ℂ ↦ a.re)).subset fun r hr ↦
            ⟨(r : ℂ), Multiset.mem_toFinset.mpr ((mem_roots (hQ_σ σ k)).mpr hr), by simp⟩)
      filter_upwards [ae_all_iff.mpr hfin_k] with x hx
      rw [show R_oct σ = fun z : Fin n → ℂ ↦
          MvPolynomial.eval z (P_σ σ) / ∏ k : Fin n, (Q_σ σ k).eval (z k) from funext (heq_σ σ)]
      exact (differentiable_mvPolynomial_eval (P_σ σ)).continuous.continuousAt.div
        (by fun_prop : Continuous (fun z : Fin n → ℂ ↦
          ∏ k : Fin n, (Q_σ σ k).eval (z k))).continuousAt
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hx k)
    filter_upwards [Complex.TubeHardy.ae_tendsto_tubeNTBL σ (F_oct σ), hcont_ae] with
      x hx_nt hx_cont
    let seq : ℕ → Fin n → ℂ := fun k ↦
      Complex.tubePoint x (fun i ↦ Complex.octantSign (σ i) / ((k : ℝ) + 2))
    have hseq_mem : ∀ k : ℕ, seq k ∈ Complex.tubeStolzCone σ (fun _ ↦ 1) x := fun k ↦
      Complex.tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one) fun i ↦ by
        rw [← mul_div_assoc, ← sq, Complex.octantSign_sq]; positivity
    have hseq_tend : Tendsto seq atTop
        (𝓝[Complex.tubeStolzCone σ (fun _ ↦ 1) x] (fun i ↦ (x i : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun i ↦ ?_,
        Eventually.of_forall hseq_mem⟩
      have ht : Tendsto (fun k : ℕ ↦ Complex.octantSign (σ i) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [seq, Complex.tubePoint_apply] using
        tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0 |>.comp ht).mul_const Complex.I)
    have h2 : Tendsto (fun k : ℕ ↦ F_oct σ (seq k)) atTop (𝓝 (R_oct σ (fun i ↦ (x i : ℂ)))) := by
      rw [show (fun k : ℕ ↦ F_oct σ (seq k)) = fun k : ℕ ↦ R_oct σ (seq k) from
        funext fun k ↦ Complex.TubeHardy.mkOfIsTubeHardy_apply_of_mem (hseq_mem k).1]
      exact hx_cont.tendsto.comp (tendsto_nhdsWithin_iff.mp hseq_tend).1
    exact tendsto_nhds_unique ((hx_nt (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).comp hseq_tend) h2
  refine ⟨R_oct, F_oct,
    fun σ ↦ ⟨P_σ σ, Q_σ σ, hQ_σ σ, heq_σ σ,
      fun z hz ↦ Complex.TubeHardy.mkOfIsTubeHardy_apply_of_mem hz⟩,
    ae_sum_rOctParam_eq R hm1 φ, ?_, ?_⟩
  · filter_upwards [ae_sum_rOctParam_eq R hm1 φ, ae_all_iff.mpr hbv_ae] with x hsum hbv
    calc ∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryValue σ (F_oct σ) x
          = ∑ σ : Fin n → Bool, R_oct σ (fun j ↦ (x j : ℂ)) :=
            Finset.sum_congr rfl fun σ _ ↦ hbv σ
      _ = R (fun j ↦ (x j : ℂ)) := hsum
  · have hnorm_eq : ∀ σ : Fin n → Bool,
        ‖F_oct σ‖ ^ p = ∫ x : Fin n → ℝ, ‖R_oct σ (fun j ↦ (x j : ℂ))‖ ^ p := fun σ ↦ by
      rw [← Complex.TubeHardy.integral_norm_tubeBoundaryValue_rpow σ (F_oct σ)]
      exact integral_congr_ae ((hbv_ae σ).mono fun x hx ↦ by dsimp only; rw [hx])
    simp_rw [hnorm_eq]; exact hφ_int_le

end Lemma33

end Papers.arxiv_1711_04918
