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

public import Papers.arxiv_1711_04918.Defs
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# One-Dimensional Rational Functions in Upper Half-Plane Hardy Spaces (Lemma 3.1-1)

This module formalizes **Lemma 3.1-1** from Guan-Tie Deng, Hai-Chou Li, and Tao Qian, *"Hardy
Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational Approximation"*
(`arXiv:1711.04918v1`): if $0 < p < 1$ and $R(z) = P(z)/Q(z)$ is holomorphic on the upper
half-plane $\mathbb{C}_+$ with $R \in L^p(\mathbb{R})$, then $R \in H^p(\mathbb{C}_+)$.

All declarations are isolated inside `namespace Papers.arxiv_1711_04918`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1711_04918

section OneDRationalLemma311

private lemma norm_sub_uhp_ge_real {a : ℂ} (ha : a.im ≤ 0) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(x : ℂ) - a‖ ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - a‖ := by
  have hsq : ‖(x : ℂ) - a‖ ^ 2 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - a‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    nlinarith
  nlinarith [norm_nonneg ((x : ℂ) - a), norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I - a)]

private lemma norm_eval_uhp_ge_real (Q : ℂ[X]) (hroots : ∀ a ∈ Q.roots, a.im ≤ 0)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖Q.eval (x : ℂ)‖ ≤ ‖Q.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  have hsp : Q.Splits := IsAlgClosed.splits Q
  rw [hsp.eval_eq_prod_roots, hsp.eval_eq_prod_roots, norm_mul, norm_mul,
    Multiset.norm_prod, Multiset.norm_prod, Multiset.map_map, Multiset.map_map]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hfin : ∀ s : Multiset ℂ, (∀ a ∈ s, a.im ≤ 0) →
      (s.map fun a ↦ ‖(x : ℂ) - a‖).prod ≤
        (s.map fun a ↦ ‖(x : ℂ) + (y : ℂ) * Complex.I - a‖).prod := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      refine mul_le_mul (norm_sub_uhp_ge_real (hs a (Multiset.mem_cons_self a s)) x hy)
        (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
        (Multiset.prod_nonneg fun r hr ↦ by
          obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg _)
        (norm_nonneg _)
  exact hfin Q.roots hroots

private lemma norm_eval_le_const_mul_rpow (P : ℂ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖P.eval z‖ ≤ C * ‖z‖ ^ P.natDegree := by
  refine ⟨(∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) + 1, by positivity, fun z hz ↦ ?_⟩
  rw [eval_eq_sum_range]
  calc
    ‖∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * ‖z‖ ^ i := by
        simp [norm_pow]
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * ‖z‖ ^ P.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hi_le) (norm_nonneg _)
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) * ‖z‖ ^ P.natDegree := by
        rw [Finset.sum_mul]
    _ ≤ ((∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) + 1) * ‖z‖ ^ P.natDegree := by
        nlinarith [pow_nonneg (norm_nonneg z) P.natDegree]

private lemma norm_eval_ge_const_mul_rpow (Q : ℂ[X]) (hQ : Q ≠ 0) :
    ∃ (R₀ c : ℝ), 1 ≤ R₀ ∧ 0 < c ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ → c * ‖z‖ ^ Q.natDegree ≤ ‖Q.eval z‖ := by
  have hsp : Q.Splits := IsAlgClosed.splits Q
  let M : ℝ := (Q.roots.map fun a ↦ ‖a‖).sum + 1
  have hM1 : 1 ≤ M := by
    have hsum : 0 ≤ (Q.roots.map fun a ↦ ‖a‖).sum :=
      Multiset.sum_nonneg fun r hr ↦ by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg _
    dsimp [M]; linarith
  have ha_le : ∀ a ∈ Q.roots, ‖a‖ ≤ M := fun a ha ↦ by
    have hmem : ‖a‖ ∈ Q.roots.map fun b ↦ ‖b‖ := Multiset.mem_map.mpr ⟨a, ha, rfl⟩
    have hle := Multiset.single_le_sum
      (fun r hr ↦ by obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg _)
      ‖a‖ hmem
    dsimp [M]; linarith
  have hlc : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hQ)
  refine ⟨2 * M, ‖Q.leadingCoeff‖ * (1 / 2 : ℝ) ^ Q.natDegree, by linarith, by positivity,
    fun z hz ↦ ?_⟩
  rw [hsp.eval_eq_prod_roots, norm_mul, Multiset.norm_prod, Multiset.map_map]
  have hdeg : Q.roots.card = Q.natDegree := splits_iff_card_roots.mp hsp
  have hprod : ((1 / 2 : ℝ) * ‖z‖) ^ Q.roots.card ≤ (Q.roots.map fun a ↦ ‖z - a‖).prod := by
    have hfin : ∀ s : Multiset ℂ, (∀ a ∈ s, ‖a‖ ≤ M) →
        ((1 / 2 : ℝ) * ‖z‖) ^ s.card ≤ (s.map fun a ↦ ‖z - a‖).prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
        have haM := hs a (Multiset.mem_cons_self a s)
        have hza : (1 / 2 : ℝ) * ‖z‖ ≤ ‖z - a‖ := by
          have htri := norm_sub_norm_le z a
          linarith
        refine mul_le_mul hza (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
          (by positivity) (norm_nonneg _)
    exact hfin Q.roots ha_le
  rw [hdeg, mul_pow] at hprod
  calc
    ‖Q.leadingCoeff‖ * (1 / 2 : ℝ) ^ Q.natDegree * ‖z‖ ^ Q.natDegree
        = ‖Q.leadingCoeff‖ * ((1 / 2 : ℝ) ^ Q.natDegree * ‖z‖ ^ Q.natDegree) := by ring
    _ ≤ ‖Q.leadingCoeff‖ * (Q.roots.map fun a ↦ ‖z - a‖).prod :=
        mul_le_mul_of_nonneg_left hprod hlc.le

private lemma natDegree_lt_of_rational_integrable {p : ℝ} (hp0 : 0 < p)
    {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hint : Integrable (fun x : ℝ ↦ ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ ^ p) volume) :
    P.natDegree < Q.natDegree ∧ 1 < ((Q.natDegree - P.natDegree : ℕ) : ℝ) * p := by
  obtain ⟨CP, hCP, hP_ub⟩ := norm_eval_le_const_mul_rpow P
  obtain ⟨RQ, cQ, hRQ1, hcQ, hQ_lb⟩ := norm_eval_ge_const_mul_rpow Q hQ
  obtain ⟨RP, cP, hRP1, hcP, hP_lb⟩ := norm_eval_ge_const_mul_rpow P hP
  obtain ⟨CQ, hCQ, hQ_ub⟩ := norm_eval_le_const_mul_rpow Q
  let R₀ : ℝ := max RQ RP
  have hR₀1 : 1 ≤ R₀ := le_trans hRQ1 (le_max_left _ _)
  have hlt_deg : P.natDegree < Q.natDegree := by
    by_contra hge
    push Not at hge
    let κ : ℝ := (cP / CQ) ^ p
    have hκ : 0 < κ := Real.rpow_pos_of_pos (div_pos hcP hCQ) p
    have hlow : ∀ x : ℝ, R₀ ≤ x → κ ≤ ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ ^ p := fun x hx ↦ by
      have hx1 : 1 ≤ x := le_trans hR₀1 hx
      have hnx : ‖(x : ℂ)‖ = x := by simp [Real.norm_of_nonneg (zero_le_one.trans hx1)]
      have hP1 := hP_lb (x : ℂ) (by rw [hnx]; exact le_trans (le_max_right _ _) hx)
      have hQ1 := hQ_ub (x : ℂ) (by rw [hnx]; exact hx1)
      have hQ_lb_x := hQ_lb (x : ℂ) (by rw [hnx]; exact le_trans (le_max_left _ _) hx)
      rw [hnx] at hP1 hQ1 hQ_lb_x
      have hpow_le : x ^ Q.natDegree ≤ x ^ P.natDegree := pow_le_pow_right₀ hx1 hge
      have hQ_pos : 0 < ‖Q.eval (x : ℂ)‖ :=
        lt_of_lt_of_le (mul_pos hcQ (pow_pos (zero_lt_one.trans_le hx1) Q.natDegree)) hQ_lb_x
      have hdiv : cP / CQ ≤ ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ := by
        rw [norm_div, le_div_iff₀ hQ_pos]
        calc
          cP / CQ * ‖Q.eval (x : ℂ)‖ ≤ cP / CQ * (CQ * x ^ Q.natDegree) :=
            mul_le_mul_of_nonneg_left hQ1 (div_nonneg hcP.le hCQ.le)
          _ = cP * x ^ Q.natDegree := by field_simp [hCQ.ne']
          _ ≤ cP * x ^ P.natDegree := mul_le_mul_of_nonneg_left hpow_le hcP.le
          _ ≤ ‖P.eval (x : ℂ)‖ := hP1
      exact Real.rpow_le_rpow (by positivity) hdiv hp0.le
    have hnot : ¬ IntegrableOn (fun _ : ℝ ↦ κ) (Ioi R₀) volume := by
      intro hci
      have hfin : ∫⁻ _ : ℝ in Ioi R₀, ‖κ‖ₑ < ⊤ := hci.2
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi,
        ENNReal.mul_top (eNorm_ne_zero.mpr hκ.ne')] at hfin
      exact lt_irrefl ⊤ hfin
    refine hnot ((hint.integrableOn (s := Ioi R₀)).mono'
      (aestronglyMeasurable_const) (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_))
    rw [Real.norm_of_nonneg hκ.le]
    exact hlow x (le_of_lt hx)
  refine ⟨hlt_deg, ?_⟩
  let d : ℕ := Q.natDegree - P.natDegree
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt_deg
  let κ : ℝ := (cP / CQ) ^ p
  have hκ : 0 < κ := Real.rpow_pos_of_pos (div_pos hcP hCQ) p
  have hlow_rpow : ∀ x : ℝ, R₀ ≤ x →
      κ * x ^ (-(d : ℝ) * p) ≤ ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ ^ p := fun x hx ↦ by
    have hx1 : 1 ≤ x := le_trans hR₀1 hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hnx : ‖(x : ℂ)‖ = x := by simp [Real.norm_of_nonneg hx0.le]
    have hP1 := hP_lb (x : ℂ) (by rw [hnx]; exact le_trans (le_max_right _ _) hx)
    have hQ1 := hQ_ub (x : ℂ) (by rw [hnx]; exact hx1)
    have hQ_lb_x := hQ_lb (x : ℂ) (by rw [hnx]; exact le_trans (le_max_left _ _) hx)
    rw [hnx] at hP1 hQ1 hQ_lb_x
    have hpow_eq : x ^ P.natDegree / x ^ Q.natDegree = x ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast x P.natDegree, ← Real.rpow_natCast x Q.natDegree,
        ← Real.rpow_sub hx0]
      congr 1
      have : (Q.natDegree : ℝ) = (P.natDegree : ℝ) + (d : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hlt_deg.le).symm
      linarith
    have hQ_pos : 0 < ‖Q.eval (x : ℂ)‖ :=
      lt_of_lt_of_le (mul_pos hcQ (pow_pos hx0 Q.natDegree)) hQ_lb_x
    have hdiv : (cP / CQ) * x ^ (-(d : ℝ)) ≤ ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ := by
      rw [norm_div, le_div_iff₀ hQ_pos]
      calc
        cP / CQ * x ^ (-(d : ℝ)) * ‖Q.eval (x : ℂ)‖
            ≤ cP / CQ * x ^ (-(d : ℝ)) * (CQ * x ^ Q.natDegree) :=
              mul_le_mul_of_nonneg_left hQ1
                (mul_nonneg (div_nonneg hcP.le hCQ.le) (Real.rpow_nonneg hx0.le _))
        _ = cP * (x ^ (-(d : ℝ)) * x ^ Q.natDegree) := by field_simp [hCQ.ne']
        _ = cP * x ^ P.natDegree := by
            rw [← hpow_eq, div_mul_cancel₀ _ (pow_ne_zero _ hx0.ne')]
        _ ≤ ‖P.eval (x : ℂ)‖ := hP1
    calc
      κ * x ^ (-(d : ℝ) * p) = ((cP / CQ) * x ^ (-(d : ℝ))) ^ p := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
      _ ≤ ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ ^ p :=
        Real.rpow_le_rpow (by positivity) hdiv hp0.le
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(d : ℝ) * p)) (Ioi R₀) volume := by
    refine ((hint.integrableOn (s := Ioi R₀)).const_mul κ⁻¹).mono'
      ((Measurable.aestronglyMeasurable (measurable_id.pow_const _)).restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_trans hR₀1 (le_of_lt hx))) _)]
    have hle := hlow_rpow x (le_of_lt hx)
    calc
      x ^ (-(d : ℝ) * p) = κ⁻¹ * (κ * x ^ (-(d : ℝ) * p)) := by field_simp [hκ.ne']
      _ ≤ κ⁻¹ * ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ ^ p :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hκ.le)
  by_contra hle1
  push Not at hle1
  have hge_neg1 : -1 ≤ -(d : ℝ) * p := by linarith
  exact not_integrableOn_Ioi_rpow_of_neg_one_le hge_neg1 hint_rpow

/-- **Lemma 3.1-1** (Deng–Qian): if $0 < p < 1$ and $R(z) = P(z)/Q(z)$ is holomorphic on the
upper half-plane $\mathbb{C}_+$ with $R \in L^p(\mathbb{R})$, then $R \in H^p(\mathbb{C}_+)$. -/
theorem isTubeHardy_oneD_of_rational {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (P Q : ℂ[X]) (hQ : Q ≠ 0)
    (hhol : DifferentiableOn ℂ (fun z : ℂ ↦ P.eval z / Q.eval z) {z : ℂ | 0 < z.im})
    (hint : Integrable (fun x : ℝ ↦ ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ ^ p) volume) :
    Complex.IsTubeHardy p (Complex.firstOctant 1)
      (fun z : Fin 1 → ℂ ↦ P.eval (z 0) / Q.eval (z 0)) := by
  have hdiff1 : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ P.eval (z 0) / Q.eval (z 0))
      (Complex.imagTubeDomain (Complex.firstOctant 1)) := by
    refine hhol.comp (differentiable_apply (0 : Fin 1)).differentiableOn fun z hz ↦ ?_
    exact Complex.mem_firstOctant_iff.mp ((Complex.mem_imagTubeDomain_iff (z := z)).mp hz) 0
  let D : ℂ[X] := EuclideanDomain.gcd P Q
  have hD : D ≠ 0 := fun h0 ↦ hQ ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
  let P₁ : ℂ[X] := P / D
  let Q₁ : ℂ[X] := Q / D
  have hP_eq : P = D * P₁ :=
    (EuclideanDomain.mul_div_cancel' hD (EuclideanDomain.gcd_dvd_left P Q)).symm
  have hQ_eq : Q = D * Q₁ :=
    (EuclideanDomain.mul_div_cancel' hD (EuclideanDomain.gcd_dvd_right P Q)).symm
  have hQ₁ : Q₁ ≠ 0 := fun h0 ↦ hQ (by rw [hQ_eq, h0, mul_zero])
  have hbez : EuclideanDomain.gcdA P Q * P₁ + EuclideanDomain.gcdB P Q * Q₁ = 1 := by
    have hg := EuclideanDomain.gcd_eq_gcd_ab P Q
    have hmul : D * (EuclideanDomain.gcdA P Q * P₁ + EuclideanDomain.gcdB P Q * Q₁) = D * 1 := by
      calc
        D * (EuclideanDomain.gcdA P Q * P₁ + EuclideanDomain.gcdB P Q * Q₁)
            = (D * P₁) * EuclideanDomain.gcdA P Q + (D * Q₁) * EuclideanDomain.gcdB P Q := by ring
        _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by
            rw [← hP_eq, ← hQ_eq]
        _ = D := hg.symm
        _ = D * 1 := (mul_one D).symm
    exact mul_left_cancel₀ hD hmul
  have hroots_Q₁ : ∀ a ∈ Q₁.roots, a.im ≤ 0 := by
    intro a ha
    by_contra hpos
    push Not at hpos
    have hQa : Q₁.eval a = 0 := (mem_roots hQ₁).mp ha
    have hPa : P₁.eval a ≠ 0 := by
      intro h0
      have h1 := congr_arg (eval a) hbez
      simp [eval_add, eval_mul, h0, hQa] at h1
    let bad : Finset ℂ := (D.roots.toFinset ∪ Q₁.roots.toFinset) \ {a}
    have hne_bad : ∀ b ∈ bad, 0 < dist a b := fun b hb ↦
      dist_pos.mpr (Ne.symm (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hb).2))
    let r : ℝ := min a.im (if hne : bad.Nonempty then bad.inf' hne (fun b ↦ dist a b) else 1)
    have hr : 0 < r := by
      refine lt_min hpos ?_
      split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr hne_bad
      · exact zero_lt_one
    let seq : ℕ → ℂ := fun k ↦ a + (r / ((k : ℝ) + 2) : ℂ)
    have hseq_im : ∀ k : ℕ, 0 < (seq k).im := fun k ↦ by
      dsimp [seq]
      norm_cast
      simpa using hpos
    have hseq_ne : ∀ k : ℕ, seq k ≠ a := fun k h ↦ by
      have h1 : ((r / ((k : ℝ) + 2) : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination h
      have h2 : r / ((k : ℝ) + 2) = 0 := Complex.ofReal_eq_zero.mp h1
      have : 0 < r / ((k : ℝ) + 2) := by positivity
      linarith
    have hseq_dist : ∀ k : ℕ, dist a (seq k) < r := fun k ↦ by
      rw [dist_comm, dist_eq_norm]
      have : seq k - a = ((r / ((k : ℝ) + 2) : ℝ) : ℂ) := by simp [seq]
      rw [this, Complex.norm_of_nonneg (by positivity)]
      have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_lt_self hr hk2
    have hD_ne : ∀ k : ℕ, D.eval (seq k) ≠ 0 := fun k h0 ↦ by
      have hm : seq k ∈ D.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hD).mpr h0)
      have hmb : seq k ∈ bad := Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ hm, Finset.notMem_singleton.mpr (hseq_ne k)⟩
      have hle : r ≤ dist a (seq k) := by
        dsimp [r]
        have hne : bad.Nonempty := ⟨seq k, hmb⟩
        rw [dite_eq_left hne]
        exact (min_le_right _ _).trans (Finset.inf'_le _ hmb)
      linarith [hseq_dist k]
    have hQ₁_ne : ∀ k : ℕ, Q₁.eval (seq k) ≠ 0 := fun k h0 ↦ by
      have hm : seq k ∈ Q₁.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hQ₁).mpr h0)
      have hmb : seq k ∈ bad := Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ hm, Finset.notMem_singleton.mpr (hseq_ne k)⟩
      have hle : r ≤ dist a (seq k) := by
        dsimp [r]
        have hne : bad.Nonempty := ⟨seq k, hmb⟩
        rw [dite_eq_left hne]
        exact (min_le_right _ _).trans (Finset.inf'_le _ hmb)
      linarith [hseq_dist k]
    have hlim_seq : Tendsto seq atTop (𝓝 a) := by
      have ht : Tendsto (fun k : ℕ ↦ r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp ht)
    have hlim_ratio : Tendsto (fun k : ℕ ↦ P.eval (seq k) / Q.eval (seq k)) atTop
        (𝓝 (P.eval a / Q.eval a)) :=
      ((hhol.continuousOn a hpos).continuousAt (isOpen_lt continuous_const Complex.continuous_im
        |>.mem_nhds hpos)).tendsto.comp hlim_seq
    have hlim_P₁ : Tendsto (fun k : ℕ ↦ P₁.eval (seq k)) atTop (𝓝 (P₁.eval a)) :=
      (P₁.continuous.tendsto a).comp hlim_seq
    have hlim_Q₁ : Tendsto (fun k : ℕ ↦ Q₁.eval (seq k)) atTop (𝓝 0) := by
      rw [← hQa]; exact (Q₁.continuous.tendsto a).comp hlim_seq
    have hprod_eq : ∀ k : ℕ, P₁.eval (seq k) =
        Q₁.eval (seq k) * (P.eval (seq k) / Q.eval (seq k)) := fun k ↦ by
      rw [hP_eq, hQ_eq, eval_mul, eval_mul,
        mul_div_mul_left _ _ (hD_ne k), mul_div_cancel₀ _ (hQ₁_ne k)]
    have hlim_prod : Tendsto (fun k : ℕ ↦ P₁.eval (seq k)) atTop (𝓝 0) := by
      simp_rw [hprod_eq]
      simpa using hlim_Q₁.mul hlim_ratio
    exact hPa (tendsto_nhds_unique hlim_P₁ hlim_prod)
  by_cases hP₁0 : P₁ = 0
  · have hzero_fn : (fun z : Fin 1 → ℂ ↦ P.eval (z 0) / Q.eval (z 0)) = 0 := by
      ext z; simp [hP_eq, hP₁0]
    rw [hzero_fn]
    exact Complex.isTubeHardy_zero hp0 _
  have hint_red : Integrable (fun x : ℝ ↦ ‖P₁.eval (x : ℂ) / Q₁.eval (x : ℂ)‖ ^ p) volume := by
    refine hint.congr ?_
    have hfin : ({x : ℝ | D.eval (x : ℂ) = 0}).Finite := by
      have hsub : {x : ℝ | D.eval (x : ℂ) = 0} ⊆
          (fun a : ℂ ↦ a.re) '' (D.roots.toFinset : Set ℂ) := by
        intro x hx
        refine ⟨(x : ℂ), Multiset.mem_toFinset.mpr ((mem_roots hD).mpr hx), by simp⟩
      exact (Finset.finite_toSet _).image _ |>.subset hsub
    filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with x hx
    rw [hP_eq, hQ_eq, eval_mul, eval_mul, mul_div_mul_left _ _ hx]
  obtain ⟨hlt_deg, hdp_gt1⟩ := natDegree_lt_of_rational_integrable hp0 hP₁0 hQ₁ hint_red
  let d : ℕ := Q₁.natDegree - P₁.natDegree
  obtain ⟨CP, hCP, hP_ub⟩ := norm_eval_le_const_mul_rpow P₁
  obtain ⟨RQ, cQ, hRQ1, hcQ, hQ_lb⟩ := norm_eval_ge_const_mul_rpow Q₁ hQ₁
  let M : ℝ := max RQ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hP_box : ∃ B_P : ℝ, 0 < B_P ∧ ∀ (x y : ℝ), |x| ≤ M → 0 ≤ y → y ≤ M →
      ‖P₁.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B_P := by
    have hcomp : IsCompact (Icc (-M) M ×ˢ Icc (0 : ℝ) M) := isCompact_Icc.prod isCompact_Icc
    have hcont : Continuous (fun q : ℝ × ℝ ↦ ‖P₁.eval ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖) :=
      P₁.continuous.norm.comp ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 1, by positivity, fun x y hx hy0 hyM ↦ ?_⟩
    have hmem : (x, y) ∈ Icc (-M) M ×ˢ Icc (0 : ℝ) M :=
      ⟨mem_Icc.mpr (abs_le.mp hx), ⟨hy0, hyM⟩⟩
    have h1 := hB (x, y) hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨B_P, hBP, hP_box⟩ := hP_box
  let C_tail : ℝ := CP * (2 : ℝ) ^ P₁.natDegree / cQ
  have hC_tail : 0 < C_tail := by positivity
  have htail_bound : ∀ (x y : ℝ), M < |x| → 0 < y →
      ‖P₁.eval ((x : ℂ) + (y : ℂ) * Complex.I) /
        Q₁.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ p ≤
        C_tail ^ p * |x| ^ (-(d : ℝ) * p) := by
    intro x y hxM hy
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hx_ge : |x| ≤ ‖z‖ := by
      have hre : z.re = x := by simp [z]
      rw [← hre]; exact Complex.abs_re_le_norm z
    have hy_ge : y ≤ ‖z‖ := by
      have him : z.im = y := by simp [z]
      rw [← him]; exact (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
    have hz_ge_M : M ≤ ‖z‖ := le_trans hxM.le hx_ge
    have hz_ge_1 : 1 ≤ ‖z‖ := le_trans hM1 hz_ge_M
    have hz_ge_RQ : RQ ≤ ‖z‖ := le_trans (le_max_left _ _) hz_ge_M
    have hP1 := hP_ub z hz_ge_1
    have hQ1 := hQ_lb z hz_ge_RQ
    have hnz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz_ge_1
    have hax_pos : 0 < |x| := lt_trans hM_pos hxM
    have hpow_le : ‖z‖ ^ P₁.natDegree / ‖z‖ ^ Q₁.natDegree ≤ |x| ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast ‖z‖ P₁.natDegree, ← Real.rpow_natCast ‖z‖ Q₁.natDegree,
        ← Real.rpow_sub hnz_pos]
      have hdeg_eq : (P₁.natDegree : ℝ) - (Q₁.natDegree : ℝ) = -(d : ℝ) := by
        have : (Q₁.natDegree : ℝ) = (P₁.natDegree : ℝ) + (d : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hlt_deg.le).symm
        linarith
      rw [hdeg_eq, Real.rpow_neg hnz_pos.le, Real.rpow_neg hax_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hax_pos _)
        (Real.rpow_le_rpow hax_pos.le hx_ge (Nat.cast_nonneg d))
    have hQ_pos : 0 < ‖Q₁.eval z‖ := lt_of_lt_of_le (mul_pos hcQ (pow_pos hnz_pos _)) hQ1
    have hdiv : ‖P₁.eval z / Q₁.eval z‖ ≤ C_tail * |x| ^ (-(d : ℝ)) := by
      rw [norm_div, div_le_iff₀ hQ_pos]
      calc
        ‖P₁.eval z‖ ≤ CP * ‖z‖ ^ P₁.natDegree := hP1
        _ = CP * 1 * ‖z‖ ^ P₁.natDegree := by ring
        _ ≤ CP * (2 : ℝ) ^ P₁.natDegree * ‖z‖ ^ P₁.natDegree := by
            gcongr; exact one_le_pow₀ one_le_two
        _ = C_tail * (‖z‖ ^ P₁.natDegree / ‖z‖ ^ Q₁.natDegree) * (cQ * ‖z‖ ^ Q₁.natDegree) := by
            dsimp [C_tail]
            field_simp [hcQ.ne', pow_ne_zero Q₁.natDegree hnz_pos.ne']
        _ ≤ C_tail * |x| ^ (-(d : ℝ)) * ‖Q₁.eval z‖ := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hpow_le hC_tail.le) hQ1
              (mul_nonneg hcQ.le (pow_nonneg (norm_nonneg z) _))
              (mul_nonneg hC_tail.le (Real.rpow_nonneg (abs_nonneg x) _))
    calc
      ‖P₁.eval z / Q₁.eval z‖ ^ p ≤ (C_tail * |x| ^ (-(d : ℝ))) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hdiv hp0.le
      _ = C_tail ^ p * |x| ^ (-(d : ℝ) * p) := by
        rw [Real.mul_rpow hC_tail.le (Real.rpow_nonneg (abs_nonneg x) _),
          ← Real.rpow_mul (abs_nonneg x)]
  let S_real : Finset ℂ := Q₁.roots.toFinset.filter fun a ↦ a.im = 0
  have hS_δ : ∀ a ∈ S_real, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.ball a.re δ, ‖P₁.eval a‖ / 2 ≤ ‖P₁.eval (x : ℂ)‖ := by
    intro a ha
    have ha_mem : a ∈ Q₁.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1
    have ha_im : a.im = 0 := (Finset.mem_filter.mp ha).2
    have hQa : Q₁.eval a = 0 := (mem_roots hQ₁).mp ha_mem
    have hPa : P₁.eval a ≠ 0 := by
      intro h0
      have h1 := congr_arg (eval a) hbez
      simp [eval_add, eval_mul, h0, hQa] at h1
    have hPa_pos : 0 < ‖P₁.eval a‖ := norm_pos_iff.mpr hPa
    have hcont_at : ContinuousAt (fun x : ℝ ↦ P₁.eval (x : ℂ)) a.re :=
      (P₁.continuous.comp Complex.continuous_ofReal).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hcont_at (‖P₁.eval a‖ / 2) (half_pos hPa_pos)
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    have ha_eq : (a.re : ℂ) = a := Complex.ext rfl ha_im.symm
    have hdist : ‖P₁.eval (x : ℂ) - P₁.eval a‖ < ‖P₁.eval a‖ / 2 := by
      have hδx := hδ hx
      rw [ha_eq] at hδx
      rwa [← dist_eq_norm]
    have htri := norm_sub_norm_le (P₁.eval a) (P₁.eval (x : ℂ))
    rw [norm_sub_rev] at htri
    linarith
  choose δ_root hδ_root_pos hδ_root_lb using hS_δ
  let U_roots : Set ℝ := ⋃ (a : ℂ) (ha : a ∈ S_real), Metric.ball a.re (δ_root a ha)
  have hU_open : IsOpen U_roots :=
    isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  let K_away : Set ℝ := Icc (-M) M \ U_roots
  have hK_comp : IsCompact K_away := isCompact_Icc.diff hU_open
  have hQ₁_ne_away : ∀ x ∈ K_away, Q₁.eval (x : ℂ) ≠ 0 := by
    intro x hx h0
    have hmem_rt : (x : ℂ) ∈ Q₁.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots hQ₁).mpr h0)
    have hmem_S : (x : ℂ) ∈ S_real := Finset.mem_filter.mpr ⟨hmem_rt, by simp⟩
    have hx_in : x ∈ U_roots := Set.mem_iUnion.mpr ⟨(x : ℂ), Set.mem_iUnion.mpr ⟨hmem_S, by
      simpa [Metric.mem_ball] using hδ_root_pos (x : ℂ) hmem_S⟩⟩
    exact hx.2 hx_in
  have hmQ_ex : ∃ m_Q : ℝ, 0 < m_Q ∧ ∀ x ∈ K_away, m_Q ≤ ‖Q₁.eval (x : ℂ)‖ := by
    rcases K_away.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, zero_lt_one, fun x hx ↦ by simp [hemp] at hx⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK_comp.exists_isMinOn hne
        (Q₁.continuous.norm.comp Complex.continuous_ofReal).continuousOn
      refine ⟨‖Q₁.eval (x₀ : ℂ)‖, norm_pos_iff.mpr (hQ₁_ne_away x₀ hx₀), fun x hx ↦ hmin hx⟩
  obtain ⟨m_Q, hmQ_pos, hmQ_lb⟩ := hmQ_ex
  let C_near : ℝ := ∑ a ∈ S_real, (B_P / (‖P₁.eval a‖ / 2)) ^ p
  have hC_near_nn : 0 ≤ C_near := Finset.sum_nonneg fun a _ ↦
    Real.rpow_nonneg (div_nonneg hBP.le (by positivity)) p
  let C_mid : ℝ := max ((B_P / m_Q) ^ p) (((CP / cQ) * M ^ (-(d : ℝ))) ^ p)
  have hC_mid_nn : 0 ≤ C_mid := le_trans
    (Real.rpow_nonneg (div_nonneg hBP.le hmQ_pos.le) p) (le_max_left _ _)
  let dom : ℝ → ℝ := fun x ↦
    if x ∈ Icc (-M) M then
      C_near * ‖P₁.eval (x : ℂ) / Q₁.eval (x : ℂ)‖ ^ p + C_mid
    else
      C_tail ^ p * |x| ^ (-(d : ℝ) * p)
  have hdom_int : Integrable dom volume := by
    have h_in : IntegrableOn (fun x : ℝ ↦ C_near * ‖P₁.eval (x : ℂ) / Q₁.eval (x : ℂ)‖ ^ p + C_mid)
        (Icc (-M) M) volume :=
      (hint_red.integrableOn.const_mul C_near).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have h_out_pos : IntegrableOn (fun x : ℝ ↦ C_tail ^ p * |x| ^ (-(d : ℝ) * p))
        (Ioi M) volume := by
      have h1 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(d : ℝ) * p < -1) hM_pos).const_mul
        (C_tail ^ p)
      refine MeasureTheory.Integrable.congr h1
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
      dsimp only
      rw [abs_of_pos (lt_trans hM_pos hx)]
    have h_out_neg : IntegrableOn (fun x : ℝ ↦ C_tail ^ p * |x| ^ (-(d : ℝ) * p))
        (Iio (-M)) volume := by
      have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
        Measure.measurePreserving_neg volume
      have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
        (s := Ioi M)).mpr h_out_pos
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi M = Iio (-M) := by
        ext x; simp [lt_neg]
      rw [hpre] at hcomp
      refine MeasureTheory.Integrable.congr hcomp
        (ae_restrict_of_forall_mem measurableSet_Iio fun x _ ↦ ?_)
      simp [abs_neg]
    have hcompl_eq : (Icc (-M) M)ᶜ = Iio (-M) ∪ Ioi M := by
      ext x; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
    have h_out : IntegrableOn (fun x : ℝ ↦ C_tail ^ p * |x| ^ (-(d : ℝ) * p))
        (Icc (-M) M)ᶜ volume := by
      rw [hcompl_eq]
      exact h_out_neg.union h_out_pos
    have hsum := (h_in.integrable_indicator measurableSet_Icc).add
      (h_out.integrable_indicator measurableSet_Icc.compl)
    refine hsum.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [dom, Pi.add_apply]
    by_cases hx : x ∈ Icc (-M) M
    · simp [hx]
    · simp [hx]
  have hmp1 : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hdom_int1 : Integrable (fun x : Fin 1 → ℝ ↦ dom (x 0)) volume :=
    (hmp1.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr
      hdom_int
  refine (Complex.isTubeHardy_iff_exists_bound hp0).mpr
    ⟨hdiff1, ∫ x : Fin 1 → ℝ, dom (x 0), integral_nonneg fun x ↦ by
      dsimp [dom]; split_ifs
      · exact add_nonneg (mul_nonneg hC_near_nn (Real.rpow_nonneg (norm_nonneg _) p)) hC_mid_nn
      · exact mul_nonneg (Real.rpow_nonneg hC_tail.le p) (Real.rpow_nonneg (abs_nonneg _) _),
      fun y hy ↦ ?_⟩
  have hy_pos : 0 < y 0 := Complex.mem_firstOctant_iff.mp hy 0
  have hred_le : ∀ x : ℝ,
      ‖P.eval ((x : ℂ) + (y 0 : ℂ) * Complex.I) /
        Q.eval ((x : ℂ) + (y 0 : ℂ) * Complex.I)‖ ^ p ≤
      ‖P₁.eval ((x : ℂ) + (y 0 : ℂ) * Complex.I) /
        Q₁.eval ((x : ℂ) + (y 0 : ℂ) * Complex.I)‖ ^ p := by
    intro x
    let z : ℂ := (x : ℂ) + (y 0 : ℂ) * Complex.I
    by_cases hDz : D.eval z = 0
    · have hQz : Q.eval z = 0 := by rw [hQ_eq, eval_mul, hDz, zero_mul]
      rw [hQz, div_zero, norm_zero, Real.zero_rpow hp0.ne']
      exact Real.rpow_nonneg (norm_nonneg _) p
    · have heq : P.eval z / Q.eval z = P₁.eval z / Q₁.eval z := by
        rw [hP_eq, hQ_eq, eval_mul, eval_mul, mul_div_mul_left _ _ hDz]
      rw [heq]
  have hae_dom : ∀ᵐ x : Fin 1 → ℝ ∂volume,
      ‖Complex.tubeSlice (fun z : Fin 1 → ℂ ↦ P.eval (z 0) / Q.eval (z 0)) y x‖ ^ p ≤
        dom (x 0) := by
    have hfinQ : ({t : ℝ | Q₁.eval (t : ℂ) = 0}).Finite := by
      have hsub : {t : ℝ | Q₁.eval (t : ℂ) = 0} ⊆
          (fun a : ℂ ↦ a.re) '' (Q₁.roots.toFinset : Set ℂ) := by
        intro t ht
        refine ⟨(t : ℂ), Multiset.mem_toFinset.mpr ((mem_roots hQ₁).mpr ht), by simp⟩
      exact (Finset.finite_toSet _).image _ |>.subset hsub
    have hmeas0 : volume {x : Fin 1 → ℝ | Q₁.eval ((x 0 : ℝ) : ℂ) = 0} = 0 := by
      have hpre : {x : Fin 1 → ℝ | Q₁.eval ((x 0 : ℝ) : ℂ) = 0} =
          (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' {t : ℝ | Q₁.eval (t : ℂ) = 0} := rfl
      rw [hpre, hmp1.measure_preimage (hfinQ.measurableSet.nullMeasurableSet),
        hfinQ.measure_zero volume]
    filter_upwards [compl_mem_ae_iff.mpr hmeas0] with x hxQ0
    have hslice_eq : Complex.tubeSlice (fun z : Fin 1 → ℂ ↦ P.eval (z 0) / Q.eval (z 0)) y x =
        P.eval ((x 0 : ℂ) + (y 0 : ℂ) * Complex.I) /
          Q.eval ((x 0 : ℂ) + (y 0 : ℂ) * Complex.I) := by
      simp [Complex.tubeSlice_apply, Complex.tubePoint_apply]
    rw [hslice_eq]
    refine (hred_le (x 0)).trans ?_
    let z : ℂ := (x 0 : ℂ) + (y 0 : ℂ) * Complex.I
    dsimp only [dom]
    by_cases hx_mem : x 0 ∈ Icc (-M) M
    · rw [ite_eq_left hx_mem]
      have hx_abs : |x 0| ≤ M := abs_le.mpr (mem_Icc.mp hx_mem)
      rcases le_or_gt M (y 0) with hyM | hyM
      · have hz_ge_y : y 0 ≤ ‖z‖ := by
          have him : z.im = y 0 := by simp [z]
          rw [← him]; exact (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
        have hz_ge_M : M ≤ ‖z‖ := hyM.trans hz_ge_y
        have hz_ge_1 : 1 ≤ ‖z‖ := hM1.trans hz_ge_M
        have hz_ge_RQ : RQ ≤ ‖z‖ := (le_max_left _ _).trans hz_ge_M
        have hP1 := hP_ub z hz_ge_1
        have hQ1 := hQ_lb z hz_ge_RQ
        have hnz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz_ge_1
        have hpow_le : ‖z‖ ^ P₁.natDegree / ‖z‖ ^ Q₁.natDegree ≤ M ^ (-(d : ℝ)) := by
          rw [← Real.rpow_natCast ‖z‖ P₁.natDegree, ← Real.rpow_natCast ‖z‖ Q₁.natDegree,
            ← Real.rpow_sub hnz_pos]
          have hdeg_eq : (P₁.natDegree : ℝ) - (Q₁.natDegree : ℝ) = -(d : ℝ) := by
            have : (Q₁.natDegree : ℝ) = (P₁.natDegree : ℝ) + (d : ℝ) := by
              exact_mod_cast (Nat.add_sub_of_le hlt_deg.le).symm
            linarith
          rw [hdeg_eq, Real.rpow_neg hnz_pos.le, Real.rpow_neg hM_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hM_pos _)
            (Real.rpow_le_rpow hM_pos.le hz_ge_M (Nat.cast_nonneg d))
        have hQ_pos : 0 < ‖Q₁.eval z‖ := lt_of_lt_of_le (mul_pos hcQ (pow_pos hnz_pos _)) hQ1
        have hdiv : ‖P₁.eval z / Q₁.eval z‖ ≤ (CP / cQ) * M ^ (-(d : ℝ)) := by
          rw [norm_div, div_le_iff₀ hQ_pos]
          calc
            ‖P₁.eval z‖ ≤ CP * ‖z‖ ^ P₁.natDegree := hP1
            _ = (CP / cQ) * (‖z‖ ^ P₁.natDegree / ‖z‖ ^ Q₁.natDegree) *
                  (cQ * ‖z‖ ^ Q₁.natDegree) := by
                field_simp [hcQ.ne', pow_ne_zero Q₁.natDegree hnz_pos.ne']
            _ ≤ (CP / cQ) * M ^ (-(d : ℝ)) * ‖Q₁.eval z‖ := by
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_left hpow_le (div_nonneg hCP.le hcQ.le)) hQ1
                  (mul_nonneg hcQ.le (pow_nonneg (norm_nonneg z) _))
                  (mul_nonneg (div_nonneg hCP.le hcQ.le) (Real.rpow_nonneg hM_pos.le _))
        have hpow_c : ‖P₁.eval z / Q₁.eval z‖ ^ p ≤ ((CP / cQ) * M ^ (-(d : ℝ))) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hdiv hp0.le
        have h1 : ((CP / cQ) * M ^ (-(d : ℝ))) ^ p ≤ C_mid := le_max_right _ _
        have h2 : 0 ≤ C_near * ‖P₁.eval (x 0 : ℂ) / Q₁.eval (x 0 : ℂ)‖ ^ p :=
          mul_nonneg hC_near_nn (Real.rpow_nonneg (norm_nonneg _) p)
        linarith
      · have hP_le_BP : ‖P₁.eval z‖ ≤ B_P := hP_box (x 0) (y 0) hx_abs hy_pos.le hyM.le
        have hQ_ge_real : ‖Q₁.eval (x 0 : ℂ)‖ ≤ ‖Q₁.eval z‖ :=
          norm_eval_uhp_ge_real Q₁ hroots_Q₁ (x 0) hy_pos
        have hQx_pos : 0 < ‖Q₁.eval (x 0 : ℂ)‖ := norm_pos_iff.mpr hxQ0
        have hQz_pos : 0 < ‖Q₁.eval z‖ := lt_of_lt_of_le hQx_pos hQ_ge_real
        by_cases hxU : x 0 ∈ U_roots
        · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hxU
          obtain ⟨haS, hxa⟩ := Set.mem_iUnion.mp ha
          have ha_mem : a ∈ Q₁.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp haS).1
          have hQa : Q₁.eval a = 0 := (mem_roots hQ₁).mp ha_mem
          have hPa : P₁.eval a ≠ 0 := by
            intro h0
            have h1 := congr_arg (eval a) hbez
            simp [eval_add, eval_mul, h0, hQa] at h1
          have hPa_pos : 0 < ‖P₁.eval a‖ / 2 := half_pos (norm_pos_iff.mpr hPa)
          have hPx_lb : ‖P₁.eval a‖ / 2 ≤ ‖P₁.eval (x 0 : ℂ)‖ := hδ_root_lb a haS (x 0) hxa
          have hPx_pos : 0 < ‖P₁.eval (x 0 : ℂ)‖ := lt_of_lt_of_le hPa_pos hPx_lb
          have hdiv : ‖P₁.eval z / Q₁.eval z‖ ≤
              (B_P / (‖P₁.eval a‖ / 2)) * ‖P₁.eval (x 0 : ℂ) / Q₁.eval (x 0 : ℂ)‖ := by
            rw [norm_div, norm_div]
            calc
              ‖P₁.eval z‖ / ‖Q₁.eval z‖ ≤ B_P / ‖Q₁.eval (x 0 : ℂ)‖ :=
                div_le_div₀ hBP.le hP_le_BP hQx_pos hQ_ge_real
              _ = (B_P / ‖P₁.eval (x 0 : ℂ)‖) *
                    (‖P₁.eval (x 0 : ℂ)‖ / ‖Q₁.eval (x 0 : ℂ)‖) := by
                field_simp [hPx_pos.ne', hQx_pos.ne']
              _ ≤ (B_P / (‖P₁.eval a‖ / 2)) *
                    (‖P₁.eval (x 0 : ℂ)‖ / ‖Q₁.eval (x 0 : ℂ)‖) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left hBP.le hPa_pos hPx_lb) (by positivity)
          have hpow_a : ‖P₁.eval z / Q₁.eval z‖ ^ p ≤
              (B_P / (‖P₁.eval a‖ / 2)) ^ p * ‖P₁.eval (x 0 : ℂ) / Q₁.eval (x 0 : ℂ)‖ ^ p := by
            calc
              ‖P₁.eval z / Q₁.eval z‖ ^ p
                  ≤ ((B_P / (‖P₁.eval a‖ / 2)) * ‖P₁.eval (x 0 : ℂ) / Q₁.eval (x 0 : ℂ)‖) ^ p :=
                    Real.rpow_le_rpow (norm_nonneg _) hdiv hp0.le
              _ = (B_P / (‖P₁.eval a‖ / 2)) ^ p * ‖P₁.eval (x 0 : ℂ) / Q₁.eval (x 0 : ℂ)‖ ^ p :=
                    Real.mul_rpow (div_nonneg hBP.le hPa_pos.le) (norm_nonneg _)
          have hterm_le : (B_P / (‖P₁.eval a‖ / 2)) ^ p ≤ C_near :=
            Finset.single_le_sum (f := fun b ↦ (B_P / (‖P₁.eval b‖ / 2)) ^ p)
              (fun b _ ↦ Real.rpow_nonneg (div_nonneg hBP.le (by positivity)) p) haS
          have hmul_le : (B_P / (‖P₁.eval a‖ / 2)) ^ p *
              ‖P₁.eval (x 0 : ℂ) / Q₁.eval (x 0 : ℂ)‖ ^ p ≤
              C_near * ‖P₁.eval (x 0 : ℂ) / Q₁.eval (x 0 : ℂ)‖ ^ p :=
            mul_le_mul_of_nonneg_right hterm_le (Real.rpow_nonneg (norm_nonneg _) p)
          linarith
        · have hxK : x 0 ∈ K_away := ⟨hx_mem, hxU⟩
          have hmQ_x : m_Q ≤ ‖Q₁.eval (x 0 : ℂ)‖ := hmQ_lb (x 0) hxK
          have hdiv : ‖P₁.eval z / Q₁.eval z‖ ≤ B_P / m_Q := by
            rw [norm_div]
            exact div_le_div₀ hBP.le hP_le_BP hmQ_pos (hmQ_x.trans hQ_ge_real)
          have hpow_m : ‖P₁.eval z / Q₁.eval z‖ ^ p ≤ (B_P / m_Q) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hdiv hp0.le
          have h1 : (B_P / m_Q) ^ p ≤ C_mid := le_max_left _ _
          have h2 : 0 ≤ C_near * ‖P₁.eval (x 0 : ℂ) / Q₁.eval (x 0 : ℂ)‖ ^ p :=
            mul_nonneg hC_near_nn (Real.rpow_nonneg (norm_nonneg _) p)
          linarith
    · rw [ite_eq_right hx_mem]
      have hx_gt : M < |x 0| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx_mem
        rcases hx_mem with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (lt_trans hM_pos hgt)]; exact hgt
      exact htail_bound (x 0) (y 0) hx_gt hy_pos
  have hint_slice : Integrable
      (fun x : Fin 1 → ℝ ↦
        ‖Complex.tubeSlice (fun z : Fin 1 → ℂ ↦ P.eval (z 0) / Q.eval (z 0)) y x‖ ^ p)
      volume := by
    refine hdom_int1.mono' ?_ ?_
    · exact (((hdiff1.continuousOn.comp_continuous (Complex.continuous_tubePoint_left y) fun _ ↦
        Complex.mem_imagTubeDomain_tubePoint_iff.mpr hy).norm).rpow_const
        fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
    · filter_upwards [hae_dom] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact hx
  exact ⟨hint_slice, integral_mono_ae hint_slice hdom_int1 hae_dom⟩

end OneDRationalLemma311

end Papers.arxiv_1711_04918
