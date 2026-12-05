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

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Smooth Rapid-Decay and Shifted Rational Density in Tube Hardy Spaces

This module formalizes Section 4's approximation theorems from Guan-Tie Deng, Hai-Chou Li, and
Tao Qian, *"Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational
Approximation"* (`arXiv:1711.04918v1`):

1. `theorem_4_1` (**Theorem 4.1**) and `theorem_C` (**Theorem C**): for $0 < p < \infty$ and
   $N p > 1$, the smooth rapid-decay class $\mathfrak{w}_N$ (`smoothDecayClass n p N`) is dense in
   $H^p(T_{\Gamma_{\sigma_1}})$ (`Complex.TubeHardy p (Complex.firstOctant n)`), constructed via
   vertical shifts $z + i/m$ and the Cayley-pulled-back cutoff multiplier
   $$g_\alpha(z) = \prod_{j=1}^n \alpha^{N+1}
     \left(\frac{2i}{(1+\alpha^2)i + (1-\alpha^2)z_j}\right)^{N+1}
     \qquad (0 < \alpha < 1).$$
2. `theorem_4_2` (**Theorem 4.2**) and `theorem_D` (**Theorem D**): for $0 < p < \infty$ and
   $N p > 1$, the shifted rational class $\mathfrak{R}_N(i, \dots, i)$
   (`shiftedRationalClass n (fun _ ↦ Complex.I) N`) is dense in $H^p(T_{\Gamma_{\sigma_1}})$,
   proved via Cayley pullback to the closed unit polydisc $\overline{\mathbb{D}^n}$ and uniform
   Taylor polynomial approximation.
3. `corollary_4_1` (**Corollary 4.1**): extension of shifted rational density to every octant
   tube Hardy space $H^p(T_{\Gamma_\sigma})$ via coordinate sign reflection.

All declarations are isolated inside `namespace Papers.arxiv_1711_04918`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1711_04918

private lemma mem_firstOctantTube_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ imagTubeDomain (firstOctant n) ↔ ∀ j : Fin n, 0 < (z j).im := by
  simp [mem_imagTubeDomain_iff, mem_firstOctant_iff]

private lemma mem_closure_firstOctantTube_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ closure (imagTubeDomain (firstOctant n)) ↔ ∀ j : Fin n, 0 ≤ (z j).im := by
  simp [closure_imagTubeDomain, mem_imagTubeDomain_iff, mem_closure_firstOctant_iff]

private lemma contDiffOn_of_differentiableOn {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : ContDiffOn ℝ ⊤ f U :=
  (hf.contDiffOn_of_finiteDimensional hU).restrict_scalars ℝ

private lemma differentiableOn_finset_prod {n : ℕ} {s : Finset (Fin n)}
    {f : Fin n → (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : ∀ j ∈ s, DifferentiableOn ℂ (f j) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ j ∈ s, f j z) U := by
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma contDiffOn_finset_prod {n : ℕ} {s : Finset (Fin n)}
    {f : Fin n → (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : ∀ j ∈ s, ContDiffOn ℝ ⊤ (f j) U) :
    ContDiffOn ℝ ⊤ (fun z ↦ ∏ j ∈ s, f j z) U := by
  induction s using Finset.induction_on with
  | empty => simp [contDiffOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_tubeSlice_rpow {n : ℕ} {p : ℝ} (hp : 0 < p)
    (f : TubeHardy p (firstOctant n)) {y : Fin n → ℝ} (hy : y ∈ firstOctant n) :
    Integrable (fun x : Fin n → ℝ ↦ ‖tubeSlice f y x‖ ^ p) :=
  integrable_tubeSlice_norm_rpow hp f.continuousOn hy
    ((tubeHardyLIntegral_le_tubeHardyNormPow f hy).trans_lt f.tubeHardyNormPow_lt_top)

private lemma integrable_of_cont_norm_rpow_le {n : ℕ} {p : ℝ} (hp : 0 < p)
    {F : (Fin n → ℝ) → ℂ} {dom : (Fin n → ℝ) → ℝ} (hF : Continuous F)
    (hdom : Integrable dom) (hle : ∀ x : Fin n → ℝ, ‖F x‖ ^ p ≤ dom x) :
    Integrable (fun x : Fin n → ℝ ↦ ‖F x‖ ^ p) :=
  hdom.mono' (hF.norm.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hle x)

private lemma dist_lt_of_mid {n : ℕ} {p : ℝ} [Fact (0 < p)] {Ω : Set (Fin n → ℝ)}
    {g fm f : TubeHardy p Ω} {ε : ℝ}
    (hg : ‖g - fm‖ < ε / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1))))
    (hfm : ‖fm - f‖ < ε / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1)))) : ‖g - f‖ < ε := by
  set C := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hC : 0 < C := zero_lt_two.trans_le (le_max_left _ _)
  calc ‖g - f‖ ≤ C * (‖g - fm‖ + ‖fm - f‖) := TubeHardy.norm_sub_le_general g fm f
    _ < C * (ε / (2 * C) + ε / (2 * C)) := mul_lt_mul_of_pos_left (add_lt_add hg hfm) hC
    _ = ε := by field_simp [hC.ne']; ring

/-! ### 1. Cutoff Multiplier for Smooth Rapid Decay -/

section CutoffMultiplier

/-- Denominator $(1 + \alpha^2) i + (1 - \alpha^2) w$ of the one-variable cutoff factor. -/
noncomputable def cutoffDenom (α : ℝ) (w : ℂ) : ℂ :=
  (1 + (α : ℂ) ^ 2) * Complex.I + (1 - (α : ℂ) ^ 2) * w

/-- One-variable cutoff factor $\alpha^{N+1} (2 i / ((1 + \alpha^2) i + (1 - \alpha^2) w))^{N+1}$.
-/
noncomputable def cutoffCoord (N : ℕ) (α : ℝ) (w : ℂ) : ℂ :=
  (α : ℂ) ^ (N + 1) * ((2 * Complex.I) / cutoffDenom α w) ^ (N + 1)

/-- Multivariate cutoff multiplier $g_\alpha(z) = \prod_{j=1}^n \mathrm{cutoffCoord}\,N\,\alpha\,
(z_j)$ from the proof of Theorem 4.1. -/
noncomputable def cutoffFun {n : ℕ} (N : ℕ) (α : ℝ) (z : Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, cutoffCoord N α (z j)

private lemma cutoffDenom_im_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w : ℂ} (hw : 0 ≤ w.im) :
    1 + α ^ 2 ≤ (cutoffDenom α w).im := by
  have him : (cutoffDenom α w).im = (1 + α ^ 2) + (1 - α ^ 2) * w.im := by simp [cutoffDenom, sq]
  have h1a : 0 < 1 - α ^ 2 := by nlinarith
  rw [him]; nlinarith

private lemma norm_cutoffDenom_sq_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w : ℂ} (hw : 0 ≤ w.im) :
    (2 * α) ^ 2 + ((1 - α ^ 2) * ‖w‖) ^ 2 ≤ ‖cutoffDenom α w‖ ^ 2 := by
  have h1a : 0 ≤ 1 - α ^ 2 := by nlinarith
  have heq : ‖cutoffDenom α w‖ ^ 2 = (2 * α) ^ 2 + (1 - α ^ 2) ^ 2 +
      2 * (1 + α ^ 2) * (1 - α ^ 2) * w.im + (1 - α ^ 2) ^ 2 * ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [cutoffDenom, add_re, add_im, mul_re, mul_im, sub_re, sub_im, one_re, one_im,
      I_re, I_im, ofReal_re, ofReal_im, sq]; ring
  rw [heq, mul_pow]
  nlinarith [sq_nonneg (1 - α ^ 2),
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * (1 + α ^ 2)) h1a) hw]

private lemma norm_cutoffCoord_eq (N : ℕ) {α : ℝ} (hα0 : 0 < α) (w : ℂ) :
    ‖cutoffCoord N α w‖ = (2 * α / ‖cutoffDenom α w‖) ^ (N + 1) := by
  rw [cutoffCoord, norm_mul, norm_pow, norm_pow, norm_div, norm_mul, norm_ofNat, norm_I,
    mul_one, norm_real, Real.norm_of_nonneg hα0.le, ← mul_pow]
  congr 1; ring

private lemma norm_cutoffCoord_le_one (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℂ} (hw : 0 ≤ w.im) : ‖cutoffCoord N α w‖ ≤ 1 := by
  have hsq := norm_cutoffDenom_sq_ge hα0 hα1 hw
  have hden : 2 * α ≤ ‖cutoffDenom α w‖ := by
    nlinarith [sq_nonneg ((1 - α ^ 2) * ‖w‖), norm_nonneg (cutoffDenom α w)]
  rw [norm_cutoffCoord_eq N hα0]
  exact pow_le_one₀ (by positivity) ((div_le_one (lt_of_lt_of_le (by positivity) hden)).mpr hden)

private lemma norm_pow_mul_norm_cutoffCoord_le (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℂ} (hw : 0 ≤ w.im) :
    ‖w‖ ^ (N + 1) * ‖cutoffCoord N α w‖ ≤ (2 * α / (1 - α ^ 2)) ^ (N + 1) := by
  have h1a : 0 < 1 - α ^ 2 := by nlinarith
  have hsq := norm_cutoffDenom_sq_ge hα0 hα1 hw
  have hden : (1 - α ^ 2) * ‖w‖ ≤ ‖cutoffDenom α w‖ := by
    nlinarith [sq_nonneg (2 * α), norm_nonneg (cutoffDenom α w), norm_nonneg w]
  have hden_pos : 0 < ‖cutoffDenom α w‖ :=
    lt_of_lt_of_le (by positivity) ((cutoffDenom_im_ge hα0 hα1 hw).trans (im_le_norm _))
  rw [norm_cutoffCoord_eq N hα0, ← mul_pow, mul_div_assoc']
  refine pow_le_pow_left₀ (by positivity) ?_ (N + 1)
  rw [div_le_div_iff₀ hden_pos h1a]; nlinarith

private lemma tendsto_cutoffCoord_one (N : ℕ) (w : ℂ) :
    Tendsto (fun α : ℝ ↦ cutoffCoord N α w) (𝓝[<] 1) (𝓝 1) := by
  have hden1 : cutoffDenom 1 w = 2 * I := by
    simp only [cutoffDenom, ofReal_one, one_pow, sub_self, zero_mul, add_zero]; ring
  have hden_c : Continuous (cutoffDenom · w) := by unfold cutoffDenom; fun_prop
  have hcont : ContinuousAt (fun α : ℝ ↦ cutoffCoord N α w) 1 :=
    ((continuous_ofReal.pow (N + 1)).continuousAt).mul
      ((continuousAt_const.div hden_c.continuousAt
        (hden1 ▸ mul_ne_zero two_ne_zero I_ne_zero)).pow (N + 1))
  have hval1 : cutoffCoord N 1 w = 1 := by unfold cutoffCoord; rw [hden1]; simp
  rw [← hval1]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma differentiableOn_cutoffCoord {n : ℕ} (N : ℕ) (α : ℝ) (j : Fin n) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ cutoffCoord N α (z j))
      {z | 0 < (cutoffDenom α (z j)).im} := by
  have hden : DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ cutoffDenom α (z j))
      {z | 0 < (cutoffDenom α (z j)).im} :=
    ((differentiable_const _).add
      ((differentiable_const _).mul (differentiable_apply j))).differentiableOn
  exact (differentiableOn_const _).mul
    (((differentiableOn_const _).mul (hden.inv fun z hz h0 ↦
      (ne_of_gt (show 0 < (cutoffDenom α (z j)).im from hz)) (by rw [h0]; simp))).pow (N + 1))

private lemma contDiffOn_cutoffFun {n : ℕ} (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContDiffOn ℝ ⊤ (cutoffFun (n := n) N α) (closure (imagTubeDomain (firstOctant n))) :=
  contDiffOn_finset_prod fun j _ ↦
    (contDiffOn_of_differentiableOn
      (isOpen_lt continuous_const (continuous_im.comp (by unfold cutoffDenom; fun_prop)))
      (differentiableOn_cutoffCoord N α j)).mono fun z hz ↦ by
        change 0 < (cutoffDenom α (z j)).im
        linarith [cutoffDenom_im_ge hα0 hα1 (mem_closure_firstOctantTube_iff.mp hz j), sq_nonneg α]

private lemma differentiableOn_cutoffFun {n : ℕ} (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    DifferentiableOn ℂ (cutoffFun (n := n) N α) (imagTubeDomain (firstOctant n)) :=
  differentiableOn_finset_prod fun j _ ↦ (differentiableOn_cutoffCoord N α j).mono fun z hz ↦ by
    change 0 < (cutoffDenom α (z j)).im
    linarith [cutoffDenom_im_ge hα0 hα1 ((mem_firstOctant_iff.mp hz) j).le, sq_nonneg α]

private lemma norm_cutoffFun_le_one {n : ℕ} (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : Fin n → ℂ} (hz : z ∈ closure (imagTubeDomain (firstOctant n))) :
    ‖cutoffFun N α z‖ ≤ 1 := by
  rw [cutoffFun, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    fun j _ ↦ norm_cutoffCoord_le_one N hα0 hα1 (mem_closure_firstOctantTube_iff.mp hz j)

private lemma tendsto_norm_pow_mul_cutoffFun {n : ℕ} (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun z : closure (imagTubeDomain (firstOctant n)) ↦
      ‖(z : Fin n → ℂ)‖ ^ N * ‖cutoffFun N α z.1‖) (Bornology.cobounded _) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Bornology.cobounded_eq_bot_iff.mpr ⟨isBounded_iff.mpr ⟨0, fun x _ y _ ↦ by
      simp [Subsingleton.elim x y]⟩⟩]; exact tendsto_bot
  · let C : ℝ := (2 * α / (1 - α ^ 2)) ^ (N + 1)
    have hbound : ∀ z : closure (imagTubeDomain (firstOctant n)),
        ‖(z : Fin n → ℂ)‖ ^ (N + 1) * ‖cutoffFun N α z.1‖ ≤ C := fun z ↦ by
      have hz_im := mem_closure_firstOctantTube_iff.mp z.2
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
        (fun j : Fin n ↦ ‖z.1 j‖) Finset.univ_nonempty
      have hnorm_le : ‖z.1‖ ≤ ‖z.1 j₀‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hj₀ j (Finset.mem_univ j)
      have hprod_le : ‖cutoffFun N α z.1‖ ≤ ‖cutoffCoord N α (z.1 j₀)‖ := by
        rw [cutoffFun, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
          fun j _ ↦ norm_cutoffCoord_le_one N hα0 hα1 (hz_im j))
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_le _) hprod_le
        (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).trans
        (norm_pow_mul_norm_cutoffCoord_le N hα0 hα1 (hz_im j₀))
    let z₀ : closure (imagTubeDomain (firstOctant n)) :=
      ⟨0, mem_closure_firstOctantTube_iff.mpr fun _ ↦ by simp⟩
    have hnorm_top : Tendsto (fun z : closure (imagTubeDomain (firstOctant n)) ↦
        ‖z.1‖) (Bornology.cobounded _) atTop :=
      (tendsto_norm_cobounded_atTop (E := Fin n → ℂ)).comp
        (((hasBasis_cobounded_compl_closedBall z₀).tendsto_iff
          (hasBasis_cobounded_compl_closedBall (0 : Fin n → ℂ))).mpr
          fun R _ ↦ ⟨R, trivial, fun z hz hmem ↦ hz (by simpa [Subtype.dist_eq, z₀] using hmem)⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hnorm_top))
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hnorm_top.eventually (eventually_ge_atTop (1 : ℝ))] with z hz1
    have hpos : 0 < ‖z.1‖ := zero_lt_one.trans_le hz1
    rw [le_mul_inv_iff₀ hpos, mul_right_comm, ← pow_succ]
    exact hbound z

private lemma tendsto_cutoffFun_one {n : ℕ} (N : ℕ) (z : Fin n → ℂ) :
    Tendsto (fun α : ℝ ↦ cutoffFun N α z) (𝓝[<] 1) (𝓝 1) := by
  have hfin : ∀ s : Finset (Fin n),
      Tendsto (fun α : ℝ ↦ ∏ j ∈ s, cutoffCoord N α (z j)) (𝓝[<] 1) (𝓝 1) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]; simpa using (tendsto_cutoffCoord_one N (z a)).mul ih
  exact hfin Finset.univ

end CutoffMultiplier

/-! ### 2. Smooth Rapid-Decay Density (Theorem 4.1 and Theorem C) -/

section SmoothDecayDensity

private lemma boundaryValue_eq_of_continuousOn_closure {n : ℕ} {p : ℝ} [Fact (0 < p)]
    (g : TubeHardy p (firstOctant n)) {G : (Fin n → ℂ) → ℂ}
    (hG_eq : ∀ z ∈ imagTubeDomain (firstOctant n), G z = g z)
    (hG_cont : ContinuousOn G (closure (imagTubeDomain (firstOctant n)))) :
    TubeHardy.tubeBoundaryValue (fun _ ↦ true) g =ᵐ[volume] fun x ↦ G (fun j ↦ (x j : ℂ)) := by
  filter_upwards [TubeHardy.ae_tendsto_tubeNTBL (fun _ : Fin n ↦ true) g] with x hx
  let seq : ℕ → Fin n → ℂ := fun k ↦ tubePoint x (fun _ ↦ 1 / ((k : ℝ) + 2))
  have hseq_mem : ∀ k : ℕ, seq k ∈ tubeStolzCone (fun _ : Fin n ↦ true) (fun _ ↦ 1) x :=
    fun k ↦ tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one) fun _ ↦ by
      simp only [octantSign_true]; positivity
  have hseq_lim : Tendsto seq atTop
      (𝓝[tubeStolzCone (fun _ : Fin n ↦ true) (fun _ ↦ 1) x] (fun j ↦ (x j : ℂ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun j ↦ by
      have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [seq, tubePoint_apply] using
        tendsto_const_nhds.add ((continuous_ofReal.tendsto 0 |>.comp ht).mul_const I),
      Eventually.of_forall hseq_mem⟩
  have hG_lim : Tendsto (fun k : ℕ ↦ g (seq k)) atTop (𝓝 (G (fun j ↦ (x j : ℂ)))) := by
    rw [show (fun k : ℕ ↦ g (seq k)) = fun k ↦ G (seq k) from
      funext fun k ↦ (hG_eq (seq k) (hseq_mem k).1).symm]
    exact (hG_cont (fun j ↦ (x j : ℂ))
      (mem_closure_firstOctantTube_iff.mpr fun _ ↦ by simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_iff.mp hseq_lim).1,
        Eventually.of_forall fun k ↦ subset_closure (hseq_mem k).1⟩)
  exact tendsto_nhds_unique ((hx (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).comp hseq_lim) hG_lim

private lemma norm_rpow_eq_integral_of_closure {n : ℕ} {p : ℝ} [Fact (0 < p)]
    (g : TubeHardy p (firstOctant n)) {G : (Fin n → ℂ) → ℂ}
    (hG_eq : ∀ z ∈ imagTubeDomain (firstOctant n), G z = g z)
    (hG_cont : ContinuousOn G (closure (imagTubeDomain (firstOctant n)))) :
    ‖g‖ ^ p = ∫ x : Fin n → ℝ, ‖G (fun j ↦ (x j : ℂ))‖ ^ p := by
  have hiso := (TubeHardy.tubeExtSliceIntegral_eq_norm_rpow_of_closure (fun _ : Fin n ↦ true) g).2.1
  rw [TubeHardy.tubeExtSliceIntegral_zero (fun _ : Fin n ↦ true) g,
    integral_congr_ae ((boundaryValue_eq_of_continuousOn_closure g hG_eq hG_cont).mono
      fun x hx ↦ by rw [hx])] at hiso
  exact hiso.symm

private lemma isTubeHardy_of_slice_majorant {n : ℕ} {p : ℝ} (hp : 0 < p) {G : (Fin n → ℂ) → ℂ}
    (hdiff : DifferentiableOn ℂ G (imagTubeDomain (firstOctant n)))
    (hcont : ContinuousOn G (closure (imagTubeDomain (firstOctant n))))
    (dom : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hdom_int : ∀ y ∈ firstOctant n, Integrable (dom y))
    (hpt : ∀ y ∈ firstOctant n, ∀ x : Fin n → ℝ, ‖tubeSlice G y x‖ ^ p ≤ dom y x)
    (hint_le : ∀ y ∈ firstOctant n, ∫ x : Fin n → ℝ, dom y x ≤ B) :
    IsTubeHardy p (firstOctant n) G := by
  refine (isTubeHardy_iff_exists_bound hp).mpr ⟨hdiff, B, hB, fun y hy ↦ ?_⟩
  have hint_sl := integrable_of_cont_norm_rpow_le hp
    (hcont.comp_continuous (continuous_tubePoint_left y)
      fun _ ↦ subset_closure (mem_imagTubeDomain_tubePoint_iff.mpr hy))
    (hdom_int y hy) (hpt y hy)
  exact ⟨hint_sl, (integral_mono hint_sl (hdom_int y hy) (hpt y hy)).trans (hint_le y hy)⟩

private lemma isTubeHardy_cutoffFun {n N : ℕ} {p α : ℝ} (hp : 0 < p) (hNp : 1 < (N : ℝ) * p)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsTubeHardy p (firstOctant n) (cutoffFun (n := n) N α) := by
  let c : ℝ := min (2 * α) (1 - α ^ 2)
  have h1a : 0 < 1 - α ^ 2 := by nlinarith
  have hc_pos : 0 < c := lt_min (by positivity) h1a
  let C1 : ℝ := (2 * α / c) ^ (N + 1)
  have hC1_nn : 0 ≤ C1 := by positivity
  let exp1 : ℝ := -(((N + 1 : ℕ) : ℝ) * p / 2)
  have hexp_gt : 1 / 2 < ((N + 1 : ℕ) : ℝ) * p / 2 := by push_cast; nlinarith
  have hint1 : Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ exp1) volume :=
    TauCeti.integrable_one_add_sq_rpow hexp_gt
  have hint_prod : Integrable (fun x : Fin n → ℝ ↦ ∏ j : Fin n, (1 + x j ^ 2) ^ exp1) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun _ : Fin n ↦ hint1
  let C_tot : ℝ := (C1 ^ p) ^ n
  have hCtot_nn : 0 ≤ C_tot := by positivity
  let dom : (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun _ x ↦ C_tot * ∏ j : Fin n, (1 + x j ^ 2) ^ exp1
  have hcoord_le : ∀ (t : ℝ) (w : ℂ), w.re = t → 0 ≤ w.im →
      ‖cutoffCoord N α w‖ ^ p ≤ C1 ^ p * (1 + t ^ 2) ^ exp1 := fun t w hre him ↦ by
    have hsq_re : t ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← hre, ← sq_abs w.re]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm w) 2
    have hc2_ge : c ^ 2 * (1 + t ^ 2) ≤ ‖cutoffDenom α w‖ ^ 2 := by
      have hc_l : c ^ 2 ≤ (2 * α) ^ 2 := by
        nlinarith [min_le_left (2 * α) (1 - α ^ 2), hc_pos]
      have hc_r : c ^ 2 ≤ (1 - α ^ 2) ^ 2 := by
        nlinarith [min_le_right (2 * α) (1 - α ^ 2), hc_pos]
      have hre_term : c ^ 2 * t ^ 2 ≤ ((1 - α ^ 2) * ‖w‖) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul hc_r hsq_re (sq_nonneg t) (sq_nonneg _)
      calc c ^ 2 * (1 + t ^ 2) = c ^ 2 + c ^ 2 * t ^ 2 := by ring
        _ ≤ (2 * α) ^ 2 + ((1 - α ^ 2) * ‖w‖) ^ 2 := add_le_add hc_l hre_term
        _ ≤ ‖cutoffDenom α w‖ ^ 2 := norm_cutoffDenom_sq_ge hα0 hα1 him
    have hden_ge : c * Real.sqrt (1 + t ^ 2) ≤ ‖cutoffDenom α w‖ := by
      calc c * Real.sqrt (1 + t ^ 2) = Real.sqrt (c ^ 2 * (1 + t ^ 2)) := by
            rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
        _ ≤ Real.sqrt (‖cutoffDenom α w‖ ^ 2) := Real.sqrt_le_sqrt hc2_ge
        _ = ‖cutoffDenom α w‖ := Real.sqrt_sq (norm_nonneg _)
    have hcoord_norm : ‖cutoffCoord N α w‖ ≤ C1 * (1 + t ^ 2) ^ (-(((N + 1 : ℕ) : ℝ) / 2)) := by
      rw [norm_cutoffCoord_eq N hα0]
      have hdiv : 2 * α / ‖cutoffDenom α w‖ ≤ (2 * α / c) * (Real.sqrt (1 + t ^ 2))⁻¹ := by
        rw [div_eq_mul_inv, div_eq_mul_inv (2 * α), mul_assoc (2 * α), ← mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (mul_pos hc_pos (Real.sqrt_pos.mpr (by positivity))) hden_ge) (by positivity)
      have hpow_le : (2 * α / ‖cutoffDenom α w‖) ^ (N + 1) ≤
          C1 * ((Real.sqrt (1 + t ^ 2))⁻¹) ^ (N + 1) := by
        simpa [C1, mul_pow] using pow_le_pow_left₀ (by positivity) hdiv (N + 1)
      refine hpow_le.trans_eq ?_
      congr 1
      rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast ((1 + t ^ 2) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1; ring
    refine (Real.rpow_le_rpow (norm_nonneg _) hcoord_norm hp.le).trans_eq ?_
    rw [Real.mul_rpow hC1_nn (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity)]
    congr 2; dsimp only [exp1]; ring
  refine isTubeHardy_of_slice_majorant hp (differentiableOn_cutoffFun N hα0 hα1)
    (contDiffOn_cutoffFun N hα0 hα1).continuousOn dom
    (mul_nonneg hCtot_nn (integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity))
    (fun _ _ ↦ hint_prod.const_mul C_tot) ?_ (fun _ _ ↦ (integral_const_mul C_tot _).le)
  intro y hy x
  have hy_pos : ∀ j : Fin n, 0 < y j := mem_firstOctant_iff.mp hy
  rw [tubeSlice_apply, cutoffFun, norm_prod,
    ← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ norm_nonneg _)]
  calc ∏ j : Fin n, ‖cutoffCoord N α (tubePoint x y j)‖ ^ p
      ≤ ∏ j : Fin n, (C1 ^ p * (1 + x j ^ 2) ^ exp1) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
          hcoord_le (x j) (tubePoint x y j) (tubePoint_re x y j)
            (by rw [tubePoint_im]; exact (hy_pos j).le)
    _ = dom y x := by
        simp [dom, C_tot, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

/-- **Theorem 4.1** (Deng–Li–Qian): for $0 < p < \infty$ and $N p > 1$, the smooth rapid-decay
class $\mathfrak{w}_N$ (`smoothDecayClass n p N`) is dense in
`Complex.TubeHardy p (Complex.firstOctant n)`. -/
theorem theorem_4_1 {n N : ℕ} {p : ℝ} [Fact (0 < p)] (hNp : 1 < (N : ℝ) * p)
    (f : Complex.TubeHardy p (Complex.firstOctant n)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ smoothDecayClass n p N, ‖g - f‖ < ε := by
  have hp : 0 < p := Fact.out
  let C_tri : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hC_tri : 0 < C_tri := zero_lt_two.trans_le (le_max_left _ _)
  let f₁ : TubeHardy p (octantCone fun _ ↦ true) := f
  obtain ⟨r, hr_pos, hr⟩ := TubeHardy.tendsto_shiftOp (fun _ : Fin n ↦ true) f₁
    (ε / (2 * C_tri)) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hr_pos
  let m : ℕ := m₀ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let δ : Fin n → ℝ := fun _ ↦ 1 / (m : ℝ)
  have hδ_mem : δ ∈ firstOctant n := mem_firstOctant_iff.mpr fun _ ↦ one_div_pos.mpr hm_pos
  have hδ_cl : δ ∈ closure (octantCone fun _ ↦ true) := subset_closure hδ_mem
  have hfm_dist : ‖TubeHardy.shiftOp (fun _ ↦ true) hδ_cl f₁ - f₁‖ < ε / (2 * C_tri) := by
    refine hr δ hδ_cl ((dist_pi_lt_iff hr_pos).mpr fun _ ↦ ?_)
    simp only [δ, Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hm_pos)]
    simpa [m, one_div] using hm₀
  let fm : TubeHardy p (firstOctant n) := TubeHardy.shiftOp (fun _ ↦ true) hδ_cl f₁
  let shiftVec : Fin n → ℂ := fun _ ↦ (1 / (m : ℝ) : ℂ) * I
  have hshift_maps : MapsTo (fun z : Fin n → ℂ ↦ z + shiftVec)
      (closure (imagTubeDomain (firstOctant n))) (imagTubeDomain (firstOctant n)) := fun z hz ↦
    mem_firstOctantTube_iff.mpr fun j ↦ by
      have him_sv : (shiftVec j).im = 1 / (m : ℝ) := by
        dsimp [shiftVec]; norm_cast; simp
      dsimp only
      rw [Pi.add_apply, add_im, him_sv]
      linarith [mem_closure_firstOctantTube_iff.mp hz j, (by positivity : (0 : ℝ) < 1 / m)]
  let δ_half : Fin n → ℝ := fun _ ↦ 1 / (2 * (m : ℝ))
  have hδ_half_mem : δ_half ∈ firstOctant n :=
    mem_firstOctant_iff.mpr fun _ ↦ by dsimp [δ_half]; positivity
  let M_m : ℝ := (2 / Real.pi) ^ ((n : ℝ) / p) * ‖f‖ * (∏ j : Fin n, δ_half j) ^ (-(1 / p))
  have hf_shift_bdd : ∀ z ∈ closure (imagTubeDomain (firstOctant n)), ‖f (z + shiftVec)‖ ≤ M_m :=
    fun z hz ↦ by
      have hz_half :
          z + (fun j : Fin n ↦ (δ_half j : ℂ) * I) ∈ imagTubeDomain (firstOctant n) :=
        mem_firstOctantTube_iff.mpr fun j ↦ by
          simp only [δ_half, Pi.add_apply, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
            mul_one, mul_zero, add_zero]
          linarith [mem_closure_firstOctantTube_iff.mp hz j,
            (by positivity : (0 : ℝ) < 1 / (2 * m))]
      have hsplit : z + shiftVec = (z + fun j : Fin n ↦ (δ_half j : ℂ) * I) +
          fun j : Fin n ↦ (δ_half j : ℂ) * I := by
        ext j; simp only [shiftVec, δ_half, Pi.add_apply]; push_cast; ring
      rw [hsplit]; exact TubeHardy.norm_shift_le_firstOctant f hδ_half_mem hz_half
  have hcut_mem : ∀ (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1),
      TubeHardy.mkOfIsTubeHardy (cutoffFun N α) (isTubeHardy_cutoffFun hp hNp hα.1 hα.2) ∈
        smoothDecayClass n p N := fun α hα ↦
    ⟨cutoffFun N α, fun _ hz ↦ (TubeHardy.mkOfIsTubeHardy_apply_of_mem hz).symm,
      contDiffOn_cutoffFun N hα.1 hα.2, tendsto_norm_pow_mul_cutoffFun N hα.1 hα.2⟩
  let Fcut (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) : (Fin n → ℂ) → ℂ := (hcut_mem α hα).choose
  have hFcut_eq : ∀ (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) {z : Fin n → ℂ},
      z ∈ imagTubeDomain (firstOctant n) → Fcut α hα z = cutoffFun N α z := fun α hα z hz ↦ by
    dsimp only [Fcut]
    rw [(hcut_mem α hα).choose_spec.1 z hz, TubeHardy.mkOfIsTubeHardy_apply_of_mem hz]
  have hFcut_cl_eq : ∀ (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) {z : Fin n → ℂ},
      z ∈ closure (imagTubeDomain (firstOctant n)) → Fcut α hα z = cutoffFun N α z :=
    fun α hα z hz ↦ by
      have hne_nhds : (𝓝[imagTubeDomain (firstOctant n)] z).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hz
      have h1 : Tendsto (Fcut α hα) (𝓝[imagTubeDomain (firstOctant n)] z) (𝓝 (Fcut α hα z)) :=
        ((hcut_mem α hα).choose_spec.2.1.continuousOn z hz).tendsto.mono_left
          (nhdsWithin_mono z subset_closure)
      have h2 : Tendsto (cutoffFun N α) (𝓝[imagTubeDomain (firstOctant n)] z)
          (𝓝 (cutoffFun N α z)) :=
        ((contDiffOn_cutoffFun N hα.1 hα.2).continuousOn z hz).tendsto.mono_left
          (nhdsWithin_mono z subset_closure)
      exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall fun _ hw ↦
        hFcut_eq α hα hw)) h2
  have hFcut_cd : ∀ (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1),
      ContDiffOn ℝ ⊤ (Fcut α hα) (closure (imagTubeDomain (firstOctant n))) :=
    fun α hα ↦ (hcut_mem α hα).choose_spec.2.1
  have hFcut_decay : ∀ (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1),
      Tendsto (fun z : closure (imagTubeDomain (firstOctant n)) ↦
        ‖(z : Fin n → ℂ)‖ ^ N * ‖Fcut α hα z.1‖) (Bornology.cobounded _) (𝓝 0) :=
    fun α hα ↦ (hcut_mem α hα).choose_spec.2.2
  let Fα : ∀ (α : ℝ) (_ : α ∈ Ioo (0 : ℝ) 1), (Fin n → ℂ) → ℂ :=
    fun α hα z ↦ Fcut α hα z * f (z + shiftVec)
  have hFα_contDiff : ∀ (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1),
      ContDiffOn ℝ ⊤ (Fα α hα) (closure (imagTubeDomain (firstOctant n))) := fun α hα ↦
    (hFcut_cd α hα).mul
      ((contDiffOn_of_differentiableOn (isOpen_imagTubeDomain (isOpen_firstOctant n))
        f.differentiableOn).comp (contDiff_id.add contDiff_const).contDiffOn hshift_maps)
  have hfm_apply : ∀ z ∈ imagTubeDomain (firstOctant n), fm z = f (z + shiftVec) := fun z hz ↦ by
    change TubeHardy.shiftOp (fun _ ↦ true) hδ_cl f₁ z = f (z + shiftVec)
    rw [TubeHardy.shiftOp_apply_of_mem (fun _ ↦ true) hδ_cl f₁ hz]
    congr 1; ext j; simp [shiftVec, δ]
  have hFα_hardy : ∀ (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1),
      IsTubeHardy p (firstOctant n) (Fα α hα) := fun α hα ↦
    isTubeHardy_of_slice_majorant hp
      (((differentiableOn_cutoffFun N hα.1 hα.2).congr fun _ hz ↦ hFcut_eq α hα hz).mul
        (f.differentiableOn.comp (differentiable_id.add (differentiable_const _)).differentiableOn
          fun z hz ↦ hshift_maps (subset_closure hz)))
      (hFα_contDiff α hα).continuousOn
      (fun y x ↦ ‖tubeSlice fm y x‖ ^ p) (Real.rpow_nonneg (TubeHardy.norm_nonneg fm) p)
      (fun _ hy ↦ integrable_tubeSlice_rpow hp fm hy)
      (fun y hy x ↦ by
        have hmem_xy : tubePoint x y ∈ imagTubeDomain (firstOctant n) :=
          mem_imagTubeDomain_tubePoint_iff.mpr hy
        rw [tubeSlice_apply, tubeSlice_apply, hfm_apply _ hmem_xy,
          show Fα α hα (tubePoint x y) = Fcut α hα (tubePoint x y) * f (tubePoint x y + shiftVec)
            from rfl, hFcut_eq α hα hmem_xy, norm_mul]
        exact Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _)
            (norm_cutoffFun_le_one N hα.1 hα.2 (subset_closure hmem_xy))) hp.le)
      (fun _ hy ↦ fm.tubeSliceIntegral_le_norm_rpow hy)
  let gα : ∀ (α : ℝ) (_ : α ∈ Ioo (0 : ℝ) 1), TubeHardy p (firstOctant n) :=
    fun α hα ↦ TubeHardy.mkOfIsTubeHardy (Fα α hα) (hFα_hardy α hα)
  have hgα_mem : ∀ (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1), gα α hα ∈ smoothDecayClass n p N :=
    fun α hα ↦ ⟨Fα α hα, fun z hz ↦ (TubeHardy.mkOfIsTubeHardy_apply_of_mem hz).symm,
      hFα_contDiff α hα,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (hFcut_decay α hα).mul_const M_m)
        (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun z ↦ by
          dsimp only [Fα]; rw [norm_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hf_shift_bdd z.1 z.2) (by positivity))⟩
  have hlim_int : Tendsto (fun α : ℝ ↦
      ∫ x : Fin n → ℝ, ‖(cutoffFun N α (fun j ↦ (x j : ℂ)) - 1) * f (tubePoint x δ)‖ ^ p)
      (𝓝[<] 1) (𝓝 0) := by
    rw [← integral_zero (Fin n → ℝ) ℝ]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (2 : ℝ) ^ p * ‖tubeSlice f δ x‖ ^ p) ?_ ?_
      ((integrable_tubeSlice_rpow hp f hδ_mem).const_mul ((2 : ℝ) ^ p)) ?_
    · refine Eventually.of_forall fun α ↦ ?_
      have hcut_c : Continuous (fun x : Fin n → ℝ ↦ cutoffFun N α (fun j ↦ (x j : ℂ))) :=
        continuous_finsetProd Finset.univ fun j _ ↦ by
          unfold cutoffCoord cutoffDenom
          refine continuous_const.mul ((continuous_const.div
            (continuous_const.add (continuous_const.mul
              (continuous_ofReal.comp (continuous_apply j)))) fun x h0 ↦ ?_).pow (N + 1))
          have him := congrArg im h0; simp [sq] at him; linarith [sq_nonneg α]
      have hf_c : Continuous (fun x : Fin n → ℝ ↦ f (tubePoint x δ)) :=
        f.continuousOn.comp_continuous (continuous_tubePoint_left δ)
          fun _ ↦ mem_imagTubeDomain_tubePoint_iff.mpr hδ_mem
      exact (((hcut_c.sub continuous_const).mul hf_c).norm.rpow_const
        fun _ ↦ Or.inr hp.le).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
      have hcut2 : ‖cutoffFun N α (fun j ↦ (x j : ℂ)) - 1‖ ≤ 2 := by
        have hle := norm_cutoffFun_le_one (z := fun j ↦ (x j : ℂ)) N hα.1 hα.2
          (mem_closure_firstOctantTube_iff.mpr fun _ ↦ by simp)
        exact (norm_sub_le _ _).trans (by linarith)
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hcut2 hp.le)
        (Real.rpow_nonneg (norm_nonneg _) p)
    · refine Eventually.of_forall fun x ↦ ?_
      have hlim_pt : Tendsto (fun α : ℝ ↦
          (cutoffFun N α (fun j ↦ (x j : ℂ)) - 1) * f (tubePoint x δ)) (𝓝[<] 1) (𝓝 0) := by
        simpa using ((tendsto_cutoffFun_one N (fun j ↦ (x j : ℂ))).sub_const 1).mul_const
          (f (tubePoint x δ))
      rw [← Real.zero_rpow hp.ne']
      exact ((Real.continuous_rpow_const hp.le).tendsto 0).comp
        (by convert hlim_pt.norm using 2; exact norm_zero.symm)
  have hlim_norm : Tendsto (fun α : ℝ ↦
      (∫ x : Fin n → ℝ, ‖(cutoffFun N α (fun j ↦ (x j : ℂ)) - 1) * f (tubePoint x δ)‖ ^ p) ^
        (1 / p)) (𝓝[<] 1) (𝓝 0) := by
    rw [← Real.zero_rpow (one_div_ne_zero hp.ne')]
    exact ((Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).tendsto 0).comp hlim_int
  have hev_small : ∀ᶠ α in 𝓝[<] (1 : ℝ),
      (∫ x : Fin n → ℝ, ‖(cutoffFun N α (fun j ↦ (x j : ℂ)) - 1) * f (tubePoint x δ)‖ ^ p) ^
        (1 / p) < ε / (2 * C_tri) := by
    filter_upwards [hlim_norm (ball_mem_nhds 0 (div_pos hε (by positivity : 0 < 2 * C_tri)))]
      with α hα
    have hnn : 0 ≤ (∫ x : Fin n → ℝ, ‖(cutoffFun N α (fun j ↦ (x j : ℂ)) - 1) *
        f (tubePoint x δ)‖ ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
    rwa [mem_preimage, mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hα
  obtain ⟨α, hα_small, hα_gt0, hα_lt1⟩ := (hev_small.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨hα_gt0, hα_lt1⟩
  refine ⟨gα α hα, hgα_mem α hα, dist_lt_of_mid ?_ hfm_dist⟩
  have hiso := norm_rpow_eq_integral_of_closure (gα α hα - fm)
    (G := fun z ↦ Fα α hα z - f (z + shiftVec))
    (fun z hz ↦ by rw [TubeHardy.sub_apply, TubeHardy.mkOfIsTubeHardy_apply_of_mem hz,
      hfm_apply z hz])
    ((hFα_contDiff α hα).continuousOn.sub
      (f.continuousOn.comp (continuous_id.add continuous_const).continuousOn hshift_maps))
  rw [show (fun x : Fin n → ℝ ↦
      ‖Fα α hα (fun j ↦ (x j : ℂ)) - f ((fun j ↦ (x j : ℂ)) + shiftVec)‖ ^ p) =
      fun x ↦ ‖(cutoffFun N α (fun j ↦ (x j : ℂ)) - 1) * f (tubePoint x δ)‖ ^ p from
    funext fun x ↦ by
      dsimp only [Fα]
      rw [hFcut_cl_eq α hα (mem_closure_firstOctantTube_iff.mpr fun _ ↦ by simp),
        show (fun j : Fin n ↦ (x j : ℂ)) + shiftVec = tubePoint x δ by
          ext j; simp [shiftVec, δ, tubePoint_apply]]
      congr 2; ring] at hiso
  rwa [← hiso, ← Real.rpow_mul (TubeHardy.norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    at hα_small

/-- **Theorem C** (Garnett): one-dimensional specialization (`n = 1`) of Theorem 4.1 showing that
$\mathfrak{w}_N$ is dense in $H^p(\mathbb{C}_+)$ for $0 < p < \infty$ and $N p > 1$. -/
theorem theorem_C {N : ℕ} {p : ℝ} [Fact (0 < p)] (hNp : 1 < (N : ℝ) * p)
    (f : Complex.TubeHardy p (Complex.firstOctant 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ smoothDecayClass 1 p N, ‖g - f‖ < ε :=
  theorem_4_1 hNp f ε hε

end SmoothDecayDensity

/-! ### 3. Shifted Rational Density on the First Octant (Theorem 4.2) -/

section ShiftedRationalDensity

private noncomputable abbrev unitPolydisc (n : ℕ) : Set (Fin n → ℂ) :=
  univ.pi fun _ : Fin n ↦ ball (0 : ℂ) 1

private noncomputable abbrev closedUnitPolydisc (n : ℕ) : Set (Fin n → ℂ) :=
  univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1

private noncomputable def coordWeight (N : ℕ) (p t : ℝ) : ℝ :=
  (1 + t ^ 2) ^ (-(((N + 1 : ℕ) : ℝ) * p / 2))

private lemma mvPolynomial_eval_aeval {n : ℕ} (g : Fin n → MvPolynomial (Fin n) ℂ)
    (P : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ) :
    MvPolynomial.eval w (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval w (g j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hP]

private lemma continuous_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun w : Fin n → ℂ ↦ MvPolynomial.eval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P j hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (continuous_apply j)

private lemma differentiable_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun w : Fin n → ℂ ↦ MvPolynomial.eval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P j hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (differentiable_apply j)

private lemma rpow_norm_add_le {p : ℝ} (hp : 0 < p) (u v : ℂ) :
    ‖u + v‖ ^ p ≤ max 1 ((2 : ℝ) ^ (p - 1)) * (‖u‖ ^ p + ‖v‖ ^ p) := by
  rcases le_or_gt p 1 with hp1 | hp1
  · rw [max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)), one_mul]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le u v) hp.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg u) (norm_nonneg v) hp.le hp1)
  · rw [max_eq_right (Real.one_le_rpow one_le_two (by linarith))]
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le u v) hp.le).trans ?_
    lift ‖u‖ to ℝ≥0 using norm_nonneg u with hu
    lift ‖v‖ to ℝ≥0 using norm_nonneg v with hv
    exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow hu hv hp1.le

private lemma summable_prod_rpow {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun α : Fin n → ℕ ↦ ∏ j : Fin n, q ^ α j) := by
  refine summable_of_sum_le (c := ((1 - q)⁻¹) ^ n)
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _) fun S ↦ ?_
  let M : ℕ := 1 + S.sup fun α ↦ Finset.univ.sup α
  have hSsub : S ⊆ Fintype.piFinset (fun _ : Fin n ↦ Finset.range M) := fun α hα ↦
    Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (by
      have h1 := Finset.le_sup (f := α) (Finset.mem_univ j)
      have h2 := Finset.le_sup (f := fun β : Fin n → ℕ ↦ Finset.univ.sup β) hα; omega)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _).trans
    ((Finset.prod_univ_sum _ _).symm.trans_le ((Finset.prod_le_prod₀
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _)
      (fun _ _ ↦ ((hasSum_geometric_of_lt_one hq0 hq1).summable.sum_le_tsum (Finset.range M)
        fun _ _ ↦ pow_nonneg hq0 _).trans_eq (hasSum_geometric_of_lt_one hq0 hq1).tsum_eq)).trans_eq
      (by simp)))

private lemma exists_mvPolynomial_approx_closedUnitPolydisc {n : ℕ} {h : (Fin n → ℂ) → ℂ}
    (h_cont : ContinuousOn h (closedUnitPolydisc n))
    (h_diff : DifferentiableOn ℂ h (unitPolydisc n)) {η : ℝ} (hη : 0 < η) :
    ∃ P : MvPolynomial (Fin n) ℂ,
      ∀ w ∈ closedUnitPolydisc n, ‖h w - MvPolynomial.eval (fun j ↦ w j + 1) P‖ < η := by
  classical
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := uniformContinuousOn_iff.mp
    ((isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      h_cont) (η / 2) (half_pos hη)
  let r : ℝ := max (1 / 2) (1 - min (1 / 2) (δ₁ / 2))
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by
    have hmin : 0 < min (1 / 2 : ℝ) (δ₁ / 2) := lt_min (by norm_num) (half_pos hδ₁_pos)
    linarith)
  have h1r_lt : 1 - r < δ₁ := by
    have : 1 - min (1 / 2) (δ₁ / 2) ≤ r := le_max_right _ _
    linarith [min_le_right (1 / 2 : ℝ) (δ₁ / 2)]
  have hrad_approx : ∀ w ∈ closedUnitPolydisc n, ‖h ((r : ℂ) • w) - h w‖ < η / 2 := fun w hw ↦ by
    have hw_norm : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      simpa [mem_closedBall] using hw j trivial
    have hrw_mem : (r : ℂ) • w ∈ closedUnitPolydisc n := fun j _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, mem_closedBall, dist_zero_right, norm_mul, norm_real,
        Real.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_right hr0.le
        (by simpa [mem_closedBall] using hw j trivial)).trans hr1.le
    have hdist : dist ((r : ℂ) • w) w < δ₁ := by
      rw [dist_eq_norm, show (r : ℂ) • w - w = (((r - 1 : ℝ) : ℂ)) • w by ext j; simp; ring,
        norm_smul, norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr1), neg_sub]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hr1.le) hw_norm).trans_lt h1r_lt
    simpa [dist_eq_norm] using hδ₁ ((r : ℂ) • w) hrw_mem w hw hdist
  let ρ : ℝ := (1 + r⁻¹) / 2
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith [(one_lt_inv₀ hr0).mpr hr1]
  have hρ_lt_inv : ρ < r⁻¹ := by dsimp [ρ]; linarith [(one_lt_inv₀ hr0).mpr hr1]
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  let U_r : Set (Fin n → ℂ) := univ.pi fun _ : Fin n ↦ ball (0 : ℂ) (r⁻¹)
  have hUr_open : IsOpen U_r := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  let hr_fun : (Fin n → ℂ) → ℂ := fun ζ ↦ h ((r : ℂ) • ζ)
  have hhr_diff : DifferentiableOn ℂ hr_fun U_r :=
    h_diff.comp ((differentiable_const (r : ℂ)).smul differentiable_id).differentiableOn
      fun ζ hζ j _ ↦ by
        rw [mem_ball, dist_zero_right, Pi.smul_apply, smul_eq_mul, norm_mul, norm_real,
          Real.norm_of_nonneg hr0.le]
        exact (mul_lt_mul_of_pos_left (by simpa [mem_ball] using hζ j trivial) hr0).trans_eq
          (mul_inv_cancel₀ hr0.ne')
  have hTρ_sub : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) ρ) ⊆ U_r := fun ζ hζ j _ ↦ by
    rw [mem_ball, dist_zero_right]
    exact (by simpa [mem_closedBall] using hζ j trivial : ‖ζ j‖ ≤ ρ).trans_lt hρ_lt_inv
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_univ_pi fun _ : Fin n ↦ isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
      (hhr_diff.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hTρ_sub))
  let M_ρ : ℝ := max M₀ 0
  have hcauchy : ∀ α : Fin n → ℕ,
      ‖holomorphicTaylorCoeff hr_fun 0 α‖ ≤ M_ρ * ∏ j : Fin n, (ρ⁻¹) ^ α j := fun α ↦
    norm_holomorphicTaylorCoeff_le hUr_open hhr_diff (fun _ ↦ hρ_pos) hTρ_sub
      (fun ζ hζ ↦ (hM₀ ζ hζ).trans (le_max_left _ _)) α
  have hsumm : Summable (fun α : Fin n → ℕ ↦ M_ρ * ∏ j : Fin n, (ρ⁻¹) ^ α j) :=
    (summable_prod_rpow (inv_nonneg.mpr hρ_pos.le) (inv_lt_one_of_one_lt₀ hρ_gt1)).mul_left M_ρ
  let Tsum : ℝ := ∑' α : Fin n → ℕ, M_ρ * ∏ j : Fin n, (ρ⁻¹) ^ α j
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hsumm.hasSum.eventually (ball_mem_nhds Tsum (half_pos hη)))
  have htail : Tsum - ∑ α ∈ S, M_ρ * ∏ j : Fin n, (ρ⁻¹) ^ α j < η / 2 := by
    have h1 := mem_ball.mp (hS S le_rfl); rw [Real.dist_eq, abs_sub_comm] at h1
    exact (le_abs_self _).trans_lt h1
  let P₀ : MvPolynomial (Fin n) ℂ :=
    ∑ α ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α)
      (holomorphicTaylorCoeff hr_fun 0 α)
  have hP₀_eval : ∀ w : Fin n → ℂ, MvPolynomial.eval w P₀ =
      ∑ α ∈ S, (∏ j : Fin n, w j ^ α j) * holomorphicTaylorCoeff hr_fun 0 α := fun w ↦ by
    simp only [P₀, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_comm, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rfl
  have hP₀_approx : ∀ w ∈ closedUnitPolydisc n, ‖hr_fun w - MvPolynomial.eval w P₀‖ ≤ η / 2 :=
    fun w hw ↦ by
      have hw_ball : w ∈ univ.pi fun _ : Fin n ↦ ball (0 : ℂ) ρ := fun j _ ↦ by
        rw [mem_ball, dist_zero_right]
        exact (by simpa [mem_closedBall] using hw j trivial : ‖w j‖ ≤ 1).trans_lt hρ_gt1
      have hhas := hasSum_holomorphicTaylorCoeff hUr_open hhr_diff (fun _ ↦ hρ_pos) hTρ_sub hw_ball
      simp only [sub_zero, smul_eq_mul] at hhas
      rw [HasSum, SummationFilter.unconditional_filter] at hhas
      have hlim_err := ((hhas.sub_const (hr_fun w)).norm).add_const (η / 2)
      simp only [sub_self, norm_zero, zero_add] at hlim_err
      refine ge_of_tendsto hlim_err (eventually_atTop.mpr ⟨S, fun U hSU ↦ ?_⟩)
      refine (norm_sub_le_norm_sub_add_norm_sub (hr_fun w)
        (∑ α ∈ U, (∏ j : Fin n, w j ^ α j) * holomorphicTaylorCoeff hr_fun 0 α)
        (MvPolynomial.eval w P₀)).trans
        (add_le_add (le_of_eq (by rw [norm_sub_rev]; rfl)) ?_)
      rw [hP₀_eval, ← Finset.sum_sdiff hSU, add_sub_cancel_right]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun α ↦ M_ρ * ∏ j : Fin n, (ρ⁻¹) ^ α j) fun α _ ↦ ?_).trans ?_)
      · rw [norm_mul, norm_prod]
        have hprod1 : ∏ j : Fin n, ‖w j ^ α j‖ ≤ 1 := Finset.prod_le_one₀
          (fun _ _ ↦ norm_nonneg _)
          (fun j _ ↦ by
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) (by simpa [mem_closedBall] using hw j trivial))
        exact (mul_le_of_le_one_left (norm_nonneg _) hprod1).trans (hcauchy α)
      · have hsum_eq : ∑ α ∈ U \ S, M_ρ * ∏ j : Fin n, (ρ⁻¹) ^ α j =
            (∑ α ∈ U, M_ρ * ∏ j : Fin n, (ρ⁻¹) ^ α j) -
              ∑ α ∈ S, M_ρ * ∏ j : Fin n, (ρ⁻¹) ^ α j := by
          rw [← Finset.sum_sdiff hSU, add_sub_cancel_right]
        rw [hsum_eq]
        exact (sub_le_sub_right (hsumm.sum_le_tsum U fun _ _ ↦ mul_nonneg (le_max_right _ _)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hρ_pos.le) _)) _).trans htail.le
  refine ⟨MvPolynomial.aeval (fun j : Fin n ↦ MvPolynomial.X j - 1) P₀, fun w hw ↦ ?_⟩
  rw [mvPolynomial_eval_aeval, show (fun j : Fin n ↦ MvPolynomial.eval (fun i ↦ w i + 1)
    (MvPolynomial.X j - 1)) = w by ext j; simp]
  exact ((norm_sub_le_norm_sub_add_norm_sub _ (hr_fun w) _).trans_lt
    (add_lt_add_of_lt_of_le (by dsimp only [hr_fun]; rw [norm_sub_rev]; exact hrad_approx w hw)
      (hP₀_approx w hw))).trans_eq (add_halves η)

private lemma integrable_prod_coordWeight (n N : ℕ) {p : ℝ} (hNp : 1 < (N : ℝ) * p) :
    Integrable (fun x : Fin n → ℝ ↦ ∏ j : Fin n, coordWeight N p (x j)) volume := by
  have hexp : 1 / 2 < ((N + 1 : ℕ) : ℝ) * p / 2 := by push_cast; nlinarith
  rw [volume_pi]
  exact Integrable.fintype_prod fun _ : Fin n ↦ TauCeti.integrable_one_add_sq_rpow hexp

private lemma continuousOn_shiftedRational {n N : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    ContinuousOn (fun z : Fin n → ℂ ↦
      (∏ j : Fin n, (z j + I) ^ (-(N + 1 : ℤ))) * MvPolynomial.eval (fun j ↦ (z j + I)⁻¹) P)
      (closure (imagTubeDomain (firstOctant n))) := by
  have hne : ∀ z ∈ closure (imagTubeDomain (firstOctant n)), ∀ j : Fin n, z j + I ≠ 0 :=
    fun z hz j ↦ TauCeti.add_I_ne_zero_of_im_nonneg (mem_closure_firstOctantTube_iff.mp hz j)
  exact (continuousOn_finsetProd Finset.univ fun j _ ↦
    ((continuous_apply j).add continuous_const).continuousOn.zpow₀ (-(N + 1 : ℤ))
      fun z hz ↦ Or.inl (hne z hz j)).mul
    ((continuous_mvPolynomial_eval P).comp_continuousOn (continuousOn_pi.mpr fun j ↦
      ((continuous_apply j).add continuous_const).continuousOn.inv₀ fun z hz ↦ hne z hz j))

private lemma differentiableOn_shiftedRational {n N : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ ↦
      (∏ j : Fin n, (z j + I) ^ (-(N + 1 : ℤ))) * MvPolynomial.eval (fun j ↦ (z j + I)⁻¹) P)
      (imagTubeDomain (firstOctant n)) := by
  have hne : ∀ z ∈ imagTubeDomain (firstOctant n), ∀ j : Fin n, z j + I ≠ 0 := fun z hz j ↦
    TauCeti.add_I_ne_zero_of_im_nonneg ((mem_firstOctant_iff.mp hz) j).le
  exact (differentiableOn_finset_prod fun j _ ↦
    ((differentiable_apply j).add (differentiable_const I)).differentiableOn.zpow
      (Or.inl fun z hz ↦ hne z hz j)).mul
    ((differentiable_mvPolynomial_eval P).differentiableOn.comp
      (differentiableOn_pi.mpr fun j ↦
        ((differentiable_apply j).add (differentiable_const I)).differentiableOn.inv
          fun z hz ↦ hne z hz j) (mapsTo_univ _ _))

private lemma continuousOn_cayleyPullback {n N : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF_cd : ContDiffOn ℝ ⊤ F (closure (imagTubeDomain (firstOctant n))))
    (hF_decay : Tendsto (fun z : closure (imagTubeDomain (firstOctant n)) ↦
      ‖(z : Fin n → ℂ)‖ ^ (n * (N + 1)) * ‖F z.1‖) (Bornology.cobounded _) (𝓝 0)) :
    ContinuousOn (fun w : Fin n → ℂ ↦
      if ∀ j : Fin n, 1 + w j ≠ 0 then
        F (tubeCayleyInv w) / ∏ j : Fin n, (1 + w j) ^ (N + 1)
      else 0) (closedUnitPolydisc n) := by
  intro w₀ hw₀
  by_cases hall : ∀ j : Fin n, 1 + w₀ j ≠ 0
  · let V : Set (Fin n → ℂ) := {w | ∀ j : Fin n, 1 + w j ≠ 0}
    have hV_open : IsOpen V := by
      rw [show V = ⋂ j : Fin n, {w : Fin n → ℂ | 1 + w j ≠ 0} by ext w; simp [V]]
      exact isOpen_iInter_of_finite fun j ↦
        isOpen_ne.preimage (continuous_const.add (continuous_apply j))
    have hc_quot : ContinuousWithinAt
        (fun w ↦ F (tubeCayleyInv w) / ∏ j : Fin n, (1 + w j) ^ (N + 1))
        (closedUnitPolydisc n ∩ V) w₀ :=
      ContinuousWithinAt.div
        ((hF_cd.continuousOn (tubeCayleyInv w₀) (mem_closure_firstOctantTube_iff.mpr fun j ↦
          cayleyDisc_im_nonneg (by simpa [mem_closedBall] using hw₀ j trivial) (hall j))).comp
          (continuousWithinAt_pi.mpr fun j ↦ by
            simp_rw [tubeCayleyInv_apply, cayleyDisc_def]
            exact (continuous_const.mul
              (continuous_const.sub (continuous_apply j))).continuousWithinAt.div
              (continuous_const.add (continuous_apply j)).continuousWithinAt (hall j))
          fun _ hw ↦ mem_closure_firstOctantTube_iff.mpr fun j ↦ cayleyDisc_im_nonneg
            (by simpa [mem_closedBall] using hw.1 j trivial) (hw.2 j))
        (continuous_finsetProd Finset.univ fun j _ ↦
          ((continuous_const.add (continuous_apply j)).pow (N + 1))).continuousWithinAt
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hall j))
    exact (hc_quot.congr (fun _ hw ↦ ite_eq_left_of_eq_true _ _ (eq_true hw.2))
      (ite_eq_left_of_eq_true _ _ (eq_true hall))).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin (closedUnitPolydisc n) (hV_open.mem_nhds hall))
  · have hw₀_val : (if ∀ j : Fin n, 1 + w₀ j ≠ 0 then
        F (tubeCayleyInv w₀) / ∏ j : Fin n, (1 + w₀ j) ^ (N + 1) else 0) = 0 :=
      ite_eq_right_of_eq_false _ _ (eq_false hall)
    push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
    rw [ContinuousWithinAt, hw₀_val, tendsto_nhdsWithin_nhds]
    intro η hη
    let z₀ : closure (imagTubeDomain (firstOctant n)) :=
      ⟨0, mem_closure_firstOctantTube_iff.mpr fun _ ↦ by simp⟩
    obtain ⟨R₀, _, hR₀⟩ := (hasBasis_cobounded_compl_closedBall z₀).eventually_iff.mp
      (hF_decay (ball_mem_nhds 0 hη))
    let R₁ : ℝ := max 1 (max R₀ 0) + 1
    have hR₁_ge1 : 1 ≤ R₁ := by linarith [le_max_left (1 : ℝ) (max R₀ 0)]
    refine ⟨min 1 (1 / R₁), lt_min zero_lt_one (one_div_pos.mpr (by positivity)),
      fun w hwK hw_dist ↦ ?_⟩
    rw [dist_zero_right]
    by_cases hall_w : ∀ j : Fin n, 1 + w j ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall_w), norm_div]
      let z : Fin n → ℂ := tubeCayleyInv w
      have hz_cl : z ∈ closure (imagTubeDomain (firstOctant n)) :=
        mem_closure_firstOctantTube_iff.mpr
          fun j ↦ cayleyDisc_im_nonneg (by simpa [mem_closedBall] using hwK j trivial) (hall_w j)
      have h1w_j₀ : ‖1 + w j₀‖ < min 1 (1 / R₁) := by
        rw [show 1 + w j₀ = w j₀ - w₀ j₀ by linear_combination hj₀]
        exact (norm_le_pi_norm (w - w₀) j₀).trans_lt (by simpa [dist_eq_norm] using hw_dist)
      have h1sub_j₀ : 1 ≤ ‖1 - w j₀‖ := by
        have htri := norm_add_le (1 + w j₀) (1 - w j₀)
        rw [show (1 + w j₀) + (1 - w j₀) = (2 : ℂ) by ring, norm_ofNat] at htri
        linarith [lt_of_lt_of_le h1w_j₀ (min_le_left _ _)]
      have hz_ge : R₁ ≤ ‖z‖ := by
        have hzj₀ : ‖z j₀‖ = ‖1 - w j₀‖ / ‖1 + w j₀‖ := by
          simp [z, tubeCayleyInv_apply, cayleyDisc_def]
        have hle_div : R₁ ≤ ‖1 - w j₀‖ / ‖1 + w j₀‖ := by
          rw [le_div_iff₀ (norm_pos_iff.mpr (hall_w j₀))]
          exact ((mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le h1w_j₀ (min_le_right _ _)))
            (by positivity)).trans_eq (mul_one_div_cancel (by positivity))).trans h1sub_j₀
        exact (hle_div.trans_eq hzj₀.symm).trans (norm_le_pi_norm z j₀)
      have hz_ge1 : 1 ≤ ‖z‖ := hR₁_ge1.trans hz_ge
      have hden_ge : ‖z‖ ^ (-((n * (N + 1) : ℕ) : ℝ)) ≤ ‖∏ j : Fin n, (1 + w j) ^ (N + 1)‖ := by
        have hprod_lb : (∏ _j : Fin n, (‖z‖⁻¹) ^ (N + 1)) ≤
            ‖∏ j : Fin n, (1 + w j) ^ (N + 1)‖ := by
          rw [norm_prod]; refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
          rw [norm_pow]; refine pow_le_pow_left₀ (by positivity) ?_ (N + 1)
          have hzi : I + z j ≠ 0 := add_I_cayleyDisc_ne_zero (hall_w j)
          have h1w_eq : 1 + w j = 2 * I / (I + z j) := by
            calc 1 + w j = 1 + cayleyUHP (z j) := by
                  dsimp only [z]; rw [tubeCayleyInv_apply, cayleyUHP_cayleyDisc (hall_w j)]
              _ = 2 * I / (I + z j) := one_add_cayleyUHP hzi
          rw [h1w_eq, norm_div, norm_mul, norm_ofNat, norm_I, mul_one, inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr hzi)]
          have htri : ‖I + z j‖ ≤ 1 + ‖z‖ := (norm_add_le I (z j)).trans
            (by rw [norm_I]; exact add_le_add le_rfl (norm_le_pi_norm z j))
          linarith
        have heq_M : (∏ _j : Fin n, (‖z‖⁻¹) ^ (N + 1)) = ‖z‖ ^ (-((n * (N + 1) : ℕ) : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm,
            ← Real.rpow_natCast, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        exact heq_M ▸ hprod_lb
      have hz_not_mem : (⟨z, hz_cl⟩ : closure (imagTubeDomain (firstOctant n))) ∉
          closedBall z₀ R₀ := fun hmem ↦ by
        have hnorm_le : ‖z‖ ≤ R₀ := by simpa [Subtype.dist_eq, z₀] using mem_closedBall.mp hmem
        dsimp only [R₁] at hz_ge; linarith [le_max_left R₀ 0, le_max_right (1 : ℝ) (max R₀ 0)]
      have hF_small : ‖z‖ ^ (n * (N + 1)) * ‖F z‖ < η := by
        have h := mem_ball.mp (hR₀ (x := ⟨z, hz_cl⟩) hz_not_mem)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      refine (div_le_div_of_nonneg_left (norm_nonneg _)
        (Real.rpow_pos_of_pos (by positivity) _) hden_ge).trans_lt ?_
      rwa [Real.rpow_neg (by positivity), div_inv_eq_mul, Real.rpow_natCast, mul_comm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall_w), norm_zero]; exact hη

/-- **Theorem 4.2** (Deng–Li–Qian): for $0 < p < \infty$ and $N p > 1$, the shifted rational
class $\mathfrak{R}_N(i, \dots, i)$ (`shiftedRationalClass n (fun _ ↦ Complex.I) N`) is dense
in `Complex.TubeHardy p (Complex.firstOctant n)`. -/
theorem theorem_4_2 {n N : ℕ} {p : ℝ} [Fact (0 < p)] (hNp : 1 < (N : ℝ) * p)
    (f : Complex.TubeHardy p (Complex.firstOctant n)) (ε : ℝ) (hε : 0 < ε) :
    ∃ R ∈ shiftedRationalClass n (fun _ ↦ Complex.I) N,
      ∃ hR : Complex.IsTubeHardy p (Complex.firstOctant n) R,
        ‖Complex.TubeHardy.mkOfIsTubeHardy R hR - f‖ < ε := by
  have hp : 0 < p := Fact.out
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let R : (Fin 0 → ℂ) → ℂ := fun _ ↦ f 0
    have hR_hardy : IsTubeHardy p (firstOctant 0) R :=
      f.isTubeHardy.congr_imagTubeDomain fun z _ ↦ by simp [R, Subsingleton.elim z 0]
    refine ⟨R, ⟨MvPolynomial.C (f 0), fun z ↦ by simp [R]⟩, hR_hardy, ?_⟩
    have heq : TubeHardy.mkOfIsTubeHardy R hR_hardy = f := TubeHardy.ext fun z hz ↦ by
      rw [TubeHardy.mkOfIsTubeHardy_apply_of_mem hz]; simp [R, Subsingleton.elim z 0]
    rw [heq, sub_self, TubeHardy.norm_zero]; exact hε
  · let C_tri : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
    have hC_tri : 0 < C_tri := zero_lt_two.trans_le (le_max_left _ _)
    let M : ℕ := n * (N + 1)
    have hMp : 1 < (M : ℝ) * p := by
      have hNM_r : (N : ℝ) < (M : ℝ) :=
        Nat.cast_lt.mpr (by dsimp [M]; have h1n : 1 ≤ n := hn; nlinarith)
      nlinarith
    obtain ⟨fM, ⟨F, hF_eq, hF_cd, hF_decay⟩, hfM_dist⟩ :=
      theorem_4_1 (N := M) hMp f (ε / (2 * C_tri)) (by positivity)
    let hTilde : (Fin n → ℂ) → ℂ := fun w ↦
      if ∀ j : Fin n, 1 + w j ≠ 0 then
        F (tubeCayleyInv w) / ∏ j : Fin n, (1 + w j) ^ (N + 1)
      else 0
    have hball_ne : ∀ {w : Fin n → ℂ}, w ∈ unitPolydisc n → ∀ j : Fin n, 1 + w j ≠ 0 :=
      fun hw j ↦ one_add_ne_zero_of_norm_lt_one (by
        rw [mem_univ_pi] at hw; simpa [mem_ball] using hw j)
    have hh_diff : DifferentiableOn ℂ hTilde (unitPolydisc n) := by
      have hcay_diff : DifferentiableOn ℂ tubeCayleyInv (unitPolydisc n) :=
        differentiableOn_pi.mpr fun j ↦
          (((differentiable_const I).mul
            ((differentiable_const (1 : ℂ)).sub (differentiable_apply j))).differentiableOn.mul
            (((differentiable_const (1 : ℂ)).add (differentiable_apply j)).differentiableOn.inv
              fun _ hw ↦ hball_ne hw j)).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm
      have hnum : DifferentiableOn ℂ (fun w ↦ F (tubeCayleyInv w)) (unitPolydisc n) :=
        (fM.differentiableOn.congr fun z hz ↦ hF_eq z hz).comp hcay_diff fun w hw ↦ by
          rw [mem_univ_pi] at hw
          exact mem_imagTubeDomain_iff.mpr (mem_firstOctant_iff.mpr fun j ↦
            cayleyDisc_im_pos (by simpa [mem_ball] using hw j))
      have hden : DifferentiableOn ℂ (fun w : Fin n → ℂ ↦ ∏ j : Fin n, (1 + w j) ^ (N + 1))
          (unitPolydisc n) :=
        differentiableOn_finset_prod fun j _ ↦
          ((differentiable_const (1 : ℂ)).add (differentiable_apply j)).differentiableOn.pow (N + 1)
      exact (((hnum.mul (hden.inv fun _ hw ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
        pow_ne_zero _ (hball_ne hw j))).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm).congr
        fun _ hw ↦ ite_eq_left_of_eq_true _ _ (eq_true (hball_ne hw)))
    let I_1 : ℝ := ∫ t : ℝ, coordWeight N p t
    let C_int : ℝ := (2 : ℝ) ^ ((n * (N + 1) : ℕ) * p) * I_1 ^ n
    have hCint_nn : 0 ≤ C_int := mul_nonneg (by positivity)
      (pow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _) n)
    let η : ℝ := (ε / (2 * C_tri)) / ((C_int + 1) ^ (1 / p))
    have hη_pos : 0 < η := div_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    obtain ⟨P, hP⟩ := exists_mvPolynomial_approx_closedUnitPolydisc
      (continuousOn_cayleyPullback hF_cd hF_decay) hh_diff hη_pos
    let P_scaled : MvPolynomial (Fin n) ℂ :=
      MvPolynomial.aeval (fun j : Fin n ↦ (2 * I) • MvPolynomial.X j) P
    let P_final : MvPolynomial (Fin n) ℂ := MvPolynomial.C (((2 * I) ^ (N + 1)) ^ n) * P_scaled
    let R : (Fin n → ℂ) → ℂ := fun z ↦
      (∏ j : Fin n, (z j + I) ^ (-(N + 1 : ℤ))) * MvPolynomial.eval (fun j ↦ (z j + I)⁻¹) P_final
    have hR_eq_pullback : ∀ z : Fin n → ℂ, (∀ j : Fin n, z j + I ≠ 0) →
        R z = (∏ j : Fin n, (1 + cayleyUHP (z j)) ^ (N + 1)) *
          MvPolynomial.eval (fun j ↦ cayleyUHP (z j) + 1) P := fun z hz ↦ by
      have h1add : ∀ j : Fin n, 1 + cayleyUHP (z j) = (2 * I) * (z j + I)⁻¹ := fun j ↦ by
        rw [one_add_cayleyUHP (by rw [add_comm]; exact hz j), div_eq_mul_inv, add_comm]
      have hprod_eq : (∏ j : Fin n, (1 + cayleyUHP (z j)) ^ (N + 1)) =
          ((2 * I) ^ (N + 1)) ^ n * ∏ j : Fin n, (z j + I) ^ (-(N + 1 : ℤ)) := by
        simp_rw [h1add, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [zpow_neg, ← Int.natCast_succ, zpow_natCast, inv_pow]
      have hev_eq : MvPolynomial.eval (fun j ↦ (z j + I)⁻¹) P_scaled =
          MvPolynomial.eval (fun j ↦ cayleyUHP (z j) + 1) P := by
        dsimp only [P_scaled]; rw [mvPolynomial_eval_aeval]
        refine congr_arg (fun g ↦ MvPolynomial.eval g P) (funext fun j ↦ ?_)
        simp only [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
          MvPolynomial.eval_X]
        rw [add_comm (cayleyUHP (z j)) 1, h1add j]
      dsimp only [R, P_final]; rw [map_mul, MvPolynomial.eval_C, hev_eq, hprod_eq]; ring
    have hFR_bound : ∀ (x y : Fin n → ℝ), (∀ j : Fin n, 0 ≤ y j) →
        ‖F (tubePoint x y) - R (tubePoint x y)‖ ^ p ≤
          η ^ p * ((2 : ℝ) ^ ((n * (N + 1) : ℕ) * p) * ∏ j : Fin n, coordWeight N p (x j)) :=
      fun x y hy ↦ by
        let z : Fin n → ℂ := tubePoint x y
        have hz_im : ∀ j : Fin n, 0 ≤ (z j).im := fun j ↦ by simpa [z] using hy j
        have hz_ne : ∀ j : Fin n, z j + I ≠ 0 := fun j ↦
          TauCeti.add_I_ne_zero_of_im_nonneg (hz_im j)
        let w : Fin n → ℂ := tubeCayley z
        have hwK : w ∈ closedUnitPolydisc n := fun j _ ↦ by
          rw [mem_closedBall, dist_zero_right]; dsimp only [w]; rw [tubeCayley_apply]
          exact (norm_cayleyUHP_le_one_iff (by rw [add_comm]; exact hz_ne j)).mpr (hz_im j)
        have hw1 : ∀ j : Fin n, 1 + w j ≠ 0 := fun j ↦ by
          have hcomm : I + z j ≠ 0 := by rw [add_comm]; exact hz_ne j
          dsimp only [w]; rw [tubeCayley_apply, one_add_cayleyUHP hcomm]
          exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hcomm
        have hFz : F z = (∏ j : Fin n, (1 + w j) ^ (N + 1)) * hTilde w := by
          have hinv : tubeCayleyInv w = z := funext fun j ↦
            cayleyDisc_cayleyUHP (by rw [add_comm]; exact hz_ne j)
          dsimp only [hTilde]; rw [ite_eq_left_of_eq_true _ _ (eq_true hw1), hinv,
            mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hw1 j))]
        have hdiff_pt : ‖F z - R z‖ ≤
            η * ∏ j : Fin n, (2 / Real.sqrt (1 + x j ^ 2)) ^ (N + 1) := by
          rw [hFz, hR_eq_pullback z hz_ne]; dsimp only [w]; simp only [tubeCayley_apply]
          rw [← mul_sub, norm_mul, mul_comm]
          refine mul_le_mul (le_of_lt (hP w hwK)) ?_ (norm_nonneg _) hη_pos.le
          rw [norm_prod]; refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
          rw [norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ (N + 1)
          have hcomm : I + z j ≠ 0 := by rw [add_comm]; exact hz_ne j
          rw [one_add_cayleyUHP hcomm, norm_div, norm_mul, norm_ofNat, norm_I, mul_one]
          refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) ?_
          have hsq : 1 + x j ^ 2 ≤ ‖I + z j‖ ^ 2 := by
            rw [Complex.sq_norm, normSq_apply]
            simp only [z, tubePoint_apply, add_re, add_im, I_re, I_im, mul_re, mul_im,
              ofReal_re, ofReal_im, zero_add, mul_zero, sub_self, add_zero, mul_one]
            have hyj := hy j; nlinarith [sq_nonneg (y j)]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
        refine (Real.rpow_le_rpow (norm_nonneg _) hdiff_pt hp.le).trans_eq ?_
        rw [Real.mul_rpow hη_pos.le (Finset.prod_nonneg fun _ _ ↦ by positivity),
          ← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ by positivity)]
        congr 1
        have hcoord : ∀ j : Fin n, ((2 / Real.sqrt (1 + x j ^ 2)) ^ (N + 1)) ^ p =
            (2 : ℝ) ^ ((N + 1 : ℕ) * p) * coordWeight N p (x j) := fun j ↦ by
          unfold coordWeight
          rw [div_pow, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ),
            ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow,
            ← Real.rpow_natCast ((1 + x j ^ 2) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
          congr 1; congr 1; push_cast; ring
        simp only [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
        congr 1; congr 1; push_cast; ring
    have hint_W := integrable_prod_coordWeight n N hNp
    have hint_W_eq : (∫ x : Fin n → ℝ, ∏ j : Fin n, coordWeight N p (x j)) = I_1 ^ n := by
      rw [volume_pi, integral_fintype_prod_eq_prod (fun _ ↦ coordWeight N p),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hR_cont_cl : ContinuousOn R (closure (imagTubeDomain (firstOctant n))) :=
      continuousOn_shiftedRational P_final
    let K_p : ℝ := max 1 ((2 : ℝ) ^ (p - 1))
    have hKp_pos : 0 < K_p := zero_lt_one.trans_le (le_max_left _ _)
    let cW : ℝ := η ^ p * (2 : ℝ) ^ ((n * (N + 1) : ℕ) * p)
    have hR_hardy : IsTubeHardy p (firstOctant n) R :=
      isTubeHardy_of_slice_majorant hp (differentiableOn_shiftedRational P_final) hR_cont_cl
        (fun y x ↦ K_p * (‖tubeSlice fM y x‖ ^ p + cW * ∏ j : Fin n, coordWeight N p (x j)))
        (mul_nonneg hKp_pos.le (add_nonneg (Real.rpow_nonneg (TubeHardy.norm_nonneg fM) p)
          (mul_nonneg (Real.rpow_nonneg hη_pos.le p) hCint_nn)))
        (fun _ hy ↦ ((integrable_tubeSlice_rpow hp fM hy).add (hint_W.const_mul cW)).const_mul K_p)
        (fun y hy x ↦ by
          have hmem_xy : tubePoint x y ∈ imagTubeDomain (firstOctant n) :=
            mem_imagTubeDomain_tubePoint_iff.mpr hy
          have hadd_le : ‖R (tubePoint x y)‖ ^ p ≤
              K_p * (‖tubeSlice fM y x‖ ^ p + ‖F (tubePoint x y) - R (tubePoint x y)‖ ^ p) := by
            rw [tubeSlice_apply]
            calc ‖R (tubePoint x y)‖ ^ p
                = ‖fM (tubePoint x y) + (R (tubePoint x y) - F (tubePoint x y))‖ ^ p := by
                    rw [hF_eq _ hmem_xy]; ring_nf
              _ ≤ K_p * (‖fM (tubePoint x y)‖ ^ p +
                    ‖R (tubePoint x y) - F (tubePoint x y)‖ ^ p) := rpow_norm_add_le hp _ _
              _ = K_p * (‖fM (tubePoint x y)‖ ^ p +
                    ‖F (tubePoint x y) - R (tubePoint x y)‖ ^ p) := by
                    rw [norm_sub_rev (R (tubePoint x y)) (F (tubePoint x y))]
          refine hadd_le.trans (mul_le_mul_of_nonneg_left ?_ hKp_pos.le)
          have htail_pt := hFR_bound x y (fun j ↦ ((mem_firstOctant_iff.mp hy) j).le)
          rw [← mul_assoc] at htail_pt; exact add_le_add le_rfl htail_pt)
        (fun _ hy ↦ by
          rw [integral_const_mul, integral_add (integrable_tubeSlice_rpow hp fM hy)
            (hint_W.const_mul cW), integral_const_mul, hint_W_eq]
          have hcW_eq : cW * I_1 ^ n = η ^ p * C_int := by dsimp only [cW, C_int]; ring
          rw [hcW_eq]
          exact mul_le_mul_of_nonneg_left
            (add_le_add_left (fM.tubeSliceIntegral_le_norm_rpow hy) _) hKp_pos.le)
    let gR : TubeHardy p (firstOctant n) := TubeHardy.mkOfIsTubeHardy R hR_hardy
    refine ⟨R, ⟨P_final, fun _ ↦ rfl⟩, hR_hardy, dist_lt_of_mid ?_ hfM_dist⟩
    have hiso := norm_rpow_eq_integral_of_closure (gR - fM) (G := fun z ↦ R z - F z)
      (fun z hz ↦ by rw [TubeHardy.sub_apply gR fM z, TubeHardy.mkOfIsTubeHardy_apply_of_mem hz,
        hF_eq z hz])
      (hR_cont_cl.sub hF_cd.continuousOn)
    have hpow_le : ‖gR - fM‖ ^ p ≤ η ^ p * C_int := by
      rw [hiso]
      have hpt_0 : ∀ x : Fin n → ℝ,
          ‖R (fun j ↦ (x j : ℂ)) - F (fun j ↦ (x j : ℂ))‖ ^ p ≤
            η ^ p * ((2 : ℝ) ^ ((n * (N + 1) : ℕ) * p) * ∏ j : Fin n, coordWeight N p (x j)) :=
        fun x ↦ by simpa [tubePoint_zero_right, norm_sub_rev] using hFR_bound x 0 fun _ ↦ le_rfl
      have hint_0 := integrable_of_cont_norm_rpow_le hp
        ((hR_cont_cl.sub hF_cd.continuousOn).comp_continuous
          (continuous_pi fun j ↦ continuous_ofReal.comp (continuous_apply j))
          fun _ ↦ mem_closure_firstOctantTube_iff.mpr fun _ ↦ by simp)
        ((hint_W.const_mul _).const_mul _) hpt_0
      exact (integral_mono hint_0 ((hint_W.const_mul _).const_mul _) hpt_0).trans_eq
        (by rw [integral_const_mul, integral_const_mul, hint_W_eq])
    calc ‖gR - fM‖ = (‖gR - fM‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (TubeHardy.norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (η ^ p * C_int) ^ (1 / p) := Real.rpow_le_rpow
          (Real.rpow_nonneg (TubeHardy.norm_nonneg _) p) hpow_le (by positivity)
      _ = η * C_int ^ (1 / p) := by rw [Real.mul_rpow (Real.rpow_nonneg hη_pos.le p) hCint_nn,
          ← Real.rpow_mul hη_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
      _ < η * (C_int + 1) ^ (1 / p) := mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow hCint_nn (by linarith) (one_div_pos.mpr hp)) hη_pos
      _ = ε / (2 * C_tri) := by
          dsimp only [η]; exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) _).ne'

end ShiftedRationalDensity

/-! ### 4. Extension to All $2^n$ Octants (Corollary 4.1 and Theorem D) -/

section OctantRationalDensity

private lemma shiftedRationalClass_comp_octantReflect {n N : ℕ} (σ : Fin n → Bool)
    {R₀ : (Fin n → ℂ) → ℂ} (hR₀ : R₀ ∈ shiftedRationalClass n (fun _ ↦ I) N) :
    (fun z : Fin n → ℂ ↦ R₀ (octantReflect σ z)) ∈
      shiftedRationalClass n (fun j ↦ (octantSign (σ j) : ℂ) * I) N := by
  obtain ⟨P₀, hP₀⟩ := hR₀
  let s : Fin n → ℂ := fun j ↦ (octantSign (σ j) : ℂ)
  have hs_sq : ∀ j : Fin n, s j ^ 2 = 1 := fun j ↦ by
    dsimp [s]; rw [← ofReal_pow, octantSign_sq, ofReal_one]
  have hs_inv : ∀ j : Fin n, (s j)⁻¹ = s j := fun j ↦
    inv_eq_of_mul_eq_one_left (by simpa [sq] using hs_sq j)
  refine ⟨MvPolynomial.C (∏ j : Fin n, (s j) ^ (-(N + 1 : ℤ))) *
    MvPolynomial.aeval (fun j : Fin n ↦ s j • MvPolynomial.X j) P₀, fun z ↦ ?_⟩
  have harg : ∀ j : Fin n, (octantReflect σ z j + I) = s j * (z j + s j * I) := fun j ↦ by
    simp only [octantReflect_apply, s]
    calc (octantSign (σ j) : ℂ) * z j + I
        = (octantSign (σ j) : ℂ) * z j + ((octantSign (σ j) : ℂ) ^ 2) * I := by
          rw [hs_sq j, one_mul]
      _ = (octantSign (σ j) : ℂ) * (z j + (octantSign (σ j) : ℂ) * I) := by ring
  have hprod : (∏ j : Fin n, (octantReflect σ z j + I) ^ (-(N + 1 : ℤ))) =
      (∏ j : Fin n, (s j) ^ (-(N + 1 : ℤ))) * ∏ j : Fin n, (z j + s j * I) ^ (-(N + 1 : ℤ)) := by
    simp_rw [harg, mul_zpow, Finset.prod_mul_distrib]
  have hev : MvPolynomial.eval (fun j ↦ (octantReflect σ z j + I)⁻¹) P₀ =
      MvPolynomial.eval (fun j ↦ (z j + s j * I)⁻¹)
        (MvPolynomial.aeval (fun j : Fin n ↦ s j • MvPolynomial.X j) P₀) := by
    rw [mvPolynomial_eval_aeval]
    refine congr_arg (fun g ↦ MvPolynomial.eval g P₀) (funext fun j ↦ ?_)
    rw [harg j]; simp [hs_inv j]; ring
  dsimp only [s]; rw [hP₀, hprod, hev, map_mul, MvPolynomial.eval_C]; ring

/-- **Corollary 4.1** (Deng–Li–Qian): for every octant sign pattern $\sigma \in \{\pm 1\}^n$,
$0 < p < \infty$, and $N p > 1$, the shifted rational class
$\mathfrak{R}_N(\sigma_1 i, \dots, \sigma_n i)$ is dense in $H^p(T_{\Gamma_\sigma})$. -/
theorem corollary_4_1 {n N : ℕ} {p : ℝ} [Fact (0 < p)] (hNp : 1 < (N : ℝ) * p)
    (σ : Fin n → Bool) (f : Complex.TubeHardy p (Complex.octantCone σ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R ∈ shiftedRationalClass n (fun j ↦ (Complex.octantSign (σ j) : ℂ) * Complex.I) N,
      ∃ hR : Complex.IsTubeHardy p (Complex.octantCone σ) R,
        ‖Complex.TubeHardy.mkOfIsTubeHardy R hR - f‖ < ε := by
  obtain ⟨R₀, hR₀_mem, hR₀_hardy, hR₀_dist⟩ := theorem_4_2 hNp (TubeHardy.octantEquiv σ f) ε hε
  let R : (Fin n → ℂ) → ℂ := fun z ↦ R₀ (octantReflect σ z)
  have hR_hardy : IsTubeHardy p (octantCone σ) R :=
    (isTubeHardy_comp_octantReflect_iff σ R₀).mpr hR₀_hardy
  refine ⟨R, shiftedRationalClass_comp_octantReflect σ hR₀_mem, hR_hardy, ?_⟩
  let gR₀ : TubeHardy p (firstOctant n) := TubeHardy.mkOfIsTubeHardy R₀ hR₀_hardy
  have heq_symm : TubeHardy.mkOfIsTubeHardy R hR_hardy = (TubeHardy.octantEquiv σ).symm gR₀ :=
    TubeHardy.ext fun z hz ↦ by
      rw [TubeHardy.mkOfIsTubeHardy_apply_of_mem hz,
        TubeHardy.octantEquiv_symm_apply_of_mem σ gR₀ hz,
        TubeHardy.mkOfIsTubeHardy_apply_of_mem
          ((octantReflect_mem_imagTubeDomain_firstOctant_iff σ z).mpr hz)]
  rw [heq_symm, ← ((TubeHardy.octantEquiv σ).symm_apply_apply f), ← map_sub,
    ← TubeHardy.norm_octantEquiv σ, LinearEquiv.apply_symm_apply]
  exact hR₀_dist

/-- **Theorem D** (Deng–Qian): one-dimensional specialization (`n = 1`) of Theorem 4.2 and
Corollary 4.1 showing that $\mathfrak{R}_N(i)$ is dense in $H^p(\mathbb{C}_+)$ and
$\mathfrak{R}_N(-i)$ is dense in $H^p(\mathbb{C}_-)$ for $0 < p < \infty$ and $N p > 1$. -/
theorem theorem_D {N : ℕ} {p : ℝ} [Fact (0 < p)] (hNp : 1 < (N : ℝ) * p) :
    (∀ (f : Complex.TubeHardy p (Complex.firstOctant 1)) (ε : ℝ), 0 < ε →
      ∃ R ∈ shiftedRationalClass 1 (fun _ ↦ Complex.I) N,
        ∃ hR : Complex.IsTubeHardy p (Complex.firstOctant 1) R,
          ‖Complex.TubeHardy.mkOfIsTubeHardy R hR - f‖ < ε) ∧
    (∀ (f : Complex.TubeHardy p (Complex.octantCone (fun _ ↦ false))) (ε : ℝ), 0 < ε →
      ∃ R ∈ shiftedRationalClass 1 (fun _ ↦ -Complex.I) N,
        ∃ hR : Complex.IsTubeHardy p (Complex.octantCone (fun _ ↦ false)) R,
          ‖Complex.TubeHardy.mkOfIsTubeHardy R hR - f‖ < ε) := by
  refine ⟨fun f ε hε ↦ theorem_4_2 hNp f ε hε, fun f ε hε ↦ ?_⟩
  simpa using corollary_4_1 hNp (fun _ : Fin 1 ↦ false) f ε hε

end OctantRationalDensity

end Papers.arxiv_1711_04918
