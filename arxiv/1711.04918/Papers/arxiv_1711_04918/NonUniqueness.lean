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

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_1711_04918.Defs

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.arxiv_1711_04918.Decomposition
import Papers.arxiv_1711_04918.OctantGluing
import Papers.arxiv_1711_04918.RealPoleRational
import Papers.arxiv_1711_04918.SmoothAndRationalDensity

/-!
# Non-Uniqueness of Hardy Space Decompositions and Intersection Characterization

This module completes the formalization of Guan-Tie Deng, Hai-Chou Li, and Tao Qian, *"Hardy
Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational Approximation"*
(`arXiv:1711.04918v1`), covering Lemma 3.1-1 (both half-planes), Remark 3.1 (non-uniqueness),
Theorem 4.3 (full intersection characterization), and Theorem B (Aleksandrov's 1D theorem):

1. `lemma_3_1_1` (**Lemma 3.1-1**): for $0 < p < 1$ and $k = \pm 1$ (`b : Bool`), a rational
   function $R(z) = P(z)/Q(z)$ holomorphic on $\mathbb{C}_k$ with $R \in L^p(\mathbb{R})$
   belongs to $H^p(\mathbb{C}_k)$.
2. `inter_octantBoundaryHardy_subset_intersectionClosureSpace`: reverse inclusion
   $\bigcap_\sigma H^p_\sigma(\mathbb{R}^n) \subseteq X^p$ via `corollary_4_1` and
   `exists_realPoleRationalSpec_gluing`.
3. `theorem_4_3` (**Theorem 4.3**):
   $X^p = \bigcap_{\sigma \in \{\pm 1\}^n} H^p_\sigma(\mathbb{R}^n) \neq \emptyset$ with a nonzero
   witness.
4. `remark_3_1_nonunique` (**Remark 3.1**): $\bigcap_\sigma H^p_\sigma(\mathbb{R}^n)$ contains a
   nonzero element for every $n \ge 0$, and for $n \ge 1$ the decomposition
   $f = \sum_\sigma g_\sigma$ of any $f \in L^p(\mathbb{R}^n)$ is non-unique.
5. `theorem_B` (**Theorem B**, Aleksandrov): for $0 < p < 1$, the $L^p(\mathbb{R})$ closure of
   simple-real-pole rational functions $\sum_{j=1}^N c_j / (x - a_j)$ in $L^p(\mathbb{R})$
   equals $H^p_+(\mathbb{R}) \cap H^p_-(\mathbb{R})$.

All declarations are isolated inside `namespace Papers.arxiv_1711_04918`.
-/

public section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1711_04918

section HalfPlaneRational

private lemma eval_polyEval₂_X0 (P : ℂ[X]) (z : Fin 1 → ℂ) :
    MvPolynomial.eval z (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 1)) P) =
      P.eval (z 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, map_mul, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_X, Polynomial.eval_monomial]

/-- **Lemma 3.1-1** (Deng–Qian): for $0 < p < 1$ and $k = \pm 1$ (`b : Bool`), if a rational
function $R(z) = P(z)/Q(z)$ is holomorphic on the half-plane $\mathbb{C}_k$ and
$R \in L^p(\mathbb{R})$, then $R \in H^p(\mathbb{C}_k)$. -/
theorem lemma_3_1_1 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) (P Q : ℂ[X]) (hQ : Q ≠ 0)
    (hhol : DifferentiableOn ℂ (fun z : ℂ ↦ P.eval z / Q.eval z)
      {z : ℂ | 0 < Complex.octantSign b * z.im})
    (hint : Integrable (fun x : ℝ ↦ ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ ^ p) volume) :
    Complex.IsTubeHardy p (Complex.octantCone (fun _ : Fin 1 ↦ b))
      (fun z : Fin 1 → ℂ ↦ P.eval (z 0) / Q.eval (z 0)) := by
  let P' : MvPolynomial (Fin 1) ℂ :=
    Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 1)) P
  let Q' : Fin 1 → ℂ[X] := fun _ ↦ Q
  have hQ' : ∀ k : Fin 1, Q' k ≠ 0 := fun _ ↦ hQ
  have hrew : ∀ z : Fin 1 → ℂ,
      MvPolynomial.eval z P' / ∏ k : Fin 1, (Q' k).eval (z k) = P.eval (z 0) / Q.eval (z 0) :=
    fun z ↦ by simp only [P', Q', eval_polyEval₂_X0, Fin.prod_univ_one]
  have hhol' : DifferentiableOn ℂ
      (fun z : Fin 1 → ℂ ↦ MvPolynomial.eval z P' / ∏ k : Fin 1, (Q' k).eval (z k))
      (Complex.imagTubeDomain (Complex.octantCone (fun _ : Fin 1 ↦ b))) := by
    have hcomp : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ P.eval (z 0) / Q.eval (z 0))
        (Complex.imagTubeDomain (Complex.octantCone (fun _ : Fin 1 ↦ b))) :=
      hhol.comp (differentiable_apply (0 : Fin 1)).differentiableOn fun z hz ↦
        Complex.mem_octantCone_iff.mp ((Complex.mem_imagTubeDomain_iff (z := z)).mp hz) 0
    exact hcomp.congr fun z _ ↦ hrew z
  have hint' : Integrable
      (fun x : Fin 1 → ℝ ↦
        ‖MvPolynomial.eval (fun k ↦ (x k : ℂ)) P' / ∏ k : Fin 1, (Q' k).eval (x k : ℂ)‖ ^ p)
      volume := by
    have hmp1 : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) volume volume :=
      volume_preserving_funUnique (Fin 1) ℝ
    refine ((hmp1.integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr hint).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]
    rw [hrew (fun k ↦ (x k : ℂ))]
  exact (corollary_3_1 hp0 hp1 (fun _ ↦ b) P' Q' hQ' hhol' hint').congr_imagTubeDomain
    fun z _ ↦ hrew z

end HalfPlaneRational

section IntersectionCharacterization

private lemma lp_norm_nonneg' {n : ℕ} {p : ℝ}
    (u : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) : 0 ≤ ‖u‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_nonneg

private lemma integrable_lp_norm_rpow' {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (u : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :
    Integrable (fun x : Fin n → ℝ ↦ ‖(u : (Fin n → ℝ) → ℂ) x‖ ^ p) volume := by
  simpa only [ENNReal.toReal_ofReal hp0.le] using
    (Lp.memLp u).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top

private lemma lp_norm_rpow_eq_integral' {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (u : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :
    ‖u‖ ^ p = ∫ x : Fin n → ℝ, ‖(u : (Fin n → ℝ) → ℂ) x‖ ^ p := by
  have hint := integrable_lp_norm_rpow' hp0 u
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

private lemma lp_norm_add_rpow_le' {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (u v : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :
    ‖u + v‖ ^ p ≤ ‖u‖ ^ p + ‖v‖ ^ p := by
  have hu := integrable_lp_norm_rpow' hp0 u
  have hv := integrable_lp_norm_rpow' hp0 v
  rw [lp_norm_rpow_eq_integral' hp0, lp_norm_rpow_eq_integral' hp0,
    lp_norm_rpow_eq_integral' hp0, ← integral_add hu hv]
  refine integral_mono_ae (integrable_lp_norm_rpow' hp0 (u + v)) (hu.add hv) ?_
  filter_upwards [Lp.coeFn_add u v] with x hx
  rw [hx, Pi.add_apply]
  exact (Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_add_le _ _) hp0.le).trans
    (Real.rpow_add_le_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _) hp0.le hp1.le)

private lemma continuousAt_finset_prod'' {α β : Type*} [TopologicalSpace α]
    [CommMonoid β] [TopologicalSpace β] [ContinuousMul β]
    {ι : Type*} (s : Finset ι) {f : ι → α → β} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    convert (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) using 1
    ext x; exact Finset.prod_insert hi

private lemma continuousAt_shiftedRational_real {n N : ℕ} (σ : Fin n → Bool)
    {R : (Fin n → ℂ) → ℂ}
    (hR : R ∈ shiftedRationalClass n (fun j ↦ (Complex.octantSign (σ j) : ℂ) * Complex.I) N)
    (x : Fin n → ℝ) :
    ContinuousAt R (fun j ↦ (x j : ℂ)) := by
  obtain ⟨P, hP⟩ := hR
  let α : Fin n → ℂ := fun j ↦ (Complex.octantSign (σ j) : ℂ) * Complex.I
  let z₀ : Fin n → ℂ := fun j ↦ (x j : ℂ)
  have hrew : R = fun z : Fin n → ℂ ↦
      (∏ j : Fin n, ((z j + α j)⁻¹) ^ (N + 1)) * MvPolynomial.eval (fun j ↦ (z j + α j)⁻¹) P :=
    funext fun z ↦ by
      rw [hP z]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [zpow_neg, ← Int.natCast_succ, zpow_natCast, inv_pow]
  rw [hrew]
  have hne : ∀ j : Fin n, z₀ j + α j ≠ 0 := fun j h0 ↦ by
    have him := congr_arg Complex.im h0
    simp only [z₀, α, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at him
    exact Complex.octantSign_ne_zero (σ j) him
  have hinv_c : ∀ j : Fin n, ContinuousAt (fun z : Fin n → ℂ ↦ (z j + α j)⁻¹) z₀ := fun j ↦
    ((continuous_apply j).add continuous_const).continuousAt.inv₀ (hne j)
  have hprod_c : ContinuousAt (fun z : Fin n → ℂ ↦ ∏ j : Fin n, ((z j + α j)⁻¹) ^ (N + 1)) z₀ :=
    continuousAt_finset_prod'' Finset.univ fun j _ ↦ (hinv_c j).pow (N + 1)
  have hpoly_c :
      ContinuousAt (fun z : Fin n → ℂ ↦ MvPolynomial.eval (fun j ↦ (z j + α j)⁻¹) P) z₀ :=
    (MvPolynomial.differentiable_eval (𝕜 := ℂ) P).continuous.continuousAt.comp
      (continuousAt_pi.mpr hinv_c)
  exact hprod_c.mul hpoly_c

private lemma coeFn_tubeBoundaryLp_eq_of_continuousAt_ae {n : ℕ} {p : ℝ} [Fact (0 < p)]
    (σ : Fin n → Bool) {R : (Fin n → ℂ) → ℂ} (hR : Complex.IsTubeHardy p (Complex.octantCone σ) R)
    (hcont_ae : ∀ᵐ x : Fin n → ℝ ∂volume, ContinuousAt R (fun j ↦ (x j : ℂ))) :
    (Complex.TubeHardy.tubeBoundaryLp σ (Complex.TubeHardy.mkOfIsTubeHardy R hR) :
      (Fin n → ℝ) → ℂ) =ᵐ[volume] fun x : Fin n → ℝ ↦ R (fun j ↦ (x j : ℂ)) := by
  let F := Complex.TubeHardy.mkOfIsTubeHardy R hR
  have hbv : Complex.TubeHardy.tubeBoundaryValue σ F =ᵐ[volume]
      fun x : Fin n → ℝ ↦ R (fun j ↦ (x j : ℂ)) := by
    filter_upwards [Complex.TubeHardy.ae_tendsto_tubeNTBL σ F, hcont_ae] with x hx_nt hx_cont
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
    have h1 : Tendsto (fun k : ℕ ↦ F (seq k)) atTop
        (𝓝 (Complex.TubeHardy.tubeBoundaryValue σ F x)) :=
      (hx_nt (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).comp hseq_tend
    have h2 : Tendsto (fun k : ℕ ↦ F (seq k)) atTop (𝓝 (R (fun j ↦ (x j : ℂ)))) := by
      have heq : (fun k : ℕ ↦ F (seq k)) = fun k : ℕ ↦ R (seq k) := funext fun k ↦
        Complex.TubeHardy.mkOfIsTubeHardy_apply_of_mem (hseq_mem k).1
      rw [heq]
      exact hx_cont.tendsto.comp (tendsto_nhdsWithin_iff.mp hseq_tend).1
    exact tendsto_nhds_unique h1 h2
  exact (Complex.TubeHardy.coeFn_tubeBoundaryLp σ F).trans hbv

/-- Reverse inclusion of Theorem 4.3 (`arXiv:1711.04918v1`): for $0 < p < 1$,
$\bigcap_{\sigma \in \{\pm 1\}^n} H^p_\sigma(\mathbb{R}^n) \subseteq X^p$. -/
theorem inter_octantBoundaryHardy_subset_intersectionClosureSpace {n : ℕ} {p : ℝ}
    [Fact (0 < p)] (hp1 : p < 1) :
    (⋂ σ : Fin n → Bool, octantBoundaryHardy n p σ) ⊆ intersectionClosureSpace n p := by
  have hp0 : 0 < p := Fact.out
  intro g hg
  change g ∈ Complex.TubeHardy.lpClosure (realPoleRationalSet n p)
  rw [Complex.TubeHardy.mem_lpClosure_iff]
  intro ε hε
  choose f_oct hf_oct using fun σ : Fin n → Bool ↦
    mem_octantBoundaryHardy_iff.mp (Set.mem_iInter.mp hg σ)
  let N : ℕ := Nat.floor (1 / p) + 1
  have hNp : 1 < (N : ℝ) * p := by
    have hlt : 1 / p < (N : ℝ) := by
      dsimp [N]
      push_cast
      exact Nat.lt_floor_add_one (1 / p)
    calc
      (1 : ℝ) = (1 / p) * p := (one_div_mul_cancel hp0.ne').symm
      _ < (N : ℝ) * p := mul_lt_mul_of_pos_right hlt hp0
  have hN1p : 1 < ((N + 1 : ℕ) : ℝ) * p :=
    hNp.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hp0.le)
  let C_g : ℝ := (((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n
  have hCg_pos : 0 < C_g := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  let K : ℝ := 1 + 2 * C_g * (2 : ℝ) ^ n
  have hK_pos : 0 < K := by positivity
  let η : ℝ := (ε ^ p / (2 * K)) ^ (1 / p)
  have hη_pos : 0 < η :=
    Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hε p) (by positivity)) _
  have hη_pow : η ^ p = ε ^ p / (2 * K) := by
    dsimp [η]
    rw [← Real.rpow_mul (div_pos (Real.rpow_pos_of_pos hε p) (by positivity)).le,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h41 : ∀ σ : Fin n → Bool,
      ∃ R ∈ shiftedRationalClass n (fun j ↦ (Complex.octantSign (σ j) : ℂ) * Complex.I) N,
        ∃ hR : Complex.IsTubeHardy p (Complex.octantCone σ) R,
          ‖Complex.TubeHardy.mkOfIsTubeHardy R hR - f_oct σ‖ < η :=
    fun σ ↦ corollary_4_1 hNp σ (f_oct σ) η hη_pos
  choose R_σ hR_mem hR_hardy hR_dist using h41
  let F_σ : ∀ σ : Fin n → Bool, Complex.TubeHardy p (Complex.octantCone σ) :=
    fun σ ↦ Complex.TubeHardy.mkOfIsTubeHardy (R_σ σ) (hR_hardy σ)
  let g_σ : (Fin n → Bool) → Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)) :=
    fun σ ↦ Complex.TubeHardy.tubeBoundaryLp σ (F_σ σ)
  have hg_σ_dist : ∀ σ : Fin n → Bool, ‖g_σ σ - g‖ < η := fun σ ↦ by
    dsimp [g_σ, F_σ]
    rw [← hf_oct σ, ← map_sub, Complex.TubeHardy.norm_tubeBoundaryLp]
    exact hR_dist σ
  have hg_σ_ae : ∀ σ : Fin n → Bool,
      (g_σ σ : (Fin n → ℝ) → ℂ) =ᵐ[volume] fun x : Fin n → ℝ ↦ R_σ σ (fun j ↦ (x j : ℂ)) :=
    fun σ ↦ coeFn_tubeBoundaryLp_eq_of_continuousAt_ae σ (hR_hardy σ)
      (Eventually.of_forall fun x ↦ continuousAt_shiftedRational_real σ (hR_mem σ) x)
  let σ₁ : Fin n → Bool := fun _ ↦ true
  have hint_diff : ∀ σ : Fin n → Bool, Integrable (fun x : Fin n → ℝ ↦
      ‖R_σ σ (fun j ↦ (x j : ℂ)) - R_σ σ₁ (fun j ↦ (x j : ℂ))‖ ^ p) volume := by
    intro σ
    refine (integrable_lp_norm_rpow' hp0 (g_σ σ - g_σ σ₁)).congr ?_
    filter_upwards [Lp.coeFn_sub (g_σ σ) (g_σ σ₁), hg_σ_ae σ, hg_σ_ae σ₁] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hint_diff_eq : ∀ σ : Fin n → Bool,
      ∫ x : Fin n → ℝ, ‖R_σ σ (fun j ↦ (x j : ℂ)) - R_σ σ₁ (fun j ↦ (x j : ℂ))‖ ^ p =
        ‖g_σ σ - g_σ σ₁‖ ^ p := fun σ ↦ by
    rw [lp_norm_rpow_eq_integral' hp0 (g_σ σ - g_σ σ₁)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g_σ σ) (g_σ σ₁), hg_σ_ae σ, hg_σ_ae σ₁] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  obtain ⟨spec, hspec_le⟩ :=
    exists_realPoleRationalSpec_gluing hp0 hp1 hN1p R_σ hR_mem hint_diff
  let h : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)) :=
    (memLp_realPoleRationalSpec hp0 hp1 spec).toLp spec.evalReal
  refine ⟨h, ⟨spec, MemLp.coeFn_toLp _⟩, ?_⟩
  have hdiff_pow_eq : ‖g_σ σ₁ - h‖ ^ p =
      ∫ x : Fin n → ℝ, ‖spec.evalReal x - R_σ σ₁ (fun j ↦ (x j : ℂ))‖ ^ p := by
    rw [← Lp.norm_neg, neg_sub, lp_norm_rpow_eq_integral' hp0 (h - g_σ σ₁)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub h (g_σ σ₁),
      MemLp.coeFn_toLp (memLp_realPoleRationalSpec hp0 hp1 spec), hg_σ_ae σ₁]
      with x hsub hh h1
    rw [hsub, Pi.sub_apply, hh, h1]
  have hpair_lt : ∀ σ : Fin n → Bool, ‖g_σ σ - g_σ σ₁‖ ^ p < 2 * η ^ p := fun σ ↦ by
    have hsplit : g_σ σ - g_σ σ₁ = (g_σ σ - g) + (g - g_σ σ₁) := by abel
    have h1 : ‖g_σ σ - g‖ ^ p < η ^ p :=
      Real.rpow_lt_rpow (lp_norm_nonneg' _) (hg_σ_dist σ) hp0
    have h2 : ‖g - g_σ σ₁‖ ^ p < η ^ p := by
      rw [← Lp.norm_neg, neg_sub]
      exact Real.rpow_lt_rpow (lp_norm_nonneg' _) (hg_σ_dist σ₁) hp0
    calc
      ‖g_σ σ - g_σ σ₁‖ ^ p
          ≤ ‖g_σ σ - g‖ ^ p + ‖g - g_σ σ₁‖ ^ p := by
            conv_lhs => rw [hsplit]
            exact lp_norm_add_rpow_le' hp0 hp1 _ _
      _ < η ^ p + η ^ p := add_lt_add h1 h2
      _ = 2 * η ^ p := by ring
  have hsum_lt : (∑ σ : Fin n → Bool, ∫ x : Fin n → ℝ,
      ‖R_σ σ (fun j ↦ (x j : ℂ)) - R_σ σ₁ (fun j ↦ (x j : ℂ))‖ ^ p) <
      (2 : ℝ) ^ n * (2 * η ^ p) := by
    simp_rw [hint_diff_eq]
    have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
      simp [Fintype.card_bool]
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ hpair_lt σ
    simpa [Finset.sum_const, hcard, nsmul_eq_mul] using hlt
  have hsplit_gh : g - h = (g - g_σ σ₁) + (g_σ σ₁ - h) := by abel
  have hg1_lt : ‖g - g_σ σ₁‖ ^ p < η ^ p := by
    rw [← Lp.norm_neg, neg_sub]
    exact Real.rpow_lt_rpow (lp_norm_nonneg' _) (hg_σ_dist σ₁) hp0
  have hpow_lt : ‖g - h‖ ^ p < ε ^ p := by
    calc
      ‖g - h‖ ^ p ≤ ‖g - g_σ σ₁‖ ^ p + ‖g_σ σ₁ - h‖ ^ p := by
          conv_lhs => rw [hsplit_gh]
          exact lp_norm_add_rpow_le' hp0 hp1 _ _
      _ < η ^ p + C_g * ((2 : ℝ) ^ n * (2 * η ^ p)) := by
          refine add_lt_add_of_lt_of_le hg1_lt ?_
          rw [hdiff_pow_eq]
          exact hspec_le.trans (mul_le_mul_of_nonneg_left hsum_lt.le hCg_pos.le)
      _ = K * η ^ p := by dsimp [K]; ring
      _ = ε ^ p / 2 := by rw [hη_pow]; field_simp [hK_pos.ne']
      _ < ε ^ p := half_lt_self (Real.rpow_pos_of_pos hε p)
  calc
    ‖g - h‖ = (‖g - h‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (lp_norm_nonneg' _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ < (ε ^ p) ^ (1 / p) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (lp_norm_nonneg' _) p) hpow_lt (one_div_pos.mpr hp0)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- **Theorem 4.3** (Deng–Li–Qian): for $0 < p < 1$, the $L^p(\mathbb{R}^n)$ closure $X^p$ of
simple-real-pole rational functions equals
$\bigcap_{\sigma \in \{\pm 1\}^n} H^p_\sigma(\mathbb{R}^n)$
and is non-empty (indeed contains a nonzero function). -/
theorem theorem_4_3 (n : ℕ) {p : ℝ} [Fact (0 < p)] (hp1 : p < 1) :
    intersectionClosureSpace n p = (⋂ σ : Fin n → Bool, octantBoundaryHardy n p σ) ∧
      (intersectionClosureSpace n p).Nonempty ∧
      ∃ g ∈ intersectionClosureSpace n p, g ≠ 0 := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨g, hg_mem, hg_ne⟩ := exists_nonzero_mem_intersectionClosureSpace n hp0 hp1
  exact ⟨Set.Subset.antisymm (intersectionClosureSpace_subset_inter_octantBoundaryHardy hp1)
      (inter_octantBoundaryHardy_subset_intersectionClosureSpace hp1),
    ⟨g, hg_mem⟩, g, hg_mem, hg_ne⟩

/-- **Remark 3.1** (non-uniqueness of Hardy space decomposition): for $0 < p < 1$, the
intersection $\bigcap_{\sigma \in \{\pm 1\}^n} H^p_\sigma(\mathbb{R}^n)$ contains a nonzero
function, and for $n \ge 1$ every $f \in L^p(\mathbb{R}^n)$ admits at least two distinct
decompositions $f = \sum_\sigma g_{1,\sigma} = \sum_\sigma g_{2,\sigma}$ with
$g_{i,\sigma} \in H^p_\sigma(\mathbb{R}^n)$. -/
theorem remark_3_1_nonunique (n : ℕ) {p : ℝ} [Fact (0 < p)] (hp1 : p < 1) :
    (∃ h ∈ ⋂ σ : Fin n → Bool, octantBoundaryHardy n p σ, h ≠ 0) ∧
      (1 ≤ n → ∀ f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)),
        ∃ g₁ g₂ : (Fin n → Bool) → Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)),
          (∀ σ, g₁ σ ∈ octantBoundaryHardy n p σ) ∧
          (∀ σ, g₂ σ ∈ octantBoundaryHardy n p σ) ∧
          f = ∑ σ, g₁ σ ∧ f = ∑ σ, g₂ σ ∧ g₁ ≠ g₂) := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨hEq, _, h, hh_mem, hh_ne⟩ := theorem_4_3 n (p := p) hp1
  rw [hEq] at hh_mem
  refine ⟨⟨h, hh_mem, hh_ne⟩, fun hn f ↦ ?_⟩
  have hf_mem : f ∈ (Set.univ : Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)))) :=
    Set.mem_univ f
  rw [theorem_3_1_space_eq hp0 hp1] at hf_mem
  obtain ⟨g₁, hg₁_mem, hf_sum⟩ := hf_mem
  let σ₁ : Fin n → Bool := fun _ ↦ true
  let σ₂ : Fin n → Bool := fun _ ↦ false
  have hσ_ne : σ₁ ≠ σ₂ := fun heq ↦ by
    have h0 := congr_fun heq ⟨0, hn⟩
    simp [σ₁, σ₂] at h0
  let δ : (Fin n → Bool) → Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)) :=
    fun σ ↦ if σ = σ₁ then h else if σ = σ₂ then -h else 0
  let g₂ : (Fin n → Bool) → Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)) :=
    fun σ ↦ g₁ σ + δ σ
  have hh_σ : ∀ σ : Fin n → Bool, h ∈ octantBoundaryHardy n p σ := Set.mem_iInter.mp hh_mem
  refine ⟨g₁, g₂, hg₁_mem, fun σ ↦ ?_, hf_sum, ?_, fun heq ↦ hh_ne ?_⟩
  · dsimp [g₂, δ]
    split_ifs
    · exact add_mem_octantBoundaryHardy (hg₁_mem σ) (hh_σ σ)
    · rw [← neg_one_smul ℂ h]
      exact add_mem_octantBoundaryHardy (hg₁_mem σ) (smul_mem_octantBoundaryHardy (-1 : ℂ) (hh_σ σ))
    · simpa using hg₁_mem σ
  · have hδ_sum : ∑ σ : Fin n → Bool, δ σ = 0 := by
      have hsub1 : (Finset.univ : Finset (Fin n → Bool)).erase σ₁ =
          insert σ₂ (((Finset.univ : Finset (Fin n → Bool)).erase σ₁).erase σ₂) := by
        refine (Finset.insert_erase ?_).symm
        exact Finset.mem_erase.mpr ⟨hσ_ne.symm, Finset.mem_univ σ₂⟩
      rw [← Finset.add_sum_erase Finset.univ δ (Finset.mem_univ σ₁), hsub1,
        Finset.sum_insert (Finset.notMem_erase _ _)]
      have hrest : ∑ σ ∈ ((Finset.univ : Finset (Fin n → Bool)).erase σ₁).erase σ₂, δ σ = 0 :=
        Finset.sum_eq_zero fun σ hσ ↦ by
          have h2 : σ ≠ σ₂ := (Finset.mem_erase.mp hσ).1
          have h1 : σ ≠ σ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ).2).1
          simp [δ, h1, h2]
      simp [δ, hσ_ne.symm, hrest]
    rw [hf_sum]
    simp_rw [g₂, Finset.sum_add_distrib, hδ_sum, add_zero]
  · have h1 := congr_fun heq σ₁
    dsimp [g₂, δ] at h1
    simp only [↓reduceIte] at h1
    exact (add_eq_left.mp h1.symm)

end IntersectionCharacterization

section TheoremB

private lemma natDegree_finset_sum_le {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ k) :
    (∑ i ∈ s, f i).natDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (w : ℂ) :
    (∑ i ∈ s, f i).eval w = ∑ i ∈ s, (f i).eval w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma natDegree_mvPoly_finOne_le (P : MvPolynomial (Fin 1) ℂ) :
    (MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) P).natDegree ≤ mvDegInVar 0 P := by
  conv_lhs =>
    rw [P.as_sum, ← MvPolynomial.coe_eval₂Hom, map_sum]
    simp only [MvPolynomial.coe_eval₂Hom]
  refine natDegree_finset_sum_le P.support _ _ fun d hd ↦ ?_
  rw [MvPolynomial.eval₂_monomial,
    Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_one]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_X_pow_le (d 0)).trans
    (by rw [mvDegInVar_def]; exact MvPolynomial.monomial_le_degreeOf 0 hd)

private lemma eval_mvPoly_finOne (P : MvPolynomial (Fin 1) ℂ) (x : ℂ) :
    (MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) P).eval x =
      MvPolynomial.eval (fun _ ↦ x) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    simp [hp]

private lemma poly_div_prod_eq_sum_partial_fractions {m : ℕ} (P : ℂ[X]) (a : Fin m → ℂ)
    (ha : Function.Injective a) (hdeg : P.natDegree < m) :
    ∃ c : Fin m → ℂ, ∀ w : ℂ, (∀ j : Fin m, w ≠ a j) →
      P.eval w / ∏ j : Fin m, (w - a j) = ∑ j : Fin m, c j / (w - a j) := by
  let L : Fin m → ℂ[X] := fun j ↦
    ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (a k))
  have hL_eval : ∀ (j : Fin m) (w : ℂ),
      (L j).eval w = ∏ k ∈ Finset.univ.erase j, (w - a k) := fun j w ↦ by
    simp [L, Polynomial.eval_prod]
  have hL_ne : ∀ j : Fin m, (L j).eval (a j) ≠ 0 := fun j ↦ by
    rw [hL_eval]
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr ?_
    exact ha.ne (Finset.ne_of_mem_erase hk).symm
  let c : Fin m → ℂ := fun j ↦ P.eval (a j) / (L j).eval (a j)
  let R : ℂ[X] := P - ∑ j : Fin m, Polynomial.C (c j) * L j
  have hR_roots : ∀ j₀ : Fin m, R.eval (a j₀) = 0 := fun j₀ ↦ by
    have hsum : (∑ j : Fin m, Polynomial.C (c j) * L j).eval (a j₀) = P.eval (a j₀) := by
      rw [eval_finset_sum_poly, Finset.sum_eq_single j₀]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, div_mul_cancel₀ _ (hL_ne j₀)]
      · intro j _ hj
        have hzero : (L j).eval (a j₀) = 0 := by
          rw [hL_eval]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)
            (sub_self _)
        simp [hzero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    simp [R, hsum]
  have hR_deg : R.natDegree < m := by
    have hL_deg : ∀ j : Fin m, (Polynomial.C (c j) * L j).natDegree ≤ m - 1 := fun j ↦ by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le (Finset.univ.erase j)
        (fun k ↦ Polynomial.X - Polynomial.C (a k))).trans ?_
      have h1 : (∑ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (a k)).natDegree) ≤
          ∑ _k ∈ Finset.univ.erase j, 1 :=
        Finset.sum_le_sum fun k _ ↦ (Polynomial.natDegree_X_sub_C (a k)).le
      refine h1.trans_eq ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
        smul_eq_mul, mul_one]
    have hsum_deg : (∑ j : Fin m, Polynomial.C (c j) * L j).natDegree ≤ m - 1 :=
      natDegree_finset_sum_le Finset.univ _ _ fun j _ ↦ hL_deg j
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hdeg (Nat.lt_of_le_of_lt hsum_deg
      (Nat.sub_lt (Nat.zero_lt_of_lt hdeg) zero_lt_one)))
  have hR_zero : R = 0 := by
    by_contra hR
    let S : Finset ℂ := Finset.univ.image a
    have hS_sub : S ⊆ R.roots.toFinset := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr (hR_roots j))
    have hcard : m ≤ R.natDegree := by
      calc
        m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
        _ = S.card := (Finset.card_image_of_injective Finset.univ ha).symm
        _ ≤ R.roots.toFinset.card := Finset.card_le_card hS_sub
        _ ≤ R.roots.card := Multiset.toFinset_card_le _
        _ ≤ R.natDegree := Polynomial.card_roots' R
    omega
  have hP_eq : P = ∑ j : Fin m, Polynomial.C (c j) * L j := sub_eq_zero.mp hR_zero
  refine ⟨c, fun w hw ↦ ?_⟩
  rw [hP_eq, eval_finset_sum_poly, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hLw_ne : (L j).eval w ≠ 0 := by
    rw [hL_eval]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hw k)
  have hden_split : ∏ k : Fin m, (w - a k) = (w - a j) * (L j).eval w := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ w - a k) (Finset.mem_univ j), hL_eval]
  rw [Polynomial.eval_mul, Polynomial.eval_C, hden_split]
  field_simp [sub_ne_zero.mpr (hw j), hLw_ne]

private lemma measureZero_finOne_eq (a : ℝ) :
    (volume : Measure (Fin 1 → ℝ)) {x : Fin 1 → ℝ | x 0 = a} = 0 := by
  have hmp1 : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hpre : {x : Fin 1 → ℝ | x 0 = a} = (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' {a} := rfl
  rw [hpre, hmp1.measure_preimage (MeasurableSet.singleton a).nullMeasurableSet,
    (Set.finite_singleton a).measure_zero volume]

/-- **Theorem B** (Aleksandrov; Section 4): for $0 < p < 1$, the $L^p(\mathbb{R})$ quasi-norm
closure of functions $f \in L^p(\mathbb{R})$ of the form
$f(x) = \sum_{j=1}^N \frac{c_j}{x - a_j}$ ($a_j \in \mathbb{R}$, $c_j \in \mathbb{C}$) equals
$H^p_+(\mathbb{R}) \cap H^p_-(\mathbb{R})$. -/
theorem theorem_B {p : ℝ} [Fact (0 < p)] (hp1 : p < 1) :
    Complex.TubeHardy.lpClosure
        {g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin 1 → ℝ)) |
          ∃ (N : ℕ) (a : Fin N → ℝ) (c : Fin N → ℂ),
            (g : (Fin 1 → ℝ) → ℂ) =ᵐ[volume]
              fun x ↦ ∑ j : Fin N, c j / ((x 0 : ℂ) - (a j : ℂ))} =
      octantBoundaryHardy 1 p (fun _ ↦ true) ∩ octantBoundaryHardy 1 p (fun _ ↦ false) := by
  have hp0 : 0 < p := Fact.out
  let S : Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin 1 → ℝ))) :=
    {g | ∃ (N : ℕ) (a : Fin N → ℝ) (c : Fin N → ℂ),
      (g : (Fin 1 → ℝ) → ℂ) =ᵐ[volume]
        fun x ↦ ∑ j : Fin N, c j / ((x 0 : ℂ) - (a j : ℂ))}
  refine Set.Subset.antisymm ?_ ?_
  · have hS_sub : S ⊆
        octantBoundaryHardy 1 p (fun _ ↦ true) ∩ octantBoundaryHardy 1 p (fun _ ↦ false) := by
      rintro g ⟨N, a, c, hg_ae⟩
      let Q : ℂ[X] := ∏ j : Fin N, (Polynomial.X - Polynomial.C (a j : ℂ))
      let P : ℂ[X] := ∑ j : Fin N, Polynomial.C (c j) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (a k : ℂ))
      have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
      have hQ_eval : ∀ w : ℂ, Q.eval w = ∏ j : Fin N, (w - (a j : ℂ)) := fun w ↦ by
        simp [Q, Polynomial.eval_prod]
      have hPQ_eq : ∀ w : ℂ, (∀ j : Fin N, w ≠ (a j : ℂ)) →
          P.eval w / Q.eval w = ∑ j : Fin N, c j / (w - (a j : ℂ)) := fun w hw ↦ by
        rw [eval_finset_sum_poly, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        let Mj : ℂ := ∏ k ∈ Finset.univ.erase j, (w - (a k : ℂ))
        have hMj_ne : Mj ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hw k)
        have hP_term : (Polynomial.C (c j) *
            ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (a k : ℂ))).eval w =
            c j * Mj := by
          simp [Mj, Polynomial.eval_prod]
        have hQ_split : Q.eval w = (w - (a j : ℂ)) * Mj := by
          rw [hQ_eval, ← Finset.mul_prod_erase Finset.univ (fun k ↦ w - (a k : ℂ))
            (Finset.mem_univ j)]
        rw [hP_term, hQ_split]
        field_simp [sub_ne_zero.mpr (hw j), hMj_ne]
      have hmem_b : ∀ b : Bool, g ∈ octantBoundaryHardy 1 p (fun _ ↦ b) := fun b ↦ by
        have hQ_ne_half : ∀ z : ℂ, 0 < Complex.octantSign b * z.im → Q.eval z ≠ 0 :=
            fun z hz h0 ↦ by
          rw [hQ_eval] at h0
          obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp h0
          have hz_eq : z = (a j : ℂ) := sub_eq_zero.mp hj
          rw [hz_eq, Complex.ofReal_im, mul_zero] at hz
          exact lt_irrefl 0 hz
        have hhol : DifferentiableOn ℂ (fun z : ℂ ↦ P.eval z / Q.eval z)
            {z : ℂ | 0 < Complex.octantSign b * z.im} :=
          (P.differentiable.differentiableOn).div (Q.differentiable.differentiableOn) hQ_ne_half
        have havoid_1D : ∀ᵐ t : ℝ ∂volume, ∀ j : Fin N, (t : ℂ) ≠ (a j : ℂ) := by
          rw [ae_all_iff]
          intro j
          refine ae_iff.mpr ?_
          have hset : {t : ℝ | ¬ ((t : ℂ) ≠ (a j : ℂ))} = {a j} := by
            ext t; simp only [Set.mem_ofPred_eq, not_not, ne_eq, Complex.ofReal_inj,
              Set.mem_singleton_iff]
          rw [hset]
          exact (Set.finite_singleton (a j)).measure_zero volume
        have hint_1D : Integrable (fun t : ℝ ↦ ‖P.eval (t : ℂ) / Q.eval (t : ℂ)‖ ^ p) volume := by
          have hmp1 : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) volume volume :=
            volume_preserving_funUnique (Fin 1) ℝ
          have hint_lp := integrable_lp_norm_rpow' hp0 g
          have hcomp : Integrable (fun t : ℝ ↦
              ‖(g : (Fin 1 → ℝ) → ℂ) (fun _ ↦ t)‖ ^ p) volume := by
            have h1 := (hmp1.symm.integrable_comp_emb
              (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mpr hint_lp
            exact h1
          have hg_1D : ∀ᵐ t : ℝ ∂volume,
              (g : (Fin 1 → ℝ) → ℂ) (fun _ ↦ t) =
                ∑ j : Fin N, c j / ((t : ℂ) - (a j : ℂ)) := by
            have hmem : ∀ᵐ x : Fin 1 → ℝ ∂volume,
                (g : (Fin 1 → ℝ) → ℂ) x = ∑ j : Fin N, c j / ((x 0 : ℂ) - (a j : ℂ)) := hg_ae
            have h0 : volume {x : Fin 1 → ℝ |
                (g : (Fin 1 → ℝ) → ℂ) x ≠ ∑ j : Fin N, c j / ((x 0 : ℂ) - (a j : ℂ))} = 0 :=
              ae_iff.mp hmem
            refine ae_iff.mpr ?_
            have himg : {t : ℝ | (g : (Fin 1 → ℝ) → ℂ) (fun _ ↦ t) ≠
                ∑ j : Fin N, c j / ((t : ℂ) - (a j : ℂ))} =
                ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm) ⁻¹' {x : Fin 1 → ℝ |
                  (g : (Fin 1 → ℝ) → ℂ) x ≠ ∑ j : Fin N, c j / ((x 0 : ℂ) - (a j : ℂ))} := rfl
            have hmeas : MeasurableSet {x : Fin 1 → ℝ |
                (g : (Fin 1 → ℝ) → ℂ) x ≠ ∑ j : Fin N, c j / ((x 0 : ℂ) - (a j : ℂ))} :=
              (measurableSet_eq_fun (Lp.stronglyMeasurable g).measurable
                (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.div
                  ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply 0)).sub
                    measurable_const))).compl
            rw [himg, (volume_preserving_funUnique (Fin 1) ℝ).symm.measure_preimage
              hmeas.nullMeasurableSet]
            exact h0
          refine hcomp.congr ?_
          filter_upwards [hg_1D, havoid_1D] with t hgt hta
          rw [hPQ_eq (t : ℂ) hta, hgt]
        have hth := lemma_3_1_1 hp0 hp1 b P Q hQ_ne hhol hint_1D
        let F := Complex.TubeHardy.mkOfIsTubeHardy _ hth
        have hcont_ae : ∀ᵐ x : Fin 1 → ℝ ∂volume,
            ContinuousAt (fun z : Fin 1 → ℂ ↦ P.eval (z 0) / Q.eval (z 0)) (fun k ↦ (x k : ℂ)) := by
          have hav : ∀ j : Fin N, ∀ᵐ x : Fin 1 → ℝ ∂volume, x 0 ≠ a j := fun j ↦
            compl_mem_ae_iff.mpr (measureZero_finOne_eq (a j))
          filter_upwards [ae_all_iff.mpr hav] with x hx
          have hQx : Q.eval (x 0 : ℂ) ≠ 0 := by
            rw [hQ_eval]
            exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
              sub_ne_zero.mpr (Complex.ofReal_injective.ne (hx j))
          exact ((P.continuous.comp (continuous_apply 0)).continuousAt).div
            ((Q.continuous.comp (continuous_apply 0)).continuousAt) hQx
        have havoid_fin : ∀ᵐ x : Fin 1 → ℝ ∂volume, ∀ j : Fin N, (x 0 : ℂ) ≠ (a j : ℂ) := by
          rw [ae_all_iff]
          intro j
          filter_upwards [compl_mem_ae_iff.mpr (measureZero_finOne_eq (a j))] with x hx
          exact Complex.ofReal_injective.ne hx
        refine ⟨F, Lp.ext ?_⟩
        filter_upwards [coeFn_tubeBoundaryLp_eq_of_continuousAt_ae (fun _ ↦ b) hth hcont_ae,
          havoid_fin, hg_ae] with x h1 h2 h3
        rw [h1]
        rw [hPQ_eq (x 0 : ℂ) h2, h3]
      exact ⟨hmem_b true, hmem_b false⟩
    intro g hg
    have hcl : ∀ b : Bool, g ∈ octantBoundaryHardy 1 p (fun _ ↦ b) := fun b ↦ by
      refine isClosed_octantBoundaryHardy (fun _ ↦ b) ?_
      rw [Complex.TubeHardy.mem_lpClosure_iff] at hg ⊢
      intro ε hε
      obtain ⟨h, hh_mem, hh_dist⟩ := hg ε hε
      rcases b with _ | _
      · exact ⟨h, (hS_sub hh_mem).2, hh_dist⟩
      · exact ⟨h, (hS_sub hh_mem).1, hh_dist⟩
    exact ⟨hcl true, hcl false⟩
  · have hreal_sub : realPoleRationalSet 1 p ⊆ S := by
      rintro g ⟨spec, hg_ae⟩
      let P₁ : ℂ[X] := MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) spec.P
      have hdeg_le : P₁.natDegree ≤ mvDegInVar 0 spec.P := natDegree_mvPoly_finOne_le spec.P
      have hexp : 1 < ((spec.m - mvDegInVar 0 spec.P : ℕ) : ℝ) * p := spec.exponent_gt_one 0
      have hgt1 : 1 < spec.m - mvDegInVar 0 spec.P := by
        by_contra hle
        push Not at hle
        have h1 : ((spec.m - mvDegInVar 0 spec.P : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hle
        nlinarith [hp0, hp1]
      have hdeg_lt : P₁.natDegree < spec.m := by
        have hbound := spec.deg_bound 0
        omega
      let aℂ : Fin spec.m → ℂ := fun j ↦ (spec.poles 0 j : ℂ)
      have ha_inj : Function.Injective aℂ :=
        fun j₁ j₂ h ↦ spec.poles_inj 0 (Complex.ofReal_injective h)
      obtain ⟨c, hc⟩ := poly_div_prod_eq_sum_partial_fractions P₁ aℂ ha_inj hdeg_lt
      refine ⟨spec.m, spec.poles 0, c, ?_⟩
      have havoid : ∀ᵐ x : Fin 1 → ℝ ∂volume, ∀ j : Fin spec.m, (x 0 : ℂ) ≠ aℂ j := by
        rw [ae_all_iff]
        intro j
        filter_upwards [compl_mem_ae_iff.mpr (measureZero_finOne_eq (spec.poles 0 j))] with x hx
        exact Complex.ofReal_injective.ne hx
      filter_upwards [hg_ae, havoid] with x hx_eval hx_av
      rw [hx_eval, RealPoleRationalSpec.evalReal_def, Fin.prod_univ_one]
      have hnum : MvPolynomial.eval (fun k ↦ (x k : ℂ)) spec.P = P₁.eval (x 0 : ℂ) := by
        rw [eval_mvPoly_finOne]
        exact congrArg (fun f : Fin 1 → ℂ ↦ MvPolynomial.eval f spec.P)
          (funext fun k ↦ by fin_cases k; rfl)
      rw [hnum, hc (x 0 : ℂ) hx_av]
    intro g hg
    have hg_inter : g ∈ ⋂ σ : Fin 1 → Bool, octantBoundaryHardy 1 p σ := by
      rw [Set.mem_iInter]
      intro σ
      have hσ : σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false) := by
        cases h0 : σ 0
        · right; ext i; fin_cases i; exact h0
        · left; ext i; fin_cases i; exact h0
      rcases hσ with rfl | rfl
      · exact hg.1
      · exact hg.2
    have hg_xp : g ∈ Complex.TubeHardy.lpClosure (realPoleRationalSet 1 p) := by
      change g ∈ intersectionClosureSpace 1 p
      rw [(theorem_4_3 1 (p := p) hp1).1]
      exact hg_inter
    rw [Complex.TubeHardy.mem_lpClosure_iff] at hg_xp
    rw [Complex.TubeHardy.mem_lpClosure_iff]
    intro ε hε
    obtain ⟨h, hh_mem, hh_dist⟩ := hg_xp ε hε
    exact ⟨h, hreal_sub hh_mem, hh_dist⟩

end TheoremB

end Papers.arxiv_1711_04918
