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

public import Papers.arxiv_1711_04918.RationalApproximation
public import Papers.arxiv_1711_04918.RationalTubeHardy

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tube Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ (Lemmas 3.4–3.5, Theorems 3.1 & A)

This module formalizes the remaining interior bounds and main Hardy-space decomposition theorems
from Section 1 and Section 3 of Guan-Tie Deng, Hai-Chou Li, and Tao Qian, *"Hardy Space
Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational Approximation"*
(`arXiv:1711.04918v1`):

1. `lemma_3_4`: Stein–Weiss interior bound on a sub-tube $T_{B_0}$ separated by Euclidean
   distance $\varepsilon > 0$ from $B^c$.
2. `lemma_3_5`: sharp shifted first-octant bound
   $\|f(z + i\delta)\| \le (2/\pi)^{n/p} \|f\|_{H^p} (\delta_1 \cdots \delta_n)^{-1/p}$.
3. `theorem_3_1` and `theorem_3_1_space_eq`: the $2^n$-octant Hardy space decomposition of
   $L^p(\mathbb{R}^n)$ for $0 < p < 1$, including rational atoms $R_{k\sigma} \in
   H^p(T_{\Gamma_\sigma})$, norm-power summability, $L^p$ and $H^p$ convergence, uniform
   convergence on shifted tubes, boundary limit representation $L^p(\mathbb{R}^n) = \sum_\sigma
   H^p_\sigma(\mathbb{R}^n)$, and two-sided quasi-norm equivalence.
4. `theorem_A`: the one-dimensional specialization ($n = 1$) decomposing $L^p(\mathbb{R})$ into
   $H^p_+(\mathbb{R}) + H^p_-(\mathbb{R})$.

All declarations are isolated inside `namespace Papers.arxiv_1711_04918`.
-/

public section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1711_04918

section InteriorBounds

/-- **Lemma 3.4** (Stein–Weiss interior bound): if $B \subseteq \mathbb{R}^n$ is open,
$B_0 \subseteq B$, and $\varepsilon > 0$ is a Euclidean separation lower bound between $B_0$ and
$B^c$, then there exists $C > 0$ (independent of $f$ and $z$) such that
$\|f(z)\| \le C \|f\|_{H^p(T_B)}$ for all $f \in H^p(T_B)$ and $z \in T_{B_0}$. -/
theorem lemma_3_4 {n : ℕ} {p : ℝ} [Fact (0 < p)]
    {B B₀ : Set (Fin n → ℝ)} (hB : IsOpen B) (hB₀ : B₀ ⊆ B)
    {ε : ℝ} (hε : 0 < ε)
    (hdist : ∀ y₁ ∈ B₀, ∀ y₂ ∈ Bᶜ, ε ≤ Real.sqrt (∑ i : Fin n, (y₁ i - y₂ i) ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Complex.TubeHardy p B) (z : Fin n → ℂ),
      z ∈ Complex.imagTubeDomain B₀ → ‖f z‖ ≤ C * ‖f‖ := by
  have hp : 0 < p := Fact.out
  let δ : ℝ := ε / Real.sqrt (max (n : ℝ) 1)
  have hm_ge : (1 : ℝ) ≤ max (n : ℝ) 1 := le_max_right _ _
  have hsqrt_pos : 0 < Real.sqrt (max (n : ℝ) 1) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hm_ge)
  have hδ : 0 < δ := div_pos hε hsqrt_pos
  refine ⟨(2 / (Real.pi * δ)) ^ ((n : ℝ) / p), by positivity, fun f z hz ↦ ?_⟩
  have hy₁ : (fun i : Fin n ↦ (z i).im) ∈ B₀ := Complex.mem_imagTubeDomain_iff.mp hz
  refine Complex.TubeHardy.norm_apply_le_of_ball_subset f hδ fun y₂ hy₂ ↦ ?_
  by_contra hy₂c
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle := hdist (fun i ↦ (z i).im) hy₁ y₂ hy₂c
    simp at hle
    linarith
  · have hsum_lt : ∑ i : Fin n, ((z i).im - y₂ i) ^ 2 < ε ^ 2 := by
      have hcoord : ∀ i : Fin n, ((z i).im - y₂ i) ^ 2 ≤ dist (fun j ↦ (z j).im) y₂ ^ 2 :=
        fun i ↦ by
          rw [sq_le_sq, abs_of_nonneg dist_nonneg, dist_eq_norm]
          simpa [Real.norm_eq_abs] using norm_le_pi_norm ((fun j ↦ (z j).im) - y₂) i
      have hdist_lt : dist (fun j ↦ (z j).im) y₂ < δ := by
        simpa [Metric.mem_ball, dist_comm] using hy₂
      have hsq_lt : dist (fun j ↦ (z j).im) y₂ ^ 2 < δ ^ 2 :=
        sq_lt_sq' (by linarith [dist_nonneg (x := fun j ↦ (z j).im) (y := y₂)]) hdist_lt
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmax : max (n : ℝ) 1 = (n : ℝ) := max_eq_left hn1
      calc
        ∑ i : Fin n, ((z i).im - y₂ i) ^ 2
            ≤ ∑ _i : Fin n, dist (fun j ↦ (z j).im) y₂ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (n : ℝ) * dist (fun j ↦ (z j).im) y₂ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < (n : ℝ) * δ ^ 2 := mul_lt_mul_of_pos_left hsq_lt (by positivity)
        _ = ε ^ 2 := by
              dsimp [δ]
              rw [div_pow, Real.sq_sqrt (by positivity), hmax]
              field_simp [hn.ne']
    have hsqrt_lt : Real.sqrt (∑ i : Fin n, ((z i).im - y₂ i) ^ 2) < ε := by
      rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt
    exact not_lt_of_ge (hdist (fun i ↦ (z i).im) hy₁ y₂ hy₂c) hsqrt_lt

/-- **Lemma 3.5** (Deng–Li–Qian): for $f \in H^p(T_{\Gamma_{\sigma_1}})$, $\delta \in
\Gamma_{\sigma_1}$, and $z \in T_{\Gamma_{\sigma_1}}$,
$\|f(z + i\delta)\| \le (2/\pi)^{n/p} \|f\|_{H^p} (\delta_1 \cdots \delta_n)^{-1/p}$. -/
theorem lemma_3_5 {n : ℕ} {p : ℝ} [Fact (0 < p)]
    (f : Complex.TubeHardy p (Complex.firstOctant n))
    {δ : Fin n → ℝ} (hδ : δ ∈ Complex.firstOctant n)
    {z : Fin n → ℂ} (hz : z ∈ Complex.imagTubeDomain (Complex.firstOctant n)) :
    ‖f (z + fun i ↦ (δ i : ℂ) * Complex.I)‖ ≤
      (2 / Real.pi) ^ ((n : ℝ) / p) * ‖f‖ * (∏ i : Fin n, δ i) ^ (-(1 / p)) :=
  Complex.TubeHardy.norm_shift_le_firstOctant f hδ hz

end InteriorBounds

section MainDecomposition

private lemma lp_norm_nonneg {n : ℕ} {p : ℝ}
    (u : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) : 0 ≤ ‖u‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_nonneg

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
  have hu := integrable_lp_norm_rpow hp0 u
  have hv := integrable_lp_norm_rpow hp0 v
  rw [lp_norm_rpow_eq_integral hp0, lp_norm_rpow_eq_integral hp0, lp_norm_rpow_eq_integral hp0,
    ← integral_add hu hv]
  refine integral_mono_ae (integrable_lp_norm_rpow hp0 (u + v)) (hu.add hv) ?_
  filter_upwards [Lp.coeFn_add u v] with x hx
  rw [hx, Pi.add_apply]
  exact (Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_add_le _ _) hp0.le).trans
    (Real.rpow_add_le_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _) hp0.le hp1.le)

private lemma lp_norm_sum_rpow_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :
    ‖∑ i ∈ s, g i‖ ^ p ≤ ∑ i ∈ s, ‖g i‖ ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lp_norm_add_rpow_le hp0 hp1 _ _).trans (add_le_add le_rfl ih)

private lemma coeFn_finset_sum_lp {n : ℕ} {p : ℝ}
    {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :
    (↑(∑ i ∈ s, g i) : (Fin n → ℝ) → ℂ) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, (g i : (Fin n → ℝ) → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))] with x hx
    exact hx
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs]

private lemma tubeHardy_norm_sum_rpow_le {n : ℕ} {p : ℝ} [Fact (0 < p)] (hp1 : p ≤ 1)
    {B : Set (Fin n → ℝ)} {ι : Type*} (s : Finset ι) (g : ι → Complex.TubeHardy p B) :
    ‖∑ i ∈ s, g i‖ ^ p ≤ ∑ i ∈ s, ‖g i‖ ^ p := by
  classical
  have hp0 : 0 < p := Fact.out
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Complex.TubeHardy.norm_add_rpow_le hp1 _ _).trans (add_le_add le_rfl ih)

private lemma tubeHardy_finset_sum_apply {n : ℕ} {p : ℝ} [Fact (0 < p)]
    {B : Set (Fin n → ℝ)} {ι : Type*} (s : Finset ι) (g : ι → Complex.TubeHardy p B)
    (z : Fin n → ℂ) :
    (∑ i ∈ s, g i) z = ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Complex.TubeHardy.add_apply, ih, Finset.sum_insert ha]

private lemma mvPoly_finOne_to_poly (P : MvPolynomial (Fin 1) ℂ) (z : Fin 1 → ℂ) :
    (MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) P).eval (z 0) =
      MvPolynomial.eval z P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    simp [hp]

private lemma tendsto_finset_sum' {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {l : Filter α} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma summable_norm_of_rpow_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {u : ℕ → ℝ} (hu_nn : ∀ k : ℕ, 0 ≤ u k) (hu_summ : Summable (fun k : ℕ ↦ u k ^ p)) :
    Summable u := by
  have htend : Tendsto (fun k : ℕ ↦ u k ^ p) atTop (𝓝 0) := hu_summ.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds zero_lt_one))
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun k ↦ hu_nn (k + N))
    (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hu_summ))
  have hle1 : u (k + N) ^ p ≤ 1 := hN (k + N) (Nat.le_add_left N k)
  have hu1 : u (k + N) ≤ 1 := by
    calc
      u (k + N) = (u (k + N) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (hu_nn _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (1 : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hu_nn _) p) hle1 (one_div_nonneg.mpr hp0.le)
      _ = 1 := Real.one_rpow _
  rcases eq_or_lt_of_le (hu_nn (k + N)) with h0 | hpos
  · rw [← h0, Real.zero_rpow hp0.ne']
  · calc
      u (k + N) = u (k + N) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ u (k + N) ^ p := Real.rpow_le_rpow_of_exponent_ge hpos hu1 hp1.le

/-- **Theorem 3.1** (Deng–Li–Qian): for $0 < p < 1$, there exists a constant $A > 0$ depending
only on $(n, p)$ such that every $f \in L^p(\mathbb{R}^n)$ decomposes into $2^n$ octant Hardy
functions $f_\sigma \in H^p(T_{\Gamma_\sigma})$ approximated by rational atoms
$R_{k\sigma} \in H^p(T_{\Gamma_\sigma})$ satisfying parts (i)–(v), pointwise and shifted-tube
uniform convergence, and boundary limit representation $f = \sum_\sigma f_\sigma$ in
$L^p(\mathbb{R}^n)$ and a.e. -/
theorem theorem_3_1 {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) [Fact (0 < p)] :
    ∃ A : ℝ, 0 < A ∧ ∀ f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)),
      ∃ (R_rat : ℕ → (Fin n → Bool) → (Fin n → ℂ) → ℂ)
        (R_oct : ℕ → ∀ σ : Fin n → Bool, Complex.TubeHardy p (Complex.octantCone σ))
        (f_oct : ∀ σ : Fin n → Bool, Complex.TubeHardy p (Complex.octantCone σ)),
        (∀ k σ, ∃ (P : MvPolynomial (Fin n) ℂ) (Q : Fin n → ℂ[X]),
          (∀ j, Q j ≠ 0) ∧
          (∀ z, R_rat k σ z = MvPolynomial.eval z P / ∏ j, (Q j).eval (z j)) ∧
          (∀ z ∈ Complex.imagTubeDomain (Complex.octantCone σ), R_oct k σ z = R_rat k σ z)) ∧
        Summable (fun k ↦ ∑ σ : Fin n → Bool, ‖R_oct k σ‖ ^ p) ∧
        (∑' k, ∑ σ : Fin n → Bool, ‖R_oct k σ‖ ^ p ≤ A * ‖f‖ ^ p) ∧
        Tendsto (fun m ↦ ‖f - ∑ k ∈ Finset.range m, ∑ σ : Fin n → Bool,
          Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ)‖) atTop (𝓝 0) ∧
        (∀ σ, Tendsto (fun m ↦ ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖) atTop (𝓝 0)) ∧
        (∀ σ, ∀ z ∈ Complex.imagTubeDomain (Complex.octantCone σ),
          HasSum (fun k ↦ R_oct k σ z) (f_oct σ z)) ∧
        (∀ σ δ, δ ∈ Complex.octantCone σ → TendstoUniformlyOn
          (fun m z ↦ ∑ k ∈ Finset.range m, R_oct k σ (z + fun i ↦ (δ i : ℂ) * Complex.I))
          (fun z ↦ f_oct σ (z + fun i ↦ (δ i : ℂ) * Complex.I))
          atTop (Complex.imagTubeDomain (Complex.octantCone σ))) ∧
        (f = ∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryLp σ (f_oct σ)) ∧
        (∀ᵐ x : Fin n → ℝ ∂volume, (f : (Fin n → ℝ) → ℂ) x =
          ∑ σ, Complex.TubeHardy.tubeBoundaryValue σ (f_oct σ) x) ∧
        ‖f‖ ^ p ≤ ∑ σ : Fin n → Bool, ‖f_oct σ‖ ^ p ∧
        ∑ σ : Fin n → Bool, ‖f_oct σ‖ ^ p ≤ A * ‖f‖ ^ p := by
  refine ⟨2 * decompConstC n p, mul_pos two_pos (decompConstC_pos n hp1), fun f ↦ ?_⟩
  obtain ⟨R_seq, R_lp, hR_class, hR_ae, hR_summ, hR_tsum, hR_tend⟩ :=
    lemma_3_2 hp0 hp1 f zero_lt_one
  have hint_k : ∀ k : ℕ,
      Integrable (fun x : Fin n → ℝ ↦ ‖R_seq k (fun j ↦ (x j : ℂ))‖ ^ p) volume := fun k ↦
    (integrable_lp_norm_rpow hp0 (R_lp k)).congr
      ((hR_ae k).mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_eq : ∀ k : ℕ,
      ∫ x : Fin n → ℝ, ‖R_seq k (fun j ↦ (x j : ℂ))‖ ^ p = ‖R_lp k‖ ^ p := fun k ↦ by
    rw [lp_norm_rpow_eq_integral hp0]
    exact integral_congr_ae ((hR_ae k).mono fun x hx ↦ by dsimp only; rw [hx])
  have h33 : ∀ k : ℕ,
      ∃ (R_k : (Fin n → Bool) → (Fin n → ℂ) → ℂ)
        (F_k : ∀ σ : Fin n → Bool, Complex.TubeHardy p (Complex.octantCone σ)),
        (∀ σ : Fin n → Bool, ∃ (P_σ : MvPolynomial (Fin n) ℂ) (Q_σ : Fin n → ℂ[X]),
          (∀ j : Fin n, Q_σ j ≠ 0) ∧
          (∀ z : Fin n → ℂ,
            R_k σ z = MvPolynomial.eval z P_σ / ∏ j : Fin n, (Q_σ j).eval (z j)) ∧
          (∀ z ∈ Complex.imagTubeDomain (Complex.octantCone σ), F_k σ z = R_k σ z)) ∧
        (∀ᵐ x : Fin n → ℝ ∂volume,
          ∑ σ : Fin n → Bool, R_k σ (fun j ↦ (x j : ℂ)) = R_seq k (fun j ↦ (x j : ℂ))) ∧
        (∀ᵐ x : Fin n → ℝ ∂volume,
          ∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryValue σ (F_k σ) x =
            R_seq k (fun j ↦ (x j : ℂ))) ∧
        (∑ σ : Fin n → Bool, ‖F_k σ‖ ^ p ≤
          decompConstC n p * ∫ x : Fin n → ℝ, ‖R_seq k (fun j ↦ (x j : ℂ))‖ ^ p) :=
    fun k ↦ lemma_3_3 hp0 hp1 (hR_class k) (hint_k k)
  choose R_rat R_oct hRat _ hSum_bv_ae hSum_norm_le using h33
  have hterm_le : ∀ k : ℕ,
      ∑ σ : Fin n → Bool, ‖R_oct k σ‖ ^ p ≤ decompConstC n p * ‖R_lp k‖ ^ p := fun k ↦ by
    rw [← hint_eq k]; exact hSum_norm_le k
  have hSumm_tot : Summable (fun k : ℕ ↦ ∑ σ : Fin n → Bool, ‖R_oct k σ‖ ^ p) :=
    Summable.of_nonneg_of_le
      (fun k ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Complex.TubeHardy.norm_nonneg _) p)
      hterm_le (hR_summ.mul_left _)
  have hTsum_le : ∑' k : ℕ, ∑ σ : Fin n → Bool, ‖R_oct k σ‖ ^ p ≤
      2 * decompConstC n p * ‖f‖ ^ p := by
    calc
      ∑' k : ℕ, ∑ σ : Fin n → Bool, ‖R_oct k σ‖ ^ p
          ≤ ∑' k : ℕ, decompConstC n p * ‖R_lp k‖ ^ p :=
            hSumm_tot.tsum_le_tsum hterm_le (hR_summ.mul_left _)
      _ = decompConstC n p * ∑' k : ℕ, ‖R_lp k‖ ^ p := tsum_mul_left
      _ ≤ decompConstC n p * ((1 + 1) * ‖f‖ ^ p) :=
            mul_le_mul_of_nonneg_left hR_tsum (decompConstC_pos n hp1).le
      _ = 2 * decompConstC n p * ‖f‖ ^ p := by ring
  have hSum_lp : ∀ k : ℕ,
      ∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ) = R_lp k := fun k ↦ by
    refine Lp.ext ?_
    refine (coeFn_finset_sum_lp Finset.univ _).trans ?_
    have hbv : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ σ : Fin n → Bool,
        (Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ) : (Fin n → ℝ) → ℂ) x =
          Complex.TubeHardy.tubeBoundaryValue σ (R_oct k σ) x :=
      ae_all_iff.mpr fun σ ↦ Complex.TubeHardy.coeFn_tubeBoundaryLp σ (R_oct k σ)
    filter_upwards [hbv, hSum_bv_ae k, hR_ae k] with x hx_bv hx_sum hx_R
    calc
      ∑ σ : Fin n → Bool, (Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ) : (Fin n → ℝ) → ℂ) x
          = ∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryValue σ (R_oct k σ) x :=
              Finset.sum_congr rfl fun σ _ ↦ hx_bv σ
      _ = R_seq k (fun j ↦ (x j : ℂ)) := hx_sum
      _ = (R_lp k : (Fin n → ℝ) → ℂ) x := hx_R.symm
  have hTend_lp : Tendsto (fun m : ℕ ↦ ‖f - ∑ k ∈ Finset.range m, ∑ σ : Fin n → Bool,
      Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ)‖) atTop (𝓝 0) := by
    simp_rw [hSum_lp]; exact hR_tend
  have hSumm_σ : ∀ σ : Fin n → Bool, Summable (fun k : ℕ ↦ ‖R_oct k σ‖ ^ p) := fun σ ↦
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (Complex.TubeHardy.norm_nonneg _) p)
      (fun k ↦ Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (Complex.TubeHardy.norm_nonneg _) p)
        (Finset.mem_univ σ)) hSumm_tot
  have hEx_oct : ∀ σ : Fin n → Bool,
      ∃ f_σ : Complex.TubeHardy p (Complex.octantCone σ),
        Tendsto (fun m : ℕ ↦ ‖f_σ - ∑ k ∈ Finset.range m, R_oct k σ‖) atTop (𝓝 0) := fun σ ↦ by
    have hCauchy : CauchySeq (fun m : ℕ ↦ ∑ k ∈ Finset.range m, R_oct k σ) := by
      rw [Filter.HasBasis.cauchySeq_iff Complex.TubeHardy.uniformity_hasBasis]
      intro ε hε
      have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp
        (hSumm_σ σ).hasSum.tendsto_sum_nat.cauchySeq (ε ^ p) hεp
      refine ⟨N, fun j hj k hk ↦ ?_⟩
      change ‖(∑ i ∈ Finset.range j, R_oct i σ) - (∑ i ∈ Finset.range k, R_oct i σ)‖ < ε
      have hdiff_lt : ∀ {a b : ℕ}, N ≤ a → a ≤ b →
          ‖(∑ i ∈ Finset.range b, R_oct i σ) - (∑ i ∈ Finset.range a, R_oct i σ)‖ < ε := by
        intro a b ha hab
        have hsub_eq : (∑ i ∈ Finset.range b, R_oct i σ) - (∑ i ∈ Finset.range a, R_oct i σ) =
            ∑ i ∈ Finset.Ico a b, R_oct i σ := by
          rw [← Finset.sum_range_add_sum_Ico (fun i ↦ R_oct i σ) hab, add_sub_cancel_left]
        have hpow_lt : ‖∑ i ∈ Finset.Ico a b, R_oct i σ‖ ^ p < ε ^ p := by
          have hsum_eq : ∑ i ∈ Finset.Ico a b, ‖R_oct i σ‖ ^ p =
              dist (∑ i ∈ Finset.range b, ‖R_oct i σ‖ ^ p)
                (∑ i ∈ Finset.range a, ‖R_oct i σ‖ ^ p) := by
            rw [← Finset.sum_range_add_sum_Ico (fun i ↦ ‖R_oct i σ‖ ^ p) hab, Real.dist_eq,
              add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
                Real.rpow_nonneg (Complex.TubeHardy.norm_nonneg _) p)]
          refine (tubeHardy_norm_sum_rpow_le hp1.le _ _).trans_lt ?_
          rw [hsum_eq]
          exact hN b (ha.trans hab) a ha
        calc
          ‖(∑ i ∈ Finset.range b, R_oct i σ) - (∑ i ∈ Finset.range a, R_oct i σ)‖
              = (‖∑ i ∈ Finset.Ico a b, R_oct i σ‖ ^ p) ^ (1 / p) := by
                  rw [hsub_eq, ← Real.rpow_mul (Complex.TubeHardy.norm_nonneg _),
                    mul_one_div_cancel hp0.ne', Real.rpow_one]
          _ < (ε ^ p) ^ (1 / p) :=
                Real.rpow_lt_rpow (Real.rpow_nonneg (Complex.TubeHardy.norm_nonneg _) p) hpow_lt
                  (one_div_pos.mpr hp0)
          _ = ε := by
                rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      rcases le_total j k with hjk | hkj
      · rw [Complex.TubeHardy.norm_sub_rev]
        exact hdiff_lt hj hjk
      · exact hdiff_lt hk hkj
    have : Fact (IsOpen (Complex.octantCone σ)) := ⟨Complex.isOpen_octantCone σ⟩
    obtain ⟨f_σ, hf_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
    refine ⟨f_σ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (((Complex.TubeHardy.nhds_hasBasis f_σ).tendsto_right_iff.mp hf_lim) ε hε)
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.TubeHardy.norm_nonneg _)]
    exact hM m hm
  choose f_oct hf_tend using hEx_oct
  have hUnif : ∀ (σ : Fin n → Bool) (δ : Fin n → ℝ), δ ∈ Complex.octantCone σ →
      TendstoUniformlyOn
        (fun m z ↦ ∑ k ∈ Finset.range m, R_oct k σ (z + fun i ↦ (δ i : ℂ) * Complex.I))
        (fun z ↦ f_oct σ (z + fun i ↦ (δ i : ℂ) * Complex.I))
        atTop (Complex.imagTubeDomain (Complex.octantCone σ)) := by
    intro σ δ hδ
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let M : ℝ := (2 / Real.pi) ^ ((n : ℝ) / p) * (∏ i : Fin n, |δ i|) ^ (-(1 / p))
    have hM_pos : 0 < M := by
      have hprod_pos : 0 < ∏ i : Fin n, |δ i| := Finset.prod_pos fun i _ ↦ abs_pos.mpr fun h0 ↦ by
        have hpos := hδ i
        rw [h0, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      positivity
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.mp (hf_tend σ) (ε / M) (div_pos hε hM_pos)
    refine eventually_atTop.mpr ⟨N, fun m hm z hz ↦ ?_⟩
    have hnorm_lt : ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖ < ε / M := by
      have hm' := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.TubeHardy.norm_nonneg _)] at hm'
    have hpt_eq : dist (f_oct σ (z + fun i ↦ (δ i : ℂ) * Complex.I))
        (∑ k ∈ Finset.range m, R_oct k σ (z + fun i ↦ (δ i : ℂ) * Complex.I)) =
        ‖(f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ)
          (z + fun i ↦ (δ i : ℂ) * Complex.I)‖ := by
      rw [dist_eq_norm, Complex.TubeHardy.sub_apply, tubeHardy_finset_sum_apply]
    have hbd := Complex.TubeHardy.norm_shift_le_octantCone σ
      (f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ) hδ hz
    rw [hpt_eq]
    calc
      ‖(f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ) (z + fun i ↦ (δ i : ℂ) * Complex.I)‖
          ≤ M * ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖ := by
            refine hbd.trans_eq ?_; dsimp [M]; ring
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hnorm_lt hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hHasSum : ∀ (σ : Fin n → Bool) (z : Fin n → ℂ),
      z ∈ Complex.imagTubeDomain (Complex.octantCone σ) →
      HasSum (fun k ↦ R_oct k σ z) (f_oct σ z) := by
    intro σ z hz
    let δ : Fin n → ℝ := fun i ↦ (z i).im / 2
    have hδ : δ ∈ Complex.octantCone σ := fun i ↦ by
      have hi : 0 < Complex.octantSign (σ i) * (z i).im :=
        Complex.mem_octantCone_iff.mp (Complex.mem_imagTubeDomain_iff.mp hz) i
      dsimp [δ]; linarith
    let w : Fin n → ℂ := fun i ↦ ((z i).re : ℂ) + ((z i).im / 2 : ℂ) * Complex.I
    have hw : w ∈ Complex.imagTubeDomain (Complex.octantCone σ) := by
      rw [Complex.mem_imagTubeDomain_iff]
      intro i
      simpa [w] using hδ i
    have hw_shift : w + (fun i ↦ (δ i : ℂ) * Complex.I) = z := by
      ext i
      dsimp [w, δ]
      calc
        ((z i).re : ℂ) + ((z i).im / 2 : ℂ) * Complex.I +
            (((z i).im / 2 : ℝ) : ℂ) * Complex.I
            = ((z i).re : ℂ) + ((z i).im : ℂ) * Complex.I := by push_cast; ring
        _ = z i := Complex.re_add_im (z i)
    have htend_pt : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, R_oct k σ z) atTop (𝓝 (f_oct σ z)) := by
      simpa [hw_shift] using (hUnif σ δ hδ).tendsto_at hw
    have hsumm_norm : Summable (fun k : ℕ ↦ ‖R_oct k σ‖) :=
      summable_norm_of_rpow_lt_one hp0 hp1 (fun _ ↦ Complex.TubeHardy.norm_nonneg _) (hSumm_σ σ)
    let M_δ : ℝ := (2 / Real.pi) ^ ((n : ℝ) / p) * (∏ i : Fin n, |δ i|) ^ (-(1 / p))
    have hsumm_pt_norm : Summable (fun k : ℕ ↦ ‖R_oct k σ z‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ _root_.norm_nonneg _) (fun k ↦ ?_)
        (hsumm_norm.mul_left M_δ)
      have hbd := Complex.TubeHardy.norm_shift_le_octantCone σ (R_oct k σ) hδ hw
      rw [hw_shift] at hbd
      exact hbd.trans_eq (by dsimp [M_δ]; ring)
    have hsumm_pt : Summable (fun k : ℕ ↦ R_oct k σ z) := hsumm_pt_norm.of_norm
    rw [← tendsto_nhds_unique hsumm_pt.hasSum.tendsto_sum_nat htend_pt]
    exact hsumm_pt.hasSum
  have hf_eq : f = ∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryLp σ (f_oct σ) := by
    let g := ∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryLp σ (f_oct σ)
    have hdiff_le : ∀ m : ℕ, ‖f - g‖ ^ p ≤
        ‖f - ∑ k ∈ Finset.range m, ∑ σ : Fin n → Bool,
          Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ)‖ ^ p +
        ∑ σ : Fin n → Bool, ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖ ^ p := fun m ↦ by
      have hsplit : f - g =
          (f - ∑ k ∈ Finset.range m, ∑ σ : Fin n → Bool,
            Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ)) +
          ∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryLp σ
            ((∑ k ∈ Finset.range m, R_oct k σ) - f_oct σ) := by
        simp only [g, map_sub, map_sum, Finset.sum_sub_distrib,
          ← Finset.sum_comm (s := Finset.range m)]
        abel
      calc
        ‖f - g‖ ^ p
            ≤ ‖f - ∑ k ∈ Finset.range m, ∑ σ : Fin n → Bool,
                Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ)‖ ^ p +
              ‖∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryLp σ
                ((∑ k ∈ Finset.range m, R_oct k σ) - f_oct σ)‖ ^ p := by
              conv_lhs => rw [hsplit]
              exact lp_norm_add_rpow_le hp0 hp1 _ _
        _ ≤ ‖f - ∑ k ∈ Finset.range m, ∑ σ : Fin n → Bool,
                Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ)‖ ^ p +
              ∑ σ : Fin n → Bool, ‖Complex.TubeHardy.tubeBoundaryLp σ
                ((∑ k ∈ Finset.range m, R_oct k σ) - f_oct σ)‖ ^ p :=
              add_le_add le_rfl (lp_norm_sum_rpow_le hp0 hp1 _ _)
        _ = ‖f - ∑ k ∈ Finset.range m, ∑ σ : Fin n → Bool,
                Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ)‖ ^ p +
              ∑ σ : Fin n → Bool, ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖ ^ p := by
              congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [Complex.TubeHardy.norm_tubeBoundaryLp, Complex.TubeHardy.norm_sub_rev]
    have hlim_rhs : Tendsto (fun m : ℕ ↦
        ‖f - ∑ k ∈ Finset.range m, ∑ σ : Fin n → Bool,
          Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ)‖ ^ p +
        ∑ σ : Fin n → Bool, ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖ ^ p) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ‖f - ∑ k ∈ Finset.range m, ∑ σ : Fin n → Bool,
          Complex.TubeHardy.tubeBoundaryLp σ (R_oct k σ)‖ ^ p) atTop (𝓝 0) := by
        simpa [Real.zero_rpow hp0.ne'] using hTend_lp.rpow_const (Or.inr hp0.le)
      have h2 : Tendsto (fun m : ℕ ↦ ∑ σ : Fin n → Bool,
          ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖ ^ p) atTop (𝓝 0) := by
        have h2' := tendsto_finset_sum' Finset.univ fun σ _ ↦ by
          simpa [Real.zero_rpow hp0.ne'] using (hf_tend σ).rpow_const (Or.inr hp0.le)
        simpa only [Finset.sum_const_zero] using h2'
      simpa using h1.add h2
    have hpow0 : ‖f - g‖ ^ p ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall hdiff_le)
    have hpow_eq0 : ‖f - g‖ ^ p = 0 :=
      le_antisymm hpow0 (Real.rpow_nonneg (lp_norm_nonneg _) p)
    have hnorm0 : ‖f - g‖ = 0 := by
      calc
        ‖f - g‖ = (‖f - g‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (lp_norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ = 0 := by rw [hpow_eq0, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    exact sub_eq_zero.mp ((Lp.norm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0)).mp hnorm0)
  have hf_ae : ∀ᵐ x : Fin n → ℝ ∂volume, (f : (Fin n → ℝ) → ℂ) x =
      ∑ σ : Fin n → Bool, Complex.TubeHardy.tubeBoundaryValue σ (f_oct σ) x := by
    have hbv : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ σ : Fin n → Bool,
        (Complex.TubeHardy.tubeBoundaryLp σ (f_oct σ) : (Fin n → ℝ) → ℂ) x =
          Complex.TubeHardy.tubeBoundaryValue σ (f_oct σ) x :=
      ae_all_iff.mpr fun σ ↦ Complex.TubeHardy.coeFn_tubeBoundaryLp σ (f_oct σ)
    have hsum_ae := coeFn_finset_sum_lp Finset.univ
      (fun σ : Fin n → Bool ↦ Complex.TubeHardy.tubeBoundaryLp σ (f_oct σ))
    rw [← hf_eq] at hsum_ae
    filter_upwards [hsum_ae, hbv] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun σ _ ↦ h2 σ
  have hnorm_lb : ‖f‖ ^ p ≤ ∑ σ : Fin n → Bool, ‖f_oct σ‖ ^ p := by
    conv_lhs => rw [hf_eq]
    refine (lp_norm_sum_rpow_le hp0 hp1 _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Complex.TubeHardy.norm_tubeBoundaryLp]
  have hnorm_ub : ∑ σ : Fin n → Bool, ‖f_oct σ‖ ^ p ≤ 2 * decompConstC n p * ‖f‖ ^ p := by
    have h_each : ∀ σ : Fin n → Bool, ‖f_oct σ‖ ^ p ≤ ∑' k : ℕ, ‖R_oct k σ‖ ^ p := by
      intro σ
      have hm_le : ∀ m : ℕ, ‖f_oct σ‖ ^ p ≤
          ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖ ^ p + ∑' k : ℕ, ‖R_oct k σ‖ ^ p :=
        fun m ↦ by
          have hsplit : f_oct σ =
              (f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ) + ∑ k ∈ Finset.range m, R_oct k σ := by
            abel
          have htri : ‖f_oct σ‖ ^ p ≤
              ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖ ^ p +
                ‖∑ k ∈ Finset.range m, R_oct k σ‖ ^ p := by
            conv_lhs => rw [hsplit]
            exact Complex.TubeHardy.norm_add_rpow_le hp1.le _ _
          have htail : ‖∑ k ∈ Finset.range m, R_oct k σ‖ ^ p ≤ ∑' k : ℕ, ‖R_oct k σ‖ ^ p :=
            (tubeHardy_norm_sum_rpow_le hp1.le _ _).trans
              ((hSumm_σ σ).sum_le_tsum (Finset.range m)
                (fun _ _ ↦ Real.rpow_nonneg (Complex.TubeHardy.norm_nonneg _) p))
          linarith
      have hlim_rhs : Tendsto (fun m : ℕ ↦
          ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖ ^ p + ∑' k : ℕ, ‖R_oct k σ‖ ^ p)
          atTop (𝓝 (∑' k : ℕ, ‖R_oct k σ‖ ^ p)) := by
        have h1 : Tendsto (fun m : ℕ ↦
            ‖f_oct σ - ∑ k ∈ Finset.range m, R_oct k σ‖ ^ p) atTop (𝓝 0) := by
          simpa [Real.zero_rpow hp0.ne'] using (hf_tend σ).rpow_const (Or.inr hp0.le)
        simpa using h1.add tendsto_const_nhds
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall hm_le)
    calc
      ∑ σ : Fin n → Bool, ‖f_oct σ‖ ^ p
          ≤ ∑ σ : Fin n → Bool, ∑' k : ℕ, ‖R_oct k σ‖ ^ p :=
            Finset.sum_le_sum fun σ _ ↦ h_each σ
      _ = ∑' k : ℕ, ∑ σ : Fin n → Bool, ‖R_oct k σ‖ ^ p :=
            (Summable.tsum_finsetSum fun σ _ ↦ hSumm_σ σ).symm
      _ ≤ 2 * decompConstC n p * ‖f‖ ^ p := hTsum_le
  exact ⟨R_rat, R_oct, f_oct, hRat, hSumm_tot, hTsum_le, hTend_lp, hf_tend, hHasSum, hUnif,
    hf_eq, hf_ae, hnorm_lb, hnorm_ub⟩

/-- **Theorem 3.1 (vi)** (Deng–Li–Qian): for $0 < p < 1$,
$L^p(\mathbb{R}^n) = \sum_{\sigma} H^p_\sigma(\mathbb{R}^n)$. -/
theorem theorem_3_1_space_eq {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) [Fact (0 < p)] :
    (Set.univ : Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)))) =
      {f | ∃ g : (Fin n → Bool) → Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)),
        (∀ σ, g σ ∈ octantBoundaryHardy n p σ) ∧ f = ∑ σ, g σ} := by
  refine (Set.eq_univ_iff_forall.mpr fun f ↦ ?_).symm
  obtain ⟨_, _, h31⟩ := theorem_3_1 hp0 hp1
  obtain ⟨_, _, f_oct, _, _, _, _, _, _, _, hf_eq, _⟩ := h31 f
  exact ⟨fun σ ↦ Complex.TubeHardy.tubeBoundaryLp σ (f_oct σ),
    fun σ ↦ ⟨f_oct σ, rfl⟩, hf_eq⟩

private lemma finOne_bool_sum {β : Type*} [AddCommMonoid β] (h : (Fin 1 → Bool) → β) :
    ∑ σ : Fin 1 → Bool, h σ = h (fun _ ↦ true) + h (fun _ ↦ false) := by
  have heq : ∑ σ : Fin 1 → Bool, h σ = ∑ b : Bool, h (fun _ ↦ b) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) h (fun b ↦ h (fun _ ↦ b)) fun σ ↦ ?_
    congr 1; ext i; fin_cases i; rfl
  rw [heq, Fintype.sum_bool]

/-- **Theorem A** (Deng–Qian): the $n = 1$ specialization of Theorem 3.1 decomposing
$L^p(\mathbb{R})$ ($0 < p < 1$) into upper and lower half-plane Hardy spaces
$H^p(\mathbb{C}_+)$ and $H^p(\mathbb{C}_-)$, with $L^p(\mathbb{R}) = H^p_+(\mathbb{R}) +
H^p_-(\mathbb{R})$. -/
theorem theorem_A {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) [Fact (0 < p)] :
    (∃ A : ℝ, 0 < A ∧ ∀ f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin 1 → ℝ)),
      ∃ (P_rat Q_rat : ℕ → (Fin 1 → ℂ) → ℂ)
        (P_oct : ℕ → Complex.TubeHardy p (Complex.octantCone (fun _ : Fin 1 ↦ true)))
        (Q_oct : ℕ → Complex.TubeHardy p (Complex.octantCone (fun _ : Fin 1 ↦ false)))
        (g : Complex.TubeHardy p (Complex.octantCone (fun _ : Fin 1 ↦ true)))
        (h : Complex.TubeHardy p (Complex.octantCone (fun _ : Fin 1 ↦ false))),
        (∀ k, ∃ (P₁ Q₁ : ℂ[X]), Q₁ ≠ 0 ∧
          (∀ z, P_rat k z = P₁.eval (z 0) / Q₁.eval (z 0)) ∧
          (∀ z ∈ Complex.imagTubeDomain (Complex.octantCone (fun _ : Fin 1 ↦ true)),
            P_oct k z = P_rat k z)) ∧
        (∀ k, ∃ (P₂ Q₂ : ℂ[X]), Q₂ ≠ 0 ∧
          (∀ z, Q_rat k z = P₂.eval (z 0) / Q₂.eval (z 0)) ∧
          (∀ z ∈ Complex.imagTubeDomain (Complex.octantCone (fun _ : Fin 1 ↦ false)),
            Q_oct k z = Q_rat k z)) ∧
        Summable (fun k ↦ ‖P_oct k‖ ^ p + ‖Q_oct k‖ ^ p) ∧
        (∑' k, (‖P_oct k‖ ^ p + ‖Q_oct k‖ ^ p) ≤ A * ‖f‖ ^ p) ∧
        Tendsto (fun m ↦ ‖f - ∑ k ∈ Finset.range m,
          (Complex.TubeHardy.tubeBoundaryLp (fun _ : Fin 1 ↦ true) (P_oct k) +
           Complex.TubeHardy.tubeBoundaryLp (fun _ : Fin 1 ↦ false) (Q_oct k))‖)
          atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ‖g - ∑ k ∈ Finset.range m, P_oct k‖) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ‖h - ∑ k ∈ Finset.range m, Q_oct k‖) atTop (𝓝 0) ∧
        (∀ z ∈ Complex.imagTubeDomain (Complex.octantCone (fun _ : Fin 1 ↦ true)),
          HasSum (fun k ↦ P_oct k z) (g z)) ∧
        (∀ z ∈ Complex.imagTubeDomain (Complex.octantCone (fun _ : Fin 1 ↦ false)),
          HasSum (fun k ↦ Q_oct k z) (h z)) ∧
        (f = Complex.TubeHardy.tubeBoundaryLp (fun _ : Fin 1 ↦ true) g +
          Complex.TubeHardy.tubeBoundaryLp (fun _ : Fin 1 ↦ false) h) ∧
        (∀ᵐ x : Fin 1 → ℝ ∂volume, (f : (Fin 1 → ℝ) → ℂ) x =
          Complex.TubeHardy.tubeBoundaryValue (fun _ : Fin 1 ↦ true) g x +
          Complex.TubeHardy.tubeBoundaryValue (fun _ : Fin 1 ↦ false) h x) ∧
        ‖f‖ ^ p ≤ ‖g‖ ^ p + ‖h‖ ^ p ∧
        ‖g‖ ^ p + ‖h‖ ^ p ≤ A * ‖f‖ ^ p) ∧
    (Set.univ : Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin 1 → ℝ)))) =
      {f | ∃ g₁ ∈ octantBoundaryHardy 1 p (fun _ ↦ true),
        ∃ h₁ ∈ octantBoundaryHardy 1 p (fun _ ↦ false), f = g₁ + h₁} := by
  let σ_pos : Fin 1 → Bool := fun _ ↦ true
  let σ_neg : Fin 1 → Bool := fun _ ↦ false
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA, h31⟩ := theorem_3_1 (n := 1) hp0 hp1
    refine ⟨A, hA, fun f ↦ ?_⟩
    obtain ⟨R_rat, R_oct, f_oct, hRat, hSumm, hTsum, hTend_f, hTend_oct, hHas, _, hf_eq, hf_ae,
      hlb, hub⟩ := h31 f
    refine ⟨fun k ↦ R_rat k σ_pos, fun k ↦ R_rat k σ_neg,
      fun k ↦ R_oct k σ_pos, fun k ↦ R_oct k σ_neg, f_oct σ_pos, f_oct σ_neg,
      ?_, ?_, ?_, ?_, ?_, hTend_oct σ_pos, hTend_oct σ_neg,
      hHas σ_pos, hHas σ_neg, ?_, ?_, ?_, ?_⟩
    · intro k
      obtain ⟨P, Q, hQ, hval, hagree⟩ := hRat k σ_pos
      refine ⟨MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) P, Q 0, hQ 0, fun z ↦ ?_,
        hagree⟩
      dsimp only
      rw [hval z, mvPoly_finOne_to_poly P z, Fin.prod_univ_one]
    · intro k
      obtain ⟨P, Q, hQ, hval, hagree⟩ := hRat k σ_neg
      refine ⟨MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) P, Q 0, hQ 0, fun z ↦ ?_,
        hagree⟩
      dsimp only
      rw [hval z, mvPoly_finOne_to_poly P z, Fin.prod_univ_one]
    · simpa [finOne_bool_sum] using hSumm
    · simpa [finOne_bool_sum] using hTsum
    · simpa [finOne_bool_sum] using hTend_f
    · simpa [finOne_bool_sum] using hf_eq
    · simpa [finOne_bool_sum] using hf_ae
    · simpa [finOne_bool_sum] using hlb
    · simpa [finOne_bool_sum] using hub
  · refine (Set.eq_univ_iff_forall.mpr fun f ↦ ?_).symm
    have hmem : f ∈ (Set.univ : Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin 1 → ℝ)))) :=
      Set.mem_univ f
    rw [theorem_3_1_space_eq hp0 hp1] at hmem
    obtain ⟨g, hg, rfl⟩ := hmem
    exact ⟨g σ_pos, hg σ_pos, g σ_neg, hg σ_neg, finOne_bool_sum g⟩

end MainDecomposition

end Papers.arxiv_1711_04918
