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

public import Papers.arxiv_1711_04918.OneDRationalHardy

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Rational Functions in Tube Hardy Spaces (Lemma 3.1-2, Lemma 3.1, Corollary 3.1)

This module formalizes Section 3's multidimensional rational-function membership criteria for
octant tube Hardy spaces $H^p(T_{\Gamma_\sigma})$ ($0 < p < 1$) from Guan-Tie Deng, Hai-Chou Li,
and Tao Qian, *"Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational
Approximation"* (`arXiv:1711.04918v1`):

1. `lemma_3_1_2` (**Lemma 3.1-2**): continuity, convexity, and boundary supremum
   $\|f\|_{H^p}^p = \sup_{y \in \Gamma_\sigma} \varphi(y) = \varphi(0) = \|f_\sigma\|_{L^p}^p$
   on $\overline{\Gamma_\sigma}$ for all $0 < p < \infty$.
2. `lemma_3_1` (**Lemma 3.1**): inductive extension on $n$ via Fubini's theorem for rational
   functions $R(z) = P(z) / \prod_{k=1}^n Q_k(z_k)$ holomorphic on $T_{\Gamma_{\sigma_1}}$ with
   $R \in L^p(\mathbb{R}^n)$ ($0 < p < 1$).
3. `corollary_3_1` (**Corollary 3.1**): extension to all $2^n$ octants $\Gamma_\sigma$ via
   octant reflection.

All declarations are isolated inside `namespace Papers.arxiv_1711_04918`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1711_04918

section MultiDRationalLemma31

/-- **Lemma 3.1-2** (Li–Deng–Qian): for `f ∈ H^p(T_{\Gamma_\sigma})` ($0 < p < \infty$), the
extended slice integral $\varphi(y) = \int_{\mathbb{R}^n} |f(x+iy)|^p\,dx$ is continuous, convex,
and bounded by $\|f\|_{H^p}^p$ on $\overline{\Gamma_\sigma}$, satisfying
$\|f\|_{H^p}^p = \sup_{y \in \Gamma_\sigma} \varphi(y) = \varphi(0) = \|f_\sigma\|_{L^p}^p$. -/
theorem lemma_3_1_2 {n : ℕ} {p : ℝ} [Fact (0 < p)] (σ : Fin n → Bool)
    (f : Complex.TubeHardy p (Complex.octantCone σ)) :
    ContinuousOn (Complex.TubeHardy.tubeExtSliceIntegral σ f) (closure (Complex.octantCone σ)) ∧
    ConvexOn ℝ (closure (Complex.octantCone σ)) (Complex.TubeHardy.tubeExtSliceIntegral σ f) ∧
    (∀ y ∈ closure (Complex.octantCone σ),
      Complex.TubeHardy.tubeExtSliceIntegral σ f y ≤ ‖f‖ ^ p) ∧
    Complex.TubeHardy.tubeExtSliceIntegral σ f 0 = ‖f‖ ^ p ∧
    sSup (Complex.TubeHardy.tubeExtSliceIntegral σ f '' Complex.octantCone σ) = ‖f‖ ^ p ∧
    ∫ x : Fin n → ℝ, ‖Complex.TubeHardy.tubeBoundaryValue σ f x‖ ^ p = ‖f‖ ^ p :=
  ⟨Complex.TubeHardy.continuousOn_tubeExtSliceIntegral σ f,
   Complex.TubeHardy.convexOn_tubeExtSliceIntegral σ f,
   (Complex.TubeHardy.tubeExtSliceIntegral_eq_norm_rpow_of_closure σ f).1,
   (Complex.TubeHardy.tubeExtSliceIntegral_eq_norm_rpow_of_closure σ f).2.1,
   (Complex.TubeHardy.tubeExtSliceIntegral_eq_norm_rpow_of_closure σ f).2.2,
   Complex.TubeHardy.integral_norm_tubeBoundaryValue_rpow σ f⟩

private lemma poly_differentiable (Q : ℂ[X]) : Differentiable ℂ (fun z : ℂ ↦ Q.eval z) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun z : ℂ ↦ (p + q).eval z) = fun z ↦ p.eval z + q.eval z :=
      funext fun _ ↦ Polynomial.eval_add
    rw [h]; exact hp.add hq
  | monomial n c =>
    have h : (fun z : ℂ ↦ (Polynomial.monomial n c).eval z) = fun z ↦ c * z ^ n :=
      funext fun _ ↦ Polynomial.eval_monomial
    rw [h]; exact (differentiable_id.pow n).const_mul c

private lemma tendsto_finset_prod' {α β : Type*}
    [CommMonoid β] [TopologicalSpace β] [ContinuousMul β]
    {ι : Type*} (s : Finset ι) {f : ι → α → β} {l : Filter α} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiableOn_finset_prod' {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert i s hi ih =>
    convert (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) using 1
    ext z; exact Finset.prod_insert hi

private lemma continuousAt_finset_prod' {α β : Type*} [TopologicalSpace α]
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

private lemma tubeSliceIntegral_le_real_of_isTubeHardy {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    {F : (Fin n → ℂ) → ℂ} (hF : Complex.IsTubeHardy p (Complex.firstOctant n) F)
    (hcont_ae : ∀ᵐ x : Fin n → ℝ ∂volume, ContinuousAt F (fun k ↦ (x k : ℂ))) :
    ∀ y ∈ Complex.firstOctant n,
      Complex.tubeSliceIntegral p F y ≤ ∫ x : Fin n → ℝ, ‖F (fun k ↦ (x k : ℂ))‖ ^ p := by
  have : Fact (0 < p) := ⟨hp0⟩
  let σ₁ : Fin n → Bool := fun _ ↦ true
  let f : Complex.TubeHardy p (Complex.octantCone σ₁) :=
    Complex.TubeHardy.mkOfIsTubeHardy F (by simpa [σ₁, Complex.firstOctant_def] using hF)
  have hbv_ae : Complex.TubeHardy.tubeBoundaryValue σ₁ f =ᵐ[volume]
      fun x : Fin n → ℝ ↦ F (fun k ↦ (x k : ℂ)) := by
    filter_upwards [Complex.TubeHardy.ae_tendsto_tubeNTBL σ₁ f, hcont_ae] with x hx_nt hx_cont
    let seq : ℕ → Fin n → ℂ := fun k ↦ Complex.tubePoint x (fun _ ↦ 1 / ((k : ℝ) + 2))
    have hseq_mem : ∀ k : ℕ, seq k ∈ Complex.tubeStolzCone σ₁ (fun _ ↦ 1) x := fun k ↦
      Complex.tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one) fun _ ↦ by
        simp only [σ₁, Complex.octantSign_true, one_mul, one_div]; positivity
    have hseq_tend : Tendsto seq atTop
        (𝓝[Complex.tubeStolzCone σ₁ (fun _ ↦ 1) x] (fun i ↦ (x i : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun i ↦ ?_,
        Eventually.of_forall hseq_mem⟩
      have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [seq, Complex.tubePoint_apply] using tendsto_const_nhds (x := (x i : ℂ)).add
        ((Complex.continuous_ofReal.tendsto 0 |>.comp ht).mul_const Complex.I)
    have h1 : Tendsto (fun k : ℕ ↦ f (seq k)) atTop
        (𝓝 (Complex.TubeHardy.tubeBoundaryValue σ₁ f x)) :=
      (hx_nt (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).comp hseq_tend
    have h2 : Tendsto (fun k : ℕ ↦ f (seq k)) atTop (𝓝 (F (fun i ↦ (x i : ℂ)))) := by
      have heq : (fun k : ℕ ↦ f (seq k)) = fun k : ℕ ↦ F (seq k) := funext fun k ↦
        Complex.TubeHardy.mkOfIsTubeHardy_apply_of_mem (hseq_mem k).1
      rw [heq]; exact hx_cont.tendsto.comp (tendsto_nhdsWithin_iff.mp hseq_tend).1
    exact tendsto_nhds_unique h1 h2
  have hint_eq : ∫ x : Fin n → ℝ, ‖F (fun k ↦ (x k : ℂ))‖ ^ p = ‖f‖ ^ p := by
    rw [← Complex.TubeHardy.integral_norm_tubeBoundaryValue_rpow σ₁ f]
    exact integral_congr_ae (hbv_ae.mono fun x hx ↦ by dsimp only at hx; simp [hx])
  intro y hy
  have hy_oct : y ∈ Complex.octantCone σ₁ := by simpa [σ₁, Complex.firstOctant_def] using hy
  have hslice_eq : Complex.tubeSliceIntegral p F y =
      Complex.TubeHardy.tubeExtSliceIntegral σ₁ f y := by
    rw [Complex.TubeHardy.tubeExtSliceIntegral_eq_of_mem f hy_oct,
      Complex.tubeSliceIntegral_def, Complex.tubeSliceIntegral_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.tubeSlice_apply, Complex.tubeSlice_apply,
      Complex.TubeHardy.mkOfIsTubeHardy_apply_of_mem
        (Complex.mem_imagTubeDomain_tubePoint_iff.mpr hy_oct)]
  rw [hslice_eq, hint_eq]; exact (lemma_3_1_2 σ₁ f).2.2.1 y (subset_closure hy_oct)

private noncomputable def evalRat {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (Q : Fin n → ℂ[X])
    (z : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval z P / ∏ k : Fin n, (Q k).eval (z k)

private lemma measurable_evalRat {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (Q : Fin n → ℂ[X]) :
    Measurable (evalRat P Q) :=
  (MvPolynomial.differentiable_eval (𝕜 := ℂ) P).continuous.measurable.div
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (Q i).continuous.measurable.comp (measurable_pi_apply i))

private lemma eval_aeval_mvPoly {n m : ℕ} (s : Fin n → MvPolynomial (Fin m) ℂ)
    (P : MvPolynomial (Fin n) ℂ) (z : Fin m → ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval s P) =
      MvPolynomial.eval (fun k ↦ MvPolynomial.eval z (s k)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

private noncomputable def mvPolyLastEval {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (z' : Fin n → ℂ) : ℂ[X] :=
  (MvPolynomial.finSuccEquiv' ℂ (Fin.last n) P).map (MvPolynomial.eval₂Hom (RingHom.id ℂ) z')

private lemma eval_mvPolyLastEval {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) (z' : Fin n → ℂ)
    (w : ℂ) :
    (mvPolyLastEval P z').eval w = MvPolynomial.eval (Fin.snoc z' w) P := by
  rw [mvPolyLastEval,
    MvPolynomial.polynomial_eval_map_finSuccEquiv' (RingHom.id ℂ) (Fin.last n) z' w P]
  refine congr_arg (fun u ↦ MvPolynomial.eval u P) ?_
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma mvPoly_eq_zero_of_forall_eval :
    ∀ {m : ℕ} (F : MvPolynomial (Fin m) ℂ), (∀ z : Fin m → ℂ, MvPolynomial.eval z F = 0) → F = 0
  | 0, F, hF => by
    rw [MvPolynomial.eq_C_of_isEmpty F]
    have h0 : F.coeff 0 = 0 := by
      have h1 := hF 0; rw [MvPolynomial.eq_C_of_isEmpty F, MvPolynomial.eval_C] at h1; exact h1
    rw [h0, map_zero]
  | m + 1, F, hF => by
    apply (MvPolynomial.finSuccEquiv' ℂ (0 : Fin (m + 1))).injective
    rw [map_zero, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; intro d
    change ((MvPolynomial.finSuccEquiv' ℂ (0 : Fin (m + 1))) F).coeff d = 0
    refine mvPoly_eq_zero_of_forall_eval _ fun z' ↦ ?_
    have hpoly : (MvPolynomial.finSuccEquiv' ℂ (0 : Fin (m + 1)) F).map
        (MvPolynomial.eval₂Hom (RingHom.id ℂ) z') = 0 := by
      apply Polynomial.funext; intro w
      rw [MvPolynomial.polynomial_eval_map_finSuccEquiv', Polynomial.eval_zero]; exact hF _
    simpa [Polynomial.coeff_map] using congr_arg (fun p : ℂ[X] ↦ p.coeff d) hpoly

private lemma mvPolynomial_factor_linear {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (k : Fin n) (a : ℂ)
    (hvanish : ∀ u : Fin n → ℂ, u k = a → MvPolynomial.eval u P = 0) :
    ∃ P' : MvPolynomial (Fin n) ℂ, P = (MvPolynomial.X k - MvPolynomial.C a) * P' := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    let Q : Polynomial (MvPolynomial (Fin m) ℂ) := MvPolynomial.finSuccEquiv' ℂ k P
    have hroot : Q.IsRoot (MvPolynomial.C a) := by
      rw [Polynomial.IsRoot.def, MvPolynomial.polynomial_eval_finSuccEquiv']
      refine mvPoly_eq_zero_of_forall_eval _ fun z' ↦ ?_
      rw [eval_aeval_mvPoly]
      have heq : (fun i : Fin (m + 1) ↦ MvPolynomial.eval z'
          ((Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin m) ℂ) k
            (MvPolynomial.C a) MvPolynomial.X) i)) = Fin.insertNth k a z' := by
        ext i; obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove k i <;> simp
      rw [heq]; exact hvanish _ (Fin.insertNth_apply_same (α := fun _ ↦ ℂ) k a z')
    obtain ⟨Q', hQ_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨(MvPolynomial.finSuccEquiv' ℂ k).symm Q', ?_⟩
    simpa [Q] using congr_arg (MvPolynomial.finSuccEquiv' ℂ k).symm hQ_eq

private lemma bezout_div_gcd {A B : ℂ[X]} (hD : EuclideanDomain.gcd A B ≠ 0) :
    EuclideanDomain.gcdA A B * (A / EuclideanDomain.gcd A B) +
      EuclideanDomain.gcdB A B * (B / EuclideanDomain.gcd A B) = 1 := by
  set D := EuclideanDomain.gcd A B
  have hA : A = D * (A / D) :=
    (EuclideanDomain.mul_div_cancel' hD (EuclideanDomain.gcd_dvd_left A B)).symm
  have hB : B = D * (B / D) :=
    (EuclideanDomain.mul_div_cancel' hD (EuclideanDomain.gcd_dvd_right A B)).symm
  refine mul_left_cancel₀ hD ?_
  calc
    D * (EuclideanDomain.gcdA A B * (A / D) + EuclideanDomain.gcdB A B * (B / D))
        = (D * (A / D)) * EuclideanDomain.gcdA A B +
            (D * (B / D)) * EuclideanDomain.gcdB A B := by ring
    _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hA, ← hB]
    _ = D := (EuclideanDomain.gcd_eq_gcd_ab A B).symm
    _ = D * 1 := (mul_one D).symm

private lemma exists_seq_avoiding (a : ℂ) {D₁ B₁ : ℂ[X]} (hD₁ : D₁ ≠ 0) (hB₁ : B₁ ≠ 0) :
    ∃ seq : ℕ → ℂ, Tendsto seq atTop (𝓝 a) ∧ (∀ m : ℕ, seq m ≠ a) ∧
      (∀ m : ℕ, D₁.eval (seq m) ≠ 0) ∧ (∀ m : ℕ, B₁.eval (seq m) ≠ 0) := by
  let bad : Finset ℂ := (D₁.roots.toFinset ∪ B₁.roots.toFinset) \ {a}
  let r : ℝ := if hne : bad.Nonempty then bad.inf' hne (fun b ↦ dist a b) else 1
  have hr_pos : 0 < r := by
    dsimp [r]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun b hb ↦
        dist_pos.mpr (Ne.symm (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hb).2))
    · exact zero_lt_one
  let seq : ℕ → ℂ := fun m ↦ a + (r / ((m : ℝ) + 2) : ℂ)
  have hseq_ne : ∀ m : ℕ, seq m ≠ a := fun m h ↦ by
    have h1 : ((r / ((m : ℝ) + 2) : ℝ) : ℂ) = 0 := by push_cast; linear_combination h
    have : 0 < r / ((m : ℝ) + 2) := by positivity
    linarith [Complex.ofReal_eq_zero.mp h1]
  have hnot_bad : ∀ m : ℕ, seq m ∉ bad := fun m hmb ↦ by
    have hdist : dist a (seq m) < r := by
      rw [dist_comm, dist_eq_norm]
      have : seq m - a = ((r / ((m : ℝ) + 2) : ℝ) : ℂ) := by simp [seq]
      rw [this, Complex.norm_of_nonneg (by positivity)]
      exact div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hle : r ≤ dist a (seq m) := by
      dsimp [r]; rw [dite_eq_left ⟨seq m, hmb⟩]; exact Finset.inf'_le _ hmb
    linarith
  refine ⟨seq, ?_, hseq_ne, fun m h0 ↦ hnot_bad m ?_, fun m h0 ↦ hnot_bad m ?_⟩
  · have ht : Tendsto (fun m : ℕ ↦ r / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp ht)
  · exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots hD₁).mpr h0)),
       Finset.notMem_singleton.mpr (hseq_ne m)⟩
  · exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hB₁).mpr h0)),
       Finset.notMem_singleton.mpr (hseq_ne m)⟩

private lemma mvPoly_eq_zero_of_eqOn_open :
    ∀ (m : ℕ) (F : MvPolynomial (Fin m) ℂ) (U : Set (Fin m → ℂ)),
      IsOpen U → U.Nonempty → (∀ z ∈ U, MvPolynomial.eval z F = 0) →
      ∀ z : Fin m → ℂ, MvPolynomial.eval z F = 0
  | 0, F, _, _, ⟨z₀, hz₀⟩, hF, z => by rw [Subsingleton.elim z z₀]; exact hF z₀ hz₀
  | m + 1, F, U, hU_open, ⟨z₀, hz₀⟩, hF, z => by
    let U' : Set (Fin m → ℂ) := {z' : Fin m → ℂ | Fin.snoc z' (z₀ (Fin.last m)) ∈ U}
    have hU'_open : IsOpen U' := hU_open.preimage <| continuous_pi fun i ↦
      Fin.lastCases
        (by simpa using (continuous_const : Continuous fun _ : Fin m → ℂ ↦ z₀ (Fin.last m)))
        (fun j ↦ by simpa using (continuous_apply j : Continuous fun z' : Fin m → ℂ ↦ z' j)) i
    have hslice0 : ∀ z' ∈ U', mvPolyLastEval F z' = 0 := by
      intro z' hz'
      have hopen_w : IsOpen {w : ℂ | Fin.snoc z' w ∈ U} := hU_open.preimage <| continuous_pi fun i ↦
        Fin.lastCases (by simp only [Fin.snoc_last]; exact continuous_id)
          (fun j ↦ by simp only [Fin.snoc_castSucc]; exact continuous_const) i
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen_w (z₀ (Fin.last m)) hz'
      by_contra hne0
      let pts : Set ℂ := Set.range fun k : ℕ ↦ z₀ (Fin.last m) + (r / ((k : ℝ) + 2) : ℂ)
      have hpts_inj : Function.Injective (fun k : ℕ ↦
          z₀ (Fin.last m) + (r / ((k : ℝ) + 2) : ℂ)) := fun k₁ k₂ heq ↦ by
        have h1 : ((r / ((k₁ : ℝ) + 2) - r / ((k₂ : ℝ) + 2) : ℝ) : ℂ) = 0 := by
          push_cast; linear_combination heq
        have h2 : r / ((k₁ : ℝ) + 2) = r / ((k₂ : ℝ) + 2) :=
          sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h1)
        have h3 : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 :=
          mul_left_cancel₀ hr_pos.ne'
            ((div_eq_div_iff (by positivity) (by positivity)).mp h2 |>.symm)
        exact Nat.cast_injective (add_right_cancel h3)
      have hpts_sub : pts ⊆ ((mvPolyLastEval F z').roots.toFinset : Set ℂ) := by
        rintro _ ⟨k, rfl⟩
        refine Multiset.mem_toFinset.mpr ((mem_roots hne0).mpr ?_)
        rw [Polynomial.IsRoot.def, eval_mvPolyLastEval]
        refine hF _ (hr_ball ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        have : ((r / ((k : ℝ) + 2) : ℂ)) = ((r / ((k : ℝ) + 2) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_of_nonneg (by positivity)]
        exact div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ((Set.infinite_range_of_injective hpts_inj).mono hpts_sub).not_finite
        (Finset.finite_toSet _)
    let Q := MvPolynomial.finSuccEquiv' ℂ (Fin.last m) F
    have hcoeff0 : ∀ (d : ℕ) (z' : Fin m → ℂ), MvPolynomial.eval z' (Q.coeff d) = 0 := by
      intro d z'
      refine mvPoly_eq_zero_of_eqOn_open m (Q.coeff d) U' hU'_open
        ⟨Fin.init z₀, by simpa [U', Fin.snoc_init_self] using hz₀⟩ (fun w' hw' ↦ ?_) z'
      have hc : MvPolynomial.eval w' (Q.coeff d) = (mvPolyLastEval F w').coeff d := by
        simp [mvPolyLastEval, Q, Polynomial.coeff_map]
      rw [hc, hslice0 w' hw', Polynomial.coeff_zero]
    have hlast_zero : mvPolyLastEval F (Fin.init z) = 0 := by
      ext d; simp [mvPolyLastEval, Q, Polynomial.coeff_map, hcoeff0 d (Fin.init z)]
    have hev := congr_arg (Polynomial.eval (z (Fin.last m))) hlast_zero
    rw [eval_mvPolyLastEval, Fin.snoc_init_self, Polynomial.eval_zero] at hev; exact hev

private lemma reduce_uhp_poles_rational {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) (Q : Fin n → ℂ[X]) (hQ : ∀ k : Fin n, Q k ≠ 0)
    (hhol : DifferentiableOn ℂ (evalRat P Q) (Complex.imagTubeDomain (Complex.firstOctant n))) :
    ∃ (P' : MvPolynomial (Fin n) ℂ) (Q' : Fin n → ℂ[X]),
      (∀ k : Fin n, Q' k ≠ 0) ∧
      (∀ k : Fin n, ∀ a ∈ (Q' k).roots, a.im ≤ 0) ∧
      (∀ z ∈ Complex.imagTubeDomain (Complex.firstOctant n), evalRat P' Q' z = evalRat P Q z) ∧
      (∀ x : Fin n → ℝ,
        evalRat P' Q' (fun k ↦ (x k : ℂ)) = evalRat P Q (fun k ↦ (x k : ℂ))) := by
  generalize hN : ∑ k : Fin n, (Q k).natDegree = N
  induction N generalizing P Q with
  | zero =>
    refine ⟨P, Q, hQ, fun k a ha ↦ ?_, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    have hdk0 : (Q k).natDegree = 0 := (Finset.sum_eq_zero_iff.mp hN) k (Finset.mem_univ k)
    have hcard0 : (Q k).roots.card = 0 :=
      le_antisymm ((Polynomial.card_roots' (Q k)).trans_eq hdk0) (Nat.zero_le _)
    rw [Multiset.card_eq_zero.mp hcard0] at ha; simp at ha
  | succ N ih =>
    by_cases hall : ∀ k : Fin n, ∀ a ∈ (Q k).roots, a.im ≤ 0
    · exact ⟨P, Q, hQ, hall, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    push Not at hall; obtain ⟨k₀, a, ha_mem, ha_im⟩ := hall
    cases n with
    | zero => exact Fin.elim0 k₀
    | succ m =>
      have hQa : (Q k₀).eval a = 0 := (mem_roots (hQ k₀)).mp ha_mem
      obtain ⟨Q_rem, hQk₀_eq⟩ := dvd_iff_isRoot.mpr hQa
      have hQ_rem_ne : Q_rem ≠ 0 := fun h0 ↦ hQ k₀ (by rw [hQk₀_eq, h0, mul_zero])
      let Q₁ : Fin (m + 1) → ℂ[X] := Function.update Q k₀ Q_rem
      have hQ₁_ne : ∀ k : Fin (m + 1), Q₁ k ≠ 0 := fun k ↦ by
        dsimp [Q₁]; by_cases hk : k = k₀ <;> simp [hk, hQ_rem_ne, hQ k]
      have htend_zero : ∀ {v : Fin (m + 1) → ℂ} {u : ℕ → Fin (m + 1) → ℂ},
          v ∈ Complex.imagTubeDomain (Complex.firstOctant (m + 1)) → v k₀ = a →
          Tendsto u atTop (𝓝 v) → Tendsto (fun j : ℕ ↦ evalRat P Q (u j)) atTop (𝓝 0) := by
        intro v u hv hvk hu
        have hRv : evalRat P Q v = 0 := by
          dsimp [evalRat]
          rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hvk, hQa]), div_zero]
        rw [← hRv]
        exact ((hhol.continuousOn v hv).continuousAt
          ((Complex.isOpen_imagTubeDomain (Complex.isOpen_firstOctant (m + 1))).mem_nhds
            hv)).tendsto.comp hu
      have hvanish_tube : ∀ v ∈ Complex.imagTubeDomain (Complex.firstOctant (m + 1)),
          v k₀ = a → MvPolynomial.eval v P = 0 := by
        intro v hv hvk
        choose s_coord hs_lim _ hs_ne _ using fun k : Fin (m + 1) ↦
          exists_seq_avoiding (v k) (hQ k) (hQ k)
        let seq : ℕ → Fin (m + 1) → ℂ := fun j k ↦ s_coord k j
        have hseq_lim : Tendsto seq atTop (𝓝 v) := tendsto_pi_nhds.mpr hs_lim
        have hmul_eq : ∀ j : ℕ, MvPolynomial.eval (seq j) P =
            evalRat P Q (seq j) * ∏ k : Fin (m + 1), (Q k).eval (seq j k) := fun j ↦
          (div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hs_ne k j)).symm
        have hlim_P0 : Tendsto (fun j : ℕ ↦ MvPolynomial.eval (seq j) P) atTop (𝓝 0) := by
          simp_rw [hmul_eq]
          simpa using (htend_zero hv hvk hseq_lim).mul
            (tendsto_finset_prod' Finset.univ fun k _ ↦
              ((Q k).continuous.tendsto (v k)).comp (hs_lim k))
        exact tendsto_nhds_unique
          (((MvPolynomial.differentiable_eval (𝕜 := ℂ) P).continuous.tendsto v).comp hseq_lim)
          hlim_P0
      have hvanish : ∀ u : Fin (m + 1) → ℂ, u k₀ = a → MvPolynomial.eval u P = 0 := by
        intro u huk
        let P_sub : MvPolynomial (Fin (m + 1)) ℂ :=
          MvPolynomial.aeval (Function.update MvPolynomial.X k₀ (MvPolynomial.C a)) P
        have hP_sub_eval : ∀ z : Fin (m + 1) → ℂ,
            MvPolynomial.eval z P_sub = MvPolynomial.eval (Function.update z k₀ a) P := fun z ↦ by
          rw [eval_aeval_mvPoly]; refine congr_arg (fun w ↦ MvPolynomial.eval w P) ?_
          ext i; by_cases hik : i = k₀ <;> simp [hik]
        rw [← (by rw [← huk]; exact Function.update_eq_self k₀ u : Function.update u k₀ a = u),
          ← hP_sub_eval u]
        refine mvPoly_eq_zero_of_eqOn_open (m + 1) P_sub
          (Complex.imagTubeDomain (Complex.firstOctant (m + 1)))
          (Complex.isOpen_imagTubeDomain (Complex.isOpen_firstOctant (m + 1)))
          ⟨fun _ ↦ Complex.I, Complex.mem_imagTubeDomain_iff.mpr
            (Complex.mem_firstOctant_iff.mpr fun _ ↦ by simp)⟩ (fun v hv ↦ ?_) u
        rw [hP_sub_eval v]
        refine hvanish_tube (Function.update v k₀ a) ?_ (Function.update_self k₀ a v)
        rw [Complex.mem_imagTubeDomain_iff, Complex.mem_firstOctant_iff]
        intro i; by_cases hik : i = k₀
        · subst hik; simp [ha_im]
        · rw [Function.update_of_ne hik]
          exact Complex.mem_firstOctant_iff.mp ((Complex.mem_imagTubeDomain_iff (z := v)).mp hv) i
      obtain ⟨P₁, hP_eq⟩ := mvPolynomial_factor_linear P k₀ a hvanish
      have hdeg₁ : ∑ k : Fin (m + 1), (Q₁ k).natDegree = N := by
        have hsum_eq : ∑ k : Fin (m + 1), (Q k).natDegree =
            (∑ k : Fin (m + 1), (Q₁ k).natDegree) + 1 := by
          rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (Q k).natDegree) (Finset.mem_univ k₀),
            ← Finset.add_sum_erase Finset.univ (fun k ↦ (Q₁ k).natDegree) (Finset.mem_univ k₀)]
          have herase : ∑ k ∈ Finset.univ.erase k₀, (Q k).natDegree =
              ∑ k ∈ Finset.univ.erase k₀, (Q₁ k).natDegree := Finset.sum_congr rfl fun k hk ↦ by
            simp [Q₁, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          have hk₀_deg : (Q k₀).natDegree = (Q₁ k₀).natDegree + 1 := by
            simp only [Q₁, Function.update_self]
            rw [hQk₀_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ_rem_ne,
              Polynomial.natDegree_X_sub_C, add_comm]
          omega
        omega
      have hcongr_off : ∀ z : Fin (m + 1) → ℂ, z k₀ ≠ a → evalRat P₁ Q₁ z = evalRat P Q z := by
        intro z hza
        have hnum : MvPolynomial.eval z P = (z k₀ - a) * MvPolynomial.eval z P₁ := by
          rw [hP_eq, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        have hden : (∏ k : Fin (m + 1), (Q k).eval (z k)) =
            (z k₀ - a) * ∏ k : Fin (m + 1), (Q₁ k).eval (z k) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (Q k).eval (z k)) (Finset.mem_univ k₀),
            ← Finset.mul_prod_erase Finset.univ (fun k ↦ (Q₁ k).eval (z k)) (Finset.mem_univ k₀)]
          have herase : ∏ k ∈ Finset.univ.erase k₀, (Q k).eval (z k) =
              ∏ k ∈ Finset.univ.erase k₀, (Q₁ k).eval (z k) := Finset.prod_congr rfl fun k hk ↦ by
            simp [Q₁, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          simp only [Q₁, Function.update_self]
          rw [hQk₀_eq, eval_mul, eval_sub, eval_X, eval_C, herase]; ring
        dsimp only [evalRat]; rw [hnum, hden, mul_div_mul_left _ _ (sub_ne_zero.mpr hza)]
      have hcongr_all : ∀ z ∈ Complex.imagTubeDomain (Complex.firstOctant (m + 1)),
          evalRat P₁ Q₁ z = evalRat P Q z := by
        intro z hz; by_cases hza : z k₀ = a
        · have hfz0 : evalRat P Q z = 0 := by
            dsimp [evalRat]
            rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hza, hQa]), div_zero]
          rw [hfz0]
          let A : ℂ[X] := (MvPolynomial.finSuccEquiv' ℂ k₀ P₁).map
            (MvPolynomial.eval₂Hom (RingHom.id ℂ) (Fin.removeNth k₀ z))
          let B : ℂ[X] := Polynomial.C (∏ k ∈ Finset.univ.erase k₀, (Q k).eval (z k)) * Q_rem
          have hslice_eq : ∀ w : ℂ,
              evalRat P₁ Q₁ (Function.update z k₀ w) = A.eval w / B.eval w := by
            intro w; dsimp only [evalRat, A]; rw [MvPolynomial.polynomial_eval_map_finSuccEquiv']
            have hupd_ins : Fin.insertNth k₀ w (Fin.removeNth k₀ z) = Function.update z k₀ w := by
              ext i; obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove k₀ i <;>
                simp [Fin.removeNth_apply]
            rw [hupd_ins]; congr 1
            rw [← Finset.mul_prod_erase Finset.univ
              (fun k ↦ (Q₁ k).eval ((Function.update z k₀ w) k)) (Finset.mem_univ k₀)]
            have herase : ∏ k ∈ Finset.univ.erase k₀,
                (Q₁ k).eval ((Function.update z k₀ w) k) =
                ∏ k ∈ Finset.univ.erase k₀, (Q k).eval (z k) := Finset.prod_congr rfl fun k hk ↦ by
              simp [Q₁, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
            simp only [B, Q₁, Function.update_self, eval_mul, eval_C, herase]; ring
          have hf₁z_eq : evalRat P₁ Q₁ z = A.eval a / B.eval a := by
            have h := hslice_eq a
            rwa [(by rw [← hza]; exact Function.update_eq_self k₀ z : Function.update z k₀ a = z)]
              at h
          rw [hf₁z_eq]; by_cases hB0 : B = 0
          · simp [hB0]
          · let D₁ : ℂ[X] := EuclideanDomain.gcd A B
            have hD₁ : D₁ ≠ 0 := fun h0 ↦ hB0 ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
            let A₁ : ℂ[X] := A / D₁; let B₁ : ℂ[X] := B / D₁
            have hA_eq : A = D₁ * A₁ :=
              (EuclideanDomain.mul_div_cancel' hD₁ (EuclideanDomain.gcd_dvd_left A B)).symm
            have hB_eq : B = D₁ * B₁ :=
              (EuclideanDomain.mul_div_cancel' hD₁ (EuclideanDomain.gcd_dvd_right A B)).symm
            have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ hB0 (by rw [hB_eq, h0, mul_zero])
            obtain ⟨seq, hlim_seq, hseq_ne, hD₁_seq, hB₁_seq⟩ := exists_seq_avoiding a hD₁ hB₁_ne
            have hupd_tend : Tendsto (fun j : ℕ ↦ Function.update z k₀ (seq j)) atTop (𝓝 z) := by
              refine tendsto_pi_nhds.mpr fun k ↦ ?_
              by_cases hk : k = k₀
              · subst hk; simpa [hza] using hlim_seq
              · simp [hk]
            have hlim_f := htend_zero hz hza hupd_tend
            have hB₁a_ne : B₁.eval a ≠ 0 := by
              intro hB₁a; have hA₁a : A₁.eval a ≠ 0 := fun h0 ↦ by
                have h1 := congr_arg (eval a) (bezout_div_gcd hD₁)
                rw [eval_add, eval_mul, eval_mul, eval_one] at h1
                change eval a (EuclideanDomain.gcdA A B) * eval a A₁ +
                  eval a (EuclideanDomain.gcdB A B) * eval a B₁ = 1 at h1
                rw [h0, hB₁a, mul_zero, mul_zero, add_zero] at h1; exact zero_ne_one h1
              have hprod_eq : ∀ j : ℕ, A₁.eval (seq j) =
                  B₁.eval (seq j) * evalRat P Q (Function.update z k₀ (seq j)) := fun j ↦ by
                rw [← hcongr_off (Function.update z k₀ (seq j)) (by simpa using hseq_ne j),
                  hslice_eq (seq j), hA_eq, hB_eq, eval_mul, eval_mul,
                  mul_div_mul_left _ _ (hD₁_seq j), mul_div_cancel₀ _ (hB₁_seq j)]
              have hlim2 : Tendsto (fun j : ℕ ↦ A₁.eval (seq j)) atTop (𝓝 0) := by
                simp_rw [hprod_eq]
                have hB₁_lim : Tendsto (fun j : ℕ ↦ B₁.eval (seq j)) atTop (𝓝 0) := by
                  rw [← hB₁a]; exact (B₁.continuous.tendsto a).comp hlim_seq
                simpa using hB₁_lim.mul hlim_f
              exact hA₁a (tendsto_nhds_unique ((A₁.continuous.tendsto a).comp hlim_seq) hlim2)
            by_cases hBa : B.eval a = 0
            · have hD₁a : D₁.eval a = 0 := by
                rw [hB_eq, eval_mul, mul_eq_zero] at hBa; exact hBa.resolve_right hB₁a_ne
              have hAa : A.eval a = 0 := by rw [hA_eq, eval_mul, hD₁a, zero_mul]
              simp [hAa]
            · have hlim1 : Tendsto (fun j : ℕ ↦ A.eval (seq j) / B.eval (seq j)) atTop
                  (𝓝 (A.eval a / B.eval a)) :=
                ((A.continuous.continuousAt).div (B.continuous.continuousAt) hBa).tendsto.comp
                  hlim_seq
              have hlim2 : Tendsto (fun j : ℕ ↦ A.eval (seq j) / B.eval (seq j)) atTop (𝓝 0) := by
                have hcongr_m : (fun j : ℕ ↦ A.eval (seq j) / B.eval (seq j)) =
                    fun j : ℕ ↦ evalRat P Q (Function.update z k₀ (seq j)) := funext fun j ↦ by
                  rw [← hslice_eq (seq j),
                    hcongr_off (Function.update z k₀ (seq j)) (by simpa using hseq_ne j)]
                rwa [hcongr_m]
              exact tendsto_nhds_unique hlim1 hlim2
        · exact hcongr_off z hza
      obtain ⟨P', Q', hQ', hroots', htube', hreal'⟩ :=
        ih P₁ Q₁ hQ₁_ne (hhol.congr hcongr_all) hdeg₁
      refine ⟨P', Q', hQ', hroots', fun z hz ↦ (htube' z hz).trans (hcongr_all z hz), fun x ↦ ?_⟩
      have hx_ne : (x k₀ : ℂ) ≠ a := fun h ↦ by
        have him := congr_arg Complex.im h; simp at him; linarith
      exact (hreal' x).trans (hcongr_off (fun k ↦ (x k : ℂ)) hx_ne)

private lemma finite_ofReal_roots {Q₀ : ℂ[X]} (hQ₀ : Q₀ ≠ 0) :
    ({r : ℝ | Q₀.eval (r : ℂ) = 0}).Finite := by
  have hsub : {r : ℝ | Q₀.eval (r : ℂ) = 0} ⊆
      (fun a : ℂ ↦ a.re) '' (Q₀.roots.toFinset : Set ℂ) := fun r hr ↦
    ⟨(r : ℂ), Multiset.mem_toFinset.mpr ((mem_roots hQ₀).mpr hr), by simp⟩
  exact (Finset.finite_toSet _).image _ |>.subset hsub

private lemma ae_eval_ofReal_ne_zero {Q₀ : ℂ[X]} (hQ₀ : Q₀ ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, Q₀.eval (t : ℂ) ≠ 0 :=
  compl_mem_ae_iff.mpr ((finite_ofReal_roots hQ₀).measure_zero volume)

private lemma measureZero_coord_root {k : ℕ} (j : Fin k) {Q₀ : ℂ[X]} (hQ₀ : Q₀ ≠ 0) :
    volume {x : Fin k → ℝ | Q₀.eval (x j : ℂ) = 0} = 0 := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m =>
    let ej := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
    have hej_mp : MeasurePreserving ej volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
    have hsub : {x : Fin (m + 1) → ℝ | Q₀.eval (x j : ℂ) = 0} ⊆
        ej ⁻¹' ({r : ℝ | Q₀.eval (r : ℂ) = 0} ×ˢ Set.univ) := fun x hx ↦
      Set.mem_preimage.mpr (Set.mem_prod.mpr
        ⟨by simpa [ej, MeasurableEquiv.piFinSuccAbove_apply] using hx, Set.mem_univ _⟩)
    refine measure_mono_null hsub ?_
    rw [hej_mp.measure_preimage
      (((finite_ofReal_roots hQ₀).measurableSet.prod MeasurableSet.univ).nullMeasurableSet),
      Measure.prod_prod, (finite_ofReal_roots hQ₀).measure_zero volume, zero_mul]

private lemma oneD_real_slice_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {P₁ Q₁ : ℂ[X]} (hQ₁ : Q₁ ≠ 0) (hroots : ∀ a ∈ Q₁.roots, a.im ≤ 0)
    (hint : Integrable (fun t : ℝ ↦ ‖P₁.eval (t : ℂ) / Q₁.eval (t : ℂ)‖ ^ p) volume)
    {y_last : ℝ} (hy_last : 0 < y_last) :
    Integrable (fun t : ℝ ↦
      ‖P₁.eval ((t : ℂ) + (y_last : ℂ) * Complex.I) /
        Q₁.eval ((t : ℂ) + (y_last : ℂ) * Complex.I)‖ ^ p) volume ∧
    (∫ t : ℝ, ‖P₁.eval ((t : ℂ) + (y_last : ℂ) * Complex.I) /
      Q₁.eval ((t : ℂ) + (y_last : ℂ) * Complex.I)‖ ^ p) ≤
      ∫ t : ℝ, ‖P₁.eval (t : ℂ) / Q₁.eval (t : ℂ)‖ ^ p := by
  have hhol : DifferentiableOn ℂ (fun w : ℂ ↦ P₁.eval w / Q₁.eval w) {w : ℂ | 0 < w.im} :=
    (poly_differentiable P₁).differentiableOn.div (poly_differentiable Q₁).differentiableOn
      fun w hw h0 ↦ absurd (hroots w ((mem_roots hQ₁).mpr h0)) (not_le.mpr hw)
  have hth := isTubeHardy_oneD_of_rational hp0 hp1 P₁ Q₁ hQ₁ hhol hint
  have hcont_ae : ∀ᵐ u : Fin 1 → ℝ ∂volume,
      ContinuousAt (fun z : Fin 1 → ℂ ↦ P₁.eval (z 0) / Q₁.eval (z 0))
        (fun k : Fin 1 ↦ (u k : ℂ)) := by
    have h0 : ∀ᵐ u : Fin 1 → ℝ ∂volume, Q₁.eval (u 0 : ℂ) ≠ 0 := by
      have hset : {a : Fin 1 → ℝ | ¬Q₁.eval (a 0 : ℂ) ≠ 0} =
          {x : Fin 1 → ℝ | Q₁.eval (x 0 : ℂ) = 0} := by ext a; exact not_not
      rw [ae_iff, hset]; exact measureZero_coord_root (0 : Fin 1) hQ₁
    exact h0.mono fun u hu ↦
      ((P₁.continuous.comp (continuous_apply 0)).continuousAt).div
        ((Q₁.continuous.comp (continuous_apply 0)).continuousAt) hu
  let y₁ : Fin 1 → ℝ := fun _ ↦ y_last
  have hy₁ : y₁ ∈ Complex.firstOctant 1 := Complex.mem_firstOctant_iff.mpr fun _ ↦ hy_last
  have h1 := integrable_tubeSlice_norm_rpow hp0 hth.1.continuousOn hy₁
    ((tubeHardyLIntegral_le_tubeHardyNormPow _ hy₁).trans_lt hth.2)
  have h2 := tubeSliceIntegral_le_real_of_isTubeHardy hp0 hth hcont_ae y₁ hy₁
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
  refine ⟨((hmp.integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mpr h1).congr
    (Eventually.of_forall fun t ↦ by
      simp [Complex.tubeSlice_apply, Complex.tubePoint_apply, y₁]), ?_⟩
  have h_lhs : (∫ u : Fin 1 → ℝ,
      ‖Complex.tubeSlice (fun u : Fin 1 → ℂ ↦ P₁.eval (u 0) / Q₁.eval (u 0)) y₁ u‖ ^ p) =
      ∫ t : ℝ, ‖P₁.eval ((t : ℂ) + (y_last : ℂ) * Complex.I) /
        Q₁.eval ((t : ℂ) + (y_last : ℂ) * Complex.I)‖ ^ p :=
    (hmp.integral_comp' (g := fun u : Fin 1 → ℝ ↦
      ‖Complex.tubeSlice (fun u : Fin 1 → ℂ ↦ P₁.eval (u 0) / Q₁.eval (u 0)) y₁ u‖ ^ p)).symm
  have h_rhs : (∫ u : Fin 1 → ℝ,
      ‖P₁.eval ((fun _ : Fin 1 ↦ (u 0 : ℂ)) 0) / Q₁.eval ((fun _ : Fin 1 ↦ (u 0 : ℂ)) 0)‖ ^ p) =
      ∫ t : ℝ, ‖P₁.eval (t : ℂ) / Q₁.eval (t : ℂ)‖ ^ p :=
    (hmp.integral_comp' (g := fun u : Fin 1 → ℝ ↦
      ‖P₁.eval (u 0 : ℂ) / Q₁.eval (u 0 : ℂ)‖ ^ p)).symm
  rw [← h_lhs, ← h_rhs]; exact h2

/-- **Lemma 3.1** (Deng–Li–Qian): if $0 < p < 1$ and $R(z) = P(z) / \prod_{k=1}^n Q_k(z_k)$ is
holomorphic on the first-octant tube $T_{\Gamma_{\sigma_1}}$ with $R \in L^p(\mathbb{R}^n)$, then
$R \in H^p(T_{\Gamma_{\sigma_1}})$. -/
theorem lemma_3_1 {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (P : MvPolynomial (Fin n) ℂ) (Q : Fin n → ℂ[X]) (hQ : ∀ k : Fin n, Q k ≠ 0)
    (hhol : DifferentiableOn ℂ
      (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P / ∏ k : Fin n, (Q k).eval (z k))
      (Complex.imagTubeDomain (Complex.firstOctant n)))
    (hint : Integrable
      (fun x : Fin n → ℝ ↦
        ‖MvPolynomial.eval (fun k ↦ (x k : ℂ)) P / ∏ k : Fin n, (Q k).eval (x k : ℂ)‖ ^ p)
      volume) :
    Complex.IsTubeHardy p (Complex.firstOctant n)
      (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P / ∏ k : Fin n, (Q k).eval (z k)) := by
  obtain ⟨P', Q', hQ', hroots', htube', hreal'⟩ := reduce_uhp_poles_rational P Q hQ hhol
  have hint' : Integrable (fun x : Fin n → ℝ ↦ ‖evalRat P' Q' (fun k ↦ (x k : ℂ))‖ ^ p) volume :=
    hint.congr (Eventually.of_forall fun x ↦ by
      dsimp only; exact congr_arg (fun c : ℂ ↦ ‖c‖ ^ p) (hreal' x).symm)
  suffices hmain : ∀ (m : ℕ) (P' : MvPolynomial (Fin m) ℂ) (Q' : Fin m → ℂ[X]),
      (∀ k : Fin m, Q' k ≠ 0) → (∀ k : Fin m, ∀ a ∈ (Q' k).roots, a.im ≤ 0) →
      Integrable (fun x : Fin m → ℝ ↦ ‖evalRat P' Q' (fun k ↦ (x k : ℂ))‖ ^ p) volume →
      Complex.IsTubeHardy p (Complex.firstOctant m) (evalRat P' Q') from
    (hmain n P' Q' hQ' hroots' hint').congr_imagTubeDomain htube'
  intro m; induction m with
  | zero =>
    intro P' Q' _ _ hint0
    refine (Complex.isTubeHardy_iff_exists_bound hp0).mpr ?_
    have hconst : evalRat P' Q' = fun _ ↦ MvPolynomial.eval 0 P' := by
      ext z; rw [Subsingleton.elim z 0]; simp [evalRat]
    refine ⟨by rw [hconst]; exact differentiableOn_const _,
      ∫ x : Fin 0 → ℝ, ‖evalRat P' Q' (fun k ↦ (x k : ℂ))‖ ^ p,
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p, fun y _ ↦ ?_⟩
    have heq : (fun x : Fin 0 → ℝ ↦ ‖Complex.tubeSlice (evalRat P' Q') 0 x‖ ^ p) =
        fun x : Fin 0 → ℝ ↦ ‖evalRat P' Q' (fun k ↦ (x k : ℂ))‖ ^ p := funext fun x ↦ by
      rw [Complex.tubeSlice_apply, Subsingleton.elim (Complex.tubePoint x 0) (fun k ↦ (x k : ℂ))]
    rw [Subsingleton.elim y 0, Complex.tubeSliceIntegral_def, heq]; exact ⟨hint0, le_rfl⟩
  | succ m ih =>
    cases m with
    | zero =>
      intro P' Q' hQ' hroots' hint1
      let P₁ : ℂ[X] := mvPolyLastEval P' Fin.elim0; let Q₁ : ℂ[X] := Q' 0
      have hrew : ∀ z : Fin 1 → ℂ, evalRat P' Q' z = P₁.eval (z 0) / Q₁.eval (z 0) := fun z ↦ by
        have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → ℂ) (z 0) = z := by ext i; fin_cases i; rfl
        simp only [evalRat, P₁, Q₁, eval_mvPolyLastEval, hsnoc, Fin.prod_univ_succ,
          Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      have hhol₁ : DifferentiableOn ℂ (fun w : ℂ ↦ P₁.eval w / Q₁.eval w) {w : ℂ | 0 < w.im} :=
        (poly_differentiable P₁).differentiableOn.div (poly_differentiable Q₁).differentiableOn
          fun w hw h0 ↦ absurd (hroots' 0 w ((mem_roots (hQ' 0)).mpr h0)) (not_le.mpr hw)
      have hint₁ : Integrable (fun x : ℝ ↦ ‖P₁.eval (x : ℂ) / Q₁.eval (x : ℂ)‖ ^ p) volume := by
        have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
        refine ((hmp.integrable_comp_emb
          (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mpr hint1).congr
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Function.comp_def]; rw [hrew]; rfl
      exact (isTubeHardy_oneD_of_rational hp0 hp1 P₁ Q₁ (hQ' 0) hhol₁ hint₁).congr_imagTubeDomain
        fun z _ ↦ (hrew z).symm
    | succ m =>
      let k := m + 1
      intro P' Q' hQ' hroots' hint_k1
      have hhol_k1 : DifferentiableOn ℂ (evalRat P' Q')
          (Complex.imagTubeDomain (Complex.firstOctant (k + 1))) := by
        have hnum_diff :
            DifferentiableOn ℂ (fun z : Fin (k + 1) → ℂ ↦ MvPolynomial.eval z P')
              (Complex.imagTubeDomain (Complex.firstOctant (k + 1))) :=
          (MvPolynomial.differentiable_eval (𝕜 := ℂ) P').differentiableOn
        have hden_diff : DifferentiableOn ℂ
            (fun z : Fin (k + 1) → ℂ ↦ ∏ i : Fin (k + 1), (Q' i).eval (z i))
            (Complex.imagTubeDomain (Complex.firstOctant (k + 1))) :=
          differentiableOn_finset_prod' Finset.univ fun i _ ↦
            ((poly_differentiable (Q' i)).comp (differentiable_apply i)).differentiableOn
        refine (hnum_diff.mul (hden_diff.inv fun z hz hprod0 ↦ ?_)).congr
          fun _ _ ↦ (div_eq_mul_inv _ _).symm
        obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
        have hzi : 0 < (z i).im :=
          Complex.mem_firstOctant_iff.mp ((Complex.mem_imagTubeDomain_iff (z := z)).mp hz) i
        exact absurd (hroots' i (z i) ((mem_roots (hQ' i)).mpr hi0)) (not_le.mpr hzi)
      refine (Complex.isTubeHardy_iff_exists_bound hp0).mpr
        ⟨hhol_k1, ∫ x : Fin (k + 1) → ℝ, ‖evalRat P' Q' (fun i ↦ (x i : ℂ))‖ ^ p,
          integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p, fun y hy ↦ ?_⟩
      have hy_pos : ∀ i : Fin (k + 1), 0 < y i := Complex.mem_firstOctant_iff.mp hy
      let y' : Fin k → ℝ := Fin.init y
      have hy'_mem : y' ∈ Complex.firstOctant k :=
        Complex.mem_firstOctant_iff.mpr fun j ↦ hy_pos j.castSucc
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
      have he_symm : ∀ q : ℝ × (Fin k → ℝ), e.symm q = Fin.snoc q.2 q.1 := fun q ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [e]
      have he_mp : MeasurePreserving e.symm (volume.prod volume) volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
          (Fin.last k)).symm
      have hint_prod : Integrable
          (fun q : ℝ × (Fin k → ℝ) ↦ ‖evalRat P' Q'
            (fun i : Fin (k + 1) ↦ ((Fin.snoc (α := fun _ ↦ ℝ) q.2 q.1) i : ℂ))‖ ^ p)
          (volume.prod volume) := by
        refine ((he_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_k1).congr
          (Eventually.of_forall fun q ↦ ?_)
        dsimp only [Function.comp_def]; rw [he_symm q]
      have hint_fub : ∫ x : Fin (k + 1) → ℝ, ‖evalRat P' Q' (fun i ↦ (x i : ℂ))‖ ^ p =
          ∫ t : ℝ, ∫ x' : Fin k → ℝ,
            ‖evalRat P' Q' (fun i : Fin (k + 1) ↦
              ((Fin.snoc (α := fun _ ↦ ℝ) x' t) i : ℂ))‖ ^ p := by
        rw [← he_mp.integral_comp' (g := fun x : Fin (k + 1) → ℝ ↦
          ‖evalRat P' Q' (fun i ↦ (x i : ℂ))‖ ^ p)]
        simp_rw [he_symm]; exact MeasureTheory.integral_prod _ hint_prod
      have hslice_t_ae : ∀ᵐ t : ℝ ∂volume,
          Integrable (fun x' : Fin k → ℝ ↦
            ‖evalRat P' Q' (Fin.snoc (Complex.tubePoint x' y') (t : ℂ))‖ ^ p) volume ∧
          (∫ x' : Fin k → ℝ, ‖evalRat P' Q' (Fin.snoc (Complex.tubePoint x' y') (t : ℂ))‖ ^ p) ≤
            ∫ x' : Fin k → ℝ, ‖evalRat P' Q' (fun i : Fin (k + 1) ↦
              ((Fin.snoc (α := fun _ ↦ ℝ) x' t) i : ℂ))‖ ^ p := by
        filter_upwards [hint_prod.prod_right_ae,
          ae_eval_ofReal_ne_zero (hQ' (Fin.last k))] with t hint_t hQt_ne
        let P_t : MvPolynomial (Fin k) ℂ :=
          MvPolynomial.C ((Q' (Fin.last k)).eval (t : ℂ))⁻¹ *
            ((MvPolynomial.finSuccEquiv' ℂ (Fin.last k) P').eval (MvPolynomial.C (t : ℂ)))
        let Q_t : Fin k → ℂ[X] := fun j ↦ Q' j.castSucc
        have hRt_eq : ∀ z' : Fin k → ℂ, evalRat P_t Q_t z' = evalRat P' Q' (Fin.snoc z' (t : ℂ)) :=
          fun z' ↦ by
            dsimp only [evalRat, P_t, Q_t]
            rw [map_mul, MvPolynomial.eval_C, MvPolynomial.polynomial_eval_finSuccEquiv',
              eval_aeval_mvPoly, Fin.prod_univ_castSucc (n := k), Fin.snoc_last]
            have harg : (fun i : Fin (k + 1) ↦ MvPolynomial.eval z'
                ((Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin k) ℂ) (Fin.last k)
                  (MvPolynomial.C (t : ℂ)) MvPolynomial.X) i)) = Fin.snoc z' (t : ℂ) := by
              ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
            rw [harg]; simp only [Fin.snoc_castSucc]; field_simp [hQt_ne]
        have hRt_int : Integrable
            (fun x' : Fin k → ℝ ↦ ‖evalRat P_t Q_t (fun j ↦ (x' j : ℂ))‖ ^ p) volume := by
          refine hint_t.congr (Eventually.of_forall fun x' ↦ ?_)
          dsimp only; rw [hRt_eq]; refine congr_arg (fun u ↦ ‖evalRat P' Q' u‖ ^ p) ?_
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [Fin.snoc_last, Fin.snoc_last]
          · simp only [Fin.snoc_castSucc]
        have hRt_th : Complex.IsTubeHardy p (Complex.firstOctant k)
            (fun z' : Fin k → ℂ ↦ evalRat P' Q' (Fin.snoc z' (t : ℂ))) :=
          (ih P_t Q_t (fun j ↦ hQ' j.castSucc) (fun j ↦ hroots' j.castSucc)
            hRt_int).congr_imagTubeDomain fun z' _ ↦ hRt_eq z'
        have hRt_cont_ae : ∀ᵐ x' : Fin k → ℝ ∂volume,
            ContinuousAt (fun z' : Fin k → ℂ ↦ evalRat P' Q' (Fin.snoc z' (t : ℂ)))
              (fun j ↦ (x' j : ℂ)) := by
          filter_upwards [ae_all_iff.mpr fun j ↦
            compl_mem_ae_iff.mpr (measureZero_coord_root j (hQ' j.castSucc))] with x' hx'
          rw [show (fun z' : Fin k → ℂ ↦ evalRat P' Q' (Fin.snoc z' (t : ℂ))) =
            evalRat P_t Q_t from funext fun z' ↦ (hRt_eq z').symm]
          refine ((MvPolynomial.differentiable_eval (𝕜 := ℂ) P_t).continuous.continuousAt).div
            (continuousAt_finset_prod' Finset.univ fun j _ ↦
              ((Q_t j).continuous.comp (continuous_apply j)).continuousAt)
            (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx' j)
        have h1 := integrable_tubeSlice_norm_rpow hp0 hRt_th.1.continuousOn hy'_mem
          ((tubeHardyLIntegral_le_tubeHardyNormPow _ hy'_mem).trans_lt hRt_th.2)
        have h2 := tubeSliceIntegral_le_real_of_isTubeHardy hp0 hRt_th hRt_cont_ae y' hy'_mem
        refine ⟨h1, h2.trans_eq ?_⟩
        congr 1; funext x'; refine congr_arg (fun u ↦ ‖evalRat P' Q' u‖ ^ p) ?_
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last, Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
      let G : ℝ × (Fin k → ℝ) → ℝ :=
        fun q ↦ ‖evalRat P' Q' (Fin.snoc (Complex.tubePoint q.2 y') (q.1 : ℂ))‖ ^ p
      have hG_meas : Measurable G := by
        have harg : Measurable (fun q : ℝ × (Fin k → ℝ) ↦
            Fin.snoc (α := fun _ ↦ ℂ) (Complex.tubePoint q.2 y') (q.1 : ℂ)) := by
          refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Fin.snoc_last]
            exact Complex.continuous_ofReal.measurable.comp measurable_fst
          · simp only [Fin.snoc_castSucc]
            exact (measurable_pi_apply j).comp
              ((Complex.continuous_tubePoint_left y').measurable.comp measurable_snd)
        exact (((measurable_evalRat P' Q').comp harg).norm).pow_const p
      have hG_prod_int : Integrable G (volume.prod volume) := by
        rw [MeasureTheory.integrable_prod_iff hG_meas.aestronglyMeasurable]
        have hG_asm : AEStronglyMeasurable (fun t : ℝ ↦ ∫ x' : Fin k → ℝ, G (t, x')) volume :=
          (MeasureTheory.StronglyMeasurable.integral_prod_right'
            hG_meas.stronglyMeasurable).aestronglyMeasurable
        have hG_int1 : Integrable (fun t : ℝ ↦ ∫ x' : Fin k → ℝ, G (t, x')) volume := by
          refine MeasureTheory.Integrable.mono' (f := fun t : ℝ ↦ ∫ x' : Fin k → ℝ, G (t, x'))
            hint_prod.integral_prod_left hG_asm ?_
          filter_upwards [hslice_t_ae] with t ht
          rw [Real.norm_of_nonneg (integral_nonneg fun x' ↦ Real.rpow_nonneg (norm_nonneg _) p)]
          simpa [G, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] using ht.2
        have hG_norm : (fun t : ℝ ↦ ∫ x' : Fin k → ℝ, ‖G (t, x')‖) =
            fun t : ℝ ↦ ∫ x' : Fin k → ℝ, G (t, x') := funext fun t ↦ by
          congr 1; funext x'; exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
        exact ⟨hslice_t_ae.mono fun _ ht ↦ ht.1, hG_norm ▸ hG_int1⟩
      have hG_int_le : (∫ x' : Fin k → ℝ, ∫ t : ℝ, G (t, x')) ≤
          ∫ x : Fin (k + 1) → ℝ, ‖evalRat P' Q' (fun i ↦ (x i : ℂ))‖ ^ p := by
        rw [← MeasureTheory.integral_prod_symm _ hG_prod_int,
          MeasureTheory.integral_prod _ hG_prod_int, hint_fub]
        exact integral_mono_ae hG_prod_int.integral_prod_left hint_prod.integral_prod_left
          (hslice_t_ae.mono fun _ ht ↦ ht.2)
      have hslice_x'_ae : ∀ᵐ x' : Fin k → ℝ ∂volume,
          Integrable (fun t : ℝ ↦ ‖Complex.tubeSlice (evalRat P' Q') y (Fin.snoc x' t)‖ ^ p)
            volume ∧
          (∫ t : ℝ, ‖Complex.tubeSlice (evalRat P' Q') y (Fin.snoc x' t)‖ ^ p) ≤
            ∫ t : ℝ, G (t, x') := by
        filter_upwards [hG_prod_int.prod_left_ae] with x' hint_x'
        let c_x' : ℂ := ∏ j : Fin k, (Q' j.castSucc).eval (Complex.tubePoint x' y' j)
        have hcx'_ne : c_x' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by
          have hyj : 0 < (Complex.tubePoint x' y' j).im := by
            simp only [Complex.tubePoint_im, y', Fin.init_def]; exact hy_pos j.castSucc
          exact absurd (hroots' j.castSucc _ ((mem_roots (hQ' j.castSucc)).mpr h0))
            (not_le.mpr hyj)
        let P_x' : ℂ[X] := Polynomial.C c_x'⁻¹ * mvPolyLastEval P' (Complex.tubePoint x' y')
        have hRx'_eq : ∀ w : ℂ,
            P_x'.eval w / (Q' (Fin.last k)).eval w =
              evalRat P' Q' (Fin.snoc (Complex.tubePoint x' y') w) := fun w ↦ by
          dsimp only [evalRat, P_x']
          rw [eval_mul, eval_C, eval_mvPolyLastEval, Fin.prod_univ_castSucc (n := k), Fin.snoc_last]
          simp only [Fin.snoc_castSucc, c_x']; field_simp [hcx'_ne]
        obtain ⟨h1, h2⟩ := oneD_real_slice_bound hp0 hp1 (hQ' (Fin.last k))
          (hroots' (Fin.last k))
          (hint_x'.congr (Eventually.of_forall fun t ↦ by dsimp only [G]; rw [hRx'_eq]))
          (hy_pos (Fin.last k))
        have hpt_eq : ∀ t : ℝ,
            P_x'.eval ((t : ℂ) + (y (Fin.last k) : ℂ) * Complex.I) /
              (Q' (Fin.last k)).eval ((t : ℂ) + (y (Fin.last k) : ℂ) * Complex.I) =
            Complex.tubeSlice (evalRat P' Q') y (Fin.snoc x' t) := fun t ↦ by
          rw [hRx'_eq, Complex.tubeSlice_apply]; congr 1; ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
            simp [y', Complex.tubePoint_apply, Fin.init_def]
          rfl
        refine ⟨h1.congr (Eventually.of_forall fun t ↦ by dsimp only; rw [hpt_eq t]), ?_⟩
        have hlhs : (∫ t : ℝ, ‖Complex.tubeSlice (evalRat P' Q') y (Fin.snoc x' t)‖ ^ p) =
            ∫ t : ℝ, ‖P_x'.eval ((t : ℂ) + (y (Fin.last k) : ℂ) * Complex.I) /
              (Q' (Fin.last k)).eval ((t : ℂ) + (y (Fin.last k) : ℂ) * Complex.I)‖ ^ p := by
          congr 1; funext t; rw [hpt_eq t]
        have hrhs : (∫ t : ℝ, G (t, x')) =
            ∫ t : ℝ, ‖P_x'.eval (t : ℂ) / (Q' (Fin.last k)).eval (t : ℂ)‖ ^ p := by
          congr 1; funext t; dsimp only [G]; rw [hRx'_eq]
        rw [hlhs, hrhs]; exact h2
      let H : ℝ × (Fin k → ℝ) → ℝ :=
        fun q ↦ ‖Complex.tubeSlice (evalRat P' Q') y (Fin.snoc q.2 q.1)‖ ^ p
      have hH_meas : Measurable H := by
        have harg : Measurable (fun q : ℝ × (Fin k → ℝ) ↦
            Complex.tubePoint (Fin.snoc q.2 q.1) y) := by
          refine measurable_pi_iff.mpr fun i ↦ ?_
          simp only [Complex.tubePoint_apply]
          refine Measurable.add ?_ measurable_const
          refine Complex.continuous_ofReal.measurable.comp ?_
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa using measurable_fst
          · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_snd
        exact (((measurable_evalRat P' Q').comp harg).norm).pow_const p
      have hH_prod_int : Integrable H (volume.prod volume) := by
        rw [MeasureTheory.integrable_prod_iff' hH_meas.aestronglyMeasurable]
        have hH_asm : AEStronglyMeasurable (fun x' : Fin k → ℝ ↦ ∫ t : ℝ, H (t, x')) volume :=
          (MeasureTheory.StronglyMeasurable.integral_prod_left'
            hH_meas.stronglyMeasurable).aestronglyMeasurable
        have hH_int1 : Integrable (fun x' : Fin k → ℝ ↦ ∫ t : ℝ, H (t, x')) volume := by
          refine MeasureTheory.Integrable.mono' (f := fun x' : Fin k → ℝ ↦ ∫ t : ℝ, H (t, x'))
            hG_prod_int.integral_prod_right hH_asm ?_
          filter_upwards [hslice_x'_ae] with x' hx'
          rw [Real.norm_of_nonneg (integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg _) p)]
          simpa [H, G, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] using hx'.2
        have hH_norm : (fun x' : Fin k → ℝ ↦ ∫ t : ℝ, ‖H (t, x')‖) =
            fun x' : Fin k → ℝ ↦ ∫ t : ℝ, H (t, x') := funext fun x' ↦ by
          congr 1; funext t; exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
        exact ⟨hslice_x'_ae.mono fun _ hx' ↦ hx'.1, hH_norm ▸ hH_int1⟩
      have hslice_int : Integrable
          (fun x : Fin (k + 1) → ℝ ↦ ‖Complex.tubeSlice (evalRat P' Q') y x‖ ^ p) volume := by
        have h1 : Integrable (fun q : ℝ × (Fin k → ℝ) ↦
            ‖Complex.tubeSlice (evalRat P' Q') y (e.symm q)‖ ^ p) (volume.prod volume) :=
          hH_prod_int.congr (Eventually.of_forall fun q ↦ by simp [H, he_symm])
        simpa [Function.comp_def] using
          (he_mp.symm.integrable_comp_emb e.measurableEmbedding).mpr h1
      refine ⟨hslice_int, ?_⟩
      rw [Complex.tubeSliceIntegral_def,
        ← he_mp.integral_comp' (g := fun x : Fin (k + 1) → ℝ ↦
          ‖Complex.tubeSlice (evalRat P' Q') y x‖ ^ p)]
      have hH_eq : (∫ q : ℝ × (Fin k → ℝ),
          ‖Complex.tubeSlice (evalRat P' Q') y (e.symm q)‖ ^ p ∂(volume.prod volume)) =
          ∫ q : ℝ × (Fin k → ℝ), H q ∂(volume.prod volume) := by
        congr 1; funext q; simp [H, he_symm]
      rw [hH_eq, MeasureTheory.integral_prod_symm _ hH_prod_int]
      exact (integral_mono_ae hH_prod_int.integral_prod_right
        hG_prod_int.integral_prod_right (hslice_x'_ae.mono fun _ hx' ↦ hx'.2)).trans hG_int_le

/-- **Corollary 3.1** (Deng–Li–Qian): for every octant $\Gamma_\sigma$ ($\sigma \in \{\pm 1\}^n$),
if $0 < p < 1$ and $R(z) = P(z) / \prod_{k=1}^n Q_k(z_k)$ is holomorphic on $T_{\Gamma_\sigma}$
with $R \in L^p(\mathbb{R}^n)$, then $R \in H^p(T_{\Gamma_\sigma})$. -/
theorem corollary_3_1 {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (σ : Fin n → Bool)
    (P : MvPolynomial (Fin n) ℂ) (Q : Fin n → ℂ[X]) (hQ : ∀ k : Fin n, Q k ≠ 0)
    (hhol : DifferentiableOn ℂ
      (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P / ∏ k : Fin n, (Q k).eval (z k))
      (Complex.imagTubeDomain (Complex.octantCone σ)))
    (hint : Integrable
      (fun x : Fin n → ℝ ↦
        ‖MvPolynomial.eval (fun k ↦ (x k : ℂ)) P / ∏ k : Fin n, (Q k).eval (x k : ℂ)‖ ^ p)
      volume) :
    Complex.IsTubeHardy p (Complex.octantCone σ)
      (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P / ∏ k : Fin n, (Q k).eval (z k)) := by
  let P_σ : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (fun k ↦ MvPolynomial.C (Complex.octantSign (σ k) : ℂ) * MvPolynomial.X k) P
  let Q_σ : Fin n → ℂ[X] := fun k ↦
    (Q k).comp (Polynomial.C (Complex.octantSign (σ k) : ℂ) * Polynomial.X)
  have hrew : ∀ z : Fin n → ℂ, evalRat P_σ Q_σ z = evalRat P Q (Complex.octantReflect σ z) :=
    fun z ↦ by
      have hnum : MvPolynomial.eval z P_σ = MvPolynomial.eval (Complex.octantReflect σ z) P := by
        rw [eval_aeval_mvPoly]; refine congr_arg (fun u ↦ MvPolynomial.eval u P) ?_
        ext k; simp [Complex.octantReflect_apply]
      have hden : (∏ k : Fin n, (Q_σ k).eval (z k)) =
          ∏ k : Fin n, (Q k).eval (Complex.octantReflect σ z k) :=
        Finset.prod_congr rfl fun k _ ↦ by
          simp [Q_σ, Polynomial.eval_comp, Complex.octantReflect_apply]
      dsimp only [evalRat]; rw [hnum, hden]
  have hQ_σ : ∀ k : Fin n, Q_σ k ≠ 0 := fun k h0 ↦ hQ k <| by
    apply Polynomial.funext; intro w
    have hs_ne : (Complex.octantSign (σ k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.octantSign_ne_zero (σ k))
    have hev : (Q k).eval ((Complex.octantSign (σ k) : ℂ) *
        ((Complex.octantSign (σ k) : ℂ)⁻¹ * w)) =
        (0 : ℂ[X]).eval ((Complex.octantSign (σ k) : ℂ)⁻¹ * w) := by
      simpa [Q_σ] using congr_arg (Polynomial.eval ((Complex.octantSign (σ k) : ℂ)⁻¹ * w)) h0
    rw [mul_inv_cancel_left₀ hs_ne] at hev; simpa using hev
  have hhol_σ : DifferentiableOn ℂ (evalRat P_σ Q_σ)
      (Complex.imagTubeDomain (Complex.firstOctant n)) := by
    refine (hhol.comp (Complex.differentiable_octantReflect σ).differentiableOn fun z hz ↦ ?_).congr
      fun z _ ↦ hrew z
    have h1 : Complex.octantReflect σ (Complex.octantReflect σ z) ∈
        Complex.imagTubeDomain (Complex.firstOctant n) := by rwa [Complex.octantReflect_involutive]
    exact (Complex.octantReflect_mem_imagTubeDomain_firstOctant_iff σ
      (Complex.octantReflect σ z)).mp h1
  have hint_σ : Integrable
      (fun x : Fin n → ℝ ↦ ‖evalRat P_σ Q_σ (fun k ↦ (x k : ℂ))‖ ^ p) volume := by
    refine (((Complex.measurePreserving_octantRealReflect σ).integrable_comp_emb
      (Complex.octantRealReflectEquiv σ).measurableEmbedding).mpr hint).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]; rw [hrew]
    refine congr_arg (fun u ↦ ‖evalRat P Q u‖ ^ p) ?_
    ext k; simp [Complex.octantReflect_apply, Complex.octantRealReflectEquiv_apply]
  have h1 : Complex.IsTubeHardy p (Complex.octantCone σ)
      (fun z : Fin n → ℂ ↦ evalRat P Q (Complex.octantReflect σ (Complex.octantReflect σ z))) :=
    (Complex.isTubeHardy_comp_octantReflect_iff σ
      (fun z : Fin n → ℂ ↦ evalRat P Q (Complex.octantReflect σ z))).mpr
      ((lemma_3_1 hp0 hp1 P_σ Q_σ hQ_σ hhol_σ hint_σ).congr_imagTubeDomain fun z _ ↦ hrew z)
  exact h1.congr_imagTubeDomain fun z _ ↦ by
    dsimp only [evalRat]; simp only [Complex.octantReflect_involutive]

end MultiDRationalLemma31

end Papers.arxiv_1711_04918
