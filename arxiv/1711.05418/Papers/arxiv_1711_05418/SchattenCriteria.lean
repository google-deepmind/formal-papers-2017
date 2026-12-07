module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt

import PaperLib.Analysis.GammaRadonifying.SchattenAnalyticFamily
import PaperLib.Analysis.OperatorIdeal.PartialTrace
import PaperLib.Analysis.OperatorIdeal.RussoHausdorffYoung
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Schatten Class Criteria, Trace Identities, and Ky Fan Bounds

Operator-ideal preliminaries on complex Hilbert spaces for Fourier-like multipliers and
localization operators, proved under standard Lean axioms:
1. Trace-class criterion via orthonormal bases
   (`mem_traceClass_of_forall_hilbertBasis_summable_inner`,
   `mem_traceClass_of_forall_hilbertBasis_nat_summable_inner`), trace evaluation, and positive
   trace-norm identity.
2. Ky Fan nuclear norm bound (`nuclearENorm_le_of_forall_orthonormal_sum_inner`).
3. Hilbert–Schmidt criterion (`mem_schatten_two_of_summable_norm_sq`), $S_2$–$S_1$ trace identity,
   and Schatten monotonicity.

## Main declarations

* `Papers.arxiv_1711_05418.mem_traceClass_of_isPositive_of_summable_re_inner`,
  `Papers.arxiv_1711_05418.mem_traceClass_of_forall_hilbertBasis_summable_inner`,
  `Papers.arxiv_1711_05418.mem_traceClass_of_forall_hilbertBasis_nat_summable_inner`,
  `Papers.arxiv_1711_05418.operatorTrace_eq_tsum_of_forall_hilbertBasis_summable_inner`,
  `Papers.arxiv_1711_05418.nuclearENorm_le_of_forall_orthonormal_sum_inner`.
* `Papers.arxiv_1711_05418.mem_schatten_two_of_summable_norm_sq`,
  `Papers.arxiv_1711_05418.sq_toReal_gauge_schatten_two_eq_tsum`,
  `Papers.arxiv_1711_05418.operatorTrace_adjoint_comp_eq_sq_toReal_gauge_schatten_two`,
  `Papers.arxiv_1711_05418.mem_schatten_of_le`.

## Source correspondence

Formalized from S. Ghobber, *Fourier-like multipliers and applications for integral operators*
(`arXiv:1711.05418v1`), Section 2.2 (Propositions 2.1 and 2.2 at `main.tex:553-595`,
Equations `(2.1)`–`(2.6)`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

namespace Papers.arxiv_1711_05418

/-! ### 1. Trace-class criterion, positive trace identity, and Ky Fan nuclear norm bound -/


section TraceClassCriterion

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Positive trace-class criterion.** If `P : H →L[ℂ] H` is a positive operator on a complex
Hilbert space and `i ↦ Re ⟪b i, P (b i)⟫_ℂ` is summable for some Hilbert basis `b` of `H`, then
`P` is trace-class with nuclear gauge `ENNReal.ofReal (∑' i, Re ⟪b i, P (b i)⟫_ℂ)`. -/
theorem mem_traceClass_of_isPositive_of_summable_re_inner {ι : Type*} {P : H →L[ℂ] H}
    (hP : P.IsPositive) (b : HilbertBasis ι ℂ H)
    (hsum : Summable fun i ↦ RCLike.re ⟪b i, P (b i)⟫_ℂ) :
    P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ∧
      P.nuclearENorm = ENNReal.ofReal (∑' i, RCLike.re ⟪b i, P (b i)⟫_ℂ) := by
  let S : H →L[ℂ] H := CFC.sqrt P
  have hS_adj : adjoint S = S := isSelfAdjoint_iff'.mp (CFC.sqrt_nonneg P).isSelfAdjoint
  have hSS : S ∘L S = P := CFC.sqrt_mul_sqrt_self P (nonneg_iff_isPositive.2 hP)
  have hnorm_sq (i : ι) : ‖S (b i)‖ ^ 2 = RCLike.re ⟪b i, P (b i)⟫_ℂ := by
    rw [← show ⟪S (b i), S (b i)⟫_ℂ = ⟪b i, P (b i)⟫_ℂ by
      rw [← adjoint_inner_right, hS_adj, ← comp_apply, hSS], inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hS_hs : S.IsHilbertSchmidt := by
    rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top S b,
      hilbertSchmidtEnergy_ne_top_iff_summable]
    simpa only [hnorm_sq] using hsum
  have hP_mem :
      P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    hSS ▸ hS_hs.comp_mem_traceClass hS_hs
  refine ⟨hP_mem, ?_⟩
  rw [nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive hP hP_mem,
    ← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hP_mem b]
  congr 1
  change RCLike.reCLM (∑' i, ⟪b i, P (b i)⟫_ℂ) = ∑' i, RCLike.re ⟪b i, P (b i)⟫_ℂ
  rw [RCLike.reCLM.map_tsum (hasSummableDiagonalTrace_of_mem_traceClass hP_mem b)]; rfl

private noncomputable def orthogonalSumHilbertBasis {ι₁ ι₂ : Type*}
    (K : Submodule ℂ H) [CompleteSpace K]
    (b₁ : HilbertBasis ι₁ ℂ K) (b₂ : HilbertBasis ι₂ ℂ (Kᗮ : Submodule ℂ H)) :
    HilbertBasis (ι₁ ⊕ ι₂) ℂ H :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := Sum.elim (fun i ↦ (b₁ i : H)) (fun j ↦ (b₂ j : H)))
    (by
      classical
      rw [orthonormal_iff_ite]; rintro (i₁ | j₁) (i₂ | j₂)
      · simpa only [Sum.elim_inl, Submodule.coe_inner, Sum.inl.injEq] using
          orthonormal_iff_ite.mp b₁.orthonormal i₁ i₂
      · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact Submodule.inner_right_of_mem_orthogonal (b₁ i₁).2 (b₂ j₂).2
      · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        exact Submodule.inner_left_of_mem_orthogonal (b₁ i₂).2 (b₂ j₁).2
      · simpa only [Sum.elim_inr, Submodule.coe_inner, Sum.inr.injEq] using
          orthonormal_iff_ite.mp b₂.orthonormal j₁ j₂)
    (by
      rw [Submodule.eq_bot_iff]; intro x hx
      have h1 (i : ι₁) : ⟪(b₁ i : H), x⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      have h2 (j : ι₂) : ⟪(b₂ j : H), x⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      have hK_orth : x ∈ Kᗮ := by
        rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]; apply b₁.repr.injective; ext i
        rw [b₁.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply,
          Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, h1 i]
      have hK_orth2 : (⟨x, hK_orth⟩ : Kᗮ) = 0 := by
        apply b₂.repr.injective; ext j
        rw [b₂.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]; exact h2 j
      exact congrArg Subtype.val hK_orth2)

private theorem mem_traceClass_of_isSelfAdjoint_of_forall_hilbertBasis
    {B : H →L[ℂ] H} (hB : IsSelfAdjoint B)
    (hsum : ∀ {ι : Type u} (b : HilbertBasis ι ℂ H), Summable fun i ↦ ‖⟪b i, B (b i)⟫_ℂ‖) :
    B ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  let Bpos : H →L[ℂ] H := B⁺; let Bneg : H →L[ℂ] H := B⁻
  have hBpos_pos : Bpos.IsPositive := nonneg_iff_isPositive.mp (CFC.posPart_nonneg B)
  have hBneg_nonneg : (0 : H →L[ℂ] H) ≤ Bneg := CFC.negPart_nonneg B
  have hBneg_pos : Bneg.IsPositive := nonneg_iff_isPositive.mp hBneg_nonneg
  have hB_decomp : Bpos - Bneg = B := CFC.posPart_sub_negPart B hB
  let K : Submodule ℂ H := LinearMap.ker (Bpos : H →ₗ[ℂ] H)
  have : CompleteSpace K :=
    (isClosed_singleton.preimage Bpos.continuous : IsClosed (K : Set H)).completeSpace_coe
  have : CompleteSpace (Kᗮ : Submodule ℂ H) := K.isClosed_orthogonal.completeSpace_coe
  obtain ⟨ι₁, b₁, -⟩ := exists_hilbertBasis ℂ K
  obtain ⟨ι₂, b₂, -⟩ := exists_hilbertBasis ℂ (Kᗮ : Submodule ℂ H)
  let b : HilbertBasis (ι₁ ⊕ ι₂) ℂ H := orthogonalSumHilbertBasis K b₁ b₂
  have hb_inl (i : ι₁) : b (Sum.inl i) = (b₁ i : H) := by simp [b, orthogonalSumHilbertBasis]
  have hb_inr (j : ι₂) : b (Sum.inr j) = (b₂ j : H) := by simp [b, orthogonalSumHilbertBasis]
  have hBneg_on_Korth (y : Kᗮ) : Bneg y = 0 := by
    have hmul0 : Bpos ∘L Bneg = 0 := CFC.posPart_mul_negPart B
    have hmem : Bneg y ∈ K := by
      change Bpos (Bneg y) = 0; rw [← comp_apply, hmul0, zero_apply]
    have hSS : CFC.sqrt Bneg ∘L CFC.sqrt Bneg = Bneg := CFC.sqrt_mul_sqrt_self Bneg hBneg_nonneg
    have hnorm0 : ‖CFC.sqrt Bneg y‖ ^ 2 = 0 := by
      have h1 : ⟪CFC.sqrt Bneg y, CFC.sqrt Bneg y⟫_ℂ = 0 := by
        rw [← adjoint_inner_right, isSelfAdjoint_iff'.mp (CFC.sqrt_nonneg Bneg).isSelfAdjoint,
          ← comp_apply, hSS, Submodule.inner_left_of_mem_orthogonal hmem y.2]
      have h2 := congrArg RCLike.re h1; rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at h2; simpa using h2
    rw [← hSS, comp_apply, norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0), map_zero]
  have hBpos_summ : Summable fun k ↦ RCLike.re ⟪b k, Bpos (b k)⟫_ℂ :=
    Summable.of_nonneg_of_le (fun k ↦ hBpos_pos.re_inner_nonneg_right (b k)) (fun k ↦ by
      cases k with
      | inl i =>
        rw [hb_inl, show Bpos (b₁ i) = 0 from (b₁ i).2, inner_zero_right, map_zero]
        exact norm_nonneg _
      | inr j =>
        rw [hb_inr, show B (b₂ j) = Bpos (b₂ j) by
          rw [← hB_decomp, sub_apply, hBneg_on_Korth (b₂ j), sub_zero]]
        exact RCLike.re_le_norm _) (hsum b)
  have hBneg_summ : Summable fun k ↦ RCLike.re ⟪b k, Bneg (b k)⟫_ℂ :=
    Summable.of_nonneg_of_le (fun k ↦ hBneg_pos.re_inner_nonneg_right (b k)) (fun k ↦ by
      cases k with
      | inl i =>
        rw [hb_inl, show B (b₁ i) = -Bneg (b₁ i) by
          rw [← hB_decomp, sub_apply, show Bpos (b₁ i) = 0 from (b₁ i).2, zero_sub],
          inner_neg_right, norm_neg]
        exact RCLike.re_le_norm _
      | inr j =>
        rw [hb_inr, hBneg_on_Korth (b₂ j), inner_zero_right, map_zero]; exact norm_nonneg _)
      (hsum b)
  rw [← hB_decomp]
  exact Submodule.sub_mem _
    (mem_traceClass_of_isPositive_of_summable_re_inner hBpos_pos b hBpos_summ).1
    (mem_traceClass_of_isPositive_of_summable_re_inner hBneg_pos b hBneg_summ).1

/-- **Proposition 2.1 (`main.tex:553-568`, trace-class criterion via orthonormal bases).**
If a bounded linear operator `A : H →L[ℂ] H` on a complex Hilbert space satisfies
`Summable (fun i ↦ ‖⟪b i, A (b i)⟫_ℂ‖)` for every Hilbert basis `b : HilbertBasis ι ℂ H`
(with `ι` in the universe of `H`), then `A` belongs to the trace-class ideal `S₁`. -/
theorem mem_traceClass_of_forall_hilbertBasis_summable_inner {A : H →L[ℂ] H}
    (hsum : ∀ {ι : Type u} (b : HilbertBasis ι ℂ H), Summable fun i ↦ ‖⟪b i, A (b i)⟫_ℂ‖) :
    A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  let B : H →L[ℂ] H := ((2 : ℂ)⁻¹) • (A + adjoint A)
  let C : H →L[ℂ] H := ((2 * Complex.I : ℂ)⁻¹) • (A - adjoint A)
  have hB_sa : IsSelfAdjoint B := by
    rw [isSelfAdjoint_iff']
    simp only [B, map_smulₛₗ, map_add, adjoint_adjoint, RCLike.conj_inv, map_ofNat]; rw [add_comm]
  have hC_sa : IsSelfAdjoint C := by
    rw [isSelfAdjoint_iff']
    simp only [C, map_smulₛₗ, map_sub, adjoint_adjoint, RCLike.conj_inv, map_mul, map_ofNat,
      Complex.conj_I]
    ext x; simp only [smul_apply, sub_apply]
    rw [show (2 * -Complex.I)⁻¹ = -(2 * Complex.I)⁻¹ by rw [mul_neg, inv_neg],
      neg_smul, ← smul_neg, neg_sub]
  have hA_decomp : A = B + Complex.I • C := by
    ext x; simp only [B, C, add_apply, smul_apply, sub_apply]
    rw [smul_smul, show Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ by
      field_simp [Complex.I_ne_zero], ← smul_add,
      show A x + adjoint A x + (A x - adjoint A x) = (2 : ℂ) • A x by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have h_le (c ε : ℂ) (hc : ‖c‖ = (2 : ℝ)⁻¹) (hε : ‖ε‖ = 1) (x : H) :
      ‖⟪x, (c • (A + ε • adjoint A)) x⟫_ℂ‖ ≤ ‖⟪x, A x⟫_ℂ‖ := by
    rw [show ⟪x, (c • (A + ε • adjoint A)) x⟫_ℂ = c * (⟪x, A x⟫_ℂ + ε * star ⟪x, A x⟫_ℂ) by
      simp only [smul_apply, add_apply, inner_smul_right, inner_add_right, adjoint_inner_right,
        RCLike.star_def, inner_conj_symm], norm_mul, hc]
    calc (2 : ℝ)⁻¹ * ‖⟪x, A x⟫_ℂ + ε * star ⟪x, A x⟫_ℂ‖
        ≤ (2 : ℝ)⁻¹ * (‖⟪x, A x⟫_ℂ‖ + ‖ε * star ⟪x, A x⟫_ℂ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = ‖⟪x, A x⟫_ℂ‖ := by rw [norm_mul, hε, one_mul, norm_star]; ring
  rw [hA_decomp]
  refine Submodule.add_mem _ (mem_traceClass_of_isSelfAdjoint_of_forall_hilbertBasis hB_sa fun b ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ by
      simpa [B] using h_le (2 : ℂ)⁻¹ 1 (by norm_num) (by norm_num) (b i)) (hsum b))
    (Submodule.smul_mem _ Complex.I
      (mem_traceClass_of_isSelfAdjoint_of_forall_hilbertBasis hC_sa fun b ↦
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ by
          have hn : ‖(2 * Complex.I : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by
            rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
          simpa [C, sub_eq_add_neg] using h_le (2 * Complex.I : ℂ)⁻¹ (-1) hn (by simp) (b i))
          (hsum b)))

/-- **Proposition 2.1 (`main.tex:553-568`, separable infinite-dimensional trace-class criterion).**
On a separable infinite-dimensional complex Hilbert space `H`, if
`Summable (fun n ↦ ‖⟪b n, A (b n)⟫_ℂ‖)` for every `ℕ`-indexed orthonormal basis
`b : HilbertBasis ℕ ℂ H`, then `A` belongs to `S₁`. -/
theorem mem_traceClass_of_forall_hilbertBasis_nat_summable_inner [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) {A : H →L[ℂ] H}
    (hsum : ∀ b : HilbertBasis ℕ ℂ H, Summable fun n ↦ ‖⟪b n, A (b n)⟫_ℂ‖) :
    A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  classical
  refine mem_traceClass_of_forall_hilbertBasis_summable_inner fun {ι} b ↦ ?_
  have hcount : Countable ι := by
    have hdisj : Pairwise fun i j : ι ↦ Disjoint (Metric.ball (b i) (1 / 2))
        (Metric.ball (b j) (1 / 2)) := fun i j hij ↦ Metric.ball_disjoint_ball <| by
      rw [dist_eq_norm]
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
        simp; norm_num
      nlinarith [norm_nonneg (b i - b j)]
    exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
      (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  have hinf_ι : Infinite ι := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have htop : Submodule.span ℂ (Set.range b) = ⊤ :=
      (Submodule.isClosed_of_finiteDimensional
        (Submodule.span ℂ (Set.range b))).submodule_topologicalClosure_eq ▸ b.dense_span
    exact hinf (Module.Finite.equiv (LinearEquiv.ofTop _ htop))
  have : Encodable ι := Encodable.ofCountable ι
  let e : ι ≃ ℕ := (Denumerable.ofEncodableOfInfinite ι).eqv ι
  let bN : HilbertBasis ℕ ℂ H := HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) <| by
    rw [show Set.range (b ∘ e.symm) = Set.range b by
      rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ], b.dense_span]
  have hbN (n : ℕ) : bN n = b (e.symm n) := by simp [bN]
  refine ((e.summable_iff (f := fun n ↦ ‖⟪bN n, A (bN n)⟫_ℂ‖)).mpr (hsum bN)).congr fun i ↦ by
    simp [hbN]

/-- **Proposition 2.1 (Eq. `(2.2)`, `main.tex:558-561`, trace evaluation).** Under the hypothesis of
`mem_traceClass_of_forall_hilbertBasis_summable_inner`, the canonical operator trace equals the
diagonal sum `∑' i, ⟪b i, A (b i)⟫_ℂ` in every Hilbert basis `b` of `H`. -/
theorem operatorTrace_eq_tsum_of_forall_hilbertBasis_summable_inner {A : H →L[ℂ] H}
    (hsum : ∀ {ι : Type u} (b : HilbertBasis ι ℂ H), Summable fun i ↦ ‖⟪b i, A (b i)⟫_ℂ‖)
    {κ : Type*} (b : HilbertBasis κ ℂ H) :
    A.operatorTrace = ∑' i, ⟪b i, A (b i)⟫_ℂ :=
  (tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (mem_traceClass_of_forall_hilbertBasis_summable_inner hsum) b).symm

/-- **Proposition 2.1 (Eq. `(2.3)`, `main.tex:562-568`).** For a positive trace-class endomorphism
`A : H →L[ℂ] H`, the real trace-class norm equals `Re A.operatorTrace`. -/
theorem toReal_nuclearENorm_eq_re_operatorTrace_of_isPositive {A : H →L[ℂ] H}
    (hpos : A.IsPositive)
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    A.nuclearENorm.toReal = RCLike.re A.operatorTrace := by
  rw [nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive hpos hA,
    ENNReal.toReal_ofReal (re_operatorTrace_nonneg_of_isPositive hpos hA)]

/-- For a positive trace-class endomorphism `A : H →L[ℂ] H`, the complex canonical operator trace
equals the real trace-class norm cast to `ℂ`. -/
theorem operatorTrace_eq_ofReal_toReal_nuclearENorm_of_isPositive {A : H →L[ℂ] H}
    (hpos : A.IsPositive)
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    A.operatorTrace = (A.nuclearENorm.toReal : ℂ) := by
  have hstar : star A.operatorTrace = A.operatorTrace := by
    rw [← operatorTrace_adjoint, isSelfAdjoint_iff'.mp hpos.isSelfAdjoint]
  rw [toReal_nuclearENorm_eq_re_operatorTrace_of_isPositive hpos hA]
  exact (RCLike.conj_eq_iff_re.mp hstar).symm

omit [CompleteSpace H] in
/-- Finite-rank property of `U.starProjection ∘L A ∘L V.starProjection` for finite-dimensional
subspaces `U` and `V`. -/
theorem hasFiniteRange_starProjection_comp (U : Submodule ℂ H) [FiniteDimensional ℂ U]
    (A : H →L[ℂ] H) (V : Submodule ℂ H) [FiniteDimensional ℂ V] :
    ((U.starProjection ∘L A ∘L V.starProjection : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg]
  have hle : LinearMap.range
      ((U.starProjection ∘L A ∘L V.starProjection : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ U := by
    rintro _ ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem U _
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

omit [CompleteSpace H] in
/-- Evaluation of a finite singular-value sum on one of its right orthonormal vectors. -/
theorem svd_apply_eq {r : ℕ} {e f : Fin r → H} (he : Orthonormal ℂ e) (s : Fin r → ℝ)
    {C : H →L[ℂ] H} (hC : C = ∑ k : Fin r, (s k : ℂ) • rankOne ℂ (f k) (e k)) (k : Fin r) :
    C (e k) = (s k : ℂ) • f k := by
  rw [hC, sum_apply, Finset.sum_eq_single k]
  · simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 k]
  · intro j _ hjk; simp [rankOne_apply, he.2 hjk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- **Ky Fan nuclear norm bound from finite orthonormal pairings.** If `A : H →L[ℂ] H` satisfies
`‖∑ i, ⟪u i, A (v i)⟫_ℂ‖ ≤ M` for all finite orthonormal families `u, v : Fin n → H`, then
`A.nuclearENorm ≤ ENNReal.ofReal M`. -/
theorem nuclearENorm_le_of_forall_orthonormal_sum_inner {A : H →L[ℂ] H} {M : ℝ}
    (h : ∀ (n : ℕ) (u v : Fin n → H), Orthonormal ℂ u → Orthonormal ℂ v →
      ‖∑ i, ⟪u i, A (v i)⟫_ℂ‖ ≤ M) :
    A.nuclearENorm ≤ ENNReal.ofReal M := by
  rw [← TauCeti.OperatorIdealFamily.gauge_traceClass (𝕜 := ℂ),
    ← TauCeti.OperatorIdealFamily.schatten_one (𝕜 := ℂ)]
  refine TauCeti.OperatorIdealFamily.gauge_schatten_le_of_forall_finiteDimensional_starProjection
    le_rfl A fun U _ V _ ↦ ?_
  set C : H →L[ℂ] H := U.starProjection ∘L A ∘L V.starProjection
  have hC_fin : (C : H →ₗ[ℂ] H).HasFiniteRange := hasFiniteRange_starProjection_comp U A V
  obtain ⟨r, e, f, s, he, hf, hs, hC_eq⟩ := TauCeti.exists_fin_svd_of_hasFiniteRange hC_fin
  have hCe := svd_apply_eq he s hC_eq
  have hf_mem (k : Fin r) : f k ∈ U := by
    have hmem : (s k : ℂ) • f k ∈ U :=
      hCe k ▸ Submodule.starProjection_apply_mem U (A (V.starProjection (e k)))
    have := U.smul_mem ((s k : ℂ)⁻¹) hmem
    rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hs k).ne'), one_smul] at this
  have hU_adj : adjoint U.starProjection = U.starProjection :=
    ((eq_adjoint_iff _ _).mpr fun x y ↦ Submodule.inner_starProjection_left_eq_right U x y).symm
  have hV_adj : adjoint V.starProjection = V.starProjection :=
    ((eq_adjoint_iff _ _).mpr fun x y ↦ Submodule.inner_starProjection_left_eq_right V x y).symm
  have he_mem (k : Fin r) : e k ∈ V := by
    have hCadj : adjoint C = V.starProjection ∘L adjoint A ∘L U.starProjection := by
      simp only [C, adjoint_comp, comp_assoc, hU_adj, hV_adj]
    have hCadj_f : adjoint C (f k) = (s k : ℂ) • e k := by
      refine ext_inner_left ℂ fun y ↦ ?_
      rw [adjoint_inner_right, hC_eq, sum_apply, sum_inner, inner_smul_right,
        Finset.sum_eq_single k]
      · rw [smul_apply, rankOne_apply, inner_smul_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
          hf.1 k, Complex.conj_ofReal, inner_conj_symm]; simp
      · intro j _ hjk
        simp only [smul_apply, rankOne_apply, inner_smul_left, hf.2 hjk, mul_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hmem : adjoint C (f k) ∈ V := by rw [hCadj]; exact Submodule.starProjection_apply_mem V _
    rw [hCadj_f] at hmem
    have := V.smul_mem ((s k : ℂ)⁻¹) hmem
    rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hs k).ne'), one_smul] at this
  have hinner (k : Fin r) : ⟪f k, A (e k)⟫_ℂ = (s k : ℂ) := by
    rw [← show ⟪f k, C (e k)⟫_ℂ = (s k : ℂ) by
      rw [hCe k, inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 k]; simp]
    simp only [C, comp_apply, Submodule.starProjection_eq_self_iff.mpr (he_mem k)]
    rw [← Submodule.inner_starProjection_left_eq_right U,
      Submodule.starProjection_eq_self_iff.mpr (hf_mem k)]
  have hsum_le : ∑ k : Fin r, s k ≤ M := by
    have hnn : 0 ≤ ∑ k : Fin r, s k := Finset.sum_nonneg fun k _ ↦ (hs k).le
    exact (show ‖∑ k : Fin r, ⟪f k, A (e k)⟫_ℂ‖ = ∑ k : Fin r, s k by
      simp_rw [hinner, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hnn]) ▸
      h r f e hf he
  rw [hC_eq, TauCeti.gauge_schatten_sum_rankOne_orthonormal he hf _ le_rfl]
  simp only [div_one, ENNReal.rpow_one]
  refine (Eq.trans ?_ (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (hs k).le).symm).trans_le
    (ENNReal.ofReal_le_ofReal hsum_le)
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hs k).le]

end TraceClassCriterion

/-! ### 2. Hilbert–Schmidt criterion, `S₂`–`S₁` identity, and Schatten monotonicity -/

section HilbertSchmidtAndMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Proposition 2.2 (Eq. `(2.4)`, `main.tex:571-595`, Hilbert–Schmidt criterion).** If
`A : H →L[ℂ] H` satisfies `Summable (fun i ↦ ‖A (b i)‖ ^ 2)` for a Hilbert basis `b` of `H`,
then `A` belongs to the Schatten `2`-class `S₂` and is Hilbert–Schmidt. -/
theorem mem_schatten_two_of_summable_norm_sq {ι : Type*} {A : H →L[ℂ] H}
    (b : HilbertBasis ι ℂ H) (hsum : Summable fun i ↦ ‖A (b i)‖ ^ 2) :
    A ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge H H).finiteSubmodule ∧
      A.IsHilbertSchmidt := by
  have hE : A.hilbertSchmidtEnergy b ≠ ∞ := (A.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr hsum
  refine ⟨?_, (A.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr hE⟩
  rw [TauCeti.OperatorIdealFamily.schatten_two,
    TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff A b]; exact hE

/-- **Proposition 2.2 (Eq. `(2.5)`, `main.tex:585-591`).** For any Hilbert–Schmidt operator
`A : H →L[ℂ] H` and Hilbert basis `b` of `H`, `‖A‖_{S₂}² = ∑' i, ‖A (b i)‖ ^ 2`. -/
theorem sq_toReal_gauge_schatten_two_eq_tsum {ι : Type*} {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (b : HilbertBasis ι ℂ H) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge A).toReal ^ 2 =
      ∑' i, ‖A (b i)‖ ^ 2 := by
  rw [TauCeti.OperatorIdealFamily.schatten_two,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt, hA.tsum_norm_sq_apply b]

/-- If `A : H →L[ℂ] H` is Hilbert–Schmidt, then `A† ∘L A` is positive and belongs to `S₁`. -/
theorem adjoint_comp_mem_traceClass_of_isHilbertSchmidt {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) :
    (adjoint A ∘L A).IsPositive ∧
      adjoint A ∘L A ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  ⟨isPositive_adjoint_comp_self A, hA.adjoint.comp_mem_traceClass hA⟩

/-- Eq. `(2.6)` (`main.tex:592-595`): complex trace identity `tr(A† ∘L A) = (‖A‖_{S₂}² : ℂ)`
for a Hilbert–Schmidt operator `A : H →L[ℂ] H`. -/
theorem operatorTrace_adjoint_comp_eq_sq_toReal_gauge_schatten_two {A : H →L[ℂ] H}
    (_hA : A.IsHilbertSchmidt) :
    (adjoint A ∘L A).operatorTrace =
      (((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge A).toReal ^ 2 : ℂ) := by
  rw [TauCeti.OperatorIdealFamily.schatten_two,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt,
    operatorTrace_adjoint_comp, hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
  norm_cast

/-- Eq. `(2.6)` (`main.tex:592-595`): for a Hilbert–Schmidt operator `A : H →L[ℂ] H`,
`‖A‖_{S₂}² = Re tr(A† ∘L A)`. -/
theorem sq_toReal_gauge_schatten_two_eq_re_operatorTrace_adjoint_comp {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge A).toReal ^ 2 =
      RCLike.re (adjoint A ∘L A).operatorTrace := by
  rw [operatorTrace_adjoint_comp_eq_sq_toReal_gauge_schatten_two hA, ← Complex.ofReal_pow,
    RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- For a Hilbert–Schmidt operator `A : H →L[ℂ] H`, `‖A‖_{S₂}² = ‖A† ∘L A‖_{S₁}`. -/
theorem sq_toReal_gauge_schatten_two_eq_nuclearENorm_adjoint_comp {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge A).toReal ^ 2 =
      (adjoint A ∘L A).nuclearENorm.toReal := by
  obtain ⟨hpos, htc⟩ := adjoint_comp_mem_traceClass_of_isHilbertSchmidt hA
  rw [toReal_nuclearENorm_eq_re_operatorTrace_of_isPositive hpos htc,
    sq_toReal_gauge_schatten_two_eq_re_operatorTrace_adjoint_comp hA]

/-- The Schatten `p`-gauge dominates the operator extended norm `‖A‖ₑ` for every `1 ≤ p`. -/
theorem enorm_le_gauge_schatten {p : ℝ} (hp : 1 ≤ p) (A : H →L[ℂ] H) :
    ‖A‖ₑ ≤ (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge A :=
  (TauCeti.OperatorIdealFamily.schatten ℂ p hp).enorm_le_gauge A

/-- Monotonicity of Schatten classes: if `1 ≤ p ≤ q` and `A ∈ S_p`, then `A ∈ S_q` with
`‖A‖_{S_q} ≤ ‖A‖_{S_p}`. -/
theorem mem_schatten_of_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q) {A : H →L[ℂ] H}
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).operatorGauge H H).finiteSubmodule) :
    A ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ q hq).operatorGauge H H).finiteSubmodule ∧
      (TauCeti.OperatorIdealFamily.schatten ℂ q hq).gauge A ≤
        (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge A :=
  ⟨TauCeti.OperatorIdealFamily.finiteSubmodule_schatten_le_of_le H H hp hq hpq hA,
    TauCeti.OperatorIdealFamily.gauge_schatten_le_of_le hp hq hpq A⟩

end HilbertSchmidtAndMonotonicity

end Papers.arxiv_1711_05418
