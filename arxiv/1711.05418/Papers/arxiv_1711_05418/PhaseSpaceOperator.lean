module

public import Papers.arxiv_1711_05418.WaveletMultiplier
public import Papers.arxiv_1711_05418.UncertaintyL2Local

import Papers.arxiv_1711_05418.SchattenCriteria
import PaperLib.Analysis.OperatorIdeal.PartialTrace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Order.Northcott.Enumeration

/-!
# The Phase Space Restriction Operator and Spectral Approximation

The phase space restriction operator $L_{S,F} = E_S F_F E_S$ on $L^2(\Omega, \mu)$ for a
Fourier-like integral transform $\mathcal{T}$ (Ghobber, `arXiv:1711.05418v1`, Theorem D and
Section 5.1), proved under standard Lean axioms.
-/

public section
noncomputable section
open Complex ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace ComplexInnerProductSpace

namespace Papers.arxiv_1711_05418

/-! ### 0. Internal Spectral and Orthogonality Helpers -/

section Helpers
private lemma multiplicationOperator_indicatorLinfty {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (S : Set E) (hS : MeasurableSet S) :
    Lp.multiplicationOperator (indicatorLinfty μ S hS) = timeLimitingOp μ S hS := by
  ext f; filter_upwards [Lp.multiplicationOperator_ae (indicatorLinfty μ S hS) f,
    coeFn_indicatorLinfty μ S hS, coeFn_timeLimitingOp μ S hS f] with x h1 h2 h3
  rw [h1, smul_eq_mul, h2, h3]; by_cases hx : x ∈ S <;> simp [hx]
private lemma norm_sum_sq_of_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ℕ → H} (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) (u : Finset ℕ) :
    ‖∑ n ∈ u, v n‖ ^ 2 = ∑ n ∈ u, ‖v n‖ ^ 2 := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ), ih, inner_sum]
    simp [Finset.sum_eq_zero fun j hj ↦ horth a j fun h ↦ ha (h ▸ hj)]
private lemma hasSum_nat_reindex {s M : Type*} [NormedAddCommGroup M] {r : s → ℝ}
    {lam : ℕ → ℝ} (e : {n : ℕ // 0 < lam n} ≃ {i : s // 0 < r i}) (u : s → M) {a : M}
    (hu : HasSum u a) (hu0 : ∀ i, ¬ 0 < r i → u i = 0) :
    HasSum (fun n ↦ if hn : 0 < lam n then u (e ⟨n, hn⟩).1 else 0) a :=
  (hasSum_subtype_iff_of_support_subset (s := {n : ℕ | 0 < lam n})
    fun _ hn ↦ by by_contra h; exact hn (dite_eq_right h)).mp
    (((e.hasSum_iff (f := fun i : {i : s // 0 < r i} ↦ u i.1)).mpr
      ((hasSum_subtype_iff_of_support_subset (s := {i : s | 0 < r i}) fun i hi ↦ by
        by_contra h; exact hi (hu0 i h)).mpr hu)).congr_fun fun ⟨_, hn⟩ ↦ by simp [hn])
private lemma exists_antitone_pos_enumeration {s : Type*} {r : s → ℝ}
    (hr_null : Tendsto r cofinite (𝓝 0)) :
    ∃ (lam : ℕ → ℝ) (e : {n : ℕ // 0 < lam n} ≃ {i : s // 0 < r i}), Antitone lam ∧
      (∀ n, 0 ≤ lam n) ∧ Tendsto lam atTop (𝓝 0) ∧ ∀ n, r (e n).1 = lam n.1 := by
  classical
  by_cases hfin : {i : s | 0 < r i}.Finite
  · have : Fintype {i : s // 0 < r i} := hfin.fintype; let k := Fintype.card {i : s // 0 < r i}
    let e₀ : Fin k ≃ {i : s // 0 < r i} := (Fintype.equivFin _).symm
    let v : Fin k → ℝ := fun j ↦ r (e₀ j).1; let σ := Tuple.sortDesc v
    let lam : ℕ → ℝ := fun n ↦ if hn : n < k then r (e₀ (σ ⟨n, hn⟩)).1 else 0
    have hpos (n : ℕ) : 0 < lam n ↔ n < k := by
      dsimp only [lam]; split_ifs with hn; exacts [iff_of_true (e₀ _).2 hn, by simp [hn]]
    refine ⟨lam, ⟨fun n ↦ e₀ (σ ⟨n.1, (hpos n.1).mp n.2⟩), fun i ↦ ⟨(σ.symm (e₀.symm i)).1,
        (hpos _).mpr (σ.symm (e₀.symm i)).2⟩, fun _ ↦ Subtype.ext <| by simp,
        fun _ ↦ Subtype.ext <| by simp⟩, fun m n hmn ↦ ?_,
      fun n ↦ by dsimp only [lam]; split_ifs; exacts [(e₀ _).2.le, le_rfl],
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun n hn ↦ by
        simp [lam, not_lt.mpr hn]⟩), fun ⟨n, hn⟩ ↦ by simp [lam, dite_eq_left ((hpos n).mp hn)]⟩
    dsimp only [lam]; split_ifs with hn hm
    exacts [Tuple.antitone_sortDesc v (Fin.mk_le_mk.mpr hmn), by omega, (e₀ _).2.le, le_rfl]
  · have : Infinite {i : s // 0 < r i} := Set.infinite_coe_iff.mpr hfin
    obtain ⟨e₀, he₀⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
      (fun i : {i : s // 0 < r i} ↦ (r i.1)⁻¹) fun a ↦ if ha : 0 < a then
        ((by simpa only [Filter.eventually_cofinite, not_lt] using
              hr_null.eventually_lt_const (inv_pos.mpr ha) :
            {i : s | a⁻¹ ≤ r i}.Finite).preimage Subtype.val_injective.injOn).subset
          fun i hi ↦ by simpa using inv_anti₀ (inv_pos.mpr i.2) hi
      else Set.finite_empty.subset fun i hi ↦ absurd (lt_of_lt_of_le (inv_pos.mpr i.2) hi) ha
    exact ⟨fun n ↦ r (e₀ n).1, ⟨fun n ↦ e₀ n.1, fun i ↦ ⟨e₀.symm i, (e₀ (e₀.symm i)).2⟩,
        fun ⟨n, _⟩ ↦ Subtype.ext (e₀.symm_apply_apply n),
        fun i ↦ Subtype.ext (congrArg Subtype.val (e₀.apply_symm_apply i))⟩,
      fun m n hmn ↦ (inv_le_inv₀ (e₀ m).2 (e₀ n).2).mp (he₀ hmn), fun n ↦ (e₀ n).2.le,
      hr_null.comp (Nat.cofinite_eq_atTop ▸
        (Subtype.val_injective.comp e₀.injective).tendsto_cofinite), fun _ ↦ rfl⟩
end Helpers

namespace FourierLikeTransform
variable {d : ℕ} (T : FourierLikeTransform d)

private lemma adjoint_timeLimitingOp (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
    adjoint (timeLimitingOp T.hcm.measure S hS) = timeLimitingOp T.hcm.measure S hS := by
  rw [← star_eq_adjoint, (isSelfAdjoint_timeLimitingOp _ S hS).star_eq]
private lemma adjoint_freqLimitingOp (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F) :
    ContinuousLinearMap.adjoint (T.freqLimitingOp F hF) = T.freqLimitingOp F hF := by
  rw [← ContinuousLinearMap.star_eq_adjoint, (T.isSelfAdjoint_freqLimitingOp F hF).star_eq]

/-! ### 1. Phase Space Restriction Operator $L_{S,F}$ -/

/-- The phase space restriction operator $L_{S,F} = E_S F_F E_S$ on $L^2(\Omega, \mu)$. -/
def phaseSpaceOp (S F : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (hF : MeasurableSet F) : Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure :=
  timeLimitingOp T.hcm.measure S hS ∘L T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS
section BasicOp
variable (S F : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) (hF : MeasurableSet F)
theorem phaseSpaceOp_def : T.phaseSpaceOp S F hS hF = timeLimitingOp T.hcm.measure S hS ∘L
    T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS := by rw [phaseSpaceOp]
theorem phaseSpaceOp_eq_adjoint_comp : T.phaseSpaceOp S F hS hF =
    adjoint (T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS) ∘L
      (T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS) := by
  rw [phaseSpaceOp_def, adjoint_comp, T.adjoint_timeLimitingOp S hS,
    T.adjoint_freqLimitingOp F hF, comp_assoc, ← comp_assoc (T.freqLimitingOp F hF),
    T.freqLimitingOp_comp_self F hF]
theorem isSelfAdjoint_phaseSpaceOp : IsSelfAdjoint (T.phaseSpaceOp S F hS hF) :=
  T.phaseSpaceOp_eq_adjoint_comp S F hS hF ▸ (isPositive_adjoint_comp_self _).isSelfAdjoint
theorem isPositive_phaseSpaceOp : (T.phaseSpaceOp S F hS hF).IsPositive :=
  T.phaseSpaceOp_eq_adjoint_comp S F hS hF ▸ isPositive_adjoint_comp_self _
theorem phaseSpaceOp_nonneg : 0 ≤ T.phaseSpaceOp S F hS hF :=
  nonneg_iff_isPositive.mpr (T.isPositive_phaseSpaceOp S F hS hF)
theorem inner_phaseSpaceOp_self (f : Lp ℂ 2 T.hcm.measure) : ⟪T.phaseSpaceOp S F hS hF f, f⟫_ℂ =
    (‖(T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS) f‖ ^ 2 : ℂ) := by
  rw [T.phaseSpaceOp_eq_adjoint_comp S F hS hF, comp_apply, adjoint_inner_left,
    inner_self_eq_norm_sq_to_K]; simp
theorem re_inner_phaseSpaceOp_self (f : Lp ℂ 2 T.hcm.measure) :
    (⟪T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re =
      ‖(T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS) f‖ ^ 2 := by
  rw [T.inner_phaseSpaceOp_self S F hS hF f, ← Complex.ofReal_pow, Complex.ofReal_re]
theorem re_inner_phaseSpaceOp_nonneg (f : Lp ℂ 2 T.hcm.measure) :
    0 ≤ (⟪T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re :=
  T.re_inner_phaseSpaceOp_self S F hS hF f ▸ sq_nonneg _
private lemma norm_freq_comp_time_le :
    ‖T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans <| (mul_le_mul (T.norm_freqLimitingOp_le F hF)
    (norm_timeLimitingOp_le T.hcm.measure S hS) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
theorem re_inner_phaseSpaceOp_le_norm_sq (f : Lp ℂ 2 T.hcm.measure) :
    (⟪T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re ≤ ‖f‖ ^ 2 := by
  rw [T.re_inner_phaseSpaceOp_self S F hS hF f]
  exact pow_le_pow_left₀ (norm_nonneg _) ((le_opNorm _ f).trans <|
    mul_le_of_le_one_left (norm_nonneg f) (T.norm_freq_comp_time_le S F hS hF)) 2
theorem phaseSpaceOp_le_one : T.phaseSpaceOp S F hS hF ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨IsSelfAdjoint.sub (.one _) (T.isSelfAdjoint_phaseSpaceOp S F hS hF), fun f ↦ ?_⟩
  rw [reApplyInnerSelf, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
    inner_self_eq_norm_sq (𝕜 := ℂ) f, RCLike.re_eq_complex_re]
  linarith [T.re_inner_phaseSpaceOp_le_norm_sq S F hS hF f]
theorem norm_phaseSpaceOp_eq_sq : ‖T.phaseSpaceOp S F hS hF‖ =
    ‖T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS‖ ^ 2 := by
  rw [T.phaseSpaceOp_eq_adjoint_comp S F hS hF, norm_adjoint_comp_self, sq]
theorem norm_phaseSpaceOp_eq_sq_time_freq : ‖T.phaseSpaceOp S F hS hF‖ =
    ‖timeLimitingOp T.hcm.measure S hS ∘L T.freqLimitingOp F hF‖ ^ 2 := by
  rw [T.norm_phaseSpaceOp_eq_sq S F hS hF, ← norm_star (T.freqLimitingOp F hF ∘L _),
    star_eq_adjoint, adjoint_comp, T.adjoint_timeLimitingOp S hS, T.adjoint_freqLimitingOp F hF]
theorem norm_phaseSpaceOp_le_one : ‖T.phaseSpaceOp S F hS hF‖ ≤ 1 :=
  (T.norm_phaseSpaceOp_eq_sq S F hS hF).symm ▸ (pow_le_pow_left₀ (norm_nonneg _)
    (T.norm_freq_comp_time_le S F hS hF) 2).trans_eq (one_pow 2)
end BasicOp
section
variable {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
  (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
include hS_fin hF_fin
/-- Eq. `(5.2)` (`main.tex:1243-1246`): $L_{S,F}$ is trace class for finite-measure sets
$S, F$. -/
theorem mem_traceClass_phaseSpaceOp :
    T.phaseSpaceOp S F hS hF ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 T.hcm.measure) (Lp ℂ 2 T.hcm.measure)).finiteSubmodule :=
  T.phaseSpaceOp_eq_adjoint_comp S F hS hF ▸ (adjoint_comp_mem_traceClass_of_isHilbertSchmidt
    (T.isHilbertSchmidt_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin.ne hF_fin.ne)).2
private lemma nuclearENorm_phaseSpaceOp_ne_top : (T.phaseSpaceOp S F hS hF).nuclearENorm ≠ ∞ := by
  have hmem := T.mem_traceClass_phaseSpaceOp hS hF hS_fin hF_fin
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hmem; exact hmem.ne
theorem isCompactOperator_phaseSpaceOp : IsCompactOperator (T.phaseSpaceOp S F hS hF) :=
  isCompactOperator_of_nuclearENorm_ne_top (T.nuclearENorm_phaseSpaceOp_ne_top _ _ hS_fin hF_fin)
/-- Eq. `(5.2)` (`main.tex:1244-1246`):
$\|L_{S,F}\|_{S_1}.\mathrm{toReal} = \|F_F E_S\|_{S_2}^2$. -/
theorem toReal_nuclearENorm_phaseSpaceOp_eq_sq_schatten_two :
    (T.phaseSpaceOp S F hS hF).nuclearENorm.toReal =
      ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
        (T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS)).toReal ^ 2 :=
  T.phaseSpaceOp_eq_adjoint_comp S F hS hF ▸
    (sq_toReal_gauge_schatten_two_eq_nuclearENorm_adjoint_comp
      (T.isHilbertSchmidt_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin.ne hF_fin.ne)).symm
/-- Eq. `(5.2)` (`main.tex:1244-1246`): $\|L_{S,F}\|_{S_1} = \|F_F E_S\|_{S_2}^2$. -/
theorem nuclearENorm_phaseSpaceOp_eq_sq_schatten_two :
    (T.phaseSpaceOp S F hS hF).nuclearENorm =
      (TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
        (T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS) ^ 2 := by
  rw [← ENNReal.ofReal_toReal (T.nuclearENorm_phaseSpaceOp_ne_top hS hF hS_fin hF_fin),
    T.toReal_nuclearENorm_phaseSpaceOp_eq_sq_schatten_two hS hF hS_fin hF_fin,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ?_]
  let b := (exists_hilbertBasis ℂ (Lp ℂ 2 T.hcm.measure)).choose_spec.choose
  rw [TauCeti.OperatorIdealFamily.schatten_two,
    TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt _ b]
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    ((T.isHilbertSchmidt_freqLimitingOp_comp_timeLimitingOp
      hS hF hS_fin.ne hF_fin.ne).hilbertSchmidtEnergy_ne_top b)
end

/-! ### 4a. Kernel Projection and Spectral Decomposition Preliminaries -/

/-- The kernel submodule $\mathrm{Ker}(L_{S,F})$ of $L^2(\Omega, \mu)$. -/
def phaseSpaceKer (S F : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (hF : MeasurableSet F) : Submodule ℂ (Lp ℂ 2 T.hcm.measure) :=
  LinearMap.ker (T.phaseSpaceOp S F hS hF : Lp ℂ 2 T.hcm.measure →ₗ[ℂ] Lp ℂ 2 T.hcm.measure)
theorem hasOrthogonalProjection_phaseSpaceKer (S F : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S) (hF : MeasurableSet F) :
    (T.phaseSpaceKer S F hS hF).HasOrthogonalProjection :=
  have : CompleteSpace (T.phaseSpaceKer S F hS hF) := (isClosed_singleton.preimage
    (T.phaseSpaceOp S F hS hF).continuous : IsClosed ((T.phaseSpaceKer S F hS hF :
      Submodule ℂ (Lp ℂ 2 T.hcm.measure)) : Set (Lp ℂ 2 T.hcm.measure))).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _
/-- Orthogonal projection onto $\mathrm{Ker}(L_{S,F})$. -/
def phaseSpaceKerProj (S F : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (hF : MeasurableSet F) : Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure :=
  have := T.hasOrthogonalProjection_phaseSpaceKer S F hS hF
  (T.phaseSpaceKer S F hS hF).starProjection
theorem phaseSpaceKerProj_def (S F : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (hF : MeasurableSet F) : have := T.hasOrthogonalProjection_phaseSpaceKer S F hS hF
    T.phaseSpaceKerProj S F hS hF = (T.phaseSpaceKer S F hS hF).starProjection := by
  rw [phaseSpaceKerProj]
section
variable {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
  (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
include hS_fin hF_fin
/-- Non-increasing spectral decomposition of $L_{S,F}$ for finite-measure sets $S, F$. -/
theorem exists_phaseSpaceSpectralDecomp :
    ∃ (lam : ℕ → ℝ) (φ : ℕ → Lp ℂ 2 T.hcm.measure), Antitone lam ∧ (∀ n, 0 ≤ lam n) ∧
      (∀ n, lam n ≤ 1) ∧ Tendsto lam atTop (𝓝 0) ∧ lam 0 = ‖T.phaseSpaceOp S F hS hF‖ ∧
      (∀ n, lam n ≠ 0 → ‖φ n‖ = 1) ∧ (∀ n, lam n = 0 → φ n = 0) ∧
      (∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0) ∧
      (∀ n, T.phaseSpaceOp S F hS hF (φ n) = (lam n : ℂ) • φ n) ∧
      (∀ f, HasSum (fun n ↦ (lam n : ℂ) • (⟪φ n, f⟫_ℂ • φ n)) (T.phaseSpaceOp S F hS hF f)) ∧
      (∀ f, HasSum (fun n ↦ lam n * ‖⟪φ n, f⟫_ℂ‖ ^ 2) (⟪T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re) ∧
      (∀ f, HasSum (fun n ↦ ⟪φ n, f⟫_ℂ • φ n) (f - T.phaseSpaceKerProj S F hS hF f)) ∧
      (∀ f, HasSum (fun n ↦ ‖⟪φ n, f⟫_ℂ‖ ^ 2)
        (‖f‖ ^ 2 - ‖T.phaseSpaceKerProj S F hS hF f‖ ^ 2)) := by
  classical
  let L := T.phaseSpaceOp S F hS hF; let K := T.phaseSpaceKer S F hS hF
  have : K.HasOrthogonalProjection := T.hasOrthogonalProjection_phaseSpaceKer S F hS hF
  have hL_comp := T.isCompactOperator_phaseSpaceOp hS hF hS_fin hF_fin
  have hL_pos := T.isPositive_phaseSpaceOp S F hS hF
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hL_comp hL_pos.isSymmetric
  have hL_sym (x y) : ⟪L x, y⟫_ℂ = ⟪x, L y⟫_ℂ := hL_pos.isSymmetric x y
  have hLb (i : s) : L (b i) = nu i • b i := by
    simpa [hb_coe, coe_coe] using Module.End.mem_eigenspace_iff.mp (hev i).1
  let r : s → ℝ := fun i ↦ (nu i).re
  have hpos_i (i : s) : (r i : ℂ) = nu i ∧ 0 ≤ r i := by
    have h1 : ⟪L (b i), b i⟫_ℂ = nu i := by
      rw [hL_sym, hLb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
    simpa only [h1, RCLike.re_to_complex] using (isPositive_iff_complex L).mp hL_pos (b i)
  have hLb' (i : s) : L (b i) = (r i : ℂ) • b i := by rw [hLb i, ← (hpos_i i).1]
  have hnorm_Lb (i : s) : ‖L (b i)‖ = r i := by
    rw [hLb' i, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hpos_i i).2,
      b.orthonormal.1 i, mul_one]
  obtain ⟨lam, e, hlam_anti, hlam_nn, hlam_tend, he_val⟩ := exists_antitone_pos_enumeration
    (r := r) (Tendsto.congr hnorm_Lb (b.orthonormal.tendsto_norm_apply_cofinite hL_comp))
  let φ : ℕ → Lp ℂ 2 T.hcm.measure := fun n ↦ if hn : 0 < lam n then b (e ⟨n, hn⟩).1 else 0
  have hxsum (x : Lp ℂ 2 T.hcm.measure) : HasSum (fun i : s ↦ ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, b.repr_apply_apply, b.repr.norm_map, Real.rpow_two] using
      lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  have hlam0_eq : lam 0 = ‖L‖ := le_antisymm (if h0 : 0 < lam 0 then by
      rw [← he_val ⟨0, h0⟩, ← hnorm_Lb]
      simpa only [b.orthonormal.1 _, mul_one] using L.le_opNorm (b (e ⟨0, h0⟩).1)
    else (not_lt.mp h0).trans (norm_nonneg L)) (opNorm_le_bound _ (hlam_nn 0) fun x ↦ by
      have hLs := b.hasSum_norm_sq_inner_mul_norm_sq_apply (fun i j hij ↦ by
        dsimp only; rw [hLb' i, hLb' j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij]
        simp) x
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hlam_nn 0) (norm_nonneg x))).mp ?_
      rw [← hLs.tsum_eq, mul_pow, ← (hxsum x).tsum_eq, ← tsum_mul_left]
      refine hLs.summable.tsum_le_tsum (fun i ↦ ?_) ((hxsum x).summable.mul_left _)
      have hr : r i ≤ lam 0 := if hi : 0 < r i then by
          obtain ⟨⟨n, hn⟩, hne⟩ := e.surjective ⟨i, hi⟩
          exact (by rw [← he_val ⟨n, hn⟩, hne] : r i = lam n) ▸ hlam_anti (Nat.zero_le n)
        else (not_lt.mp hi).trans (hlam_nn 0)
      rw [hnorm_Lb i, mul_comm (lam 0 ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos_i i).2 hr 2) (sq_nonneg _))
  have hker (f : Lp ℂ 2 T.hcm.measure) :
      HasSum (fun n ↦ ⟪φ n, f⟫_ℂ • φ n) (f - T.phaseSpaceKerProj S F hS hF f) ∧
      HasSum (fun n ↦ ‖⟪φ n, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2 - ‖T.phaseSpaceKerProj S F hS hF f‖ ^ 2) := by
    rw [T.phaseSpaceKerProj_def]; set p := K.starProjection f; set g := f - p
    have hLp : L p = 0 := LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K f)
    have hg : g ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal f
    have hbg (i : s) : ⟪b i, g⟫_ℂ = if 0 < r i then ⟪b i, f⟫_ℂ else 0 := by
      split_ifs with hi
      · have h1 : (r i : ℂ) * ⟪b i, p⟫_ℂ = 0 := by
          rw [← Complex.conj_ofReal, ← inner_smul_left, ← hLb' i, hL_sym, hLp, inner_zero_right]
        rw [show g = f - p from rfl, inner_sub_right,
          (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hi.ne'), sub_zero]
      · exact (Submodule.mem_orthogonal K g).mp hg (b i) <| LinearMap.mem_ker.mpr <|
          (hLb' i).trans <| by simp [le_antisymm (not_lt.mp hi) (hpos_i i).2]
    have hpy : ‖f‖ ^ 2 - ‖p‖ ^ 2 = ‖g‖ ^ 2 := by
      have hn := norm_add_sq (𝕜 := ℂ) p g
      rw [add_sub_cancel, (Submodule.mem_orthogonal K g).mp hg p
        (Submodule.starProjection_apply_mem K f), map_zero, mul_zero, add_zero] at hn; linarith
    refine ⟨(hasSum_nat_reindex e _ (by simpa [b.repr_apply_apply] using b.hasSum_repr g)
        fun i hi ↦ by simp [hbg i, hi]).congr_fun fun n ↦ ?_, hpy ▸ (hasSum_nat_reindex e _
        (hxsum g) fun i hi ↦ by simp [hbg i, hi]).congr_fun fun n ↦ ?_⟩
    all_goals dsimp only [φ]; split_ifs with hn; exacts [by simp [hbg _, (e ⟨n, hn⟩).2], by simp]
  have hLsum (f : Lp ℂ 2 T.hcm.measure) :
      HasSum (fun n ↦ (lam n : ℂ) • (⟪φ n, f⟫_ℂ • φ n)) (L f) :=
    (hasSum_nat_reindex e _ (L.hasSum_smul_repr_of_apply_eq_smul b (fun i ↦ (r i : ℂ)) hLb' f)
      fun i hi ↦ by simp [le_antisymm (not_lt.mp hi) (hpos_i i).2]).congr_fun fun n ↦ by
        dsimp only [φ]; by_cases hn : 0 < lam n
        · simp only [hn, ↓reduceDIte, he_val ⟨n, hn⟩, b.repr_apply_apply]
        · simp [le_antisymm (not_lt.mp hn) (hlam_nn n)]
  refine ⟨lam, φ, hlam_anti, hlam_nn, fun n ↦ (hlam_anti (Nat.zero_le n)).trans
      (hlam0_eq.trans_le (T.norm_phaseSpaceOp_le_one S F hS hF)), hlam_tend, hlam0_eq,
    fun n hne ↦ by simp [φ, lt_of_le_of_ne (hlam_nn n) hne.symm, b.orthonormal.1],
    fun n h0 ↦ by simp [φ, h0], fun i j hij ↦ by
      dsimp only [φ]; split_ifs with hi hj
      · exact b.orthonormal.2 fun h ↦ hij <| congrArg Subtype.val (e.injective (Subtype.ext h))
      all_goals simp,
    fun n ↦ by dsimp only [φ]; split_ifs with hn; exacts [by rw [hLb', he_val ⟨n, hn⟩], by simp],
    hLsum, fun f ↦ by
      rw [hL_sym]
      exact (((hLsum f).mapL (innerSL ℂ f)).mapL Complex.reCLM).congr_fun fun n ↦ by
        rw [Complex.reCLM_apply, innerSL_apply_apply, inner_smul_right, inner_smul_right,
          ← inner_conj_symm (φ n) f, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re, RCLike.norm_conj],
    fun f ↦ (hker f).1, fun f ↦ (hker f).2⟩
/-- Equation `(5.1)`: $\|L_{S,F}\| < 1 \iff (S, F)$ is weakly annihilating. -/
theorem norm_phaseSpaceOp_lt_one_iff_isWeaklyAnnihilating :
    ‖T.phaseSpaceOp S F hS hF‖ < 1 ↔ T.IsWeaklyAnnihilating S F hS hF := by
  rw [T.isWeaklyAnnihilating_iff]; refine ⟨fun hlt f hEf hFf ↦ ?_, fun hweak ↦ ?_⟩
  · have hLf : T.phaseSpaceOp S F hS hF f = f := by
      rw [T.phaseSpaceOp_def, comp_apply, comp_apply, hEf, hFf, hEf]
    by_contra hf0; have := norm_pos_iff.mpr hf0
    have := hLf ▸ (T.phaseSpaceOp S F hS hF).le_opNorm f; nlinarith
  · obtain ⟨lam, φ, _, _, hlam_le, _, hlam0, hφ_norm, _, _, hLφ, _, _, _, _⟩ :=
      T.exists_phaseSpaceSpectralDecomp hS hF hS_fin hF_fin
    rw [← hlam0]; refine lt_of_le_of_ne (hlam_le 0) fun h1 ↦ ?_
    have hLφ0 : T.phaseSpaceOp S F hS hF (φ 0) = φ 0 := by rw [hLφ 0, h1]; simp
    have hEφ0 : timeLimitingOp T.hcm.measure S hS (φ 0) = φ 0 := by
      rw [← hLφ0, T.phaseSpaceOp_def, ← comp_apply, ← comp_assoc, timeLimitingOp_comp_self]
    have hFφ0 : T.freqLimitingOp F hF (φ 0) = φ 0 := by
      have hre : ‖T.freqLimitingOp F hF (φ 0)‖ ^ 2 = ‖φ 0‖ ^ 2 := by
        rw [← hEφ0, ← comp_apply (T.freqLimitingOp F hF), ← T.re_inner_phaseSpaceOp_self S F
          hS hF (φ 0), hEφ0, hLφ0, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hsq0 : ‖T.freqLimitingOp Fᶜ hF.compl (φ 0)‖ = 0 :=
        sq_eq_zero_iff.mp <| by linarith [T.norm_sq_eq_freqLimitingOp_add_compl F hF (φ 0)]
      exact sub_eq_zero.mp <| by
        simpa [norm_eq_zero.mp hsq0] using T.freqLimitingOp_sub_self F hF (φ 0)
    exact zero_ne_one (by rw [← hφ_norm 0 (by simp [h1]), hweak (φ 0) hEφ0 hFφ0, norm_zero])
end

/-! ### 2. Theorem 5.1: Wavelet Multiplier Representation (`main.tex:1254-1263`) -/

/-- Theorem 5.1 (`main.tex:1254-1263`): $L_{S,F} = \mu(S) P_{F, \phi, \phi}$. -/
theorem phaseSpaceOp_eq_smul_waveletSetMultiplier
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_pos : 0 < T.hcm.measure S) (hS_fin : T.hcm.measure S < ∞) :
    let φ : Lp ℂ ∞ T.hcm.measure :=
      ((T.hcm.measure.real S)⁻¹.sqrt : ℂ) • indicatorLinfty T.hcm.measure S hS
    T.phaseSpaceOp S F hS hF = (T.hcm.measure.real S : ℂ) • T.waveletSetMultiplier F hF φ φ := by
  intro φ; have hm : 0 < T.hcm.measure.real S := ENNReal.toReal_pos hS_pos.ne' hS_fin.ne
  rw [T.waveletSetMultiplier_def,
    show φ = (((T.hcm.measure.real S)⁻¹.sqrt : ℝ) : ℂ) • indicatorLinfty T.hcm.measure S hS
      from rfl, T.waveletMultiplierLinfty_smul_real_window, smul_smul, ← Complex.ofReal_mul,
    Real.sq_sqrt (inv_nonneg.mpr hm.le), mul_inv_cancel₀ hm.ne', Complex.ofReal_one, one_smul]
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [T.inner_waveletMultiplierLinfty, multiplicationOperator_indicatorLinfty T.hcm.measure S hS,
    multiplicationOperator_indicatorLinfty T.hcm.measure F hF, ← T.transform_freqLimitingOp F hF,
    T.transform.inner_map_map, T.phaseSpaceOp_def, comp_apply, comp_apply]
  exact ((isSelfAdjoint_timeLimitingOp T.hcm.measure S hS).isSymmetric g _).symm
/-- Theorem 5.1 (`main.tex:1254-1263`): $L_{S,F} = \mu(S) P_{\chi_F, \phi, \phi}$. -/
theorem phaseSpaceOp_eq_smul_waveletMultiplier
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_pos : 0 < T.hcm.measure S) (hS_fin : T.hcm.measure S < ∞)
    (hF_fin : T.hcm.measure F < ∞) :
    let φ : Lp ℂ ∞ T.hcm.measure :=
      ((T.hcm.measure.real S)⁻¹.sqrt : ℂ) • indicatorLinfty T.hcm.measure S hS
    have hφ₂ : MemLp φ 2 T.hcm.measure := memLp_two_of_eLpNorm_eq_one φ
      (eLpNorm_two_smul_indicatorLinfty_eq_one T.hcm.measure hS hS_pos hS_fin.ne)
    T.phaseSpaceOp S F hS hF = (T.hcm.measure.real S : ℂ) •
      T.waveletMultiplierL1 (indicatorL1 T.hcm.measure F hF hF_fin.ne) φ φ hφ₂ hφ₂ := by
  intro φ hφ₂; rw [← T.waveletSetMultiplier_eq_waveletMultiplierL1 F hF hF_fin.ne φ φ hφ₂ hφ₂]
  exact T.phaseSpaceOp_eq_smul_waveletSetMultiplier hS hF hS_pos hS_fin

/-! ### 3. Corollary 5.2: Trace Formula and Orthonormal Bounds (`main.tex:1279-1285`) -/

/-- Corollary 5.2 (`main.tex:1279-1285`): trace identity
$\mathrm{tr}(L_{S,F}) = \mu(S)\,\mathrm{tr}(P_{F,\phi,\phi})$. -/
theorem operatorTrace_phaseSpaceOp_eq_mul_waveletMultiplier
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_pos : 0 < T.hcm.measure S) (hS_fin : T.hcm.measure S < ∞)
    (hF_fin : T.hcm.measure F < ∞) :
    let φ : Lp ℂ ∞ T.hcm.measure :=
      ((T.hcm.measure.real S)⁻¹.sqrt : ℂ) • indicatorLinfty T.hcm.measure S hS
    have hφ₂ : MemLp φ 2 T.hcm.measure := memLp_two_of_eLpNorm_eq_one φ
      (eLpNorm_two_smul_indicatorLinfty_eq_one T.hcm.measure hS hS_pos hS_fin.ne)
    (T.phaseSpaceOp S F hS hF).operatorTrace = (T.hcm.measure.real S : ℂ) *
      (T.waveletMultiplierL1 (indicatorL1 T.hcm.measure F hF hF_fin.ne)
        φ φ hφ₂ hφ₂).operatorTrace := by
  intro φ hφ₂
  rw [T.phaseSpaceOp_eq_smul_waveletMultiplier hS hF hS_pos hS_fin hF_fin, operatorTrace_smul]
section
variable {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
  (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
include hS_fin hF_fin
/-- Corollary 5.2 (`main.tex:1279-1285`): $\mathrm{tr}(L_{S,F}) =
\int_S \int_F |\mathcal{K}(x, \xi)|^2\,\mathrm{d}\mu(\xi)\,\mathrm{d}\mu(x)$. -/
theorem operatorTrace_phaseSpaceOp_eq_double_integral :
    (T.phaseSpaceOp S F hS hF).operatorTrace =
      ∫ x in S, ∫ ξ in F, ((‖T.kernel x ξ‖ ^ 2 : ℝ) : ℂ) ∂T.hcm.measure ∂T.hcm.measure := by
  have h1 : (T.phaseSpaceOp S F hS hF).operatorTrace =
      ∫ ξ in F, ∫ x in S, ((‖T.kernel x ξ‖ ^ 2 : ℝ) : ℂ) ∂T.hcm.measure ∂T.hcm.measure := by
    rw [T.phaseSpaceOp_eq_adjoint_comp S F hS hF,
      operatorTrace_adjoint_comp_eq_sq_toReal_gauge_schatten_two
        (T.isHilbertSchmidt_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin.ne hF_fin.ne),
      ← Complex.ofReal_pow,
      T.sq_toReal_gauge_schatten_two_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin.ne hF_fin.ne]
    simp_rw [← RCLike.ofReal_eq_complex_ofReal, integral_ofReal]
  have : Fact (T.hcm.measure S < ∞) := ⟨hS_fin⟩; have : Fact (T.hcm.measure F < ∞) := ⟨hF_fin⟩
  have hprod : (T.hcm.measure.restrict F).prod (T.hcm.measure.restrict S) =
      ((T.hcm.measure.restrict F).prod (T.hcm.measure.restrict S)).restrict
        (T.hcm.cone ×ˢ T.hcm.cone) := by
    rw [← Measure.prod_restrict, Measure.restrict_restrict T.hcm.cone_measurableSet,
      Measure.restrict_restrict T.hcm.cone_measurableSet, Set.inter_comm _ F, Set.inter_comm _ S,
      ← Measure.restrict_restrict hF, ← Measure.restrict_restrict hS, T.hcm.measure_restrict_cone]
  have hker : ContinuousOn (fun p : _ × _ ↦ ((‖T.kernel p.2 p.1‖ ^ 2 : ℝ) : ℂ))
      (T.hcm.cone ×ˢ T.hcm.cone) := by
    refine Complex.continuous_ofReal.comp_continuousOn ((ContinuousOn.norm ?_).pow 2)
    exact T.kernel_continuous.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
  refine h1.trans (integral_integral_swap ?_)
  rw [hprod]
  refine Integrable.of_bound
    (hker.aestronglyMeasurable (T.hcm.cone_measurableSet.prod T.hcm.cone_measurableSet))
    (T.cK ^ 2) ?_
  filter_upwards [ae_restrict_mem (T.hcm.cone_measurableSet.prod T.hcm.cone_measurableSet)] with
    ⟨ξ, x⟩ ⟨hξ, hx⟩
  simpa [Real.norm_of_nonneg (sq_nonneg _)] using
    pow_le_pow_left₀ (norm_nonneg _) (T.kernel_bound x hx ξ hξ) 2
/-- Corollary 5.2 (`main.tex:1279-1285`): trace upper bound
$\mathrm{Re}\,\mathrm{tr}(L_{S,F}) \le c_{\mathcal{K}}^2 \mu(S)\mu(F)$. -/
theorem re_operatorTrace_phaseSpaceOp_le :
    ((T.phaseSpaceOp S F hS hF).operatorTrace).re ≤
      T.cK ^ 2 * T.hcm.measure.real S * T.hcm.measure.real F := by
  rw [← RCLike.re_eq_complex_re, T.phaseSpaceOp_eq_adjoint_comp S F hS hF,
    ← sq_toReal_gauge_schatten_two_eq_re_operatorTrace_adjoint_comp
      (T.isHilbertSchmidt_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin.ne hF_fin.ne)]
  exact T.sq_toReal_gauge_schatten_two_freqLimitingOp_comp_timeLimitingOp_le
    hS hF hS_fin.ne hF_fin.ne
/-- Orthonormal sum trace bound: $\sum_i \mathrm{Re}\,\langle L_{S,F} f_i, f_i \rangle \le
\mathrm{Re}\,\mathrm{tr}(L_{S,F})$. -/
theorem sum_re_inner_phaseSpaceOp_le_trace {N : ℕ}
    (f : Fin N → Lp ℂ 2 T.hcm.measure) (hf : Orthonormal ℂ f) :
    ∑ i : Fin N, (⟪T.phaseSpaceOp S F hS hF (f i), f i⟫_ℂ).re ≤
      (T.phaseSpaceOp S F hS hF).operatorTrace.re := by
  classical
  let K : Submodule ℂ (Lp ℂ 2 T.hcm.measure) := Submodule.span ℂ (Set.range f)
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  obtain ⟨ι₂, b₂, -⟩ := exists_hilbertBasis ℂ (Kᗮ : Submodule ℂ (Lp ℂ 2 T.hcm.measure))
  let b := HilbertBasis.mkOfOrthogonalEqBot (v := Sum.elim f fun j ↦ (b₂ j : _))
    (orthonormal_iff_ite.mpr fun a c ↦ by
      rcases a with i₁ | j₁ <;> rcases c with i₂ | j₂ <;>
        [simpa using orthonormal_iff_ite.mp hf i₁ i₂;
         simpa using Submodule.inner_right_of_mem_orthogonal (K := K)
           (Submodule.subset_span ⟨i₁, rfl⟩) (b₂ j₂).2;
         simpa using Submodule.inner_left_of_mem_orthogonal (K := K)
           (Submodule.subset_span ⟨i₂, rfl⟩) (b₂ j₁).2;
         simpa using orthonormal_iff_ite.mp b₂.orthonormal j₁ j₂])
    (by
      rw [Submodule.eq_bot_iff]; intro x hx
      have hx_K : x ∈ Kᗮ := Submodule.orthogonal_le
        (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)) hx
      exact congrArg Subtype.val (b₂.repr.injective (by
        ext j; rw [b₂.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
        exact (Submodule.mem_orthogonal _ _).mp hx _
          (Submodule.subset_span ⟨Sum.inr j, rfl⟩)) : (⟨x, hx_K⟩ : Kᗮ) = 0))
  set L := T.phaseSpaceOp S F hS hF
  have hmem := T.mem_traceClass_phaseSpaceOp hS hF hS_fin hF_fin
  have hsym (u) : ⟪b u, T.phaseSpaceOp S F hS hF (b u)⟫_ℂ = ⟪L (b u), b u⟫_ℂ :=
    ((T.isPositive_phaseSpaceOp S F hS hF).isSymmetric (b u) (b u)).symm
  have hs := hasSummableDiagonalTrace_of_mem_traceClass hmem b
  have htr : L.operatorTrace.re = ∑' k, (⟪L (b k), b k⟫_ℂ).re := by
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b]
    exact (Complex.reCLM.map_tsum hs).trans (tsum_congr fun k ↦ by rw [Complex.reCLM_apply, hsym])
  rw [htr, show ∑ i : Fin N, (⟪L (f i), f i⟫_ℂ).re =
      ∑ k ∈ Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩, (⟪L (b k), b k⟫_ℂ).re by
    rw [Finset.sum_map]; simp [b, HilbertBasis.coe_mkOfOrthogonalEqBot]]
  exact (by simpa only [hsym _, Complex.reCLM_apply] using
    Complex.reCLM.summable hs : Summable fun k ↦ (⟪L (b k), b k⟫_ℂ).re).sum_le_tsum
    _ fun k _ ↦ T.re_inner_phaseSpaceOp_nonneg S F hS hF (b k)
theorem sum_re_inner_phaseSpaceOp_le {N : ℕ}
    (f : Fin N → Lp ℂ 2 T.hcm.measure) (hf : Orthonormal ℂ f) :
    ∑ i : Fin N, (⟪T.phaseSpaceOp S F hS hF (f i), f i⟫_ℂ).re ≤
      T.cK ^ 2 * T.hcm.measure.real S * T.hcm.measure.real F :=
  (T.sum_re_inner_phaseSpaceOp_le_trace hS hF hS_fin hF_fin f hf).trans
    (T.re_operatorTrace_phaseSpaceOp_le hS hF hS_fin hF_fin)
end

/-! ### 4b. Canonical Spectral Sequences and Eigenfunction Localization -/

/-- Canonical non-increasing eigenvalue sequence $\{\lambda_n(S, F)\}$ of $L_{S,F}$. -/
def phaseSpaceEigenvalues {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hF : MeasurableSet F) (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞) :
    ℕ → ℝ := (T.exists_phaseSpaceSpectralDecomp hS hF hS_fin hF_fin).choose
/-- Canonical orthogonal eigenfunction sequence $\{\varphi_n(S, F)\}$ of $L_{S,F}$. -/
def phaseSpaceEigenfunctions {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hF : MeasurableSet F) (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞) :
    ℕ → Lp ℂ 2 T.hcm.measure :=
  (T.exists_phaseSpaceSpectralDecomp hS hF hS_fin hF_fin).choose_spec.choose
private lemma eig_sub_smul {H : Type*} [AddCommGroup H] [Module ℂ H] (c : ℝ) (v : H) :
    v - (c : ℂ) • v = ((1 - c : ℝ) : ℂ) • v := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
section CanonicalSpectralAPI
variable {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
  (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
private abbrev spectralSpec :=
  (T.exists_phaseSpaceSpectralDecomp hS hF hS_fin hF_fin).choose_spec.choose_spec
theorem antitone_phaseSpaceEigenvalues : Antitone (T.phaseSpaceEigenvalues hS hF hS_fin hF_fin) :=
  (T.spectralSpec hS hF hS_fin hF_fin).1
theorem phaseSpaceEigenvalues_nonneg (n : ℕ) :
    0 ≤ T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.1 n
theorem phaseSpaceEigenvalues_le_one (n : ℕ) :
    T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n ≤ 1 :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.2.1 n
theorem tendsto_phaseSpaceEigenvalues_atTop :
    Tendsto (T.phaseSpaceEigenvalues hS hF hS_fin hF_fin) atTop (𝓝 0) :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.2.2.1
theorem phaseSpaceEigenvalues_zero_eq_norm :
    T.phaseSpaceEigenvalues hS hF hS_fin hF_fin 0 = ‖T.phaseSpaceOp S F hS hF‖ :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.2.2.2.1
theorem phaseSpaceEigenvalues_zero_lt_one_of_isWeaklyAnnihilating
    (hweak : T.IsWeaklyAnnihilating S F hS hF) :
    T.phaseSpaceEigenvalues hS hF hS_fin hF_fin 0 < 1 :=
  (T.phaseSpaceEigenvalues_zero_eq_norm hS hF hS_fin hF_fin).symm ▸
    (T.norm_phaseSpaceOp_lt_one_iff_isWeaklyAnnihilating hS hF hS_fin hF_fin).mpr hweak
theorem norm_phaseSpaceEigenfunctions {n : ℕ}
    (hne : T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n ≠ 0) :
    ‖T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n‖ = 1 :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.2.2.2.2.1 n hne
theorem phaseSpaceEigenfunctions_eq_zero {n : ℕ}
    (h0 : T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n = 0) :
    T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n = 0 :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.2.2.2.2.2.1 n h0
theorem inner_phaseSpaceEigenfunctions_eq_zero {i j : ℕ} (hij : i ≠ j) :
    ⟪T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin i,
      T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin j⟫_ℂ = 0 :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.2.2.2.2.2.2.1 i j hij
theorem phaseSpaceOp_phaseSpaceEigenfunctions (n : ℕ) :
    T.phaseSpaceOp S F hS hF (T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n) =
      (T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n : ℂ) •
        T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.2.2.2.2.2.2.2.1 n
theorem hasSum_phaseSpaceOp_spectral (f : Lp ℂ 2 T.hcm.measure) : HasSum (fun n ↦
    (T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n : ℂ) • (⟪T.phaseSpaceEigenfunctions hS hF
      hS_fin hF_fin n, f⟫_ℂ • T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n))
    (T.phaseSpaceOp S F hS hF f) := (T.spectralSpec hS hF hS_fin hF_fin).2.2.2.2.2.2.2.2.2.1 f
theorem hasSum_re_inner_phaseSpaceOp_spectral (f : Lp ℂ 2 T.hcm.measure) : HasSum (fun n ↦
    T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n * ‖⟪T.phaseSpaceEigenfunctions hS hF
      hS_fin hF_fin n, f⟫_ℂ‖ ^ 2) (⟪T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.2.2.2.2.2.2.2.2.2.1 f
theorem hasSum_phaseSpaceEigenfunctions_sub_kerProj (f : Lp ℂ 2 T.hcm.measure) :
    HasSum (fun n ↦ ⟪T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n, f⟫_ℂ •
      T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n) (f - T.phaseSpaceKerProj S F hS hF f) :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.2.2.2.2.2.2.2.2.2.2.1 f
theorem hasSum_norm_sq_inner_phaseSpaceEigenfunctions (f : Lp ℂ 2 T.hcm.measure) :
    HasSum (fun n ↦ ‖⟪T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n, f⟫_ℂ‖ ^ 2)
      (‖f‖ ^ 2 - ‖T.phaseSpaceKerProj S F hS hF f‖ ^ 2) :=
  (T.spectralSpec hS hF hS_fin hF_fin).2.2.2.2.2.2.2.2.2.2.2.2 f
/-- Eq. `(5.8)` (`main.tex:1306-1308`): $\|L_{S,F} \varphi_n - \varphi_n\| = 1 - \lambda_n$. -/
theorem norm_phaseSpaceOp_eigenfunction_sub {n : ℕ}
    (hn : 0 < T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n) :
    ‖T.phaseSpaceOp S F hS hF (T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n) -
      T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n‖ =
      1 - T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n := by
  rw [T.phaseSpaceOp_phaseSpaceEigenfunctions, norm_sub_rev, eig_sub_smul, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr <| T.phaseSpaceEigenvalues_le_one
      hS hF hS_fin hF_fin n), T.norm_phaseSpaceEigenfunctions hS hF hS_fin hF_fin hn.ne', mul_one]
/-- Eq. `(5.8)` (`main.tex:1306-1308`): $\mathrm{Re}\,\langle \varphi_n - L_{S,F}\varphi_n,
\varphi_n \rangle = 1 - \lambda_n$. -/
theorem re_inner_eigenfunction_sub_phaseSpaceOp {n : ℕ}
    (hn : 0 < T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n) :
    (⟪T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n -
      T.phaseSpaceOp S F hS hF (T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n),
      T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n⟫_ℂ).re =
      1 - T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n := by
  rw [T.phaseSpaceOp_phaseSpaceEigenfunctions, eig_sub_smul, inner_smul_left, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, T.norm_phaseSpaceEigenfunctions hS hF hS_fin hF_fin hn.ne']; simp
theorem isEpsLocalized_phaseSpaceEigenfunction {n : ℕ}
    (hn : 0 < T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n) :
    IsEpsLocalized (1 - T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n)
      (T.phaseSpaceOp S F hS hF) (T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n) :=
  have hnorm := T.norm_phaseSpaceEigenfunctions hS hF hS_fin hF_fin hn.ne'
  (isEpsLocalized_iff _ _ _).mpr ⟨fun h0 ↦ by simp [h0] at hnorm,
    by rw [T.norm_phaseSpaceOp_eigenfunction_sub hS hF hS_fin hF_fin hn, hnorm, mul_one]⟩
/-- Eq. `(5.9)` (`main.tex:1310-1314`):
$\|L_{S,F}^2 \varphi_n - L_{S,F}\varphi_n\| = (1 - \lambda_n)\|L_{S,F}\varphi_n\|$. -/
theorem norm_phaseSpaceOp_sq_eigenfunction_sub {n : ℕ}
    (hn : 0 < T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n) :
    ‖T.phaseSpaceOp S F hS hF
        (T.phaseSpaceOp S F hS hF (T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n)) -
      T.phaseSpaceOp S F hS hF (T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n)‖ =
      (1 - T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n) *
        ‖T.phaseSpaceOp S F hS hF (T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n)‖ := by
  rw [T.phaseSpaceOp_phaseSpaceEigenfunctions, map_smul, ← smul_sub]
  simp_rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hn.le,
    T.norm_phaseSpaceOp_eigenfunction_sub hS hF hS_fin hF_fin hn,
    T.norm_phaseSpaceEigenfunctions hS hF hS_fin hF_fin hn.ne', mul_one, mul_comm]
theorem isEpsLocalized_phaseSpaceOp_eigenfunction {n : ℕ}
    (hn : 0 < T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n) :
    IsEpsLocalized (1 - T.phaseSpaceEigenvalues hS hF hS_fin hF_fin n)
      (T.phaseSpaceOp S F hS hF)
      (T.phaseSpaceOp S F hS hF (T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin n)) :=
  (isEpsLocalized_iff _ _ _).mpr ⟨T.phaseSpaceOp_phaseSpaceEigenfunctions hS hF hS_fin hF_fin n ▸
      smul_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne') (norm_ne_zero_iff.mp <|
        T.norm_phaseSpaceEigenfunctions hS hF hS_fin hF_fin hn.ne' ▸ one_ne_zero),
    (T.norm_phaseSpaceOp_sq_eigenfunction_sub hS hF hS_fin hF_fin hn).le⟩
end CanonicalSpectralAPI

/-! ### 5. Proposition 5.3: Comparison of Measures of Localization (`main.tex:1317-1338`) -/

private lemma two_mul_re_inner_sub_phaseSpaceOp (S F : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S) (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) :
    2 * (⟪f - T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re =
      ‖T.phaseSpaceOp S F hS hF f - f‖ ^ 2 + ‖f‖ ^ 2 - ‖T.phaseSpaceOp S F hS hF f‖ ^ 2 := by
  set L := T.phaseSpaceOp S F hS hF; have hns := norm_sub_sq (𝕜 := ℂ) f (L f)
  have hsym : ⟪f, L f⟫_ℂ = ⟪L f, f⟫_ℂ :=
    ((T.isPositive_phaseSpaceOp S F hS hF).isSymmetric f f).symm
  rw [norm_sub_rev, RCLike.re_eq_complex_re, hsym] at hns
  rw [inner_sub_left, Complex.sub_re, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_eq_complex_re]; linarith
theorem isEpsLocalized_freq_comp_time_of_mem_L2LocalizedSet
    {ε₁ ε₂ : ℝ} {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hF : MeasurableSet F) {f : Lp ℂ 2 T.hcm.measure}
    (hf : f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF) : IsEpsLocalized (ε₁ + ε₂)
      (T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS) f := by
  obtain ⟨hfS, hfF⟩ := (T.mem_L2LocalizedSet_iff ε₁ ε₂ S F hS hF f).mp hf
  obtain ⟨hf0, hES⟩ := (isEpsLocalized_iff _ _ _).mp
    ((isEpsConcentrated_iff_isEpsLocalized T.hcm.measure ε₁ S hS f).mp hfS)
  obtain ⟨-, hFF⟩ := (isEpsLocalized_iff _ _ _).mp
    ((T.isEpsBandlimited_iff_isEpsLocalized ε₂ F hF f).mp hfF)
  set E := timeLimitingOp T.hcm.measure S hS; set Fop := T.freqLimitingOp F hF
  exact (isEpsLocalized_iff _ _ _).mpr ⟨hf0, by
    have htri : ‖(Fop ∘L E) f - f‖ ≤ ‖Fop (E f - f)‖ + ‖Fop f - f‖ := by
      simpa only [comp_apply, map_sub, sub_add_sub_cancel] using
        norm_add_le (Fop (E f - f)) (Fop f - f)
    nlinarith [Fop.le_opNorm (E f - f), T.norm_freqLimitingOp_le F hF, norm_nonneg (E f - f)]⟩
theorem isEpsLocalized_phaseSpaceOp_of_mem_L2LocalizedSet
    {ε₁ ε₂ : ℝ} {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hF : MeasurableSet F) {f : Lp ℂ 2 T.hcm.measure}
    (hf : f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF) :
    IsEpsLocalized (2 * ε₁ + ε₂) (T.phaseSpaceOp S F hS hF) f := by
  obtain ⟨hf0, hFE⟩ := (isEpsLocalized_iff _ _ _).mp
    (T.isEpsLocalized_freq_comp_time_of_mem_L2LocalizedSet hS hF hf)
  obtain ⟨-, hES⟩ := (isEpsLocalized_iff _ _ _).mp
    ((isEpsConcentrated_iff_isEpsLocalized T.hcm.measure ε₁ S hS f).mp
      ((T.mem_L2LocalizedSet_iff ε₁ ε₂ S F hS hF f).mp hf).1)
  set E := timeLimitingOp T.hcm.measure S hS; set g := (T.freqLimitingOp F hF ∘L E) f - f
  exact (isEpsLocalized_iff _ _ _).mpr ⟨hf0, by
    have htri : ‖T.phaseSpaceOp S F hS hF f - f‖ ≤ ‖E g‖ + ‖E f - f‖ := (show
      T.phaseSpaceOp S F hS hF f - f = E g + (E f - f) by
        dsimp only [g, E]; rw [T.phaseSpaceOp_def, comp_apply, comp_apply, map_sub]; abel) ▸
      norm_add_le (E g) (E f - f)
    nlinarith [E.le_opNorm g, norm_timeLimitingOp_le T.hcm.measure S hS, norm_nonneg g]⟩
theorem re_inner_sub_phaseSpaceOp_le_sq_add
    {ε : ℝ} {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    {f : Lp ℂ 2 T.hcm.measure} (hf : IsEpsLocalized ε (T.phaseSpaceOp S F hS hF) f) :
    (⟪f - T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re ≤ (ε ^ 2 + ε) * ‖f‖ ^ 2 := by
  set L := T.phaseSpaceOp S F hS hF; obtain ⟨hf0, hloc⟩ := (isEpsLocalized_iff _ _ _).mp hf
  have hε₀ : 0 ≤ ε := by have := norm_pos_iff.mpr hf0; nlinarith [norm_nonneg (L f - f)]
  have hid := T.two_mul_re_inner_sub_phaseSpaceOp S F hS hF f
  have htri : ‖f‖ ^ 2 ≤ (‖L f - f‖ + ‖L f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg f)
    (by simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (f - L f) (L f)) 2
  have hL_le : ‖L f‖ ≤ ‖f‖ := (L.le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (T.norm_phaseSpaceOp_le_one S F hS hF))
  nlinarith [norm_nonneg (L f - f), norm_nonneg (L f), norm_nonneg f]
theorem re_inner_sub_phaseSpaceOp_le_two_mul
    {ε : ℝ} (hε : ε ≤ 1) {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hF : MeasurableSet F) {f : Lp ℂ 2 T.hcm.measure}
    (hf : IsEpsLocalized ε (T.phaseSpaceOp S F hS hF) f) :
    (⟪f - T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re ≤ 2 * ε * ‖f‖ ^ 2 := by
  obtain ⟨hf0, _⟩ := (isEpsLocalized_iff _ _ _).mp hf
  have hε₀ : 0 ≤ ε := by
    have := norm_pos_iff.mpr hf0; nlinarith [norm_nonneg (T.phaseSpaceOp S F hS hF f - f)]
  exact (T.re_inner_sub_phaseSpaceOp_le_sq_add hS hF hf).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ‖f‖))
/-- Prop. 5.3(3) (`main.tex:1329-1333`): $\mathrm{Re}\,\langle f - L_{S,F} f, f \rangle \le
\varepsilon \|f\|^2 \implies \mathrm{IsEpsLocalized}\,\sqrt{\varepsilon}\,L_{S,F}\,f$. -/
theorem isEpsLocalized_phaseSpaceOp_sqrt_of_re_inner_sub_le
    {ε : ℝ} {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    {f : Lp ℂ 2 T.hcm.measure} (hf0 : f ≠ 0)
    (hre : (⟪f - T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re ≤ ε * ‖f‖ ^ 2) :
    IsEpsLocalized (Real.sqrt ε) (T.phaseSpaceOp S F hS hF) f := by
  set L := T.phaseSpaceOp S F hS hF; refine (isEpsLocalized_iff _ _ _).mpr ⟨hf0, ?_⟩
  have hid := T.two_mul_re_inner_sub_phaseSpaceOp S F hS hF f
  have hsub_re : (⟪f - L f, f⟫_ℂ).re = ‖f‖ ^ 2 - (⟪L f, f⟫_ℂ).re := by
    rw [inner_sub_left, Complex.sub_re, ← RCLike.re_eq_complex_re,
      inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_eq_complex_re]
  have hL_sq : ‖L f‖ ^ 2 ≤ (⟪L f, f⟫_ℂ).re := by
    dsimp only [L]; rw [T.re_inner_phaseSpaceOp_self S F hS hF f, T.phaseSpaceOp_def, comp_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (((timeLimitingOp T.hcm.measure S hS).le_opNorm
      _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_timeLimitingOp_le _ S hS))) 2
  have hε₀ : 0 ≤ ε := by
    have := sq_pos_of_pos (norm_pos_iff.mpr hf0); nlinarith [sq_nonneg ‖L f - f‖]
  rw [← Real.sqrt_sq (norm_nonneg (L f - f)), ← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul hε₀]
  exact Real.sqrt_le_sqrt (by linarith)
/-- Prop. 5.3(4) (`main.tex:1334-1337`): for $0 < \varepsilon_1 < 1$,
$\mathrm{Re}\,\langle f - L_{S,F} f, f \rangle < (2\varepsilon_1 + \varepsilon_2)\|f\|^2$. -/
theorem re_inner_sub_phaseSpaceOp_lt_of_mem_L2LocalizedSet
    {ε₁ ε₂ : ℝ} (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ < 1) {S F : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hF : MeasurableSet F) {f : Lp ℂ 2 T.hcm.measure}
    (hf : f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF) :
    (⟪f - T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re < (2 * ε₁ + ε₂) * ‖f‖ ^ 2 := by
  obtain ⟨hfS, hfF⟩ := (T.mem_L2LocalizedSet_iff ε₁ ε₂ S F hS hF f).mp hf
  obtain ⟨hf0, hESc⟩ := (isEpsConcentrated_iff T.hcm.measure ε₁ S hS f).mp hfS
  obtain ⟨-, hFFc⟩ := (T.isEpsBandlimited_iff ε₂ F hF f).mp hfF
  set E := timeLimitingOp T.hcm.measure S hS; set Ec := timeLimitingOp T.hcm.measure Sᶜ hS.compl
  set Fop := T.freqLimitingOp F hF; set Fc := T.freqLimitingOp Fᶜ hF.compl
  have hEa : E f + Ec f = f := by
    simpa using DFunLike.congr_fun (timeLimitingOp_add_compl T.hcm.measure S hS) f
  have hFf : Fop f + Fc f = f := by
    simpa using DFunLike.congr_fun (T.freqLimitingOp_add_compl F hF) f
  have hFs (x y) : ⟪Fop x, y⟫_ℂ = ⟪x, Fop y⟫_ℂ :=
    (T.isSelfAdjoint_freqLimitingOp F hF).isSymmetric x y
  have hid : ⟪f - T.phaseSpaceOp S F hS hF f, f⟫_ℂ =
      ⟪Ec f, f⟫_ℂ + ⟪E f, Fc f⟫_ℂ + ⟪Fop (E f), Ec f⟫_ℂ := by
    rw [inner_sub_left, show T.phaseSpaceOp S F hS hF f = E (Fop (E f)) from rfl,
      show ⟪E (Fop (E f)), f⟫_ℂ = ⟪Fop (E f), E f⟫_ℂ from
        (isSelfAdjoint_timeLimitingOp T.hcm.measure S hS).isSymmetric _ f,
      show ⟪f, f⟫_ℂ = ⟪Ec f, f⟫_ℂ + ⟪E f, f⟫_ℂ by
        nth_rw 1 [← hEa]; rw [add_comm, inner_add_left],
      hFs (E f) (E f), add_sub_assoc, ← inner_sub_right,
      show f - Fop (E f) = Fc f + Fop (Ec f) by
        rw [show f - Fop (E f) = (f - Fop f) + Fop (f - E f) by rw [map_sub]; abel,
          eq_sub_of_add_eq' hFf, eq_sub_of_add_eq' hEa],
      inner_add_right, add_assoc, hFs (E f) (Ec f)]
  have hEn : ‖E f‖ ≤ ‖f‖ := (E.le_opNorm f).trans <|
    mul_le_of_le_one_left (norm_nonneg _) (norm_timeLimitingOp_le T.hcm.measure S hS)
  have ht1 : (⟪Ec f, f⟫_ℂ).re ≤ ε₁ ^ 2 * ‖f‖ ^ 2 := by
    rw [inner_timeLimitingOp_self, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact (pow_le_pow_left₀ (norm_nonneg _) hESc 2).trans_eq (by ring)
  have ht2 : (⟪E f, Fc f⟫_ℂ).re ≤ ε₂ * ‖f‖ ^ 2 := (Complex.re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans <| by nlinarith [norm_nonneg (E f), norm_nonneg (Fc f)])
  have hFEn : ‖Fop (E f)‖ ≤ ‖f‖ := (Fop.le_opNorm (E f)).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) (T.norm_freqLimitingOp_le F hF)).trans hEn
  have ht3 : (⟪Fop (E f), Ec f⟫_ℂ).re ≤ ε₁ * ‖f‖ ^ 2 := (Complex.re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans <| by nlinarith [norm_nonneg (Fop (E f)), norm_nonneg (Ec f)])
  rw [hid, Complex.add_re, Complex.add_re]
  refine lt_of_le_of_lt (by linarith : (⟪Ec f, f⟫_ℂ).re + (⟪E f, Fc f⟫_ℂ).re +
      (⟪Fop (E f), Ec f⟫_ℂ).re ≤ (ε₁ ^ 2 + ε₁ + ε₂) * ‖f‖ ^ 2)
    (mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos (norm_pos_iff.mpr hf0)))

/-! ### 6. Quadratic-Form Localized Set $L^2(\varepsilon, S, F)$ and Eigenvalue Count -/

/-- The quadratic-form localized set $L^2(\varepsilon, S, F) = \{f \in L^2(\Omega, \mu) :
\mathrm{Re}\,\langle L_{S,F} f, f \rangle \ge (1 - \varepsilon)\|f\|^2\}$. -/
def L2PhaseSpaceSet (ε : ℝ) (S F : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (hF : MeasurableSet F) : Set (Lp ℂ 2 T.hcm.measure) :=
  {f | (1 - ε) * ‖f‖ ^ 2 ≤ (⟪T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re}
@[simp, grind =] theorem mem_L2PhaseSpaceSet_iff (ε : ℝ)
    (S F : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) (hF : MeasurableSet F)
    (f : Lp ℂ 2 T.hcm.measure) : f ∈ T.L2PhaseSpaceSet ε S F hS hF ↔
      (1 - ε) * ‖f‖ ^ 2 ≤ (⟪T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re := Iff.rfl
theorem mem_L2PhaseSpaceSet_iff_sub (ε : ℝ) (S F : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S) (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) :
    f ∈ T.L2PhaseSpaceSet ε S F hS hF ↔
      (⟪f - T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re ≤ ε * ‖f‖ ^ 2 := by
  rw [mem_L2PhaseSpaceSet_iff, inner_sub_left, Complex.sub_re, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq (𝕜 := ℂ)]; constructor <;> intro h <;> linarith
theorem mem_L2PhaseSpaceSet_of_mem_L2LocalizedSet {ε₁ ε₂ : ℝ} (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ < 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    {f : Lp ℂ 2 T.hcm.measure} (hf : f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF) :
    f ∈ T.L2PhaseSpaceSet (2 * ε₁ + ε₂) S F hS hF :=
  (T.mem_L2PhaseSpaceSet_iff_sub _ S F hS hF f).mpr
    (T.re_inner_sub_phaseSpaceOp_lt_of_mem_L2LocalizedSet hε₁₀ hε₁₁ hS hF hf).le
theorem mem_L2PhaseSpaceSet_of_isEpsLocalized {ε : ℝ} (hε : ε ≤ 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    {f : Lp ℂ 2 T.hcm.measure} (hf : IsEpsLocalized ε (T.phaseSpaceOp S F hS hF) f) :
    f ∈ T.L2PhaseSpaceSet (2 * ε) S F hS hF :=
  (T.mem_L2PhaseSpaceSet_iff_sub _ S F hS hF f).mpr
    (T.re_inner_sub_phaseSpaceOp_le_two_mul hε hS hF hf)
/-- Eigenvalue count $n(\varepsilon, S, F) = \#\{n : \lambda_n \ge 1 - \varepsilon\}$. -/
def eigenvalueCount (lam : ℕ → ℝ) (ε : ℝ) : ℕ := {n : ℕ | 1 - ε ≤ lam n}.ncard
theorem eigenvalueCount_def (lam : ℕ → ℝ) (ε : ℝ) :
    eigenvalueCount lam ε = {n : ℕ | 1 - ε ≤ lam n}.ncard := by rw [eigenvalueCount]
theorem lt_eigenvalueCount_iff {lam : ℕ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {ε : ℝ} (hε : ε < 1) (n : ℕ) :
    n < eigenvalueCount lam ε ↔ 1 - ε ≤ lam n := by
  classical
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend (1 - ε) (sub_pos.mpr hε)
  have hfin : {k : ℕ | 1 - ε ≤ lam k}.Finite := (Set.finite_Iio M).subset fun k hk ↦
    lt_of_not_ge fun hge ↦ (abs_lt.mp (by simpa [Real.dist_eq] using hM k hge)).2.not_ge hk
  have hs : hfin.toFinset = Finset.range hfin.toFinset.card := Finset.eq_of_subset_of_card_le
    (fun k hk ↦ Finset.mem_range.mpr <| by
      have hc := Finset.card_le_card (s := Finset.Iic k) (t := hfin.toFinset) fun m hm ↦
        hfin.mem_toFinset.mpr ((hfin.mem_toFinset.mp hk).trans (hanti (Finset.mem_Iic.mp hm)))
      rw [Nat.card_Iic] at hc; omega) (by simp)
  rw [eigenvalueCount_def, Set.ncard_eq_toFinset_card _ hfin, ← Finset.mem_range, ← hs,
    hfin.mem_toFinset, Set.mem_ofPred_eq]

/-! ### 7. Theorem 5.4 / Theorem D(1): Spectral Characterization of $L^2(\varepsilon, S, F)$ -/

/-- Theorem 5.4 / Theorem D(1) (`main.tex:494-508`, `main.tex:1424-1448`): spectral
characterization of $L^2(\varepsilon, S, F)$ in terms of the eigenbasis of $L_{S,F}$. -/
theorem mem_L2PhaseSpaceSet_iff_spectral (ε : ℝ) {S F : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hF : MeasurableSet F) (hS_fin : T.hcm.measure S < ∞)
    (hF_fin : T.hcm.measure F < ∞) (f : Lp ℂ 2 T.hcm.measure) :
    let lam := T.phaseSpaceEigenvalues hS hF hS_fin hF_fin
    let φ := T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin
    let N := eigenvalueCount lam ε
    f ∈ T.L2PhaseSpaceSet ε S F hS hF ↔ (1 - ε) * ‖T.phaseSpaceKerProj S F hS hF f‖ ^ 2 +
      ∑' k, (1 - ε - lam (k + N)) * ‖⟪φ (k + N), f⟫_ℂ‖ ^ 2 ≤
        ∑ n ∈ Finset.range N, (lam n + ε - 1) * ‖⟪φ n, f⟫_ℂ‖ ^ 2 := by
  intro lam φ N
  have ha : HasSum (fun n ↦ lam n * ‖⟪φ n, f⟫_ℂ‖ ^ 2) (⟪T.phaseSpaceOp S F hS hF f, f⟫_ℂ).re :=
    T.hasSum_re_inner_phaseSpaceOp_spectral hS hF hS_fin hF_fin f
  have hb : HasSum (fun n ↦ (1 - ε) * ‖⟪φ n, f⟫_ℂ‖ ^ 2)
      ((1 - ε) * (‖f‖ ^ 2 - ‖T.phaseSpaceKerProj S F hS hF f‖ ^ 2)) :=
    (T.hasSum_norm_sq_inner_phaseSpaceEigenfunctions hS hF hS_fin hF_fin f).mul_left (1 - ε)
  have has := ha.tsum_eq.symm.trans (ha.summable.sum_add_tsum_nat_add N).symm
  have hbs := hb.tsum_eq.symm.trans (hb.summable.sum_add_tsum_nat_add N).symm
  have hts := ((summable_nat_add_iff N).mpr hb.summable).tsum_sub
    ((summable_nat_add_iff N).mpr ha.summable)
  simp_rw [← sub_mul] at hts
  rw [T.mem_L2PhaseSpaceSet_iff, hts, show ∑ n ∈ Finset.range N, (lam n + ε - 1) *
      ‖⟪φ n, f⟫_ℂ‖ ^ 2 = (∑ n ∈ Finset.range N, lam n * ‖⟪φ n, f⟫_ℂ‖ ^ 2) -
        ∑ n ∈ Finset.range N, (1 - ε) * ‖⟪φ n, f⟫_ℂ‖ ^ 2 by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring]
  constructor <;> intro h <;> linarith

/-! ### 8. Theorem 5.5 / Theorem D(2): Finite Spectral Approximation (`main.tex:1453-1464`) -/

theorem norm_sq_spectralProj_ge {ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
    {f : Lp ℂ 2 T.hcm.measure} (hf : f ∈ T.L2PhaseSpaceSet ε S F hS hF) :
    let lam := T.phaseSpaceEigenvalues hS hF hS_fin hF_fin
    let φ := T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin
    let N₀ := eigenvalueCount lam ε₀
    (1 - ε / ε₀) * ‖f‖ ^ 2 ≤ ‖∑ n ∈ Finset.range N₀, ⟪φ n, f⟫_ℂ • φ n‖ ^ 2 := by
  intro lam φ N₀
  have hN₀ := lt_eigenvalueCount_iff (T.antitone_phaseSpaceEigenvalues hS hF hS_fin hF_fin)
    (T.tendsto_phaseSpaceEigenvalues_atTop hS hF hS_fin hF_fin) hε₁
  have hnorm : ‖∑ n ∈ Finset.range N₀, ⟪φ n, f⟫_ℂ • φ n‖ ^ 2 =
      ∑ n ∈ Finset.range N₀, ‖⟪φ n, f⟫_ℂ‖ ^ 2 := by
    rw [norm_sum_sq_of_orth fun i j hij ↦ by rw [inner_smul_left, inner_smul_right,
      T.inner_phaseSpaceEigenfunctions_eq_zero hS hF hS_fin hF_fin hij, mul_zero, mul_zero]]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [norm_smul, T.norm_phaseSpaceEigenfunctions hS hF hS_fin hF_fin
        (lt_of_lt_of_le (sub_pos.mpr hε₁) ((hN₀ n).mp (Finset.mem_range.mp hn))).ne', mul_one]
  set S₁ := ∑ n ∈ Finset.range N₀, ‖⟪φ n, f⟫_ℂ‖ ^ 2
  have hk := T.hasSum_norm_sq_inner_phaseSpaceEigenfunctions hS hF hS_fin hF_fin f
  have hq := T.hasSum_re_inner_phaseSpaceOp_spectral hS hF hS_fin hF_fin f
  have hks := hk.tsum_eq.symm.trans (hk.summable.sum_add_tsum_nat_add N₀).symm
  have hqs := hq.tsum_eq.symm.trans (hq.summable.sum_add_tsum_nat_add N₀).symm
  have hhead : ∑ n ∈ Finset.range N₀, lam n * ‖⟪φ n, f⟫_ℂ‖ ^ 2 ≤ S₁ := Finset.sum_le_sum
    fun n _ ↦ mul_le_of_le_one_left (sq_nonneg _) (T.phaseSpaceEigenvalues_le_one _ _ _ _ n)
  have htail : ∑' k, lam (k + N₀) * ‖⟪φ (k + N₀), f⟫_ℂ‖ ^ 2 ≤
      (1 - ε₀) * ∑' k, ‖⟪φ (k + N₀), f⟫_ℂ‖ ^ 2 := by
    rw [← tsum_mul_left]; refine ((summable_nat_add_iff N₀).mpr hq.summable).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_right (lt_of_not_ge fun hge ↦
        absurd ((hN₀ (k + N₀)).mpr hge) (by dsimp only [N₀, lam]; omega)).le (sq_nonneg _))
      (((summable_nat_add_iff N₀).mpr hk.summable).mul_left (1 - ε₀))
  rw [T.mem_L2PhaseSpaceSet_iff] at hf; rw [hnorm, show (1 - ε / ε₀) * ‖f‖ ^ 2 =
    ((ε₀ - ε) * ‖f‖ ^ 2) / ε₀ by field_simp [hε₀.ne'], div_le_iff₀ hε₀]
  linarith [mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖T.phaseSpaceKerProj S F hS hF f‖] :
    ∑' k, ‖⟪φ (k + N₀), f⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2 - S₁) (sub_nonneg.mpr hε₁.le)]
/-- Theorem 5.5 / Theorem D(2) (Eq. `(5.24)`, `main.tex:494-508`, `main.tex:1453-1464`):
$\|f - \sum_{n < n(\varepsilon_0, S, F)} \langle \varphi_n, f \rangle \varphi_n\| \le
\sqrt{\varepsilon / \varepsilon_0} \|f\|$. -/
theorem norm_sub_spectralProj_le {ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) (hε : 0 ≤ ε)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
    {f : Lp ℂ 2 T.hcm.measure} (hf : f ∈ T.L2PhaseSpaceSet ε S F hS hF) :
    let lam := T.phaseSpaceEigenvalues hS hF hS_fin hF_fin
    let φ := T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin
    let N₀ := eigenvalueCount lam ε₀
    ‖f - ∑ n ∈ Finset.range N₀, ⟪φ n, f⟫_ℂ • φ n‖ ≤ Real.sqrt (ε / ε₀) * ‖f‖ := by
  intro lam φ N₀; set P := ∑ n ∈ Finset.range N₀, ⟪φ n, f⟫_ℂ • φ n
  have hN₀ := lt_eigenvalueCount_iff (T.antitone_phaseSpaceEigenvalues hS hF hS_fin hF_fin)
    (T.tendsto_phaseSpaceEigenvalues_atTop hS hF hS_fin hF_fin) hε₁
  have hc (n : ℕ) (hn : n ∈ Finset.range N₀) : ⟪φ n, P⟫_ℂ = ⟪φ n, f⟫_ℂ := by
    dsimp only [P]; rw [inner_sum, Finset.sum_eq_single n]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, T.norm_phaseSpaceEigenfunctions _ _ _ _
        (lt_of_lt_of_le (sub_pos.mpr hε₁) ((hN₀ n).mp (Finset.mem_range.mp hn))).ne']; simp
    · exact fun m _ hmn ↦ by rw [inner_smul_right,
        T.inner_phaseSpaceEigenfunctions_eq_zero hS hF hS_fin hF_fin hmn.symm, mul_zero]
    · exact fun hnot ↦ (hnot hn).elim
  have horth : ⟪P, f - P⟫_ℂ = 0 := by
    dsimp only [P]; rw [sum_inner]; exact Finset.sum_eq_zero fun n hn ↦ by
      rw [inner_smul_left, inner_sub_right, hc n hn, sub_self, mul_zero]
  have hp := norm_add_sq (𝕜 := ℂ) P (f - P)
  rw [add_sub_cancel, horth, map_zero, mul_zero, add_zero] at hp
  rw [← Real.sqrt_sq (norm_nonneg (f - P)), ← Real.sqrt_sq (norm_nonneg f),
    ← Real.sqrt_mul (div_nonneg hε hε₀.le)]
  exact Real.sqrt_le_sqrt
    (by linarith [T.norm_sq_spectralProj_ge hε₀ hε₁ hS hF hS_fin hF_fin hf])

/-! ### 9. Corollary 5.6: Spectral Approximation on Localized Sets (`main.tex:1483-1495`) -/

/-- Corollary 5.6(1) (Eq. `(5.26)`, `main.tex:1483-1488`): spectral approximation error bound
$\|f - P_{N_0} f\|_{2,\mu} \le \sqrt{(2\varepsilon_1 + \varepsilon_2)/\varepsilon_0}\,\|f\|_{2,\mu}$
for $f \in L^2(\varepsilon_1, \varepsilon_2, S, F)$. -/
theorem norm_sub_spectralProj_le_of_mem_L2LocalizedSet
    {ε₀ ε₁ ε₂ : ℝ} (hε₀ : 0 < ε₀) (hε₀₁ : ε₀ < 1) (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ < 1)
    (hε₂₀ : 0 < ε₂) {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hF : MeasurableSet F) (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
    {f : Lp ℂ 2 T.hcm.measure} (hf : f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF) :
    let lam := T.phaseSpaceEigenvalues hS hF hS_fin hF_fin
    let φ := T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin
    let N₀ := eigenvalueCount lam ε₀
    ‖f - ∑ n ∈ Finset.range N₀, ⟪φ n, f⟫_ℂ • φ n‖ ≤ Real.sqrt ((2 * ε₁ + ε₂) / ε₀) * ‖f‖ :=
  T.norm_sub_spectralProj_le hε₀ hε₀₁ (by linarith) hS hF hS_fin hF_fin
    (T.mem_L2PhaseSpaceSet_of_mem_L2LocalizedSet hε₁₀ hε₁₁ hS hF hf)

/-- Corollary 5.6(2) (Eq. `(5.27)`, `main.tex:1489-1493`): spectral approximation error bound
$\|f - P_{N_0} f\|_{2,\mu} \le \sqrt{2\varepsilon / \varepsilon_0}\,\|f\|_{2,\mu}$ for
$\varepsilon$-localized vectors with respect to $L_{S,F}$. -/
theorem norm_sub_spectralProj_le_of_isEpsLocalized
    {ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hε₀₁ : ε₀ < 1) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S < ∞) (hF_fin : T.hcm.measure F < ∞)
    {f : Lp ℂ 2 T.hcm.measure} (hf : IsEpsLocalized ε (T.phaseSpaceOp S F hS hF) f) :
    let lam := T.phaseSpaceEigenvalues hS hF hS_fin hF_fin
    let φ := T.phaseSpaceEigenfunctions hS hF hS_fin hF_fin
    let N₀ := eigenvalueCount lam ε₀
    ‖f - ∑ n ∈ Finset.range N₀, ⟪φ n, f⟫_ℂ • φ n‖ ≤ Real.sqrt (2 * ε / ε₀) * ‖f‖ :=
  T.norm_sub_spectralProj_le hε₀ hε₀₁ (by linarith) hS hF hS_fin hF_fin
    (T.mem_L2PhaseSpaceSet_of_isEpsLocalized hε_lt.le hS hF hf)

end FourierLikeTransform
end Papers.arxiv_1711_05418
