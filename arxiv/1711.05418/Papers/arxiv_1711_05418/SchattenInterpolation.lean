module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Papers.arxiv_1711_05418.SchattenCriteria
import PaperLib.Analysis.GammaRadonifying.SchattenAnalyticFamily
import PaperLib.Analysis.OperatorIdeal.PartialTrace
import PaperLib.Analysis.OperatorIdeal.RussoHausdorffYoung
import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Riesz–Thorin Complex Interpolation into Bounded Operators and Schatten Classes

Complex interpolation from integrable simple functions on $(X, \mu)$ into $B(H)$ and the Schatten
classes $S_p$ via Hadamard's three-lines theorem, together with continuous extension to $L^p(\mu)$
and lower-semicontinuity transfer of Schatten norm bounds, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1711_05418.integrableSimpleFuncs`,
  `Papers.arxiv_1711_05418.enorm_apply_le_of_L1_Linf_bounds`,
  `Papers.arxiv_1711_05418.gauge_schatten_apply_le_of_L1_Linf_bounds`.
* `Papers.arxiv_1711_05418.integrableSimpleFuncsToLp`,
  `Papers.arxiv_1711_05418.extendToLp`,
  `Papers.arxiv_1711_05418.gauge_schatten_extendToLp_le`.

## Source correspondence

Formalized from S. Ghobber, *Fourier-like multipliers and applications for integral operators*
(`arXiv:1711.05418v1`), Sections 4.1 and 4.2 (Theorem 4.3 at `main.tex:1067-1073` and
Corollary 4.7 at `main.tex:1175-1180`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

namespace Papers.arxiv_1711_05418

/-! ### 3. Complex interpolation `L¹/L∞ → B(H)` and `L¹/L∞ → S₁/B(H)` and `L^p` extension -/


section SimpleFuncSubmodule

variable {X : Type*} [MeasurableSpace X]

/-- The `ℂ`-submodule of `SimpleFunc X ℂ` consisting of simple functions belonging to `L¹(μ)`. -/
def integrableSimpleFuncs (μ : Measure X) : Submodule ℂ (SimpleFunc X ℂ) where
  carrier := {s : SimpleFunc X ℂ | MemLp s 1 μ}
  add_mem' ha hb := ha.add hb
  zero_mem' := MemLp.zero
  smul_mem' c _ hx := hx.const_smul c

@[simp, grind =]
theorem mem_integrableSimpleFuncs_iff (μ : Measure X) {s : SimpleFunc X ℂ} :
    s ∈ integrableSimpleFuncs μ ↔ MemLp s 1 μ := Iff.rfl

/-- Every element of `integrableSimpleFuncs μ` belongs to `L^p(μ)` for every `p : ℝ≥0∞`. -/
theorem memLp_of_mem_integrableSimpleFuncs {μ : Measure X} {s : SimpleFunc X ℂ}
    (hs : s ∈ integrableSimpleFuncs μ) (p : ℝ≥0∞) : MemLp s p μ := by
  rcases eq_or_ne p 0 with rfl | hp0; · exact SimpleFunc.memLp_zero s μ
  rcases eq_or_ne p ∞ with rfl | hptop; · exact SimpleFunc.memLp_top s μ
  exact (SimpleFunc.memLp_iff_finMeasSupp hp0 hptop).2
    ((SimpleFunc.memLp_iff_finMeasSupp one_ne_zero ENNReal.one_ne_top).1 hs)

/-- Every element of `integrableSimpleFuncs μ` has finite measure support. -/
theorem finMeasSupp_of_mem_integrableSimpleFuncs {μ : Measure X} {s : SimpleFunc X ℂ}
    (hs : s ∈ integrableSimpleFuncs μ) : s.FinMeasSupp μ :=
  (SimpleFunc.memLp_iff_finMeasSupp one_ne_zero ENNReal.one_ne_top).1 hs

/-- Indicator of a measurable finite-measure set scaled by a constant belongs to
`integrableSimpleFuncs μ`. -/
theorem indicatorConst_mem_integrableSimpleFuncs {μ : Measure X} {E : Set X}
    (hE : MeasurableSet E) (hμE : μ E < ∞) (c : ℂ) :
    SimpleFunc.piecewise E hE (SimpleFunc.const X c) 0 ∈ integrableSimpleFuncs μ := by
  rw [mem_integrableSimpleFuncs_iff,
    SimpleFunc.memLp_iff_finMeasSupp one_ne_zero ENNReal.one_ne_top,
    SimpleFunc.finMeasSupp_iff_support]
  refine lt_of_le_of_lt (measure_mono fun x hx ↦ ?_) hμE
  by_contra hxE; exact hx (by simp [SimpleFunc.piecewise_apply, hxE])

end SimpleFuncSubmodule

section ComplexInterpolation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def fiberIndicator {s : SimpleFunc X ℂ} (hs : s ∈ integrableSimpleFuncs μ)
    (c : ℂ) (hc : c ∈ s.range.filter (· ≠ 0)) : integrableSimpleFuncs μ :=
  ⟨SimpleFunc.piecewise (s ⁻¹' {c}) (s.measurableSet_fiber c) (SimpleFunc.const X (1 : ℂ)) 0,
    indicatorConst_mem_integrableSimpleFuncs (s.measurableSet_fiber c)
      ((finMeasSupp_of_mem_integrableSimpleFuncs hs).meas_preimage_singleton_ne_zero
        (Finset.mem_filter.1 hc).2) 1⟩

private def simpleFuncInterp {s : SimpleFunc X ℂ} (hs : s ∈ integrableSimpleFuncs μ)
    (p A : ℝ) (z : ℂ) : integrableSimpleFuncs μ :=
  ∑ c ∈ (s.range.filter (· ≠ 0)).attach,
    ((c.1 / (‖c.1‖ : ℂ)) * Complex.exp ((p : ℂ) * z * (Real.log (‖c.1‖ / A) : ℂ))) •
      fiberIndicator hs c.1 c.2

private lemma simpleFunc_coe_sum_apply {ι : Type*} (t : Finset ι)
    (g : ι → integrableSimpleFuncs μ) (x : X) :
    (∑ i ∈ t, g i).1 x = ∑ i ∈ t, (g i).1 x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a).1 x + (∑ i ∈ t, g i).1 x = _; rw [ih]

private lemma simpleFuncInterp_apply {s : SimpleFunc X ℂ} (hs : s ∈ integrableSimpleFuncs μ)
    (p A : ℝ) (z : ℂ) (x : X) :
    (simpleFuncInterp hs p A z).1 x =
      if s x = 0 then 0
      else (s x / (‖s x‖ : ℂ)) * Complex.exp ((p : ℂ) * z * (Real.log (‖s x‖ / A) : ℂ)) := by
  classical
  rw [simpleFuncInterp, simpleFunc_coe_sum_apply]
  have hsum_val :
      ∑ c ∈ (s.range.filter (· ≠ 0)).attach,
          (((c.1 / (‖c.1‖ : ℂ)) * Complex.exp ((p : ℂ) * z * (Real.log (‖c.1‖ / A) : ℂ))) •
            fiberIndicator hs c.1 c.2).1 x =
        ∑ c ∈ (s.range.filter (· ≠ 0)).attach,
          ((c.1 / (‖c.1‖ : ℂ)) * Complex.exp ((p : ℂ) * z * (Real.log (‖c.1‖ / A) : ℂ))) *
            (if x ∈ s ⁻¹' {c.1} then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun c _ ↦ by
      change _ * (fiberIndicator hs c.1 c.2).1 x = _
      simp [fiberIndicator, SimpleFunc.piecewise_apply]
  rw [hsum_val]
  by_cases h0 : s x = 0
  · rw [ite_eq_left h0]
    exact Finset.sum_eq_zero fun c _ ↦ by
      have hnot : x ∉ s ⁻¹' {c.1} := fun hx ↦ (Finset.mem_filter.1 c.2).2 (hx.symm.trans h0)
      simp [hnot]
  · rw [ite_eq_right h0]
    rw [Finset.sum_eq_single ⟨s x, Finset.mem_filter.2 ⟨s.mem_range_self x, h0⟩⟩]
    · simp
    · intro c _ hne; have hnot : x ∉ s ⁻¹' {c.1} := fun hx ↦ hne (Subtype.ext hx.symm); simp [hnot]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim

private lemma simpleFuncInterp_at_inv_subtype {s : SimpleFunc X ℂ}
    (hs : s ∈ integrableSimpleFuncs μ) {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    simpleFuncInterp hs p A ((1 / p : ℝ) : ℂ) = ((A⁻¹ : ℝ) : ℂ) • ⟨s, hs⟩ := by
  refine Subtype.ext ?_; ext x
  rw [simpleFuncInterp_apply]; change _ = ((A⁻¹ : ℝ) : ℂ) * s x
  by_cases h0 : s x = 0; · simp [h0]
  rw [ite_eq_right h0]; have hnx : 0 < ‖s x‖ := norm_pos_iff.2 h0
  rw [show (p : ℂ) * ((1 / p : ℝ) : ℂ) = 1 by exact_mod_cast mul_one_div_cancel hp.ne',
    one_mul, ← Complex.ofReal_exp, Real.exp_log (div_pos hnx hA), Complex.ofReal_div,
    div_mul_div_comm, mul_comm (s x), mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hnx.ne'),
    div_eq_inv_mul, Complex.ofReal_inv]

private lemma eLpNorm_top_simpleFuncInterp_le_one {s : SimpleFunc X ℂ}
    (hs : s ∈ integrableSimpleFuncs μ) (p A : ℝ) {z : ℂ} (hz0 : z.re = 0) :
    eLpNorm (simpleFuncInterp hs p A z).1 ∞ μ ≤ 1 := by
  rw [eLpNorm_exponent_top]
  · refine essSup_le_of_ae_le 1 (Eventually.of_forall fun x ↦ ?_)
    change ‖(simpleFuncInterp hs p A z).1 x‖ₑ ≤ 1; rw [simpleFuncInterp_apply]
    split_ifs with h0; · simp
    have hnx : 0 < ‖s x‖ := norm_pos_iff.2 h0
    rw [← ofReal_norm, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self hnx.ne', one_mul, Complex.norm_exp,
      show ((p : ℂ) * z * (Real.log (‖s x‖ / A) : ℂ)).re = 0 by simp [Complex.mul_re, hz0],
      Real.exp_zero, ENNReal.ofReal_one]
  · exact (simpleFuncInterp hs p A z).1.aestronglyMeasurable

private lemma eLpNorm_one_simpleFuncInterp_eq_one {s : SimpleFunc X ℂ}
    (hs : s ∈ integrableSimpleFuncs μ) {p A : ℝ} (hp : 0 < p) (hA : 0 < A)
    (hAeq : eLpNorm s (ENNReal.ofReal p) μ = ENNReal.ofReal A) {z : ℂ} (hz1 : z.re = 1) :
    eLpNorm (simpleFuncInterp hs p A z).1 1 μ = 1 := by
  have hnorm_eq (x : X) :
      ‖(simpleFuncInterp hs p A z).1 x‖ₑ = ENNReal.ofReal (A ^ (-p)) * ‖s x‖ₑ ^ p := by
    rw [simpleFuncInterp_apply]
    split_ifs with h0; · simp [h0, ENNReal.zero_rpow_of_pos hp]
    have hnx : 0 < ‖s x‖ := norm_pos_iff.2 h0
    rw [← ofReal_norm, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self hnx.ne', one_mul, Complex.norm_exp,
      show ((p : ℂ) * z * (Real.log (‖s x‖ / A) : ℂ)).re = Real.log (‖s x‖ / A) * p by
        simp [Complex.mul_re, hz1, mul_comm],
      ← Real.rpow_def_of_pos (div_pos hnx hA), Real.div_rpow hnx.le hA.le, div_eq_inv_mul,
      ← Real.rpow_neg hA.le, ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _),
      ← ENNReal.ofReal_rpow_of_nonneg hnx.le hp.le, ofReal_norm]
  rw [eLpNorm_one_eq_lintegral_eNorm]
  · simp_rw [hnorm_eq]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint_eq : ∫⁻ x, ‖s x‖ₑ ^ p ∂μ = ENNReal.ofReal (A ^ p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
        s.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hAeq
      have hpow := congrArg (· ^ p) hAeq
      change ((∫⁻ x, ‖s x‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p = ENNReal.ofReal A ^ p at hpow
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hA.le hp.le] at hpow
    rw [hint_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _), ← Real.rpow_add hA,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  · exact (simpleFuncInterp hs p A z).1.aestronglyMeasurable

private lemma diffContOnCl_and_bddAbove_interpSum {r : ℕ} {s : SimpleFunc X ℂ}
    (hs : s ∈ integrableSimpleFuncs μ) (p A : ℝ) (L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H))
    (u v : Fin r → H) (w : Fin r → ℝ) :
    let Φ : ℂ → ℂ := fun z ↦ ∑ k : Fin r,
      Complex.exp ((p : ℂ) * (1 - z) * (w k : ℂ)) * ⟪u k, L (simpleFuncInterp hs p A z) (v k)⟫_ℂ
    DiffContOnCl ℂ Φ (Complex.HadamardThreeLines.verticalStrip 0 1) ∧
      BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  classical
  intro Φ
  have hΦ_eq (z : ℂ) :
      Φ z = ∑ k : Fin r, Complex.exp ((p : ℂ) * (1 - z) * (w k : ℂ)) *
        ∑ c ∈ (s.range.filter (· ≠ 0)).attach,
          ((c.1 / (‖c.1‖ : ℂ)) * Complex.exp ((p : ℂ) * z * (Real.log (‖c.1‖ / A) : ℂ))) *
            ⟪u k, L (fiberIndicator hs c.1 c.2) (v k)⟫_ℂ :=
    Finset.sum_congr rfl fun k _ ↦ congrArg _ <| by
      simp only [simpleFuncInterp, map_sum, map_smul, sum_apply, smul_apply, inner_sum,
        inner_smul_right]
  have hΦ_diff : Differentiable ℂ Φ := by
    rw [funext hΦ_eq]
    exact Differentiable.fun_sum fun k _ ↦ Differentiable.mul (by fun_prop)
      (Differentiable.fun_sum fun c _ ↦ by fun_prop)
  let ψ : ℝ → ℝ := fun t ↦ ∑ k : Fin r, Real.exp (p * (1 - t) * w k) *
    ∑ c ∈ (s.range.filter (· ≠ 0)).attach,
      Real.exp (p * t * Real.log (‖c.1‖ / A)) * ‖⟪u k, L (fiberIndicator hs c.1 c.2) (v k)⟫_ℂ‖
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0 : ℝ) 1)
    (by fun_prop : Continuous ψ).continuousOn
  refine ⟨hΦ_diff.diffContOnCl, B, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine le_trans ?_ (hB ⟨z.re, hz, rfl⟩); rw [Function.comp_apply, hΦ_eq z]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show ((p : ℂ) * (1 - z) * (w k : ℂ)).re = p * (1 - z.re) * w k by
    simp [Complex.mul_re]]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_))
    (Real.exp_nonneg _)
  have hnc : 0 < ‖c.1‖ := norm_pos_iff.2 (Finset.mem_filter.1 c.2).2
  rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self hnc.ne', one_mul, Complex.norm_exp,
    show ((p : ℂ) * z * (Real.log (‖c.1‖ / A) : ℂ)).re = p * z.re * Real.log (‖c.1‖ / A) by
      simp [Complex.mul_re]]

private lemma hadamard_at_inv_p {p M₁ M_inf : ℝ} (hp : 1 < p) (Φ : ℂ → ℂ)
    (hΦ_dc : DiffContOnCl ℂ Φ (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hre0 : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖Φ z‖ ≤ M_inf)
    (hre1 : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖Φ z‖ ≤ M₁) :
    ‖Φ ((1 / p : ℝ) : ℂ)‖ ≤ M₁ ^ (1 / p) * M_inf ^ (1 - 1 / p) := by
  have hz₀_mem : ((1 / p : ℝ) : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
    ⟨by simp only [Complex.ofReal_re]; positivity,
     by simp only [Complex.ofReal_re]; rw [one_div]; exact inv_le_one_of_one_le₀ hp.le⟩
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ
    hz₀_mem hΦ_dc hΦ_bdd hre0 hre1
  simp only [Complex.ofReal_re] at h; rwa [mul_comm] at h

private lemma eLpNorm_one_eq_zero_of_toReal_eq_zero {s : SimpleFunc X ℂ}
    (hs : s ∈ integrableSimpleFuncs μ) {p : ℝ} (hp : 0 < p)
    (h0 : (eLpNorm s (ENNReal.ofReal p) μ).toReal = 0) : eLpNorm s 1 μ = 0 := by
  have hfin : eLpNorm s (ENNReal.ofReal p) μ ≠ ∞ :=
    (memLp_of_mem_integrableSimpleFuncs hs (ENNReal.ofReal p)).eLpNorm_lt_top.ne
  exact (eLpNorm_eq_zero_iff one_ne_zero).2 <|
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp).ne').1 <| by
      rw [← ENNReal.ofReal_toReal hfin, h0, ENNReal.ofReal_zero]

private lemma opNorm_interp_re_zero_le (p A : ℝ) {M_inf : ℝ} (hMinf : 0 ≤ M_inf)
    {L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H)}
    (hLinf : ∀ s : integrableSimpleFuncs μ, ‖L s‖ₑ ≤ ENNReal.ofReal M_inf * eLpNorm s.1 ∞ μ)
    {s : SimpleFunc X ℂ} (hs : s ∈ integrableSimpleFuncs μ) {z : ℂ} (hz0 : z.re = 0) :
    ‖L (simpleFuncInterp hs p A z)‖ ≤ M_inf := by
  have h1 := (hLinf (simpleFuncInterp hs p A z)).trans
    (mul_le_mul_right (eLpNorm_top_simpleFuncInterp_le_one hs p A hz0) _)
  rw [mul_one, ← ofReal_norm] at h1; exact (ENNReal.ofReal_le_ofReal_iff hMinf).1 h1

private lemma norm_inner_apply_le_of_unit {u v : H} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    {T : H →L[ℂ] H} {C : ℝ} (hT : ‖T‖ ≤ C) : ‖⟪u, T v⟫_ℂ‖ ≤ C :=
  (norm_inner_le_norm _ _).trans <|
    (mul_le_mul hu (T.le_opNorm v) (norm_nonneg _) zero_le_one).trans <| by
      have := norm_nonneg T; nlinarith [norm_nonneg v]

/-- **Complex interpolation from `L¹` and `L∞` into `B(H)` (operator-norm Riesz–Thorin).**
If a `ℂ`-linear map `L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H)` satisfies
`‖L s‖ₑ ≤ ENNReal.ofReal M₁ * eLpNorm s 1 μ` and `‖L s‖ₑ ≤ ENNReal.ofReal M_inf * eLpNorm s ∞ μ`
with `0 ≤ M₁` and `0 ≤ M_inf`, then for every `1 < p` and every `s ∈ integrableSimpleFuncs μ`,
`‖L s‖ₑ ≤ ENNReal.ofReal (M₁ ^ (1 / p) * M_inf ^ (1 - 1 / p)) * eLpNorm s (ENNReal.ofReal p) μ`.
-/
theorem enorm_apply_le_of_L1_Linf_bounds
    {M₁ M_inf p : ℝ} (hM₁ : 0 ≤ M₁) (hMinf : 0 ≤ M_inf) (hp : 1 < p)
    (L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H))
    (hL₁ : ∀ s : integrableSimpleFuncs μ, ‖L s‖ₑ ≤ ENNReal.ofReal M₁ * eLpNorm s.1 1 μ)
    (hLinf : ∀ s : integrableSimpleFuncs μ, ‖L s‖ₑ ≤ ENNReal.ofReal M_inf * eLpNorm s.1 ∞ μ)
    (s : integrableSimpleFuncs μ) :
    ‖L s‖ₑ ≤
      ENNReal.ofReal (M₁ ^ (1 / p) * M_inf ^ (1 - 1 / p)) * eLpNorm s.1 (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hfin_p : eLpNorm s.1 (ENNReal.ofReal p) μ ≠ ∞ :=
    (memLp_of_mem_integrableSimpleFuncs s.2 (ENNReal.ofReal p)).eLpNorm_lt_top.ne
  set A : ℝ := (eLpNorm s.1 (ENNReal.ofReal p) μ).toReal
  have hA_ofReal : eLpNorm s.1 (ENNReal.ofReal p) μ = ENNReal.ofReal A :=
    (ENNReal.ofReal_toReal hfin_p).symm
  have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
  rcases hA_nonneg.eq_or_lt with hA0 | hA_pos
  · have hs1 := eLpNorm_one_eq_zero_of_toReal_eq_zero s.2 hp_pos hA0.symm
    have hLs0 : ‖L s‖ₑ = 0 := le_antisymm (by simpa [hs1] using hL₁ s) bot_le; simp [hLs0]
  rw [hA_ofReal, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbound_inner (u v : H) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      ‖⟪u, L s v⟫_ℂ‖ ≤ M₁ ^ (1 / p) * M_inf ^ (1 - 1 / p) * A := by
    obtain ⟨hΦ_dc, hΦ_bdd⟩ :=
      diffContOnCl_and_bddAbove_interpSum s.2 p A L (fun _ : Fin 1 ↦ u) (fun _ ↦ v) (fun _ ↦ 0)
    let Φ : ℂ → ℂ := fun z ↦ ⟪u, L (simpleFuncInterp s.2 p A z) v⟫_ℂ
    have hΦ_id : (fun z ↦ ∑ k : Fin 1, Complex.exp ((p : ℂ) * (1 - z) * ((0 : ℝ) : ℂ)) *
        ⟪u, L (simpleFuncInterp s.2 p A z) v⟫_ℂ) = Φ := by ext z; simp [Φ]
    rw [hΦ_id] at hΦ_dc hΦ_bdd
    have hhad := hadamard_at_inv_p hp Φ hΦ_dc hΦ_bdd
      (fun z hz ↦ norm_inner_apply_le_of_unit hu hv
        (opNorm_interp_re_zero_le p A hMinf hLinf s.2 hz))
      (fun z hz ↦ norm_inner_apply_le_of_unit hu hv <| by
        have h1 := hL₁ (simpleFuncInterp s.2 p A z)
        rw [eLpNorm_one_simpleFuncInterp_eq_one s.2 hp_pos hA_pos hA_ofReal hz, mul_one,
          ← ofReal_norm] at h1
        exact (ENNReal.ofReal_le_ofReal_iff hM₁).1 h1)
    have hΦ_z₀ : Φ ((1 / p : ℝ) : ℂ) = ((A⁻¹ : ℝ) : ℂ) * ⟪u, L s v⟫_ℂ := by
      dsimp only [Φ]
      rw [simpleFuncInterp_at_inv_subtype s.2 hp_pos hA_pos, map_smul, smul_apply, inner_smul_right]
    rw [hΦ_z₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hA_pos.le)] at hhad
    have hmul := mul_le_mul_of_nonneg_right hhad hA_pos.le
    rwa [mul_comm (A⁻¹), mul_assoc, inv_mul_cancel₀ hA_pos.ne', mul_one] at hmul
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0; · simp [hv]
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  by_cases hLv : L s v = 0; · rw [hLv, norm_zero]; positivity
  have hnLv : 0 < ‖L s v‖ := norm_pos_iff.2 hLv
  let u₀ : H := ((‖L s v‖⁻¹ : ℝ) : ℂ) • L s v; let v₀ : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu₀ : ‖u₀‖ ≤ 1 := by
    simp [u₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnLv.le), inv_mul_cancel₀ hnLv.ne']
  have hv₀ : ‖v₀‖ ≤ 1 := by
    simp [v₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnv.le), inv_mul_cancel₀ hnv.ne']
  have hcalc : ‖⟪u₀, L s v₀⟫_ℂ‖ = ‖L s v‖ / ‖v‖ := by
    simp only [u₀, v₀, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, Complex.norm_real, RCLike.norm_ofReal,
      Real.norm_of_nonneg (inv_nonneg.2 hnLv.le), Real.norm_of_nonneg (inv_nonneg.2 hnv.le),
      abs_norm]
    field_simp [hnLv.ne', hnv.ne']
  have hb := hbound_inner u₀ v₀ hu₀ hv₀; rwa [hcalc, div_le_iff₀ hnv] at hb

/-- **Complex interpolation from `(L¹, S₁)` and `(L∞, B(H))` to `(L^p, S_p)` (Schatten-class
Riesz–Thorin).** If a `ℂ`-linear map `L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H)` satisfies
`(L s).nuclearENorm ≤ ENNReal.ofReal M₁ * eLpNorm s 1 μ` and
`‖L s‖ₑ ≤ ENNReal.ofReal M_inf * eLpNorm s ∞ μ` with `0 ≤ M₁` and `0 ≤ M_inf`, then for every
`1 < p` and every `s ∈ integrableSimpleFuncs μ`,
`(schatten ℂ p hp.le).gauge (L s) ≤ ENNReal.ofReal (M₁^(1/p) * M_inf^(1 - 1/p)) * eLpNorm s p μ`.
-/
theorem gauge_schatten_apply_le_of_L1_Linf_bounds [CompleteSpace H]
    {M₁ M_inf p : ℝ} (hM₁ : 0 ≤ M₁) (hMinf : 0 ≤ M_inf) (hp : 1 < p)
    (L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H))
    (hL₁ : ∀ s : integrableSimpleFuncs μ,
      (L s).nuclearENorm ≤ ENNReal.ofReal M₁ * eLpNorm s.1 1 μ)
    (hLinf : ∀ s : integrableSimpleFuncs μ, ‖L s‖ₑ ≤ ENNReal.ofReal M_inf * eLpNorm s.1 ∞ μ)
    (s : integrableSimpleFuncs μ) :
    (TauCeti.OperatorIdealFamily.schatten ℂ p hp.le).gauge (L s) ≤
      ENNReal.ofReal (M₁ ^ (1 / p) * M_inf ^ (1 - 1 / p)) * eLpNorm s.1 (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hfin_p : eLpNorm s.1 (ENNReal.ofReal p) μ ≠ ∞ :=
    (memLp_of_mem_integrableSimpleFuncs s.2 (ENNReal.ofReal p)).eLpNorm_lt_top.ne
  set A : ℝ := (eLpNorm s.1 (ENNReal.ofReal p) μ).toReal
  have hA_ofReal : eLpNorm s.1 (ENNReal.ofReal p) μ = ENNReal.ofReal A :=
    (ENNReal.ofReal_toReal hfin_p).symm
  have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
  rcases hA_nonneg.eq_or_lt with hA0 | hA_pos
  · have hs1 := eLpNorm_one_eq_zero_of_toReal_eq_zero s.2 hp_pos hA0.symm
    have hLs_nuc0 : (L s).nuclearENorm = 0 := le_antisymm (by simpa [hs1] using hL₁ s) bot_le
    have hLs0 : L s = 0 :=
      eNorm_eq_zero.1 (le_antisymm ((L s).enorm_le_nuclearENorm.trans_eq hLs_nuc0) bot_le)
    rw [hLs0, (TauCeti.OperatorIdealFamily.schatten ℂ p hp.le).gauge_zero]; exact bot_le
  rw [hA_ofReal, ← ENNReal.ofReal_mul (by positivity)]
  refine TauCeti.OperatorIdealFamily.gauge_schatten_le_of_forall_finiteDimensional_starProjection
    hp.le (L s) fun U _ V _ ↦ ?_
  set C : H →L[ℂ] H := U.starProjection ∘L L s ∘L V.starProjection
  have hC_fin : (C : H →ₗ[ℂ] H).HasFiniteRange :=
    hasFiniteRange_starProjection_comp U (L s) V
  obtain ⟨r, e, f, sv, he, hf, hsv, hC_eq⟩ := TauCeti.exists_fin_svd_of_hasFiniteRange hC_fin
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hC0 : C = 0 := by simpa using hC_eq
    rw [hC0, (TauCeti.OperatorIdealFamily.schatten ℂ p hp.le).gauge_zero]; exact bot_le
  have hinner_C (k : Fin r) : ⟪f k, C (e k)⟫_ℂ = (sv k : ℂ) := by
    rw [svd_apply_eq he sv hC_eq k, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hf.1 k]; simp
  set S : ℝ := (∑ k : Fin r, sv k ^ p) ^ (1 / p)
  have hS_pow : S ^ p = ∑ k : Fin r, sv k ^ p := by
    dsimp only [S]; rw [one_div, Real.rpow_inv_rpow
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hsv k).le _) hp_pos.ne']
  have hS_pos : 0 < S := Real.rpow_pos_of_pos (Finset.sum_pos
    (fun k _ ↦ Real.rpow_pos_of_pos (hsv k) p) (Finset.univ_nonempty_iff.2 ⟨⟨0, hr⟩⟩)) _
  have hgauge_C : (TauCeti.OperatorIdealFamily.schatten ℂ p hp.le).gauge C = ENNReal.ofReal S := by
    rw [hC_eq, TauCeti.gauge_schatten_sum_rankOne_orthonormal he hf _ hp.le]
    have hsum_enn : ∑ k : Fin r, ‖(sv k : ℂ)‖ₑ ^ p = ENNReal.ofReal (S ^ p) := by
      rw [hS_pow, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (hsv k).le _]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hsv k).le,
          ENNReal.ofReal_rpow_of_nonneg (hsv k).le hp_pos.le]
    rw [hsum_enn, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hS_pos.le _) (by positivity),
      ← Real.rpow_mul hS_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [hgauge_C]; refine ENNReal.ofReal_le_ofReal ?_
  let u : Fin r → H := fun k ↦ U.starProjection (f k)
  let v : Fin r → H := fun k ↦ V.starProjection (e k)
  have hC_inner_eq (T : H →L[ℂ] H) (k : Fin r) :
      ⟪f k, (U.starProjection ∘L T ∘L V.starProjection) (e k)⟫_ℂ = ⟪u k, T (v k)⟫_ℂ := by
    simp only [u, v, ContinuousLinearMap.comp_apply]
    exact (Submodule.inner_starProjection_left_eq_right U _ _).symm
  let Φ : ℂ → ℂ := fun z ↦ ∑ k : Fin r,
    Complex.exp ((p : ℂ) * (1 - z) * (Real.log (sv k / S) : ℂ)) *
      ⟪u k, L (simpleFuncInterp s.2 p A z) (v k)⟫_ℂ
  obtain ⟨hΦ_dc, hΦ_bdd⟩ :=
    diffContOnCl_and_bddAbove_interpSum s.2 p A L u v (fun k ↦ Real.log (sv k / S))
  have hΦ_re0 : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖Φ z‖ ≤ M_inf := fun z hz ↦ by
    have hL_le := opNorm_interp_re_zero_le p A hMinf hLinf s.2 hz
    calc ‖Φ z‖ ≤ ∑ k : Fin r, (sv k / S) ^ p * M_inf :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_exp, show ((p : ℂ) * (1 - z) * (Real.log (sv k / S) : ℂ)).re
              = Real.log (sv k / S) * p by simp [Complex.mul_re, show z.re = 0 from hz, mul_comm],
              ← Real.rpow_def_of_pos (div_pos (hsv k) hS_pos)]
            exact mul_le_mul_of_nonneg_left (norm_inner_apply_le_of_unit
              ((U.norm_starProjection_apply_le (f k)).trans_eq (hf.1 k))
              ((V.norm_starProjection_apply_le (e k)).trans_eq (he.1 k)) hL_le)
              (Real.rpow_nonneg (div_pos (hsv k) hS_pos).le _)
      _ = (∑ k : Fin r, sv k ^ p) / S ^ p * M_inf := by
          rw [← Finset.sum_mul, Finset.sum_div]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ Real.div_rpow (hsv k).le hS_pos.le p
      _ = M_inf := by rw [← hS_pow, div_self (Real.rpow_pos_of_pos hS_pos p).ne', one_mul]
  have hΦ_re1 : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖Φ z‖ ≤ M₁ := fun z hz ↦ by
    set Tz : H →L[ℂ] H := L (simpleFuncInterp s.2 p A z)
    have hTz_nuc : Tz.nuclearENorm ≤ ENNReal.ofReal M₁ := by
      have h1 := hL₁ (simpleFuncInterp s.2 p A z)
      rwa [eLpNorm_one_simpleFuncInterp_eq_one s.2 hp_pos hA_pos hA_ofReal hz, mul_one] at h1
    set Cz : H →L[ℂ] H := U.starProjection ∘L Tz ∘L V.starProjection
    have hCz_nuc : Cz.nuclearENorm ≤ ENNReal.ofReal M₁ :=
      (ContinuousLinearMap.nuclearENorm_comp_comp_le _ _ _).trans <| by
        calc ‖U.starProjection‖ₑ * Tz.nuclearENorm * ‖V.starProjection‖ₑ
            ≤ 1 * ENNReal.ofReal M₁ * 1 := by
              gcongr <;> rw [← ofReal_norm, ← ENNReal.ofReal_one] <;>
                exact ENNReal.ofReal_le_ofReal (Submodule.starProjection_norm_le _)
          _ = ENNReal.ofReal M₁ := by simp
    let w : Fin r → ℂ := fun k ↦ Complex.exp ((p : ℂ) * (1 - z) * (Real.log (sv k / S) : ℂ))
    have hw_norm (k : Fin r) : ‖w k‖ = 1 := by
      rw [Complex.norm_exp, show ((p : ℂ) * (1 - z) * (Real.log (sv k / S) : ℂ)).re = 0 by
        simp [Complex.mul_re, show z.re = 1 from hz], Real.exp_zero]
    let f' : Fin r → H := fun k ↦ star (w k) • f k
    have hf' : Orthonormal ℂ f' := ⟨fun k ↦ by simp [f', norm_smul, hw_norm k, hf.1 k],
      fun i j hij ↦ by simp [f', inner_smul_left, inner_smul_right, hf.2 hij]⟩
    rw [show Φ z = ∑ k : Fin r, ⟪f' k, Cz (e k)⟫_ℂ from Finset.sum_congr rfl fun k _ ↦ by
      rw [← hC_inner_eq Tz k]; simp only [f', w, Cz, inner_smul_left, starRingEnd_apply, star_star]]
    refine (Cz.norm_sum_inner_le_kyFanGauge hf' he).trans ?_
    have h1 := (Cz.kyFanGauge_le_nuclearENorm (Fintype.card (Fin r))).trans hCz_nuc
    rw [← ENNReal.ofReal_coe_nnreal] at h1; exact (ENNReal.ofReal_le_ofReal_iff hM₁).1 h1
  have hhad := hadamard_at_inv_p hp Φ hΦ_dc hΦ_bdd hΦ_re0 hΦ_re1
  have hΦ_z₀ : Φ ((1 / p : ℝ) : ℂ) = (((S / A : ℝ) : ℂ)) := by
    have hL_z₀ : L (simpleFuncInterp s.2 p A ((1 / p : ℝ) : ℂ)) = ((A⁻¹ : ℝ) : ℂ) • L s := by
      rw [simpleFuncInterp_at_inv_subtype s.2 hp_pos hA_pos, map_smul]
    calc Φ ((1 / p : ℝ) : ℂ)
        = (((∑ k : Fin r, sv k ^ p / (S ^ (p - 1) * A) : ℝ) : ℂ)) := by
          rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hL_z₀, smul_apply, inner_smul_right, ← hC_inner_eq (L s) k, hinner_C k,
            show (p : ℂ) * (1 - ((1 / p : ℝ) : ℂ)) = ((p - 1 : ℝ) : ℂ) by
              exact_mod_cast (show p * (1 - 1 / p) = p - 1 by field_simp [hp_pos.ne']),
            ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm (p - 1),
            ← Real.rpow_def_of_pos (div_pos (hsv k) hS_pos), ← Complex.ofReal_mul,
            ← Complex.ofReal_mul]; congr 1
          rw [Real.div_rpow (hsv k).le hS_pos.le,
            show sv k ^ (p - 1) / S ^ (p - 1) * (A⁻¹ * sv k) =
              (sv k ^ (p - 1) * sv k) / (S ^ (p - 1) * A) by ring,
            ← Real.rpow_add_one (hsv k).ne', sub_add_cancel]
      _ = (((S / A : ℝ) : ℂ)) := by
          congr 1; rw [← Finset.sum_div, ← hS_pow,
            show S ^ p = S ^ (p - 1) * S by rw [← Real.rpow_add_one hS_pos.ne', sub_add_cancel]]
          field_simp [(Real.rpow_pos_of_pos hS_pos (p - 1)).ne', hA_pos.ne']
  rw [hΦ_z₀, Complex.norm_real, Real.norm_of_nonneg (div_pos hS_pos hA_pos).le,
    div_le_iff₀ hA_pos] at hhad
  exact hhad

end ComplexInterpolation

/-! ### 4. Extension from integrable simple functions to `Lp` with Schatten bounds -/

section ExtendToLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Canonical `ℂ`-linear inclusion of `integrableSimpleFuncs μ` into `Lp ℂ (ENNReal.ofReal p) μ`.
-/
def integrableSimpleFuncsToLp (p : ℝ) :
    integrableSimpleFuncs μ →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p) μ where
  toFun s := (memLp_of_mem_integrableSimpleFuncs s.2 (ENNReal.ofReal p)).toLp s.1
  map_add' s t := (MemLp.toLp_add (memLp_of_mem_integrableSimpleFuncs s.2 _)
    (memLp_of_mem_integrableSimpleFuncs t.2 _)).symm
  map_smul' c s := (MemLp.toLp_const_smul c (memLp_of_mem_integrableSimpleFuncs s.2 _)).symm

/-- Definitional formula for `integrableSimpleFuncsToLp`. -/
theorem integrableSimpleFuncsToLp_def (p : ℝ) (s : integrableSimpleFuncs μ) :
    integrableSimpleFuncsToLp p s =
      (memLp_of_mem_integrableSimpleFuncs s.2 (ENNReal.ofReal p)).toLp s.1 := by rfl

@[simp, grind =]
theorem norm_integrableSimpleFuncsToLp {p : ℝ} (hp : 1 ≤ p) (s : integrableSimpleFuncs μ) :
    ‖integrableSimpleFuncsToLp p s‖ = (eLpNorm s.1 (ENNReal.ofReal p) μ).toReal := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
  rw [integrableSimpleFuncsToLp_def, Lp.norm_toLp]

/-- The image of `integrableSimpleFuncsToLp p` is dense in `Lp ℂ (ENNReal.ofReal p) μ` for
every `1 ≤ p`. -/
theorem denseRange_integrableSimpleFuncsToLp {p : ℝ} (hp : 1 ≤ p) :
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
    DenseRange (integrableSimpleFuncsToLp (μ := μ) p) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine Dense.mono ?_ (Lp.simpleFunc.denseRange (E := ℂ) (μ := μ) ENNReal.ofReal_ne_top)
  rintro _ ⟨g, rfl⟩
  let sf : SimpleFunc X ℂ := Lp.simpleFunc.toSimpleFunc g
  have hsf_int : sf ∈ integrableSimpleFuncs μ :=
    (SimpleFunc.memLp_iff_finMeasSupp one_ne_zero ENNReal.one_ne_top).2
      ((SimpleFunc.memLp_iff_finMeasSupp (ENNReal.ofReal_pos.2 hp_pos).ne' ENNReal.ofReal_ne_top).1
        (Lp.simpleFunc.memLp g))
  refine ⟨⟨sf, hsf_int⟩, ?_⟩
  rw [integrableSimpleFuncsToLp_def]
  change MemLp.toLp sf (memLp_of_mem_integrableSimpleFuncs hsf_int (ENNReal.ofReal p)) =
    (g : Lp ℂ _ μ)
  rw [← Lp.simpleFunc.toLp_eq_toLp sf, Lp.simpleFunc.toLp_toSimpleFunc]

private lemma norm_le_of_enorm_le_ofReal {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    {L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H)}
    (hL : ∀ s : integrableSimpleFuncs μ,
      ‖L s‖ₑ ≤ ENNReal.ofReal C * eLpNorm s.1 (ENNReal.ofReal p) μ)
    (s : integrableSimpleFuncs μ) :
    ‖L s‖ ≤ C * ‖integrableSimpleFuncsToLp p s‖ := by
  have hfin : eLpNorm s.1 (ENNReal.ofReal p) μ ≠ ∞ :=
    (memLp_of_mem_integrableSimpleFuncs s.2 (ENNReal.ofReal p)).eLpNorm_lt_top.ne
  have h1 := hL s
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hC,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg)] at h1
  rwa [norm_integrableSimpleFuncsToLp hp]

section CompleteTarget

variable [CompleteSpace H]

/-- **Continuous extension of a linear operator from `integrableSimpleFuncs μ` to `L^p(μ)`.**
Given `1 ≤ p` and a `ℂ`-linear map `L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H)` bounded in
operator norm by `C * ‖s‖_p`, `extendToLp p hp L` is its canonical extension to a continuous linear
map `Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] (H →L[ℂ] H)`. -/
def extendToLp (p : ℝ) (hp : 1 ≤ p) (L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H)) :
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
    Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] (H →L[ℂ] H) :=
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
  L.extendOfNorm (integrableSimpleFuncsToLp (μ := μ) p)

/-- Definitional characterization of `extendToLp`. -/
theorem extendToLp_def (p : ℝ) (hp : 1 ≤ p) (L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H)) :
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
    extendToLp p hp L = L.extendOfNorm (integrableSimpleFuncsToLp (μ := μ) p) := by rfl

/-- On integrable simple functions, `extendToLp` agrees with `L`. -/
theorem extendToLp_apply_simpleFunc {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H))
    (hL : ∀ s : integrableSimpleFuncs μ,
      ‖L s‖ₑ ≤ ENNReal.ofReal C * eLpNorm s.1 (ENNReal.ofReal p) μ)
    (s : integrableSimpleFuncs μ) :
    extendToLp p hp L (integrableSimpleFuncsToLp p s) = L s := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
  exact L.extendOfNorm_eq (denseRange_integrableSimpleFuncsToLp hp)
    ⟨C, norm_le_of_enorm_le_ofReal hp hC hL⟩ s

/-- The operator norm of `extendToLp p hp L` is at most `C`. -/
theorem opNorm_extendToLp_le {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H))
    (hL : ∀ s : integrableSimpleFuncs μ,
      ‖L s‖ₑ ≤ ENNReal.ofReal C * eLpNorm s.1 (ENNReal.ofReal p) μ) :
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
    ‖extendToLp p hp L‖ ≤ C := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
  exact L.opNorm_extendOfNorm_le (denseRange_integrableSimpleFuncsToLp hp) hC
    (norm_le_of_enorm_le_ofReal hp hC hL)

/-- Uniqueness of the continuous extension `extendToLp p hp L`. -/
theorem extendToLp_unique {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H))
    (hL : ∀ s : integrableSimpleFuncs μ,
      ‖L s‖ₑ ≤ ENNReal.ofReal C * eLpNorm s.1 (ENNReal.ofReal p) μ)
    (G : have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
        ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
      Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] (H →L[ℂ] H))
    (hG : ∀ s : integrableSimpleFuncs μ, G (integrableSimpleFuncsToLp p s) = L s) :
    extendToLp p hp L = G := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
  exact L.extendOfNorm_unique (denseRange_integrableSimpleFuncsToLp hp) C
    (norm_le_of_enorm_le_ofReal hp hC hL) G (LinearMap.ext hG)

/-- **Schatten `S_p` bound on all of `L^p(μ)` by lower semicontinuity.**
If `L` satisfies the operator-norm bound with constant `C` and the Schatten `S_p` bound with
constant `C_S` on `integrableSimpleFuncs μ`, then `extendToLp p hp L σ` satisfies
`(schatten ℂ p hp).gauge (extendToLp p hp L σ) ≤ ENNReal.ofReal C_S * ‖σ‖ₑ` for every
`σ : Lp ℂ (ENNReal.ofReal p) μ`. -/
theorem gauge_schatten_extendToLp_le {p C C_S : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (L : integrableSimpleFuncs μ →ₗ[ℂ] (H →L[ℂ] H))
    (hL : ∀ s : integrableSimpleFuncs μ,
      ‖L s‖ₑ ≤ ENNReal.ofReal C * eLpNorm s.1 (ENNReal.ofReal p) μ)
    (hLS : ∀ s : integrableSimpleFuncs μ,
      (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge (L s) ≤
        ENNReal.ofReal C_S * eLpNorm s.1 (ENNReal.ofReal p) μ)
    (σ : Lp ℂ (ENNReal.ofReal p) μ) :
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
    (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge (extendToLp p hp L σ) ≤
      ENNReal.ofReal C_S * ‖σ‖ₑ := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨u, hu_mem, hu_tend⟩ :=
    mem_closure_iff_seq_limit.1 (denseRange_integrableSimpleFuncsToLp (μ := μ) hp σ)
  choose seq hseq using fun n ↦ hu_mem n
  have hseq_tend : Tendsto (fun n ↦ integrableSimpleFuncsToLp (μ := μ) p (seq n)) atTop (𝓝 σ) := by
    simpa only [hseq] using hu_tend
  have hL_tend := (extendToLp p hp L).continuous.continuousAt.tendsto.comp hseq_tend
  have hnorm_tend := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C_S)
    (continuous_eNorm.continuousAt.tendsto.comp hseq_tend) (Or.inr ENNReal.ofReal_ne_top)
  have hlsc := TauCeti.OperatorIdealFamily.lowerSemicontinuous_gauge_schatten (𝕜 := ℂ) (E := H)
    (F := H) p hp (extendToLp p hp L σ)
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ge_of_tendsto hnorm_tend
    ((hL_tend.eventually (hlsc a ha)).mono fun n hn ↦ hn.le.trans ?_)
  change (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge
    (extendToLp p hp L (integrableSimpleFuncsToLp (μ := μ) p (seq n))) ≤ _
  rw [extendToLp_apply_simpleFunc hp hC L hL (seq n)]
  refine (hLS (seq n)).trans_eq ?_
  have hfin : eLpNorm (seq n).1 (ENNReal.ofReal p) μ ≠ ∞ :=
    (memLp_of_mem_integrableSimpleFuncs (seq n).2 (ENNReal.ofReal p)).eLpNorm_lt_top.ne
  rw [Function.comp_apply, ← ofReal_norm, norm_integrableSimpleFuncsToLp hp (seq n),
    ENNReal.ofReal_toReal hfin]

end CompleteTarget

end ExtendToLp


end Papers.arxiv_1711_05418
