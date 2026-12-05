module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Svitlana Konareva,
   "Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space
   (in Russian)", arXiv:1703.04655v1, https://arxiv.org/abs/1703.04655. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
public import TauCeti.MeasureTheory.Function.BoundedBorel

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Moduli of Continuity in Hilbert Spaces

Formalization of Sections 3 and 4 (and the spectral infimum functionals `GFunc`, `HFunc` and
function class `InPsiClass` from Section 6) of Babenko and Konareva,
*Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space
(in Russian)*, `arXiv:1703.04655v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
on canonical `TauCeti.ProjValMeasure ℝ H` and `TauCeti.BoundedBorelFunction ℝ` carriers.

## Main declarations

- Function classes and weights: `InPhiClass`, `AssociatedPsi`, `InPsiClass`, `psiMean`,
  `IsWeight`, `IsNormalizedWeight`.
- Generalized differences and moduli: `genDiffSymbol`, `genDiff`, `genModulus`,
  `weightedGenModulus`, `norm_sq_genDiff`, `continuous_norm_genDiff`,
  `weightedGenModulus_two_sq`, `tendsto_weightedGenModulus_atTop`,
  `weightedGenModulus_two_le`, `weightedGenModulus_two_le_genModulus`.
- Averaging kernel and infimum functionals: `gammaKernel`, `continuous_gammaKernel`,
  `gammaKernel_eq_zero_iff`, `tendsto_gammaKernel_atTop`, `tendsto_gammaKernel_atBot`,
  `exists_pos_le_gammaKernel`, `GFunc`, `GFunc_pos`, `GFunc_scaling`, `HFunc`,
  `HFunc_eq_zero`.
-/

public section

namespace Papers.arxiv_1703_04655

open MeasureTheory Filter Set Topology

/-! ### 1. Function Classes & Weights -/

section FunctionClasses

/-- The class `Φ` of continuous, nonnegative, `2π`-periodic functions on `ℝ` with nowhere dense
zero set and vanishing at `0`. -/
def InPhiClass (ψ : ℝ → ℝ) : Prop :=
  Continuous ψ ∧ (∀ t : ℝ, 0 ≤ ψ t) ∧ Function.Periodic ψ (2 * Real.pi) ∧
    IsNowhereDense {t : ℝ | ψ t = 0} ∧ ψ 0 = 0

theorem inPhiClass_def (ψ : ℝ → ℝ) :
    InPhiClass ψ = (Continuous ψ ∧ (∀ t : ℝ, 0 ≤ ψ t) ∧ Function.Periodic ψ (2 * Real.pi) ∧
      IsNowhereDense {t : ℝ | ψ t = 0} ∧ ψ 0 = 0) := by rfl

theorem inPhiClass_iff {ψ : ℝ → ℝ} :
    InPhiClass ψ ↔ Continuous ψ ∧ (∀ t : ℝ, 0 ≤ ψ t) ∧ Function.Periodic ψ (2 * Real.pi) ∧
      IsNowhereDense {t : ℝ | ψ t = 0} ∧ ψ 0 = 0 := by rfl

theorem InPhiClass.continuous {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) : Continuous ψ := hψ.1
theorem InPhiClass.nonneg {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) (t : ℝ) : 0 ≤ ψ t := hψ.2.1 t
theorem InPhiClass.periodic {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) :
    Function.Periodic ψ (2 * Real.pi) := hψ.2.2.1
theorem InPhiClass.isNowhereDense_zero {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) :
    IsNowhereDense {t : ℝ | ψ t = 0} := hψ.2.2.2.1
theorem InPhiClass.map_zero {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) : ψ 0 = 0 := hψ.2.2.2.2

/-- Every function in `InPhiClass` is globally bounded above by a nonnegative constant. -/
theorem InPhiClass.bounded {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ψ t ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  obtain ⟨s, hs, hts⟩ := hψ.periodic.exists_mem_Ico₀ Real.two_pi_pos t
  rw [hts]
  exact ((le_abs_self (ψ s)).trans (hM s (Set.Ico_subset_Icc_self hs))).trans (le_max_left _ _)

/-- Every function in `InPhiClass` takes a strictly positive value on every nonempty open
interval. -/
theorem InPhiClass.exists_pos_in_Ioo {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, 0 < ψ t := by
  by_contra h
  push Not at h
  have hsub : Set.Ioo a b ⊆ {t : ℝ | ψ t = 0} := fun t ht ↦ le_antisymm (h t ht) (hψ.nonneg t)
  have hint : interior {t : ℝ | ψ t = 0} = ∅ :=
    (isClosed_singleton.preimage hψ.continuous).isNowhereDense_iff.1 hψ.isNowhereDense_zero
  have hmem : (a + b) / 2 ∈ interior {t : ℝ | ψ t = 0} :=
    interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
  rw [hint] at hmem
  exact hmem

/-- The real spectral symbol `t ↦ ‖φ (exp (i t))‖ ^ 2` associated to `φ : ℂ → ℂ`. -/
noncomputable def AssociatedPsi (φ : ℂ → ℂ) (t : ℝ) : ℝ :=
  ‖φ (Complex.exp (Complex.I * t))‖ ^ 2

theorem associatedPsi_def (φ : ℂ → ℂ) :
    AssociatedPsi φ = fun t : ℝ ↦ ‖φ (Complex.exp (Complex.I * t))‖ ^ 2 := by rfl

@[simp]
theorem associatedPsi_apply (φ : ℂ → ℂ) (t : ℝ) :
    AssociatedPsi φ t = ‖φ (Complex.exp (Complex.I * t))‖ ^ 2 := by rfl

theorem AssociatedPsi.nonneg (φ : ℂ → ℂ) (t : ℝ) : 0 ≤ AssociatedPsi φ t := sq_nonneg _

theorem AssociatedPsi.periodic (φ : ℂ → ℂ) :
    Function.Periodic (AssociatedPsi φ) (2 * Real.pi) := fun t ↦ by
  simp only [associatedPsi_apply]
  have hexp : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) := by
    push_cast
    rw [mul_add, Complex.exp_add, show Complex.I * (2 * (Real.pi : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

theorem AssociatedPsi.continuous {φ : ℂ → ℂ} (hφ : Continuous φ) :
    Continuous (AssociatedPsi φ) := by
  rw [associatedPsi_def]
  exact ((hφ.comp (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal))).norm).pow 2

/-- The subclass `Ψ ⊆ Φ` of even, `π`-symmetric functions in `InPhiClass` whose running averages
on `(0, π)` do not exceed their average on `(0, π)`. -/
def InPsiClass (ψ : ℝ → ℝ) : Prop :=
  InPhiClass ψ ∧ (∀ t : ℝ, ψ (-t) = ψ t) ∧ (∀ t : ℝ, ψ (Real.pi - t) = ψ (Real.pi + t)) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) Real.pi,
      t⁻¹ * ∫ s in (0 : ℝ)..t, ψ s ≤ Real.pi⁻¹ * ∫ s in (0 : ℝ)..Real.pi, ψ s)

theorem inPsiClass_def (ψ : ℝ → ℝ) :
    InPsiClass ψ = (InPhiClass ψ ∧ (∀ t : ℝ, ψ (-t) = ψ t) ∧
      (∀ t : ℝ, ψ (Real.pi - t) = ψ (Real.pi + t)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) Real.pi,
        t⁻¹ * ∫ s in (0 : ℝ)..t, ψ s ≤ Real.pi⁻¹ * ∫ s in (0 : ℝ)..Real.pi, ψ s)) := by rfl

theorem inPsiClass_iff {ψ : ℝ → ℝ} :
    InPsiClass ψ ↔ InPhiClass ψ ∧ (∀ t : ℝ, ψ (-t) = ψ t) ∧
      (∀ t : ℝ, ψ (Real.pi - t) = ψ (Real.pi + t)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) Real.pi,
        t⁻¹ * ∫ s in (0 : ℝ)..t, ψ s ≤ Real.pi⁻¹ * ∫ s in (0 : ℝ)..Real.pi, ψ s) := by rfl

theorem InPsiClass.inPhiClass {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) : InPhiClass ψ := hψ.1
theorem InPsiClass.even {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (t : ℝ) : ψ (-t) = ψ t := hψ.2.1 t
theorem InPsiClass.symm_pi {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (t : ℝ) :
    ψ (Real.pi - t) = ψ (Real.pi + t) := hψ.2.2.1 t
theorem InPsiClass.avg_le {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) Real.pi) :
    t⁻¹ * ∫ s in (0 : ℝ)..t, ψ s ≤ Real.pi⁻¹ * ∫ s in (0 : ℝ)..Real.pi, ψ s := hψ.2.2.2 t ht

/-- The mean value `(2π)⁻¹ ∫₀^{2π} ψ(t) dt` of a `2π`-periodic function `ψ`. -/
noncomputable def psiMean (ψ : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ψ t

theorem psiMean_def (ψ : ℝ → ℝ) :
    psiMean ψ = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ψ t := by rfl

/-- The mean value of any function in `InPhiClass` is strictly positive. -/
theorem InPhiClass.psiMean_pos {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) : 0 < psiMean ψ := by
  rw [psiMean_def]
  obtain ⟨c, hc, hpos⟩ := hψ.exists_pos_in_Ioo Real.two_pi_pos
  exact mul_pos (inv_pos.2 Real.two_pi_pos) (intervalIntegral.integral_pos Real.two_pi_pos
    hψ.continuous.continuousOn (fun t _ ↦ hψ.nonneg t) ⟨c, Set.Ioo_subset_Icc_self hc, hpos⟩)

/-- For `ψ ∈ InPsiClass`, its mean on `[0, 2π]` equals its mean on `[0, π]`. -/
theorem InPsiClass.psiMean_eq_pi_avg {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) :
    psiMean ψ = Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi, ψ t := by
  rw [psiMean_def]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hψ.inPhiClass.continuous.intervalIntegrable (μ := volume) 0 Real.pi)
    (hψ.inPhiClass.continuous.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))).symm
  have hsecond : ∫ t in Real.pi..(2 * Real.pi), ψ t = ∫ t in (0 : ℝ)..Real.pi, ψ t := by
    have h1 := intervalIntegral.integral_comp_add_right ψ Real.pi (a := (0 : ℝ)) (b := Real.pi)
    have h2 : ∫ t in (0 : ℝ)..Real.pi, ψ (Real.pi - t) = ∫ t in (0 : ℝ)..Real.pi, ψ t := by
      simp [intervalIntegral.integral_comp_sub_left]
    calc ∫ t in Real.pi..(2 * Real.pi), ψ t
        = ∫ t in (0 + Real.pi)..(Real.pi + Real.pi), ψ t := by ring_nf
      _ = ∫ t in (0 : ℝ)..Real.pi, ψ (t + Real.pi) := h1.symm
      _ = ∫ t in (0 : ℝ)..Real.pi, ψ (Real.pi - t) :=
          intervalIntegral.integral_congr fun t _ ↦ by rw [add_comm, hψ.symm_pi t]
      _ = ∫ t in (0 : ℝ)..Real.pi, ψ t := h2
  rw [hsplit, hsecond]
  field_simp [Real.pi_ne_zero]
  ring

/-- A weight on `[0, 1]` is an integrable, nonnegative function almost everywhere nonzero on
`[0, 1]`. -/
def IsWeight (V : ℝ → ℝ) : Prop :=
  IntegrableOn V (Set.Icc 0 1) volume ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V t) ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), V t ≠ 0)

theorem isWeight_def (V : ℝ → ℝ) :
    IsWeight V = (IntegrableOn V (Set.Icc 0 1) volume ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), V t ≠ 0)) := by rfl

theorem isWeight_iff {V : ℝ → ℝ} :
    IsWeight V ↔ IntegrableOn V (Set.Icc 0 1) volume ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), V t ≠ 0) := by rfl

theorem IsWeight.integrableOn {V : ℝ → ℝ} (hV : IsWeight V) :
    IntegrableOn V (Set.Icc 0 1) volume := hV.1
theorem IsWeight.nonneg {V : ℝ → ℝ} (hV : IsWeight V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ V t := hV.2.1 t ht
theorem IsWeight.ae_ne_zero {V : ℝ → ℝ} (hV : IsWeight V) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), V t ≠ 0 := hV.2.2

theorem IsWeight.intervalIntegrable {V : ℝ → ℝ} (hV : IsWeight V) :
    IntervalIntegrable V volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hV.integrableOn

/-- Every weight has strictly positive integral over any nondegenerate subinterval of `[0, 1]`. -/
theorem IsWeight.integral_Ioo_pos {V : ℝ → ℝ} (hV : IsWeight V) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : 0 < ∫ t in a..b, V t := by
  have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ ⟨ha.trans ht.1.le, ht.2.trans hb⟩
  have hint : IntervalIntegrable V volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 (hV.integrableOn.mono_set hsub)
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.uIoc a b)] V := by
    rw [Set.uIoc_of_le hab.le]
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun t ht ↦ hV.nonneg (hsub ht))
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn hint]
  refine ⟨hab, ?_⟩
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), V t ≠ 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub hV.ae_ne_zero
  have hnull : volume (Set.Ioc a b \ Function.support V) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc] at hae
    have hsub' : Set.Ioc a b \ Function.support V ⊆
        {t : ℝ | ¬ (t ∈ Set.Ioc a b → V t ≠ 0)} := fun t ht h ↦ ht.2 (h ht.1)
    exact measure_mono_null hsub' hae
  have hdiff : Set.Ioc a b \ (Set.Ioc a b \ Function.support V) =
      Function.support V ∩ Set.Ioc a b := by ext t; simp [and_comm]
  rw [← hdiff, measure_sdiff_null hnull, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)

theorem IsWeight.integral_pos {V : ℝ → ℝ} (hV : IsWeight V) : 0 < ∫ t in (0 : ℝ)..1, V t :=
  hV.integral_Ioo_pos le_rfl zero_lt_one le_rfl

/-- A normalized weight is a weight on `[0, 1]` with integral `1`. -/
def IsNormalizedWeight (V : ℝ → ℝ) : Prop :=
  IsWeight V ∧ ∫ t in (0 : ℝ)..1, V t = 1

theorem isNormalizedWeight_def (V : ℝ → ℝ) :
    IsNormalizedWeight V = (IsWeight V ∧ ∫ t in (0 : ℝ)..1, V t = 1) := by rfl
theorem isNormalizedWeight_iff {V : ℝ → ℝ} :
    IsNormalizedWeight V ↔ IsWeight V ∧ ∫ t in (0 : ℝ)..1, V t = 1 := by rfl
theorem IsNormalizedWeight.isWeight {V : ℝ → ℝ} (hV : IsNormalizedWeight V) : IsWeight V := hV.1
theorem IsNormalizedWeight.integral_eq_one {V : ℝ → ℝ} (hV : IsNormalizedWeight V) :
    ∫ t in (0 : ℝ)..1, V t = 1 := hV.2

end FunctionClasses

/-! ### 2. Generalized Differences & Moduli of Continuity -/

section GeneralizedDifferences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_bound_circle {φ : ℂ → ℂ} (hφ : Continuous φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, ‖φ (Complex.exp (Complex.I * (u : ℂ)))‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun u ↦
    (hM _ (by simp [Complex.norm_exp])).trans (le_max_left _ _)⟩

/-- The bounded Borel spectral symbol `s ↦ φ (exp (i t s))` on `ℝ`. -/
noncomputable def genDiffSymbol (φ : ℂ → ℂ) (hφ : Continuous φ) (t : ℝ) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun s : ℝ ↦ φ (Complex.exp (Complex.I * (t : ℂ) * (s : ℂ))))
    (hφ.comp (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))).measurable
    (by
      obtain ⟨M, hM0, hM⟩ := exists_bound_circle hφ
      exact ⟨M, hM0, fun s ↦ by
        rw [show Complex.I * (t : ℂ) * (s : ℂ) = Complex.I * ((t * s : ℝ) : ℂ) by push_cast; ring]
        exact hM (t * s)⟩)

@[simp]
theorem genDiffSymbol_apply (φ : ℂ → ℂ) (hφ : Continuous φ) (t s : ℝ) :
    genDiffSymbol φ hφ t s = φ (Complex.exp (Complex.I * t * s)) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

/-- The generalized difference operator `Δ_t^φ = ∫ φ(exp(i t s)) dP(s)`. -/
noncomputable def genDiff (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ) (hφ : Continuous φ)
    (t : ℝ) : H →L[ℂ] H :=
  P.integral (genDiffSymbol φ hφ t)

theorem genDiff_def (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ) (hφ : Continuous φ) (t : ℝ) :
    genDiff P φ hφ t = P.integral (genDiffSymbol φ hφ t) := by rfl

/-- For the identity symbol on `ℂ`, `genDiff` coincides with `pvmUnitaryGroup`. -/
theorem genDiff_id_apply (P : TauCeti.ProjValMeasure ℝ H) (t : ℝ) (x : H) :
    genDiff P id continuous_id t x = TauCeti.ProjValMeasure.pvmUnitaryGroup P t x := by
  rw [genDiff_def, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]
  have hsym : genDiffSymbol id continuous_id t = TauCeti.ProjValMeasure.expISymbol t := by
    ext s; simp
  rw [hsym]

/-- Spectral integral representation of `‖genDiff P φ hφ t x‖ ^ 2`. -/
theorem norm_sq_genDiff (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ) (hφ : Continuous φ)
    (t : ℝ) (x : H) :
    ‖genDiff P φ hφ t x‖ ^ 2 = ∫ s, AssociatedPsi φ (s * t) ∂(P.diag x) := by
  rw [genDiff_def, P.norm_sq_integral_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [genDiffSymbol_apply, associatedPsi_apply]
  rw [show Complex.I * (t : ℂ) * (s : ℂ) = Complex.I * ((s * t : ℝ) : ℂ) by push_cast; ring]

/-- The map `t ↦ ‖genDiff P φ hφ t x‖` is continuous on `ℝ`. -/
theorem continuous_norm_genDiff (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ) (hφ : Continuous φ)
    (x : H) : Continuous (fun t : ℝ ↦ ‖genDiff P φ hφ t x‖) := by
  have hsq : Continuous (fun t : ℝ ↦ ‖genDiff P φ hφ t x‖ ^ 2) := by
    rw [show (fun t : ℝ ↦ ‖genDiff P φ hφ t x‖ ^ 2) =
        fun t : ℝ ↦ ∫ s, AssociatedPsi φ (s * t) ∂(P.diag x) from
      funext fun t ↦ norm_sq_genDiff P φ hφ t x]
    obtain ⟨M, _, hM⟩ := exists_bound_circle hφ
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ M ^ 2)
      (fun t ↦ ((AssociatedPsi.continuous hφ).comp
        (continuous_id.mul continuous_const)).measurable.aestronglyMeasurable)
      (fun t ↦ Filter.Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (AssociatedPsi.nonneg φ (s * t)), associatedPsi_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM (s * t)) 2)
      (integrable_const (M ^ 2))
      (Filter.Eventually.of_forall fun s ↦
        (AssociatedPsi.continuous hφ).comp (continuous_const.mul continuous_id))
  rw [show (fun t : ℝ ↦ ‖genDiff P φ hφ t x‖) =
      fun t : ℝ ↦ Real.sqrt (‖genDiff P φ hφ t x‖ ^ 2) from
    funext fun t ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
  exact Real.continuous_sqrt.comp hsq

/-- If `φ 1 = 0`, then the zero-step generalized difference vanishes. -/
theorem genDiff_zero_of_phi_one (P : TauCeti.ProjValMeasure ℝ H) {φ : ℂ → ℂ} (hφ : Continuous φ)
    (h0 : φ 1 = 0) (x : H) : genDiff P φ hφ 0 x = 0 := by
  have hsym : genDiffSymbol φ hφ 0 = 0 := by ext s; simp [h0]
  rw [genDiff_def, hsym, map_zero, zero_apply]

/-- If `φ 1 = 0`, then `‖genDiff P φ hφ t x‖ → 0` as `t → 0`. -/
theorem tendsto_norm_genDiff_zero (P : TauCeti.ProjValMeasure ℝ H) {φ : ℂ → ℂ} (hφ : Continuous φ)
    (h0 : φ 1 = 0) (x : H) :
    Tendsto (fun t : ℝ ↦ ‖genDiff P φ hφ t x‖) (nhds 0) (nhds 0) := by
  simpa [genDiff_zero_of_phi_one P hφ h0 x] using (continuous_norm_genDiff P φ hφ x).tendsto 0

/-- The uniform generalized modulus of continuity `ω_φ(x, δ) = sup_{t ∈ [0, δ]} ‖Δ_t^φ x‖`. -/
noncomputable def genModulus (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ) (hφ : Continuous φ)
    (x : H) (δ : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖genDiff P φ hφ t x‖) '' Set.Icc 0 δ)

theorem genModulus_def (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ) (hφ : Continuous φ)
    (x : H) (δ : ℝ) :
    genModulus P φ hφ x δ = sSup ((fun t : ℝ ↦ ‖genDiff P φ hφ t x‖) '' Set.Icc 0 δ) := by rfl

theorem norm_genDiff_le_genModulus (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ)
    (hφ : Continuous φ) (x : H) {δ t : ℝ} (ht : t ∈ Set.Icc 0 δ) :
    ‖genDiff P φ hφ t x‖ ≤ genModulus P φ hφ x δ := by
  rw [genModulus_def]
  exact le_csSup (isCompact_Icc.image (continuous_norm_genDiff P φ hφ x)).bddAbove ⟨t, ht, rfl⟩

theorem genModulus_nonneg (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ) (hφ : Continuous φ)
    (x : H) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ genModulus P φ hφ x δ :=
  (norm_nonneg _).trans (norm_genDiff_le_genModulus P φ hφ x (Set.left_mem_Icc.2 hδ))

theorem exists_norm_genDiff_eq_genModulus (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ)
    (hφ : Continuous φ) (x : H) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ t ∈ Set.Icc 0 δ, ‖genDiff P φ hφ t x‖ = genModulus P φ hφ x δ := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hδ)
    (continuous_norm_genDiff P φ hφ x).continuousOn
  refine ⟨t, ht, le_antisymm (norm_genDiff_le_genModulus P φ hφ x ht) ?_⟩
  rw [genModulus_def]
  exact csSup_le ((Set.nonempty_Icc.2 hδ).image _) fun _ ⟨_, hs, h⟩ ↦ h ▸ hmax hs

/-- The weighted `L_{p,V}` generalized modulus of continuity. -/
noncomputable def weightedGenModulus (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ)
    (hφ : Continuous φ) (p : ℝ) (V : ℝ → ℝ) (x : H) (δ : ℝ) : ℝ :=
  (δ⁻¹ * ∫ t in (0 : ℝ)..δ, ‖genDiff P φ hφ t x‖ ^ p * V (t / δ)) ^ (1 / p)

theorem weightedGenModulus_def (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ) (hφ : Continuous φ)
    (p : ℝ) (V : ℝ → ℝ) (x : H) (δ : ℝ) :
    weightedGenModulus P φ hφ p V x δ =
      (δ⁻¹ * ∫ t in (0 : ℝ)..δ, ‖genDiff P φ hφ t x‖ ^ p * V (t / δ)) ^ (1 / p) := by rfl

theorem weightedGenModulus_nonneg (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ) (hφ : Continuous φ)
    (p : ℝ) {V : ℝ → ℝ} (hV : IsWeight V) (x : H) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ weightedGenModulus P φ hφ p V x δ := by
  rw [weightedGenModulus_def]
  refine Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 hδ) ?_) _
  rcases hδ.eq_or_lt with rfl | hδpos
  · simp
  · exact intervalIntegral.integral_nonneg hδpos.le fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (hV.nonneg ⟨div_nonneg ht.1 hδpos.le, (div_le_one hδpos).2 ht.2⟩)

/-- Change of variables `t = δ * s` rewriting `weightedGenModulus` on `[0, 1]`. -/
theorem weightedGenModulus_eq_unit (P : TauCeti.ProjValMeasure ℝ H) (φ : ℂ → ℂ)
    (hφ : Continuous φ) (p : ℝ) (V : ℝ → ℝ) (x : H) {δ : ℝ} (hδ : 0 < δ) :
    weightedGenModulus P φ hφ p V x δ =
      (∫ s in (0 : ℝ)..1, ‖genDiff P φ hφ (δ * s) x‖ ^ p * V s) ^ (1 / p) := by
  rw [weightedGenModulus_def]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ ‖genDiff P φ hφ t x‖ ^ p * V (t / δ)) (a := (0 : ℝ)) (b := 1) hδ.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [← hcomp]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [mul_div_cancel_left₀ s hδ.ne']

end GeneralizedDifferences

/-! ### 3. Averaging Kernel `gammaKernel`, Fubini, Limit `p → ∞`, Hölder, `GFunc`, `HFunc` -/

section GammaKernel

/-- The averaging kernel `Γ(V; t) = ∫₀¹ ψ(t s) V(s) ds`. -/
noncomputable def gammaKernel (ψ V : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ψ (t * s) * V s

theorem gammaKernel_def (ψ V : ℝ → ℝ) (t : ℝ) :
    gammaKernel ψ V t = ∫ s in (0 : ℝ)..1, ψ (t * s) * V s := by rfl

private lemma integrableOn_psi_mul_weight {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    (t : ℝ) : IntegrableOn (fun s : ℝ ↦ ψ (t * s) * V s) (Set.Ioc 0 1) volume := by
  obtain ⟨M, _, hM⟩ := hψ.bounded
  have hV_Ioc : IntegrableOn V (Set.Ioc (0 : ℝ) 1) volume :=
    hV.integrableOn.mono_set Set.Ioc_subset_Icc_self
  refine (hV_Ioc.const_mul M).mono'
    (((hψ.continuous.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
      ).mul hV_Ioc.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ ?_)
  have hVs := hV.nonneg (Set.Ioc_subset_Icc_self hs)
  rw [Real.norm_of_nonneg (mul_nonneg (hψ.nonneg _) hVs)]
  exact mul_le_mul_of_nonneg_right (hM _) hVs

theorem gammaKernel_nonneg {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) (t : ℝ) :
    0 ≤ gammaKernel ψ V t := by
  rw [gammaKernel_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
    mul_nonneg (hψ.nonneg _) (hV.nonneg hs)

@[simp]
theorem gammaKernel_zero {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) (V : ℝ → ℝ) :
    gammaKernel ψ V 0 = 0 := by
  simp [gammaKernel_def, hψ.map_zero]

theorem gammaKernel_neg_of_even {ψ V : ℝ → ℝ} (heven : ∀ u, ψ (-u) = ψ u) (t : ℝ) :
    gammaKernel ψ V (-t) = gammaKernel ψ V t := by
  simp only [gammaKernel_def, neg_mul, heven]

/-- `gammaKernel ψ V` is continuous on `ℝ` for `ψ ∈ InPhiClass` and a weight `V`. -/
theorem continuous_gammaKernel {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) :
    Continuous (gammaKernel ψ V) := by
  obtain ⟨M, _, hM⟩ := hψ.bounded
  rw [show gammaKernel ψ V = fun t : ℝ ↦ ∫ s in Set.Ioc (0 : ℝ) 1, ψ (t * s) * V s from
    funext fun t ↦ by rw [gammaKernel_def, intervalIntegral.integral_of_le zero_le_one]]
  have hV_Ioc := hV.integrableOn.mono_set Set.Ioc_subset_Icc_self
  refine MeasureTheory.continuous_of_dominated (bound := fun s ↦ M * V s)
    (fun t ↦ (integrableOn_psi_mul_weight hψ hV t).aestronglyMeasurable)
    (fun t ↦ (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ by
      have hVs := hV.nonneg (Set.Ioc_subset_Icc_self hs)
      rw [Real.norm_of_nonneg (mul_nonneg (hψ.nonneg _) hVs)]
      exact mul_le_mul_of_nonneg_right (hM _) hVs))
    (hV_Ioc.const_mul M)
    (Eventually.of_forall fun s ↦
      (hψ.continuous.comp (continuous_id.mul continuous_const)).mul continuous_const)

/-- `gammaKernel ψ V t` is strictly positive for all `t ≠ 0`. -/
theorem gammaKernel_pos_of_ne_zero {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    {t : ℝ} (ht : t ≠ 0) : 0 < gammaKernel ψ V t := by
  have hab₀ : min (0 : ℝ) t < max (0 : ℝ) t := by
    rcases lt_or_gt_of_ne ht with h | h
    · simp [min_eq_right h.le, max_eq_left h.le, h]
    · simp [min_eq_left h.le, max_eq_right h.le, h]
  obtain ⟨u₀, hu₀, hpos₀⟩ := hψ.exists_pos_in_Ioo hab₀
  set s₀ : ℝ := u₀ / t
  have hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · rw [min_eq_right hneg.le, max_eq_left hneg.le] at hu₀
      exact ⟨div_pos_of_neg_of_neg hu₀.2 hneg, (div_lt_one_of_neg hneg).2 hu₀.1⟩
    · rw [min_eq_left hpos.le, max_eq_right hpos.le] at hu₀
      exact ⟨div_pos hu₀.1 hpos, (div_lt_one hpos).2 hu₀.2⟩
  have hcont_at : ContinuousAt (fun s : ℝ ↦ ψ (t * s)) s₀ :=
    (hψ.continuous.comp (continuous_const.mul continuous_id)).continuousAt
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont_at.eventually (lt_mem_nhds
      (show ψ u₀ / 2 < ψ (t * s₀) by dsimp [s₀]; rw [mul_div_cancel₀ u₀ ht]; linarith)))
  set r : ℝ := min (r₀ / 2) (min (s₀ / 2) ((1 - s₀) / 2))
  have hr : 0 < r := lt_min (half_pos hr₀) (lt_min (half_pos hs₀.1) (half_pos (sub_pos.2 hs₀.2)))
  set a : ℝ := s₀ - r
  set b : ℝ := s₀ + r
  have ha0 : 0 ≤ a := by
    have : r ≤ s₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hs₀.1]
  have hb1 : b ≤ 1 := by
    have : r ≤ (1 - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hs₀.2]
  have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ) 1 :=
    fun s hs ↦ ⟨lt_of_le_of_lt ha0 hs.1, hs.2.trans hb1⟩
  have hint_full := integrableOn_psi_mul_weight hψ hV t
  have hint_sub : IntegrableOn (fun s : ℝ ↦ (ψ u₀ / 2) * V s) (Set.Ioc a b) volume :=
    (hV.integrableOn.mono_set (hsub.trans Set.Ioc_subset_Icc_self)).const_mul _
  have h1 : (ψ u₀ / 2) * ∫ s in a..b, V s = ∫ s in Set.Ioc a b, (ψ u₀ / 2) * V s := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_const_mul]
  have h2 : ∫ s in Set.Ioc a b, (ψ u₀ / 2) * V s ≤ ∫ s in Set.Ioc a b, ψ (t * s) * V s :=
    MeasureTheory.setIntegral_mono_on hint_sub (hint_full.mono_set hsub) measurableSet_Ioc
      fun s hs ↦ mul_le_mul_of_nonneg_right (hball (by
        rw [Real.dist_eq, abs_lt]
        have hrle : r ≤ r₀ / 2 := min_le_left _ _
        constructor <;> linarith [hs.1, hs.2])).le (hV.nonneg (Set.Ioc_subset_Icc_self (hsub hs)))
  have h3 : ∫ s in Set.Ioc a b, ψ (t * s) * V s ≤ ∫ s in Set.Ioc 0 1, ψ (t * s) * V s :=
    MeasureTheory.setIntegral_mono_set hint_full
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦
        mul_nonneg (hψ.nonneg _) (hV.nonneg (Set.Ioc_subset_Icc_self hs))))
      (Eventually.of_forall hsub)
  have hpos_int := mul_pos (half_pos hpos₀) (hV.integral_Ioo_pos ha0 (by linarith) hb1)
  rw [gammaKernel_def, intervalIntegral.integral_of_le zero_le_one]
  linarith

theorem gammaKernel_eq_zero_iff {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) (t : ℝ) :
    gammaKernel ψ V t = 0 ↔ t = 0 :=
  ⟨fun h ↦ by by_contra ht; exact (gammaKernel_pos_of_ne_zero hψ hV ht).ne' h,
   fun h ↦ h ▸ gammaKernel_zero hψ V⟩

theorem gammaKernel_le_bound {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, gammaKernel ψ V t ≤ M := by
  obtain ⟨M₀, hM₀, hM⟩ := hψ.bounded
  refine ⟨M₀ * ∫ s in (0 : ℝ)..1, V s, mul_nonneg hM₀ hV.integral_pos.le, fun t ↦ ?_⟩
  rw [gammaKernel_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (integrableOn_psi_mul_weight hψ hV t))
    (hV.intervalIntegrable.const_mul M₀)
    fun s hs ↦ mul_le_mul_of_nonneg_right (hM _) (hV.nonneg hs)

private lemma integral_periodic_nat_mul {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) (x : ℝ) (k : ℕ) :
    ∫ u in x..(x + (k : ℝ) * (2 * Real.pi)), ψ u =
      (k : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), ψ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        x + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
    rw [heq, ← intervalIntegral.integral_add_adjacent_intervals
      (hψ.continuous.intervalIntegrable _ _) (hψ.continuous.intervalIntegrable _ _), ih,
      show ∫ u in (x + (k : ℝ) * (2 * Real.pi))..
        (x + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi), ψ u =
        ∫ u in (0 : ℝ)..(2 * Real.pi), ψ u by
          simpa using hψ.periodic.intervalIntegral_add_eq (x + (k : ℝ) * (2 * Real.pi)) 0]
    push_cast; ring

private lemma psiMean_le_of_le {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) {M : ℝ} (hM : ∀ u, ψ u ≤ M) :
    psiMean ψ ≤ M := by
  rw [psiMean_def]
  have hle := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hψ.continuous.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) fun t _ ↦ hM t
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  calc (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ψ t
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * M) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 Real.two_pi_pos.le)
    _ = M := by field_simp [Real.two_pi_pos.ne']

private lemma abs_integral_comp_mul_sub_psiMean_le {ψ : ℝ → ℝ} (hψ : InPhiClass ψ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, ψ u ≤ M) {a b t : ℝ} (hab : a ≤ b) (ht : 0 < t) :
    |(∫ s in a..b, ψ (t * s)) - psiMean ψ * (b - a)| ≤ 2 * Real.pi * M / t := by
  have hT := Real.two_pi_pos
  have hcomp : ∫ s in a..b, ψ (t * s) = t⁻¹ * ∫ u in (t * a)..(t * b), ψ u := by
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left (f := ψ) (a := a) (b := b)
      ht.ne'
  set k : ℕ := ⌊(t * b - t * a) / (2 * Real.pi)⌋₊
  set c : ℝ := t * a + (k : ℝ) * (2 * Real.pi)
  have hcb : c ≤ t * b := by
    have hnn : 0 ≤ (t * b - t * a) / (2 * Real.pi) := div_nonneg (by nlinarith) hT.le
    have := (le_div_iff₀ hT).1 (Nat.floor_le hnn)
    dsimp [c]; linarith
  have hrem_lt : t * b - c < 2 * Real.pi := by
    have := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one ((t * b - t * a) / (2 * Real.pi)))
    dsimp [c]; linarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hψ.continuous.intervalIntegrable (μ := volume) (t * a) c)
    (hψ.continuous.intervalIntegrable (μ := volume) c (t * b))).symm
  have hfull : ∫ u in (t * a)..c, ψ u = (k : ℝ) * (2 * Real.pi) * psiMean ψ := by
    rw [integral_periodic_nat_mul hψ (t * a) k, psiMean_def]; field_simp [hT.ne']
  have hrem_nn : 0 ≤ ∫ u in c..(t * b), ψ u :=
    intervalIntegral.integral_nonneg hcb fun u _ ↦ hψ.nonneg u
  have hrem_le : ∫ u in c..(t * b), ψ u ≤ M * (t * b - c) := by
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hcb (hψ.continuous.intervalIntegrable c (t * b))
        (intervalIntegrable_const (μ := volume)) fun u _ ↦ hM u
  have hmean_nn : 0 ≤ psiMean ψ * (t * b - c) := mul_nonneg hψ.psiMean_pos.le (sub_nonneg.2 hcb)
  have hmean_le : psiMean ψ * (t * b - c) ≤ M * (t * b - c) :=
    mul_le_mul_of_nonneg_right (psiMean_le_of_le hψ hM) (sub_nonneg.2 hcb)
  have hdiff_eq : (∫ s in a..b, ψ (t * s)) - psiMean ψ * (b - a) =
      t⁻¹ * ((∫ u in c..(t * b), ψ u) - psiMean ψ * (t * b - c)) := by
    rw [hcomp, hsplit, hfull]
    have htb : t * (b - a) = (k : ℝ) * (2 * Real.pi) + (t * b - c) := by dsimp [c]; ring
    field_simp [ht.ne']; nlinarith [htb]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.2 ht)]
  have habs : |(∫ u in c..(t * b), ψ u) - psiMean ψ * (t * b - c)| ≤ M * (t * b - c) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hbound : M * (t * b - c) ≤ 2 * Real.pi * M := by nlinarith
  calc t⁻¹ * |(∫ u in c..(t * b), ψ u) - psiMean ψ * (t * b - c)|
      ≤ t⁻¹ * (2 * Real.pi * M) :=
        mul_le_mul_of_nonneg_left (habs.trans hbound) (inv_nonneg.2 ht.le)
    _ = 2 * Real.pi * M / t := by ring

private lemma tendsto_integral_psi_mul_continuous {ψ : ℝ → ℝ} (hψ : InPhiClass ψ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, ψ (t * s) * g s) atTop
      (nhds (psiMean ψ * ∫ s in (0 : ℝ)..1, g s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM0, hM⟩ := hψ.bounded
  set M₁ : ℝ := M + 1
  set η : ℝ := ε / (4 * M₁)
  have hM₁ : 0 < M₁ := by linarith
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      hg.continuousOn) η hη
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hx0 : x 0 = 0 := by simp [x]
  have hxn : x n = 1 := div_self hn_pos.ne'
  have hx_step : ∀ k : ℕ, x (k + 1) - x k = 1 / (n : ℝ) := fun k ↦ by dsimp [x]; push_cast; ring
  have hx_le : ∀ k : ℕ, x k ≤ x (k + 1) := fun k ↦ by
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith [hx_step k]
  have hx_osc : ∀ k < n, ∀ s ∈ Set.Icc (x k) (x (k + 1)), |g s - g (x k)| ≤ η := by
    intro k hk s hs
    have hxk0 : 0 ≤ x k := by dsimp [x]; positivity
    have hxk1 : x (k + 1) ≤ 1 := by dsimp [x]; rw [div_le_one hn_pos]; exact_mod_cast hk
    have hmem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hxk0.trans hs.1, hs.2.trans hxk1⟩
    have hmemk : x k ∈ Set.Icc (0 : ℝ) 1 := ⟨hxk0, (hx_le k).trans hxk1⟩
    have hdist : dist s (x k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
      have hstep : x (k + 1) - x k = 1 / ((N : ℝ) + 1) := by
        rw [hx_step k]; dsimp [n]; push_cast; rfl
      exact lt_of_le_of_lt (by linarith [hs.2, hstep]) hN
    exact le_of_lt (by simpa [Real.dist_eq] using huc s hmem (x k) hmemk hdist)
  set S : ℝ := ∑ k ∈ Finset.range n, |g (x k)|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set T : ℝ := (2 * Real.pi * M₁ * (S + 1)) / (ε / 2) + 1
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hcont_t : Continuous (fun s : ℝ ↦ ψ (t * s)) :=
    hψ.continuous.comp (continuous_const.mul continuous_id)
  have hsum_lhs : ∫ s in (0 : ℝ)..1, ψ (t * s) * g s =
      ∑ k ∈ Finset.range n, ∫ s in x k..x (k + 1), ψ (t * s) * g s := by
    rw [← hx0, ← hxn]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      (hcont_t.mul hg).intervalIntegrable _ _).symm
  have hsum_rhs : psiMean ψ * ∫ s in (0 : ℝ)..1, g s =
      ∑ k ∈ Finset.range n, psiMean ψ * ∫ s in x k..x (k + 1), g s := by
    rw [← Finset.mul_sum, ← hx0, ← hxn,
      intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hg.intervalIntegrable _ _]
  rw [Real.dist_eq, hsum_lhs, hsum_rhs, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range n,
      |(∫ s in x k..x (k + 1), ψ (t * s) * g s) - psiMean ψ * ∫ s in x k..x (k + 1), g s| ≤
        2 * M * η * (1 / (n : ℝ)) + |g (x k)| * (2 * Real.pi * M / t) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have h1 : |(∫ s in x k..x (k + 1), ψ (t * s) * g s) -
        g (x k) * ∫ s in x k..x (k + 1), ψ (t * s)| ≤ M * η * (1 / (n : ℝ)) := by
      have heq : (∫ s in x k..x (k + 1), ψ (t * s) * g s) -
          g (x k) * ∫ s in x k..x (k + 1), ψ (t * s) =
          ∫ s in x k..x (k + 1), ψ (t * s) * (g s - g (x k)) := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (f := fun s ↦ ψ (t * s) * g s)
            (g := fun s ↦ g (x k) * ψ (t * s))
            ((hcont_t.mul hg).intervalIntegrable _ _)
            ((hcont_t.intervalIntegrable _ _).const_mul _)]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [heq]
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hx_le k)), hx_step k] using
        intervalIntegral.norm_integral_le_of_norm_le_const (C := M * η) (a := x k)
          (b := x (k + 1)) (f := fun s ↦ ψ (t * s) * (g s - g (x k))) fun s hs ↦ by
            rw [Set.uIoc_of_le (hx_le k)] at hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ.nonneg _)]
            exact mul_le_mul (hM _) (hx_osc k hk' s (Set.Ioc_subset_Icc_self hs))
              (abs_nonneg _) hM0
    have h2 : |g (x k) * (∫ s in x k..x (k + 1), ψ (t * s)) -
        g (x k) * (psiMean ψ * (x (k + 1) - x k))| ≤ |g (x k)| * (2 * Real.pi * M / t) := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_comp_mul_sub_psiMean_le hψ hM0 hM (hx_le k) ht_pos) (abs_nonneg _)
    have h3 : |g (x k) * (psiMean ψ * (x (k + 1) - x k)) -
        psiMean ψ * ∫ s in x k..x (k + 1), g s| ≤ M * η * (1 / (n : ℝ)) := by
      have heq : g (x k) * (psiMean ψ * (x (k + 1) - x k)) -
          psiMean ψ * ∫ s in x k..x (k + 1), g s =
          psiMean ψ * ∫ s in x k..x (k + 1), (g (x k) - g s) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
          (hg.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [heq, abs_mul, abs_of_pos hψ.psiMean_pos]
      have habs : |∫ s in x k..x (k + 1), (g (x k) - g s)| ≤ η * (1 / (n : ℝ)) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hx_le k)), hx_step k] using
          intervalIntegral.norm_integral_le_of_norm_le_const (C := η) (a := x k) (b := x (k + 1))
            (f := fun s ↦ g (x k) - g s) fun s hs ↦ by
              rw [Set.uIoc_of_le (hx_le k)] at hs
              rw [Real.norm_eq_abs, abs_sub_comm]
              exact hx_osc k hk' s (Set.Ioc_subset_Icc_self hs)
      calc psiMean ψ * |∫ s in x k..x (k + 1), (g (x k) - g s)|
          ≤ M * (η * (1 / (n : ℝ))) := mul_le_mul (psiMean_le_of_le hψ hM) habs (abs_nonneg _) hM0
        _ = M * η * (1 / (n : ℝ)) := by ring
    have ha := abs_sub_le (∫ s in x k..x (k + 1), ψ (t * s) * g s)
      (g (x k) * ∫ s in x k..x (k + 1), ψ (t * s)) (psiMean ψ * ∫ s in x k..x (k + 1), g s)
    have hb := abs_sub_le (g (x k) * ∫ s in x k..x (k + 1), ψ (t * s))
      (g (x k) * (psiMean ψ * (x (k + 1) - x k))) (psiMean ψ * ∫ s in x k..x (k + 1), g s)
    linarith
  have hsum_le : |∑ k ∈ Finset.range n,
      ((∫ s in x k..x (k + 1), ψ (t * s) * g s) - psiMean ψ * ∫ s in x k..x (k + 1), g s)| ≤
      2 * M * η + S * (2 * Real.pi * M / t) := by
    calc _ ≤ ∑ k ∈ Finset.range n, (2 * M * η * (1 / (n : ℝ)) +
            |g (x k)| * (2 * Real.pi * M / t)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = 2 * M * η + S * (2 * Real.pi * M / t) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_mul, show (n : ℝ) * (2 * M * η * (1 / (n : ℝ))) = 2 * M * η by
              field_simp [hn_pos.ne']]
  have h1 : 2 * M * η < ε / 2 := by
    dsimp [η, M₁]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have h2 : S * (2 * Real.pi * M / t) < ε / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ ht_pos]
    have hmul := (div_lt_iff₀ (half_pos hε)).1 (show (2 * Real.pi * M₁ * (S + 1)) / (ε / 2) < t by
      dsimp [T] at ht; linarith)
    nlinarith [Real.two_pi_pos, show S * (2 * Real.pi * M) < 2 * Real.pi * M₁ * (S + 1) by
      dsimp [M₁]; nlinarith [Real.two_pi_pos]]
  linarith

/-- Riemann–Lebesgue / Fejér averaging limit of `gammaKernel ψ V` as `t → +∞`. -/
theorem tendsto_gammaKernel_atTop {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) :
    Tendsto (gammaKernel ψ V) atTop (nhds (psiMean ψ * ∫ s in (0 : ℝ)..1, V s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM0, hM⟩ := hψ.bounded
  set M₁ : ℝ := M + 1
  set η : ℝ := ε / (4 * M₁)
  have hM₁ : 0 < M₁ := by linarith
  have hη : 0 < η := div_pos hε (by positivity)
  have hV_Ioc : IntegrableOn V (Set.Ioc (0 : ℝ) 1) volume :=
    hV.integrableOn.mono_set Set.Ioc_subset_Icc_self
  have hind : Integrable ((Set.Ioc (0 : ℝ) 1).indicator V) volume :=
    hV_Ioc.integrable_indicator measurableSet_Ioc
  obtain ⟨g, _, hL1, hg_cont, hg_int⟩ := hind.exists_hasCompactSupport_integral_sub_le hη
  have hL1_Ioc : ∫ s in Set.Ioc (0 : ℝ) 1, |V s - g s| ≤ η := by
    have hcongr : ∫ s in Set.Ioc (0 : ℝ) 1, |V s - g s| =
        ∫ s in Set.Ioc (0 : ℝ) 1, ‖(Set.Ioc (0 : ℝ) 1).indicator V s - g s‖ :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp [Set.indicator_of_mem hs, Real.norm_eq_abs]
    rw [hcongr]
    exact (MeasureTheory.setIntegral_le_integral (hind.sub hg_int).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans hL1
  have hg_Ioc : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume := hg_cont.integrableOn_Ioc
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 (tendsto_integral_psi_mul_continuous hψ hg_cont)
    (ε / 2) (half_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hdiff_t : |gammaKernel ψ V t - ∫ s in (0 : ℝ)..1, ψ (t * s) * g s| ≤ M * η := by
    rw [gammaKernel_def, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    have hint1 := integrableOn_psi_mul_weight hψ hV t
    have hint2 : IntegrableOn (fun s ↦ ψ (t * s) * g s) (Set.Ioc 0 1) volume :=
      ((hψ.continuous.comp (continuous_const.mul continuous_id)).mul hg_cont).integrableOn_Ioc
    rw [← MeasureTheory.integral_sub hint1 hint2,
      show (fun s ↦ ψ (t * s) * V s - ψ (t * s) * g s) = fun s ↦ ψ (t * s) * (V s - g s) from
        funext fun s ↦ by ring]
    have hint_sub : IntegrableOn (fun s ↦ ψ (t * s) * (V s - g s)) (Set.Ioc 0 1) volume :=
      (hint1.sub hint2).congr_fun (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
    calc |∫ s in Set.Ioc (0 : ℝ) 1, ψ (t * s) * (V s - g s)|
        ≤ ∫ s in Set.Ioc (0 : ℝ) 1, |ψ (t * s) * (V s - g s)| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm (fun s ↦ ψ (t * s) * (V s - g s))
      _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, M * |V s - g s| :=
          MeasureTheory.setIntegral_mono_on hint_sub.norm ((hV_Ioc.sub hg_Ioc).norm.const_mul M)
            measurableSet_Ioc fun s _ ↦ by
              rw [abs_mul, abs_of_nonneg (hψ.nonneg _)]
              exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
      _ = M * ∫ s in Set.Ioc (0 : ℝ) 1, |V s - g s| := MeasureTheory.integral_const_mul _ _
      _ ≤ M * η := mul_le_mul_of_nonneg_left hL1_Ioc hM0
  have hdiff_lim : |psiMean ψ * (∫ s in (0 : ℝ)..1, g s) -
      psiMean ψ * ∫ s in (0 : ℝ)..1, V s| ≤ M * η := by
    rw [← mul_sub, abs_mul, abs_of_pos hψ.psiMean_pos,
      intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_sub hg_Ioc hV_Ioc]
    have hle : |∫ s in Set.Ioc (0 : ℝ) 1, (g s - V s)| ≤ η := by
      calc |∫ s in Set.Ioc (0 : ℝ) 1, (g s - V s)|
          ≤ ∫ s in Set.Ioc (0 : ℝ) 1, |g s - V s| := by
            simpa only [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm (fun s ↦ g s - V s)
        _ = ∫ s in Set.Ioc (0 : ℝ) 1, |V s - g s| :=
            MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ abs_sub_comm _ _
        _ ≤ η := hL1_Ioc
    exact mul_le_mul (psiMean_le_of_le hψ hM) hle (abs_nonneg _) hM0
  have hmid : |(∫ s in (0 : ℝ)..1, ψ (t * s) * g s) -
      psiMean ψ * ∫ s in (0 : ℝ)..1, g s| < ε / 2 := by simpa [Real.dist_eq] using hT t ht
  have ha := abs_sub_le (gammaKernel ψ V t) (∫ s in (0 : ℝ)..1, ψ (t * s) * g s)
    (psiMean ψ * ∫ s in (0 : ℝ)..1, V s)
  have hb := abs_sub_le (∫ s in (0 : ℝ)..1, ψ (t * s) * g s)
    (psiMean ψ * ∫ s in (0 : ℝ)..1, g s) (psiMean ψ * ∫ s in (0 : ℝ)..1, V s)
  have hMη : 2 * M * η < ε / 2 := by
    dsimp [η, M₁]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq]; linarith

/-- Riemann–Lebesgue / Fejér averaging limit of `gammaKernel ψ V` as `t → -∞`. -/
theorem tendsto_gammaKernel_atBot {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) :
    Tendsto (gammaKernel ψ V) atBot (nhds (psiMean ψ * ∫ s in (0 : ℝ)..1, V s)) := by
  let ψ' : ℝ → ℝ := fun u ↦ ψ (-u)
  have hψ' : InPhiClass ψ' := by
    refine ⟨hψ.continuous.comp continuous_neg, fun t ↦ hψ.nonneg (-t), fun t ↦ ?_, ?_, by
      simp [ψ', hψ.map_zero]⟩
    · dsimp [ψ']; rw [neg_add, ← sub_eq_add_neg]; exact hψ.periodic.sub_eq (-t)
    · rw [show {t : ℝ | ψ' t = 0} = (Homeomorph.neg ℝ) '' {t : ℝ | ψ t = 0} by ext t; simp [ψ']]
      exact (Homeomorph.neg ℝ).isInducing.isNowhereDense_image hψ.isNowhereDense_zero
  have hmean : psiMean ψ' = psiMean ψ := by
    rw [psiMean_def, psiMean_def]
    congr 1
    have h1 : ∫ t in (0 : ℝ)..(2 * Real.pi), ψ (-t) = ∫ u in (-(2 * Real.pi))..(0 : ℝ), ψ u := by
      simp [intervalIntegral.integral_comp_neg]
    exact h1.trans (by simpa using hψ.periodic.intervalIntegral_add_eq (-(2 * Real.pi)) 0)
  rw [show gammaKernel ψ V = fun t ↦ gammaKernel ψ' V (-t) from
    funext fun t ↦ by simp [gammaKernel_def, ψ'], ← hmean]
  exact (tendsto_gammaKernel_atTop hψ' hV).comp Filter.tendsto_neg_atBot_atTop

/-- `gammaKernel ψ V` admits a strictly positive uniform lower bound on `{t : ℝ | ε ≤ |t|}` for
every `ε > 0`. -/
theorem exists_pos_le_gammaKernel {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, ε ≤ |t| → c ≤ gammaKernel ψ V t := by
  set L : ℝ := psiMean ψ * ∫ s in (0 : ℝ)..1, V s
  have hL : 0 < L := mul_pos hψ.psiMean_pos hV.integral_pos
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.1
    ((tendsto_gammaKernel_atTop hψ hV).eventually (lt_mem_nhds (half_lt_self hL)))
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atBot.1
    ((tendsto_gammaKernel_atBot hψ hV).eventually (lt_mem_nhds (half_lt_self hL)))
  set R : ℝ := max ε (max R₁ (-R₂))
  set K : Set ℝ := Set.Icc (-R) (-ε) ∪ Set.Icc ε R
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMinOn
    (⟨ε, Or.inr ⟨le_rfl, le_max_left _ _⟩⟩ : K.Nonempty)
    (continuous_gammaKernel hψ hV).continuousOn
  have ht₀_ne : t₀ ≠ 0 := by
    rcases ht₀ with h1 | h2
    · linarith [h1.2]
    · linarith [h2.1]
  refine ⟨min (L / 2) (gammaKernel ψ V t₀),
    lt_min (half_pos hL) (gammaKernel_pos_of_ne_zero hψ hV ht₀_ne), fun t ht ↦ ?_⟩
  by_cases hbig : R < t
  · exact (min_le_left _ _).trans
      (hR₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans hbig.le)).le
  · by_cases hsmall : t < -R
    · exact (min_le_left _ _).trans (hR₂ t (hsmall.le.trans
        (neg_le.1 ((le_max_right _ _).trans (le_max_right _ _))))).le
    · push Not at hbig hsmall
      have htK : t ∈ K := by
        rcases le_or_gt 0 t with h0 | h0
        · rw [abs_of_nonneg h0] at ht; exact Or.inr ⟨ht, hbig⟩
        · rw [abs_of_neg h0] at ht; exact Or.inl ⟨hsmall, by linarith⟩
      exact (min_le_right _ _).trans (hmin htK)

section SpectralModuli

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma intervalIntegrable_rpow_genDiff_mul (P : TauCeti.ProjValMeasure ℝ H) {φ : ℂ → ℂ}
    (hφ : Continuous φ) {V : ℝ → ℝ} (hV : IsWeight V) (x : H) {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) :
    IntervalIntegrable (fun s : ℝ ↦ ‖genDiff P φ hφ (δ * s) x‖ ^ r * V s) volume 0 1 := by
  have hV_Ioc := hV.integrableOn.mono_set Set.Ioc_subset_Icc_self
  have hf_cont : Continuous (fun s : ℝ ↦ ‖genDiff P φ hφ (δ * s) x‖) :=
    (continuous_norm_genDiff P φ hφ x).comp (continuous_const.mul continuous_id)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (hV_Ioc.const_mul (genModulus P φ hφ x δ ^ r)).mono'
    (((hf_cont.rpow_const fun _ ↦ Or.inr hr.le).measurable.aestronglyMeasurable).mul
      hV_Ioc.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ ?_)
  have hVs := hV.nonneg (Set.Ioc_subset_Icc_self hs)
  have hs' := Set.Ioc_subset_Icc_self hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) r) hVs)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
    (norm_genDiff_le_genModulus P φ hφ x ⟨mul_nonneg hδ.le hs'.1, by nlinarith [hs'.2]⟩)
    hr.le) hVs

/-- Fubini representation of `weightedGenModulus P φ hφ 2 V x δ ^ 2` via `gammaKernel`. -/
theorem weightedGenModulus_two_sq (P : TauCeti.ProjValMeasure ℝ H) {φ : ℂ → ℂ} (hφ : Continuous φ)
    (hψ : InPhiClass (AssociatedPsi φ)) {V : ℝ → ℝ} (hV : IsWeight V) (x : H)
    {δ : ℝ} (hδ : 0 < δ) :
    weightedGenModulus P φ hφ 2 V x δ ^ 2 =
      ∫ s, gammaKernel (AssociatedPsi φ) V (δ * s) ∂(P.diag x) := by
  rw [weightedGenModulus_eq_unit P φ hφ 2 V x hδ]
  have hI_nn : 0 ≤ ∫ u in (0 : ℝ)..1, ‖genDiff P φ hφ (δ * u) x‖ ^ (2 : ℝ) * V u :=
    intervalIntegral.integral_nonneg zero_le_one fun u hu ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hV.nonneg hu)
  have hsq : ((∫ u in (0 : ℝ)..1, ‖genDiff P φ hφ (δ * u) x‖ ^ (2 : ℝ) * V u) ^
      (1 / (2 : ℝ))) ^ (2 : ℕ) =
      ∫ u in (0 : ℝ)..1, ‖genDiff P φ hφ (δ * u) x‖ ^ 2 * V u := by
    rw [← Real.rpow_two, ← Real.rpow_mul hI_nn]; norm_num
  rw [hsq, show ∫ u in (0 : ℝ)..1, ‖genDiff P φ hφ (δ * u) x‖ ^ 2 * V u =
      ∫ u in (0 : ℝ)..1, ∫ s, AssociatedPsi φ (s * (δ * u)) * V u ∂(P.diag x) from
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [norm_sq_genDiff P φ hφ (δ * u) x, ← MeasureTheory.integral_mul_const]]
  obtain ⟨M, _, hM⟩ := hψ.bounded
  have hV_Ioc := hV.integrableOn.mono_set Set.Ioc_subset_Icc_self
  have hprod_int : Integrable (Function.uncurry fun u s : ℝ ↦
      AssociatedPsi φ (s * (δ * u)) * V u)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (P.diag x)) := by
    rw [Set.uIoc_of_le zero_le_one]
    have hdom : Integrable (fun p : ℝ × ℝ ↦ M * V p.1)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (P.diag x)) := by
      simpa using (hV_Ioc.const_mul M).mul_prod (integrable_const (1 : ℝ) (μ := P.diag x))
    refine hdom.mono'
      (((hψ.continuous.comp (continuous_snd.mul (continuous_const.mul continuous_fst))
        ).measurable.aestronglyMeasurable).mul hV_Ioc.aestronglyMeasurable.comp_fst) ?_
    have hae_u : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 0 ≤ V u :=
      (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu ↦
        hV.nonneg (Set.Ioc_subset_Icc_self hu))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_u] with p hp
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (mul_nonneg (hψ.nonneg _) hp)]
    exact mul_le_mul_of_nonneg_right (hM _) hp
  rw [MeasureTheory.intervalIntegral_integral_swap hprod_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [gammaKernel_def]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring_nf

/-- As `p → ∞`, `weightedGenModulus P φ hφ p V x δ` converges to `genModulus P φ hφ x δ`. -/
theorem tendsto_weightedGenModulus_atTop (P : TauCeti.ProjValMeasure ℝ H) {φ : ℂ → ℂ}
    (hφ : Continuous φ) {V : ℝ → ℝ} (hV : IsWeight V) (x : H) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun p : ℝ ↦ weightedGenModulus P φ hφ p V x δ) atTop
      (nhds (genModulus P φ hφ x δ)) := by
  let f : ℝ → ℝ := fun s ↦ ‖genDiff P φ hφ (δ * s) x‖
  have hf_cont : Continuous f :=
    (continuous_norm_genDiff P φ hφ x).comp (continuous_const.mul continuous_id)
  set M : ℝ := genModulus P φ hφ x δ
  have hM_nn : 0 ≤ M := genModulus_nonneg P φ hφ x hδ.le
  have hf_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ M := fun s hs ↦
    norm_genDiff_le_genModulus P φ hφ x ⟨mul_nonneg hδ.le hs.1, by nlinarith [hs.2]⟩
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨1, fun p hp ↦ ?_⟩)
    dsimp only; symm
    have hp0 : 0 < p := by linarith
    rw [weightedGenModulus_eq_unit P φ hφ p V x hδ]
    have hint0 : ∫ s in (0 : ℝ)..1, f s ^ p * V s = 0 := by
      have hcongr : ∫ s in (0 : ℝ)..1, f s ^ p * V s = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hfs : f s = 0 := le_antisymm ((hf_le s hs).trans_eq hM0.symm) (norm_nonneg _)
          simp [hfs, Real.zero_rpow hp0.ne']
      simp [hcongr]
    rw [hint0, Real.zero_rpow (one_div_pos.2 hp0).ne', hM0]
  · set W : ℝ := ∫ s in (0 : ℝ)..1, V s
    have hpow_one : ∀ c : ℝ, 0 < c → Tendsto (fun p : ℝ ↦ c ^ (1 / p)) atTop (nhds 1) := by
      intro c hc
      have hdiv : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow hc.ne').tendsto.comp hdiv
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      set b' : ℝ := max ((b + M) / 2) (M / 2)
      have hb'pos : 0 < b' := lt_of_lt_of_le (half_pos hMpos) (le_max_right _ _)
      have hb_lt : b < b' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hb'_lt : b' < M := max_lt (by linarith) (half_lt_self hMpos)
      obtain ⟨t₀, ht₀, hmax⟩ := exists_norm_genDiff_eq_genModulus P φ hφ x hδ.le
      set s₀ : ℝ := t₀ / δ
      have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht₀.1 hδ.le, (div_le_one hδ).2 ht₀.2⟩
      have hfs₀ : f s₀ = M := by dsimp [f, s₀]; rw [mul_div_cancel₀ t₀ hδ.ne']; exact hmax
      obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1
        (hf_cont.continuousAt.eventually (lt_mem_nhds (by rw [hfs₀]; exact hb'_lt)))
      set r : ℝ := min (r₀ / 2) (1 / 2)
      have hr : 0 < r := lt_min (half_pos hr₀) (by norm_num)
      have hex_sub : ∃ a b₁ : ℝ, 0 ≤ a ∧ a < b₁ ∧ b₁ ≤ 1 ∧ ∀ s ∈ Set.Icc a b₁, b' ≤ f s := by
        by_cases hlt : s₀ < 1
        · refine ⟨s₀, min 1 (s₀ + r), hs₀.1, lt_min hlt (by linarith), min_le_left _ _,
            fun s hs ↦ (hball ?_).le⟩
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
          linarith [hs.2, min_le_right 1 (s₀ + r), min_le_left (r₀ / 2) (1 / 2 : ℝ)]
        · have hs₀1 : s₀ = 1 := le_antisymm hs₀.2 (not_lt.1 hlt)
          refine ⟨1 - r, 1, by linarith [min_le_right (r₀ / 2) (1 / 2 : ℝ)], by linarith, le_rfl,
            fun s hs ↦ (hball ?_).le⟩
          rw [hs₀1, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs.2)]
          linarith [hs.1, min_le_left (r₀ / 2) (1 / 2 : ℝ)]
      obtain ⟨a, b₁, ha0, hab₁, hb₁1, hfb'⟩ := hex_sub
      set W₀ : ℝ := ∫ s in a..b₁, V s
      have hW₀ : 0 < W₀ := hV.integral_Ioo_pos ha0 hab₁ hb₁1
      have hlim_low : Tendsto (fun p : ℝ ↦ b' * W₀ ^ (1 / p)) atTop (nhds b') := by
        simpa using (tendsto_const_nhds (x := b')).mul (hpow_one W₀ hW₀)
      filter_upwards [hlim_low.eventually (lt_mem_nhds hb_lt),
        Filter.eventually_gt_atTop (0 : ℝ)] with p hpb hp
      refine lt_of_lt_of_le hpb ?_
      rw [weightedGenModulus_eq_unit P φ hφ p V x hδ]
      have hsub : Set.Ioc a b₁ ⊆ Set.Ioc (0 : ℝ) 1 := fun s hs ↦
        ⟨lt_of_le_of_lt ha0 hs.1, hs.2.trans hb₁1⟩
      have hint_full : IntegrableOn (fun s ↦ f s ^ p * V s) (Set.Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegrable_rpow_genDiff_mul P hφ hV x hδ hp)
      have hint_sub : IntegrableOn (fun s ↦ b' ^ p * V s) (Set.Ioc a b₁) volume :=
        (hV.integrableOn.mono_set (hsub.trans Set.Ioc_subset_Icc_self)).const_mul _
      have h1 : b' ^ p * W₀ = ∫ s in Set.Ioc a b₁, b' ^ p * V s := by
        dsimp [W₀]; rw [intervalIntegral.integral_of_le hab₁.le, MeasureTheory.integral_const_mul]
      have h2 := MeasureTheory.setIntegral_mono_on hint_sub (hint_full.mono_set hsub)
        measurableSet_Ioc fun s hs ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hb'pos.le (hfb' s (Set.Ioc_subset_Icc_self hs)) hp.le)
          (hV.nonneg (Set.Ioc_subset_Icc_self (hsub hs)))
      have h3 := MeasureTheory.setIntegral_mono_set hint_full
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
            (hV.nonneg (Set.Ioc_subset_Icc_self hs))))
        (Eventually.of_forall hsub)
      have hle : b' ^ p * W₀ ≤ ∫ s in (0 : ℝ)..1, f s ^ p * V s := by
        rw [intervalIntegral.integral_of_le zero_le_one]; linarith
      have hrpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hb'pos.le p) hW₀.le) hle
        (one_div_pos.2 hp).le
      rw [Real.mul_rpow (Real.rpow_nonneg hb'pos.le p) hW₀.le, ← Real.rpow_mul hb'pos.le,
        mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
      exact hrpow
    · intro a ha
      have hlim_up : Tendsto (fun p : ℝ ↦ M * W ^ (1 / p)) atTop (nhds M) := by
        simpa using (tendsto_const_nhds (x := M)).mul (hpow_one W hV.integral_pos)
      filter_upwards [hlim_up.eventually (gt_mem_nhds ha),
        Filter.eventually_gt_atTop (0 : ℝ)] with p hpa hp
      refine lt_of_le_of_lt ?_ hpa
      rw [weightedGenModulus_eq_unit P φ hφ p V x hδ]
      have hle : ∫ s in (0 : ℝ)..1, f s ^ p * V s ≤ M ^ p * W := by
        dsimp [W]; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_rpow_genDiff_mul P hφ hV x hδ hp)
          (hV.intervalIntegrable.const_mul (M ^ p)) fun s hs ↦
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hf_le s hs) hp.le)
              (hV.nonneg hs)
      have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..1, f s ^ p * V s :=
        intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (hV.nonneg hs)
      have hrpow := Real.rpow_le_rpow hI_nn hle (one_div_pos.2 hp).le
      rw [Real.mul_rpow (Real.rpow_nonneg hMpos.le p) hV.integral_pos.le,
        ← Real.rpow_mul hMpos.le, mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
      exact hrpow

/-- Hölder monotonicity: for a normalized weight `V` and `2 ≤ p`, the `L_{2,V}` generalized
modulus does not exceed the `L_{p,V}` generalized modulus. -/
theorem weightedGenModulus_two_le (P : TauCeti.ProjValMeasure ℝ H) {φ : ℂ → ℂ} (hφ : Continuous φ)
    {V : ℝ → ℝ} (hV : IsNormalizedWeight V) (x : H) {δ p : ℝ} (hδ : 0 < δ) (hp : 2 ≤ p) :
    weightedGenModulus P φ hφ 2 V x δ ≤ weightedGenModulus P φ hφ p V x δ := by
  rcases hp.eq_or_lt with rfl | hp2
  · exact le_rfl
  · have hp0 : 0 < p := by linarith
    rw [weightedGenModulus_eq_unit P φ hφ 2 V x hδ, weightedGenModulus_eq_unit P φ hφ p V x hδ]
    let f : ℝ → ℝ := fun s ↦ ‖genDiff P φ hφ (δ * s) x‖
    have hint_r := fun (r : ℝ) (hr : 0 < r) ↦
      intervalIntegrable_rpow_genDiff_mul P hφ hV.isWeight x hδ hr
    set I2 : ℝ := ∫ s in (0 : ℝ)..1, f s ^ (2 : ℝ) * V s
    set Ip : ℝ := ∫ s in (0 : ℝ)..1, f s ^ p * V s
    have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hV.isWeight.nonneg hs)
    have hIp_nn : 0 ≤ Ip := intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hV.isWeight.nonneg hs)
    rcases hIp_nn.eq_or_lt with hIp0 | hIp_pos
    · have hae0 : (fun s ↦ f s ^ p * V s) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (hV.isWeight.nonneg (Set.Ioc_subset_Icc_self hs))))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hint_r p hp0))).1
          (by rw [← intervalIntegral.integral_of_le zero_le_one]; exact hIp0.symm)
      have haeV := ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
        hV.isWeight.ae_ne_zero
      have hI2_zero : I2 = 0 := by
        rw [show I2 = ∫ s in Set.Ioc (0 : ℝ) 1, f s ^ (2 : ℝ) * V s from
          intervalIntegral.integral_of_le zero_le_one]
        refine MeasureTheory.integral_eq_zero_of_ae ?_
        filter_upwards [hae0, haeV] with s h0 hVs
        have hfp : f s ^ p = 0 := (mul_eq_zero.1 h0).resolve_right hVs
        have hfs : f s = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hfp
        simp [hfs]
      rw [hI2_zero, ← hIp0, Real.zero_rpow (by norm_num), Real.zero_rpow (one_div_pos.2 hp0).ne']
    · set A : ℝ := Ip ^ (1 / p)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hIp_pos _
      have hAp : A ^ p = Ip := by
        dsimp [A]; rw [← Real.rpow_mul hIp_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (f s / A) ^ (2 : ℝ) * V s ≤ ((2 / p) * ((f s) ^ p / A ^ p) + (p - 2) / p) * V s := by
        intro s hs
        refine mul_le_mul_of_nonneg_right ?_ (hV.isWeight.nonneg hs)
        have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 / p) (w₂ := (p - 2) / p)
          (p₁ := (f s / A) ^ p) (p₂ := 1) (by positivity) (div_nonneg (by linarith) hp0.le)
          (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hA_pos.le) p) zero_le_one
          (by field_simp [hp0.ne']; ring)
        rw [Real.one_rpow, mul_one, mul_one,
          ← Real.rpow_mul (div_nonneg (norm_nonneg _) hA_pos.le),
          mul_div_cancel₀ (2 : ℝ) hp0.ne', Real.div_rpow (norm_nonneg _) hA_pos.le p] at hgm
        exact hgm
      have hint_l : IntervalIntegrable (fun s ↦ (f s / A) ^ (2 : ℝ) * V s) volume 0 1 := by
        rw [show (fun s ↦ (f s / A) ^ (2 : ℝ) * V s) =
            fun s ↦ (A ^ (2 : ℝ))⁻¹ * (f s ^ (2 : ℝ) * V s) from
          funext fun s ↦ by rw [Real.div_rpow (norm_nonneg _) hA_pos.le (2 : ℝ)]; ring]
        exact (hint_r 2 two_pos).const_mul _
      have hint_r' : IntervalIntegrable
          (fun s ↦ ((2 / p) * ((f s) ^ p / A ^ p) + (p - 2) / p) * V s) volume 0 1 := by
        rw [show (fun s ↦ ((2 / p) * ((f s) ^ p / A ^ p) + (p - 2) / p) * V s) =
            fun s ↦ ((2 / p) / A ^ p) * (f s ^ p * V s) + ((p - 2) / p) * V s from
          funext fun s ↦ by ring]
        exact ((hint_r p hp0).const_mul _).add (hV.isWeight.intervalIntegrable.const_mul _)
      have hInt_le : I2 / A ^ (2 : ℝ) ≤ 1 := by
        calc I2 / A ^ (2 : ℝ)
            = ∫ s in (0 : ℝ)..1, (f s / A) ^ (2 : ℝ) * V s := by
                rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
                exact intervalIntegral.integral_congr fun s _ ↦ by
                  rw [Real.div_rpow (norm_nonneg _) hA_pos.le (2 : ℝ)]; ring
          _ ≤ ∫ s in (0 : ℝ)..1, ((2 / p) * ((f s) ^ p / A ^ p) + (p - 2) / p) * V s :=
                intervalIntegral.integral_mono_on zero_le_one hint_l hint_r' hpt
          _ = 1 := by
                rw [show (fun s ↦ ((2 / p) * ((f s) ^ p / A ^ p) + (p - 2) / p) * V s) =
                    fun s ↦ ((2 / p) / A ^ p) * (f s ^ p * V s) + ((p - 2) / p) * V s from
                  funext fun s ↦ by ring,
                  intervalIntegral.integral_add ((hint_r p hp0).const_mul _)
                    (hV.isWeight.intervalIntegrable.const_mul _),
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
                  hV.integral_eq_one, hAp]
                field_simp [hp0.ne', hIp_pos.ne']; ring
      have hrpow := Real.rpow_le_rpow hI2_nn
        ((div_le_one (Real.rpow_pos_of_pos hA_pos _)).1 hInt_le) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul hA_pos.le] at hrpow
      norm_num at hrpow
      exact hrpow

/-- For a normalized weight `V` and `δ > 0`, the `L_{2,V}` generalized modulus does not exceed
`genModulus`. -/
theorem weightedGenModulus_two_le_genModulus (P : TauCeti.ProjValMeasure ℝ H) {φ : ℂ → ℂ}
    (hφ : Continuous φ) {V : ℝ → ℝ} (hV : IsNormalizedWeight V) (x : H)
    {δ : ℝ} (hδ : 0 < δ) :
    weightedGenModulus P φ hφ 2 V x δ ≤ genModulus P φ hφ x δ :=
  ge_of_tendsto (tendsto_weightedGenModulus_atTop P hφ hV.isWeight x hδ)
    (Filter.eventually_atTop.2 ⟨2, fun _ hp ↦ weightedGenModulus_two_le P hφ hV x hδ hp⟩)

end SpectralModuli

/-! ### 4. Spectral Infimum Functionals `GFunc` and `HFunc` -/

/-- The outer spectral infimum `𝒢(V, δ, σ) = inf_{|t| ≥ σ} Γ(V; δ t)`. -/
noncomputable def GFunc (ψ V : ℝ → ℝ) (δ σ : ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ gammaKernel ψ V (δ * t)) '' {t : ℝ | σ ≤ |t|})

theorem GFunc_def (ψ V : ℝ → ℝ) (δ σ : ℝ) :
    GFunc ψ V δ σ = sInf ((fun t : ℝ ↦ gammaKernel ψ V (δ * t)) '' {t : ℝ | σ ≤ |t|}) := by rfl

theorem GFunc_pos {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) : 0 < GFunc ψ V δ σ := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_le_gammaKernel hψ hV (mul_pos hδ hσ)
  rw [GFunc_def]
  refine lt_of_lt_of_le hc (le_csInf
    ⟨gammaKernel ψ V (δ * σ), σ, by simp [abs_of_pos hσ], rfl⟩ ?_)
  rintro _ ⟨t, ht, rfl⟩
  refine hlow (δ * t) ?_
  rw [abs_mul, abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_left ht hδ.le

theorem GFunc_le_gammaKernel {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    (δ σ : ℝ) {t : ℝ} (ht : σ ≤ |t|) : GFunc ψ V δ σ ≤ gammaKernel ψ V (δ * t) := by
  rw [GFunc_def]
  exact csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact gammaKernel_nonneg hψ hV _⟩ ⟨t, ht, rfl⟩

theorem le_GFunc_iff {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) (δ σ c : ℝ) :
    c ≤ GFunc ψ V δ σ ↔ ∀ t : ℝ, σ ≤ |t| → c ≤ gammaKernel ψ V (δ * t) := by
  refine ⟨fun hc t ht ↦ hc.trans (GFunc_le_gammaKernel hψ hV δ σ ht), fun h ↦ ?_⟩
  rw [GFunc_def]
  refine le_csInf ⟨gammaKernel ψ V (δ * max σ 0), max σ 0, by
    simp [abs_of_nonneg (le_max_right σ 0)], rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- Scaling invariance `𝒢(V, γ / σ, σ) = 𝒢(V, 1, γ)` for `γ > 0` and `σ > 0`. -/
theorem GFunc_scaling (ψ V : ℝ → ℝ) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    GFunc ψ V (γ / σ) σ = GFunc ψ V 1 γ := by
  rw [GFunc_def, GFunc_def]
  congr 1; ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(γ / σ) * t, ?_, by dsimp; rw [one_mul]⟩
    change γ ≤ |(γ / σ) * t|
    rw [abs_mul, abs_of_pos (div_pos hγ hσ)]
    calc γ = (γ / σ) * σ := by field_simp [hσ.ne']
      _ ≤ (γ / σ) * |t| := mul_le_mul_of_nonneg_left ht (div_pos hγ hσ).le
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(σ / γ) * u, ?_, ?_⟩
    · change σ ≤ |(σ / γ) * u|
      rw [abs_mul, abs_of_pos (div_pos hσ hγ)]
      calc σ = (σ / γ) * γ := by field_simp [hγ.ne']
        _ ≤ (σ / γ) * |u| := mul_le_mul_of_nonneg_left hu (div_pos hσ hγ).le
    · dsimp; congr 1; field_simp [hγ.ne', hσ.ne']

/-- The inner spectral infimum `ℋ(V, δ, σ) = inf_{|t| ≤ σ} Γ(V; δ t)`. -/
noncomputable def HFunc (ψ V : ℝ → ℝ) (δ σ : ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ gammaKernel ψ V (δ * t)) '' {t : ℝ | |t| ≤ σ})

theorem HFunc_def (ψ V : ℝ → ℝ) (δ σ : ℝ) :
    HFunc ψ V δ σ = sInf ((fun t : ℝ ↦ gammaKernel ψ V (δ * t)) '' {t : ℝ | |t| ≤ σ}) := by rfl

/-- For `ψ ∈ InPhiClass`, a weight `V`, and any `σ ≥ 0`, `HFunc ψ V δ σ = 0` identically. -/
theorem HFunc_eq_zero {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    (δ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) : HFunc ψ V δ σ = 0 := by
  rw [HFunc_def]
  have hmem : (0 : ℝ) ∈ (fun t : ℝ ↦ gammaKernel ψ V (δ * t)) '' {t : ℝ | |t| ≤ σ} :=
    ⟨0, by simp [hσ], by simp [gammaKernel_zero hψ]⟩
  have hbdd : BddBelow ((fun t : ℝ ↦ gammaKernel ψ V (δ * t)) '' {t : ℝ | |t| ≤ σ}) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; exact gammaKernel_nonneg hψ hV _⟩
  exact le_antisymm (csInf_le hbdd hmem)
    (le_csInf ⟨0, hmem⟩ fun _ ⟨_, _, h⟩ ↦ h ▸ gammaKernel_nonneg hψ hV _)

end GammaKernel

end Papers.arxiv_1703_04655
