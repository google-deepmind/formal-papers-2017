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

public import Papers.arxiv_1703_04655.ModulusOfContinuity

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Vasil'ev Weight Existence for Class `Φ`

Formalization of the general weight existence result of S. N. Vasil'ev (2002) used in Theorem 4
(Section 6) of Babenko and Konareva, *Inequalities of Jackson–Stechkin type for approximation of
elements of Hilbert space (in Russian)*, `arXiv:1703.04655v1`: for every `ψ ∈ Φ`, there exist a
normalized weight `V` on `[0, 1]` and `γ > 0` such that `psiMean ψ ≤ GFunc ψ V 1 γ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `exists_normalizedWeight_and_gamma_ge_psiMean`: existence of a normalized polynomial weight `V`
  and threshold `γ > 0` with `psiMean ψ ≤ GFunc ψ V 1 γ` for every `ψ ∈ InPhiClass`.
-/

public section

namespace Papers.arxiv_1703_04655

open MeasureTheory Filter Set Topology
open scoped ContDiff

/-! ### 1. Shared Periodic-Integral & Weight Helpers -/

section SharedHelpers

private lemma periodic_abs_bounded {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |f u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u ↦ ?_⟩
  obtain ⟨s, hs, hus⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos u
  rw [hus]
  exact (hM s (Ico_subset_Icc_self hs)).trans (le_max_left _ _)

private lemma periodic_primitive_of_mean_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hzero : ∫ v in (0 : ℝ)..(2 * Real.pi), f v = 0) :
    Function.Periodic (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, f v) (2 * Real.pi) := by
  intro u; dsimp only
  have h1 : ∫ v in (0 : ℝ)..(u + 2 * Real.pi), f v =
      (∫ v in (0 : ℝ)..u, f v) + ∫ v in u..(u + 2 * Real.pi), f v :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 u)
      (hf.intervalIntegrable u (u + 2 * Real.pi))).symm
  rw [h1, hper.intervalIntegral_add_eq u 0, zero_add, hzero, add_zero]

private lemma integral_periodic_nat_mul {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (a : ℝ) (k : ℕ) :
    ∫ u in a..(a + (k : ℝ) * (2 * Real.pi)), f u =
      (k : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : a + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (a + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [hadd, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), ih,
      hper.intervalIntegral_add_eq _ 0, zero_add]
    push_cast; ring

private lemma isWeight_of_continuous_pos_Ioo {W : ℝ → ℝ} (hcont : Continuous W)
    (hnonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < W s) : IsWeight W := by
  rw [isWeight_iff]
  refine ⟨hcont.integrableOn_Icc, hnonneg, ?_⟩
  have hmem0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
  have hmem1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hmem0, hmem1] with s hs0 hs1 hIcc
  exact (hpos s ⟨lt_of_le_of_ne hIcc.1 hs0.symm, lt_of_le_of_ne hIcc.2 hs1⟩).ne'

private lemma isNormalizedWeight_div_integral {W : ℝ → ℝ} (hW : IsWeight W) :
    IsNormalizedWeight (fun s : ℝ ↦ W s / ∫ u in (0 : ℝ)..1, W u) := by
  have hI : 0 < ∫ u in (0 : ℝ)..1, W u := hW.integral_pos
  rw [isNormalizedWeight_iff, isWeight_iff]
  refine ⟨⟨hW.integrableOn.div_const _, fun s hs ↦ div_nonneg (hW.nonneg hs) hI.le, ?_⟩, ?_⟩
  · filter_upwards [hW.ae_ne_zero] with s hs
    exact div_ne_zero hs hI.ne'
  · rw [intervalIntegral.integral_div, div_self hI.ne']

end SharedHelpers

/-! ### 2. Part A: General `Φ`-Class Weight Existence -/

section PartA

private noncomputable def iterAntideriv (ψ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, u => ψ u - psiMean ψ
  | n + 1, u =>
      (∫ v in (0 : ℝ)..u, iterAntideriv ψ n v) -
        (2 * Real.pi)⁻¹ * ∫ w in (0 : ℝ)..(2 * Real.pi), ∫ v in (0 : ℝ)..w, iterAntideriv ψ n v

private lemma iterAntideriv_props {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) (n : ℕ) :
    Continuous (iterAntideriv ψ n) ∧
      Function.Periodic (iterAntideriv ψ n) (2 * Real.pi) ∧
      ∫ u in (0 : ℝ)..(2 * Real.pi), iterAntideriv ψ n u = 0 := by
  induction n with
  | zero =>
    refine ⟨hψ.continuous.sub continuous_const, fun u ↦ by simp [iterAntideriv, hψ.periodic u], ?_⟩
    simp only [iterAntideriv]
    rw [intervalIntegral.integral_sub (hψ.continuous.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      psiMean_def, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, sub_self]
  | succ n ih =>
    obtain ⟨hcont, hper, hzero⟩ := ih
    set F : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, iterAntideriv ψ n v
    have hF_cont : Continuous F :=
      intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0
    have hF_per : Function.Periodic F (2 * Real.pi) :=
      periodic_primitive_of_mean_zero hcont hper hzero
    refine ⟨hF_cont.sub continuous_const, fun u ↦ by simp [iterAntideriv, F, hF_per u], ?_⟩
    simp only [iterAntideriv]
    rw [intervalIntegral.integral_sub (hF_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, sub_self]

private lemma iterAntideriv_continuous {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) (n : ℕ) :
    Continuous (iterAntideriv ψ n) := (iterAntideriv_props hψ n).1

private lemma iterAntideriv_periodic {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) (n : ℕ) :
    Function.Periodic (iterAntideriv ψ n) (2 * Real.pi) := (iterAntideriv_props hψ n).2.1

private lemma iterAntideriv_mean_zero {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) (n : ℕ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), iterAntideriv ψ n u = 0 := (iterAntideriv_props hψ n).2.2

private lemma iterAntideriv_hasDerivAt {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) (n : ℕ) (u : ℝ) :
    HasDerivAt (iterAntideriv ψ (n + 1)) (iterAntideriv ψ n u) u := by
  have hcont := iterAntideriv_continuous hψ n
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt).sub_const _

private local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private noncomputable def periodicCircleLift {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) : C(AddCircle (2 * Real.pi), ℂ) :=
  let hperC : Function.Periodic (fun u : ℝ ↦ (f u : ℂ)) (2 * Real.pi) :=
    fun u ↦ by simp [hper u]
  ⟨hperC.lift, (Complex.continuous_ofReal.comp hf).quotient_liftOn' _⟩

private lemma periodicCircleLift_coe {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (u : ℝ) :
    periodicCircleLift hf hper (u : AddCircle (2 * Real.pi)) = (f u : ℂ) := rfl

private lemma exp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma exp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma fourierCoeff_periodicCircleLift_eq_on {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (k : ℤ) :
    fourierCoeff (periodicCircleLift hf hper) k =
      fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos) (fun u : ℝ ↦ (f u : ℂ)) k := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ k 0, add_sub_cancel_left]
  rfl

private lemma fourierCoeff_periodicCircleLift_eq_integral {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (k : ℤ) :
    fourierCoeff (periodicCircleLift hf hper) k =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ u in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * k * u) * (f u : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add, Complex.real_smul]
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [smul_eq_mul, periodicCircleLift_coe, fourier_coe_apply]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi]

private lemma fourierCoeff_periodicCircleLift_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hzero : ∫ u in (0 : ℝ)..(2 * Real.pi), f u = 0) :
    fourierCoeff (periodicCircleLift hf hper) 0 = 0 := by
  rw [fourierCoeff_periodicCircleLift_eq_integral]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    intervalIntegral.integral_ofReal, hzero, Complex.ofReal_zero, mul_zero]

private lemma fourierCoeff_iterAntideriv_succ {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) (n : ℕ)
    {k : ℤ} (hk : k ≠ 0) :
    fourierCoeff (periodicCircleLift (iterAntideriv_continuous hψ (n + 1))
        (iterAntideriv_periodic hψ (n + 1))) k =
      fourierCoeff (periodicCircleLift (iterAntideriv_continuous hψ n)
        (iterAntideriv_periodic hψ n)) k / (Complex.I * k) := by
  rw [fourierCoeff_periodicCircleLift_eq_on, fourierCoeff_periodicCircleLift_eq_on]
  have hab : (0 : ℝ) < 0 + 2 * Real.pi := lt_add_of_pos_right 0 Real.two_pi_pos
  have hder : ∀ x ∈ uIcc (0 : ℝ) (0 + 2 * Real.pi),
      HasDerivAt (fun u : ℝ ↦ (iterAntideriv ψ (n + 1) u : ℂ))
        (iterAntideriv ψ n x : ℂ) x :=
    fun x _ ↦ (iterAntideriv_hasDerivAt hψ n x).ofReal_comp
  have hint : IntervalIntegrable (fun u : ℝ ↦ (iterAntideriv ψ n u : ℂ)) volume 0
      (0 + 2 * Real.pi) :=
    (Complex.continuous_ofReal.comp (iterAntideriv_continuous hψ n)).intervalIntegrable _ _
  rw [fourierCoeffOn_of_hasDerivAt hab hk hder hint]
  have hper_eq : iterAntideriv ψ (n + 1) (0 + 2 * Real.pi) = iterAntideriv ψ (n + 1) 0 := by
    simpa using iterAntideriv_periodic hψ (n + 1) 0
  rw [hper_eq, sub_self, mul_zero, zero_sub]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  push_cast
  field_simp [hpi, hkC, Complex.I_ne_zero]
  ring

private lemma fourierCoeff_iterAntideriv_two_mul {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) (m : ℕ)
    {k : ℤ} (hk : k ≠ 0) :
    fourierCoeff (periodicCircleLift (iterAntideriv_continuous hψ (2 * m))
        (iterAntideriv_periodic hψ (2 * m))) k =
      (-1 : ℂ) ^ m *
        fourierCoeff (periodicCircleLift (iterAntideriv_continuous hψ 0)
          (iterAntideriv_periodic hψ 0)) k / (k : ℂ) ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [h2, fourierCoeff_iterAntideriv_succ hψ (2 * m + 1) hk,
      fourierCoeff_iterAntideriv_succ hψ (2 * m) hk, ih]
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [pow_succ, show 2 * m + 1 + 1 = 2 * m + 2 by ring, pow_add]
    field_simp [hkC, Complex.I_ne_zero]
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring

private noncomputable def cosineCoeff (ψ : ℝ → ℝ) (k : ℕ) : ℝ :=
  Real.pi⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), ψ u * Real.cos ((k : ℝ) * u)

private lemma integral_cos_mul_two_pi {k : ℕ} (hk : k ≠ 0) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * u) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hder : ∀ u ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ ↦ Real.sin ((k : ℝ) * x) / (k : ℝ))
        (Real.cos ((k : ℝ) * u)) u := fun u _ ↦ by
    have h1 := ((Real.hasDerivAt_sin ((k : ℝ) * u)).comp u
      ((hasDerivAt_id u).const_mul (k : ℝ))).div_const (k : ℝ)
    simpa [mul_comm, mul_div_cancel_left₀ _ hkR] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.cos ((k : ℝ) * u)).intervalIntegrable _ _)]
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = (2 * k : ℕ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  simp [hsin]

private lemma fourierCoeff_zero_add_neg_re {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) {k : ℕ} (hk : k ≠ 0) :
    let F0 := periodicCircleLift (iterAntideriv_continuous hψ 0) (iterAntideriv_periodic hψ 0)
    (fourierCoeff F0 (k : ℤ) + fourierCoeff F0 (-(k : ℤ))).re = cosineCoeff ψ k := by
  intro F0
  have hcont0 : Continuous (iterAntideriv ψ 0) := iterAntideriv_continuous hψ 0
  rw [fourierCoeff_periodicCircleLift_eq_integral, fourierCoeff_periodicCircleLift_eq_integral,
    ← mul_add, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * u) *
          (iterAntideriv ψ 0 u : ℂ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (-Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * u) *
          (iterAntideriv ψ 0 u : ℂ)).intervalIntegrable _ _)]
  have hsum : ∀ u : ℝ,
      Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * u) * (iterAntideriv ψ 0 u : ℂ) +
      Complex.exp (-Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * u) * (iterAntideriv ψ 0 u : ℂ) =
      ((2 * iterAntideriv ψ 0 u * Real.cos ((k : ℝ) * u) : ℝ) : ℂ) := by
    intro u
    rw [show -Complex.I * ((k : ℤ) : ℂ) * u = -Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by
        push_cast; ring,
      show -Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * u = Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by
        push_cast; ring,
      exp_neg_I_mul_real, exp_I_mul_real]
    push_cast; ring
  simp_rw [hsum, intervalIntegral.integral_ofReal]
  rw [show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpull : ∫ u in (0 : ℝ)..(2 * Real.pi), 2 * iterAntideriv ψ 0 u * Real.cos ((k : ℝ) * u) =
      2 * ∫ u in (0 : ℝ)..(2 * Real.pi), iterAntideriv ψ 0 u * Real.cos ((k : ℝ) * u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hpull, show (2 * Real.pi)⁻¹ * (2 * ∫ u in (0 : ℝ)..(2 * Real.pi),
      iterAntideriv ψ 0 u * Real.cos ((k : ℝ) * u)) =
      Real.pi⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi),
        (ψ u - psiMean ψ) * Real.cos ((k : ℝ) * u) by
    simp only [iterAntideriv]; field_simp [Real.pi_pos.ne']]
  have hsub : ∫ u in (0 : ℝ)..(2 * Real.pi), (ψ u - psiMean ψ) * Real.cos ((k : ℝ) * u) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), ψ u * Real.cos ((k : ℝ) * u) := by
    simp_rw [sub_mul]
    have hψc := hψ.continuous
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun u : ℝ ↦ ψ u * Real.cos ((k : ℝ) * u)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ ↦
        psiMean ψ * Real.cos ((k : ℝ) * u)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_cos_mul_two_pi hk, mul_zero, sub_zero]
  rw [hsub, cosineCoeff]

private lemma norm_fourierCoeff_periodicCircleLift_le {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) {M : ℝ} (hM : ∀ u, |f u| ≤ M) (k : ℤ) :
    ‖fourierCoeff (periodicCircleLift hf hper) k‖ ≤ M := by
  rw [fourierCoeff_periodicCircleLift_eq_integral, norm_mul, norm_inv,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
    (C := M) (f := fun u : ℝ ↦ Complex.exp (-Complex.I * k * u) * (f u : ℂ)) (fun u _ ↦ by
      rw [norm_mul, show -Complex.I * (k : ℂ) * u = (-((k : ℝ) * u) : ℝ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hM u)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
  calc (2 * Real.pi)⁻¹ * ‖∫ u in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * k * u) * (f u : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = M := by field_simp [Real.two_pi_pos.ne']

private lemma iterAntideriv_two_mul_zero_eq {ψ : ℝ → ℝ} (hψ : InPhiClass ψ)
    {m : ℕ} (hm : 1 ≤ m) :
    iterAntideriv ψ (2 * m) 0 =
      (-1 : ℝ) ^ m * ∑' k : ℕ, if k = 0 then 0 else cosineCoeff ψ k / (k : ℝ) ^ (2 * m) := by
  set Fm := periodicCircleLift (iterAntideriv_continuous hψ (2 * m))
      (iterAntideriv_periodic hψ (2 * m))
  set F0 := periodicCircleLift (iterAntideriv_continuous hψ 0) (iterAntideriv_periodic hψ 0)
  obtain ⟨M, hM0, hM⟩ := periodic_abs_bounded (iterAntideriv_continuous hψ 0)
    (iterAntideriv_periodic hψ 0)
  have hbd : ∀ k : ℤ, ‖fourierCoeff Fm k‖ ≤ M * (1 / (k.natAbs : ℝ) ^ (2 * m)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [fourierCoeff_periodicCircleLift_zero _ _ (iterAntideriv_mean_zero hψ _), norm_zero]
      positivity
    · rw [fourierCoeff_iterAntideriv_two_mul hψ m hk, norm_div, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, norm_pow, Complex.norm_intCast, mul_one_div]
      simpa [Int.cast_abs] using div_le_div_of_nonneg_right
        (norm_fourierCoeff_periodicCircleLift_le _ _ hM k)
        (by positivity : (0 : ℝ) ≤ |↑k| ^ (2 * m))
  have hp : 1 < 2 * m := by omega
  have hsum_int : Summable (fourierCoeff Fm) := by
    refine Summable.of_norm (summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩)
    · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa using hbd (n : ℤ)) ((Real.summable_one_div_nat_pow.mpr hp).mul_left M)
    · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa using hbd (-(n : ℤ))) ((Real.summable_one_div_nat_pow.mpr hp).mul_left M)
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_int (0 : AddCircle (2 * Real.pi))
  have hpt' : HasSum (fourierCoeff Fm) (iterAntideriv ψ (2 * m) 0 : ℂ) := by
    convert hpt using 1
    · ext k; simp
    · exact (periodicCircleLift_coe _ _ 0).symm
  have hre : HasSum (fun k : ℤ ↦ (fourierCoeff Fm k).re) (iterAntideriv ψ (2 * m) 0) := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.hasSum hpt'
  have hc0 : (fourierCoeff Fm 0).re = 0 := by
    rw [fourierCoeff_periodicCircleLift_zero _ _ (iterAntideriv_mean_zero hψ _), Complex.zero_re]
  have hpair := hre.nat_add_neg
  rw [hc0, add_zero] at hpair
  have hterm : ∀ k : ℕ, (fourierCoeff Fm (k : ℤ)).re + (fourierCoeff Fm (-(k : ℤ))).re =
      (-1 : ℝ) ^ m * (if k = 0 then 0 else cosineCoeff ψ k / (k : ℝ) ^ (2 * m)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hc0]
    · simp only [hk, ite_false]
      have hk_pos : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk
      have hk_neg : (-(k : ℤ)) ≠ 0 := neg_ne_zero.mpr hk_pos
      rw [← Complex.add_re, fourierCoeff_iterAntideriv_two_mul hψ m hk_pos,
        fourierCoeff_iterAntideriv_two_mul hψ m hk_neg]
      have hneg_pow : ((-(k : ℤ) : ℤ) : ℂ) ^ (2 * m) = ((k : ℤ) : ℂ) ^ (2 * m) := by
        rw [Int.cast_neg, pow_mul, neg_sq, ← pow_mul]
      rw [hneg_pow, ← add_div, ← mul_add, Int.cast_natCast]
      have hreal_factor : ((-1 : ℂ) ^ m * (fourierCoeff F0 (k : ℤ) + fourierCoeff F0 (-(k : ℤ))) /
          (k : ℂ) ^ (2 * m)) =
          (((-1 : ℝ) ^ m / (k : ℝ) ^ (2 * m) : ℝ) : ℂ) *
            (fourierCoeff F0 (k : ℤ) + fourierCoeff F0 (-(k : ℤ))) := by push_cast; ring
      rw [hreal_factor, Complex.re_ofReal_mul, fourierCoeff_zero_add_neg_re hψ hk]; ring
  have hsum_eq := hpair.tsum_eq.symm
  simp_rw [hterm] at hsum_eq
  rw [hsum_eq, tsum_mul_left]

private lemma exists_cosineCoeff_ne_zero {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) :
    ∃ k : ℕ, 1 ≤ k ∧ cosineCoeff ψ k ≠ 0 := by
  by_contra h
  push Not at h
  have hψc := hψ.continuous
  set g : ℝ → ℝ := fun u ↦ (ψ u + ψ (-u)) / 2 - psiMean ψ
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp only [g, hψ.periodic u, show -(u + 2 * Real.pi) = -u - 2 * Real.pi by ring,
      hψ.periodic.sub_eq (-u)]
  have hg_even : ∀ u, g (-u) = g u := fun u ↦ by simp [g, add_comm]
  have hint_neg : ∫ u in (0 : ℝ)..(2 * Real.pi), ψ (-u) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), ψ u := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
    simpa [zero_add] using hψ.periodic.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  have hg_mean : ∫ u in (0 : ℝ)..(2 * Real.pi), g u = 0 := by
    simp only [g]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun u : ℝ ↦ (ψ u + ψ (-u)) / 2).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_div,
      intervalIntegral.integral_add (hψc.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ ↦ ψ (-u)).intervalIntegrable _ _),
      hint_neg, intervalIntegral.integral_const, sub_zero, smul_eq_mul, psiMean_def]
    field_simp [Real.two_pi_pos.ne']; ring
  set G := periodicCircleLift hg_cont hg_per
  have hcoeff_zero : ∀ k : ℤ, fourierCoeff G k = 0 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · exact fourierCoeff_periodicCircleLift_zero hg_cont hg_per hg_mean
    · rw [fourierCoeff_periodicCircleLift_eq_integral]
      have hsin_zero : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.sin ((k : ℝ) * u) = 0 := by
        have hrefl := (intervalIntegral.integral_comp_sub_left
          (fun u ↦ g u * Real.sin ((k : ℝ) * u)) (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi))
        simp only [sub_self, sub_zero] at hrefl
        have hneg : ∫ u in (0 : ℝ)..(2 * Real.pi),
            g (2 * Real.pi - u) * Real.sin ((k : ℝ) * (2 * Real.pi - u)) =
            -(∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.sin ((k : ℝ) * u)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [show 2 * Real.pi - u = -u + 2 * Real.pi by ring, hg_per (-u), hg_even u,
            show (k : ℝ) * (-u + 2 * Real.pi) = -((k : ℝ) * u) + (k : ℤ) * (2 * Real.pi) by ring,
            Real.sin_add_int_mul_two_pi, Real.sin_neg, mul_neg]
        linarith
      have hcos_zero : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.cos ((k : ℝ) * u) = 0 := by
        have hknat : 1 ≤ k.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hk)
        have hcos_abs : ∀ u : ℝ, Real.cos ((k : ℝ) * u) = Real.cos ((k.natAbs : ℝ) * u) := by
          intro u
          rcases Int.natAbs_eq k with h1 | h1
          · have hkR : (k : ℝ) = (k.natAbs : ℝ) := by
              simpa using congrArg (Int.cast (R := ℝ)) h1
            rw [hkR]
          · have hkR : (k : ℝ) = -(k.natAbs : ℝ) := by
              simpa using congrArg (Int.cast (R := ℝ)) h1
            rw [hkR, neg_mul, Real.cos_neg]
        simp_rw [hcos_abs]
        have hpsi_neg_cos :
            ∫ u in (0 : ℝ)..(2 * Real.pi), ψ (-u) * Real.cos ((k.natAbs : ℝ) * u) =
            ∫ u in (0 : ℝ)..(2 * Real.pi), ψ u * Real.cos ((k.natAbs : ℝ) * u) := by
          have hrefl := (intervalIntegral.integral_comp_sub_left
            (fun u ↦ ψ (-u) * Real.cos ((k.natAbs : ℝ) * u)) (2 * Real.pi)
            (a := (0 : ℝ)) (b := 2 * Real.pi)).symm
          simp only [sub_self, sub_zero] at hrefl
          rw [hrefl]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [show -(2 * Real.pi - u) = u - 2 * Real.pi by ring, hψ.periodic.sub_eq u,
            show (k.natAbs : ℝ) * (2 * Real.pi - u) =
              -((k.natAbs : ℝ) * u) + (k.natAbs : ℕ) * (2 * Real.pi) by ring,
            Real.cos_add_nat_mul_two_pi, Real.cos_neg]
        have h_ak : ∫ u in (0 : ℝ)..(2 * Real.pi), ψ u * Real.cos ((k.natAbs : ℝ) * u) = 0 := by
          have h0 := h k.natAbs hknat
          rw [cosineCoeff, mul_eq_zero] at h0
          exact h0.resolve_left (inv_ne_zero Real.pi_pos.ne')
        have hg_split : ∀ u : ℝ, g u * Real.cos ((k.natAbs : ℝ) * u) =
            (ψ u * Real.cos ((k.natAbs : ℝ) * u) + ψ (-u) * Real.cos ((k.natAbs : ℝ) * u)) / 2 -
              psiMean ψ * Real.cos ((k.natAbs : ℝ) * u) := fun u ↦ by simp only [g]; ring
        simp_rw [hg_split]
        rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun u : ℝ ↦
            (ψ u * Real.cos ((k.natAbs : ℝ) * u) +
              ψ (-u) * Real.cos ((k.natAbs : ℝ) * u)) / 2).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun u : ℝ ↦
            psiMean ψ * Real.cos ((k.natAbs : ℝ) * u)).intervalIntegrable _ _),
          intervalIntegral.integral_div,
          intervalIntegral.integral_add
            ((by fun_prop : Continuous fun u : ℝ ↦
              ψ u * Real.cos ((k.natAbs : ℝ) * u)).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun u : ℝ ↦
              ψ (-u) * Real.cos ((k.natAbs : ℝ) * u)).intervalIntegrable _ _),
          hpsi_neg_cos, h_ak, intervalIntegral.integral_const_mul,
          integral_cos_mul_two_pi (by omega)]
        ring
      have hexp : ∀ u : ℝ, Complex.exp (-Complex.I * k * u) * (g u : ℂ) =
          ((g u * Real.cos ((k : ℝ) * u) : ℝ) : ℂ) -
            Complex.I * ((g u * Real.sin ((k : ℝ) * u) : ℝ) : ℂ) := fun u ↦ by
        rw [show -Complex.I * (k : ℂ) * u = -Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by
            push_cast; ring, exp_neg_I_mul_real]
        push_cast; ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun u : ℝ ↦
          ((g u * Real.cos ((k : ℝ) * u) : ℝ) : ℂ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ ↦
          Complex.I * ((g u * Real.sin ((k : ℝ) * u) : ℝ) : ℂ)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal, hcos_zero, hsin_zero]
      simp
  have hsum : Summable (fourierCoeff G) := by
    have : fourierCoeff G = 0 := funext hcoeff_zero
    rw [this]; exact summable_zero
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (0 : AddCircle (2 * Real.pi))
  simp_rw [hcoeff_zero, zero_smul] at hpt
  have hG0 : G ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0 := hpt.unique hasSum_zero
  rw [periodicCircleLift_coe, Complex.ofReal_eq_zero] at hG0
  have hg0_neg : g 0 = -psiMean ψ := by simp [g, hψ.map_zero]
  linarith [hψ.psiMean_pos]

private lemma exists_pos_iterAntideriv_two_mul_zero {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < iterAntideriv ψ (2 * m) 0 := by
  classical
  have hex := exists_cosineCoeff_ne_zero hψ
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : 1 ≤ k₀ ∧ cosineCoeff ψ k₀ ≠ 0 := Nat.find_spec hex
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₀_min : ∀ k : ℕ, 1 ≤ k → k < k₀ → cosineCoeff ψ k = 0 := fun k hk1 hkl ↦ by
    by_contra hne; exact Nat.find_min hex hkl ⟨hk1, hne⟩
  obtain ⟨M, hM0, hM⟩ := hψ.bounded
  have ha_bound : ∀ k : ℕ, |cosineCoeff ψ k| ≤ 2 * M := by
    intro k
    rw [cosineCoeff, abs_mul, abs_inv, abs_of_pos Real.pi_pos]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (C := M) (f := fun u : ℝ ↦ ψ u * Real.cos ((k : ℝ) * u)) (fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ.nonneg u)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hψ.nonneg u)).trans
          (by simpa using hM u))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hle
    calc Real.pi⁻¹ * |∫ u in (0 : ℝ)..(2 * Real.pi), ψ u * Real.cos ((k : ℝ) * u)|
        ≤ Real.pi⁻¹ * (M * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.pi_pos.le)
      _ = 2 * M := by field_simp [Real.pi_pos.ne']
  set r : ℝ := (k₀ : ℝ) / ((k₀ + 1 : ℕ) : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self k₀)
  have hinv_sq : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j + (k₀ + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (k₀ + 1)).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  set S₂ : ℝ := ∑' j : ℕ, (1 : ℝ) / ((j + (k₀ + 1) : ℕ) : ℝ) ^ 2
  have hS₂_nonneg : 0 ≤ S₂ := tsum_nonneg (fun _ ↦ by positivity)
  set C : ℝ := 2 * M * (k₀ : ℝ) ^ 2 * S₂
  have hlim : Tendsto (fun n : ℕ ↦ C * (r ^ 2) ^ n) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith)
    simpa [mul_zero] using hpow.const_mul C
  have ha_pos : 0 < |cosineCoeff ψ k₀| := abs_pos.mpr hk₀_spec.2
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 |cosineCoeff ψ k₀| ha_pos)
  set m : ℕ := if 0 < cosineCoeff ψ k₀ then 2 * (N + 1) else 2 * (N + 1) + 1
  have hm1 : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
  have hm_ge : N ≤ m - 1 := by dsimp [m]; split_ifs <;> omega
  refine ⟨m, hm1, ?_⟩
  rw [iterAntideriv_two_mul_zero_eq hψ hm1]
  set f : ℕ → ℝ := fun k ↦ if k = 0 then 0 else cosineCoeff ψ k / (k : ℝ) ^ (2 * m)
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (2 * M) * (1 / (k : ℝ) ^ (2 * m)))
      ((Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * m)).mul_left (2 * M)) (fun k ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [f]
    split_ifs with hk
    · rw [abs_zero]; positivity
    · rw [abs_div, abs_pow, Nat.abs_cast, mul_one_div]
      exact div_le_div_of_nonneg_right (ha_bound k) (pow_nonneg (Nat.cast_nonneg k) _)
  rw [← hf_sum.sum_add_tsum_nat_add (k₀ + 1)]
  have hfin : ∑ k ∈ Finset.range (k₀ + 1), f k = cosineCoeff ψ k₀ / (k₀ : ℝ) ^ (2 * m) := by
    rw [Finset.sum_eq_single k₀]
    · simp [f, show k₀ ≠ 0 by omega]
    · intro k hk hne
      have hkl : k < k₀ := by have := Finset.mem_range.mp hk; omega
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [f]
      · simp [f, hk0, hk₀_min k (by omega) hkl]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k₀)) hnot
  rw [hfin]
  set tail : ℝ := ∑' j : ℕ, f (j + (k₀ + 1))
  have htail_sum : Summable (fun j : ℕ ↦ f (j + (k₀ + 1))) :=
    (summable_nat_add_iff (k₀ + 1)).mpr hf_sum
  have htail_abs : |tail| ≤ C * r ^ (2 * (m - 1)) / (k₀ : ℝ) ^ (2 * m) := by
    have h1 : |tail| ≤ ∑' j : ℕ, |f (j + (k₀ + 1))| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_sum.norm
    have h2 : ∑' j : ℕ, |f (j + (k₀ + 1))| ≤
        ∑' j : ℕ, (2 * M * (k₀ : ℝ) ^ 2 * r ^ (2 * (m - 1)) / (k₀ : ℝ) ^ (2 * m)) *
          ((1 : ℝ) / ((j + (k₀ + 1) : ℕ) : ℝ) ^ 2) := by
      refine htail_sum.abs.tsum_le_tsum (fun j ↦ ?_) (hinv_sq.mul_left _)
      set n : ℕ := j + (k₀ + 1)
      have hn_ge : k₀ + 1 ≤ n := Nat.le_add_left (k₀ + 1) j
      have hn_ne : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_le : ((k₀ : ℝ) / (n : ℝ)) ≤ r :=
        div_le_div_of_nonneg_left hk₀_pos.le (by positivity) (by exact_mod_cast hn_ge)
      have hpow_le : ((k₀ : ℝ) / (n : ℝ)) ^ (2 * (m - 1)) ≤ r ^ (2 * (m - 1)) :=
        pow_le_pow_left₀ (by positivity) hdiv_le _
      have hexp : 2 * m = 2 * (m - 1) + 2 := by omega
      have hfn : f n = cosineCoeff ψ n / (n : ℝ) ^ (2 * m) := by simp [f, hn_ne]
      rw [show f (j + (k₀ + 1)) = f n from rfl, hfn, abs_div, abs_of_pos (pow_pos hn_pos _)]
      have heq : (2 * M * (k₀ : ℝ) ^ 2 * ((k₀ : ℝ) / (n : ℝ)) ^ (2 * (m - 1)) /
          (k₀ : ℝ) ^ (2 * m)) * (1 / (n : ℝ) ^ 2) = (2 * M) / (n : ℝ) ^ (2 * m) := by
        rw [div_pow, hexp, pow_add (k₀ : ℝ), pow_add (n : ℝ)]
        field_simp [hk₀_pos.ne', hn_pos.ne']
      calc |cosineCoeff ψ n| / (n : ℝ) ^ (2 * m)
          ≤ (2 * M) / (n : ℝ) ^ (2 * m) :=
            div_le_div_of_nonneg_right (ha_bound n) (by positivity)
        _ = (2 * M * (k₀ : ℝ) ^ 2 * ((k₀ : ℝ) / (n : ℝ)) ^ (2 * (m - 1)) /
              (k₀ : ℝ) ^ (2 * m)) * (1 / (n : ℝ) ^ 2) := heq.symm
        _ ≤ (2 * M * (k₀ : ℝ) ^ 2 * r ^ (2 * (m - 1)) / (k₀ : ℝ) ^ (2 * m)) *
              (1 / (n : ℝ) ^ 2) := by gcongr
    rw [tsum_mul_left] at h2
    calc |tail| ≤ (2 * M * (k₀ : ℝ) ^ 2 * r ^ (2 * (m - 1)) / (k₀ : ℝ) ^ (2 * m)) * S₂ :=
          h1.trans h2
      _ = C * r ^ (2 * (m - 1)) / (k₀ : ℝ) ^ (2 * m) := by dsimp [C]; ring
  have hsign : (-1 : ℝ) ^ m * cosineCoeff ψ k₀ = |cosineCoeff ψ k₀| := by
    dsimp [m]
    split_ifs with hpos
    · rw [abs_of_pos hpos, (neg_one_pow_eq_one_iff_even (by norm_num)).mpr ⟨N + 1, by ring⟩,
        one_mul]
    · have hneg : cosineCoeff ψ k₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk₀_spec.2
      rw [abs_of_neg hneg, pow_succ,
        (neg_one_pow_eq_one_iff_even (by norm_num)).mpr ⟨N + 1, by ring⟩]
      ring
  have hsmall : C * r ^ (2 * (m - 1)) < |cosineCoeff ψ k₀| := by
    simpa [pow_mul] using hN (m - 1) hm_ge
  have htail_bound : -((-1 : ℝ) ^ m * tail) ≤ |tail| := by
    have h1 : |(-1 : ℝ) ^ m * tail| = |tail| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    linarith [neg_abs_le ((-1 : ℝ) ^ m * tail), h1]
  have hpow_pos : (0 : ℝ) < (k₀ : ℝ) ^ (2 * m) := pow_pos hk₀_pos _
  rw [mul_add, ← mul_div_assoc, hsign]
  have hlt := div_lt_div_of_pos_right hsmall hpow_pos
  linarith

private noncomputable def polyWeightRaw (m : ℕ) (s : ℝ) : ℝ :=
  s ^ (2 * m - 1) * (1 - s) ^ (2 * m + 2)

private noncomputable def polyWeight (m : ℕ) (s : ℝ) : ℝ :=
  polyWeightRaw m s / ∫ u in (0 : ℝ)..1, polyWeightRaw m u

private lemma isWeight_polyWeightRaw (m : ℕ) : IsWeight (polyWeightRaw m) := by
  refine isWeight_of_continuous_pos_Ioo (by unfold polyWeightRaw; fun_prop) (fun s hs ↦ ?_)
    (fun s hs ↦ ?_)
  · exact mul_nonneg (pow_nonneg hs.1 _) (pow_nonneg (sub_nonneg.mpr hs.2) _)
  · exact mul_pos (pow_pos hs.1 _) (pow_pos (sub_pos.mpr hs.2) _)

private lemma iteratedDeriv_one_sub_pow (b k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (1 - s) ^ b) x =
      (-1 : ℝ) ^ k * (b.descFactorial k : ℝ) * (1 - x) ^ (b - k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s : ℝ ↦ (1 - s) ^ b) =
      fun s : ℝ ↦ (-1 : ℝ) ^ k * (b.descFactorial k : ℝ) * (1 - s) ^ (b - k) from funext ih]
    by_cases hbk : k < b
    · have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) x :=
        HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id x)
      have h1 := (hsub.pow (b - k)).const_mul ((-1 : ℝ) ^ k * (b.descFactorial k : ℝ))
      convert h1.deriv using 1
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub, pow_succ]
      ring
    · have hsub0 : b - k = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hbk)
      simp [hsub0]

private lemma iteratedDeriv_polyWeightRaw_zero_lt {m j : ℕ} (hj : j < 2 * m - 1) :
    iteratedDeriv j (polyWeightRaw m) 0 = 0 := by
  have hmul : polyWeightRaw m =
      (fun s : ℝ ↦ s ^ (2 * m - 1)) * (fun s : ℝ ↦ (1 - s) ^ (2 * m + 2)) := rfl
  rw [hmul, iteratedDeriv_mul (contDiff_id.pow _).contDiffAt
    ((contDiff_const.sub contDiff_id).pow _).contDiffAt]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hil : i < 2 * m - 1 := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj
  rw [iteratedDeriv_pow, zero_pow (by omega), mul_zero, mul_zero, zero_mul]

private lemma iteratedDeriv_polyWeightRaw_zero_eq (m : ℕ) :
    iteratedDeriv (2 * m - 1) (polyWeightRaw m) 0 = ((2 * m - 1).factorial : ℝ) := by
  set a := 2 * m - 1
  have hmul : polyWeightRaw m = (fun s : ℝ ↦ s ^ a) * (fun s : ℝ ↦ (1 - s) ^ (2 * m + 2)) := rfl
  rw [hmul, iteratedDeriv_mul (contDiff_id.pow _).contDiffAt
    ((contDiff_const.sub contDiff_id).pow _).contDiffAt, Finset.sum_eq_single a]
  · rw [Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_pow, Nat.descFactorial_self,
      Nat.sub_self, pow_zero, mul_one, iteratedDeriv_zero]
    simp
  · intro i hi hne
    have hil : i < a := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    rw [iteratedDeriv_pow, zero_pow (by omega), mul_zero, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnot

private lemma iteratedDeriv_polyWeightRaw_one_lt {m j : ℕ} (hj : j < 2 * m + 2) :
    iteratedDeriv j (polyWeightRaw m) 1 = 0 := by
  have hmul : polyWeightRaw m =
      (fun s : ℝ ↦ s ^ (2 * m - 1)) * (fun s : ℝ ↦ (1 - s) ^ (2 * m + 2)) := rfl
  rw [hmul, iteratedDeriv_mul (contDiff_id.pow _).contDiffAt
    ((contDiff_const.sub contDiff_id).pow _).contDiffAt]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hji : j - i < 2 * m + 2 := lt_of_le_of_lt (Nat.sub_le j i) hj
  rw [iteratedDeriv_one_sub_pow, sub_self, zero_pow (by omega), mul_zero, mul_zero]

private lemma iteratedDeriv_polyWeight_eq (m j : ℕ) (s : ℝ) :
    iteratedDeriv j (polyWeight m) s =
      iteratedDeriv j (polyWeightRaw m) s / ∫ u in (0 : ℝ)..1, polyWeightRaw m u := by
  have hfun : polyWeight m = fun x : ℝ ↦
      polyWeightRaw m x * (∫ u in (0 : ℝ)..1, polyWeightRaw m u)⁻¹ := by
    ext x; simp [polyWeight, div_eq_mul_inv]
  rw [hfun, iteratedDeriv_mul_const_field, div_eq_mul_inv]

private lemma contDiff_polyWeight (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞ω) (polyWeight m) := by
  unfold polyWeight polyWeightRaw
  exact ((contDiff_id.pow _).mul ((contDiff_const.sub contDiff_id).pow _)).div_const _

private lemma ibp_iterAntideriv {ψ W : ℝ → ℝ} (hψ : InPhiClass ψ)
    (hW : ContDiff ℝ (⊤ : ℕ∞ω) W) {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    ∫ s in (0 : ℝ)..1, iterAntideriv ψ 0 (t * s) * W s =
      (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / t ^ (j + 1) *
        (iterAntideriv ψ (j + 1) t * iteratedDeriv j W 1 -
          iterAntideriv ψ (j + 1) 0 * iteratedDeriv j W 0)) +
      (-1 : ℝ) ^ n / t ^ n *
        ∫ s in (0 : ℝ)..1, iterAntideriv ψ n (t * s) * iteratedDeriv n W s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hu : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (iteratedDeriv n W) (iteratedDeriv (n + 1) W s) s := fun s _ ↦ by
      rw [iteratedDeriv_succ]
      exact (hW.differentiable_iteratedDeriv n (by simp)).differentiableAt.hasDerivAt
    have hv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ iterAntideriv ψ (n + 1) (t * x) / t)
          (iterAntideriv ψ n (t * s)) s := fun s _ ↦ by
      have h1 := ((iterAntideriv_hasDerivAt hψ n (t * s)).comp s
        ((hasDerivAt_id s).const_mul t)).div_const t
      simpa [mul_div_cancel_right₀ _ ht] using h1
    have hu' : IntervalIntegrable (iteratedDeriv (n + 1) W) volume 0 1 :=
      (hW.continuous_iteratedDeriv (n + 1) (by simp)).intervalIntegrable 0 1
    have hv' : IntervalIntegrable (fun s : ℝ ↦ iterAntideriv ψ n (t * s)) volume 0 1 :=
      ((iterAntideriv_continuous hψ n).comp (continuous_const.mul continuous_id)).intervalIntegrable
        0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hcomm1 : ∫ s in (0 : ℝ)..1, iterAntideriv ψ n (t * s) * iteratedDeriv n W s =
        ∫ s in (0 : ℝ)..1, iteratedDeriv n W s * iterAntideriv ψ n (t * s) :=
      intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
    have hcomm2 : ∫ s in (0 : ℝ)..1,
          iteratedDeriv (n + 1) W s * (iterAntideriv ψ (n + 1) (t * s) / t) =
        t⁻¹ * ∫ s in (0 : ℝ)..1, iterAntideriv ψ (n + 1) (t * s) * iteratedDeriv (n + 1) W s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hcomm1, hibp, hcomm2, mul_one, mul_zero, pow_succ (-1 : ℝ), pow_succ t]
    field_simp [ht]; ring

/-- **Vasil'ev Weight Existence Theorem** (Section 6 of `arXiv:1703.04655v1`): for every function
`ψ ∈ Φ`, there exist a normalized weight `V` and `γ > 0` such that
`psiMean ψ ≤ GFunc ψ V 1 γ`. -/
theorem exists_normalizedWeight_and_gamma_ge_psiMean
    {ψ : ℝ → ℝ} (hψ : InPhiClass ψ) :
    ∃ (V : ℝ → ℝ) (γ : ℝ), IsNormalizedWeight V ∧ 0 < γ ∧ psiMean ψ ≤ GFunc ψ V 1 γ := by
  obtain ⟨m, hm1, hpos⟩ := exists_pos_iterAntideriv_two_mul_zero hψ
  set W : ℝ → ℝ := polyWeight m
  have hW_norm : IsNormalizedWeight W := isNormalizedWeight_div_integral (isWeight_polyWeightRaw m)
  have hW_smooth : ContDiff ℝ (⊤ : ℕ∞ω) W := contDiff_polyWeight m
  have hI_pos : 0 < ∫ u in (0 : ℝ)..1, polyWeightRaw m u := (isWeight_polyWeightRaw m).integral_pos
  have hc₀_pos : 0 < iterAntideriv ψ (2 * m) 0 * iteratedDeriv (2 * m - 1) W 0 := by
    rw [iteratedDeriv_polyWeight_eq, iteratedDeriv_polyWeightRaw_zero_eq]
    exact mul_pos hpos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hI_pos)
  set c₀ : ℝ := iterAntideriv ψ (2 * m) 0 * iteratedDeriv (2 * m - 1) W 0
  obtain ⟨M₁, hM₁0, hM₁⟩ := periodic_abs_bounded (iterAntideriv_continuous hψ (2 * m + 1))
    (iterAntideriv_periodic hψ (2 * m + 1))
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hW_smooth.continuous_iteratedDeriv (2 * m + 1) (by simp)).continuousOn
  set M₂' : ℝ := max M₂ 0
  set C : ℝ := |iterAntideriv ψ (2 * m + 1) 0 * iteratedDeriv (2 * m) W 0| + M₁ * M₂'
  set γ : ℝ := max 1 (C / c₀ + 1)
  refine ⟨W, γ, hW_norm, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  rw [le_GFunc_iff hψ hW_norm.isWeight]
  intro t ht
  rw [one_mul]
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
  have hψc := hψ.continuous
  have hWc := hW_smooth.continuous
  have hdiff : gammaKernel ψ W t - psiMean ψ =
      ∫ s in (0 : ℝ)..1, iterAntideriv ψ 0 (t * s) * W s := by
    rw [gammaKernel_def]
    simp only [iterAntideriv, sub_mul]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s : ℝ ↦ ψ (t * s) * W s).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ ↦ psiMean ψ * W s).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hW_norm.integral_eq_one, mul_one]
  have hibp := ibp_iterAntideriv hψ hW_smooth ht_ne (2 * m + 1)
  have hsum_eq :
      ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j / t ^ (j + 1) *
        (iterAntideriv ψ (j + 1) t * iteratedDeriv j W 1 -
          iterAntideriv ψ (j + 1) 0 * iteratedDeriv j W 0) =
      c₀ / t ^ (2 * m) -
        iterAntideriv ψ (2 * m + 1) 0 * iteratedDeriv (2 * m) W 0 / t ^ (2 * m + 1) := by
    have hsplit : 2 * m + 1 = (2 * m - 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have hhead : ∑ j ∈ Finset.range (2 * m - 1), (-1 : ℝ) ^ j / t ^ (j + 1) *
        (iterAntideriv ψ (j + 1) t * iteratedDeriv j W 1 -
          iterAntideriv ψ (j + 1) 0 * iteratedDeriv j W 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [iteratedDeriv_polyWeight_eq, iteratedDeriv_polyWeightRaw_one_lt
        (by have := Finset.mem_range.mp hj; omega),
        iteratedDeriv_polyWeight_eq, iteratedDeriv_polyWeightRaw_zero_lt (Finset.mem_range.mp hj)]
      simp
    have h1a : iteratedDeriv (2 * m - 1) W 1 = 0 := by
      rw [iteratedDeriv_polyWeight_eq, iteratedDeriv_polyWeightRaw_one_lt (by omega), zero_div]
    have h1b : iteratedDeriv (2 * m - 1 + 1) W 1 = 0 := by
      rw [iteratedDeriv_polyWeight_eq, iteratedDeriv_polyWeightRaw_one_lt (by omega), zero_div]
    have heq1 : 2 * m - 1 + 1 = 2 * m := by omega
    have heq2 : 2 * m - 1 + 2 = 2 * m + 1 := by omega
    have hodd : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
      rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ,
        (neg_one_pow_eq_one_iff_even (by norm_num)).mpr ⟨m - 1, by ring⟩]; ring
    have heven : (-1 : ℝ) ^ (2 * m) = 1 :=
      (neg_one_pow_eq_one_iff_even (by norm_num)).mpr ⟨m, by ring⟩
    rw [hhead, zero_add, h1a, h1b, heq1, heq2, hodd, heven]
    dsimp [c₀]; ring
  have hrem_abs :
      |(-1 : ℝ) ^ (2 * m + 1) / t ^ (2 * m + 1) *
        ∫ s in (0 : ℝ)..1, iterAntideriv ψ (2 * m + 1) (t * s) *
          iteratedDeriv (2 * m + 1) W s| ≤ M₁ * M₂' / |t| ^ (2 * m + 1) := by
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow]
    have hint_le : |∫ s in (0 : ℝ)..1, iterAntideriv ψ (2 * m + 1) (t * s) *
        iteratedDeriv (2 * m + 1) W s| ≤ M₁ * M₂' := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := M₁ * M₂')
        (f := fun s : ℝ ↦ iterAntideriv ψ (2 * m + 1) (t * s) * iteratedDeriv (2 * m + 1) W s)
        (fun s hs ↦ by
          rw [uIoc_of_le zero_le_one] at hs
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hM₁ (t * s)) ((hM₂ s (Ioc_subset_Icc_self hs)).trans
            (le_max_left _ _)) (abs_nonneg _) hM₁0)
      simpa [Real.norm_eq_abs] using h1
    calc 1 / |t| ^ (2 * m + 1) *
          |∫ s in (0 : ℝ)..1, iterAntideriv ψ (2 * m + 1) (t * s) *
            iteratedDeriv (2 * m + 1) W s|
        ≤ 1 / |t| ^ (2 * m + 1) * (M₁ * M₂') := by gcongr
      _ = M₁ * M₂' / |t| ^ (2 * m + 1) := by ring
  have hterm2_abs :
      |iterAntideriv ψ (2 * m + 1) 0 * iteratedDeriv (2 * m) W 0 / t ^ (2 * m + 1)| =
      |iterAntideriv ψ (2 * m + 1) 0 * iteratedDeriv (2 * m) W 0| / |t| ^ (2 * m + 1) := by
    rw [abs_div, abs_pow]
  have ht_even : t ^ (2 * m) = |t| ^ (2 * m) := by
    rw [pow_mul, pow_mul, sq_abs]
  have hge : c₀ / |t| ^ (2 * m) - C / |t| ^ (2 * m + 1) ≤ gammaKernel ψ W t - psiMean ψ := by
    rw [hdiff, hibp, hsum_eq, ht_even]
    have ha1 := le_abs_self
      (iterAntideriv ψ (2 * m + 1) 0 * iteratedDeriv (2 * m) W 0 / t ^ (2 * m + 1))
    have ha2 := neg_abs_le
      ((-1 : ℝ) ^ (2 * m + 1) / t ^ (2 * m + 1) *
        ∫ s in (0 : ℝ)..1, iterAntideriv ψ (2 * m + 1) (t * s) *
          iteratedDeriv (2 * m + 1) W s)
    dsimp [C]; rw [add_div]; linarith [hterm2_abs, hrem_abs]
  have hC_lt : C / |t| ^ (2 * m + 1) ≤ c₀ / |t| ^ (2 * m) := by
    rw [pow_succ', ← div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ ht_pos).mpr ?_) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ht) hc₀_pos.le
    rw [mul_add, mul_div_cancel₀ _ hc₀_pos.ne', mul_one] at hmul
    linarith
  linarith

end PartA

end Papers.arxiv_1703_04655

end
