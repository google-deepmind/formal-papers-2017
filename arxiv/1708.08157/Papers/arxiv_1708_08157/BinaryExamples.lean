module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Szabó and Bharath K. Sriperumbudur,
   "Characteristic and Universal Tensor Product Kernels", Journal of Machine Learning Research
   18(233):1-29, 2018 (Submitted 8/17; Revised 6/18; Published 7/18; arXiv:1708.08157,
   https://arxiv.org/abs/1708.08157). Original paper copyright (c) 2018 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_08157.MeasureClasses

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.VectorMeasure.Operations
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Binary Counterexamples and Explicit Tensor Families (Examples 1--3 and Appendix A)

This module formalizes Examples 1, 2, and 3 together with their detailed proofs in Sections 5.2,
5.4, and 5.7 and the 6-parameter rational family in Appendix A of Szab\'o and Sriperumbudur,
*Characteristic and Universal Tensor Product Kernels* (*Journal of Machine Learning Research*
18(233):1--29, 2018; `arXiv:1708.08157`, published revision `17-492.tex`).

## Main declarations

* `Papers.arxiv_1708_08157.binarySignKernel`, `Papers.arxiv_1708_08157.binaryDeltaKernel`:
  the binary sign kernel $2\delta_{x,y} - 1$ and Kronecker delta kernel $\delta_{x,y}$ on `Fin 2`,
  with `isBoundedMeasurableKernel_binarySignKernel`, `isCharacteristicKernel_binarySignKernel`,
  `not_isC0UniversalKernel_binarySignKernel`, `isBoundedMeasurableKernel_binaryDeltaKernel`, and
  `isC0UniversalKernel_binaryDeltaKernel`.
* `Papers.arxiv_1708_08157.not_isTensorCharacteristic_binarySignKernel_prod`,
  `Papers.arxiv_1708_08157.not_isCharacteristicKernel_binarySignKernel_prod`,
  `Papers.arxiv_1708_08157.isICharacteristic_binarySignKernel_prod`, and
  `Papers.arxiv_1708_08157.example1ParametricTensor_factorizes`: Example 1 (Section 5.2, Tables 1
  and 2, Equations (17)--(19)).
* `Papers.arxiv_1708_08157.example2ProbWitness1`,
  `Papers.arxiv_1708_08157.example2ProbWitness2`,
  `Papers.arxiv_1708_08157.not_isICharacteristic_binarySignKernel_fin3`,
  `Papers.arxiv_1708_08157.appendixATensor`,
  `Papers.arxiv_1708_08157.appendixATensor_solves_system`,
  `Papers.arxiv_1708_08157.appendixATensor_witness1_eval`, and
  `Papers.arxiv_1708_08157.appendixATensor_witness2_eval`: Example 2 (Section 5.4,
  Equations (25)--(32)) and the 6-parameter analytical solution in Appendix A.
* `Papers.arxiv_1708_08157.mixedBinaryKernel` and
  `Papers.arxiv_1708_08157.not_isICharacteristic_mixedBinaryKernel`: Example 3 (Section 5.7,
  Equations (36)--(38)), showing that $(2\delta - 1) \otimes \delta \otimes \delta$ fails to be
  $\mathcal{I}$-characteristic even though two factors are $c_0$-universal and the third is
  characteristic.
-/

public section

namespace Papers.arxiv_1708_08157

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

/-! ### Finite-type signed-measure and probability-measure evaluation helpers -/

private lemma signedMeasure_singleton_jordan {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : SignedMeasure α) (x : α) :
    s {x} =
      s.toJordanDecomposition.posPart.real {x} - s.toJordanDecomposition.negPart.real {x} := by
  have hj : s.toJordanDecomposition.posPart.toSignedMeasure -
      s.toJordanDecomposition.negPart.toSignedMeasure = s :=
    s.toSignedMeasure_toJordanDecomposition
  have h1 : (s.toJordanDecomposition.posPart.toSignedMeasure -
      s.toJordanDecomposition.negPart.toSignedMeasure) {x} = s {x} := by rw [hj]
  rw [sub_apply, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x),
    Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x)] at h1
  exact h1.symm

private lemma kernelQuadForm_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (k : α → α → ℝ) (s : SignedMeasure α) :
    SignedMeasure.kernelQuadForm k s = ∑ x : α, ∑ y : α, s {x} * s {y} * k x y := by
  set j := s.toJordanDecomposition
  have hdbl (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      (∫ x, ∫ y, k x y ∂ν ∂μ) = ∑ x : α, ∑ y : α, μ.real {x} * ν.real {y} * k x y := by
    rw [integral_fintype _]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [integral_fintype _, smul_eq_mul, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [smul_eq_mul]; ring
      · exact Integrable.of_finite
    · exact Integrable.of_finite
  rw [SignedMeasure.kernelQuadForm_def]
  dsimp only
  rw [hdbl j.posPart j.posPart, hdbl j.negPart j.posPart,
    hdbl j.posPart j.negPart, hdbl j.negPart j.negPart]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, signedMeasure_singleton_jordan]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only [j]; ring

private lemma signedMeasure_totalMass_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : SignedMeasure α) :
    s.totalMass = ∑ x : α, s {x} := by
  set j := s.toJordanDecomposition
  have hj : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = s :=
    s.toSignedMeasure_toJordanDecomposition
  have h1 : (j.posPart.toSignedMeasure - j.negPart.toSignedMeasure) Set.univ = s Set.univ := by
    rw [hj]
  rw [SignedMeasure.totalMass_def, ← h1, sub_apply,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
    ← Finset.coe_univ, ← sum_measureReal_singleton, ← sum_measureReal_singleton,
    ← Finset.sum_sub_distrib]
  simp_rw [signedMeasure_singleton_jordan]; rfl

private lemma signedMeasure_eq_zero_of_singleton_eq_zero {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : SignedMeasure α)
    (h : ∀ x : α, s {x} = 0) : s = 0 := by
  set j := s.toJordanDecomposition
  have hj : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = s :=
    s.toSignedMeasure_toJordanDecomposition
  have hmeas_eq : j.posPart = j.negPart := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    have hx : j.posPart.real {x} - j.negPart.real {x} = 0 := by
      rw [← signedMeasure_singleton_jordan, h x]
    rw [measureReal_def, measureReal_def] at hx
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (sub_eq_zero.mp hx)
  ext E hE
  rw [← hj, sub_apply, zero_apply, Measure.toSignedMeasure_apply_measurable hE,
    Measure.toSignedMeasure_apply_measurable hE, hmeas_eq, sub_self]

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] (S : Finset α)
    (f : α → Measure α) (E : Set α) : (∑ x ∈ S, f x) E = ∑ x ∈ S, f x E := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private noncomputable def finProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) : ProbabilityMeasure α := by
  let μ : Measure α := ∑ x : α, ENNReal.ofReal (w x) • Measure.dirac x
  have hμ_univ : μ Set.univ = 1 := by
    dsimp [μ]; rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw0 x), hw1, ENNReal.ofReal_one]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  exact ⟨μ, inferInstance⟩

private lemma finProbMeasure_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) (y : α) :
    ((finProbMeasure w hw0 hw1 : Measure α)).real {y} = w y := by
  rw [measureReal_def]; dsimp [finProbMeasure]; rw [finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y]
  · rw [Measure.dirac_apply_of_mem (Set.mem_singleton y), mul_one, ENNReal.toReal_ofReal (hw0 y)]
  · intro x _ hxy
    rw [Measure.dirac_apply' x (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy), mul_zero]
  · intro hy; exact absurd (Finset.mem_univ y) hy

private lemma probMeasure_sub_pi_eq_zero_iff {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ m, MeasurableSpace (X m)] (P : ProbabilityMeasure (∀ m, X m)) :
    (P : Measure (∀ m, X m)).toSignedMeasure -
      (Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)).toSignedMeasure = 0 ↔
    (P : Measure (∀ m, X m)) =
      Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m) := by
  let Q : Measure (∀ m, X m) := Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)
  change (P : Measure (∀ m, X m)).toSignedMeasure - Q.toSignedMeasure = 0 ↔
    (P : Measure (∀ m, X m)) = Q
  rw [sub_eq_zero]
  constructor
  · intro h; ext E hE
    have hE' : (P : Measure (∀ m, X m)).toSignedMeasure E = Q.toSignedMeasure E := by rw [h]
    rw [Measure.toSignedMeasure_apply_measurable hE, Measure.toSignedMeasure_apply_measurable hE,
      measureReal_def, measureReal_def] at hE'
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hE'
  · intro h; ext E hE; simp only [Measure.toSignedMeasure_apply_measurable hE, h]

private lemma sum_fin2_fin2 (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ v : Fin 2 → Fin 2, f v) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun v ↦ (v 0, v 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]; dsimp [e]; ring

private lemma sum_fin3_fin2 (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ v : Fin 3 → Fin 2, f v) =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  let e : (Fin 2 × Fin 2) × Fin 2 ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p ↦ ![p.1.1, p.1.2, p.2], invFun := fun v ↦ ((v 0, v 1), v 2),
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; dsimp [e]; ring

private lemma forall_fin2_fin2 {P : (Fin 2 → Fin 2) → Prop}
    (h00 : P ![0, 0]) (h01 : P ![0, 1]) (h10 : P ![1, 0]) (h11 : P ![1, 1]) :
    ∀ v : Fin 2 → Fin 2, P v := by
  intro v; have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  rcases Fin.exists_fin_two.mp ⟨v 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨v 1, rfl⟩ with h1 | h1 <;> rw [h0, h1]
  exacts [h00, h01, h10, h11]

private lemma forall_fin3_fin2 {P : (Fin 3 → Fin 2) → Prop}
    (h000 : P ![0, 0, 0]) (h001 : P ![0, 0, 1]) (h010 : P ![0, 1, 0]) (h011 : P ![0, 1, 1])
    (h100 : P ![1, 0, 0]) (h101 : P ![1, 0, 1]) (h110 : P ![1, 1, 0]) (h111 : P ![1, 1, 1]) :
    ∀ v : Fin 3 → Fin 2, P v := by
  intro v; have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  rcases Fin.exists_fin_two.mp ⟨v 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨v 1, rfl⟩ with h1 | h1 <;>
    rcases Fin.exists_fin_two.mp ⟨v 2, rfl⟩ with h2 | h2 <;> rw [h0, h1, h2]
  exacts [h000, h001, h010, h011, h100, h101, h110, h111]

private lemma probMeasure_marginal_real_singleton {n : ℕ}
    (P : ProbabilityMeasure (Fin n → Fin 2)) (m : Fin n) (b : Fin 2) :
    ((P : Measure (Fin n → Fin 2)).map (Function.eval m)).real {b} =
      ∑ v : Fin n → Fin 2, if v m = b then (P : Measure (Fin n → Fin 2)).real {v} else 0 := by
  rw [measureReal_def, Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton b),
    ← measureReal_def]
  have hpre : ((Function.eval m : (Fin n → Fin 2) → Fin 2) ⁻¹' {b}) =
      ((Finset.univ.filter fun v : Fin n → Fin 2 ↦ v m = b : Finset (Fin n → Fin 2)) :
        Set (Fin n → Fin 2)) := by ext v; simp [Function.eval]
  rw [hpre, ← sum_measureReal_singleton, ← Finset.sum_filter]

private lemma probMeasure_sub_pi_real_singleton {n : ℕ}
    (P : ProbabilityMeasure (Fin n → Fin 2)) (v : Fin n → Fin 2) :
    ((P : Measure (Fin n → Fin 2)).toSignedMeasure -
        (Measure.pi fun m ↦ (P : Measure (Fin n → Fin 2)).map (Function.eval m)).toSignedMeasure)
      {v} =
    (P : Measure (Fin n → Fin 2)).real {v} -
      ∏ m : Fin n, ((P : Measure (Fin n → Fin 2)).map (Function.eval m)).real {v m} := by
  have hsing : MeasurableSet ({v} : Set (Fin n → Fin 2)) := measurableSet_singleton v
  have hrect : ({v} : Set (Fin n → Fin 2)) = Set.univ.pi fun m ↦ {v m} := by
    ext z; simp [funext_iff]
  rw [sub_apply, Measure.toSignedMeasure_apply_measurable hsing,
    Measure.toSignedMeasure_apply_measurable hsing, measureReal_def (μ := Measure.pi _),
    hrect, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [measureReal_def]

private noncomputable def diracDiffFin2 : SignedMeasure (Fin 2) :=
  (Measure.dirac (0 : Fin 2)).toSignedMeasure - (Measure.dirac (1 : Fin 2)).toSignedMeasure

private noncomputable def diracSumFin2 : SignedMeasure (Fin 2) :=
  (Measure.dirac (0 : Fin 2)).toSignedMeasure + (Measure.dirac (1 : Fin 2)).toSignedMeasure

private lemma diracDiffFin2_singleton (x : Fin 2) :
    diracDiffFin2 {x} = if x = 0 then 1 else -1 := by
  have hsing : MeasurableSet ({x} : Set (Fin 2)) := measurableSet_singleton x
  dsimp [diracDiffFin2]; rw [sub_apply, Measure.toSignedMeasure_apply_measurable hsing,
    Measure.toSignedMeasure_apply_measurable hsing, measureReal_def, measureReal_def]
  fin_cases x <;> simp

private lemma diracSumFin2_singleton (x : Fin 2) : diracSumFin2 {x} = 1 := by
  have hsing : MeasurableSet ({x} : Set (Fin 2)) := measurableSet_singleton x
  dsimp [diracSumFin2]; rw [add_apply, Measure.toSignedMeasure_apply_measurable hsing,
    Measure.toSignedMeasure_apply_measurable hsing, measureReal_def, measureReal_def]
  fin_cases x <;> simp

/-! ### Binary kernels on `Fin 2` -/

/-- The binary sign kernel $k(x, y) = 2\delta_{x,y} - 1$ on `Fin 2`. -/
def binarySignKernel (x y : Fin 2) : ℝ :=
  if x = y then 1 else -1

@[simp]
lemma binarySignKernel_apply (x y : Fin 2) :
    binarySignKernel x y = if x = y then 1 else -1 := by rw [binarySignKernel]

lemma binarySignKernel_def :
    binarySignKernel = fun x y ↦ if x = y then 1 else -1 := by ext x y; rw [binarySignKernel]

/-- The Kronecker delta kernel $k(x, y) = \delta_{x,y}$ on `Fin 2`. -/
def binaryDeltaKernel (x y : Fin 2) : ℝ :=
  if x = y then 1 else 0

@[simp]
lemma binaryDeltaKernel_apply (x y : Fin 2) :
    binaryDeltaKernel x y = if x = y then 1 else 0 := by rw [binaryDeltaKernel]

lemma binaryDeltaKernel_def :
    binaryDeltaKernel = fun x y ↦ if x = y then 1 else 0 := by ext x y; rw [binaryDeltaKernel]

/-- Section 5.2: `binarySignKernel` is bounded, measurable, and positive semidefinite
(via the rank-one Gram factorization $G = a a^\top$ with $a_i \in \{1, -1\}$). -/
theorem isBoundedMeasurableKernel_binarySignKernel :
    IsBoundedMeasurableKernel binarySignKernel where
  posSemidef := by
    refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr ⟨?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [binarySignKernel]
    · intro ι _ c x
      let a : ι → ℝ := fun i ↦ if c i = 0 then 1 else -1
      have hterm (i j : ι) : binarySignKernel (c i) (c j) = a i * a j := by
        rcases Fin.exists_fin_two.mp ⟨c i, rfl⟩ with h1 | h1 <;>
          rcases Fin.exists_fin_two.mp ⟨c j, rfl⟩ with h2 | h2 <;>
          simp [binarySignKernel, a, h1, h2]
      simp_rw [hterm, star_trivial]
      refine (mul_self_nonneg (∑ i, x i * a i)).trans_eq ?_
      rw [Finset.sum_mul]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
  measurable := Measurable.of_discrete
  bounded := ⟨1, fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [binarySignKernel]⟩

/-- Section 5.2, Equation (10): `binarySignKernel` is characteristic on `Fin 2`, since for any
zero-mass signed measure $s = a_0 \delta_0 + a_1 \delta_1$ ($a_0 + a_1 = 0$),
$Q_k(s) = (a_0 - a_1)^2 = 4 a_0^2 > 0$ whenever $s \ne 0$. -/
theorem isCharacteristicKernel_binarySignKernel :
    SignedMeasure.IsCharacteristicKernel binarySignKernel := by
  rw [SignedMeasure.isCharacteristicKernel_def]
  intro s hs0 hsne
  have hmass : s {0} + s {1} = 0 := by
    have hm := hs0
    rw [SignedMeasure.isZeroMass_iff, ← SignedMeasure.totalMass_def,
      signedMeasure_totalMass_fintype, Fin.sum_univ_two] at hm
    exact hm
  have hquad : SignedMeasure.kernelQuadForm binarySignKernel s = 4 * (s {0}) ^ 2 := by
    rw [kernelQuadForm_fintype, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, binarySignKernel_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    linear_combination -(3 * s {0} - s {1}) * hmass
  have hs0_ne : s {0} ≠ 0 := fun h0 ↦ hsne <|
    signedMeasure_eq_zero_of_singleton_eq_zero s fun x ↦ by
      rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with hx | hx <;> rw [hx] <;> linarith
  rw [hquad]; positivity

/-- Section 5.2 Remark: `binarySignKernel` is not $c_0$-universal on `Fin 2`, as
$s = \delta_0 + \delta_1 \ne 0$ satisfies $Q_k(s) = (1 - 1)^2 = 0$. -/
theorem not_isC0UniversalKernel_binarySignKernel :
    ¬ SignedMeasure.IsC0UniversalKernel binarySignKernel := by
  rw [SignedMeasure.isC0UniversalKernel_def]; push Not
  have hsne : diracSumFin2 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun ν : SignedMeasure (Fin 2) ↦ ν {0}) h0
    rw [diracSumFin2_singleton, zero_apply] at h; norm_num at h
  refine ⟨diracSumFin2, hsne, ?_⟩
  rw [kernelQuadForm_fintype, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, diracSumFin2_singleton, binarySignKernel_apply,
    ↓reduceIte, zero_ne_one, one_ne_zero]
  norm_num

/-- Section 5.7: `binaryDeltaKernel` is bounded, measurable, and positive semidefinite
(its Gram matrix is the $2 \times 2$ identity matrix). -/
theorem isBoundedMeasurableKernel_binaryDeltaKernel :
    IsBoundedMeasurableKernel binaryDeltaKernel where
  posSemidef := by
    have heq : binaryDeltaKernel = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [binaryDeltaKernel]
    rw [heq]; exact Matrix.PosSemidef.one
  measurable := Measurable.of_discrete
  bounded := ⟨1, fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [binaryDeltaKernel]⟩

/-- Section 5.7: `binaryDeltaKernel` is $c_0$-universal on `Fin 2`, since
$Q_\delta(s) = (s\{0\})^2 + (s\{1\})^2 > 0$ for every $s \ne 0$. -/
theorem isC0UniversalKernel_binaryDeltaKernel :
    SignedMeasure.IsC0UniversalKernel binaryDeltaKernel := by
  rw [SignedMeasure.isC0UniversalKernel_def]
  intro s hsne
  have hquad : SignedMeasure.kernelQuadForm binaryDeltaKernel s = (s {0}) ^ 2 + (s {1}) ^ 2 := by
    rw [kernelQuadForm_fintype, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, binaryDeltaKernel_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  have hne_pair : s {0} ≠ 0 ∨ s {1} ≠ 0 := by
    by_contra! hall
    apply hsne
    refine signedMeasure_eq_zero_of_singleton_eq_zero s fun x ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with hx | hx <;> rw [hx]
    exacts [hall.1, hall.2]
  rw [hquad]; rcases hne_pair with h0 | h1 <;> positivity

/-! ### Example 1 (`\label{subsec:ex1}`, Tables 1--2, Equations (17)--(19)) -/

/-- Example 1:
although `binarySignKernel` is characteristic on `Fin 2`, the product kernel
$k_1 \otimes k_2$ is **not** $\otimes$-characteristic, as witnessed by the rank-one signed product
measure $(\delta_0 - \delta_1) \otimes (\delta_0 + \delta_1)$. -/
theorem not_isTensorCharacteristic_binarySignKernel_prod :
    ¬ IsTensorCharacteristic (fun _ : Fin 2 ↦ binarySignKernel) := by
  rw [isTensorCharacteristic_iff_kernelQuadForm_pos]; push Not
  let s : Fin 2 → SignedMeasure (Fin 2) := ![diracDiffFin2, diracSumFin2]
  have hs0_ne : diracDiffFin2 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun ν : SignedMeasure (Fin 2) ↦ ν {0}) h0
    rw [diracDiffFin2_singleton, zero_apply] at h; norm_num at h
  have hs1_ne : diracSumFin2 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun ν : SignedMeasure (Fin 2) ↦ ν {0}) h0
    rw [diracSumFin2_singleton, zero_apply] at h; norm_num at h
  have hs_ne : ∀ m : Fin 2, s m ≠ 0 := fun m ↦ by fin_cases m <;> assumption
  have hprod_ne : signedMeasureProd s ≠ 0 :=
    mt signedMeasureProd_eq_zero_iff.mp (not_exists.mpr hs_ne)
  have hprod_zm : SignedMeasure.isZeroMass (signedMeasureProd s) := by
    rw [SignedMeasure.isZeroMass_iff, ← SignedMeasure.totalMass_def, totalMass_signedMeasureProd,
      Fin.prod_univ_two]
    have hm0 : (s 0).totalMass = 0 := by
      dsimp [s]; rw [signedMeasure_totalMass_fintype, Fin.sum_univ_two]
      simp [diracDiffFin2_singleton]
    rw [hm0, zero_mul]
  refine ⟨s, hprod_zm, hprod_ne, ?_⟩
  rw [kernelQuadForm_tensorProductKernel_signedMeasureProd
    (fun _ ↦ isBoundedMeasurableKernel_binarySignKernel) s, Fin.prod_univ_two]
  have hq1 : SignedMeasure.kernelQuadForm binarySignKernel (s 1) = 0 := by
    dsimp [s]; rw [kernelQuadForm_fintype, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, diracSumFin2_singleton, binarySignKernel_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero]
    norm_num
  rw [hq1, mul_zero]

/-- Example 1: the tensor product kernel $(2\delta - 1)^{\otimes 2}$ on `Fin 2 → Fin 2` is not
characteristic (as a consequence of `not_isTensorCharacteristic_binarySignKernel_prod`). -/
theorem not_isCharacteristicKernel_binarySignKernel_prod :
    ¬ SignedMeasure.IsCharacteristicKernel
      (tensorProductKernel (fun _ : Fin 2 ↦ binarySignKernel)) :=
  fun h ↦ not_isTensorCharacteristic_binarySignKernel_prod
    (isCharacteristic_implies_isTensorCharacteristic h)

/-- Example 1 (Section 5.2, Equations (18)--(19)): the tensor product kernel
$(2\delta - 1)^{\otimes 2}$ on `Fin 2 → Fin 2` **is** $\mathcal{I}$-characteristic. -/
theorem isICharacteristic_binarySignKernel_prod :
    IsICharacteristic (fun _ : Fin 2 ↦ binarySignKernel) := by
  rw [isICharacteristic_iff_kernelQuadForm_eq_zero_iff_eq_pi
    (fun _ ↦ isBoundedMeasurableKernel_binarySignKernel)]
  intro P
  let F : SignedMeasure (Fin 2 → Fin 2) :=
    (P : Measure (Fin 2 → Fin 2)).toSignedMeasure -
      (Measure.pi fun m ↦ (P : Measure (Fin 2 → Fin 2)).map (Function.eval m)).toSignedMeasure
  change SignedMeasure.kernelQuadForm (tensorProductKernel (fun _ : Fin 2 ↦ binarySignKernel)) F =
      0 ↔ _
  rw [← probMeasure_sub_pi_eq_zero_iff P]
  change SignedMeasure.kernelQuadForm (tensorProductKernel (fun _ : Fin 2 ↦ binarySignKernel)) F =
      0 ↔ F = 0
  constructor
  · intro hq0
    let p00 := (P : Measure (Fin 2 → Fin 2)).real {![0, 0]}
    let p01 := (P : Measure (Fin 2 → Fin 2)).real {![0, 1]}
    let p10 := (P : Measure (Fin 2 → Fin 2)).real {![1, 0]}
    let p11 := (P : Measure (Fin 2 → Fin 2)).real {![1, 1]}
    have hsumP : p00 + p01 + p10 + p11 = 1 := by
      have hu : (P : Measure (Fin 2 → Fin 2)).real Set.univ = 1 := by simp [measureReal_def]
      rw [← Finset.coe_univ, ← sum_measureReal_singleton, sum_fin2_fin2] at hu; exact hu
    have hF_eval (b0 b1 : Fin 2) :
        F {![b0, b1]} =
          (P : Measure (Fin 2 → Fin 2)).real {![b0, b1]} -
            ((P : Measure (Fin 2 → Fin 2)).map (Function.eval 0)).real {b0} *
              ((P : Measure (Fin 2 → Fin 2)).map (Function.eval 1)).real {b1} := by
      dsimp [F]; rw [probMeasure_sub_pi_real_singleton, Fin.prod_univ_two]; rfl
    have hm00 : ((P : Measure (Fin 2 → Fin 2)).map (Function.eval 0)).real {0} = p00 + p01 := by
      rw [probMeasure_marginal_real_singleton, sum_fin2_fin2]; simp [p00, p01]
    have hm01 : ((P : Measure (Fin 2 → Fin 2)).map (Function.eval 0)).real {1} = p10 + p11 := by
      rw [probMeasure_marginal_real_singleton, sum_fin2_fin2]; simp [p10, p11]
    have hm10 : ((P : Measure (Fin 2 → Fin 2)).map (Function.eval 1)).real {0} = p00 + p10 := by
      rw [probMeasure_marginal_real_singleton, sum_fin2_fin2]; simp [p00, p10]
    have hm11 : ((P : Measure (Fin 2 → Fin 2)).map (Function.eval 1)).real {1} = p01 + p11 := by
      rw [probMeasure_marginal_real_singleton, sum_fin2_fin2]; simp [p01, p11]
    have ha00 : F {![0, 0]} = p00 - (p00 + p01) * (p00 + p10) := by rw [hF_eval 0 0, hm00, hm10]
    have ha01 : F {![0, 1]} = p01 - (p00 + p01) * (p01 + p11) := by rw [hF_eval 0 1, hm00, hm11]
    have ha10 : F {![1, 0]} = p10 - (p10 + p11) * (p00 + p10) := by rw [hF_eval 1 0, hm01, hm10]
    have ha11 : F {![1, 1]} = p11 - (p10 + p11) * (p01 + p11) := by rw [hF_eval 1 1, hm01, hm11]
    have hquad_eq :
        SignedMeasure.kernelQuadForm (tensorProductKernel (fun _ : Fin 2 ↦ binarySignKernel)) F =
          (F {![0, 0]} - F {![0, 1]} - F {![1, 0]} + F {![1, 1]}) ^ 2 := by
      rw [kernelQuadForm_fintype, sum_fin2_fin2]
      simp only [sum_fin2_fin2, tensorProductKernel_apply, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, binarySignKernel_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    rw [hquad_eq] at hq0
    have hdiff : F {![0, 0]} - F {![0, 1]} - F {![1, 0]} + F {![1, 1]} = 0 :=
      sq_eq_zero_iff.mp hq0
    have hsumF : F {![0, 0]} + F {![0, 1]} + F {![1, 0]} + F {![1, 1]} = 0 := by
      rw [ha00, ha01, ha10, ha11]
      calc (p00 - (p00 + p01) * (p00 + p10)) + (p01 - (p00 + p01) * (p01 + p11)) +
            (p10 - (p10 + p11) * (p00 + p10)) + (p11 - (p10 + p11) * (p01 + p11))
          = (p00 + p01 + p10 + p11) * (1 - (p00 + p01 + p10 + p11)) := by ring
        _ = 1 * (1 - 1) := by rw [hsumP]
        _ = 0 := by ring
    have heq00_11 : F {![0, 0]} = F {![1, 1]} := by
      rw [ha00, ha11]; linear_combination (p00 - p11) * (-hsumP)
    have heq01_10 : F {![0, 1]} = F {![1, 0]} := by
      rw [ha01, ha10]; linear_combination (p01 - p10) * (-hsumP)
    refine signedMeasure_eq_zero_of_singleton_eq_zero F ?_
    refine forall_fin2_fin2 ?_ ?_ ?_ ?_ <;> linarith
  · intro hF0; rw [hF0]; exact SignedMeasure.kernelQuadForm_zero _

/-- Table 2 of Section 5.2: the 2-parameter family of $2 \times 2$ joint
probability tables solving Equations (17)--(19). -/
noncomputable def example1ParametricTensor (a b : ℝ) (i j : Fin 2) : ℝ :=
  match i, j with
  | 0, 0 => a * (1 - (a + b)) / (a + b)
  | 0, 1 => b * (1 - (a + b)) / (a + b)
  | 1, 0 => a
  | 1, 1 => b

@[simp]
lemma example1ParametricTensor_zero_zero (a b : ℝ) :
    example1ParametricTensor a b 0 0 = a * (1 - (a + b)) / (a + b) := by
  rw [example1ParametricTensor]

@[simp]
lemma example1ParametricTensor_zero_one (a b : ℝ) :
    example1ParametricTensor a b 0 1 = b * (1 - (a + b)) / (a + b) := by
  rw [example1ParametricTensor]

@[simp]
lemma example1ParametricTensor_one_zero (a b : ℝ) :
    example1ParametricTensor a b 1 0 = a := by rw [example1ParametricTensor]

@[simp]
lemma example1ParametricTensor_one_one (a b : ℝ) :
    example1ParametricTensor a b 1 1 = b := by rw [example1ParametricTensor]

/-- Section 5.2, Table 2: for $0 \le a, b$, $a + b \le 1$, and $(a, b) \ne (0, 0)$, the table
`example1ParametricTensor a b` has nonnegative entries summing to `1` and factorizes as the
product of its marginals $p_i q_j$ with $p = (1 - (a + b), a + b)$ and
$q = (a/(a+b), b/(a+b))$. -/
theorem example1ParametricTensor_factorizes {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab_le : a + b ≤ 1) (hab_ne : (a, b) ≠ (0, 0)) :
    let p : Fin 2 → ℝ := ![1 - (a + b), a + b]
    let q : Fin 2 → ℝ := ![a / (a + b), b / (a + b)]
    (∀ i j : Fin 2, 0 ≤ example1ParametricTensor a b i j) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, example1ParametricTensor a b i j = 1) ∧
      ((∀ i : Fin 2, 0 ≤ p i) ∧ ∑ i : Fin 2, p i = 1) ∧
      ((∀ j : Fin 2, 0 ≤ q j) ∧ ∑ j : Fin 2, q j = 1) ∧
      (∀ i j : Fin 2, example1ParametricTensor a b i j = p i * q j) := by
  have hab_pos : 0 < a + b := by
    by_contra hle; exact hab_ne (Prod.ext (by linarith) (by linarith))
  have hab_ne0 : a + b ≠ 0 := hab_pos.ne'
  dsimp only
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [example1ParametricTensor_zero_zero]
      exact div_nonneg (mul_nonneg ha (sub_nonneg.mpr hab_le)) hab_pos.le
    · rw [example1ParametricTensor_zero_one]
      exact div_nonneg (mul_nonneg hb (sub_nonneg.mpr hab_le)) hab_pos.le
    · rw [example1ParametricTensor_one_zero]; exact ha
    · rw [example1ParametricTensor_one_one]; exact hb
  · simp only [Fin.sum_univ_two, example1ParametricTensor_zero_zero,
      example1ParametricTensor_zero_one, example1ParametricTensor_one_zero,
      example1ParametricTensor_one_one]; field_simp; ring
  · intro i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [Fin.isValue, Matrix.cons_val_zero]; linarith
    · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · simp [Fin.sum_univ_two]
  · intro j
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · simp only [Fin.isValue, Matrix.cons_val_zero]
      exact div_nonneg ha hab_pos.le
    · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact div_nonneg hb hab_pos.le
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp
  · intro i j
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [example1ParametricTensor_zero_zero]; simp; ring
    · rw [example1ParametricTensor_zero_one]; simp; ring
    · rw [example1ParametricTensor_one_zero]; simp; field_simp
    · rw [example1ParametricTensor_one_one]; simp; field_simp

/-! ### Example 2 and Appendix A -/

/-- Weights on `Fin 3 → Fin 2` for the first explicit distribution in Example 2 (Section 5.4,
item 1): $(1/5, 1/10, 1/10, 1/10, 1/5, 1/10, 1/10, 1/10)$. -/
noncomputable def example2Weights1 (v : Fin 3 → Fin 2) : ℝ :=
  match v 0, v 1, v 2 with
  | 0, 0, 0 => 1 / 5
  | 1, 0, 0 => 1 / 5
  | _, _, _ => 1 / 10

private lemma example2Weights1_nonneg : ∀ v : Fin 3 → Fin 2, 0 ≤ example2Weights1 v := by
  refine forall_fin3_fin2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [example2Weights1]

private lemma example2Weights1_sum : ∑ v : Fin 3 → Fin 2, example2Weights1 v = 1 := by
  rw [sum_fin3_fin2]
  simp only [example2Weights1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-- First explicit probability distribution on `Fin 3 → Fin 2` in Example 2 (Section 5.4,
item 1). -/
noncomputable def example2ProbWitness1 : ProbabilityMeasure (Fin 3 → Fin 2) :=
  finProbMeasure example2Weights1 example2Weights1_nonneg example2Weights1_sum

/-- Weights on `Fin 3 → Fin 2` for the second explicit distribution in Example 2 (Section 5.4,
item 2): $(0, 1/10, 1/10, 1/10, 1/10, 1/10, 3/10, 1/5)$. -/
noncomputable def example2Weights2 (v : Fin 3 → Fin 2) : ℝ :=
  match v 0, v 1, v 2 with
  | 0, 0, 0 => 0
  | 1, 1, 0 => 3 / 10
  | 1, 1, 1 => 1 / 5
  | _, _, _ => 1 / 10

private lemma example2Weights2_nonneg : ∀ v : Fin 3 → Fin 2, 0 ≤ example2Weights2 v := by
  refine forall_fin3_fin2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [example2Weights2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  all_goals norm_num

private lemma example2Weights2_sum : ∑ v : Fin 3 → Fin 2, example2Weights2 v = 1 := by
  rw [sum_fin3_fin2]
  simp only [example2Weights2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-- Second explicit probability distribution on `Fin 3 → Fin 2` in Example 2 (Section 5.4,
item 2). -/
noncomputable def example2ProbWitness2 : ProbabilityMeasure (Fin 3 → Fin 2) :=
  finProbMeasure example2Weights2 example2Weights2_nonneg example2Weights2_sum

private lemma example2Witness1_sub_pi_eval :
    ∀ v : Fin 3 → Fin 2,
      ((example2ProbWitness1 : Measure (Fin 3 → Fin 2)).toSignedMeasure -
          (Measure.pi fun m ↦
            (example2ProbWitness1 : Measure (Fin 3 → Fin 2)).map (Function.eval m)).toSignedMeasure)
        {v} =
      if v 1 = v 2 then 1 / 50 else -(1 / 50) := by
  refine forall_fin3_fin2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [probMeasure_sub_pi_real_singleton, Fin.prod_univ_three]
     simp only [example2ProbWitness1, finProbMeasure_real_singleton,
       probMeasure_marginal_real_singleton, sum_fin3_fin2, example2Weights1,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
     norm_num)

private lemma example2Witness2_sub_pi_eval :
    ∀ v : Fin 3 → Fin 2,
      ((example2ProbWitness2 : Measure (Fin 3 → Fin 2)).toSignedMeasure -
          (Measure.pi fun m ↦
            (example2ProbWitness2 : Measure (Fin 3 → Fin 2)).map (Function.eval m)).toSignedMeasure)
        {v} =
      match v 0, v 1, v 2 with
      | 0, 0, 0 => -(9 / 200)
      | 0, 0, 1 => 11 / 200
      | 1, 1, 0 => 11 / 200
      | 1, 1, 1 => -(9 / 200)
      | _, _, _ => -(1 / 200) := by
  refine forall_fin3_fin2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [probMeasure_sub_pi_real_singleton, Fin.prod_univ_three]
     simp only [example2ProbWitness2, finProbMeasure_real_singleton,
       probMeasure_marginal_real_singleton, sum_fin3_fin2, example2Weights2,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
     norm_num)

private lemma example2ProbWitness1_ne_pi :
    (example2ProbWitness1 : Measure (Fin 3 → Fin 2)) ≠
      Measure.pi fun m ↦
        (example2ProbWitness1 : Measure (Fin 3 → Fin 2)).map (Function.eval m) := by
  intro hpi
  have h0 := (probMeasure_sub_pi_eq_zero_iff example2ProbWitness1).mpr hpi
  have happ := congrArg (fun ν : SignedMeasure (Fin 3 → Fin 2) ↦ ν {![0, 0, 0]}) h0
  rw [example2Witness1_sub_pi_eval, zero_apply] at happ; norm_num at happ

/-- Example 2 (`\label{example:k_m:char=does not=>x_m k_m:I-char}`, Section 5.4): for $M = 3$,
although each factor kernel $k_m(x, x') = 2\delta_{x,x'} - 1$ is characteristic, the triple
product kernel $\bigotimes_{m=1}^3 k_m$ is **not** $\mathcal{I}$-characteristic, as witnessed
by `example2ProbWitness1` (and also by `example2ProbWitness2`). -/
theorem not_isICharacteristic_binarySignKernel_fin3 :
    ¬ IsICharacteristic (fun _ : Fin 3 ↦ binarySignKernel) := by
  rw [isICharacteristic_iff_kernelQuadForm_eq_zero_iff_eq_pi
    (fun _ ↦ isBoundedMeasurableKernel_binarySignKernel)]
  push Not
  refine ⟨example2ProbWitness1, Or.inl ⟨?_, example2ProbWitness1_ne_pi⟩⟩
  rw [kernelQuadForm_fintype, sum_fin3_fin2]
  simp only [sum_fin3_fin2, example2Witness1_sub_pi_eval, tensorProductKernel_apply,
    Fin.prod_univ_three, binarySignKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

/-- Example 2 (Section 5.4, item 2): `example2ProbWitness2` likewise satisfies
$Q_{\otimes_{m=1}^3 k_m}(P - P_1 \otimes P_2 \otimes P_3) = 0$ with
$P \ne P_1 \otimes P_2 \otimes P_3$. -/
theorem example2ProbWitness2_kernelQuadForm_eq_zero :
    SignedMeasure.kernelQuadForm (tensorProductKernel (fun _ : Fin 3 ↦ binarySignKernel))
        ((example2ProbWitness2 : Measure (Fin 3 → Fin 2)).toSignedMeasure -
          (Measure.pi fun m ↦
            (example2ProbWitness2 : Measure (Fin 3 → Fin 2)).map
              (Function.eval m)).toSignedMeasure) = 0 ∧
    (example2ProbWitness2 : Measure (Fin 3 → Fin 2)) ≠
      Measure.pi fun m ↦
        (example2ProbWitness2 : Measure (Fin 3 → Fin 2)).map (Function.eval m) := by
  refine ⟨?_, ?_⟩
  · rw [kernelQuadForm_fintype, sum_fin3_fin2]
    simp only [sum_fin3_fin2, example2Witness2_sub_pi_eval, tensorProductKernel_apply,
      Fin.prod_univ_three, binarySignKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  · intro hpi
    have h0 := (probMeasure_sub_pi_eq_zero_iff example2ProbWitness2).mpr hpi
    have happ := congrArg (fun ν : SignedMeasure (Fin 3 → Fin 2) ↦ ν {![0, 0, 0]}) h0
    rw [example2Witness2_sub_pi_eval, zero_apply] at happ; norm_num at happ

/-- Appendix A: common denominator $D(\mathbf{z})$ of $p_{0,0,0}$ and
$p_{1,0,0}$ in the 6-parameter rational solution family. -/
noncomputable def appendixADenom (z : Fin 6 → ℝ) : ℝ :=
  2 * z 2 * z 1 - z 1 - 2 * z 4 - z 3 - z 0 - 2 * z 5 - z 2 + 2 * z 2 * z 4 + 2 * z 1 * z 4 +
    2 * z 2 * z 0 + 2 * z 1 * z 3 + 2 * z 2 * z 5 + 2 * z 4 * z 3 + 2 * z 1 * z 5 +
    2 * z 4 * z 0 + 4 * z 4 * z 5 + 2 * z 3 * z 0 + 2 * z 3 * z 5 + 2 * z 0 * z 5 +
    2 * z 4 ^ 2 + 2 * z 5 ^ 2

/-- Appendix A: numerator polynomial $N_{0,0,0}(\mathbf{z})$ in
$p_{0,0,0}(\mathbf{z}) = -N_{0,0,0}(\mathbf{z}) / D(\mathbf{z})$. -/
noncomputable def appendixANum000 (z : Fin 6 → ℝ) : ℝ :=
  z 2 + z 1 + z 4 + z 5 - 3 * z 2 * z 1 - 4 * z 2 * z 4 - 4 * z 1 * z 4 - z 2 * z 3 -
    2 * z 2 * z 0 - 2 * z 1 * z 3 - 3 * z 2 * z 5 - 2 * z 4 * z 3 - z 1 * z 0 - 3 * z 1 * z 5 -
    2 * z 4 * z 0 - 4 * z 4 * z 5 - z 3 * z 0 - z 3 * z 5 - z 0 * z 5 + 2 * z 2 * z 1 ^ 2 +
    2 * z 2 ^ 2 * z 1 + 4 * z 2 * z 4 ^ 2 + 2 * z 2 ^ 2 * z 4 + 4 * z 1 * z 4 ^ 2 +
    2 * z 1 ^ 2 * z 4 + 2 * z 2 ^ 2 * z 0 + 2 * z 1 ^ 2 * z 3 + 2 * z 2 * z 5 ^ 2 +
    2 * z 2 ^ 2 * z 5 + 2 * z 4 ^ 2 * z 3 + 2 * z 1 * z 5 ^ 2 + 2 * z 1 ^ 2 * z 5 +
    2 * z 4 ^ 2 * z 0 + 2 * z 4 * z 5 ^ 2 + 4 * z 4 ^ 2 * z 5 - z 2 ^ 2 - z 1 ^ 2 -
    3 * z 4 ^ 2 + 2 * z 4 ^ 3 - z 5 ^ 2 + 6 * z 2 * z 1 * z 4 + 2 * z 2 * z 1 * z 3 +
    2 * z 2 * z 4 * z 3 + 2 * z 2 * z 1 * z 0 + 4 * z 2 * z 1 * z 5 + 4 * z 2 * z 4 * z 0 +
    4 * z 1 * z 4 * z 3 + 6 * z 2 * z 4 * z 5 + 2 * z 1 * z 4 * z 0 + 6 * z 1 * z 4 * z 5 +
    2 * z 2 * z 3 * z 0 + 2 * z 2 * z 3 * z 5 + 2 * z 1 * z 3 * z 0 + 2 * z 2 * z 0 * z 5 +
    2 * z 1 * z 3 * z 5 + 2 * z 4 * z 3 * z 0 + 2 * z 4 * z 3 * z 5 + 2 * z 1 * z 0 * z 5 +
    2 * z 4 * z 0 * z 5

/-- Appendix A: numerator polynomial $N_{1,0,0}(\mathbf{z})$ in
$p_{1,0,0}(\mathbf{z}) = -N_{1,0,0}(\mathbf{z}) / D(\mathbf{z})$. -/
noncomputable def appendixANum100 (z : Fin 6 → ℝ) : ℝ :=
  z 4 + z 3 + z 0 + z 5 - z 2 * z 1 - z 2 * z 4 - z 1 * z 4 - z 2 * z 3 - 2 * z 2 * z 0 -
    2 * z 1 * z 3 - 2 * z 2 * z 5 - 3 * z 4 * z 3 - z 1 * z 0 - 2 * z 1 * z 5 - 3 * z 4 * z 0 -
    4 * z 4 * z 5 - 3 * z 3 * z 0 - 4 * z 3 * z 5 - 4 * z 0 * z 5 + 2 * z 2 * z 0 ^ 2 +
    2 * z 1 * z 3 ^ 2 + 2 * z 2 * z 5 ^ 2 + 2 * z 4 * z 3 ^ 2 + 2 * z 4 ^ 2 * z 3 +
    2 * z 1 * z 5 ^ 2 + 2 * z 4 * z 0 ^ 2 + 2 * z 4 ^ 2 * z 0 + 4 * z 4 * z 5 ^ 2 +
    2 * z 4 ^ 2 * z 5 + 2 * z 3 * z 0 ^ 2 + 2 * z 3 ^ 2 * z 0 + 4 * z 3 * z 5 ^ 2 +
    2 * z 3 ^ 2 * z 5 + 4 * z 0 * z 5 ^ 2 + 2 * z 0 ^ 2 * z 5 - z 4 ^ 2 - z 3 ^ 2 - z 0 ^ 2 -
    3 * z 5 ^ 2 + 2 * z 5 ^ 3 + 2 * z 2 * z 1 * z 3 + 2 * z 2 * z 4 * z 3 + 2 * z 2 * z 1 * z 0 +
    2 * z 2 * z 1 * z 5 + 2 * z 2 * z 4 * z 0 + 2 * z 1 * z 4 * z 3 + 2 * z 2 * z 4 * z 5 +
    2 * z 1 * z 4 * z 0 + 2 * z 1 * z 4 * z 5 + 2 * z 2 * z 3 * z 0 + 2 * z 2 * z 3 * z 5 +
    2 * z 1 * z 3 * z 0 + 4 * z 2 * z 0 * z 5 + 4 * z 1 * z 3 * z 5 + 4 * z 4 * z 3 * z 0 +
    6 * z 4 * z 3 * z 5 + 2 * z 1 * z 0 * z 5 + 6 * z 4 * z 0 * z 5 + 6 * z 3 * z 0 * z 5

/-- Appendix A: the 6-parameter rational tensor
$p_{i_1, i_2, i_3}(\mathbf{z})$ solving Equations (25)--(30) in Example 2. -/
noncomputable def appendixATensor (z : Fin 6 → ℝ) (i j k : Fin 2) : ℝ :=
  match i, j, k with
  | 0, 0, 0 => -(appendixANum000 z / appendixADenom z)
  | 0, 0, 1 => z 2
  | 0, 1, 0 => z 1
  | 0, 1, 1 => z 4
  | 1, 0, 0 => -(appendixANum100 z / appendixADenom z)
  | 1, 0, 1 => z 3
  | 1, 1, 0 => z 0
  | 1, 1, 1 => z 5

private lemma appendixANum000_add_num100 (z : Fin 6 → ℝ) :
    appendixANum000 z + appendixANum100 z =
      (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 - 1) * appendixADenom z := by
  dsimp only [appendixANum000, appendixANum100, appendixADenom]; ring

/-- Appendix A: for any $\mathbf{z} \in [0, 1]^6$ satisfying the
Appendix A denominator nonvanishing and nonnegativity inequalities, `appendixATensor z` has
nonnegative entries summing to `1` and solves Equations (27)--(28)
($a_{000} + a_{011} + a_{101} + a_{110} = 0$ and $a_{001} + a_{010} + a_{100} + a_{111} = 0$). -/
theorem appendixATensor_solves_system {z : Fin 6 → ℝ}
    (hz_nonneg : ∀ m : Fin 6, 0 ≤ z m)
    (hdenom_ne : appendixADenom z ≠ 0)
    (hp000_nonneg : 0 ≤ -(appendixANum000 z / appendixADenom z))
    (hp100_nonneg : 0 ≤ -(appendixANum100 z / appendixADenom z)) :
    let p := appendixATensor z
    let m1 (i : Fin 2) : ℝ := ∑ j : Fin 2, ∑ k : Fin 2, p i j k
    let m2 (j : Fin 2) : ℝ := ∑ i : Fin 2, ∑ k : Fin 2, p i j k
    let m3 (k : Fin 2) : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, p i j k
    let a (i j k : Fin 2) : ℝ := p i j k - m1 i * m2 j * m3 k
    (∀ i j k : Fin 2, 0 ≤ p i j k) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, p i j k = 1) ∧
      (a 0 0 0 + a 0 1 1 + a 1 0 1 + a 1 1 0 = 0) ∧
      (a 0 0 1 + a 0 1 0 + a 1 0 0 + a 1 1 1 = 0) := by
  have hsum_top :
      -(appendixANum000 z / appendixADenom z) + -(appendixANum100 z / appendixADenom z) =
        1 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) := by
    calc -(appendixANum000 z / appendixADenom z) + -(appendixANum100 z / appendixADenom z)
        = -((appendixANum000 z + appendixANum100 z) / appendixADenom z) := by ring
      _ = -(((z 0 + z 1 + z 2 + z 3 + z 4 + z 5 - 1) * appendixADenom z) / appendixADenom z) := by
          rw [appendixANum000_add_num100]
      _ = 1 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) := by
          rw [mul_div_cancel_right₀ _ hdenom_ne]; ring
  intro p m1 m2 m3 a
  have hnonneg : ∀ i j k : Fin 2, 0 ≤ p i j k := by
    intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [p, appendixATensor]
    exacts [hp000_nonneg, hz_nonneg 2, hz_nonneg 1, hz_nonneg 4,
      hp100_nonneg, hz_nonneg 3, hz_nonneg 0, hz_nonneg 5]
  have hsum_one : ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, p i j k = 1 := by
    simp only [p, Fin.sum_univ_two, appendixATensor]; linarith [hsum_top]
  have heq_even : a 0 0 0 + a 0 1 1 + a 1 0 1 + a 1 1 0 = 0 := by
    dsimp only [a, m1, m2, m3, p]; simp only [Fin.sum_univ_two, appendixATensor]
    set p000 := -(appendixANum000 z / appendixADenom z)
    set p100 := -(appendixANum100 z / appendixADenom z)
    have hp100 : p100 = 1 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) - p000 := by linarith [hsum_top]
    rw [hp100]
    have hreduce :
        (p000 + z 4 + z 3 + z 0 -
          ((p000 + z 2 + z 1 + z 4) *
            (p000 + z 2 + (1 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) - p000 + z 3)) *
            (p000 + z 1 + (1 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) - p000 + z 0)) +
          (p000 + z 2 + z 1 + z 4) * (z 1 + z 4 + z 0 + z 5) * (z 2 + z 4 + z 3 + z 5) +
          (1 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) - p000 + z 3 + z 0 + z 5) *
            (p000 + z 2 + (1 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) - p000 + z 3)) *
            (z 2 + z 4 + z 3 + z 5) +
          (1 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) - p000 + z 3 + z 0 + z 5) *
            (z 1 + z 4 + z 0 + z 5) *
            (p000 + z 1 + (1 - (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) - p000 + z 0)))) =
        -2 * (p000 * appendixADenom z + appendixANum000 z) := by
      dsimp only [appendixADenom, appendixANum000]; ring
    have hlin_zero : p000 * appendixADenom z + appendixANum000 z = 0 := by
      dsimp only [p000]; rw [neg_mul, div_mul_cancel₀ _ hdenom_ne, neg_add_cancel]
    linarith [hreduce, hlin_zero]
  have heq_odd : a 0 0 1 + a 0 1 0 + a 1 0 0 + a 1 1 1 = 0 := by
    have htot :
        (a 0 0 0 + a 0 1 1 + a 1 0 1 + a 1 1 0) +
          (a 0 0 1 + a 0 1 0 + a 1 0 0 + a 1 1 1) = 0 := by
      have hs1 := hsum_one
      dsimp only [a, m1, m2, m3]; simp only [Fin.sum_univ_two] at hs1 ⊢
      generalize p 0 0 0 = t000 at hs1 ⊢; generalize p 0 0 1 = t001 at hs1 ⊢
      generalize p 0 1 0 = t010 at hs1 ⊢; generalize p 0 1 1 = t011 at hs1 ⊢
      generalize p 1 0 0 = t100 at hs1 ⊢; generalize p 1 0 1 = t101 at hs1 ⊢
      generalize p 1 1 0 = t110 at hs1 ⊢; generalize p 1 1 1 = t111 at hs1 ⊢
      generalize hM10 : t000 + t001 + (t010 + t011) = M10
      generalize hM11 : t100 + t101 + (t110 + t111) = M11
      generalize hM20 : t000 + t001 + (t100 + t101) = M20
      generalize hM21 : t010 + t011 + (t110 + t111) = M21
      generalize hM30 : t000 + t010 + (t100 + t110) = M30
      generalize hM31 : t001 + t011 + (t101 + t111) = M31
      have hM1 : M10 + M11 = 1 := by linarith [hs1, hM10, hM11]
      have hM2 : M20 + M21 = 1 := by linarith [hs1, hM20, hM21]
      have hM3 : M30 + M31 = 1 := by linarith [hs1, hM30, hM31]
      have hprod_sum :
          M10 * M20 * M30 + M10 * M21 * M31 + M11 * M20 * M31 + M11 * M21 * M30 +
            (M10 * M20 * M31 + M10 * M21 * M30 + M11 * M20 * M30 + M11 * M21 * M31) = 1 := by
        calc M10 * M20 * M30 + M10 * M21 * M31 + M11 * M20 * M31 + M11 * M21 * M30 +
              (M10 * M20 * M31 + M10 * M21 * M30 + M11 * M20 * M30 + M11 * M21 * M31)
            = (M10 + M11) * (M20 + M21) * (M30 + M31) := by ring
          _ = 1 * 1 * 1 := by rw [hM1, hM2, hM3]
          _ = 1 := by ring
      linarith [hs1, hprod_sum]
    linarith [heq_even, htot]
  exact ⟨hnonneg, hsum_one, heq_even, heq_odd⟩

/-- Section 5.4 / Appendix A: evaluating `appendixATensor` at
$\mathbf{z} = (1/10, 1/10, 1/10, 1/10, 1/10, 1/10)$ recovers `example2Weights1`. -/
theorem appendixATensor_witness1_eval :
    ∀ v : Fin 3 → Fin 2,
      appendixATensor ![1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10] (v 0) (v 1) (v 2) =
        example2Weights1 v := by
  set z : Fin 6 → ℝ := ![1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10]
  have hz0 : z 0 = 1 / 10 := rfl; have hz1 : z 1 = 1 / 10 := rfl
  have hz2 : z 2 = 1 / 10 := rfl; have hz3 : z 3 = 1 / 10 := rfl
  have hz4 : z 4 = 1 / 10 := rfl; have hz5 : z 5 = 1 / 10 := rfl
  refine forall_fin3_fin2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [appendixATensor, appendixANum000, appendixANum100, appendixADenom,
       example2Weights1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
       hz0, hz1, hz2, hz3, hz4, hz5]
     norm_num)

/-- Section 5.4 / Appendix A: evaluating `appendixATensor` at
$\mathbf{z} = (3/10, 1/10, 1/10, 1/10, 1/10, 2/10)$ recovers `example2Weights2`. -/
theorem appendixATensor_witness2_eval :
    ∀ v : Fin 3 → Fin 2,
      appendixATensor ![3 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 2 / 10] (v 0) (v 1) (v 2) =
        example2Weights2 v := by
  set z : Fin 6 → ℝ := ![3 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 2 / 10]
  have hz0 : z 0 = 3 / 10 := rfl; have hz1 : z 1 = 1 / 10 := rfl
  have hz2 : z 2 = 1 / 10 := rfl; have hz3 : z 3 = 1 / 10 := rfl
  have hz4 : z 4 = 1 / 10 := rfl; have hz5 : z 5 = 2 / 10 := rfl
  refine forall_fin3_fin2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [appendixATensor, appendixANum000, appendixANum100, appendixADenom,
       example2Weights2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
       hz0, hz1, hz2, hz3, hz4, hz5]
     norm_num)

/-! ### Example 3 -/

/-- Example 3 (`\label{example:k1,k2:univ,k_3:char=does not=>x_m k_m:I-char}`, Section 5.7):
the triple of kernels on `Fin 2` with $k_0 = 2\delta - 1$ (`binarySignKernel`, characteristic)
and $k_1 = k_2 = \delta$ (`binaryDeltaKernel`, $c_0$-universal). -/
def mixedBinaryKernel (m : Fin 3) : Fin 2 → Fin 2 → ℝ :=
  match m with
  | 0 => binarySignKernel
  | 1 => binaryDeltaKernel
  | 2 => binaryDeltaKernel

@[simp]
lemma mixedBinaryKernel_zero : mixedBinaryKernel 0 = binarySignKernel := by rw [mixedBinaryKernel]

@[simp]
lemma mixedBinaryKernel_one : mixedBinaryKernel 1 = binaryDeltaKernel := by rw [mixedBinaryKernel]

@[simp]
lemma mixedBinaryKernel_two : mixedBinaryKernel 2 = binaryDeltaKernel := by rw [mixedBinaryKernel]

/-- Each factor kernel in `mixedBinaryKernel` is bounded, measurable, and positive
semidefinite. -/
theorem isBoundedMeasurableKernel_mixedBinaryKernel (m : Fin 3) :
    IsBoundedMeasurableKernel (mixedBinaryKernel m) := by
  fin_cases m
  · exact isBoundedMeasurableKernel_binarySignKernel
  · exact isBoundedMeasurableKernel_binaryDeltaKernel
  · exact isBoundedMeasurableKernel_binaryDeltaKernel

/-- Example 3 (`\label{example:k1,k2:univ,k_3:char=does not=>x_m k_m:I-char}`, Section 5.7,
Equations (36)--(38)): although two factor kernels are $c_0$-universal and the third is
characteristic, the tensor product kernel $\bigotimes_{m=1}^3 k_m$ is **not**
$\mathcal{I}$-characteristic, as witnessed by `example2ProbWitness1`. -/
theorem not_isICharacteristic_mixedBinaryKernel :
    ¬ IsICharacteristic mixedBinaryKernel := by
  rw [isICharacteristic_iff_kernelQuadForm_eq_zero_iff_eq_pi
    isBoundedMeasurableKernel_mixedBinaryKernel]
  push Not
  refine ⟨example2ProbWitness1, Or.inl ⟨?_, example2ProbWitness1_ne_pi⟩⟩
  rw [kernelQuadForm_fintype, sum_fin3_fin2]
  simp only [sum_fin3_fin2, example2Witness1_sub_pi_eval, tensorProductKernel_apply,
    Fin.prod_univ_three, mixedBinaryKernel_zero, mixedBinaryKernel_one, mixedBinaryKernel_two,
    binarySignKernel_apply, binaryDeltaKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

end Papers.arxiv_1708_08157
