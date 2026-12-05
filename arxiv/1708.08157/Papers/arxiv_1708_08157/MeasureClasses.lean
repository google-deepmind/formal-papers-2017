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

public import Papers.arxiv_1708_08157.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Topology.Compactness.Compact

/-!
# Measure Classes and $\mathcal{F}$-ISPD Relations for Tensor Product Kernels

This module formalizes Section 3 and Section 5.1 of Szab\'o and Sriperumbudur,
*Characteristic and Universal Tensor Product Kernels* (*Journal of Machine Learning Research*
18(233):1--29, 2018; `arXiv:1708.08157`, published revision `17-492.tex`).

## Main declarations

* `Papers.arxiv_1708_08157.zeroMassSignedMeasures`,
  `Papers.arxiv_1708_08157.zeroMassProdSignedMeasures`,
  `Papers.arxiv_1708_08157.jointMinusMarginalsClass`,
  `Papers.arxiv_1708_08157.prodZeroMassSignedMeasures`: the four classes of finite signed
  measures in Definition 1.
* `Papers.arxiv_1708_08157.IsTensorCharacteristic`,
  `Papers.arxiv_1708_08157.IsICharacteristic`,
  `Papers.arxiv_1708_08157.IsTensorZeroCharacteristic`: $\otimes$-characteristic,
  $\mathcal{I}$-characteristic, and $\otimes_0$-characteristic properties of tensor product
  kernels.
* `Papers.arxiv_1708_08157.prodZeroMass_subset_zeroMassProd`,
  `Papers.arxiv_1708_08157.zeroMassProd_subset_zeroMass`,
  `Papers.arxiv_1708_08157.jointMinusMarginals_subset_zeroMass`,
  `Papers.arxiv_1708_08157.zeroMass_subset_univ`: the subset diagram of Equation (6).
* `Papers.arxiv_1708_08157.isICharacteristic_iff_kernelQuadForm_eq_zero_iff_eq_pi`,
  `Papers.arxiv_1708_08157.isTensorZeroCharacteristic_iff_forall_isCharacteristic`, and the
  implications of Equation (8): Remark 2(i)--(v).
* `Papers.arxiv_1708_08157.not_zeroMassProd_inter_jointMinusMarginals_eq_singleton_zero` and
  `Papers.arxiv_1708_08157.zeroMassProd_inter_jointMinusMarginals_atMostOneZeroFactor`:
  counterexample on `Fin 2 → Fin 2` when two factors have zero total mass, and the sharp
  repaired trivial-intersection theorem for Remark 2(vi) / Section 5.1 when at most one factor
  has zero total mass.
-/

public section

namespace Papers.arxiv_1708_08157

open MeasureTheory Filter Topology
open scoped ENNReal ZeroAtInfty

/-! ### Definition 1 (`\label{def:F-char}`, Equation (5) `\label{def:F-char>0}`) -/

/-- Definition 1: the class $[\mathscr{M}_b(X)]^0$ of finite signed
measures on `X` with zero total mass $s(X) = 0$. -/
def zeroMassSignedMeasures (X : Type*) [MeasurableSpace X] : Set (SignedMeasure X) :=
  {s : SignedMeasure X | SignedMeasure.isZeroMass s}

@[simp]
lemma mem_zeroMassSignedMeasures_iff {X : Type*} [MeasurableSpace X] (s : SignedMeasure X) :
    s ∈ zeroMassSignedMeasures X ↔ SignedMeasure.isZeroMass s := Iff.rfl

/-- Definition 1: the class $[\bigotimes_{m \in \iota} \mathscr{M}_b(X_m)]^0$
of finite signed product measures $F = \bigotimes_{m \in \iota} s_m$ having zero total mass
$F(\prod_{m \in \iota} X_m) = 0$. -/
def zeroMassProdSignedMeasures {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ m, MeasurableSpace (X m)] : Set (SignedMeasure (∀ m, X m)) :=
  {F : SignedMeasure (∀ m, X m) |
    (∃ s : ∀ m, SignedMeasure (X m), F = signedMeasureProd s) ∧ SignedMeasure.isZeroMass F}

@[simp]
lemma mem_zeroMassProdSignedMeasures_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (F : SignedMeasure (∀ m, X m)) :
    F ∈ zeroMassProdSignedMeasures X ↔
      (∃ s : ∀ m, SignedMeasure (X m), F = signedMeasureProd s) ∧ SignedMeasure.isZeroMass F :=
  Iff.rfl

/-- Definition 1: the joint-minus-product-of-marginals class
$\mathcal{I} = \{P - \bigotimes_{m \in \iota} P_m : P \in \mathscr{M}_1^+(\prod_m X_m)\}$
on a finite product measurable space. -/
def jointMinusMarginalsClass {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ m, MeasurableSpace (X m)] : Set (SignedMeasure (∀ m, X m)) :=
  {F : SignedMeasure (∀ m, X m) |
    ∃ P : ProbabilityMeasure (∀ m, X m),
      F = (P : Measure (∀ m, X m)).toSignedMeasure -
        (Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)).toSignedMeasure}

@[simp]
lemma mem_jointMinusMarginalsClass_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (F : SignedMeasure (∀ m, X m)) :
    F ∈ jointMinusMarginalsClass X ↔
      ∃ P : ProbabilityMeasure (∀ m, X m),
        F = (P : Measure (∀ m, X m)).toSignedMeasure -
          (Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)).toSignedMeasure :=
  Iff.rfl

/-- Definition 1: the class $\bigotimes_{m \in \iota} \mathscr{M}_b^0(X_m)$
of products $F = \bigotimes_{m \in \iota} s_m$ where every marginal signed measure $s_m$ has zero
total mass $s_m(X_m) = 0$. -/
def prodZeroMassSignedMeasures {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ m, MeasurableSpace (X m)] : Set (SignedMeasure (∀ m, X m)) :=
  {F : SignedMeasure (∀ m, X m) |
    ∃ s : ∀ m, SignedMeasure (X m),
      (∀ m, SignedMeasure.isZeroMass (s m)) ∧ F = signedMeasureProd s}

@[simp]
lemma mem_prodZeroMassSignedMeasures_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (F : SignedMeasure (∀ m, X m)) :
    F ∈ prodZeroMassSignedMeasures X ↔
      ∃ s : ∀ m, SignedMeasure (X m),
        (∀ m, SignedMeasure.isZeroMass (s m)) ∧ F = signedMeasureProd s :=
  Iff.rfl

/-- Definition 1: `tensorProductKernel k` is $\otimes$-characteristic if it
is $\mathcal{F}$-ispd with respect to `zeroMassProdSignedMeasures X`. -/
def IsTensorCharacteristic {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (k : ∀ m, X m → X m → ℝ) : Prop :=
  SignedMeasure.IsFIspdKernel (tensorProductKernel k) (zeroMassProdSignedMeasures X)

lemma isTensorCharacteristic_def {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (k : ∀ m, X m → X m → ℝ) :
    IsTensorCharacteristic k ↔
      SignedMeasure.IsFIspdKernel (tensorProductKernel k) (zeroMassProdSignedMeasures X) :=
  Iff.rfl

lemma isTensorCharacteristic_iff_kernelQuadForm_pos {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (k : ∀ m, X m → X m → ℝ) :
    IsTensorCharacteristic k ↔
      ∀ s : ∀ m, SignedMeasure (X m),
        SignedMeasure.isZeroMass (signedMeasureProd s) →
        signedMeasureProd s ≠ 0 →
        0 < SignedMeasure.kernelQuadForm (tensorProductKernel k) (signedMeasureProd s) := by
  rw [isTensorCharacteristic_def, SignedMeasure.isFIspdKernel_def]
  constructor
  · intro h s hs0 hne
    exact h (signedMeasureProd s) ⟨⟨s, rfl⟩, hs0⟩ hne
  · rintro h F ⟨⟨s, rfl⟩, hs0⟩ hne
    exact h s hs0 hne

/-- Definition 1: `tensorProductKernel k` is $\mathcal{I}$-characteristic
if it is $\mathcal{F}$-ispd with respect to `jointMinusMarginalsClass X`. -/
def IsICharacteristic {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (k : ∀ m, X m → X m → ℝ) : Prop :=
  SignedMeasure.IsFIspdKernel (tensorProductKernel k) (jointMinusMarginalsClass X)

lemma isICharacteristic_def {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (k : ∀ m, X m → X m → ℝ) :
    IsICharacteristic k ↔
      SignedMeasure.IsFIspdKernel (tensorProductKernel k) (jointMinusMarginalsClass X) :=
  Iff.rfl

/-- Definition 1: `tensorProductKernel k` is $\otimes_0$-characteristic
if it is $\mathcal{F}$-ispd with respect to `prodZeroMassSignedMeasures X`. -/
def IsTensorZeroCharacteristic {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (k : ∀ m, X m → X m → ℝ) : Prop :=
  SignedMeasure.IsFIspdKernel (tensorProductKernel k) (prodZeroMassSignedMeasures X)

lemma isTensorZeroCharacteristic_def {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (k : ∀ m, X m → X m → ℝ) :
    IsTensorZeroCharacteristic k ↔
      SignedMeasure.IsFIspdKernel (tensorProductKernel k) (prodZeroMassSignedMeasures X) :=
  Iff.rfl

lemma isTensorZeroCharacteristic_iff_kernelQuadForm_pos {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ m, MeasurableSpace (X m)] (k : ∀ m, X m → X m → ℝ) :
    IsTensorZeroCharacteristic k ↔
      ∀ s : ∀ m, SignedMeasure (X m),
        (∀ m, SignedMeasure.isZeroMass (s m)) →
        signedMeasureProd s ≠ 0 →
        0 < SignedMeasure.kernelQuadForm (tensorProductKernel k) (signedMeasureProd s) := by
  rw [isTensorZeroCharacteristic_def, SignedMeasure.isFIspdKernel_def]
  constructor
  · intro h s hs0 hne
    exact h (signedMeasureProd s) ⟨s, hs0, rfl⟩ hne
  · rintro h F ⟨s, hs0, rfl⟩ hne
    exact h s hs0 hne

/-! ### Equation (6): Inclusions among measure classes -/

/-- Equation (6): for a nonempty finite index set, any product of
zero-mass signed measures has zero total mass on the product space, giving
$\bigotimes_{m \in \iota} \mathscr{M}_b^0(X_m) \subseteq
[\bigotimes_{m \in \iota} \mathscr{M}_b(X_m)]^0$. -/
theorem prodZeroMass_subset_zeroMassProd {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → Type*) [∀ m, MeasurableSpace (X m)] :
    prodZeroMassSignedMeasures X ⊆ zeroMassProdSignedMeasures X := by
  rintro F ⟨s, hs0, rfl⟩
  refine ⟨⟨s, rfl⟩, ?_⟩
  rw [SignedMeasure.isZeroMass_iff, ← SignedMeasure.totalMass_def, totalMass_signedMeasureProd]
  obtain ⟨m₀⟩ := ‹Nonempty ι›
  refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
  rw [SignedMeasure.totalMass_def, ← SignedMeasure.isZeroMass_iff]
  exact hs0 m₀

/-- Equation (6): inclusion
$[\bigotimes_{m \in \iota} \mathscr{M}_b(X_m)]^0 \subseteq
[\mathscr{M}_b(\prod_{m \in \iota} X_m)]^0$. -/
theorem zeroMassProd_subset_zeroMass {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ m, MeasurableSpace (X m)] :
    zeroMassProdSignedMeasures X ⊆ zeroMassSignedMeasures (∀ m, X m) :=
  fun _ hF ↦ hF.2

/-- Equation (6): every difference $P - \bigotimes_{m \in \iota} P_m$
has zero total mass, so $\mathcal{I} \subseteq [\mathscr{M}_b(\prod_{m \in \iota} X_m)]^0$. -/
theorem jointMinusMarginals_subset_zeroMass {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ m, MeasurableSpace (X m)] :
    jointMinusMarginalsClass X ⊆ zeroMassSignedMeasures (∀ m, X m) := by
  rintro F ⟨P, rfl⟩
  let Q : ProbabilityMeasure (∀ m, X m) :=
    ⟨Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m), inferInstance⟩
  exact SignedMeasure.isZeroMass_sub_of_probMeasure P Q

/-- Equation (6):
$[\mathscr{M}_b(\prod_{m \in \iota} X_m)]^0 \subseteq \mathscr{M}_b(\prod_{m \in \iota} X_m)$. -/
theorem zeroMass_subset_univ {ι : Type*}
    (X : ι → Type*) [∀ m, MeasurableSpace (X m)] :
    zeroMassSignedMeasures (∀ m, X m) ⊆ Set.univ :=
  Set.subset_univ _

/-! ### Remark 2(i)--(v) (`\label{Rem:remark}`, Equation (8) `\label{eq:char-relations}`) -/

/-- Remark 2(i): when each factor space `X m` is nonempty, the product space `∀ m, X m` is
compact if and only if every factor `X m` is compact. -/
theorem compactSpace_pi_iff_forall_compactSpace {ι : Type*} (X : ι → Type*)
    [∀ m, TopologicalSpace (X m)] [∀ m, Nonempty (X m)] :
    CompactSpace (∀ m, X m) ↔ ∀ m, CompactSpace (X m) := by
  constructor
  · intro _ m
    refine isCompact_univ_iff.mp ?_
    have hsurj : Function.Surjective (Function.eval m : (∀ j, X j) → X m) :=
      Function.surjective_eval m
    rw [← hsurj.range_eq, ← Set.image_univ]
    exact isCompact_univ.image (continuous_apply m)
  · intro _
    exact Pi.compactSpace

/-- Remark 2(i): if each `k m` is a bounded measurable $c_0$-kernel on `X m` for finite `ι`, then
`tensorProductKernel k` is a $c_0$-kernel on `∀ m, X m`. -/
theorem isC0Kernel_tensorProductKernel_of_bounded {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ m, TopologicalSpace (X m)] [∀ m, MeasurableSpace (X m)]
    {k : ∀ m, X m → X m → ℝ}
    (hc0 : ∀ m, IsC0Kernel (k m)) (hbdd : ∀ m, IsBoundedMeasurableKernel (k m)) :
    IsC0Kernel (tensorProductKernel k) :=
  isC0Kernel_tensorProductKernel hc0 fun m _ ↦ by
    obtain ⟨C, hC⟩ := (hbdd m).bounded
    exact ⟨C, fun y ↦ hC y _⟩

private lemma probabilityMeasure_sub_pi_eq_zero_iff {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ m, MeasurableSpace (X m)] (P : ProbabilityMeasure (∀ m, X m)) :
    (P : Measure (∀ m, X m)).toSignedMeasure -
      (Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)).toSignedMeasure = 0 ↔
    (P : Measure (∀ m, X m)) =
      Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m) := by
  let Q : Measure (∀ m, X m) :=
    Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)
  change (P : Measure (∀ m, X m)).toSignedMeasure - Q.toSignedMeasure = 0 ↔
    (P : Measure (∀ m, X m)) = Q
  rw [sub_eq_zero]
  constructor
  · intro h
    ext E hE
    have hE' : (P : Measure (∀ m, X m)).toSignedMeasure E = Q.toSignedMeasure E := by rw [h]
    rw [Measure.toSignedMeasure_apply_measurable hE, Measure.toSignedMeasure_apply_measurable hE,
      measureReal_def, measureReal_def] at hE'
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hE'
  · intro h
    ext E hE
    simp only [Measure.toSignedMeasure_apply_measurable hE, h]

/-- Remark 2(ii): for bounded measurable positive-semidefinite kernels `k m`,
`tensorProductKernel k` is $\mathcal{I}$-characteristic if and only if for every probability
measure `P` on `∀ m, X m`, the kernel quadratic form on $P - \bigotimes_m P_m$ (namely
$\mathrm{HSIC}_k(P)$) vanishes if and only if $P = \bigotimes_m P_m$ (joint independence). -/
theorem isICharacteristic_iff_kernelQuadForm_eq_zero_iff_eq_pi
    {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ m, MeasurableSpace (X m)]
    {k : ∀ m, X m → X m → ℝ} (hk : ∀ m, IsBoundedMeasurableKernel (k m)) :
    IsICharacteristic k ↔
      ∀ P : ProbabilityMeasure (∀ m, X m),
        (SignedMeasure.kernelQuadForm (tensorProductKernel k)
            ((P : Measure (∀ m, X m)).toSignedMeasure -
              (Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)).toSignedMeasure) =
          0 ↔
          (P : Measure (∀ m, X m)) =
            Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)) := by
  have hktens := isBoundedMeasurableKernel_tensorProductKernel hk
  rw [isICharacteristic_def, SignedMeasure.isFIspdKernel_def]
  constructor
  · intro hI P
    let F : SignedMeasure (∀ m, X m) :=
      (P : Measure (∀ m, X m)).toSignedMeasure -
        (Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)).toSignedMeasure
    rw [← probabilityMeasure_sub_pi_eq_zero_iff P]
    change SignedMeasure.kernelQuadForm (tensorProductKernel k) F = 0 ↔ F = 0
    constructor
    · intro hq0
      by_contra hne
      have hpos := hI F ⟨P, rfl⟩ hne
      linarith
    · intro hF0
      rw [hF0]
      exact SignedMeasure.kernelQuadForm_zero _
  · rintro hiff F ⟨P, rfl⟩ hne
    have hnonneg := hktens.kernelQuadForm_nonneg
      ((P : Measure (∀ m, X m)).toSignedMeasure -
        (Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)).toSignedMeasure)
    have hnot0 : SignedMeasure.kernelQuadForm (tensorProductKernel k)
        ((P : Measure (∀ m, X m)).toSignedMeasure -
          (Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)).toSignedMeasure) ≠
        0 := by
      intro hq0
      exact hne ((probabilityMeasure_sub_pi_eq_zero_iff P).mpr ((hiff P).mp hq0))
    exact lt_of_le_of_ne hnonneg (Ne.symm hnot0)

/-- Remark 2(iii): for bounded measurable positive-semidefinite kernels `k m` on nontrivial
measurable spaces with measurable singletons, `tensorProductKernel k` is
$\otimes_0$-characteristic if and only if each factor kernel `k m` is characteristic. -/
theorem isTensorZeroCharacteristic_iff_forall_isCharacteristic
    {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ m, MeasurableSpace (X m)]
    [∀ m, Nontrivial (X m)] [∀ m, MeasurableSingletonClass (X m)]
    {k : ∀ m, X m → X m → ℝ} (hk : ∀ m, IsBoundedMeasurableKernel (k m)) :
    IsTensorZeroCharacteristic k ↔ ∀ m, SignedMeasure.IsCharacteristicKernel (k m) := by
  classical
  rw [isTensorZeroCharacteristic_iff_kernelQuadForm_pos]
  constructor
  · intro htz m₀
    rw [SignedMeasure.isCharacteristicKernel_def]
    intro s₀ hs₀_mass hs₀_ne
    have hex_pair : ∀ m, ∃ p : X m × X m, p.1 ≠ p.2 := fun m ↦ by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne (X m)
      exact ⟨(x, y), hxy⟩
    choose p hp_ne using hex_pair
    let d : ∀ m, SignedMeasure (X m) := fun m ↦
      (Measure.dirac (p m).1).toSignedMeasure - (Measure.dirac (p m).2).toSignedMeasure
    have hd_mass : ∀ m, SignedMeasure.isZeroMass (d m) := fun m ↦ by
      rw [SignedMeasure.isZeroMass_iff, ← SignedMeasure.totalMass_def]
      dsimp [d]
      rw [SignedMeasure.totalMass_sub, SignedMeasure.totalMass_def, SignedMeasure.totalMass_def,
        Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
        Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
        measureReal_def, measureReal_def, Measure.dirac_apply_of_mem (Set.mem_univ _),
        Measure.dirac_apply_of_mem (Set.mem_univ _), sub_self]
    have hd_ne : ∀ m, d m ≠ 0 := fun m h0 ↦ by
      have hsing : MeasurableSet ({(p m).1} : Set (X m)) := measurableSet_singleton _
      have happ := congrArg (fun ν : SignedMeasure (X m) ↦ ν {(p m).1}) h0
      dsimp [d] at happ
      rw [sub_apply, zero_apply, Measure.toSignedMeasure_apply_measurable hsing,
        Measure.toSignedMeasure_apply_measurable hsing, measureReal_def, measureReal_def,
        Measure.dirac_apply_of_mem (Set.mem_singleton _),
        Measure.dirac_apply' (p m).2 hsing,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (hp_ne m).symm)] at happ
      norm_num at happ
    let s : ∀ m, SignedMeasure (X m) := fun m ↦ if h : m = m₀ then h ▸ s₀ else d m
    have hs_mass : ∀ m, SignedMeasure.isZeroMass (s m) := fun m ↦ by
      dsimp [s]
      split_ifs with h
      · subst h; exact hs₀_mass
      · exact hd_mass m
    have hs_ne : ∀ m, s m ≠ 0 := fun m ↦ by
      dsimp [s]
      split_ifs with h
      · subst h; exact hs₀_ne
      · exact hd_ne m
    have hprod_ne : signedMeasureProd s ≠ 0 :=
      mt signedMeasureProd_eq_zero_iff.mp (not_exists.mpr hs_ne)
    have hprod_pos := htz s hs_mass hprod_ne
    rw [kernelQuadForm_tensorProductKernel_signedMeasureProd hk s] at hprod_pos
    have hfac_nonneg : ∀ m, 0 ≤ SignedMeasure.kernelQuadForm (k m) (s m) :=
      fun m ↦ (hk m).kernelQuadForm_nonneg (s m)
    have hm₀_nonneg : 0 ≤ SignedMeasure.kernelQuadForm (k m₀) s₀ :=
      (hk m₀).kernelQuadForm_nonneg s₀
    refine lt_of_le_of_ne hm₀_nonneg fun heq0 ↦ ?_
    have hzero_prod : (∏ m, SignedMeasure.kernelQuadForm (k m) (s m)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
      dsimp [s]
      split_ifs with h_eq
      · exact heq0.symm
      · exact absurd rfl h_eq
    linarith
  · intro hchar s hs0 hne
    have hs_ne : ∀ m, s m ≠ 0 := not_exists.mp (mt signedMeasureProd_eq_zero_iff.mpr hne)
    rw [kernelQuadForm_tensorProductKernel_signedMeasureProd hk s]
    refine Finset.prod_pos fun m _ ↦ ?_
    exact ((SignedMeasure.isCharacteristicKernel_def (k m)).mp (hchar m))
      (s m) (hs0 m) (hs_ne m)

/-- Equation (8): $c_0$-universality implies the characteristic
property. -/
theorem isC0Universal_implies_isCharacteristic {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ m, MeasurableSpace (X m)] {k : ∀ m, X m → X m → ℝ}
    (h : SignedMeasure.IsC0UniversalKernel (tensorProductKernel k)) :
    SignedMeasure.IsCharacteristicKernel (tensorProductKernel k) :=
  h.isCharacteristicKernel

/-- Equation (8): the characteristic property implies the
$\otimes$-characteristic property. -/
theorem isCharacteristic_implies_isTensorCharacteristic {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ m, MeasurableSpace (X m)] {k : ∀ m, X m → X m → ℝ}
    (h : SignedMeasure.IsCharacteristicKernel (tensorProductKernel k)) :
    IsTensorCharacteristic k := by
  rw [SignedMeasure.isCharacteristicKernel_def] at h
  rw [isTensorCharacteristic_def, SignedMeasure.isFIspdKernel_def]
  exact fun F hF hne ↦ h F (zeroMassProd_subset_zeroMass X hF) hne

/-- Equation (8): for a nonempty finite index set, the
$\otimes$-characteristic property implies the $\otimes_0$-characteristic property. -/
theorem isTensorCharacteristic_implies_isTensorZeroCharacteristic {ι : Type*} [Fintype ι]
    [Nonempty ι] {X : ι → Type*} [∀ m, MeasurableSpace (X m)] {k : ∀ m, X m → X m → ℝ}
    (h : IsTensorCharacteristic k) :
    IsTensorZeroCharacteristic k :=
  h.mono (prodZeroMass_subset_zeroMassProd X)

/-- Equation (8): the characteristic property implies the
$\mathcal{I}$-characteristic property. -/
theorem isCharacteristic_implies_isICharacteristic {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ m, MeasurableSpace (X m)] {k : ∀ m, X m → X m → ℝ}
    (h : SignedMeasure.IsCharacteristicKernel (tensorProductKernel k)) :
    IsICharacteristic k := by
  rw [SignedMeasure.isCharacteristicKernel_def] at h
  rw [isICharacteristic_def, SignedMeasure.isFIspdKernel_def]
  exact fun F hF hne ↦ h F (jointMinusMarginals_subset_zeroMass X hF) hne

/-! ### Remark 2(vi) and Section 5.1: Counterexample & Repair -/

private lemma signedMeasure_eq_of_singleton_eq {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : SignedMeasure α) (h : ∀ x : α, μ {x} = ν {x}) :
    μ = ν := by
  set jμ := μ.toJordanDecomposition
  set jν := ν.toJordanDecomposition
  have hμ : jμ.posPart.toSignedMeasure - jμ.negPart.toSignedMeasure = μ :=
    μ.toSignedMeasure_toJordanDecomposition
  have hν : jν.posPart.toSignedMeasure - jν.negPart.toSignedMeasure = ν :=
    ν.toSignedMeasure_toJordanDecomposition
  have hmeas_eq : jμ.posPart + jν.negPart = jν.posPart + jμ.negPart := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    have hsing : MeasurableSet ({x} : Set α) := measurableSet_singleton x
    have hx := h x
    rw [← hμ, ← hν, sub_apply, sub_apply,
      Measure.toSignedMeasure_apply_measurable hsing,
      Measure.toSignedMeasure_apply_measurable hsing,
      Measure.toSignedMeasure_apply_measurable hsing,
      Measure.toSignedMeasure_apply_measurable hsing,
      measureReal_def, measureReal_def, measureReal_def, measureReal_def] at hx
    have h1 : (jμ.posPart + jν.negPart) {x} ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    have h2 : (jν.posPart + jμ.negPart) {x} ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    rw [← ENNReal.toReal_eq_toReal_iff' h1 h2, add_apply, add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    linarith
  ext E hE
  have hμE : μ E = jμ.posPart.real E - jμ.negPart.real E := by
    rw [← hμ, sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE]
  have hνE : ν E = jν.posPart.real E - jν.negPart.real E := by
    rw [← hν, sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE]
  have hsumE : (jμ.posPart + jν.negPart).real E = (jν.posPart + jμ.negPart).real E := by
    rw [hmeas_eq]
  rw [measureReal_def, measureReal_def, add_apply, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hsumE
  rw [hμE, hνE, measureReal_def, measureReal_def, measureReal_def, measureReal_def]
  linarith

/-- Counterexample to the unstated boundary case in Remark 2(vi) and Section 5.1: on `Fin 2 →
Fin 2`, the symmetric two-point distribution
$P = \frac{1}{2}\delta_{(0,0)} + \frac{1}{2}\delta_{(1,1)}$ yields
$F = P - P_1 \otimes P_2 = \left(\frac{1}{2}(\delta_0 - \delta_1)\right)^{\otimes 2} \neq 0$,
which belongs to both $[\bigotimes_{m=1}^2 \mathscr{M}_b(X_m)]^0$ and $\mathcal{I}$. -/
theorem not_zeroMassProd_inter_jointMinusMarginals_eq_singleton_zero :
    zeroMassProdSignedMeasures (fun _ : Fin 2 ↦ Fin 2) ∩
      jointMinusMarginalsClass (fun _ : Fin 2 ↦ Fin 2) ≠ {0} := by
  let x₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let x₁ : Fin 2 → Fin 2 := fun _ ↦ 1
  let P₀ : Measure (Fin 2 → Fin 2) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  have hP₀_univ : P₀ Set.univ = 1 := by
    simp only [P₀, add_apply, smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have : IsProbabilityMeasure P₀ := ⟨hP₀_univ⟩
  let P : ProbabilityMeasure (Fin 2 → Fin 2) := ⟨P₀, inferInstance⟩
  let μ₁ : Measure (Fin 2) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)
  have hμ₁_univ : μ₁ Set.univ = 1 := by
    simp only [μ₁, add_apply, smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have : IsProbabilityMeasure μ₁ := ⟨hμ₁_univ⟩
  have hmarg : ∀ m : Fin 2, P₀.map (Function.eval m) = μ₁ := by
    intro m
    ext A hA
    have hpreA : MeasurableSet ((Function.eval m : (Fin 2 → Fin 2) → Fin 2) ⁻¹' A) :=
      measurable_pi_apply m hA
    have hdirac (a : Fin 2) (z : Fin 2 → Fin 2) (hz : z m = a) :
        Measure.dirac z ((Function.eval m) ⁻¹' A) = Measure.dirac a A := by
      by_cases ha : a ∈ A
      · have hzA : z ∈ (Function.eval m) ⁻¹' A := by simpa [hz] using ha
        rw [Measure.dirac_apply_of_mem hzA, Measure.dirac_apply_of_mem ha]
      · have hzA : z ∉ (Function.eval m) ⁻¹' A := by simpa [hz] using ha
        rw [Measure.dirac_apply' z hpreA, Measure.dirac_apply' a hA,
          Set.indicator_of_notMem hzA, Set.indicator_of_notMem ha]
    rw [Measure.map_apply (measurable_pi_apply m) hA]
    simp only [P₀, μ₁, add_apply, smul_apply, smul_eq_mul, hdirac 0 x₀ rfl, hdirac 1 x₁ rfl]
  let F : SignedMeasure (Fin 2 → Fin 2) :=
    P₀.toSignedMeasure - (Measure.pi fun m : Fin 2 ↦ P₀.map (Function.eval m)).toSignedMeasure
  have hF_joint : F ∈ jointMinusMarginalsClass (fun _ : Fin 2 ↦ Fin 2) := ⟨P, rfl⟩
  let s₀ : SignedMeasure (Fin 2) :=
    (1 / 2 : ℝ) • ((Measure.dirac (0 : Fin 2)).toSignedMeasure -
      (Measure.dirac (1 : Fin 2)).toSignedMeasure)
  let s : Fin 2 → SignedMeasure (Fin 2) := fun _ ↦ s₀
  have hdir_self (a : Fin 2) : Measure.dirac a {a} = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_singleton a)
  have hdir_ne (a b : Fin 2) (hab : a ≠ b) : Measure.dirac a {b} = 0 := by
    rw [Measure.dirac_apply' a (measurableSet_singleton b),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hab)]
  have hs₀_0 : s₀ {(0 : Fin 2)} = 1 / 2 := by
    have h0 := measurableSet_singleton (0 : Fin 2)
    dsimp [s₀]; rw [smul_apply, sub_apply, Measure.toSignedMeasure_apply_measurable h0,
      Measure.toSignedMeasure_apply_measurable h0, measureReal_def, measureReal_def,
      hdir_self, hdir_ne 1 0 (by decide)]; norm_num
  have hs₀_1 : s₀ {(1 : Fin 2)} = -(1 / 2) := by
    have h1 := measurableSet_singleton (1 : Fin 2)
    dsimp [s₀]; rw [smul_apply, sub_apply, Measure.toSignedMeasure_apply_measurable h1,
      Measure.toSignedMeasure_apply_measurable h1, measureReal_def, measureReal_def,
      hdir_ne 0 1 (by decide), hdir_self]; norm_num
  have hμ₁_0 : μ₁.real {(0 : Fin 2)} = 1 / 2 := by
    rw [measureReal_def]
    simp only [μ₁, add_apply, smul_apply, smul_eq_mul, hdir_self, hdir_ne 1 0 (by decide),
      mul_one, mul_zero, add_zero, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hμ₁_1 : μ₁.real {(1 : Fin 2)} = 1 / 2 := by
    rw [measureReal_def]
    simp only [μ₁, add_apply, smul_apply, smul_eq_mul, hdir_ne 0 1 (by decide), hdir_self,
      mul_zero, mul_one, zero_add, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hprod_eval : ∀ y : Fin 2 → Fin 2, signedMeasureProd s {y} = s₀ {y 0} * s₀ {y 1} := by
    intro y
    have hy_rect : ({y} : Set (Fin 2 → Fin 2)) = Set.univ.pi fun m ↦ {y m} := by
      ext z; simp [funext_iff]
    rw [hy_rect, signedMeasureProd_univ_pi s (fun m ↦ measurableSet_singleton (y m)),
      Fin.prod_univ_two]
  have hF_eq_prod : F = signedMeasureProd s := by
    refine signedMeasure_eq_of_singleton_eq F (signedMeasureProd s) fun y ↦ ?_
    have hy_rect : ({y} : Set (Fin 2 → Fin 2)) = Set.univ.pi fun m ↦ {y m} := by
      ext z; simp [funext_iff]
    have hy_sing : MeasurableSet ({y} : Set (Fin 2 → Fin 2)) := measurableSet_singleton y
    have hpi_y : (Measure.pi fun _ : Fin 2 ↦ μ₁).real {y} = μ₁.real {y 0} * μ₁.real {y 1} := by
      rw [hy_rect, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
      simp_rw [← measureReal_def]
    rw [hprod_eval y]
    dsimp [F]
    simp_rw [hmarg]
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hy_sing,
      Measure.toSignedMeasure_apply_measurable hy_sing, hpi_y]
    have hx01 : x₁ ∉ ({x₀} : Set (Fin 2 → Fin 2)) := fun h ↦ by
      have := congrFun (Set.mem_singleton_iff.mp h) 0; simp [x₀, x₁] at this
    have hx10 : x₀ ∉ ({x₁} : Set (Fin 2 → Fin 2)) := fun h ↦ by
      have := congrFun (Set.mem_singleton_iff.mp h) 0; simp [x₀, x₁] at this
    have hP₀_offdiag (hne0 : x₀ ∉ ({y} : Set (Fin 2 → Fin 2)))
        (hne1 : x₁ ∉ ({y} : Set (Fin 2 → Fin 2))) : P₀.real {y} = 0 := by
      rw [measureReal_def]
      simp only [P₀, add_apply, smul_apply, Measure.dirac_apply' _ hy_sing,
        Set.indicator_of_notMem hne0, Set.indicator_of_notMem hne1,
        smul_eq_mul, mul_zero, add_zero, ENNReal.toReal_zero]
    match h0 : y 0, h1 : y 1 with
    | 0, 0 =>
      have hy_eq : y = x₀ := by funext i; fin_cases i <;> assumption
      rw [hy_eq, hμ₁_0, hs₀_0, measureReal_def]
      simp only [P₀, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton x₀),
        Measure.dirac_apply' x₁ (hy_eq ▸ hy_sing), Set.indicator_of_notMem hx01,
        smul_eq_mul, mul_one]
      norm_num
    | 0, 1 =>
      have hy_ne0 : x₀ ∉ ({y} : Set (Fin 2 → Fin 2)) := fun h ↦ by
        have := congrFun (Set.mem_singleton_iff.mp h) 1; simp [x₀, h1] at this
      have hy_ne1 : x₁ ∉ ({y} : Set (Fin 2 → Fin 2)) := fun h ↦ by
        have := congrFun (Set.mem_singleton_iff.mp h) 0; simp [x₁, h0] at this
      rw [hP₀_offdiag hy_ne0 hy_ne1, hμ₁_0, hμ₁_1, hs₀_0, hs₀_1]; norm_num
    | 1, 0 =>
      have hy_ne0 : x₀ ∉ ({y} : Set (Fin 2 → Fin 2)) := fun h ↦ by
        have := congrFun (Set.mem_singleton_iff.mp h) 0; simp [x₀, h0] at this
      have hy_ne1 : x₁ ∉ ({y} : Set (Fin 2 → Fin 2)) := fun h ↦ by
        have := congrFun (Set.mem_singleton_iff.mp h) 1; simp [x₁, h1] at this
      rw [hP₀_offdiag hy_ne0 hy_ne1, hμ₁_0, hμ₁_1, hs₀_0, hs₀_1]; norm_num
    | 1, 1 =>
      have hy_eq : y = x₁ := by funext i; fin_cases i <;> assumption
      rw [hy_eq, hμ₁_1, hs₀_1, measureReal_def]
      simp only [P₀, add_apply, smul_apply, Measure.dirac_apply' x₀ (hy_eq ▸ hy_sing),
        Set.indicator_of_notMem hx10, Measure.dirac_apply_of_mem (Set.mem_singleton x₁),
        smul_eq_mul, mul_one]
      norm_num
  have hF_prod : F ∈ zeroMassProdSignedMeasures (fun _ : Fin 2 ↦ Fin 2) :=
    ⟨⟨s, hF_eq_prod⟩, jointMinusMarginals_subset_zeroMass _ hF_joint⟩
  have hF_ne : F ≠ 0 := by
    intro h0
    have happ := congrArg (fun ν : SignedMeasure (Fin 2 → Fin 2) ↦ ν {x₀}) h0
    rw [hF_eq_prod, zero_apply, hprod_eval x₀] at happ
    dsimp [s, x₀] at happ
    rw [hs₀_0] at happ
    norm_num at happ
  intro hinter
  have hmem : F ∈ ({0} : Set (SignedMeasure (Fin 2 → Fin 2))) := hinter ▸ ⟨hF_prod, hF_joint⟩
  exact hF_ne hmem

/-- Sharp repaired version of Remark 2(vi) and Section 5.1:
if $F = \bigotimes_{m \in \iota} s_m \in [\bigotimes_{m \in \iota} \mathscr{M}_b(X_m)]^0
\cap \mathcal{I}$ and at most one factor $s_m$ has zero total mass, then $F = 0$.
(Whereas Section 5.1 assumes second-countable Borel spaces so the Borel $\sigma$-algebra of the
product coincides with the product $\sigma$-algebra, the conclusion holds directly for any
measurable spaces equipped with the product $\sigma$-algebra.) -/
theorem zeroMassProd_inter_jointMinusMarginals_atMostOneZeroFactor
    {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ m, MeasurableSpace (X m)]
    {s : ∀ m, SignedMeasure (X m)} {F : SignedMeasure (∀ m, X m)}
    (hF_prod : F = signedMeasureProd s)
    (hF_zeroMass : SignedMeasure.isZeroMass F)
    (hF_joint : F ∈ jointMinusMarginalsClass X)
    (h_subsing : {m : ι | SignedMeasure.isZeroMass (s m)}.Subsingleton) :
    F = 0 := by
  classical
  by_cases hzero_fac : ∃ m, s m = 0
  · rw [hF_prod, signedMeasureProd_eq_zero_iff]
    exact hzero_fac
  · push Not at hzero_fac
    have hprod_mass0 : (∏ m, (s m).totalMass) = 0 := by
      rw [← totalMass_signedMeasureProd, ← hF_prod, SignedMeasure.totalMass_def,
        ← SignedMeasure.isZeroMass_iff]
      exact hF_zeroMass
    obtain ⟨m₀, _, hm₀_mass⟩ := Finset.prod_eq_zero_iff.mp hprod_mass0
    have hm₀_zm : SignedMeasure.isZeroMass (s m₀) := by
      rw [SignedMeasure.isZeroMass_iff, ← SignedMeasure.totalMass_def]
      exact hm₀_mass
    have hother_ne : ∀ n ∈ Finset.univ.erase m₀, (s n).totalMass ≠ 0 := by
      intro n hn hmass0
      have hn_ne : n ≠ m₀ := (Finset.mem_erase.mp hn).1
      have hn_zm : SignedMeasure.isZeroMass (s n) := by
        rw [SignedMeasure.isZeroMass_iff, ← SignedMeasure.totalMass_def]
        exact hmass0
      exact hn_ne (h_subsing hn_zm hm₀_zm)
    have hC_ne : (∏ n ∈ Finset.univ.erase m₀, (s n).totalMass) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hother_ne
    obtain ⟨P, hF_eq⟩ := hF_joint
    have hsm₀_zero : s m₀ = 0 := by
      ext A hA
      rw [zero_apply]
      let B : ∀ m, Set (X m) := Function.update (fun _ ↦ Set.univ) m₀ A
      have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦ by
        dsimp [B]
        by_cases h : m = m₀
        · subst h; simp [hA]
        · simp [h]
      let E : Set (∀ m, X m) := Set.univ.pi B
      have hE_meas : MeasurableSet E := MeasurableSet.univ_pi hB_meas
      have hE_preimage : E = (Function.eval m₀) ⁻¹' A := by
        ext y
        simp only [E, B, Set.mem_univ_pi, Set.mem_preimage]
        constructor
        · intro hy
          simpa using hy m₀
        · intro hy m
          by_cases h : m = m₀
          · subst h; simpa using hy
          · simp [h]
      have hFE_prod : F E = s m₀ A * ∏ n ∈ Finset.univ.erase m₀, (s n).totalMass := by
        rw [hF_prod, signedMeasureProd_univ_pi s hB_meas,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
        have hm₀_term : s m₀ (B m₀) = s m₀ A := by simp [B]
        rw [hm₀_term]
        congr 1
        refine Finset.prod_congr rfl fun n hn ↦ ?_
        have hn_ne : n ≠ m₀ := (Finset.mem_erase.mp hn).1
        have hBn : B n = Set.univ := by simp [B, hn_ne]
        rw [hBn, ← SignedMeasure.totalMass_def]
      have hFE_joint : F E = 0 := by
        rw [hF_eq, sub_apply, Measure.toSignedMeasure_apply_measurable hE_meas,
          Measure.toSignedMeasure_apply_measurable hE_meas, measureReal_def, measureReal_def]
        have hP_eval : (P : Measure (∀ m, X m)) E =
            ((P : Measure (∀ m, X m)).map (Function.eval m₀)) A := by
          rw [hE_preimage, Measure.map_apply (measurable_pi_apply m₀) hA]
        have hpi_eval :
            (Measure.pi fun m ↦ (P : Measure (∀ m, X m)).map (Function.eval m)) E =
              ((P : Measure (∀ m, X m)).map (Function.eval m₀)) A := by
          dsimp [E]
          rw [Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
          have hm₀_b : ((P : Measure (∀ m, X m)).map (Function.eval m₀)) (B m₀) =
              ((P : Measure (∀ m, X m)).map (Function.eval m₀)) A := by simp [B]
          have hrest_one :
              (∏ n ∈ Finset.univ.erase m₀,
                ((P : Measure (∀ m, X m)).map (Function.eval n)) (B n)) = 1 := by
            refine Finset.prod_eq_one fun n hn ↦ ?_
            have hn_ne : n ≠ m₀ := (Finset.mem_erase.mp hn).1
            have hBn : B n = Set.univ := by simp [B, hn_ne]
            have : IsProbabilityMeasure ((P : Measure (∀ m, X m)).map (Function.eval n)) :=
              (Measure.isProbabilityMeasure_map_iff
                (measurable_pi_apply n).aemeasurable).mpr inferInstance
            rw [hBn, measure_univ]
          rw [hm₀_b, hrest_one, mul_one]
        rw [hP_eval, hpi_eval, sub_self]
      have hmul0 : s m₀ A * ∏ n ∈ Finset.univ.erase m₀, (s n).totalMass = 0 :=
        hFE_prod.symm.trans hFE_joint
      exact (mul_eq_zero.mp hmul0).resolve_right hC_ne
    exact absurd hsm₀_zero (hzero_fac m₀)

end Papers.arxiv_1708_08157
