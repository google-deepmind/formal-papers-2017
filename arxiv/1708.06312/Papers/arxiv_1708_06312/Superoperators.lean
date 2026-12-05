module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Anticoli, Carla Piazza, Leonardo
   Taglialegne, Paolo Zuliani, "Verifying Quantum Programs: From Quipper to QPMC",
   arXiv:1708.06312, https://arxiv.org/abs/1708.06312. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Normalize
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap

/-!
# Quantum Superoperators and Pure-State Density Bridges

Formalization of the superoperator framework from Section 2 (`main.tex:201-252`, `322-338`) of
Anticoli, Piazza, Taglialegne, and Zuliani, *Verifying Quantum Programs: From Quipper to QPMC*
(`arXiv:1708.06312`).

Superoperators over a finite-dimensional Hilbert space `ℂ^ι` are modeled directly on Mathlib's
canonical `CompletelyPositiveMap` (`Matrix ι ι ℂ →CP Matrix ι ι ℂ`) using the L2-operator C⋆-algebra
and matrix Loewner order instances, together with `Cslib.Quantum.IsDensityMatrix`,
`Cslib.Quantum.pureState`, and `Cslib.Quantum.densityConj`.

## Main definitions

* `Papers.arxiv_1708_06312.Superoperator`: completely positive linear maps on `Matrix ι ι ℂ`.
* `Papers.arxiv_1708_06312.Superoperator.le` / `equiv`: the QPMC trace preorder `≲` and
  equivalence `≂` (`main.tex:336`).
* `Papers.arxiv_1708_06312.Superoperator.IsTraceNonIncreasing`: trace-nonincreasing
  superoperators `S^I(H)` (`main.tex:325-334`).
* `Papers.arxiv_1708_06312.Superoperator.IsTracePreserving`: trace-preserving superoperators
  (`main.tex:235`).
* `Papers.arxiv_1708_06312.Superoperator.ofKraus` / `ofUnitary`: conjugation superoperators
  `ρ ↦ V * ρ * Vᴴ` and `SO(U)` (`main.tex:240-241`).

## Main results

* `Papers.arxiv_1708_06312.pureState_eq_iff_exists_phase`: exact characterization of pure-state
  density-matrix equality up to a unit-modulus global phase.
* `Papers.arxiv_1708_06312.ofUnitary_pureState_eq_iff_exists_phase`: sharp phase-aware form of
  unitary pure-state correspondence.
* `Papers.arxiv_1708_06312.not_ofUnitary_pureState_literal_iff`: counterexample showing that
  `SO(U)(|τ⟩⟨τ|) = |ψ⟩⟨ψ|` does not imply `U |τ⟩ = |ψ⟩` without accounting for global phase.
-/

public section

namespace Papers.arxiv_1708_06312

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

section SuperoperatorDef

open scoped Matrix.Norms.L2Operator MatrixOrder CStarAlgebra

/-- A **quantum superoperator** over the finite-dimensional Hilbert space `ℂ^ι`: a completely
positive complex-linear map on `Matrix ι ι ℂ` (`main.tex:228-238`, `322-327`). -/
structure Superoperator (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The underlying Mathlib completely positive map `Matrix ι ι ℂ →CP Matrix ι ι ℂ`. -/
  toCP : Matrix ι ι ℂ →CP Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance instFunLikeSuperoperator :
    FunLike (Superoperator ι) (Matrix ι ι ℂ) (Matrix ι ι ℂ) where
  coe E := E.toCP
  coe_injective E F h := by
    cases E
    cases F
    congr 1
    exact DFunLike.coe_injective h

instance instLinearMapClassSuperoperator :
    LinearMapClass (Superoperator ι) ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) where
  map_add E := map_add E.toCP
  map_smulₛₗ E := map_smulₛₗ E.toCP

/-- Extensionality for superoperators on matrix inputs. -/
@[ext]
theorem Superoperator.ext {E F : Superoperator ι} (h : ∀ ρ, E ρ = F ρ) : E = F :=
  DFunLike.ext E F h

/-- Evaluating a superoperator agrees with evaluating its underlying CP map. -/
@[simp]
theorem Superoperator.coe_toCP (E : Superoperator ι) (ρ : Matrix ι ι ℂ) :
    E.toCP ρ = E ρ :=
  rfl

/-- Every superoperator sends positive semidefinite matrices to positive semidefinite matrices. -/
theorem Superoperator.map_posSemidef (E : Superoperator ι) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (E ρ).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp ((E.toCP.isNPositive 1).map_nonneg one_pos hρ.nonneg)

/-- Every superoperator preserves conjugate transpose (`main.tex:233`). -/
theorem Superoperator.map_conjTranspose (E : Superoperator ι) (ρ : Matrix ι ι ℂ) :
    E ρᴴ = (E ρ)ᴴ :=
  (E.toCP.isNPositive 1).map_star one_pos ρ

/-- Every superoperator preserves Hermitian matrices (`main.tex:233`). -/
theorem Superoperator.map_isHermitian (E : Superoperator ι) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) : (E ρ).IsHermitian := by
  rw [Matrix.IsHermitian, ← E.map_conjTranspose, hρ]

/-- Applying a superoperator to a positive semidefinite matrix yields a nonnegative real trace. -/
theorem Superoperator.trace_re_nonneg (E : Superoperator ι) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : 0 ≤ (E ρ).trace.re :=
  (Complex.nonneg_iff.mp (E.map_posSemidef hρ).trace_nonneg).1

/-- Applying a superoperator to a positive semidefinite matrix yields a trace with zero
imaginary part. -/
theorem Superoperator.trace_im_eq_zero (E : Superoperator ι) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (E ρ).trace.im = 0 :=
  (Complex.nonneg_iff.mp (E.map_posSemidef hρ).trace_nonneg).2.symm

/-- The zero superoperator `0_H`. -/
noncomputable def Superoperator.zero : Superoperator ι :=
  ⟨CompletelyPositiveMap.ofIsNPositive 0 (fun n => TauCeti.IsNPositive.zero n)⟩

/-- The identity superoperator `I_H`. -/
noncomputable def Superoperator.id : Superoperator ι :=
  ⟨CompletelyPositiveMap.ofIsNPositive LinearMap.id (fun n => TauCeti.IsNPositive.id n)⟩

/-- Pointwise sum of two superoperators. -/
noncomputable def Superoperator.add (E F : Superoperator ι) : Superoperator ι :=
  ⟨CompletelyPositiveMap.ofIsNPositive (E.toCP.toLinearMap + F.toCP.toLinearMap)
    (fun n => (E.toCP.isNPositive n).add (F.toCP.isNPositive n))⟩

/-- Composition of superoperators `(E ∘ F)(ρ) = E(F(ρ))`. -/
noncomputable def Superoperator.comp (E F : Superoperator ι) : Superoperator ι :=
  ⟨CompletelyPositiveMap.ofIsNPositive (E.toCP.toLinearMap.comp F.toCP.toLinearMap)
    (fun n => (E.toCP.isNPositive n).comp (F.toCP.isNPositive n))⟩

@[simp]
theorem Superoperator.zero_apply (ρ : Matrix ι ι ℂ) :
    (Superoperator.zero : Superoperator ι) ρ = 0 := by
  change (CompletelyPositiveMap.ofIsNPositive (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) _) ρ = 0
  simp

@[simp]
theorem Superoperator.id_apply (ρ : Matrix ι ι ℂ) :
    (Superoperator.id : Superoperator ι) ρ = ρ := by
  change (CompletelyPositiveMap.ofIsNPositive (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) _)
    ρ = ρ
  simp

@[simp]
theorem Superoperator.add_apply (E F : Superoperator ι) (ρ : Matrix ι ι ℂ) :
    (E.add F) ρ = E ρ + F ρ := by
  change (CompletelyPositiveMap.ofIsNPositive (E.toCP.toLinearMap + F.toCP.toLinearMap) _) ρ = _
  simp

@[simp]
theorem Superoperator.comp_apply (E F : Superoperator ι) (ρ : Matrix ι ι ℂ) :
    (E.comp F) ρ = E (F ρ) := by
  change (CompletelyPositiveMap.ofIsNPositive
    (E.toCP.toLinearMap.comp F.toCP.toLinearMap) _) ρ = _
  simp

@[simp]
theorem Superoperator.comp_id (E : Superoperator ι) : E.comp Superoperator.id = E := by
  ext ρ
  simp

@[simp]
theorem Superoperator.id_comp (E : Superoperator ι) : Superoperator.id.comp E = E := by
  ext ρ
  simp

theorem Superoperator.comp_assoc (E F G : Superoperator ι) :
    (E.comp F).comp G = E.comp (F.comp G) := by
  ext ρ
  simp

noncomputable instance instZeroSuperoperator : Zero (Superoperator ι) :=
  ⟨Superoperator.zero⟩

noncomputable instance instAddSuperoperator : Add (Superoperator ι) :=
  ⟨Superoperator.add⟩

@[simp]
theorem Superoperator.zero_val_apply (ρ : Matrix ι ι ℂ) : (0 : Superoperator ι) ρ = 0 :=
  Superoperator.zero_apply ρ

@[simp]
theorem Superoperator.add_val_apply (E F : Superoperator ι) (ρ : Matrix ι ι ℂ) :
    (E + F) ρ = E ρ + F ρ :=
  Superoperator.add_apply E F ρ

noncomputable instance instAddCommMonoidSuperoperator : AddCommMonoid (Superoperator ι) where
  zero := 0
  add := (· + ·)
  nsmul := nsmulRec
  zero_add E := Superoperator.ext fun ρ => by simp
  add_zero E := Superoperator.ext fun ρ => by simp
  add_assoc E F G := Superoperator.ext fun ρ => by simp [add_assoc]
  add_comm E F := Superoperator.ext fun ρ => by simp [add_comm]

/-- Evaluating a finite sum of superoperators equals the sum of their values. -/
theorem Superoperator.sum_apply {α : Type*} (s : Finset α) (f : α → Superoperator ι)
    (ρ : Matrix ι ι ℂ) : (∑ a ∈ s, f a) ρ = ∑ a ∈ s, f a ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Conjugation superoperator `ρ ↦ V * ρ * Vᴴ` associated to a single Kraus operator `V`
(`main.tex:240-249`). -/
noncomputable def Superoperator.ofKraus (V : Matrix ι ι ℂ) : Superoperator ι :=
  ⟨CompletelyPositiveMap.ofIsNPositive (Cslib.Quantum.densityConj V) fun n =>
    TauCeti.isNPositive_iff.mpr fun M hM => by
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢
      intro x
      have hEq :
          ∑ i, ∑ j, star (x i) * (M.map ⇑(Cslib.Quantum.densityConj V) i j) * x j =
            ∑ i, ∑ j, star (Vᴴ * x i) * M i j * (Vᴴ * x j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change star (x i) * (Cslib.Quantum.densityConj V (M i j)) * x j =
          star (Vᴴ * x i) * M i j * (Vᴴ * x j)
        rw [Cslib.Quantum.densityConj_apply, star_mul]
        simp only [star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hEq]
      exact hM (fun i => Vᴴ * x i)⟩

@[simp]
theorem Superoperator.ofKraus_apply (V : Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    Superoperator.ofKraus V ρ = V * ρ * Vᴴ := by
  change (CompletelyPositiveMap.ofIsNPositive (Cslib.Quantum.densityConj V) _) ρ = _
  rw [CompletelyPositiveMap.coe_ofIsNPositive, Cslib.Quantum.densityConj_apply]

/-- Conjugation by `1` is the identity superoperator. -/
@[simp]
theorem Superoperator.ofKraus_one :
    Superoperator.ofKraus (1 : Matrix ι ι ℂ) = Superoperator.id := by
  ext ρ
  simp

/-- Composition of Kraus conjugation superoperators corresponds to matrix multiplication. -/
theorem Superoperator.ofKraus_mul (U V : Matrix ι ι ℂ) :
    Superoperator.ofKraus (U * V) = (Superoperator.ofKraus U).comp (Superoperator.ofKraus V) := by
  ext ρ
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The unitary evolution superoperator `SO(U)(ρ) = U * ρ * Uᴴ` (`main.tex:240-241`). -/
noncomputable def Superoperator.ofUnitary (U : Matrix.unitaryGroup ι ℂ) : Superoperator ι :=
  Superoperator.ofKraus (U : Matrix ι ι ℂ)

@[simp]
theorem Superoperator.ofUnitary_apply (U : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    Superoperator.ofUnitary U ρ = (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ :=
  Superoperator.ofKraus_apply (U : Matrix ι ι ℂ) ρ

/-- Unitary superoperators compose multiplicatively: `SO(U * V) = SO(U) ∘ SO(V)`. -/
theorem Superoperator.ofUnitary_mul (U V : Matrix.unitaryGroup ι ℂ) :
    Superoperator.ofUnitary (U * V) =
      (Superoperator.ofUnitary U).comp (Superoperator.ofUnitary V) :=
  Superoperator.ofKraus_mul (U : Matrix ι ι ℂ) (V : Matrix ι ι ℂ)

@[simp]
theorem Superoperator.ofUnitary_one :
    Superoperator.ofUnitary (1 : Matrix.unitaryGroup ι ℂ) = Superoperator.id :=
  Superoperator.ofKraus_one

end SuperoperatorDef

section SuperoperatorOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The QPMC superoperator trace preorder `E ≲ F` (`main.tex:336`): for every density matrix `ρ`,
`tr(E(ρ)) ≤ tr(F(ρ))`. -/
def Superoperator.le (E F : Superoperator ι) : Prop :=
  ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → (E ρ).trace.re ≤ (F ρ).trace.re

/-- The QPMC superoperator trace equivalence `E ≂ F` (`main.tex:364`): `E ≲ F` and `F ≲ E`. -/
def Superoperator.equiv (E F : Superoperator ι) : Prop :=
  E.le F ∧ F.le E

/-- A superoperator `E` is **trace-nonincreasing** (`E ∈ S^I(H)`, `main.tex:325-334`) if
`tr(E(ρ)) ≤ 1` for every density matrix `ρ`. -/
def Superoperator.IsTraceNonIncreasing (E : Superoperator ι) : Prop :=
  ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → (E ρ).trace.re ≤ 1

/-- A superoperator `E` is **trace-preserving** (`main.tex:235`, `347`) if
`tr(E(ρ)) = tr(ρ)` for every matrix `ρ`. -/
def Superoperator.IsTracePreserving (E : Superoperator ι) : Prop :=
  ∀ ρ : Matrix ι ι ℂ, (E ρ).trace = ρ.trace

theorem Superoperator.le_iff {E F : Superoperator ι} :
    E.le F ↔ ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → (E ρ).trace.re ≤ (F ρ).trace.re :=
  Iff.rfl

theorem Superoperator.equiv_iff {E F : Superoperator ι} :
    E.equiv F ↔ E.le F ∧ F.le E :=
  Iff.rfl

theorem Superoperator.isTraceNonIncreasing_iff {E : Superoperator ι} :
    E.IsTraceNonIncreasing ↔ ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → (E ρ).trace.re ≤ 1 :=
  Iff.rfl

theorem Superoperator.isTracePreserving_iff {E : Superoperator ι} :
    E.IsTracePreserving ↔ ∀ ρ : Matrix ι ι ℂ, (E ρ).trace = ρ.trace :=
  Iff.rfl

theorem Superoperator.IsTracePreserving.trace_eq {E : Superoperator ι}
    (hE : E.IsTracePreserving) (ρ : Matrix ι ι ℂ) : (E ρ).trace = ρ.trace :=
  hE ρ

theorem Superoperator.IsTraceNonIncreasing.trace_re_le_one {E : Superoperator ι}
    (hE : E.IsTraceNonIncreasing) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (E ρ).trace.re ≤ 1 :=
  hE ρ hρ

theorem Superoperator.le_refl (E : Superoperator ι) : E.le E :=
  fun _ _ => _root_.le_refl _

theorem Superoperator.le_trans {E F G : Superoperator ι} (hEF : E.le F) (hFG : F.le G) :
    E.le G :=
  fun ρ hρ => _root_.le_trans (hEF ρ hρ) (hFG ρ hρ)

/-- `E ∈ S^I(H)` iff `E ≲ I_H` (`main.tex:328`). -/
theorem Superoperator.isTraceNonIncreasing_iff_le_id (E : Superoperator ι) :
    E.IsTraceNonIncreasing ↔ E.le Superoperator.id := by
  constructor
  · intro h ρ hρ
    simpa [hρ.trace_eq_one] using h ρ hρ
  · intro h ρ hρ
    simpa [hρ.trace_eq_one] using h ρ hρ

/-- For `E ∈ S^I(H)` and any density matrix `ρ`, `tr(E(ρ)) ∈ [0, 1]` (`main.tex:331-334`). -/
theorem Superoperator.trace_re_mem_Icc_of_isTraceNonIncreasing {E : Superoperator ι}
    (hE : E.IsTraceNonIncreasing) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (E ρ).trace.re ∈ Set.Icc 0 1 :=
  ⟨E.trace_re_nonneg hρ.posSemidef, hE ρ hρ⟩

/-- Trace-nonincreasing superoperators do not increase the real trace of any positive semidefinite
matrix. -/
theorem Superoperator.IsTraceNonIncreasing.trace_re_le {E : Superoperator ι}
    (hE : E.IsTraceNonIncreasing) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (E ρ).trace.re ≤ ρ.trace.re := by
  by_cases h0 : ρ.trace.re = 0
  · have hzero : ρ = 0 := hρ.trace_eq_zero_iff.mp <|
      Complex.ext h0 (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm
    simp [hzero]
  · have hpos : 0 < ρ.trace.re :=
      lt_of_le_of_ne (Complex.nonneg_iff.mp hρ.trace_nonneg).1 (Ne.symm h0)
    have hnorm : IsDensityMatrix (normalizeDensity ρ) :=
      isDensityMatrix_normalizeDensity hρ hpos
    have hscale : ρ.trace.re • normalizeDensity ρ = ρ :=
      trace_smul_normalizeDensity hρ
    have hEscale : E ρ = ρ.trace.re • E (normalizeDensity ρ) := by
      conv_lhs => rw [← hscale]
      exact LinearMapClass.map_smul_of_tower E ρ.trace.re (normalizeDensity ρ)
    calc
      (E ρ).trace.re = ρ.trace.re * (E (normalizeDensity ρ)).trace.re := by
        simp [hEscale, Matrix.trace_smul]
      _ ≤ ρ.trace.re * 1 := mul_le_mul_of_nonneg_left (hE _ hnorm) hpos.le
      _ = ρ.trace.re := mul_one _

/-- Every trace-preserving superoperator is trace-nonincreasing. -/
theorem Superoperator.IsTracePreserving.isTraceNonIncreasing {E : Superoperator ι}
    (hE : E.IsTracePreserving) : E.IsTraceNonIncreasing := by
  intro ρ hρ
  rw [hE ρ, hρ.trace_eq_one]
  simp

/-- Every trace-preserving superoperator maps density matrices to density matrices. -/
theorem Superoperator.IsTracePreserving.map_isDensityMatrix {E : Superoperator ι}
    (hE : E.IsTracePreserving) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (E ρ) :=
  ⟨E.map_posSemidef hρ.posSemidef, by rw [hE ρ, hρ.trace_eq_one]⟩

/-- The zero superoperator is trace-nonincreasing. -/
theorem Superoperator.isTraceNonIncreasing_zero :
    (0 : Superoperator ι).IsTraceNonIncreasing := by
  intro _ _
  simp

/-- The identity superoperator is trace-preserving. -/
theorem Superoperator.isTracePreserving_id :
    (Superoperator.id : Superoperator ι).IsTracePreserving := by
  intro ρ
  simp

/-- Composition of trace-preserving superoperators is trace-preserving. -/
theorem Superoperator.IsTracePreserving.comp {E F : Superoperator ι}
    (hE : E.IsTracePreserving) (hF : F.IsTracePreserving) : (E.comp F).IsTracePreserving :=
  fun ρ => by simp [hE (F ρ), hF ρ]

/-- Composition of trace-nonincreasing superoperators is trace-nonincreasing. -/
theorem Superoperator.IsTraceNonIncreasing.comp {E F : Superoperator ι}
    (hE : E.IsTraceNonIncreasing) (hF : F.IsTraceNonIncreasing) :
    (E.comp F).IsTraceNonIncreasing := by
  intro ρ hρ
  rw [Superoperator.comp_apply]
  calc
    (E (F ρ)).trace.re ≤ (F ρ).trace.re := hE.trace_re_le (F.map_posSemidef hρ.posSemidef)
    _ ≤ 1 := hF ρ hρ

/-- Unitary evolution `SO(U)` is trace-preserving (`main.tex:240-241`). -/
theorem Superoperator.isTracePreserving_ofUnitary (U : Matrix.unitaryGroup ι ℂ) :
    (Superoperator.ofUnitary U).IsTracePreserving := by
  intro ρ
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  simp [Superoperator.ofUnitary_apply, Matrix.trace_mul_cycle, hU]

/-- Unitary evolution `SO(U)` is trace-nonincreasing. -/
theorem Superoperator.isTraceNonIncreasing_ofUnitary (U : Matrix.unitaryGroup ι ℂ) :
    (Superoperator.ofUnitary U).IsTraceNonIncreasing :=
  (Superoperator.isTracePreserving_ofUnitary U).isTraceNonIncreasing

/-- A Kraus conjugation `ρ ↦ V * ρ * Vᴴ` is trace-nonincreasing whenever `1 - Vᴴ * V` is positive
semidefinite. -/
theorem Superoperator.isTraceNonIncreasing_ofKraus {V : Matrix ι ι ℂ}
    (hV : (1 - Vᴴ * V).PosSemidef) : (Superoperator.ofKraus V).IsTraceNonIncreasing := by
  intro ρ hρ
  have hnonneg : 0 ≤ (((1 - Vᴴ * V) * ρ).trace).re :=
    (Complex.nonneg_iff.mp (hV.trace_mul_nonneg hρ.posSemidef)).1
  have hcyc : ((Vᴴ * V) * ρ).trace = (V * ρ * Vᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Vᴴ, Matrix.mul_assoc]
  have hdiff : ((1 - Vᴴ * V) * ρ).trace = 1 - (V * ρ * Vᴴ).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.trace_eq_one, hcyc]
  rw [hdiff, Complex.sub_re, Complex.one_re] at hnonneg
  simpa [Superoperator.ofKraus_apply] using sub_nonneg.mp hnonneg

/-- A finite Kraus family `{M_a}` with `∑ a, M_aᴴ * M_a = 1` induces a trace-preserving sum of
conjugation superoperators (`main.tex:244-245`). -/
theorem Superoperator.isTracePreserving_sum_ofKraus {α : Type*} (s : Finset α)
    (M : α → Matrix ι ι ℂ) (hM : ∑ a ∈ s, (M a)ᴴ * M a = 1) :
    (∑ a ∈ s, Superoperator.ofKraus (M a)).IsTracePreserving := by
  intro ρ
  rw [Superoperator.sum_apply, Matrix.trace_sum]
  calc
    ∑ a ∈ s, (Superoperator.ofKraus (M a) ρ).trace
      = ∑ a ∈ s, ((M a)ᴴ * M a * ρ).trace := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Superoperator.ofKraus_apply, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ a ∈ s, (M a)ᴴ * M a) * ρ).trace := by
          rw [← Matrix.trace_sum, ← Finset.sum_mul]
    _ = ρ.trace := by rw [hM, Matrix.one_mul]

end SuperoperatorOrder

section PureStateBridge

variable {ι : Type*}

/-- Two state vectors determine the same rank-one density matrix `|φ⟩⟨φ| = |ψ⟩⟨ψ|` if and only if
they differ by a unit-modulus global phase `c ∈ ℂ` with `‖c‖ = 1`. -/
theorem pureState_eq_iff_exists_phase (φ ψ : EuclideanSpace ℂ ι) :
    pureState φ = pureState ψ ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  constructor
  · intro h
    by_cases hψ : ψ = 0
    · subst hψ
      have hφ : φ = 0 := by
        ext j
        have hj : φ.ofLp j * star (φ.ofLp j) = 0 := by
          simpa [pureState_apply] using congrFun (congrFun h j) j
        have hsq : ‖φ.ofLp j‖ ^ 2 = 0 := by
          have hnsq : (Complex.normSq (φ.ofLp j) : ℂ) = 0 := by
            simpa [Complex.star_def, Complex.mul_conj] using hj
          have hr : Complex.normSq (φ.ofLp j) = 0 := by exact_mod_cast hnsq
          simpa [Complex.normSq_eq_norm_sq] using hr
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      exact ⟨1, norm_one, by rw [hφ, smul_zero]⟩
    · have hex : ∃ j : ι, ψ.ofLp j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hψ (by ext j; exact hall j)
      obtain ⟨j, hj⟩ := hex
      have hdiag : φ.ofLp j * star (φ.ofLp j) = ψ.ofLp j * star (ψ.ofLp j) := by
        simpa [pureState_apply] using congrFun (congrFun h j) j
      have hnorm_eq : ‖φ.ofLp j‖ = ‖ψ.ofLp j‖ := by
        have hnsq : Complex.normSq (φ.ofLp j) = Complex.normSq (ψ.ofLp j) := by
          have h1 : (Complex.normSq (φ.ofLp j) : ℂ) = (Complex.normSq (ψ.ofLp j) : ℂ) := by
            simpa [Complex.star_def, Complex.mul_conj] using hdiag
          exact_mod_cast h1
        have hsq : ‖φ.ofLp j‖ ^ 2 = ‖ψ.ofLp j‖ ^ 2 := by
          simpa [Complex.normSq_eq_norm_sq] using hnsq
        nlinarith [norm_nonneg (φ.ofLp j), norm_nonneg (ψ.ofLp j)]
      have hφj : φ.ofLp j ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm_eq
        exact hj (norm_eq_zero.mp hnorm_eq.symm)
      refine ⟨star (ψ.ofLp j) / star (φ.ofLp j), ?_, ?_⟩
      · rw [norm_div, norm_star, norm_star, hnorm_eq, div_self (norm_ne_zero_iff.mpr hj)]
      · ext i
        have hij : φ.ofLp i * star (φ.ofLp j) = ψ.ofLp i * star (ψ.ofLp j) := by
          simpa [pureState_apply] using congrFun (congrFun h i) j
        have hstar : star (φ.ofLp j) ≠ 0 := star_ne_zero.mpr hφj
        calc
          φ.ofLp i = (φ.ofLp i * star (φ.ofLp j)) / star (φ.ofLp j) :=
            (mul_div_cancel_right₀ _ hstar).symm
          _ = (ψ.ofLp i * star (ψ.ofLp j)) / star (φ.ofLp j) := by rw [hij]
          _ = (star (ψ.ofLp j) / star (φ.ofLp j)) * ψ.ofLp i := by ring
          _ = ((star (ψ.ofLp j) / star (φ.ofLp j)) • ψ).ofLp i := rfl
  · rintro ⟨c, hc, rfl⟩
    exact pureState_smul_of_norm_eq_one c hc ψ

variable [Fintype ι] [DecidableEq ι]

/-- Applying a Kraus superoperator `ρ ↦ V * ρ * Vᴴ` to a pure state `|ψ⟩⟨ψ|` produces
`|V ψ⟩⟨V ψ|`. -/
theorem Superoperator.ofKraus_pureState (V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Superoperator.ofKraus V (pureState ψ) = pureState (V.toEuclideanLin ψ) := by
  rw [Superoperator.ofKraus_apply, ← Cslib.Quantum.densityConj_apply,
    Cslib.Quantum.densityConj_pureState]

/-- Applying the unitary superoperator `SO(U)` to a pure state `|τ⟩⟨τ|` produces `|U τ⟩⟨U τ|`. -/
theorem Superoperator.ofUnitary_pureState (U : Matrix.unitaryGroup ι ℂ)
    (τ : EuclideanSpace ℂ ι) :
    Superoperator.ofUnitary U (pureState τ) =
      pureState ((U : Matrix ι ι ℂ).toEuclideanLin τ) :=
  Superoperator.ofKraus_pureState (U : Matrix ι ι ℂ) τ

/-- Sharp phase-aware unitary pure-state correspondence: `SO(U)(|τ⟩⟨τ|) = |ψ⟩⟨ψ|` if and only if
`U |τ⟩` and `|ψ⟩` coincide up to a unit-modulus global phase. -/
theorem ofUnitary_pureState_eq_iff_exists_phase (U : Matrix.unitaryGroup ι ℂ)
    (τ ψ : EuclideanSpace ℂ ι) :
    Superoperator.ofUnitary U (pureState τ) = pureState ψ ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ (U : Matrix ι ι ℂ).toEuclideanLin τ = c • ψ := by
  rw [Superoperator.ofUnitary_pureState, pureState_eq_iff_exists_phase]

/-- Counterexample to the literal reverse implication of Lemma `QMCQC`(1) (`main.tex:559`):
with `U = I` on one qubit (`Fin 1 → Bool`), `|τ⟩ = |0⟩` and `|ψ⟩ = -|0⟩` are unit vectors
satisfying `SO(U)(|τ⟩⟨τ|) = |ψ⟩⟨ψ|` while `U |τ⟩ ≠ |ψ⟩`. -/
theorem not_ofUnitary_pureState_literal_iff :
    ¬ (∀ (U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ)
        (τ ψ : EuclideanSpace ℂ (Fin 1 → Bool)),
        ‖τ‖ = 1 → ‖ψ‖ = 1 →
        ((U : Matrix _ _ ℂ).toEuclideanLin τ = ψ ↔
          Superoperator.ofUnitary U (pureState τ) = pureState ψ)) := by
  intro h
  let x₀ : Fin 1 → Bool := fun _ => false
  let τ : EuclideanSpace ℂ (Fin 1 → Bool) := ket x₀
  let ψ : EuclideanSpace ℂ (Fin 1 → Bool) := -ket x₀
  have hτ : ‖τ‖ = 1 := norm_ket x₀
  have hψ : ‖ψ‖ = 1 := by simp [ψ, norm_ket]
  have hSO : Superoperator.ofUnitary (1 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) (pureState τ) =
      pureState ψ := by
    simp [Superoperator.ofUnitary_one, τ, ψ]
  have heq := (h 1 τ ψ hτ hψ).mpr hSO
  have hval : τ.ofLp x₀ = ψ.ofLp x₀ := by
    have h1 : (((1 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) : Matrix _ _ ℂ).toEuclideanLin τ) =
        τ := by
      ext y
      simp [Matrix.toEuclideanLin]
    rw [h1] at heq
    exact congrFun (congrArg WithLp.ofLp heq) x₀
  have h10 : (1 : ℂ) = -1 := by
    simpa [τ, ψ, ket_apply] using hval
  norm_num at h10

/-- The trace of `V |ψ⟩⟨ψ| Vᴴ` is the squared norm `‖V ψ‖²`. -/
theorem trace_ofKraus_pureState (V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (Superoperator.ofKraus V (pureState ψ)).trace = ((‖V.toEuclideanLin ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Superoperator.ofKraus_pureState, trace_pureState]

/-- Normalizing a nonzero projected pure state `V |ψ⟩⟨ψ| Vᴴ` yields the pure density matrix of the
unit vector `‖V ψ‖⁻¹ • (V ψ)` (`main.tex:247`). -/
theorem normalizeDensity_ofKraus_pureState (V : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (hpos : 0 < (Superoperator.ofKraus V (pureState ψ)).trace.re) :
    normalizeDensity (Superoperator.ofKraus V (pureState ψ)) =
      pureState ((‖V.toEuclideanLin ψ‖⁻¹ : ℝ) • V.toEuclideanLin ψ) ∧
      ‖(‖V.toEuclideanLin ψ‖⁻¹ : ℝ) • V.toEuclideanLin ψ‖ = 1 := by
  have htr : (Superoperator.ofKraus V (pureState ψ)).trace.re = ‖V.toEuclideanLin ψ‖ ^ 2 := by
    rw [trace_ofKraus_pureState, Complex.ofReal_re]
  have hnorm_pos : 0 < ‖V.toEuclideanLin ψ‖ := by
    rw [htr] at hpos
    exact lt_of_le_of_ne (norm_nonneg _) fun h0 => by
      rw [← h0, zero_pow two_ne_zero] at hpos
      exact lt_irrefl 0 hpos
  constructor
  · rw [normalizeDensity_apply, htr, Superoperator.ofKraus_pureState, pureState_real_smul, inv_pow]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']

end PureStateBridge

end Papers.arxiv_1708_06312
