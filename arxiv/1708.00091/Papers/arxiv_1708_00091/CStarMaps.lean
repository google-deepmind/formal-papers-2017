module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Arthur J. Parzygnat, "Discrete probabilistic and algebraic
dynamics: a stochastic commutative Gelfand-Naimark Theorem", arXiv:1708.00091
(v2), https://arxiv.org/abs/1708.00091. Original paper copyright (c) 2017 Arthur
J. Parzygnat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.OperatorSpace.Choi
public import Papers.arxiv_1708_00091.FiniteProb
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder
public import TauCeti.LinearAlgebra.Matrix.Trace.Duality

import PaperLib.Analysis.OperatorSpace.CompletelyPositive

/-!
# Categories of $C^*$-Algebras, Positive and Completely Positive Maps

Formalization of Sections 2.3–2.6 of Arthur J. Parzygnat, *"Discrete probabilistic and algebraic
dynamics: a stochastic commutative Gelfand-Naimark Theorem"*, `arXiv:1708.00091v2`
(`states_arXiv_v2.tex`, lines 1317–2102). Section 2.7 quantum
examples live in `Papers.arxiv_1708_00091.QuantumExamples`.

## Main declarations

* **Categories & examples**: `CAlg`, `cCAlg`, `fdcCAlg`, `fdCAlg`, `starAlgHom_norm_apply_le`,
  `starAlgHom_continuous`, `evalStarAlgHom`, `unique_funCAlg_struct`, `funCAlg`, `funFdcCAlg`,
  `matrixCAlg`, `matrixFdCAlg`, `clmCAlg`.
* **States & density matrices**: `stateEquivUnitalPosFunctional`, `traceFunctional`,
  `erratumDensityMatrix`, `erratumDensityMatrix_isHermitian`, `erratumDensityMatrix_trace`,
  `not_nonneg_traceFunctional_erratumDensityMatrix`,
  `traceFunctional_erratumDensityMatrix_notMem_stateSpace`, `DensityMatrix`,
  `densityMatrixPosSemidefEquiv`, `densityMatrixEquivState`, `densityMatrixEquivState_symm_unique`.
* **Positive/CP maps & categories**: `UnitalPosMap`, `UnitalCPHom`, `starAlgHomToUnitalCPHom`,
  `positiveLinearMapToComplexCP`, `stateToUnitalCPHom`, `positiveLinearMapToCommCP`,
  `UnitalPosMap.toUnitalCPHom`, `unitalPosEquivUnitalCP`, `transposeUnitalPosMap`,
  `not_exists_unitalCPHom_transpose`, `CPCAlg`, `cCAlgPos`, `fdcCAlgPos`, `CPfdCAlg`,
  `cCAlgToCAlg`, `fdcCAlgToCCAlg`, `fdCAlgToCAlg`, `fdcCAlgToFdCAlg`, `cCAlgPosToCPCAlg`,
  `fdcCAlgPosToCCAlgPos`, `cpFdCAlgToCPCAlg`, `fdcCAlgPosToCPfdCAlg`, `CAlgToCPCAlg`,
  `cCAlgToCCAlgPos`, `fdcCAlgToFdcCAlgPos`, `fdCAlgToCPfdCAlg`.
* **Functors & full faithfulness**: `funBasis`, `stochToUnitalCP`, `stochToUnitalCP_funBasis`,
  `finSetStochToFdcCAlgPos`, `funToStarAlgHom`, `finSetFunToFdcCAlg`,
  `finSetFunToFdcCAlg_comp_inclusion`, `finSetStochToFdcCAlgPos_reflects_iso_nonempty`,
  `finSetStochToFdcCAlgPos_card_eq_of_iso`, `finSetFunToFdcCAlg_reflects_iso_nonempty`,
  `finSetFunToFdcCAlg_card_eq_of_iso`.

## Source correspondence

* Definition 2.34, Definition 2.35, Definition 2.42,
  Definition 2.45: `CStarAlgebra`, `CommCStarAlgebra`, `StarAlgHom`,
  `starAlgHom_norm_apply_le`, `starAlgHom_continuous`.
* Example 2.48, Example 2.50, Notation 2.52: `evalStarAlgHom`,
  `unique_funCAlg_struct`, `funCAlg`, `funFdcCAlg`, `matrixCAlg`, `matrixFdCAlg`, `CAlg`,
  `cCAlg`, `fdcCAlg`, `fdCAlg`.
* Definition 2.53, Theorem 2.54: `TauCeti.stateSpace`,
  `stateEquivUnitalPosFunctional`, `erratumDensityMatrix`, `DensityMatrix`,
  `densityMatrixEquivState` (with $0 \le \rho$ positivity repair documented in `README.md`).
* Definition 2.63, Theorem 2.65, Notation 2.66,
  Notation 2.67: `UnitalPosMap`, `UnitalCPHom`, `positiveLinearMapToComplexCP`,
  `stateToUnitalCPHom`, `positiveLinearMapToCommCP`, `UnitalPosMap.toUnitalCPHom`,
  `unitalPosEquivUnitalCP`, `transposeUnitalPosMap`, `not_exists_unitalCPHom_transpose`,
  `CPCAlg`, `cCAlgPos`, `fdcCAlgPos`, `CPfdCAlg`, and inclusion functors.
* Equation (2.71), Theorem 2.72, Theorem 2.78,
  Definition 2.80, Theorem 2.81: `funBasis`, `stochToUnitalCP`,
  `stochToUnitalCP_funBasis`, `finSetStochToFdcCAlgPos`, `funToStarAlgHom`, `finSetFunToFdcCAlg`,
  `finSetFunToFdcCAlg_comp_inclusion`, `Functor.Full`/`Faithful`, and iso reflection.

-/

@[expose] public section

open CategoryTheory
open scoped BigOperators ComplexOrder CStarAlgebra Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_1708_00091

universe u

section CStarCategories

/-- Objects of $\mathbf{C\text{*-}Alg}$ (Notation 2.52). -/
structure CAlg : Type (u + 1) where
  /-- Bundle a unital $C^*$-algebra into `CAlg`. -/ of ::
  /-- Underlying carrier type. -/ carrier : Type u
  /-- `CStarAlgebra` instance. -/ [cstarAlgebra : CStarAlgebra carrier]
  /-- `PartialOrder` instance. -/ [partialOrder : PartialOrder carrier]
  /-- `StarOrderedRing` compatibility. -/ [starOrderedRing : StarOrderedRing carrier]
namespace CAlg
instance : CoeSort CAlg.{u} (Type u) := ⟨carrier⟩
instance (A : CAlg.{u}) : CStarAlgebra A := A.cstarAlgebra
instance (A : CAlg.{u}) : PartialOrder A := A.partialOrder
instance (A : CAlg.{u}) : StarOrderedRing A := A.starOrderedRing
@[simp] lemma coe_of (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    (of A : Type u) = A := rfl
/-- Morphisms in `CAlg` are unital $*$-homomorphisms. -/
abbrev Hom (A B : CAlg.{u}) : Type u := A →⋆ₐ[ℂ] B
instance instCategory : Category CAlg.{u} where
  Hom := Hom; id A := StarAlgHom.id ℂ A; comp f g := g.comp f
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
instance {A B : CAlg.{u}} : CoeFun (A ⟶ B) (fun _ ↦ A → B) := ⟨DFunLike.coe (F := Hom A B)⟩
@[ext] lemma hom_ext {A B : CAlg.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  StarAlgHom.ext h
@[simp] lemma id_apply (A : CAlg.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a := rfl
@[simp] lemma comp_apply {A B C : CAlg.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := rfl
end CAlg

/-- Objects of $\mathbf{cC\text{*-}Alg}$ (Notation 2.52). -/
structure cCAlg : Type (u + 1) where
  /-- Bundle a commutative $C^*$-algebra into `cCAlg`. -/ of ::
  /-- Underlying carrier type. -/ carrier : Type u
  /-- `CommCStarAlgebra` instance. -/ [commCStarAlgebra : CommCStarAlgebra carrier]
  /-- `PartialOrder` instance. -/ [partialOrder : PartialOrder carrier]
  /-- `StarOrderedRing` compatibility. -/ [starOrderedRing : StarOrderedRing carrier]
namespace cCAlg
instance : CoeSort cCAlg.{u} (Type u) := ⟨carrier⟩
instance (A : cCAlg.{u}) : CommCStarAlgebra A := A.commCStarAlgebra
instance (A : cCAlg.{u}) : PartialOrder A := A.partialOrder
instance (A : cCAlg.{u}) : StarOrderedRing A := A.starOrderedRing
@[simp] lemma coe_of (A : Type u) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    (of A : Type u) = A := rfl
/-- Morphisms in `cCAlg` are unital $*$-homomorphisms. -/
abbrev Hom (A B : cCAlg.{u}) : Type u := A →⋆ₐ[ℂ] B
instance instCategory : Category cCAlg.{u} where
  Hom := Hom; id A := StarAlgHom.id ℂ A; comp f g := g.comp f
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
instance {A B : cCAlg.{u}} : CoeFun (A ⟶ B) (fun _ ↦ A → B) := ⟨DFunLike.coe (F := Hom A B)⟩
@[ext] lemma hom_ext {A B : cCAlg.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  StarAlgHom.ext h
@[simp] lemma id_apply (A : cCAlg.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a := rfl
@[simp] lemma comp_apply {A B C : cCAlg.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := rfl
end cCAlg

/-- Objects of $\mathbf{fdcC\text{*-}Alg}$ (Notation 2.52). -/
structure fdcCAlg : Type (u + 1) where
  /-- Bundle a finite-dimensional commutative $C^*$-algebra into `fdcCAlg`. -/ of ::
  /-- Underlying carrier type. -/ carrier : Type u
  /-- `CommCStarAlgebra` instance. -/ [commCStarAlgebra : CommCStarAlgebra carrier]
  /-- `PartialOrder` instance. -/ [partialOrder : PartialOrder carrier]
  /-- `StarOrderedRing` compatibility. -/ [starOrderedRing : StarOrderedRing carrier]
  /-- Finite dimensionality over $\mathbb{C}$. -/ [finiteDimensional : FiniteDimensional ℂ carrier]
namespace fdcCAlg
instance : CoeSort fdcCAlg.{u} (Type u) := ⟨carrier⟩
instance (A : fdcCAlg.{u}) : CommCStarAlgebra A := A.commCStarAlgebra
instance (A : fdcCAlg.{u}) : PartialOrder A := A.partialOrder
instance (A : fdcCAlg.{u}) : StarOrderedRing A := A.starOrderedRing
instance (A : fdcCAlg.{u}) : FiniteDimensional ℂ A := A.finiteDimensional
@[simp] lemma coe_of (A : Type u) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] : (of A : Type u) = A := rfl
/-- Morphisms in `fdcCAlg` are unital $*$-homomorphisms. -/
abbrev Hom (A B : fdcCAlg.{u}) : Type u := A →⋆ₐ[ℂ] B
instance instCategory : Category fdcCAlg.{u} where
  Hom := Hom; id A := StarAlgHom.id ℂ A; comp f g := g.comp f
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
instance {A B : fdcCAlg.{u}} : CoeFun (A ⟶ B) (fun _ ↦ A → B) := ⟨DFunLike.coe (F := Hom A B)⟩
@[ext] lemma hom_ext {A B : fdcCAlg.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  StarAlgHom.ext h
@[simp] lemma id_apply (A : fdcCAlg.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a := rfl
@[simp] lemma comp_apply {A B C : fdcCAlg.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := rfl
end fdcCAlg

/-- Objects of $\mathbf{fdC\text{*-}Alg}$ (Section 5.1). -/
structure fdCAlg : Type (u + 1) where
  /-- Bundle a finite-dimensional $C^*$-algebra into `fdCAlg`. -/ of ::
  /-- Underlying carrier type. -/ carrier : Type u
  /-- `CStarAlgebra` instance. -/ [cstarAlgebra : CStarAlgebra carrier]
  /-- `PartialOrder` instance. -/ [partialOrder : PartialOrder carrier]
  /-- `StarOrderedRing` compatibility. -/ [starOrderedRing : StarOrderedRing carrier]
  /-- Finite dimensionality over $\mathbb{C}$. -/ [finiteDimensional : FiniteDimensional ℂ carrier]
namespace fdCAlg
instance : CoeSort fdCAlg.{u} (Type u) := ⟨carrier⟩
instance (A : fdCAlg.{u}) : CStarAlgebra A := A.cstarAlgebra
instance (A : fdCAlg.{u}) : PartialOrder A := A.partialOrder
instance (A : fdCAlg.{u}) : StarOrderedRing A := A.starOrderedRing
instance (A : fdCAlg.{u}) : FiniteDimensional ℂ A := A.finiteDimensional
@[simp] lemma coe_of (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] : (of A : Type u) = A := rfl
/-- Morphisms in `fdCAlg` are unital $*$-homomorphisms. -/
abbrev Hom (A B : fdCAlg.{u}) : Type u := A →⋆ₐ[ℂ] B
instance instCategory : Category fdCAlg.{u} where
  Hom := Hom; id A := StarAlgHom.id ℂ A; comp f g := g.comp f
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
instance {A B : fdCAlg.{u}} : CoeFun (A ⟶ B) (fun _ ↦ A → B) := ⟨DFunLike.coe (F := Hom A B)⟩
@[ext] lemma hom_ext {A B : fdCAlg.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  StarAlgHom.ext h
@[simp] lemma id_apply (A : fdCAlg.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a := rfl
@[simp] lemma comp_apply {A B C : fdCAlg.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := rfl
end fdCAlg

/-- Unital $*$-homomorphisms between complex $C^*$-algebras are contractive
(Definition 2.45). -/
theorem starAlgHom_norm_apply_le {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (a : A) : ‖f a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le f a
/-- Unital $*$-homomorphisms between complex $C^*$-algebras are continuous
(Definition 2.45). -/
theorem starAlgHom_continuous {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) : Continuous f := map_continuous f

end CStarCategories

section ConcreteExamples

/-- Pointwise evaluation at $x \in X$ on $\mathbb{C}^X$ (Example 2.48). -/
def evalStarAlgHom {X : Type*} (x : X) : (X → ℂ) →⋆ₐ[ℂ] ℂ := Pi.evalStarAlgHom ℂ (fun _ ↦ ℂ) x
@[simp] lemma evalStarAlgHom_apply {X : Type*} (x : X) (φ : X → ℂ) :
    evalStarAlgHom x φ = φ x := rfl

/-- Uniqueness of the algebra/star structure making every `evalStarAlgHom x` a $*$-homomorphism
(Example 2.48). -/
theorem unique_funCAlg_struct {X : Type*}
    (mul' : (X → ℂ) → (X → ℂ) → (X → ℂ)) (star' : (X → ℂ) → (X → ℂ)) (one' : X → ℂ)
    (hmul : ∀ x f g, mul' f g x = f x * g x) (hstar : ∀ x f, star' f x = star (f x))
    (hone : ∀ x, one' x = 1) : mul' = (· * ·) ∧ star' = star ∧ one' = 1 :=
  ⟨funext fun f ↦ funext fun g ↦ funext fun x ↦ hmul x f g,
    funext fun f ↦ funext fun x ↦ hstar x f, funext fun x ↦ hone x⟩

/-- $\mathbb{C}^X$ in `cCAlg` (Example 2.48). -/
noncomputable def funCAlg (X : Type u) [Fintype X] : cCAlg.{u} := cCAlg.of (X → ℂ)
/-- $\mathbb{C}^X$ in `fdcCAlg` (Example 2.48). -/
noncomputable def funFdcCAlg (X : Type u) [Fintype X] : fdcCAlg.{u} := fdcCAlg.of (X → ℂ)

/-- Finite dimensionality of $M_n(\mathbb{C})$. -/
scoped instance instFiniteDimensionalCStarMatrix (n : Type*) [Finite n] :
    FiniteDimensional ℂ (CStarMatrix n n ℂ) := by
  have := Fintype.ofFinite n; classical
  exact (CStarMatrix.ofMatrixStarAlgEquiv (n := n) (A := ℂ)).toAlgEquiv.toLinearEquiv
    |>.finiteDimensional

/-- $M_n(\mathbb{C})$ in `CAlg` (Example 2.50). -/
noncomputable def matrixCAlg (n : Type u) [Fintype n] [DecidableEq n] : CAlg.{u} :=
  CAlg.of (CStarMatrix n n ℂ)
/-- $M_n(\mathbb{C})$ in `fdCAlg` (Example 2.50). -/
noncomputable def matrixFdCAlg (n : Type u) [Fintype n] [DecidableEq n] : fdCAlg.{u} :=
  fdCAlg.of (CStarMatrix n n ℂ)
/-- $\mathcal{B}(\mathcal{H})$ in `CAlg`. -/
noncomputable def clmCAlg (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : CAlg.{u} := CAlg.of (H →L[ℂ] H)

end ConcreteExamples

section StatesAndDensityMatrices

/-- Equivalence between `TauCeti.stateSpace A` and unital positive functionals
(Definition 2.53). -/
noncomputable def stateEquivUnitalPosFunctional (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : TauCeti.stateSpace A ≃ { ω : A →ₚ[ℂ] ℂ // ω 1 = 1 } where
  toFun ω := ⟨TauCeti.stateToPositiveLinearMap ω.1 ω.2, TauCeti.map_one_of_mem_stateSpace ω.2⟩
  invFun ω := ⟨ω.1.toWeakDual,
    TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun _ ha ↦ ω.1.map_nonneg ha, ω.2⟩⟩
  left_inv _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  right_inv _ := Subtype.ext (PositiveLinearMap.ext fun _ ↦ rfl)
@[simp] lemma stateEquivUnitalPosFunctional_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : TauCeti.stateSpace A) (a : A) :
    (stateEquivUnitalPosFunctional A ω).1 a = ω.1 a := rfl
@[simp] lemma stateEquivUnitalPosFunctional_symm_apply {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ω : { ω : A →ₚ[ℂ] ℂ // ω 1 = 1 }) (a : A) :
    ((stateEquivUnitalPosFunctional A).symm ω).1 a = ω.1 a := rfl

/-- The trace functional $A \mapsto \mathrm{tr}(\rho A)$ on `CStarMatrix n n ℂ`. -/
noncomputable def traceFunctional {n : Type*} [Fintype n]
    (ρ : Matrix n n ℂ) : WeakDual ℂ (CStarMatrix n n ℂ) :=
  StrongDual.toWeakDual (LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (ρ * CStarMatrix.ofMatrix.symm A).trace
      map_add' := fun A B ↦ by
        change (ρ * (CStarMatrix.ofMatrix.symm A + CStarMatrix.ofMatrix.symm B)).trace = _
        rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c A ↦ by
        change (ρ * (c • CStarMatrix.ofMatrix.symm A)).trace = _
        rw [Matrix.mul_smul, Matrix.trace_smul]; rfl })
@[simp] lemma traceFunctional_apply {n : Type*} [Fintype n]
    (ρ : Matrix n n ℂ) (A : CStarMatrix n n ℂ) :
    traceFunctional ρ A = (ρ * CStarMatrix.ofMatrix.symm A).trace := rfl

/-- Counterexample matrix $\mathrm{diag}(2, -1)$ witnessing the omitted $0 \le \rho$ hypothesis in
Theorem 2.54. -/
def erratumDensityMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then (2 : ℂ) else -1) else 0
lemma erratumDensityMatrix_apply (i j : Fin 2) :
    erratumDensityMatrix i j = if i = j then (if i = 0 then (2 : ℂ) else -1) else 0 := rfl
/-- `erratumDensityMatrix` is Hermitian: $\rho^* = \rho$. -/
theorem erratumDensityMatrix_isHermitian : erratumDensityMatrix.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [erratumDensityMatrix_apply]
/-- `erratumDensityMatrix` has trace equal to $1$. -/
theorem erratumDensityMatrix_trace : erratumDensityMatrix.trace = 1 := by
  simp [Matrix.trace, Fin.sum_univ_two, erratumDensityMatrix_apply]; norm_num
/-- `traceFunctional erratumDensityMatrix` fails positivity on $E_{11}$
(Theorem 2.54). -/
theorem not_nonneg_traceFunctional_erratumDensityMatrix :
    ∃ A : CStarMatrix (Fin 2) (Fin 2) ℂ, 0 ≤ A ∧ ¬ 0 ≤ traceFunctional erratumDensityMatrix A := by
  refine ⟨CStarMatrix.stdBasis 1 1, CStarMatrix.stdBasis_diag_nonneg 1, fun hnonneg ↦ ?_⟩
  have hval : traceFunctional erratumDensityMatrix (CStarMatrix.stdBasis 1 1) = -1 := by
    rw [traceFunctional_apply, CStarMatrix.stdBasis_def, Equiv.symm_apply_apply,
      Matrix.trace_mul_single]; simp [erratumDensityMatrix_apply]
  rw [hval, Complex.nonneg_iff] at hnonneg; norm_num at hnonneg
/-- `traceFunctional erratumDensityMatrix` is not a state on $M_2(\mathbb{C})$
(Theorem 2.54). -/
theorem traceFunctional_erratumDensityMatrix_notMem_stateSpace :
    traceFunctional erratumDensityMatrix ∉ TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  fun hmem ↦ let ⟨_, hA, hnot⟩ := not_nonneg_traceFunctional_erratumDensityMatrix
    hnot (TauCeti.map_nonneg_of_mem_stateSpace hmem hA)

/-- A density matrix on $\mathbb{C}^n$: $0 \le \rho$ with $\mathrm{tr}(\rho) = 1$
(repaired Theorem 2.54). -/
abbrev DensityMatrix (n : Type*) [Fintype n] : Type _ :=
  { ρ : CStarMatrix n n ℂ // 0 ≤ ρ ∧ (CStarMatrix.ofMatrix.symm ρ).trace = 1 }

/-- Equivalence between `DensityMatrix n` and `Matrix.PosSemidef` matrices of trace $1$. -/
def densityMatrixPosSemidefEquiv (n : Type*) [Fintype n] :
    { ρ : Matrix n n ℂ // ρ.PosSemidef ∧ ρ.trace = 1 } ≃ DensityMatrix n where
  toFun ρ := ⟨CStarMatrix.ofMatrix ρ.1, CStarMatrix.nonneg_iff_posSemidef.mpr ρ.2.1, ρ.2.2⟩
  invFun ρ := ⟨CStarMatrix.ofMatrix.symm ρ.1, CStarMatrix.nonneg_iff_posSemidef.mp ρ.2.1, ρ.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Repaired bijection between density matrices (`0 ≤ ρ`, `tr(ρ) = 1`) and states on
`CStarMatrix n n ℂ` (Theorem 2.54). -/
noncomputable def densityMatrixEquivState (n : Type*) [Fintype n] [DecidableEq n] :
    DensityMatrix n ≃ TauCeti.stateSpace (CStarMatrix n n ℂ) where
  toFun ρ := ⟨traceFunctional (CStarMatrix.ofMatrix.symm ρ.1),
    TauCeti.mem_stateSpace_iff_map_one.mpr
      ⟨fun A hA ↦ by
        obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ρ.2.1
        obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
        have htr : (CStarMatrix.ofMatrix.symm ρ.1 * CStarMatrix.ofMatrix.symm A).trace =
            ((CStarMatrix.ofMatrix.symm S * (CStarMatrix.ofMatrix.symm R)ᴴ)ᴴ *
              (CStarMatrix.ofMatrix.symm S * (CStarMatrix.ofMatrix.symm R)ᴴ)).trace := by
          rw [hR, hS, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul,
            CStarMatrix.ofMatrix_symm_star, CStarMatrix.ofMatrix_symm_star,
            Matrix.mul_assoc (CStarMatrix.ofMatrix.symm R)ᴴ, Matrix.trace_mul_comm,
            ← Matrix.mul_assoc]
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [traceFunctional_apply, htr]
        exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg,
        by
          have h1 : CStarMatrix.ofMatrix.symm (1 : CStarMatrix n n ℂ) = 1 := by
            ext i j; simp [CStarMatrix.one_apply, Matrix.one_apply]
          rw [traceFunctional_apply, h1, Matrix.mul_one]; exact ρ.2.2⟩⟩
  invFun ω := by
    let f : Matrix n n ℂ →ₗ[ℂ] ℂ :=
      (WeakDual.toStrongDual ω.1).toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap
    have huniq := LinearMap.existsUnique_trace_mul_eq f
    let ρ' := huniq.choose; have hρ' := huniq.choose_spec.1
    refine ⟨CStarMatrix.ofMatrix ρ', ?_, ?_⟩
    · rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
      let X : Matrix (Fin 1) n ℂ := Matrix.of fun _ i ↦ star (x i)
      have hM : 0 ≤ CStarMatrix.ofMatrix (Xᴴ * X) :=
        CStarMatrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self X)
      have hquad : ω.1 (CStarMatrix.ofMatrix (Xᴴ * X)) =
          ∑ i : n, ∑ j : n, star (x i) * CStarMatrix.ofMatrix ρ' i j * x j := by
        change f (Xᴴ * X) = _; rw [hρ' (Xᴴ * X)]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, X, star_star, Fin.sum_univ_one]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        change ρ' i j * (x j * star (x i)) = star (x i) * ρ' i j * x j; ring
      exact hquad ▸ TauCeti.map_nonneg_of_mem_stateSpace ω.2 hM
    · change ρ'.trace = 1
      rw [← Matrix.mul_one ρ', ← hρ' 1]; exact TauCeti.map_one_of_mem_stateSpace ω.2
  left_inv ρ := by
    apply Subtype.ext; apply CStarMatrix.ofMatrix.symm.injective
    let f : Matrix n n ℂ →ₗ[ℂ] ℂ :=
      (WeakDual.toStrongDual (traceFunctional (CStarMatrix.ofMatrix.symm ρ.1))).toLinearMap.comp
        CStarMatrix.ofMatrixₗ.toLinearMap
    exact ((LinearMap.existsUnique_trace_mul_eq f).choose_spec.2
      (CStarMatrix.ofMatrix.symm ρ.1) (fun _ ↦ rfl)).symm
  right_inv ω := by
    apply Subtype.ext; refine DFunLike.ext _ _ fun A ↦ ?_
    let f : Matrix n n ℂ →ₗ[ℂ] ℂ :=
      (WeakDual.toStrongDual ω.1).toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap
    exact ((LinearMap.existsUnique_trace_mul_eq f).choose_spec.1 (CStarMatrix.ofMatrix.symm A)).symm

@[simp] lemma densityMatrixEquivState_apply_eval {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityMatrix n) (A : CStarMatrix n n ℂ) :
    (densityMatrixEquivState n ρ).1 A =
      (CStarMatrix.ofMatrix.symm ρ.1 * CStarMatrix.ofMatrix.symm A).trace := rfl
/-- Uniqueness of the density matrix representing a state on `CStarMatrix n n ℂ`
(Theorem 2.54). -/
theorem densityMatrixEquivState_symm_unique {n : Type*} [Fintype n] [DecidableEq n]
    (ω : TauCeti.stateSpace (CStarMatrix n n ℂ)) (ρ : DensityMatrix n)
    (h : ∀ A : CStarMatrix n n ℂ,
      ω.1 A = (CStarMatrix.ofMatrix.symm ρ.1 * CStarMatrix.ofMatrix.symm A).trace) :
    (densityMatrixEquivState n).symm ω = ρ := by
  apply (densityMatrixEquivState n).injective; rw [(densityMatrixEquivState n).apply_symm_apply]
  exact Subtype.ext (DFunLike.ext _ _ fun A ↦ (h A).trans rfl)

end StatesAndDensityMatrices

section PositiveAndCPMaps

/-- A unital positive $\mathbb{C}$-linear map between unital complex $C^*$-algebras. -/
structure UnitalPosMap (A B : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] extends A →ₚ[ℂ] B where
  /-- Preservation of the unit: $\varphi(1_A) = 1_B$. -/ map_one' : toLinearMap 1 = 1

namespace UnitalPosMap
/-- Identity unital positive map. -/
protected noncomputable def id (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : UnitalPosMap A A where
  toPositiveLinearMap := PositiveLinearMap.id ℂ A; map_one' := rfl

section API
variable {A B C : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

instance : FunLike (UnitalPosMap A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
@[ext] protected lemma ext {f g : UnitalPosMap A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h
instance : LinearMapClass (UnitalPosMap A B) ℂ A B where
  map_add f := map_add f.toLinearMap; map_smulₛₗ f := f.toLinearMap.map_smul'
instance : OrderHomClass (UnitalPosMap A B) A B where map_rel f {_ _} h := f.monotone' h
instance : OneHomClass (UnitalPosMap A B) A B where map_one f := f.map_one'
@[simp] lemma toPositiveLinearMap_apply (f : UnitalPosMap A B) (a : A) :
    f.toPositiveLinearMap a = f a := rfl
@[simp] lemma mk_apply (f : A →ₚ[ℂ] B) (h1 : f.toLinearMap 1 = 1) (a : A) :
    (⟨f, h1⟩ : UnitalPosMap A B) a = f a := rfl
/-- Construct a `UnitalPosMap` from a $\mathbb{C}$-linear map preserving positivity and `1`. -/
noncomputable def mk₀ (f : A →ₗ[ℂ] B) (hpos : ∀ a, 0 ≤ a → 0 ≤ f a) (h1 : f 1 = 1) :
    UnitalPosMap A B where toPositiveLinearMap := PositiveLinearMap.mk₀ f hpos; map_one' := h1
@[simp] lemma mk₀_apply (f : A →ₗ[ℂ] B) (hpos : ∀ a, 0 ≤ a → 0 ≤ f a) (h1 : f 1 = 1) (a : A) :
    mk₀ f hpos h1 a = f a := rfl
@[simp] lemma id_apply (a : A) : UnitalPosMap.id A a = a := rfl
/-- Composition of unital positive maps. -/
noncomputable def comp (g : UnitalPosMap B C) (f : UnitalPosMap A B) : UnitalPosMap A C where
  toPositiveLinearMap := g.toPositiveLinearMap.comp f.toPositiveLinearMap
  map_one' := by change g (f 1) = 1; rw [map_one, map_one]
@[simp] lemma comp_apply (g : UnitalPosMap B C) (f : UnitalPosMap A B) (a : A) :
    g.comp f a = g (f a) := rfl
/-- Every `UnitalPosMap` between unital complex $C^*$-algebras is continuous. -/
theorem continuous (f : UnitalPosMap A B) : Continuous f := map_continuous f
end API
end UnitalPosMap

/-- A unital completely positive (UCP / CPU) $\mathbb{C}$-linear map between unital complex
$C^*$-algebras (Definition 2.63). -/
structure UnitalCPHom (A B : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] extends A →CP B where
  /-- Preservation of the unit: $\varphi(1_A) = 1_B$. -/ map_one' : toLinearMap 1 = 1

namespace UnitalCPHom
/-- Identity unital completely positive map. -/
protected noncomputable def id (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : UnitalCPHom A A where
  toLinearMap := LinearMap.id
  map_cstarMatrix_nonneg' _ _ hM := by simpa using hM
  map_one' := rfl

section API
variable {A B C : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

instance : FunLike (UnitalCPHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
@[ext] protected lemma ext {f g : UnitalCPHom A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h
instance : LinearMapClass (UnitalCPHom A B) ℂ A B where
  map_add f := map_add f.toLinearMap; map_smulₛₗ f := f.toLinearMap.map_smul'
instance : CompletelyPositiveMapClass (UnitalCPHom A B) A B where
  map_cstarMatrix_nonneg' f := f.map_cstarMatrix_nonneg'
instance : OneHomClass (UnitalCPHom A B) A B where map_one f := f.map_one'
@[simp] lemma toCompletelyPositiveMap_apply (f : UnitalCPHom A B) (a : A) :
    f.toCompletelyPositiveMap a = f a := rfl
@[simp] lemma mk_apply (f : A →CP B) (h1 : f.toLinearMap 1 = 1) (a : A) :
    (⟨f, h1⟩ : UnitalCPHom A B) a = f a := rfl
/-- View a `UnitalCPHom` as a `UnitalPosMap`. -/
noncomputable def toUnitalPosMap (f : UnitalCPHom A B) : UnitalPosMap A B where
  toPositiveLinearMap := PositiveLinearMap.ofClass f; map_one' := f.map_one'
@[simp] lemma toUnitalPosMap_apply (f : UnitalCPHom A B) (a : A) :
    f.toUnitalPosMap a = f a := rfl
@[simp] lemma id_apply (a : A) : UnitalCPHom.id A a = a := rfl
/-- Composition of unital completely positive maps. -/
noncomputable def comp (g : UnitalCPHom B C) (f : UnitalCPHom A B) : UnitalCPHom A C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hmap : M.map (g.toLinearMap.comp f.toLinearMap) = (M.map f).map g := by ext i j; rfl
    rw [hmap]; exact g.map_cstarMatrix_nonneg _ (f.map_cstarMatrix_nonneg _ hM)
  map_one' := by change g (f 1) = 1; rw [map_one, map_one]
@[simp] lemma comp_apply (g : UnitalCPHom B C) (f : UnitalCPHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

/-- Norm contractivity $\|\varphi(a)\| \le \|a\|$ of a unital completely positive map. -/
theorem norm_apply_le (f : UnitalCPHom A B) (a : A) : ‖f a‖ ≤ ‖a‖ := by
  have h1 : ‖f 1‖ ≤ 1 := by
    rw [map_one]
    rcases subsingleton_or_nontrivial B with _ | _
    · rw [Subsingleton.elim (1 : B) 0, norm_zero]; exact zero_le_one
    · exact norm_one.le
  calc ‖f a‖ = ‖f.toCompletelyPositiveMap a‖ := rfl
    _ ≤ ‖f.toCompletelyPositiveMap 1‖ * ‖a‖ := f.toCompletelyPositiveMap.norm_apply_le a
    _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg a)
    _ = ‖a‖ := one_mul ‖a‖
/-- Every unital completely positive map is continuous. -/
theorem continuous (f : UnitalCPHom A B) : Continuous f := f.toCompletelyPositiveMap.continuous
end API
end UnitalCPHom

/-- View a unital $*$-homomorphism as a `UnitalCPHom`. -/
noncomputable def starAlgHomToUnitalCPHom {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) : UnitalCPHom A B where
  toCompletelyPositiveMap := CompletelyPositiveMapClass.toCompletelyPositiveLinearMap f
  map_one' := f.map_one
@[simp] lemma starAlgHomToUnitalCPHom_apply {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (a : A) : starAlgHomToUnitalCPHom f a = f a := rfl

/-- First part of Theorem 2.65: every positive linear functional
$\omega : \mathcal{A} \to \mathbb{C}$ on a $C^*$-algebra is completely positive. -/
noncomputable def positiveLinearMapToComplexCP {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) : A →CP ℂ where
  toLinearMap := ω.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
    let y : Fin k → A := fun r ↦ ∑ i : Fin k, x i • R r i
    have hsum : ∑ r : Fin k, star (y r) * y r =
        ∑ i : Fin k, ∑ j : Fin k, (star (x i) * x j) • M i j := by
      have hterm (r : Fin k) : star (y r) * y r =
          ∑ i : Fin k, ∑ j : Fin k, (star (x i) * x j) • (star (R r i) * R r j) := by
        simp only [y, star_sum, star_smul]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.smul_sum]
      congr 1; simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using
        (congrArg (fun Z ↦ Z i j) hR).symm
    have hω := ω.map_nonneg (hsum ▸ Finset.sum_nonneg fun r _ ↦ star_mul_self_nonneg (y r))
    simp only [map_sum, map_smul, smul_eq_mul] at hω
    refine le_of_le_of_eq hω (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    change star (x i) * x j * ω (M i j) = star (x i) * ω (M i j) * x j; ring
@[simp] lemma positiveLinearMapToComplexCP_apply {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₚ[ℂ] ℂ) (a : A) : positiveLinearMapToComplexCP ω a = ω a := rfl

/-- Every state on a unital $C^*$-algebra is a `UnitalCPHom` into $\mathbb{C}$
(Theorem 2.65). -/
noncomputable def stateToUnitalCPHom {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : TauCeti.stateSpace A) : UnitalCPHom A ℂ where
  toCompletelyPositiveMap :=
    positiveLinearMapToComplexCP (TauCeti.stateToPositiveLinearMap ω.1 ω.2)
  map_one' := TauCeti.map_one_of_mem_stateSpace ω.2
@[simp] lemma stateToUnitalCPHom_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : TauCeti.stateSpace A) (a : A) :
    stateToUnitalCPHom ω a = ω.1 a := rfl

/-- Second part of Theorem 2.65: every positive $\mathbb{C}$-linear
map into a commutative unital $C^*$-algebra $\mathcal{B}$ is completely positive. -/
noncomputable def positiveLinearMapToCommCP {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (φ : A →ₚ[ℂ] B) : A →CP B where
  toLinearMap := φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro y
    rw [TauCeti.nonneg_iff_forall_extremePoints_nonneg]; intro χ hχ
    have hχ_char := TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace.mp hχ
    let χ_alg : WeakDual.characterSpace ℂ B := ⟨χ, hχ_char⟩
    let ψ : A →ₚ[ℂ] ℂ := (TauCeti.stateToPositiveLinearMap χ hχ.1).comp φ
    have hquad := (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      ((positiveLinearMapToComplexCP ψ).map_cstarMatrix_nonneg' k M hM)) (fun i ↦ χ (y i))
    have heq : χ (∑ i : Fin k, ∑ j : Fin k, star (y i) * M.map (⇑φ.toLinearMap) i j * y j) =
        ∑ i : Fin k, ∑ j : Fin k,
          star (χ (y i)) * M.map (⇑(positiveLinearMapToComplexCP ψ)) i j * χ (y j) := by
      simp only [map_sum, CStarMatrix.map_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change χ_alg (star (y i) * φ (M i j) * y j) = _; rw [map_mul, map_mul, map_star]; rfl
    exact heq ▸ hquad
@[simp] lemma positiveLinearMapToCommCP_apply {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →ₚ[ℂ] B) (a : A) : positiveLinearMapToCommCP φ a = φ a := rfl

/-- Every unital positive map into a commutative unital $C^*$-algebra is a `UnitalCPHom`
(Theorem 2.65). -/
noncomputable def UnitalPosMap.toUnitalCPHom {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : UnitalPosMap A B) : UnitalCPHom A B where
  toCompletelyPositiveMap := positiveLinearMapToCommCP φ.toPositiveLinearMap
  map_one' := φ.map_one'
@[simp] lemma UnitalPosMap.toUnitalCPHom_apply {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : UnitalPosMap A B) (a : A) : φ.toUnitalCPHom a = φ a := rfl

/-- Equivalence between `UnitalPosMap A B` and `UnitalCPHom A B` when $B$ is commutative
(Theorem 2.65, Notation 2.67). -/
noncomputable def unitalPosEquivUnitalCP (A B : Type*)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    UnitalPosMap A B ≃ UnitalCPHom A B where
  toFun := UnitalPosMap.toUnitalCPHom; invFun := UnitalCPHom.toUnitalPosMap
  left_inv _ := UnitalPosMap.ext fun _ ↦ rfl; right_inv _ := UnitalCPHom.ext fun _ ↦ rfl

/-- The transpose map on $M_2(\mathbb{C})$ as a `UnitalPosMap`. -/
noncomputable def transposeUnitalPosMap :
    UnitalPosMap (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  UnitalPosMap.mk₀ (CStarMatrix.transposeLinearMap (Fin 2))
    (fun _ hM ↦ (CStarMatrix.transposeLinearMap_nonneg_iff _).mpr hM)
    CStarMatrix.transposeLinearMap_one
/-- Transpose on $M_2(\mathbb{C})$ does not lift to `UnitalCPHom`. -/
theorem not_exists_unitalCPHom_transpose :
    ¬ ∃ φ : UnitalCPHom (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ),
      φ.toLinearMap = CStarMatrix.transposeLinearMap (Fin 2) :=
  fun ⟨φ, hφ⟩ ↦ CStarMatrix.not_exists_completelyPositiveMap_transposeLinearMap
    ⟨φ.toCompletelyPositiveMap, hφ⟩

end PositiveAndCPMaps

section CPCategories

/-- Objects of $\mathbf{C\text{*-}AlgCP}$ (Notation 2.67). -/
structure CPCAlg : Type (u + 1) where
  /-- Bundle a unital $C^*$-algebra into `CPCAlg`. -/ of ::
  /-- Underlying carrier type. -/ carrier : Type u
  /-- `CStarAlgebra` instance. -/ [cstarAlgebra : CStarAlgebra carrier]
  /-- `PartialOrder` instance. -/ [partialOrder : PartialOrder carrier]
  /-- `StarOrderedRing` compatibility. -/ [starOrderedRing : StarOrderedRing carrier]
namespace CPCAlg
instance : CoeSort CPCAlg.{u} (Type u) := ⟨carrier⟩
instance (A : CPCAlg.{u}) : CStarAlgebra A := A.cstarAlgebra
instance (A : CPCAlg.{u}) : PartialOrder A := A.partialOrder
instance (A : CPCAlg.{u}) : StarOrderedRing A := A.starOrderedRing
@[simp] lemma coe_of (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    (of A : Type u) = A := rfl
/-- Morphisms in `CPCAlg` are unital completely positive maps (Notation 2.67). -/
abbrev Hom (A B : CPCAlg.{u}) : Type u := UnitalCPHom A B
noncomputable instance instCategory : Category CPCAlg.{u} where
  Hom := Hom; id A := UnitalCPHom.id A; comp f g := g.comp f
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
instance {A B : CPCAlg.{u}} : CoeFun (A ⟶ B) (fun _ ↦ A → B) := ⟨DFunLike.coe (F := Hom A B)⟩
@[ext] lemma hom_ext {A B : CPCAlg.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  UnitalCPHom.ext h
@[simp] lemma id_apply (A : CPCAlg.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a := rfl
@[simp] lemma comp_apply {A B C : CPCAlg.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := rfl
end CPCAlg

/-- Objects of $\mathbf{cC\text{*-}AlgPos}$ (Notation 2.67). -/
structure cCAlgPos : Type (u + 1) where
  /-- Bundle a commutative $C^*$-algebra into `cCAlgPos`. -/ of ::
  /-- Underlying carrier type. -/ carrier : Type u
  /-- `CommCStarAlgebra` instance. -/ [commCStarAlgebra : CommCStarAlgebra carrier]
  /-- `PartialOrder` instance. -/ [partialOrder : PartialOrder carrier]
  /-- `StarOrderedRing` compatibility. -/ [starOrderedRing : StarOrderedRing carrier]
namespace cCAlgPos
instance : CoeSort cCAlgPos.{u} (Type u) := ⟨carrier⟩
instance (A : cCAlgPos.{u}) : CommCStarAlgebra A := A.commCStarAlgebra
instance (A : cCAlgPos.{u}) : PartialOrder A := A.partialOrder
instance (A : cCAlgPos.{u}) : StarOrderedRing A := A.starOrderedRing
@[simp] lemma coe_of (A : Type u) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    (of A : Type u) = A := rfl
/-- Morphisms in `cCAlgPos` are unital CP (equivalently positive) maps. -/
abbrev Hom (A B : cCAlgPos.{u}) : Type u := UnitalCPHom A B
noncomputable instance instCategory : Category cCAlgPos.{u} where
  Hom := Hom; id A := UnitalCPHom.id A; comp f g := g.comp f
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
instance {A B : cCAlgPos.{u}} : CoeFun (A ⟶ B) (fun _ ↦ A → B) := ⟨DFunLike.coe (F := Hom A B)⟩
@[ext] lemma hom_ext {A B : cCAlgPos.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  UnitalCPHom.ext h
@[simp] lemma id_apply (A : cCAlgPos.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a := rfl
@[simp] lemma comp_apply {A B C : cCAlgPos.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := rfl
end cCAlgPos

/-- Objects of $\mathbf{fdcC\text{*-}AlgPos}$ (Notation 2.67). -/
structure fdcCAlgPos : Type (u + 1) where
  /-- Bundle a finite-dimensional commutative $C^*$-algebra into `fdcCAlgPos`. -/ of ::
  /-- Underlying carrier type. -/ carrier : Type u
  /-- `CommCStarAlgebra` instance. -/ [commCStarAlgebra : CommCStarAlgebra carrier]
  /-- `PartialOrder` instance. -/ [partialOrder : PartialOrder carrier]
  /-- `StarOrderedRing` compatibility. -/ [starOrderedRing : StarOrderedRing carrier]
  /-- Finite dimensionality over $\mathbb{C}$. -/ [finiteDimensional : FiniteDimensional ℂ carrier]
namespace fdcCAlgPos
instance : CoeSort fdcCAlgPos.{u} (Type u) := ⟨carrier⟩
instance (A : fdcCAlgPos.{u}) : CommCStarAlgebra A := A.commCStarAlgebra
instance (A : fdcCAlgPos.{u}) : PartialOrder A := A.partialOrder
instance (A : fdcCAlgPos.{u}) : StarOrderedRing A := A.starOrderedRing
instance (A : fdcCAlgPos.{u}) : FiniteDimensional ℂ A := A.finiteDimensional
@[simp] lemma coe_of (A : Type u) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] : (of A : Type u) = A := rfl
/-- Morphisms in `fdcCAlgPos` are unital CP (equivalently positive) maps. -/
abbrev Hom (A B : fdcCAlgPos.{u}) : Type u := UnitalCPHom A B
noncomputable instance instCategory : Category fdcCAlgPos.{u} where
  Hom := Hom; id A := UnitalCPHom.id A; comp f g := g.comp f
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
instance {A B : fdcCAlgPos.{u}} : CoeFun (A ⟶ B) (fun _ ↦ A → B) := ⟨DFunLike.coe (F := Hom A B)⟩
@[ext] lemma hom_ext {A B : fdcCAlgPos.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  UnitalCPHom.ext h
@[simp] lemma id_apply (A : fdcCAlgPos.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a := rfl
@[simp] lemma comp_apply {A B C : fdcCAlgPos.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := rfl
end fdcCAlgPos

/-- Objects of $\mathbf{fdC\text{*-}AlgCP}$ (Section 5.1). -/
structure CPfdCAlg : Type (u + 1) where
  /-- Bundle a finite-dimensional $C^*$-algebra into `CPfdCAlg`. -/ of ::
  /-- Underlying carrier type. -/ carrier : Type u
  /-- `CStarAlgebra` instance. -/ [cstarAlgebra : CStarAlgebra carrier]
  /-- `PartialOrder` instance. -/ [partialOrder : PartialOrder carrier]
  /-- `StarOrderedRing` compatibility. -/ [starOrderedRing : StarOrderedRing carrier]
  /-- Finite dimensionality over $\mathbb{C}$. -/ [finiteDimensional : FiniteDimensional ℂ carrier]
namespace CPfdCAlg
instance : CoeSort CPfdCAlg.{u} (Type u) := ⟨carrier⟩
instance (A : CPfdCAlg.{u}) : CStarAlgebra A := A.cstarAlgebra
instance (A : CPfdCAlg.{u}) : PartialOrder A := A.partialOrder
instance (A : CPfdCAlg.{u}) : StarOrderedRing A := A.starOrderedRing
instance (A : CPfdCAlg.{u}) : FiniteDimensional ℂ A := A.finiteDimensional
@[simp] lemma coe_of (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] : (of A : Type u) = A := rfl
/-- Morphisms in `CPfdCAlg` are unital completely positive maps. -/
abbrev Hom (A B : CPfdCAlg.{u}) : Type u := UnitalCPHom A B
noncomputable instance instCategory : Category CPfdCAlg.{u} where
  Hom := Hom; id A := UnitalCPHom.id A; comp f g := g.comp f
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
instance {A B : CPfdCAlg.{u}} : CoeFun (A ⟶ B) (fun _ ↦ A → B) := ⟨DFunLike.coe (F := Hom A B)⟩
@[ext] lemma hom_ext {A B : CPfdCAlg.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  UnitalCPHom.ext h
@[simp] lemma id_apply (A : CPfdCAlg.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a := rfl
@[simp] lemma comp_apply {A B C : CPfdCAlg.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := rfl
end CPfdCAlg

/-- Inclusion functor `cCAlg ⥤ CAlg`. -/
def cCAlgToCAlg : cCAlg.{u} ⥤ CAlg.{u} where obj A := CAlg.of A; map f := f
instance : cCAlgToCAlg.{u}.Full where map_surjective f := ⟨f, rfl⟩
instance : cCAlgToCAlg.{u}.Faithful where map_injective h := h
/-- Inclusion functor `fdcCAlg ⥤ cCAlg`. -/
def fdcCAlgToCCAlg : fdcCAlg.{u} ⥤ cCAlg.{u} where obj A := cCAlg.of A; map f := f
instance : fdcCAlgToCCAlg.{u}.Full where map_surjective f := ⟨f, rfl⟩
instance : fdcCAlgToCCAlg.{u}.Faithful where map_injective h := h
/-- Inclusion functor `fdCAlg ⥤ CAlg`. -/
def fdCAlgToCAlg : fdCAlg.{u} ⥤ CAlg.{u} where obj A := CAlg.of A; map f := f
instance : fdCAlgToCAlg.{u}.Full where map_surjective f := ⟨f, rfl⟩
instance : fdCAlgToCAlg.{u}.Faithful where map_injective h := h
/-- Inclusion functor `fdcCAlg ⥤ fdCAlg`. -/
def fdcCAlgToFdCAlg : fdcCAlg.{u} ⥤ fdCAlg.{u} where obj A := fdCAlg.of A; map f := f
instance : fdcCAlgToFdCAlg.{u}.Full where map_surjective f := ⟨f, rfl⟩
instance : fdcCAlgToFdCAlg.{u}.Faithful where map_injective h := h
/-- Inclusion functor `cCAlgPos ⥤ CPCAlg`. -/
noncomputable def cCAlgPosToCPCAlg : cCAlgPos.{u} ⥤ CPCAlg.{u} where
  obj A := CPCAlg.of A; map f := f
instance : cCAlgPosToCPCAlg.{u}.Full where map_surjective f := ⟨f, rfl⟩
instance : cCAlgPosToCPCAlg.{u}.Faithful where map_injective h := h
/-- Inclusion functor `fdcCAlgPos ⥤ cCAlgPos`. -/
noncomputable def fdcCAlgPosToCCAlgPos : fdcCAlgPos.{u} ⥤ cCAlgPos.{u} where
  obj A := cCAlgPos.of A; map f := f
instance : fdcCAlgPosToCCAlgPos.{u}.Full where map_surjective f := ⟨f, rfl⟩
instance : fdcCAlgPosToCCAlgPos.{u}.Faithful where map_injective h := h
/-- Inclusion functor `CPfdCAlg ⥤ CPCAlg`. -/
noncomputable def cpFdCAlgToCPCAlg : CPfdCAlg.{u} ⥤ CPCAlg.{u} where
  obj A := CPCAlg.of A; map f := f
instance : cpFdCAlgToCPCAlg.{u}.Full where map_surjective f := ⟨f, rfl⟩
instance : cpFdCAlgToCPCAlg.{u}.Faithful where map_injective h := h
/-- Inclusion functor `fdcCAlgPos ⥤ CPfdCAlg`. -/
noncomputable def fdcCAlgPosToCPfdCAlg : fdcCAlgPos.{u} ⥤ CPfdCAlg.{u} where
  obj A := CPfdCAlg.of A; map f := f
instance : fdcCAlgPosToCPfdCAlg.{u}.Full where map_surjective f := ⟨f, rfl⟩
instance : fdcCAlgPosToCPfdCAlg.{u}.Faithful where map_injective h := h
/-- Faithful embedding `CAlg ⥤ CPCAlg`. -/
noncomputable def CAlgToCPCAlg : CAlg.{u} ⥤ CPCAlg.{u} where
  obj A := CPCAlg.of A; map f := starAlgHomToUnitalCPHom f
  map_id _ := UnitalCPHom.ext fun _ ↦ rfl; map_comp _ _ := UnitalCPHom.ext fun _ ↦ rfl
instance : CAlgToCPCAlg.{u}.Faithful where
  map_injective h := StarAlgHom.ext fun a ↦ DFunLike.congr_fun (F := UnitalCPHom _ _) h a
/-- Faithful embedding `cCAlg ⥤ cCAlgPos`. -/
noncomputable def cCAlgToCCAlgPos : cCAlg.{u} ⥤ cCAlgPos.{u} where
  obj A := cCAlgPos.of A; map f := starAlgHomToUnitalCPHom f
  map_id _ := UnitalCPHom.ext fun _ ↦ rfl; map_comp _ _ := UnitalCPHom.ext fun _ ↦ rfl
instance : cCAlgToCCAlgPos.{u}.Faithful where
  map_injective h := StarAlgHom.ext fun a ↦ DFunLike.congr_fun (F := UnitalCPHom _ _) h a
/-- Faithful embedding `fdcCAlg ⥤ fdcCAlgPos`. -/
noncomputable def fdcCAlgToFdcCAlgPos : fdcCAlg.{u} ⥤ fdcCAlgPos.{u} where
  obj A := fdcCAlgPos.of A; map f := starAlgHomToUnitalCPHom f
  map_id _ := UnitalCPHom.ext fun _ ↦ rfl; map_comp _ _ := UnitalCPHom.ext fun _ ↦ rfl
instance : fdcCAlgToFdcCAlgPos.{u}.Faithful where
  map_injective h := StarAlgHom.ext fun a ↦ DFunLike.congr_fun (F := UnitalCPHom _ _) h a
/-- Faithful embedding `fdCAlg ⥤ CPfdCAlg`. -/
noncomputable def fdCAlgToCPfdCAlg : fdCAlg.{u} ⥤ CPfdCAlg.{u} where
  obj A := CPfdCAlg.of A; map f := starAlgHomToUnitalCPHom f
  map_id _ := UnitalCPHom.ext fun _ ↦ rfl; map_comp _ _ := UnitalCPHom.ext fun _ ↦ rfl
instance : fdCAlgToCPfdCAlg.{u}.Faithful where
  map_injective h := StarAlgHom.ext fun a ↦ DFunLike.congr_fun (F := UnitalCPHom _ _) h a

end CPCategories

section FiniteProbToAlgebra

/-- The standard basis indicator $e_y \in \mathbb{C}^Y$. -/
def funBasis {Y : Type*} [DecidableEq Y] (y : Y) : Y → ℂ := Pi.single y 1
@[simp] lemma funBasis_apply {Y : Type*} [DecidableEq Y] (y y' : Y) :
    funBasis y y' = if y' = y then 1 else 0 := by simp [funBasis, Pi.single_apply]
@[simp] lemma funBasis_mul {Y : Type*} [DecidableEq Y] (y y' : Y) :
    funBasis y * funBasis y' = if y = y' then funBasis y else 0 := by
  ext z; by_cases h : y = y'
  · subst h; by_cases hz : z = y <;> simp [hz]
  · by_cases hz : z = y <;> by_cases hz' : z = y' <;> simp_all
lemma funBasis_nonneg {Y : Type*} [DecidableEq Y] (y : Y) : (0 : Y → ℂ) ≤ funBasis y := by
  intro z; by_cases hz : z = y <;> simp [hz]
lemma sum_funBasis {Y : Type*} [Fintype Y] [DecidableEq Y] :
    (∑ y : Y, funBasis y) = (1 : Y → ℂ) := by ext z; simp
lemma eq_sum_funBasis {Y : Type*} [Fintype Y] [DecidableEq Y] (φ : Y → ℂ) :
    φ = ∑ y : Y, φ y • funBasis y := by ext z; simp

/-- The unital completely positive map $C^f : \mathbb{C}^Y \rightsquigarrow \mathbb{C}^X$
associated to a stochastic map $f : X \rightsquigarrow Y$ (Equation (2.71)). -/
noncomputable def stochToUnitalCP {X Y : FinSetStoch.{u}} (f : X ⟶ Y) :
    UnitalCPHom (Y → ℂ) (X → ℂ) :=
  UnitalPosMap.toUnitalCPHom (UnitalPosMap.mk₀
    { toFun := fun φ x ↦ ∑ y : Y, (f x y : ℂ) * φ y
      map_add' := fun φ ψ ↦ by ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; ring }
    (fun φ hφ x ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Complex.nonneg_iff.mpr ⟨by simpa using (f x).apply_nonneg y, by simp⟩) (hφ y))
    (by
      ext x; change ∑ y : Y, (f x y : ℂ) * 1 = 1
      simp only [mul_one, ← Complex.ofReal_sum, FinProbMeas.sum_apply_eq_one, Complex.ofReal_one]))
@[simp] lemma stochToUnitalCP_apply {X Y : FinSetStoch.{u}} (f : X ⟶ Y) (φ : Y → ℂ) (x : X) :
    stochToUnitalCP f φ x = ∑ y : Y, (f x y : ℂ) * φ y := rfl

/-- Explicit basis action $C^f(e_y) = \sum_{x \in X} f_{yx} e_x$ (Equation (2.71)). -/
theorem stochToUnitalCP_funBasis {X Y : FinSetStoch.{u}} (f : X ⟶ Y)
    [DecidableEq X] [DecidableEq Y] (y : Y) :
    stochToUnitalCP f (funBasis y) = ∑ x : X, (f.entry y x : ℂ) • funBasis x := by
  ext x
  simp only [stochToUnitalCP_apply, funBasis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, StochHom.entry_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'; simp [hx'.symm]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Contravariant functor $C : \mathbf{FinSetStoch}^{\op} \to \mathbf{fdcC\text{*-}AlgPos}$
(Theorem 2.72). -/
noncomputable def finSetStochToFdcCAlgPos : FinSetStoch.{u}ᵒᵖ ⥤ fdcCAlgPos.{u} where
  obj X := fdcCAlgPos.of (X.unop → ℂ)
  map f := stochToUnitalCP f.unop
  map_id X := by
    refine UnitalCPHom.ext fun φ ↦ funext fun x ↦ ?_
    change stochToUnitalCP (𝟙 X.unop) φ x = φ x
    rw [stochToUnitalCP_apply]; simp_rw [FinSetStoch.id_apply]; rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [FinProbMeas.dirac_of_ne hy]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  map_comp {X Y Z} f g := by
    refine UnitalCPHom.ext fun φ ↦ funext fun z ↦ ?_
    change stochToUnitalCP (g.unop ≫ f.unop) φ z =
      stochToUnitalCP g.unop (stochToUnitalCP f.unop φ) z
    simp only [stochToUnitalCP_apply, FinSetStoch.comp_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_; ring
lemma finSetStochToFdcCAlgPos_obj (X : FinSetStoch.{u}ᵒᵖ) :
    (finSetStochToFdcCAlgPos.obj X : Type u) = (X.unop → ℂ) := rfl
@[simp] lemma finSetStochToFdcCAlgPos_map_apply {X Y : FinSetStoch.{u}ᵒᵖ} (f : X ⟶ Y)
    (φ : X.unop → ℂ) (y : Y.unop) :
    finSetStochToFdcCAlgPos.map f φ y = ∑ x : X.unop, (f.unop y x : ℂ) * φ x := rfl

/-- The unital $*$-homomorphism $C^f : \mathbb{C}^Y \to \mathbb{C}^X$ induced by a function. -/
def funToStarAlgHom {X Y : FintypeCat.{u}} (f : X ⟶ Y) : (Y → ℂ) →⋆ₐ[ℂ] (X → ℂ) where
  toFun φ x := φ (f x); map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; commutes' _ := rfl; map_star' _ := rfl
@[simp] lemma funToStarAlgHom_apply {X Y : FintypeCat.{u}} (f : X ⟶ Y) (φ : Y → ℂ) (x : X) :
    funToStarAlgHom f φ x = φ (f x) := rfl

/-- Contravariant functor $C : \mathbf{FinSetFun}^{\op} \to \mathbf{fdcC\text{*-}Alg}$
(Theorem 2.78). -/
noncomputable def finSetFunToFdcCAlg : FintypeCat.{u}ᵒᵖ ⥤ fdcCAlg.{u} where
  obj X := @fdcCAlg.of (X.unop → ℂ) (let _ := X.unop.fintype; inferInstance)
    inferInstance inferInstance (let _ := X.unop.fintype; inferInstance)
  map f := funToStarAlgHom f.unop
  map_id _ := StarAlgHom.ext fun _ ↦ rfl
  map_comp _ _ := StarAlgHom.ext fun _ ↦ rfl
lemma finSetFunToFdcCAlg_obj (X : FintypeCat.{u}ᵒᵖ) :
    (finSetFunToFdcCAlg.obj X : Type u) = (X.unop → ℂ) := rfl
@[simp] lemma finSetFunToFdcCAlg_map_apply {X Y : FintypeCat.{u}ᵒᵖ} (f : X ⟶ Y)
    (φ : X.unop → ℂ) (y : Y.unop) : finSetFunToFdcCAlg.map f φ y = φ (f.unop y) := rfl

/-- Compatibility of `finSetFunToFdcCAlg` with `finSetStochToFdcCAlgPos` under the inclusion
functors (Theorem 2.78). -/
theorem finSetFunToFdcCAlg_comp_inclusion :
    finSetFunToFdcCAlg.{u} ⋙ fdcCAlgToFdcCAlgPos.{u} =
      deltaFunctor.{u}.op ⋙ finSetStochToFdcCAlgPos.{u} := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  refine UnitalCPHom.ext fun φ ↦ funext fun y ↦ ?_
  change φ (f.unop y) =
    ∑ x ∈ @Finset.univ X.unop X.unop.fintype, ((deltaFunctor.map f.unop) y x : ℂ) * φ x
  let _ := X.unop.fintype; rw [Finset.sum_eq_single (f.unop y)]
  · simp [deltaFunctor_map_apply_self]
  · intro x _ hx; simp [deltaFunctor_map_apply_of_ne f.unop hx]
  · intro hmem; exact (hmem (Finset.mem_univ (f.unop y))).elim

end FiniteProbToAlgebra

section FullyFaithfulTheorem

/-- Fullness of $C : \mathbf{FinSetStoch}^{\op} \to \mathbf{fdcC\text{*-}AlgPos}$
(Theorem 2.81). -/
noncomputable instance : finSetStochToFdcCAlgPos.{u}.Full where
  map_surjective {X Y} φ := by
    classical
    let φ' : UnitalCPHom (X.unop → ℂ) (Y.unop → ℂ) := φ
    let g : Y.unop ⟶ X.unop :=
      ⟨fun y ↦
        { val := fun x ↦ (φ' (funBasis x) y).re
          nonneg := fun x ↦ (Complex.nonneg_iff.mp ((map_nonneg φ' (funBasis_nonneg x) : _) y)).1
          sum_eq_one := by
            have hsum : (∑ x : X.unop, φ' (funBasis x)) = φ' 1 := by rw [← map_sum, sum_funBasis]
            have h1 := congrFun hsum y; rw [map_one] at h1
            simpa using congrArg Complex.re h1 }⟩
    refine ⟨g.op, UnitalCPHom.ext fun ψ ↦ funext fun y ↦ ?_⟩
    change ∑ x : X.unop, ((g y x : ℂ)) * ψ x = φ' ψ y; conv_rhs => rw [eq_sum_funBasis ψ]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hre : ((φ' (funBasis x) y).re : ℂ) = φ' (funBasis x) y :=
      Complex.ext rfl (Complex.nonneg_iff.mp (map_nonneg φ' (funBasis_nonneg x) y)).2
    change ((φ' (funBasis x) y).re : ℂ) * ψ x = ψ x * φ' (funBasis x) y; rw [hre, mul_comm]

/-- Faithfulness of $C : \mathbf{FinSetStoch}^{\op} \to \mathbf{fdcC\text{*-}AlgPos}$
(Theorem 2.81). -/
instance : finSetStochToFdcCAlgPos.{u}.Faithful where
  map_injective {X Y} f f' h := by
    classical
    refine Quiver.Hom.unop_inj (FinSetStoch.hom_ext fun y ↦ FinProbMeas.ext fun x ↦ ?_)
    have hval := congrFun (DFunLike.congr_fun (F := UnitalCPHom _ _) h (funBasis x)) y
    change stochToUnitalCP f.unop (funBasis x) y = stochToUnitalCP f'.unop (funBasis x) y at hval
    simp only [stochToUnitalCP_apply, funBasis_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
    exact Complex.ofReal_injective hval

private lemma complex_idem_eq_zero_or_one {z : ℂ} (hz : z * z = z) : z = 0 ∨ z = 1 := by
  by_cases h0 : z = 0
  · exact Or.inl h0
  · exact Or.inr (mul_left_cancel₀ h0 (by simpa using hz))

private lemma starAlgHom_funBasis_unique {A B : Type u} [Finite A] [DecidableEq A]
    (φ : (A → ℂ) →⋆ₐ[ℂ] (B → ℂ)) (b : B) : ∃! a : A, φ (funBasis a) b = 1 := by
  have := Fintype.ofFinite A
  have hidem : ∀ a : A, φ (funBasis a) b = 0 ∨ φ (funBasis a) b = 1 := fun a ↦ by
    have hm := congrFun (map_mul φ (funBasis a) (funBasis a)) b
    simp only [funBasis_mul, ↓reduceIte] at hm; exact complex_idem_eq_zero_or_one hm.symm
  have hsum : ∑ a : A, φ (funBasis a) b = 1 := by
    have h1 := congrFun (by rw [← map_sum, sum_funBasis, map_one] : (∑ a : A, φ (funBasis a)) = 1) b
    simpa using h1
  have hex : ∃ a : A, φ (funBasis a) b = 1 := by
    by_contra hnone; push Not at hnone
    exact zero_ne_one
      ((Finset.sum_eq_zero fun a _ ↦ (hidem a).resolve_right (hnone a)).symm.trans hsum)
  obtain ⟨a, ha⟩ := hex; refine ⟨a, ha, fun a' ha' ↦ ?_⟩; by_contra hne
  have h0 : funBasis a * funBasis a' = 0 := by rw [funBasis_mul]; simp [Ne.symm hne]
  have hmul := congrFun (map_mul φ (funBasis a) (funBasis a')) b
  rw [h0, map_zero, Pi.zero_apply, Pi.mul_apply, ha, ha', one_mul] at hmul
  exact one_ne_zero hmul.symm

/-- Fullness of $C : \mathbf{FinSetFun}^{\op} \to \mathbf{fdcC\text{*-}Alg}$
(Theorem 2.81). -/
noncomputable instance : finSetFunToFdcCAlg.{u}.Full where
  map_surjective {X Y} φ := by
    classical
    let _ := X.unop.fintype
    let φ' : (X.unop → ℂ) →⋆ₐ[ℂ] (Y.unop → ℂ) := φ
    have huniv : ∀ y : Y.unop, ∃! x : X.unop, φ' (funBasis x) y = 1 :=
      starAlgHom_funBasis_unique φ'
    let g : Y.unop ⟶ X.unop := FintypeCat.homMk fun y ↦ (huniv y).choose
    refine ⟨g.op, StarAlgHom.ext fun ψ ↦ funext fun y ↦ ?_⟩; change ψ (g y) = φ' ψ y
    conv_rhs => rw [eq_sum_funBasis ψ]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (g y)]
    · simp only [g, FintypeCat.homMk_apply, (huniv y).choose_spec.1, mul_one]
    · intro x _ hx
      have hm := congrFun (map_mul φ' (funBasis x) (funBasis x)) y
      simp only [funBasis_mul, ↓reduceIte] at hm
      rw [(complex_idem_eq_zero_or_one hm.symm).resolve_right
        fun h1 ↦ hx ((huniv y).choose_spec.2 x h1), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ (g y))).elim

/-- Faithfulness of $C : \mathbf{FinSetFun}^{\op} \to \mathbf{fdcC\text{*-}Alg}$
(Theorem 2.81). -/
instance : finSetFunToFdcCAlg.{u}.Faithful where
  map_injective {X Y} f f' h := by
    classical
    let _ := X.unop.fintype
    refine Quiver.Hom.unop_inj (FintypeCat.hom_ext _ _ fun y ↦ ?_)
    have hval := congrFun (DFunLike.congr_fun (F := (_ →⋆ₐ[ℂ] _)) h (funBasis (f.unop y))) y
    change funBasis (f.unop y) (f.unop y) = funBasis (f.unop y) (f'.unop y) at hval
    simp only [funBasis_apply, ↓reduceIte] at hval; by_contra hne; simp [Ne.symm hne] at hval

/-- Isomorphism reflection on objects for `finSetStochToFdcCAlgPos`
(Theorem 2.81). -/
theorem finSetStochToFdcCAlgPos_reflects_iso_nonempty {X Y : FinSetStoch.{u}ᵒᵖ}
    (e : finSetStochToFdcCAlgPos.obj X ≅ finSetStochToFdcCAlgPos.obj Y) : Nonempty (X ≅ Y) :=
  ⟨finSetStochToFdcCAlgPos.preimageIso e⟩
/-- Cardinality equality from an isomorphism in `fdcCAlgPos` via `Module.finrank`. -/
theorem finSetStochToFdcCAlgPos_card_eq_of_iso {X Y : FinSetStoch.{u}ᵒᵖ}
    (e : finSetStochToFdcCAlgPos.obj X ≅ finSetStochToFdcCAlgPos.obj Y) :
    Fintype.card X.unop = Fintype.card Y.unop := by
  let linIso : (X.unop → ℂ) ≃ₗ[ℂ] (Y.unop → ℂ) :=
    { toLinearMap := e.hom.toLinearMap, invFun := e.inv
      left_inv := fun φ ↦ DFunLike.congr_fun (F := UnitalCPHom _ _) e.hom_inv_id φ
      right_inv := fun ψ ↦ DFunLike.congr_fun (F := UnitalCPHom _ _) e.inv_hom_id ψ }
  simpa [Module.finrank_pi] using linIso.finrank_eq

/-- Isomorphism reflection on objects for `finSetFunToFdcCAlg` (Theorem 2.81). -/
theorem finSetFunToFdcCAlg_reflects_iso_nonempty {X Y : FintypeCat.{u}ᵒᵖ}
    (e : finSetFunToFdcCAlg.obj X ≅ finSetFunToFdcCAlg.obj Y) : Nonempty (X ≅ Y) :=
  ⟨finSetFunToFdcCAlg.preimageIso e⟩
/-- Cardinality equality from an isomorphism in `fdcCAlg` via `Module.finrank`. -/
theorem finSetFunToFdcCAlg_card_eq_of_iso {X Y : FintypeCat.{u}ᵒᵖ}
    (e : finSetFunToFdcCAlg.obj X ≅ finSetFunToFdcCAlg.obj Y) :
    @Fintype.card X.unop X.unop.fintype = @Fintype.card Y.unop Y.unop.fintype := by
  let _ := X.unop.fintype; let _ := Y.unop.fintype
  let linIso : (X.unop → ℂ) ≃ₗ[ℂ] (Y.unop → ℂ) :=
    { toLinearMap := (e.hom : (X.unop → ℂ) →⋆ₐ[ℂ] (Y.unop → ℂ)).toLinearMap
      invFun := (e.inv : (Y.unop → ℂ) →⋆ₐ[ℂ] (X.unop → ℂ))
      left_inv := fun φ ↦ DFunLike.congr_fun (F := (_ →⋆ₐ[ℂ] _)) e.hom_inv_id φ
      right_inv := fun ψ ↦ DFunLike.congr_fun (F := (_ →⋆ₐ[ℂ] _)) e.inv_hom_id ψ }
  simpa [Module.finrank_pi] using linIso.finrank_eq

end FullyFaithfulTheorem

end Papers.arxiv_1708_00091
