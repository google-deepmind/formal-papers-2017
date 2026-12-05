module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongsheng Zhao, Luoshan Xu, "Uniqueness of
   directed complete posets based on Scott closed set lattices", arXiv:1709.03700v4,
   https://arxiv.org/abs/1709.03700, DOI: https://doi.org/10.23638/LMCS-14(2:10)2018. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Domain.Quasicontinuous
public import PaperLib.Order.Domain.ScottClosedApprox
public import PaperLib.Topology.DomainTopology.DirectedSpace
public import PaperLib.Topology.DomainTopology.Rudin
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Sober

/-!
# Core Definitions for Zhao–Xu (`arXiv:1709.03700v4`)

This module defines the paper-specific predicates and carriers used throughout the formalization
of Dongsheng Zhao and Luoshan Xu, *Uniqueness of directed complete posets based on Scott closed
set lattices* (`arXiv:1709.03700v4`, LMCS 14(2:10) 2018), built directly on canonical `Mathlib`
and `PaperLib` carriers (`Order.IsDirectedComplete`, `Topology.WithScott`,
`TopologicalSpace.Closeds`, `TopologicalSpace.IrreducibleCloseds`, `QuasiSober`, `T0Space`,
`TopologicalSpace.IsDSpace`, `Order.IsQuasicontinuous`, `Order.Beneath`).
-/

public section

namespace Papers.arxiv_1709_03700

open Set Topology TopologicalSpace Order

universe u v

/-! ### $C_\sigma$-uniqueness of dcpos -/

/-- A dcpo `P` is `$C_\sigma$-unique` if any dcpo `Q` whose lattice of Scott closed sets
`Closeds (WithScott Q)` is order-isomorphic to `Closeds (WithScott P)` is order-isomorphic
to `P` (Section 1, `lmc-zhao-xu_version_3.tex:125-126`). -/
def IsCσUnique.{u₁, u₂} (P : Type u₁) [PartialOrder P] : Prop :=
  ∀ (Q : Type u₂) [PartialOrder Q] [Order.IsDirectedComplete Q],
    Nonempty (Closeds (WithScott P) ≃o Closeds (WithScott Q)) → Nonempty (P ≃o Q)

theorem isCσUnique_def.{u₁, u₂} (P : Type u₁) [PartialOrder P] :
    IsCσUnique.{u₁, u₂} P =
      (∀ (Q : Type u₂) [PartialOrder Q] [Order.IsDirectedComplete Q],
        Nonempty (Closeds (WithScott P) ≃o Closeds (WithScott Q)) → Nonempty (P ≃o Q)) := by
  rfl

@[simp]
theorem isCσUnique_iff.{u₁, u₂} {P : Type u₁} [PartialOrder P] :
    IsCσUnique.{u₁, u₂} P ↔
      ∀ (Q : Type u₂) [PartialOrder Q] [Order.IsDirectedComplete Q],
        Nonempty (Closeds (WithScott P) ≃o Closeds (WithScott Q)) → Nonempty (P ≃o Q) := by
  rfl

/-! ### Hull-kernel topology on `IrreducibleCloseds` and sobrification -/

/-- Wrapper for `IrreducibleCloseds X` equipped with the hull-kernel topology whose closed
sets are `h(A) = {F ∈ IrreducibleCloseds X | F ⊆ A}` for closed subsets `A` of `X`
(Remark 2.2(1), `lmc-zhao-xu_version_3.tex:159-161`). -/
@[ext]
structure HullKernelIrr (X : Type u) [TopologicalSpace X] where
  /-- Underlying nonempty irreducible closed subset of `X`. -/
  ofHull : IrreducibleCloseds X

/-- Equivalence casting `IrreducibleCloseds X` to and from `HullKernelIrr X`. -/
def HullKernelIrr.equiv {X : Type u} [TopologicalSpace X] :
    IrreducibleCloseds X ≃ HullKernelIrr X where
  toFun := HullKernelIrr.mk
  invFun := HullKernelIrr.ofHull
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem HullKernelIrr.equiv_apply {X : Type u} [TopologicalSpace X]
    (F : IrreducibleCloseds X) :
    HullKernelIrr.equiv F = ⟨F⟩ := by
  rfl

@[simp]
theorem HullKernelIrr.equiv_symm_apply {X : Type u} [TopologicalSpace X]
    (F : HullKernelIrr X) :
    HullKernelIrr.equiv.symm F = F.ofHull := by
  rfl

/-- For a closed subset `A` of `X`, `hullKernelClosed A` is the set
`h(A) = {F ∈ Irr(X) | F ⊆ A}` (Remark 2.2(1) and Remark 2.3). -/
def hullKernelClosed {X : Type u} [TopologicalSpace X] (A : Closeds X) :
    Set (IrreducibleCloseds X) :=
  {F : IrreducibleCloseds X | (F : Set X) ⊆ (A : Set X)}

theorem hullKernelClosed_def {X : Type u} [TopologicalSpace X] (A : Closeds X) :
    hullKernelClosed A = {F : IrreducibleCloseds X | (F : Set X) ⊆ (A : Set X)} := by
  rfl

@[simp]
theorem mem_hullKernelClosed_iff {X : Type u} [TopologicalSpace X] {A : Closeds X}
    {F : IrreducibleCloseds X} :
    F ∈ hullKernelClosed A ↔ (F : Set X) ⊆ (A : Set X) := by
  rfl

/-- Hull-kernel topology on `HullKernelIrr X`, whose closed sets are precisely `h(A)` for
closed sets `A : Closeds X`. -/
instance HullKernelIrr.instTopologicalSpace {X : Type u} [TopologicalSpace X] :
    TopologicalSpace (HullKernelIrr X) :=
  TopologicalSpace.ofClosed
    {S : Set (HullKernelIrr X) |
      ∃ A : Closeds X, S = HullKernelIrr.ofHull ⁻¹' hullKernelClosed A}
    (⟨⊥, by
      ext F
      simp only [mem_empty_iff_false, mem_preimage, mem_hullKernelClosed_iff, Closeds.coe_bot,
        subset_empty_iff, false_iff]
      exact F.ofHull.isIrreducible.nonempty.ne_empty⟩)
    (by
      rintro 𝒮 h𝒮
      choose A hA using h𝒮
      refine ⟨⨅ S : 𝒮, A S.2, ?_⟩
      ext F
      simp only [mem_sInter, mem_preimage, mem_hullKernelClosed_iff]
      constructor
      · intro hF x hx
        rw [Closeds.coe_iInf, mem_iInter]
        intro ⟨S, hS⟩
        have hFS : F ∈ S := hF S hS
        rw [hA hS] at hFS
        exact hFS hx
      · intro hF S hS
        rw [hA hS]
        intro x hx
        have := hF hx
        rw [Closeds.coe_iInf, mem_iInter] at this
        exact this ⟨S, hS⟩)
    (by
      rintro S₁ ⟨A₁, rfl⟩ S₂ ⟨A₂, rfl⟩
      refine ⟨A₁ ⊔ A₂, ?_⟩
      ext F
      simp only [mem_union, mem_preimage, mem_hullKernelClosed_iff, Closeds.coe_sup]
      constructor
      · rintro (h₁ | h₂)
        · exact h₁.trans subset_union_left
        · exact h₂.trans subset_union_right
      · intro h
        by_contra hnot
        push Not at hnot
        obtain ⟨x₁, hx₁F, hx₁⟩ := Set.not_subset.mp hnot.1
        obtain ⟨x₂, hx₂F, hx₂⟩ := Set.not_subset.mp hnot.2
        have hinter := F.ofHull.isIrreducible.isPreirreducible A₁ᶜ A₂ᶜ
          A₁.isClosed.isOpen_compl A₂.isClosed.isOpen_compl
          ⟨x₁, hx₁F, hx₁⟩ ⟨x₂, hx₂F, hx₂⟩
        obtain ⟨y, hyF, hy₁, hy₂⟩ := hinter
        rcases h hyF with hy | hy
        · exact hy₁ hy
        · exact hy₂ hy)

theorem HullKernelIrr.isClosed_iff {X : Type u} [TopologicalSpace X] {S : Set (HullKernelIrr X)} :
    IsClosed S ↔ ∃ A : Closeds X, S = HullKernelIrr.ofHull ⁻¹' hullKernelClosed A := by
  rw [← isOpen_compl_iff]
  change (Sᶜ)ᶜ ∈ {T : Set (HullKernelIrr X) |
    ∃ A : Closeds X, T = HullKernelIrr.ofHull ⁻¹' hullKernelClosed A} ↔ _
  simp

/-- A sober space `Y` together with a continuous map `η : C(X, Y)` is a sobrification of `X`
if every continuous map from `X` to a sober space `Z` factors uniquely through `η`
(Section 2, `lmc-zhao-xu_version_3.tex:153`). -/
def IsSobrification (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    (η : C(X, Y)) : Prop :=
  T0Space Y ∧ QuasiSober Y ∧
    ∀ (Z : Type (max u v)) [TopologicalSpace Z] [T0Space Z] [QuasiSober Z] (f : C(X, Z)),
      ∃! g : C(Y, Z), g.comp η = f

theorem isSobrification_def (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    (η : C(X, Y)) :
    IsSobrification X Y η =
      (T0Space Y ∧ QuasiSober Y ∧
        ∀ (Z : Type (max u v)) [TopologicalSpace Z] [T0Space Z] [QuasiSober Z] (f : C(X, Z)),
          ∃! g : C(Y, Z), g.comp η = f) := by
  rfl

@[simp]
theorem isSobrification_iff {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {η : C(X, Y)} :
    IsSobrification X Y η ↔
      T0Space Y ∧ QuasiSober Y ∧
        ∀ (Z : Type (max u v)) [TopologicalSpace Z] [T0Space Z] [QuasiSober Z] (f : C(X, Z)),
          ∃! g : C(Y, Z), g.comp η = f := by
  rfl

/-- A `T0` topological space `X` is *Scott sobrifiable* if there exists a dcpo `P` such that
`WithScott P` is a sobrification of `X` (Section 2, `lmc-zhao-xu_version_3.tex:174`). -/
def IsScottSobrifiable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (P : Type u) (_ : PartialOrder P) (_ : Order.IsDirectedComplete P) (η : C(X, WithScott P)),
    IsSobrification X (WithScott P) η

theorem isScottSobrifiable_def (X : Type u) [TopologicalSpace X] :
    IsScottSobrifiable X =
      (∃ (P : Type u) (_ : PartialOrder P) (_ : Order.IsDirectedComplete P)
        (η : C(X, WithScott P)), IsSobrification X (WithScott P) η) := by
  rfl

@[simp]
theorem isScottSobrifiable_iff {X : Type u} [TopologicalSpace X] :
    IsScottSobrifiable X ↔
      ∃ (P : Type u) (_ : PartialOrder P) (_ : Order.IsDirectedComplete P)
        (η : C(X, WithScott P)), IsSobrification X (WithScott P) η := by
  rfl

/-! ### Bounded sobriety, down-linearity, and `(DL-sup)` -/

/-- A topological space `X` is *bounded-sober* if it is `T0` and every nonempty irreducible
closed subset that is upper-bounded in the specialization order (`F ⊆ closure {a}` for some
`a : X`) is the closure of a point (Section 3, `lmc-zhao-xu_version_3.tex:212`). -/
def IsBoundedSober (X : Type u) [TopologicalSpace X] : Prop :=
  T0Space X ∧
    ∀ F : IrreducibleCloseds X,
      (∃ a : X, (F : Set X) ⊆ closure ({a} : Set X)) →
        ∃ x : X, (F : Set X) = closure ({x} : Set X)

theorem isBoundedSober_def (X : Type u) [TopologicalSpace X] :
    IsBoundedSober X =
      (T0Space X ∧
        ∀ F : IrreducibleCloseds X,
          (∃ a : X, (F : Set X) ⊆ closure ({a} : Set X)) →
            ∃ x : X, (F : Set X) = closure ({x} : Set X)) := by
  rfl

@[simp]
theorem isBoundedSober_iff {X : Type u} [TopologicalSpace X] :
    IsBoundedSober X ↔
      T0Space X ∧
        ∀ F : IrreducibleCloseds X,
          (∃ a : X, (F : Set X) ⊆ closure ({a} : Set X)) →
            ∃ x : X, (F : Set X) = closure ({x} : Set X) := by
  rfl

/-- An element `a` of a poset `P` is *down-linear* if its principal lower set `Iic a` is a
chain (Definition 3.3, `lmc-zhao-xu_version_3.tex:238-239`). -/
def IsDownLinear {P : Type u} [Preorder P] (a : P) : Prop :=
  IsChain (· ≤ ·) (Set.Iic a)

theorem isDownLinear_def {P : Type u} [Preorder P] (a : P) :
    IsDownLinear a = IsChain (· ≤ ·) (Set.Iic a) := by
  rfl

@[simp]
theorem isDownLinear_iff {P : Type u} [Preorder P] {a : P} :
    IsDownLinear a ↔ IsChain (· ≤ ·) (Set.Iic a) := by
  rfl

/-- Condition `(DL-sup)` of Theorem 3.5 (`lmc-zhao-xu_version_3.tex:265-271`): every proper
nonempty irreducible Scott closed subset `F` of `P` is either a down-linear element of
`IrreducibleCloseds (WithScott P)` or the supremum of a nonempty directed set of down-linear
elements of `IrreducibleCloseds (WithScott P)`. -/
def SatisfiesDLSup (P : Type u) [PartialOrder P] : Prop :=
  ∀ F : IrreducibleCloseds (WithScott P), (F : Set (WithScott P)) ≠ Set.univ →
    IsDownLinear F ∨
      ∃ D : Set (IrreducibleCloseds (WithScott P)),
        D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ (∀ G ∈ D, IsDownLinear G) ∧ IsLUB D F

theorem satisfiesDLSup_def (P : Type u) [PartialOrder P] :
    SatisfiesDLSup P =
      (∀ F : IrreducibleCloseds (WithScott P), (F : Set (WithScott P)) ≠ Set.univ →
        IsDownLinear F ∨
          ∃ D : Set (IrreducibleCloseds (WithScott P)),
            D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ (∀ G ∈ D, IsDownLinear G) ∧ IsLUB D F) := by
  rfl

@[simp]
theorem satisfiesDLSup_iff {P : Type u} [PartialOrder P] :
    SatisfiesDLSup P ↔
      ∀ F : IrreducibleCloseds (WithScott P), (F : Set (WithScott P)) ≠ Set.univ →
        IsDownLinear F ∨
          ∃ D : Set (IrreducibleCloseds (WithScott P)),
            D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ (∀ G ∈ D, IsDownLinear G) ∧ IsLUB D F := by
  rfl

/-! ### Quasicontinuous elements, beneath relation, C-compact elements, and property M -/

/-- An element `x` of a poset `P` is *quasicontinuous* if the principal lower set `Iic x`
is a quasicontinuous poset (Section 3, `lmc-zhao-xu_version_3.tex:338`). -/
def IsQuasicontinuousElement {P : Type u} [Preorder P] (x : P) : Prop :=
  Order.IsQuasicontinuous (Set.Iic x)

theorem isQuasicontinuousElement_def {P : Type u} [Preorder P] (x : P) :
    IsQuasicontinuousElement x = Order.IsQuasicontinuous (Set.Iic x) := by
  rfl

@[simp]
theorem isQuasicontinuousElement_iff {P : Type u} [Preorder P] {x : P} :
    IsQuasicontinuousElement x ↔ Order.IsQuasicontinuous (Set.Iic x) := by
  rfl

/-- An element `x` of a poset `L` is *beneath* `y` (`x ≺ y`) if for every nonempty Scott closed
subset `S ⊆ L` whose supremum `u` exists, `y ≤ u` implies `x ∈ S`
(Definition 3.12, `lmc-zhao-xu_version_3.tex:414-417`). -/
def IsBeneath {L : Type u} [Preorder L] (x y : L) : Prop :=
  ∀ ⦃S : Set L⦄ ⦃u : L⦄, S.Nonempty → IsLowerSet S → DirSupClosed S → IsLUB S u → y ≤ u → x ∈ S

theorem isBeneath_def {L : Type u} [Preorder L] (x y : L) :
    IsBeneath x y =
      (∀ ⦃S : Set L⦄ ⦃u : L⦄,
        S.Nonempty → IsLowerSet S → DirSupClosed S → IsLUB S u → y ≤ u → x ∈ S) := by
  rfl

@[simp]
theorem isBeneath_iff {L : Type u} [Preorder L] {x y : L} :
    IsBeneath x y ↔
      ∀ ⦃S : Set L⦄ ⦃u : L⦄,
        S.Nonempty → IsLowerSet S → DirSupClosed S → IsLUB S u → y ≤ u → x ∈ S := by
  rfl

/-- An element `x` of a poset `L` is *C-compact* if `IsBeneath x x`
(Definition 3.12, `lmc-zhao-xu_version_3.tex:418`). -/
def IsCCompact {L : Type u} [Preorder L] (x : L) : Prop :=
  IsBeneath x x

theorem isCCompact_def {L : Type u} [Preorder L] (x : L) :
    IsCCompact x = IsBeneath x x := by
  rfl

@[simp]
theorem isCCompact_iff {L : Type u} [Preorder L] {x : L} :
    IsCCompact x ↔ IsBeneath x x := by
  rfl

/-- The set `κ(L)` of all C-compact elements of a poset `L`
(Definition 3.12, `lmc-zhao-xu_version_3.tex:419`). -/
def cCompactSet (L : Type u) [Preorder L] : Set L :=
  {x : L | IsCCompact x}

theorem cCompactSet_def (L : Type u) [Preorder L] :
    cCompactSet L = {x : L | IsCCompact x} := by
  rfl

@[simp]
theorem mem_cCompactSet_iff {L : Type u} [Preorder L] {x : L} :
    x ∈ cCompactSet L ↔ IsCCompact x := by
  rfl

/-- The set `mub(A)` of minimal upper bounds of a subset `A` of a poset `P`
(Section 3, `lmc-zhao-xu_version_3.tex:423`). -/
def mubSet {P : Type u} [Preorder P] (A : Set P) : Set P :=
  {y : P | Minimal (· ∈ upperBounds A) y}

theorem mubSet_def {P : Type u} [Preorder P] (A : Set P) :
    mubSet A = {y : P | Minimal (· ∈ upperBounds A) y} := by
  rfl

@[simp]
theorem mem_mubSet_iff {P : Type u} [Preorder P] {A : Set P} {y : P} :
    y ∈ mubSet A ↔ Minimal (· ∈ upperBounds A) y := by
  rfl

/-- `mub(A)` is *complete* if every upper bound of `A` lies above some element of `mub(A)`
(Section 3, `lmc-zhao-xu_version_3.tex:423`). -/
def IsMubComplete {P : Type u} [Preorder P] (A : Set P) : Prop :=
  ∀ x ∈ upperBounds A, ∃ y ∈ mubSet A, y ≤ x

theorem isMubComplete_def {P : Type u} [Preorder P] (A : Set P) :
    IsMubComplete A = (∀ x ∈ upperBounds A, ∃ y ∈ mubSet A, y ≤ x) := by
  rfl

@[simp]
theorem isMubComplete_iff {P : Type u} [Preorder P] {A : Set P} :
    IsMubComplete A ↔ ∀ x ∈ upperBounds A, ∃ y ∈ mubSet A, y ≤ x := by
  rfl

/-- Property `m`: for every finite subset `A ⊆ P`, `mub(A)` is complete
(Section 3, `lmc-zhao-xu_version_3.tex:425`). -/
def HasPropertyLittleM (P : Type u) [Preorder P] : Prop :=
  ∀ A : Set P, A.Finite → IsMubComplete A

theorem hasPropertyLittleM_def (P : Type u) [Preorder P] :
    HasPropertyLittleM P = (∀ A : Set P, A.Finite → IsMubComplete A) := by
  rfl

@[simp]
theorem hasPropertyLittleM_iff {P : Type u} [Preorder P] :
    HasPropertyLittleM P ↔ ∀ A : Set P, A.Finite → IsMubComplete A := by
  rfl

/-- Property `M`: property `m` together with finiteness of `mub(A)` for every finite `A ⊆ P`
(Section 3, `lmc-zhao-xu_version_3.tex:427`). -/
def HasPropertyM (P : Type u) [Preorder P] : Prop :=
  HasPropertyLittleM P ∧ ∀ A : Set P, A.Finite → (mubSet A).Finite

theorem hasPropertyM_def (P : Type u) [Preorder P] :
    HasPropertyM P = (HasPropertyLittleM P ∧ ∀ A : Set P, A.Finite → (mubSet A).Finite) := by
  rfl

@[simp]
theorem hasPropertyM_iff {P : Type u} [Preorder P] :
    HasPropertyM P ↔ HasPropertyLittleM P ∧ ∀ A : Set P, A.Finite → (mubSet A).Finite := by
  rfl

/-! ### Appendix definitions: `T_D` spaces, irreducibility, strong irreducibility, `C`-lattices -/

/-- A topological space `X` is a `$T_D$ space` if the derived set `closure {x} \ {x}` of every
point `x : X` is closed (Appendix, `lmc-zhao-xu_version_3.tex:547`). -/
def IsTDSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, IsClosed (closure ({x} : Set X) \ {x})

theorem isTDSpace_def (X : Type u) [TopologicalSpace X] :
    IsTDSpace X = (∀ x : X, IsClosed (closure ({x} : Set X) \ {x})) := by
  rfl

@[simp]
theorem isTDSpace_iff {X : Type u} [TopologicalSpace X] :
    IsTDSpace X ↔ ∀ x : X, IsClosed (closure ({x} : Set X) \ {x}) := by
  rfl

/-- An element `a` of a complete lattice `L` is *lattice-irreducible* if it cannot be expressed
as the supremum of finitely many elements strictly less than `a`
(Appendix, `lmc-zhao-xu_version_3.tex:538`). -/
def IsLatticeIrreducible {L : Type u} [CompleteLattice L] (a : L) : Prop :=
  ∀ F : Set L, F.Finite → (∀ b ∈ F, b < a) → sSup F ≠ a

theorem isLatticeIrreducible_def {L : Type u} [CompleteLattice L] (a : L) :
    IsLatticeIrreducible a = (∀ F : Set L, F.Finite → (∀ b ∈ F, b < a) → sSup F ≠ a) := by
  rfl

@[simp]
theorem isLatticeIrreducible_iff {L : Type u} [CompleteLattice L] {a : L} :
    IsLatticeIrreducible a ↔ ∀ F : Set L, F.Finite → (∀ b ∈ F, b < a) → sSup F ≠ a := by
  rfl

/-- An element `a` of a complete lattice `L` is *strongly irreducible* if it cannot be expressed
as the supremum of any set of elements strictly less than `a`
(Appendix, `lmc-zhao-xu_version_3.tex:538`). -/
def IsStronglyIrreducible {L : Type u} [CompleteLattice L] (a : L) : Prop :=
  ∀ S : Set L, (∀ b ∈ S, b < a) → sSup S ≠ a

theorem isStronglyIrreducible_def {L : Type u} [CompleteLattice L] (a : L) :
    IsStronglyIrreducible a = (∀ S : Set L, (∀ b ∈ S, b < a) → sSup S ≠ a) := by
  rfl

@[simp]
theorem isStronglyIrreducible_iff {L : Type u} [CompleteLattice L] {a : L} :
    IsStronglyIrreducible a ↔ ∀ S : Set L, (∀ b ∈ S, b < a) → sSup S ≠ a := by
  rfl

/-- A complete lattice `L` is a `C-lattice` if it is order-isomorphic to the closed-set lattice
`Closeds X` of some topological space `X` (Appendix, `lmc-zhao-xu_version_3.tex:537`). -/
def IsCLattice (L : Type u) [CompleteLattice L] : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X), Nonempty (L ≃o Closeds X)

theorem isCLattice_def (L : Type u) [CompleteLattice L] :
    IsCLattice L = (∃ (X : Type u) (_ : TopologicalSpace X), Nonempty (L ≃o Closeds X)) := by
  rfl

@[simp]
theorem isCLattice_iff {L : Type u} [CompleteLattice L] :
    IsCLattice L ↔ ∃ (X : Type u) (_ : TopologicalSpace X), Nonempty (L ≃o Closeds X) := by
  rfl

/-- A *representation base* (Drake–Thron 1965, p. 58) of a `C`-lattice `L` is a join-dense
subset `B ⊆ L` consisting of lattice-irreducible elements. -/
def IsRepresentationBase {L : Type u} [CompleteLattice L] (B : Set L) : Prop :=
  (∀ b ∈ B, IsLatticeIrreducible b) ∧ ∀ a : L, ∃ S ⊆ B, sSup S = a

theorem isRepresentationBase_def {L : Type u} [CompleteLattice L] (B : Set L) :
    IsRepresentationBase B =
      ((∀ b ∈ B, IsLatticeIrreducible b) ∧ ∀ a : L, ∃ S ⊆ B, sSup S = a) := by
  rfl

@[simp]
theorem isRepresentationBase_iff {L : Type u} [CompleteLattice L] {B : Set L} :
    IsRepresentationBase B ↔
      (∀ b ∈ B, IsLatticeIrreducible b) ∧ ∀ a : L, ∃ S ⊆ B, sSup S = a := by
  rfl

/-! ### Basic foundational helpers on `WithScott` -/

/-- `WithScott P` is `T0` for every partial order `P`. -/
theorem t0Space_withScott (P : Type u) [PartialOrder P] : T0Space (WithScott P) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have h1 : y ∈ closure ({x} : Set (WithScott P)) :=
    specializes_iff_mem_closure.mp hxy.specializes
  have h2 : x ∈ closure ({y} : Set (WithScott P)) :=
    specializes_iff_mem_closure.mp hxy.symm.specializes
  rw [Topology.IsScott.closure_singleton, mem_Iic] at h1 h2
  exact le_antisymm h2 h1

/-- Closure of a singleton in `WithScott P` as an `IrreducibleCloseds`. -/
def scottPrincipalClosed {P : Type u} [PartialOrder P] (x : P) :
    IrreducibleCloseds (WithScott P) :=
  ⟨closure ({WithScott.toScott x} : Set (WithScott P)), isIrreducible_singleton.closure,
    isClosed_closure⟩

@[simp]
theorem coe_scottPrincipalClosed {P : Type u} [PartialOrder P] (x : P) :
    (scottPrincipalClosed x : Set (WithScott P)) = Set.Iic (WithScott.toScott x) := by
  simp [scottPrincipalClosed, Topology.IsScott.closure_singleton]

theorem scottPrincipalClosed_le_iff {P : Type u} [PartialOrder P] {x y : P} :
    scottPrincipalClosed x ≤ scottPrincipalClosed y ↔ x ≤ y := by
  change (scottPrincipalClosed x : Set (WithScott P)) ⊆ scottPrincipalClosed y ↔ x ≤ y
  simp only [coe_scottPrincipalClosed, Set.Iic_subset_Iic]
  rfl

theorem scottPrincipalClosed_inj {P : Type u} [PartialOrder P] {x y : P} :
    scottPrincipalClosed x = scottPrincipalClosed y ↔ x = y := by
  constructor
  · intro h
    exact le_antisymm (scottPrincipalClosed_le_iff.mp h.le)
      (scottPrincipalClosed_le_iff.mp h.ge)
  · rintro rfl; rfl

end Papers.arxiv_1709_03700
