module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjan Kumar Bhuniya, Kalyan Hansda, "On
   completely regular and Clifford ordered semigroups", arXiv:1701.01282,
   https://arxiv.org/abs/1701.01282. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_01282.Preliminaries
public import PaperLib.Algebra.Order.OrderedSemigroup.Transversal
public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Order.SupClosed

/-!
# Complete Semilattice Decompositions, $P_f(F)$, Proposition 2.1, and Core Definitions

This module formalizes the second half of Section 2 ("Preliminaries", pp. 3–4, lines 216–283) of
Bhuniya and Hansda, *On completely regular and Clifford ordered semigroups* (`arXiv:1701.01282v1`),
together with the core definitions and subsemigroup predicates used across Sections 3–5:

- Complete semilattice decompositions of ordered semigroups into subsemigroups of type $\tau$
  both via complete semilattice congruences (`IsCompleteSemilatticeOf`) and via indexed
  semilattice partitions (`HasIndexedCompleteSemilatticeDecomposition`), with their equivalence
  (`isCompleteSemilatticeOf_iff_hasIndexedCompleteSemilatticeDecomposition`).
- Semilattice ordered semigroups (`IsSemilatticeOrderedSemigroup`), the ordered semigroup $P_f(F)$
  of nonempty finite subsets of a semigroup $F$ (`FiniteSubsets`), and Proposition 2.1 (`prop_2_1`,
  universal mapping property of $P_f(F)$).
- Core definitions for Sections 3, 4, and 5: `IsGroupSemigroup`,
  `IsLeftGroupLikeOrderedSemigroup`, `IsRightGroupLikeOrderedSemigroup`, `AreHCommutative`,
  `IsHCommutativeOrderedSemigroup`, `IsCompletelyOrderedRegular`, `completelyRegularElements`,
  `IsCompletelyRegularSemigroup`, `idempotentGroupComponent`, `IsGroupLikeSubsemigroup`,
  `IsCompletelySimpleOrderedSemigroup`, `IsCompletelySimpleSubsemigroup`,
  `IsLeftCliffordOrderedSemigroup`, `IsRightCliffordOrderedSemigroup`,
  `IsLeftGroupLikeSubsemigroup`, and `IsRightGroupLikeSubsemigroup`.
-/

@[expose] public section

namespace Papers.arxiv_1701_01282

open PaperLib PaperLib.OrderedSemigroup

universe u

section CompleteSemilatticeDecompositions

/-- A subset $T \subseteq S$ is a *subsemigroup of type $P$* if $T$ is closed under multiplication
and satisfies the property $P$ (Section 2, p. 3). -/
def IsSubsemigroupOfType {S : Type*} [Mul S] (P : Set S → Prop) (T : Set S) : Prop :=
  (∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a * b ∈ T) ∧ P T

theorem isSubsemigroupOfType_def {S : Type*} [Mul S] (P : Set S → Prop) (T : Set S) :
    IsSubsemigroupOfType P T = ((∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a * b ∈ T) ∧ P T) :=
  rfl

@[simp, grind =]
theorem isSubsemigroupOfType_iff {S : Type*} [Mul S] {P : Set S → Prop} {T : Set S} :
    IsSubsemigroupOfType P T ↔ (∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a * b ∈ T) ∧ P T :=
  Iff.rfl

/-- An ordered semigroup $S$ is a *complete semilattice of subsemigroups of type $P$* if there
exists a complete semilattice congruence $\rho$ on $S$ such that every congruence class $(x)_\rho$
is a subsemigroup of $S$ of type $P$ (Section 2, p. 3, lines 216–219). -/
def IsCompleteSemilatticeOf {S : Type*} [Mul S] [LE S] (P : Set S → Prop) : Prop :=
  ∃ r : S → S → Prop,
    IsCompleteSemilatticeCongruence r ∧ ∀ x : S, IsSubsemigroupOfType P (relClass r x)

theorem isCompleteSemilatticeOf_def {S : Type*} [Mul S] [LE S] (P : Set S → Prop) :
    IsCompleteSemilatticeOf P =
      ∃ r : S → S → Prop,
        IsCompleteSemilatticeCongruence r ∧ ∀ x : S, IsSubsemigroupOfType P (relClass r x) :=
  rfl

@[simp, grind =]
theorem isCompleteSemilatticeOf_iff {S : Type*} [Mul S] [LE S] {P : Set S → Prop} :
    IsCompleteSemilatticeOf P ↔
      ∃ r : S → S → Prop,
        IsCompleteSemilatticeCongruence r ∧ ∀ x : S, IsSubsemigroupOfType P (relClass r x) :=
  Iff.rfl

/-- A commutative idempotent semigroup (semilattice in the algebraic sense of Section 2,
lines 219–237). -/
class IsAlgebraicSemilattice (Y : Type*) [Semigroup Y] : Prop where
  idem : ∀ α : Y, α * α = α
  comm : ∀ α β : Y, α * β = β * α

/-- The semilattice partial order $\alpha \preceq \beta \iff \alpha = \alpha \beta$ on an
algebraic semilattice $Y$ (Section 2, lines 233–236). -/
def semilatticeLE {Y : Type*} [Semigroup Y] (α β : Y) : Prop :=
  α = α * β

theorem semilatticeLE_def {Y : Type*} [Semigroup Y] (α β : Y) :
    semilatticeLE α β = (α = α * β) :=
  rfl

@[simp, grind =]
theorem semilatticeLE_iff {Y : Type*} [Semigroup Y] {α β : Y} :
    semilatticeLE α β ↔ α = α * β :=
  Iff.rfl

/-- Indexed family formulation of a complete semilattice decomposition of $S$ into subsemigroups
$\{S_\alpha\}_{\alpha \in Y}$ of type $P$ (Kehayopulu [Ke1990]; Section 2, lines 219–237):
(1) $S_\alpha \cap S_\beta = \emptyset$ for $\alpha \neq \beta$,
(2) $S = \bigcup_{\alpha \in Y} S_\alpha$,
(3) $S_\alpha S_\beta \subseteq S_{\alpha \beta}$,
(4) $S_\beta \cap (S_\alpha] \neq \emptyset \implies \beta \preceq \alpha$. -/
def HasIndexedCompleteSemilatticeDecomposition {S : Type u} [Mul S] [LE S]
    (P : Set S → Prop) : Prop :=
  ∃ (Y : Type u) (_ : Semigroup Y) (_ : IsAlgebraicSemilattice Y) (comp : Y → Set S),
    (∀ α : Y, (comp α).Nonempty ∧ IsSubsemigroupOfType P (comp α)) ∧
    (∀ α β : Y, α ≠ β → comp α ∩ comp β = ∅) ∧
    (⋃ α : Y, comp α) = Set.univ ∧
    (∀ α β : Y, setMul (comp α) (comp β) ⊆ comp (α * β)) ∧
    (∀ α β : Y, (comp β ∩ downClosure (comp α)).Nonempty → semilatticeLE β α)

theorem hasIndexedCompleteSemilatticeDecomposition_def {S : Type u} [Mul S] [LE S]
    (P : Set S → Prop) :
    HasIndexedCompleteSemilatticeDecomposition P =
      ∃ (Y : Type u) (_ : Semigroup Y) (_ : IsAlgebraicSemilattice Y) (comp : Y → Set S),
        (∀ α : Y, (comp α).Nonempty ∧ IsSubsemigroupOfType P (comp α)) ∧
        (∀ α β : Y, α ≠ β → comp α ∩ comp β = ∅) ∧
        (⋃ α : Y, comp α) = Set.univ ∧
        (∀ α β : Y, setMul (comp α) (comp β) ⊆ comp (α * β)) ∧
        (∀ α β : Y, (comp β ∩ downClosure (comp α)).Nonempty → semilatticeLE β α) :=
  rfl

/-- Equivalence between the complete semilattice congruence definition and the indexed semilattice
family definition of a complete semilattice of subsemigroups of type $P$ (Section 2,
lines 216–237). -/
theorem isCompleteSemilatticeOf_iff_hasIndexedCompleteSemilatticeDecomposition
    {S : Type u} [Semigroup S] [LE S] (P : Set S → Prop) :
    IsCompleteSemilatticeOf P ↔ HasIndexedCompleteSemilatticeDecomposition P := by
  constructor
  · rintro ⟨r, hr, hP⟩
    let s : Setoid S := ⟨r, hr.isCongruence.equivalence⟩
    let Y := Quotient s
    let instMulY : Mul Y :=
      ⟨Quotient.lift₂ (fun a b : S ↦ Quotient.mk s (a * b))
        (fun a₁ b₁ a₂ b₂ ha hb ↦ Quotient.sound (hr.isCongruence.mul ha hb))⟩
    let instSemiY : Semigroup Y :=
      { toMul := instMulY
        mul_assoc := fun α β γ ↦ by
           refine Quotient.inductionOn₃ α β γ fun a b c ↦ ?_
           exact congrArg (Quotient.mk s) (mul_assoc a b c) }
    have hAlg : @IsAlgebraicSemilattice Y instSemiY :=
      { idem := fun α ↦ Quotient.inductionOn α fun a ↦
          Quotient.sound (hr.isCongruence.symm (hr.1.idem a))
        comm := fun α β ↦ Quotient.inductionOn₂ α β fun a b ↦
          Quotient.sound (hr.1.comm a b) }
    let comp : Y → Set S :=
      Quotient.lift (fun a : S ↦ relClass r a)
        (fun a b hab ↦ (relClass_eq_iff hr.isCongruence.equivalence).mpr hab)
    refine ⟨Y, instSemiY, hAlg, comp, ?_, ?_, ?_, ?_, ?_⟩
    · intro α
      refine Quotient.inductionOn α fun a ↦ ?_
      exact ⟨⟨a, hr.isCongruence.refl a⟩, hP a⟩
    · intro α β
      refine Quotient.inductionOn₂ α β fun a b hne ↦ ?_
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hax hbx
      apply hne
      exact @Quotient.sound S s a b (hr.isCongruence.trans hax (hr.isCongruence.symm hbx))
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨Quotient.mk s x, hr.isCongruence.refl x⟩
    · intro α β
      refine Quotient.inductionOn₂ α β fun a b ↦ ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact hr.isCongruence.mul hx hy
    · intro α β
      refine Quotient.inductionOn₂ α β fun a b ↦ ?_
      rintro ⟨x, hbx, y, hay, hxy⟩
      change Quotient.mk s b = Quotient.mk s (b * a)
      apply @Quotient.sound S s
      have h1 : r x (x * y) := hr.complete hxy
      have h2 : r (x * y) (b * a) :=
        hr.isCongruence.mul (hr.isCongruence.symm hbx) (hr.isCongruence.symm hay)
      exact hr.isCongruence.trans hbx (hr.isCongruence.trans h1 h2)
  · rintro ⟨Y, instSemiY, hAlg, comp, hcomp, hdisj, huniv, hmul, hord⟩
    have hex : ∀ x : S, ∃ α : Y, x ∈ comp α := by
      intro x
      have hx : x ∈ ⋃ α : Y, comp α := huniv.symm ▸ trivial
      exact Set.mem_iUnion.mp hx
    have huniq : ∀ {x : S} {α β : Y}, x ∈ comp α → x ∈ comp β → α = β := by
      intro x α β hα hβ
      by_contra hne
      have hempty := hdisj α β hne
      have hx : x ∈ comp α ∩ comp β := ⟨hα, hβ⟩
      rw [hempty] at hx
      exact hx
    let r : S → S → Prop := fun a b ↦ ∃ α : Y, a ∈ comp α ∧ b ∈ comp α
    have hEqv : Equivalence r := by
      refine ⟨fun a ↦ let ⟨α, hα⟩ := hex a; ⟨α, hα, hα⟩,
        fun ⟨α, ha, hb⟩ ↦ ⟨α, hb, ha⟩,
        fun ⟨α, ha, hb⟩ ⟨β, hb', hc⟩ ↦ ?_⟩
      have hαβ := huniq hb hb'
      exact ⟨α, ha, hαβ ▸ hc⟩
    have hL : IsLeftCongruence r := by
      refine ⟨hEqv, fun a b c ⟨α, ha, hb⟩ ↦ ?_⟩
      obtain ⟨γ, hγ⟩ := hex c
      exact ⟨γ * α, hmul γ α ⟨c, hγ, a, ha, rfl⟩, hmul γ α ⟨c, hγ, b, hb, rfl⟩⟩
    have hR : IsRightCongruence r := by
      refine ⟨hEqv, fun a b c ⟨α, ha, hb⟩ ↦ ?_⟩
      obtain ⟨γ, hγ⟩ := hex c
      exact ⟨α * γ, hmul α γ ⟨a, ha, c, hγ, rfl⟩, hmul α γ ⟨b, hb, c, hγ, rfl⟩⟩
    have hSemi : IsSemilatticeCongruence r := by
      refine ⟨⟨hL, hR⟩, fun a ↦ ?_, fun a b ↦ ?_⟩
      · obtain ⟨α, ha⟩ := hex a
        have ha2 : a * a ∈ comp (α * α) := hmul α α ⟨a, ha, a, ha, rfl⟩
        rw [hAlg.idem α] at ha2
        exact ⟨α, ha, ha2⟩
      · obtain ⟨α, ha⟩ := hex a
        obtain ⟨β, hb⟩ := hex b
        have hab : a * b ∈ comp (α * β) := hmul α β ⟨a, ha, b, hb, rfl⟩
        have hba : b * a ∈ comp (β * α) := hmul β α ⟨b, hb, a, ha, rfl⟩
        rw [hAlg.comm β α] at hba
        exact ⟨α * β, hab, hba⟩
    have hComp : IsCompleteSemilatticeCongruence r := by
      refine ⟨hSemi, fun a b hab ↦ ?_⟩
      obtain ⟨β, ha⟩ := hex a
      obtain ⟨α, hb⟩ := hex b
      have hle : semilatticeLE β α := hord α β ⟨a, ha, b, hb, hab⟩
      have hab_mem : a * b ∈ comp (β * α) := hmul β α ⟨a, ha, b, hb, rfl⟩
      rw [← hle] at hab_mem
      exact ⟨β, ha, hab_mem⟩
    refine ⟨r, hComp, fun x ↦ ?_⟩
    obtain ⟨α, hx⟩ := hex x
    have heq_comp : relClass r x = comp α := by
      ext y
      simp only [mem_relClass_iff, r]
      constructor
      · rintro ⟨β, hxβ, hyβ⟩
        rwa [huniq hx hxβ]
      · intro hy
        exact ⟨α, hx, hy⟩
    rw [heq_comp]
    exact (hcomp α).2

end CompleteSemilatticeDecompositions

section SemilatticeOrderedSemigroupsAndFiniteSubsets

/-- An ordered semigroup $(S, \cdot, \leq)$ is a *semilattice ordered semigroup* if it is a
join-semilattice in which multiplication distributes over binary joins:
$a (b \vee c) = a b \vee a c$ and $(a \vee b) c = a c \vee b c$ (Section 2, lines 239–243). -/
class IsSemilatticeOrderedSemigroup (S : Type*) [Semigroup S] [SemilatticeSup S] : Prop where
  mul_sup : ∀ a b c : S, a * (b ⊔ c) = a * b ⊔ a * c
  sup_mul : ∀ a b c : S, (a ⊔ b) * c = a * c ⊔ b * c

instance (priority := 100) IsSemilatticeOrderedSemigroup.toMulLeftMono (S : Type*) [Semigroup S]
    [SemilatticeSup S] [IsSemilatticeOrderedSemigroup S] : MulLeftMono S where
  elim a b c hbc := by
    have h : b ⊔ c = c := sup_eq_right.mpr hbc
    have hmul := IsSemilatticeOrderedSemigroup.mul_sup a b c
    rw [h] at hmul
    exact sup_eq_right.mp hmul.symm

instance (priority := 100) IsSemilatticeOrderedSemigroup.toMulRightMono (S : Type*) [Semigroup S]
    [SemilatticeSup S] [IsSemilatticeOrderedSemigroup S] : MulRightMono S where
  elim a b c hbc := by
    have h : b ⊔ c = c := sup_eq_right.mpr hbc
    have hmul := IsSemilatticeOrderedSemigroup.sup_mul b c a
    rw [h] at hmul
    exact sup_eq_right.mp hmul.symm

/-- For a semigroup $F$, $P_f(F)$ (`FiniteSubsets F`) is the carrier of all nonempty finite
subsets of $F$ (Section 2, lines 244–250; nonemptiness excludes the absorbing zero element
$\emptyset$ in accordance with the standing assumption on p. 2, line 161). -/
def FiniteSubsets (F : Type*) :=
  {A : Finset F // A.Nonempty}

namespace FiniteSubsets

/-- Extensionality for `FiniteSubsets F`. -/
@[ext]
theorem ext {F : Type*} {A B : FiniteSubsets F} (h : A.1 = B.1) : A = B :=
  Subtype.ext h

instance {F : Type*} : PartialOrder (FiniteSubsets F) :=
  Subtype.partialOrder _

@[simp, grind =]
theorem le_iff {F : Type*} {A B : FiniteSubsets F} : A ≤ B ↔ A.1 ⊆ B.1 :=
  Iff.rfl

instance {F : Type*} [DecidableEq F] : SemilatticeSup (FiniteSubsets F) where
  sup A B := ⟨A.1 ∪ B.1, A.2.mono Finset.subset_union_left⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ h₁ h₂ := Finset.union_subset h₁ h₂

@[simp]
theorem coe_sup {F : Type*} [DecidableEq F] (A B : FiniteSubsets F) :
    (A ⊔ B).1 = A.1 ∪ B.1 :=
  rfl

section Semigroup

variable {F : Type*} [Semigroup F]

/-- Pointwise multiplication $A \cdot B = \{a b \mid a \in A,\, b \in B\}$ on `FiniteSubsets F`
(defined classically via `Finset.biUnion` so no extra `[DecidableEq F]` binder is required). -/
noncomputable instance : Mul (FiniteSubsets F) where
  mul A B := by
    classical
    exact ⟨A.1.biUnion fun a ↦ B.1.image fun b ↦ a * b, by
      obtain ⟨a, ha⟩ := A.2
      obtain ⟨b, hb⟩ := B.2
      exact ⟨a * b, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩⟩⟩

@[simp, grind =]
theorem mem_mul_iff {A B : FiniteSubsets F} {z : F} :
    z ∈ (A * B).1 ↔ ∃ a ∈ A.1, ∃ b ∈ B.1, a * b = z := by
  classical
  change z ∈ A.1.biUnion (fun a ↦ B.1.image fun b ↦ a * b) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_image]

noncomputable instance : Semigroup (FiniteSubsets F) where
  mul_assoc A B C := by
    ext z
    simp only [mem_mul_iff]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, (mul_assoc a b c).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, mul_assoc a b c⟩

instance : MulLeftMono (FiniteSubsets F) where
  elim A B C hBC _ hz := by
    rcases mem_mul_iff.mp hz with ⟨a, ha, b, hb, rfl⟩
    exact mem_mul_iff.mpr ⟨a, ha, b, hBC hb, rfl⟩

instance : MulRightMono (FiniteSubsets F) where
  elim A B C hBC _ hz := by
    rcases mem_mul_iff.mp hz with ⟨b, hb, a, ha, rfl⟩
    exact mem_mul_iff.mpr ⟨b, hBC hb, a, ha, rfl⟩

instance [DecidableEq F] : IsSemilatticeOrderedSemigroup (FiniteSubsets F) where
  mul_sup A B C := by
    ext z
    simp only [coe_sup, Finset.mem_union, mem_mul_iff]
    constructor
    · rintro ⟨a, ha, b, hb | hc, rfl⟩
      · exact Or.inl ⟨a, ha, b, hb, rfl⟩
      · exact Or.inr ⟨a, ha, b, hc, rfl⟩
    · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
      · exact ⟨a, ha, b, Or.inl hb, rfl⟩
      · exact ⟨a, ha, c, Or.inr hc, rfl⟩
  sup_mul A B C := by
    ext z
    simp only [coe_sup, Finset.mem_union, mem_mul_iff]
    constructor
    · rintro ⟨a, ha | hb, c, hc, rfl⟩
      · exact Or.inl ⟨a, ha, c, hc, rfl⟩
      · exact Or.inr ⟨a, hb, c, hc, rfl⟩
    · rintro (⟨a, ha, c, hc, rfl⟩ | ⟨b, hb, c, hc, rfl⟩)
      · exact ⟨a, Or.inl ha, c, hc, rfl⟩
      · exact ⟨b, Or.inr hb, c, hc, rfl⟩

end Semigroup

/-- The singleton nonempty finite subset $\{x\} \in P_f(F)$. -/
def singleton {F : Type*} (x : F) : FiniteSubsets F :=
  ⟨{x}, Finset.singleton_nonempty x⟩

@[simp]
theorem coe_singleton {F : Type*} (x : F) :
    (singleton x).1 = {x} :=
  rfl

theorem mem_singleton_iff {F : Type*} {x y : F} :
    y ∈ (singleton x).1 ↔ y = x :=
  Finset.mem_singleton

@[simp]
theorem singleton_mul_singleton {F : Type*} [Semigroup F] (x y : F) :
    singleton x * singleton y = singleton (x * y) := by
  ext z
  simp only [mem_mul_iff, coe_singleton, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl, b, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨x, rfl, y, rfl, rfl⟩

/-- The singleton embedding $l : F \to P_f(F)$, $l(x) = \{x\}$ (Section 2, line 265). -/
def singletonHom (F : Type*) [Semigroup F] : F →ₙ* FiniteSubsets F where
  toFun := singleton
  map_mul' x y := (singleton_mul_singleton x y).symm

@[simp]
theorem coe_singletonHom {F : Type*} [Semigroup F] (x : F) :
    (singletonHom F x).1 = {x} :=
  rfl

theorem mem_singletonHom_iff {F : Type*} [Semigroup F] {x y : F} :
    y ∈ (singletonHom F x).1 ↔ y = x :=
  Finset.mem_singleton

end FiniteSubsets

theorem sup'_mul_sup' {F S : Type*} [Semigroup F] [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (f : F →ₙ* S) (A B : FiniteSubsets F) :
    (A * B).1.sup' (A * B).2 f = A.1.sup' A.2 f * B.1.sup' B.2 f := by
  classical
  have h_sup_mul : ∀ (s : Finset F) (hs : s.Nonempty) (g : F → S) (c : S),
      s.sup' hs g * c = s.sup' hs (fun a ↦ g a * c) := by
    intro s hs g c
    induction s using Finset.cons_induction with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | cons a s has ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simp
      · rw [Finset.sup'_cons hs', Finset.sup'_cons hs', IsSemilatticeOrderedSemigroup.sup_mul,
          ih hs']
  have h_mul_sup : ∀ (c : S) (t : Finset F) (ht : t.Nonempty) (g : F → S),
      c * t.sup' ht g = t.sup' ht (fun b ↦ c * g b) := by
    intro c t ht g
    induction t using Finset.cons_induction with
    | empty => exact (Finset.not_nonempty_empty ht).elim
    | cons b t hbt ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht'
      · simp
      · rw [Finset.sup'_cons ht', Finset.sup'_cons ht', IsSemilatticeOrderedSemigroup.mul_sup,
          ih ht']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le (A * B).2 f fun z hz ↦ ?_
    rcases FiniteSubsets.mem_mul_iff.mp hz with ⟨a, ha, b, hb, rfl⟩
    rw [map_mul]
    exact mul_le_mul' (Finset.le_sup' f ha) (Finset.le_sup' f hb)
  · rw [h_sup_mul A.1 A.2 f (B.1.sup' B.2 f)]
    refine Finset.sup'_le A.2 _ fun a ha ↦ ?_
    rw [h_mul_sup (f a) B.1 B.2 f]
    refine Finset.sup'_le B.2 _ fun b hb ↦ ?_
    rw [← map_mul]
    exact Finset.le_sup' f (FiniteSubsets.mem_mul_iff.mpr ⟨a, ha, b, hb, rfl⟩)

/-- The canonical lift $\phi : P_f(F) \to S$, $\phi(A) = \bigvee_{a \in A} f(a)$ of a semigroup
homomorphism $f : F \to S$ into a semilattice ordered semigroup $S$ (Section 2, proof of
Proposition 2.1, lines 268–275). -/
noncomputable def liftFiniteSubsets {F S : Type*} [Semigroup F] [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (f : F →ₙ* S) :
    OrderSemigroupHom (FiniteSubsets F) S where
  toFun A := A.1.sup' A.2 f
  map_mul' A B := sup'_mul_sup' f A B
  monotone' A _ hAB := Finset.sup'_mono f hAB A.2

@[simp]
theorem liftFiniteSubsets_apply {F S : Type*} [Semigroup F] [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (f : F →ₙ* S) (A : FiniteSubsets F) :
    liftFiniteSubsets f A = A.1.sup' A.2 f :=
  rfl

@[simp]
theorem liftFiniteSubsets_singletonHom {F S : Type*} [Semigroup F] [Semigroup S]
    [SemilatticeSup S] [IsSemilatticeOrderedSemigroup S] (f : F →ₙ* S) (x : F) :
    liftFiniteSubsets f (FiniteSubsets.singletonHom F x) = f x := by
  change (FiniteSubsets.singletonHom F x).1.sup' (FiniteSubsets.singletonHom F x).2 f = f x
  simp only [FiniteSubsets.coe_singletonHom, Finset.sup'_singleton]

/-- **Proposition 2.1** (Section 2, lines 254–275): Let $F$ be a semigroup, $S$ be a semilattice
ordered semigroup, and $f : F \to S$ be a semigroup homomorphism. Then there exists an ordered
semigroup homomorphism $\phi : P_f(F) \to S$ such that $\phi \circ l = f$, where
$l : F \to P_f(F)$ is the singleton embedding $l(x) = \{x\}$. -/
theorem prop_2_1 {F S : Type*} [Semigroup F] [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (f : F →ₙ* S) :
    ∃ ϕ : OrderSemigroupHom (FiniteSubsets F) S,
      ∀ x : F, ϕ (FiniteSubsets.singletonHom F x) = f x :=
  ⟨liftFiniteSubsets f, liftFiniteSubsets_singletonHom f⟩

end SemilatticeOrderedSemigroupsAndFiniteSubsets

section CoreSectionDefinitions

/-- A semigroup $F$ (without order) is a *group* ($t$-simple semigroup, Section 3, lines 285–288)
if the equations $a = x * b$ and $a = b * y$ are solvable in $F$ for all $a, b \in F$. -/
def IsGroupSemigroup (F : Type*) [Semigroup F] : Prop :=
  ∀ a b : F, (∃ x : F, a = x * b) ∧ (∃ y : F, a = b * y)

theorem isGroupSemigroup_def (F : Type*) [Semigroup F] :
    IsGroupSemigroup F = ∀ a b : F, (∃ x : F, a = x * b) ∧ (∃ y : F, a = b * y) :=
  rfl

@[simp, grind =]
theorem isGroupSemigroup_iff {F : Type*} [Semigroup F] :
    IsGroupSemigroup F ↔ ∀ a b : F, (∃ x : F, a = x * b) ∧ (∃ y : F, a = b * y) :=
  Iff.rfl

/-- A regular ordered semigroup $S$ is a *left group-like ordered semigroup* if for all
$a, b \in S$ there exists $x \in S$ such that $a \leq x * b$ (Definition 3.3, lines 329–333). -/
class IsLeftGroupLikeOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] : Prop extends IsRegularOrderedSemigroup S where
  exists_le_mul : ∀ a b : S, ∃ x : S, a ≤ x * b

/-- Every partially ordered group with monotone multiplication is a left group-like ordered
semigroup. -/
instance (priority := 100) isLeftGroupLikeOrderedSemigroup_of_group (G : Type*) [Group G]
    [PartialOrder G] [MulLeftMono G] [MulRightMono G] : IsLeftGroupLikeOrderedSemigroup G where
  toIsRegularOrderedSemigroup := inferInstance
  exists_le_mul a b := ⟨a * b⁻¹, by simp⟩

/-- A regular ordered semigroup $S$ is a *right group-like ordered semigroup* if for all
$a, b \in S$ there exists $y \in S$ such that $a \leq b * y$ (Definition 3.3, lines 334–335). -/
class IsRightGroupLikeOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] : Prop extends IsRegularOrderedSemigroup S where
  exists_le_mul : ∀ a b : S, ∃ y : S, a ≤ b * y

/-- Every partially ordered group with monotone multiplication is a right group-like ordered
semigroup. -/
instance (priority := 100) isRightGroupLikeOrderedSemigroup_of_group (G : Type*) [Group G]
    [PartialOrder G] [MulLeftMono G] [MulRightMono G] : IsRightGroupLikeOrderedSemigroup G where
  toIsRegularOrderedSemigroup := inferInstance
  exists_le_mul a b := ⟨b⁻¹ * a, by simp⟩

/-- Two elements $a, b$ of an ordered semigroup $S$ are *$\mathcal{H}$-commutative* if
$a * b \leq b * x * a$ for some $x \in S$ (Definition 3.12, lines 508–511). -/
def AreHCommutative {S : Type*} [Mul S] [LE S] (a b : S) : Prop :=
  ∃ x : S, a * b ≤ b * x * a

theorem areHCommutative_def {S : Type*} [Mul S] [LE S] (a b : S) :
    AreHCommutative a b = ∃ x : S, a * b ≤ b * x * a :=
  rfl

@[simp, grind =]
theorem areHCommutative_iff {S : Type*} [Mul S] [LE S] {a b : S} :
    AreHCommutative a b ↔ ∃ x : S, a * b ≤ b * x * a :=
  Iff.rfl

/-- An ordered semigroup $S$ is *$\mathcal{H}$-commutative* if every pair of elements $a, b \in S$
is $\mathcal{H}$-commutative (Section 3, lines 512–513). -/
class IsHCommutativeOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] : Prop where
  hComm : ∀ a b : S, AreHCommutative a b

/-- Every partially ordered group with monotone multiplication is $\mathcal{H}$-commutative. -/
instance (priority := 100) isHCommutativeOrderedSemigroup_of_group (G : Type*) [Group G]
    [PartialOrder G] [MulLeftMono G] [MulRightMono G] : IsHCommutativeOrderedSemigroup G where
  hComm a b := ⟨b⁻¹ * a * b * a⁻¹, by simp [mul_assoc]⟩

/-- An element $a$ of an ordered semigroup $S$ is *completely regular* if $a \in (a^2 S a^2]$,
i.e., $a \leq (a * a) * x * (a * a)$ for some $x \in S$ (Definition 4.1, lines 527–530). -/
def IsCompletelyOrderedRegular {S : Type*} [Mul S] [LE S] (a : S) : Prop :=
  ∃ x : S, a ≤ (a * a) * x * (a * a)

theorem isCompletelyOrderedRegular_def {S : Type*} [Mul S] [LE S] (a : S) :
    IsCompletelyOrderedRegular a = ∃ x : S, a ≤ (a * a) * x * (a * a) :=
  rfl

@[simp, grind =]
theorem isCompletelyOrderedRegular_iff {S : Type*} [Mul S] [LE S] {a : S} :
    IsCompletelyOrderedRegular a ↔ ∃ x : S, a ≤ (a * a) * x * (a * a) :=
  Iff.rfl

/-- The set $Gr_\leq(S)$ of all completely regular elements of an ordered semigroup $S$
(Section 4, lines 531–532). -/
def completelyRegularElements (S : Type*) [Mul S] [LE S] : Set S :=
  {a : S | IsCompletelyOrderedRegular a}

theorem completelyRegularElements_def (S : Type*) [Mul S] [LE S] :
    completelyRegularElements S = {a : S | IsCompletelyOrderedRegular a} :=
  rfl

@[simp, grind =]
theorem mem_completelyRegularElements_iff {S : Type*} [Mul S] [LE S] {a : S} :
    a ∈ completelyRegularElements S ↔ IsCompletelyOrderedRegular a :=
  Iff.rfl

/-- A semigroup $F$ (without order) is *completely regular* if $a = a^2 * x * a^2$ for every
$a \in F$ (Section 4, Proposition 4.3, lines 556–574). -/
def IsCompletelyRegularSemigroup (F : Type*) [Semigroup F] : Prop :=
  ∀ a : F, ∃ x : F, a = (a * a) * x * (a * a)

theorem isCompletelyRegularSemigroup_def (F : Type*) [Semigroup F] :
    IsCompletelyRegularSemigroup F = ∀ a : F, ∃ x : F, a = (a * a) * x * (a * a) :=
  rfl

@[simp, grind =]
theorem isCompletelyRegularSemigroup_iff {F : Type*} [Semigroup F] :
    IsCompletelyRegularSemigroup F ↔ ∀ a : F, ∃ x : F, a = (a * a) * x * (a * a) :=
  Iff.rfl

/-- For an element $e \in S$, the subset
$G_e = \{a \in S \mid a \leq e a \wedge a \leq a e \wedge
  \exists z \in S,\, e \leq z a \wedge e \leq a z\}$
(Section 4.2, lines 740–742). -/
def idempotentGroupComponent {S : Type*} [Mul S] [LE S] (e : S) : Set S :=
  {a : S | a ≤ e * a ∧ a ≤ a * e ∧ ∃ z : S, e ≤ z * a ∧ e ≤ a * z}

theorem idempotentGroupComponent_def {S : Type*} [Mul S] [LE S] (e : S) :
    idempotentGroupComponent e =
      {a : S | a ≤ e * a ∧ a ≤ a * e ∧ ∃ z : S, e ≤ z * a ∧ e ≤ a * z} :=
  rfl

@[simp, grind =]
theorem mem_idempotentGroupComponent_iff {S : Type*} [Mul S] [LE S] {e a : S} :
    a ∈ idempotentGroupComponent e ↔
      a ≤ e * a ∧ a ≤ a * e ∧ ∃ z : S, e ≤ z * a ∧ e ≤ a * z :=
  Iff.rfl

/-- A subset $G \subseteq S$ is a *group-like ordered subsemigroup* of $S$ if $G$ is a nonempty
subsemigroup satisfying the group-like property internally in $G$ (Section 4.2, Theorems 4.8
and 4.12). -/
def IsGroupLikeSubsemigroup {S : Type*} [Mul S] [LE S] (G : Set S) : Prop :=
  G.Nonempty ∧
    (∀ ⦃a b : S⦄, a ∈ G → b ∈ G → a * b ∈ G) ∧
    (∀ ⦃a b : S⦄, a ∈ G → b ∈ G → (∃ x ∈ G, a ≤ x * b) ∧ (∃ y ∈ G, a ≤ b * y))

theorem isGroupLikeSubsemigroup_def {S : Type*} [Mul S] [LE S] (G : Set S) :
    IsGroupLikeSubsemigroup G =
      (G.Nonempty ∧
        (∀ ⦃a b : S⦄, a ∈ G → b ∈ G → a * b ∈ G) ∧
        (∀ ⦃a b : S⦄, a ∈ G → b ∈ G → (∃ x ∈ G, a ≤ x * b) ∧ (∃ y ∈ G, a ≤ b * y))) :=
  rfl

@[simp, grind =]
theorem isGroupLikeSubsemigroup_iff {S : Type*} [Mul S] [LE S] {G : Set S} :
    IsGroupLikeSubsemigroup G ↔
      G.Nonempty ∧
        (∀ ⦃a b : S⦄, a ∈ G → b ∈ G → a * b ∈ G) ∧
        (∀ ⦃a b : S⦄, a ∈ G → b ∈ G → (∃ x ∈ G, a ≤ x * b) ∧ (∃ y ∈ G, a ≤ b * y)) :=
  Iff.rfl

/-- An ordered semigroup $S$ is *completely simple* if it is both simple and completely regular
(Section 4.2, Theorem 4.14, lines 858–892). -/
def IsCompletelySimpleOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] : Prop :=
  IsSimpleOrderedSemigroup S ∧ IsCompletelyRegularOrderedSemigroup S

theorem isCompletelySimpleOrderedSemigroup_def (S : Type*) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] :
    IsCompletelySimpleOrderedSemigroup S =
      (IsSimpleOrderedSemigroup S ∧ IsCompletelyRegularOrderedSemigroup S) :=
  rfl

@[simp, grind =]
theorem isCompletelySimpleOrderedSemigroup_iff {S : Type*} [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] :
    IsCompletelySimpleOrderedSemigroup S ↔
      IsSimpleOrderedSemigroup S ∧ IsCompletelyRegularOrderedSemigroup S :=
  Iff.rfl

/-- A subset $J \subseteq S$ is a *completely simple ordered subsemigroup* of $S$ if $J$ is a
nonempty subsemigroup that is internally simple and internally completely regular
(Section 4.2, Theorem 4.14, lines 858–892). -/
def IsCompletelySimpleSubsemigroup {S : Type*} [Mul S] [LE S] (J : Set S) : Prop :=
  J.Nonempty ∧
    (∀ ⦃a b : S⦄, a ∈ J → b ∈ J → a * b ∈ J) ∧
    (∀ ⦃a b : S⦄, a ∈ J → b ∈ J → ∃ x ∈ J, ∃ y ∈ J, a ≤ x * b * y) ∧
    (∀ ⦃a : S⦄, a ∈ J → ∃ x ∈ J, a ≤ (a * a) * x * (a * a))

theorem isCompletelySimpleSubsemigroup_def {S : Type*} [Mul S] [LE S] (J : Set S) :
    IsCompletelySimpleSubsemigroup J =
      (J.Nonempty ∧
        (∀ ⦃a b : S⦄, a ∈ J → b ∈ J → a * b ∈ J) ∧
        (∀ ⦃a b : S⦄, a ∈ J → b ∈ J → ∃ x ∈ J, ∃ y ∈ J, a ≤ x * b * y) ∧
        (∀ ⦃a : S⦄, a ∈ J → ∃ x ∈ J, a ≤ (a * a) * x * (a * a))) :=
  rfl

@[simp, grind =]
theorem isCompletelySimpleSubsemigroup_iff {S : Type*} [Mul S] [LE S] {J : Set S} :
    IsCompletelySimpleSubsemigroup J ↔
      J.Nonempty ∧
        (∀ ⦃a b : S⦄, a ∈ J → b ∈ J → a * b ∈ J) ∧
        (∀ ⦃a b : S⦄, a ∈ J → b ∈ J → ∃ x ∈ J, ∃ y ∈ J, a ≤ x * b * y) ∧
        (∀ ⦃a : S⦄, a ∈ J → ∃ x ∈ J, a ≤ (a * a) * x * (a * a)) :=
  Iff.rfl

/-- A regular ordered semigroup $S$ is a *left Clifford ordered semigroup* if
$(a S] \subseteq (S a]$ for all $a \in S$ (Definition 5.7, lines 1097–1101). -/
class IsLeftCliffordOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] : Prop extends IsRegularOrderedSemigroup S where
  downClosure_mul_subset :
    ∀ a : S, downClosure {z : S | ∃ s : S, z = a * s} ⊆ downClosure {z : S | ∃ s : S, z = s * a}

/-- Every partially ordered group with monotone multiplication is a left Clifford ordered
semigroup. -/
instance (priority := 100) isLeftCliffordOrderedSemigroup_of_group (G : Type*) [Group G]
    [PartialOrder G] [MulLeftMono G] [MulRightMono G] : IsLeftCliffordOrderedSemigroup G where
  toIsRegularOrderedSemigroup := inferInstance
  downClosure_mul_subset a u _ := ⟨u, ⟨u * a⁻¹, by simp⟩, le_rfl⟩

/-- A regular ordered semigroup $S$ is a *right Clifford ordered semigroup* if
$(S a] \subseteq (a S]$ for all $a \in S$ (Section 5.2, lines 1264–1265). -/
class IsRightCliffordOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] : Prop extends IsRegularOrderedSemigroup S where
  downClosure_mul_subset :
    ∀ a : S, downClosure {z : S | ∃ s : S, z = s * a} ⊆ downClosure {z : S | ∃ s : S, z = a * s}

/-- Every partially ordered group with monotone multiplication is a right Clifford ordered
semigroup. -/
instance (priority := 100) isRightCliffordOrderedSemigroup_of_group (G : Type*) [Group G]
    [PartialOrder G] [MulLeftMono G] [MulRightMono G] : IsRightCliffordOrderedSemigroup G where
  toIsRegularOrderedSemigroup := inferInstance
  downClosure_mul_subset a u _ := ⟨u, ⟨a⁻¹ * u, by simp⟩, le_rfl⟩

/-- A subset $L \subseteq S$ is a *left group-like ordered subsemigroup* of $S$ if $L$ is a
nonempty subsemigroup that is internally regular and internally left simple
(Section 5.2, Theorem 5.11, lines 1237–1262). -/
def IsLeftGroupLikeSubsemigroup {S : Type*} [Mul S] [LE S] (L : Set S) : Prop :=
  L.Nonempty ∧
    (∀ ⦃a b : S⦄, a ∈ L → b ∈ L → a * b ∈ L) ∧
    (∀ ⦃a : S⦄, a ∈ L → ∃ z ∈ L, a ≤ a * z * a) ∧
    (∀ ⦃a b : S⦄, a ∈ L → b ∈ L → ∃ x ∈ L, a ≤ x * b)

theorem isLeftGroupLikeSubsemigroup_def {S : Type*} [Mul S] [LE S] (L : Set S) :
    IsLeftGroupLikeSubsemigroup L =
      (L.Nonempty ∧
        (∀ ⦃a b : S⦄, a ∈ L → b ∈ L → a * b ∈ L) ∧
        (∀ ⦃a : S⦄, a ∈ L → ∃ z ∈ L, a ≤ a * z * a) ∧
        (∀ ⦃a b : S⦄, a ∈ L → b ∈ L → ∃ x ∈ L, a ≤ x * b)) :=
  rfl

@[simp, grind =]
theorem isLeftGroupLikeSubsemigroup_iff {S : Type*} [Mul S] [LE S] {L : Set S} :
    IsLeftGroupLikeSubsemigroup L ↔
      L.Nonempty ∧
        (∀ ⦃a b : S⦄, a ∈ L → b ∈ L → a * b ∈ L) ∧
        (∀ ⦃a : S⦄, a ∈ L → ∃ z ∈ L, a ≤ a * z * a) ∧
        (∀ ⦃a b : S⦄, a ∈ L → b ∈ L → ∃ x ∈ L, a ≤ x * b) :=
  Iff.rfl

/-- A subset $R \subseteq S$ is a *right group-like ordered subsemigroup* of $S$ if $R$ is a
nonempty subsemigroup that is internally regular and internally right simple
(Section 5.2, lines 1264–1265). -/
def IsRightGroupLikeSubsemigroup {S : Type*} [Mul S] [LE S] (R : Set S) : Prop :=
  R.Nonempty ∧
    (∀ ⦃a b : S⦄, a ∈ R → b ∈ R → a * b ∈ R) ∧
    (∀ ⦃a : S⦄, a ∈ R → ∃ z ∈ R, a ≤ a * z * a) ∧
    (∀ ⦃a b : S⦄, a ∈ R → b ∈ R → ∃ y ∈ R, a ≤ b * y)

theorem isRightGroupLikeSubsemigroup_def {S : Type*} [Mul S] [LE S] (R : Set S) :
    IsRightGroupLikeSubsemigroup R =
      (R.Nonempty ∧
        (∀ ⦃a b : S⦄, a ∈ R → b ∈ R → a * b ∈ R) ∧
        (∀ ⦃a : S⦄, a ∈ R → ∃ z ∈ R, a ≤ a * z * a) ∧
        (∀ ⦃a b : S⦄, a ∈ R → b ∈ R → ∃ y ∈ R, a ≤ b * y)) :=
  rfl

@[simp, grind =]
theorem isRightGroupLikeSubsemigroup_iff {S : Type*} [Mul S] [LE S] {R : Set S} :
    IsRightGroupLikeSubsemigroup R ↔
      R.Nonempty ∧
        (∀ ⦃a b : S⦄, a ∈ R → b ∈ R → a * b ∈ R) ∧
        (∀ ⦃a : S⦄, a ∈ R → ∃ z ∈ R, a ≤ a * z * a) ∧
        (∀ ⦃a b : S⦄, a ∈ R → b ∈ R → ∃ y ∈ R, a ≤ b * y) :=
  Iff.rfl

end CoreSectionDefinitions

end Papers.arxiv_1701_01282
