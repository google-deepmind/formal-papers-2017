module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans van Ditmarsch, Tim French,
   "Quantifying over Boolean announcements", arXiv:1712.05310, https://arxiv.org/abs/1712.05310,
   DOI: https://doi.org/10.46298/lmcs-18(1:20)2022. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_1712_05310.Completeness
import Mathlib.Data.Fintype.Card

/-!
# Section 5 Syntactic Closure, Extended Closure, and `x`-`φ`-Closure Models

This module formalizes the syntactic closure, extended closure, maximal `φ`-sets, and
`x`-`φ`-closure models of Section 5 (`3bapal.tex` lines 978–1089) of Hans van Ditmarsch and Tim
French, *Quantifying over boolean announcements* (`arXiv:1712.05310`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Closure and extended closure** (`Definition closure`, `3bapal.tex:992-1009`):
  `AanfFormula.closure`, equivalence `AanfFormula.closure_eq_closureDef` with the two-clause
  presentation in `3bapal.tex:996-998`, `AanfFormula.closureLe` (`cl_x(φ)`), `FreshIndexing`,
  `freshAtoms` (`fresh(φ)`), `extVars` (`var*(φ)`), and `extClosure` (`cl*(φ)`).
* **Closure size bound and worked example**:
  - `AanfFormula.card_closure_le_size_mul_four_pow` (Lemma `lem:closure-size`,
    `3bapal.tex:1012-1014`): `|cl(φ)| ≤ |φ| · 4^{|φ|}`;
  - `closure_example` (Example at `3bapal.tex:1028-1030`): explicit verification on
    `p → K_a K_b [q]□r`.
* **Maximal `φ`-sets and `x`-`φ`-closure models** (`Definitions def:sigma`,
  `def:cannonicalmodelsets`, `def:x-closure-model`, `3bapal.tex:1032-1086`):
  `IsMaximalPhiSet`, `IsMaximalPhiSetInclusive`, `ClosureModel`, `IsZeroClosureModel` (`Γ_0(φ)`),
  `zeroClosureModel_satisfies_iff` (`0`-closure Truth Lemma), `IsXClosureModel` and
  `IsXClosureModelLiteral` (`Γ_x(φ)`), monotonicity `IsXClosureModel.of_succ`
  (`Γ_{x+1}(φ) ⊆ Γ_x(φ)`), `IsCanonicalClosureModel` (`C(φ)`), and
  `zeroClosureModel_satisfies_box_iff` (Lemma `useful`, `3bapal.tex:1084-1086`).
-/

public section

namespace Papers.arxiv_1712_05310

open PaperLib

universe u v w

/-! ### Closure, Size Bound, and Worked Example -/

namespace AanfFormula

section Closure

variable {A : Type u} {P : Type v}

/-- Single-negation normal step (`~ψ`): strips one outer negation if present, otherwise prefixes
`neg`. -/
@[expose, simp]
def negNorm : AanfFormula A P → AanfFormula A P
  | .neg ψ => ψ
  | ψ => .neg ψ

/-- Structural closure `cl(φ)` of an AANF formula (Definition `closure`, `3bapal.tex:992-999`). -/
@[expose, simp]
def closure [DecidableEq A] [DecidableEq P] : AanfFormula A P → Finset (AanfFormula A P)
  | .atom p => {.atom p, .neg (.atom p)}
  | .neg ψ => insert (.neg ψ) (insert (.neg (.neg ψ)) ψ.closure)
  | .and ψ₁ ψ₂ => insert (.and ψ₁ ψ₂) (insert (.neg (.and ψ₁ ψ₂)) (ψ₁.closure ∪ ψ₂.closure))
  | .know a ψ => ψ.closure ∪ ψ.closure.biUnion (fun χ ↦ {.know a χ, .neg (.know a χ)})
  | .annBox α ψ =>
      insert (.annBox α ψ) (insert (.neg (.annBox α ψ)) (α.closure ∪ ψ.closure))

/-- Direct two-clause presentation of `cl(φ)` from Definition `closure` (`3bapal.tex:996-998`),
taking `{ψ, ¬ψ | ψ ⊆ φ}` together with `{K_a ψ', ¬K_a ψ' | K_a ψ ⊆ φ, ψ' ∈ cl(ψ)}`. -/
def closureDef [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) : Finset (AanfFormula A P) :=
  φ.subformulas.biUnion (fun ψ ↦ {ψ, .neg ψ}) ∪
    φ.subformulas.biUnion (fun θ ↦ match θ with
      | .know a ψ => ψ.closure.biUnion (fun ψ' ↦ {.know a ψ', .neg (.know a ψ')})
      | _ => ∅)

/-- Every AANF formula belongs to its own closure. -/
lemma self_mem_closure [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) :
    φ ∈ φ.closure := by
  cases φ with
  | know a ψ =>
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨ψ, self_mem_closure ψ, ?_⟩))
    simp
  | _ => simp

/-- The negation of any AANF formula belongs to its closure. -/
lemma neg_self_mem_closure [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) :
    .neg φ ∈ φ.closure := by
  cases φ with
  | know a ψ =>
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨ψ, self_mem_closure ψ, ?_⟩))
    simp
  | _ => simp

/-- Closure is monotone with respect to AANF subformula membership (`ψ ⊆ φ → cl(ψ) ⊆ cl(φ)`). -/
lemma closure_subset_of_mem_subformulas [DecidableEq A] [DecidableEq P]
    {φ ψ : AanfFormula A P} (h : ψ ∈ φ.subformulas) : ψ.closure ⊆ φ.closure := by
  induction φ with
  | atom p =>
    change ψ ∈ ({.atom p} : Finset _) at h
    simp only [Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | neg θ ih =>
    change ψ ∈ insert (.neg θ) θ.subformulas at h
    simp only [Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  | know a θ ih =>
    change ψ ∈ insert (.know a θ) θ.subformulas at h
    simp only [Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans Finset.subset_union_left
  | and θ₁ θ₂ ih₁ ih₂ =>
    change ψ ∈ insert (.and θ₁ θ₂) (θ₁.subformulas ∪ θ₂.subformulas) at h
    simp only [Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans (Finset.subset_union_left.trans
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
  | annBox θ₁ θ₂ ih₁ ih₂ =>
    change ψ ∈ insert (.annBox θ₁ θ₂) (θ₁.subformulas ∪ θ₂.subformulas) at h
    simp only [Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans (Finset.subset_union_left.trans
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))

private lemma subformulas_neg_eq [DecidableEq A] [DecidableEq P] (ψ : AanfFormula A P) :
    (AanfFormula.neg ψ).subformulas = insert (.neg ψ) ψ.subformulas := rfl

private lemma subformulas_and_eq [DecidableEq A] [DecidableEq P] (ψ₁ ψ₂ : AanfFormula A P) :
    (ψ₁.and ψ₂).subformulas = insert (.and ψ₁ ψ₂) (ψ₁.subformulas ∪ ψ₂.subformulas) := rfl

private lemma subformulas_know_eq [DecidableEq A] [DecidableEq P] (a : A) (ψ : AanfFormula A P) :
    (AanfFormula.know a ψ).subformulas = insert (.know a ψ) ψ.subformulas := rfl

private lemma subformulas_annBox_eq [DecidableEq A] [DecidableEq P] (α ψ : AanfFormula A P) :
    (AanfFormula.annBox α ψ).subformulas =
      insert (.annBox α ψ) (α.subformulas ∪ ψ.subformulas) := rfl

/-- Equivalence of structural `closure` with the paper's subformula-based `closureDef`
(`3bapal.tex:996-998`). -/
theorem closure_eq_closureDef [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) :
    φ.closure = φ.closureDef := by
  induction φ with
  | atom p =>
    ext ξ
    simp [closureDef]
  | neg ψ ih =>
    rw [closure, ih]
    unfold closureDef
    rw [subformulas_neg_eq, Finset.biUnion_insert, Finset.biUnion_insert]
    dsimp only
    ext ξ
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty]
    tauto
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [closure, ih₁, ih₂]
    unfold closureDef
    rw [subformulas_and_eq, Finset.biUnion_insert, Finset.biUnion_insert,
      Finset.union_biUnion, Finset.union_biUnion]
    dsimp only
    ext ξ
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty]
    tauto
  | annBox ψ₁ ψ₂ ih₁ ih₂ =>
    rw [closure, ih₁, ih₂]
    unfold closureDef
    rw [subformulas_annBox_eq, Finset.biUnion_insert, Finset.biUnion_insert,
      Finset.union_biUnion, Finset.union_biUnion]
    dsimp only
    ext ξ
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty]
    tauto
  | know a ψ ih =>
    have htop : ∀ {ξ : AanfFormula A P},
        ξ ∈ ({AanfFormula.know a ψ, (AanfFormula.know a ψ).neg} : Finset _) →
          ξ ∈ ψ.closure.biUnion (fun ψ' ↦ {.know a ψ', (AanfFormula.know a ψ').neg}) :=
      fun hξ ↦ Finset.mem_biUnion.mpr ⟨ψ, self_mem_closure ψ, hξ⟩
    rw [closure]
    nth_rw 1 [ih]
    unfold closureDef
    rw [subformulas_know_eq, Finset.biUnion_insert, Finset.biUnion_insert]
    dsimp only
    ext ξ
    have hs := @htop ξ
    simp only [Finset.mem_union] at hs ⊢
    tauto

/-- Subformula-closure downward property for negations: `.neg ψ ∈ cl(φ) → ψ ∈ cl(φ)`. -/
lemma mem_closure_of_neg_mem [DecidableEq A] [DecidableEq P]
    {φ ψ : AanfFormula A P} (h : .neg ψ ∈ φ.closure) : ψ ∈ φ.closure := by
  induction φ with
  | atom p =>
    simp only [closure, Finset.mem_insert, Finset.mem_singleton, neg.injEq, reduceCtorEq,
      false_or] at h
    subst h
    simp
  | neg θ ih =>
    simp only [closure, Finset.mem_insert, neg.injEq] at h
    rcases h with rfl | rfl | h
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (self_mem_closure ψ))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih h))
  | and θ₁ θ₂ ih₁ ih₂ | annBox θ₁ θ₂ ih₁ ih₂ =>
    simp only [closure, Finset.mem_insert, Finset.mem_union, neg.injEq, reduceCtorEq,
      false_or] at h
    rcases h with rfl | h | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h)))
  | know a θ ih =>
    simp only [closure, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, neg.injEq, false_or] at h
    rcases h with h | ⟨χ, hχ, rfl⟩
    · exact Finset.mem_union_left _ (ih h)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨χ, hχ, by simp⟩))

/-- Every non-negation member of `cl(φ)` also has its negation `.neg ψ` in `cl(φ)`. -/
lemma neg_mem_closure_of_mem_of_forall_ne_neg [DecidableEq A] [DecidableEq P]
    {φ ψ : AanfFormula A P} (hψ : ψ ∈ φ.closure) (hne : ∀ θ, ψ ≠ .neg θ) :
    .neg ψ ∈ φ.closure := by
  induction φ with
  | atom p =>
    simp only [closure, Finset.mem_insert, Finset.mem_singleton] at hψ
    rcases hψ with rfl | hEq
    · simp
    · exact (hne _ hEq).elim
  | neg θ ih =>
    simp only [closure, Finset.mem_insert] at hψ
    rcases hψ with hEq | hEq | hψ
    · exact (hne _ hEq).elim
    · exact (hne _ hEq).elim
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih hψ))
  | and θ₁ θ₂ ih₁ ih₂ | annBox θ₁ θ₂ ih₁ ih₂ =>
    simp only [closure, Finset.mem_insert, Finset.mem_union] at hψ
    rcases hψ with rfl | hEq | hψ | hψ
    · simp
    · exact (hne _ hEq).elim
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ hψ)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ hψ)))
  | know a θ ih =>
    simp only [closure, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hψ
    rcases hψ with hψ | ⟨η, hη, rfl | hEq⟩
    · exact Finset.mem_union_left _ (ih hψ)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨η, hη, by simp⟩))
    · exact (hne _ hEq).elim

/-- Downward closure for conjunctions: `.and ψ₁ ψ₂ ∈ cl(φ) → ψ₁ ∈ cl(φ) ∧ ψ₂ ∈ cl(φ)`. -/
lemma mem_closure_of_and_mem [DecidableEq A] [DecidableEq P]
    {φ ψ₁ ψ₂ : AanfFormula A P} (h : .and ψ₁ ψ₂ ∈ φ.closure) :
    ψ₁ ∈ φ.closure ∧ ψ₂ ∈ φ.closure := by
  induction φ with
  | atom _ => simp at h
  | neg θ ih =>
    simp only [closure, Finset.mem_insert, reduceCtorEq, false_or] at h
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih h).1),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih h).2)⟩
  | and θ₁ θ₂ ih₁ ih₂ =>
    simp only [closure, Finset.mem_insert, Finset.mem_union, and.injEq, reduceCtorEq,
      false_or] at h
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (self_mem_closure ψ₁))),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (self_mem_closure ψ₂)))⟩
    · exact ⟨Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h).1)),
        Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h).2))⟩
    · exact ⟨Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h).1)),
        Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h).2))⟩
  | annBox θ₁ θ₂ ih₁ ih₂ =>
    simp only [closure, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or] at h
    rcases h with h | h
    · exact ⟨Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h).1)),
        Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h).2))⟩
    · exact ⟨Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h).1)),
        Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h).2))⟩
  | know a θ ih =>
    simp only [closure, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, or_false] at h
    rcases h with h | ⟨_, _, ⟨⟩⟩
    exact ⟨Finset.mem_union_left _ (ih h).1, Finset.mem_union_left _ (ih h).2⟩

/-- Downward closure for announced boxes: `.annBox α ψ ∈ cl(φ) → α ∈ cl(φ) ∧ ψ ∈ cl(φ)`. -/
lemma mem_closure_of_annBox_mem [DecidableEq A] [DecidableEq P]
    {φ α ψ : AanfFormula A P} (h : .annBox α ψ ∈ φ.closure) :
    α ∈ φ.closure ∧ ψ ∈ φ.closure := by
  induction φ with
  | atom _ => simp at h
  | neg θ ih =>
    simp only [closure, Finset.mem_insert, reduceCtorEq, false_or] at h
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih h).1),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih h).2)⟩
  | and θ₁ θ₂ ih₁ ih₂ =>
    simp only [closure, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or] at h
    rcases h with h | h
    · exact ⟨Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h).1)),
        Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h).2))⟩
    · exact ⟨Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h).1)),
        Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h).2))⟩
  | annBox θ₁ θ₂ ih₁ ih₂ =>
    simp only [closure, Finset.mem_insert, Finset.mem_union, annBox.injEq, reduceCtorEq,
      false_or] at h
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (self_mem_closure α))),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (self_mem_closure ψ)))⟩
    · exact ⟨Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h).1)),
        Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h).2))⟩
    · exact ⟨Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h).1)),
        Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h).2))⟩
  | know a θ ih =>
    simp only [closure, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, or_false] at h
    rcases h with h | ⟨_, _, ⟨⟩⟩
    exact ⟨Finset.mem_union_left _ (ih h).1, Finset.mem_union_left _ (ih h).2⟩

/-- Downward closure for knowledge: `.know a ψ ∈ cl(φ) → ψ ∈ cl(φ)`. -/
lemma mem_closure_of_know_mem [DecidableEq A] [DecidableEq P]
    {φ : AanfFormula A P} {a : A} {ψ : AanfFormula A P} (h : .know a ψ ∈ φ.closure) :
    ψ ∈ φ.closure := by
  induction φ with
  | atom _ => simp at h
  | neg θ ih =>
    simp only [closure, Finset.mem_insert, reduceCtorEq, false_or] at h
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih h))
  | and θ₁ θ₂ ih₁ ih₂ | annBox θ₁ θ₂ ih₁ ih₂ =>
    simp only [closure, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or] at h
    rcases h with h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h)))
  | know b θ ih =>
    simp only [closure, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, know.injEq, reduceCtorEq, or_false] at h
    rcases h with h | ⟨χ, hχ, _, rfl⟩
    · exact Finset.mem_union_left _ (ih h)
    · exact Finset.mem_union_left _ hχ

/-- Linear-time constructor characterizations of knowledge membership `.know c ξ ∈ φ.closure`
(avoiding exponential `biUnion` expansion on nested knowledge modalities). -/
lemma know_notMem_closure_atom [DecidableEq A] [DecidableEq P]
    (p : P) (c : A) (ξ : AanfFormula A P) :
    .know c ξ ∉ (AanfFormula.atom p : AanfFormula A P).closure := by
  simp

lemma know_mem_closure_neg [DecidableEq A] [DecidableEq P]
    (θ : AanfFormula A P) (c : A) (ξ : AanfFormula A P) :
    .know c ξ ∈ θ.neg.closure ↔ .know c ξ ∈ θ.closure := by
  simp

lemma know_mem_closure_and [DecidableEq A] [DecidableEq P]
    (θ₁ θ₂ : AanfFormula A P) (c : A) (ξ : AanfFormula A P) :
    .know c ξ ∈ (θ₁.and θ₂).closure ↔
      .know c ξ ∈ θ₁.closure ∨ .know c ξ ∈ θ₂.closure := by
  simp

lemma know_mem_closure_annBox [DecidableEq A] [DecidableEq P]
    (θ₁ θ₂ : AanfFormula A P) (c : A) (ξ : AanfFormula A P) :
    .know c ξ ∈ (AanfFormula.annBox θ₁ θ₂).closure ↔
      .know c ξ ∈ θ₁.closure ∨ .know c ξ ∈ θ₂.closure := by
  simp

lemma know_mem_closure_know [DecidableEq A] [DecidableEq P]
    (a : A) (θ : AanfFormula A P) (c : A) (ξ : AanfFormula A P) :
    .know c ξ ∈ (AanfFormula.know a θ).closure ↔
      .know c ξ ∈ θ.closure ∨ (c = a ∧ ξ ∈ θ.closure) := by
  simp only [closure, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, know.injEq, reduceCtorEq, or_false]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨χ, hχ, rfl, rfl⟩
    exact ⟨rfl, hχ⟩
  · rintro ⟨rfl, hξ⟩
    exact ⟨ξ, hξ, rfl, rfl⟩

/-- Atomic formulas in `cl(φ)` coincide with `φ.vars`. -/
@[simp]
lemma atom_mem_closure_iff [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) (p : P) :
    .atom p ∈ φ.closure ↔ p ∈ φ.vars := by
  induction φ with
  | atom q => simp
  | neg ψ ih => simp [ih]
  | and ψ₁ ψ₂ ih₁ ih₂ | annBox ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | know a ψ ih => simp [ih]

/-- Every formula in `cl(φ)` has quantifier depth at most `φ.quantDepth`. -/
lemma quantDepth_le_of_mem_closure [DecidableEq A] [DecidableEq P]
    {φ ψ : AanfFormula A P} (h : ψ ∈ φ.closure) : ψ.quantDepth ≤ φ.quantDepth := by
  induction φ generalizing ψ with
  | atom p =>
    simp only [closure, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp
  | neg θ ih =>
    simp only [closure, Finset.mem_insert] at h
    rcases h with rfl | rfl | h
    · simp
    · simp
    · exact ih h
  | and θ₁ θ₂ ih₁ ih₂ =>
    simp only [closure, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | rfl | h | h
    · exact le_rfl
    · simp
    · exact (ih₁ h).trans (le_max_left _ _)
    · exact (ih₂ h).trans (le_max_right _ _)
  | annBox θ₁ θ₂ ih₁ ih₂ =>
    simp only [closure, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | rfl | h | h
    · exact le_rfl
    · simp
    · exact (ih₁ h).trans (le_max_left _ _)
    · exact (ih₂ h).trans ((Nat.le_succ _).trans (le_max_right _ _))
  | know a θ ih =>
    simp only [closure, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with h | ⟨χ, hχ, rfl | rfl⟩
    · exact ih h
    · exact ih (ψ := χ) hχ
    · exact ih (ψ := χ) hχ

/-- Sharp exponential bound `|cl(φ)| ≤ 4^{|φ|}`. -/
lemma card_closure_le_four_pow [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) :
    φ.closure.card ≤ 4 ^ φ.size := by
  induction φ with
  | atom _ => exact (Finset.card_insert_le _ _).trans (by simp)
  | neg ψ ih =>
    have hpos : 4 ≤ 4 ^ ψ.size := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) ψ.size_pos
    have hcard : (insert (.neg ψ) (insert (.neg (.neg ψ)) ψ.closure)).card ≤ ψ.closure.card + 2 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    simp only [closure, size, Nat.pow_succ]
    omega
  | and ψ₁ ψ₂ ih₁ ih₂ | annBox ψ₁ ψ₂ ih₁ ih₂ =>
    have hp₁ : 4 ≤ 4 ^ ψ₁.size := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) ψ₁.size_pos
    have hp₂ : 4 ≤ 4 ^ ψ₂.size := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) ψ₂.size_pos
    have hmul₁ : 4 ^ ψ₁.size ≤ 4 ^ ψ₁.size * 4 ^ ψ₂.size :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hmul₂ : 4 ^ ψ₂.size ≤ 4 ^ ψ₁.size * 4 ^ ψ₂.size :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hcard : ∀ (x y : AanfFormula A P),
        (insert x (insert y (ψ₁.closure ∪ ψ₂.closure))).card ≤
          ψ₁.closure.card + ψ₂.closure.card + 2 := fun x y ↦
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) 1)) 1)
    simp only [closure, size, Nat.pow_add, Nat.pow_one]
    have hprod : 1 ≤ 4 ^ ψ₁.size * 4 ^ ψ₂.size := Nat.mul_pos (by omega) (by omega)
    calc _ ≤ ψ₁.closure.card + ψ₂.closure.card + 2 := hcard _ _
      _ ≤ 4 ^ ψ₁.size + 4 ^ ψ₂.size + 2 := by omega
      _ ≤ 4 ^ ψ₁.size * 4 ^ ψ₂.size * 4 := by omega
  | know a ψ ih =>
    have hbi : (ψ.closure.biUnion (fun χ ↦ ({AanfFormula.know a χ,
        (AanfFormula.know a χ).neg} : Finset (AanfFormula A P)))).card ≤
        ψ.closure.card * 2 := by
      induction ψ.closure using Finset.induction_on with
      | empty => simp
      | @insert η s hη ihs =>
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hη]
        have hpair :
            ({AanfFormula.know a η, (AanfFormula.know a η).neg} : Finset _).card ≤ 2 :=
          Finset.card_insert_le _ _
        have hu := Finset.card_union_le
          ({AanfFormula.know a η, (AanfFormula.know a η).neg} : Finset _)
          (s.biUnion fun χ ↦ {AanfFormula.know a χ, (AanfFormula.know a χ).neg})
        omega
    have hcard : (ψ.closure ∪ ψ.closure.biUnion
        (fun χ ↦ {AanfFormula.know a χ, (AanfFormula.know a χ).neg})).card ≤
        ψ.closure.card + ψ.closure.card * 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hbi _)
    simp only [closure, size, Nat.pow_succ]
    omega

/-- Closure size upper bound (Lemma `lem:closure-size`, `3bapal.tex:1012-1014`):
`|cl(φ)| ≤ |φ| · 4^{|φ|}`. -/
theorem card_closure_le_size_mul_four_pow [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) :
    φ.closure.card ≤ φ.size * 4 ^ φ.size :=
  φ.card_closure_le_four_pow.trans (Nat.le_mul_of_pos_left _ φ.size_pos)

/-- Quantifier-depth-bounded closure `cl_x(φ) = {ψ ∈ cl(φ) | D(ψ) ≤ x}` (`3bapal.tex:1007`). -/
@[expose]
def closureLe [DecidableEq A] [DecidableEq P] (x : ℕ) (φ : AanfFormula A P) :
    Finset (AanfFormula A P) :=
  φ.closure.filter (fun ψ ↦ ψ.quantDepth ≤ x)

/-- Monotonicity `cl_x(φ) ⊆ cl_y(φ)` for `x ≤ y` (`3bapal.tex:1080`). -/
lemma closureLe_mono [DecidableEq A] [DecidableEq P] {x y : ℕ} (hxy : x ≤ y)
    (φ : AanfFormula A P) : φ.closureLe x ⊆ φ.closureLe y :=
  fun _ h ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
    (Finset.mem_filter.mp h).2.trans hxy⟩

/-- At `x = D(φ)`, `cl_{D(φ)}(φ) = cl(φ)` (`3bapal.tex:1007`). -/
@[simp]
lemma closureLe_quantDepth [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) :
    φ.closureLe φ.quantDepth = φ.closure :=
  Finset.filter_true_of_mem fun _ h ↦ quantDepth_le_of_mem_closure h

@[simp]
lemma closure_imp [DecidableEq A] [DecidableEq P] (φ ψ : AanfFormula A P) :
    (φ.imp ψ).closure =
      insert (φ.imp ψ) (insert (.neg (φ.imp ψ))
        (insert (φ.and ψ.neg) (insert (.neg ψ) (insert (.neg (.neg ψ))
          (φ.closure ∪ ψ.closure))))) := by
  have e : φ.imp ψ = (φ.and ψ.neg).neg := rfl
  rw [e]
  ext ξ
  simp only [closure, Finset.mem_insert, Finset.mem_union]
  tauto

lemma know_mem_closure_imp [DecidableEq A] [DecidableEq P]
    (φ ψ : AanfFormula A P) (c : A) (ξ : AanfFormula A P) :
    .know c ξ ∈ (φ.imp ψ).closure ↔ .know c ξ ∈ φ.closure ∨ .know c ξ ∈ ψ.closure := by
  have e : φ.imp ψ = (φ.and ψ.neg).neg := rfl
  rw [e, know_mem_closure_neg, know_mem_closure_and, know_mem_closure_neg]

@[simp]
lemma closure_topOf [DecidableEq A] [DecidableEq P] (p : P) :
    (AanfFormula.topOf p : AanfFormula A P).closure =
      {AanfFormula.topOf p, .neg (.topOf p), (AanfFormula.atom p).and (.neg (.atom p)),
        .neg (.atom p), .neg (.neg (.atom p)), .atom p} := by
  have e : (AanfFormula.topOf p : AanfFormula A P) = (AanfFormula.atom p).imp (.atom p) := rfl
  rw [e]
  ext ξ
  simp only [closure_imp, closure, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

lemma know_notMem_closure_topOf [DecidableEq A] [DecidableEq P]
    (p : P) (c : A) (ξ : AanfFormula A P) :
    .know c ξ ∉ (AanfFormula.topOf p : AanfFormula A P).closure := by
  have e : (AanfFormula.topOf p : AanfFormula A P) = (AanfFormula.atom p).imp (.atom p) := rfl
  rw [e, know_mem_closure_imp]
  simp

end Closure

end AanfFormula

/-- Worked example on `φ = p → K_a K_b [q]□r` (`3bapal.tex:1028-1030`): `¬K_a K_b r ∈ cl(φ)`,
whereas `¬K_b K_a r ∉ cl(φ)` (for `a ≠ b`) and `K_a p ∉ cl(φ)` (for `p ≠ q`, `p ≠ r`). -/
theorem closure_example {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    {a b : A} (hab : a ≠ b) {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) :
    let φ : AanfFormula A P :=
      (AanfFormula.atom p).imp (.know a (.know b (.annBox (.atom q) (.atom r))))
    AanfFormula.neg (.know a (.know b (.atom r))) ∈ φ.closure ∧
      AanfFormula.neg (.know b (.know a (.atom r))) ∉ φ.closure ∧
      AanfFormula.know a (.atom p) ∉ φ.closure := by
  intro φ
  refine ⟨?_, ?_, ?_⟩
  · have hr : AanfFormula.atom r ∈ (AanfFormula.annBox (A := A) (.atom q) (.atom r)).closure := by
      simp
    have hbr : AanfFormula.know b (.atom r) ∈
        (AanfFormula.know b (AanfFormula.annBox (.atom q) (.atom r))).closure :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨.atom r, hr, by simp⟩))
    have habr : AanfFormula.neg (.know a (.know b (.atom r))) ∈
        (AanfFormula.know a (.know b (.annBox (.atom q) (.atom r)))).closure :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨.know b (.atom r), hbr, by simp⟩))
    simp only [φ, AanfFormula.closure_imp, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr habr)))))
  · intro h
    have hk : AanfFormula.know b (.know a (.atom r)) ∈ φ.closure := φ.mem_closure_of_neg_mem h
    simp only [φ, AanfFormula.know_mem_closure_imp, AanfFormula.know_notMem_closure_atom,
      AanfFormula.know_mem_closure_know, AanfFormula.know_mem_closure_annBox,
      hab.symm, false_and, or_false] at hk
    tauto
  · intro h
    simp only [φ, AanfFormula.know_mem_closure_imp, AanfFormula.know_notMem_closure_atom,
      AanfFormula.know_mem_closure_know, AanfFormula.know_mem_closure_annBox,
      AanfFormula.atom_mem_closure_iff] at h
    simp [hpq, hpr] at h

/-! ### Extended Closure, Maximal `φ`-Sets, Closure Models, and Lemma `useful` -/

section ClosureModels

variable {A : Type u} {P : Type v}

/-- Fresh-atom indexing for `φ` (`3bapal.tex:1004, 1094-1098`), assigning a distinct fresh atom
outside `φ.vars` to each subset family `Φ ∈ ℘(℘(cl(φ)))`. -/
abbrev FreshIndexing [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P) : Type (max u v) :=
  {Φ : Finset (Finset (AanfFormula A P)) // Φ ∈ φ.closure.powerset.powerset} ↪
    {p : P // p ∉ φ.vars}

private noncomputable def freshFin [DecidableEq P] [Infinite P] (s : Finset P) :
    ∀ n : ℕ, Fin n ↪ {p : P // p ∉ s}
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0⟩
  | n + 1 =>
      let prev := freshFin s n
      let used : Finset P := s ∪ Finset.univ.image (fun i : Fin n ↦ (prev i).1)
      let q := (Infinite.exists_notMem_finset used).choose
      have hq : q ∉ used := (Infinite.exists_notMem_finset used).choose_spec
      have hqs : q ∉ s := fun hs ↦ hq (Finset.mem_union_left _ hs)
      ⟨Fin.cases ⟨q, hqs⟩ (fun i ↦ prev i), by
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
          refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
        · rfl
        · exfalso
          have hval : q = (prev j').1 := congrArg Subtype.val hij
          have hmem : (prev j').1 ∈ Finset.univ.image (fun k : Fin n ↦ (prev k).1) :=
            Finset.mem_image_of_mem _ (Finset.mem_univ j')
          rw [← hval] at hmem
          exact hq (Finset.mem_union_right _ hmem)
        · exfalso
          have hval : (prev i').1 = q := congrArg Subtype.val hij
          have hmem : (prev i').1 ∈ Finset.univ.image (fun k : Fin n ↦ (prev k).1) :=
            Finset.mem_image_of_mem _ (Finset.mem_univ i')
          rw [hval] at hmem
          exact hq (Finset.mem_union_right _ hmem)
        · exact congrArg Fin.succ (prev.injective hij)⟩

/-- Every infinite atom supply admits a fresh-atom indexing for any `φ : AanfFormula A P`. -/
lemma nonempty_freshIndexing [DecidableEq A] [DecidableEq P] [Infinite P]
    (φ : AanfFormula A P) : Nonempty (FreshIndexing φ) := by
  classical
  exact ⟨(Fintype.equivFin _).toEmbedding.trans (freshFin φ.vars _)⟩

/-- Finite set `fresh(φ)` of fresh atoms indexed by `fresh` (`3bapal.tex:1004`). -/
def freshAtoms [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P)
    (fresh : FreshIndexing φ) : Finset P :=
  Finset.univ.image (fun Φ ↦ (fresh Φ).1)

/-- Extended variable set `var*(φ) = var(φ) ∪ fresh(φ)` (`3bapal.tex:1006`). -/
def extVars [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P)
    (fresh : FreshIndexing φ) : Finset P :=
  φ.vars ∪ freshAtoms φ fresh

/-- Extended closure `cl*(φ) = cl(φ) ∪ fresh(φ)` (`3bapal.tex:1004`). -/
def extClosure [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P)
    (fresh : FreshIndexing φ) : Finset (AanfFormula A P) :=
  φ.closure ∪ (freshAtoms φ fresh).image .atom

lemma disjoint_vars_freshAtoms [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P)
    (fresh : FreshIndexing φ) : Disjoint φ.vars (freshAtoms φ fresh) := by
  rw [Finset.disjoint_right]
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨Φ, _, rfl⟩
  exact (fresh Φ).2

lemma vars_subset_extVars [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P)
    (fresh : FreshIndexing φ) : φ.vars ⊆ extVars φ fresh :=
  Finset.subset_union_left

lemma closure_subset_extClosure [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P)
    (fresh : FreshIndexing φ) : φ.closure ⊆ extClosure φ fresh :=
  Finset.subset_union_left

lemma atom_fresh_mem_extClosure [DecidableEq A] [DecidableEq P]
    (φ : AanfFormula A P) (fresh : FreshIndexing φ)
    (Φ : {Φ // Φ ∈ φ.closure.powerset.powerset}) :
    .atom (fresh Φ).1 ∈ extClosure φ fresh :=
  Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ Φ)))

@[simp]
lemma atom_mem_extClosure_iff [DecidableEq A] [DecidableEq P] (φ : AanfFormula A P)
    (fresh : FreshIndexing φ) (p : P) :
    .atom p ∈ extClosure φ fresh ↔ p ∈ extVars φ fresh := by
  simp [extClosure, extVars]

/-- Complementary negation of `ψ` inside `cl(φ)` (`3bapal.tex:1035, 1057`): `.neg ψ` when
`.neg ψ ∈ cl(φ)`, and `ψ.negNorm` otherwise. -/
def compNeg [DecidableEq A] [DecidableEq P] (φ ψ : AanfFormula A P) : AanfFormula A P :=
  if .neg ψ ∈ φ.closure then .neg ψ else ψ.negNorm

/-- Maximal `φ`-set `σ ∈ Σ` (Definition `def:sigma`, `3bapal.tex:1032-1040`, under the intended
exclusive-or maximality condition `¬ψ ∈ cl(φ) → (¬ψ ∈ σ ↔ ψ ∉ σ)` used at `3bapal.tex:1282`). -/
structure IsMaximalPhiSet [DecidableEq A] [DecidableEq P]
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (σ : Finset (AanfFormula A P)) : Prop where
  subset : σ ⊆ extClosure φ fresh
  neg_iff : ∀ ψ, .neg ψ ∈ φ.closure → (.neg ψ ∈ σ ↔ ψ ∉ σ)
  and_iff : ∀ ψ₁ ψ₂, .and ψ₁ ψ₂ ∈ φ.closure → (.and ψ₁ ψ₂ ∈ σ ↔ ψ₁ ∈ σ ∧ ψ₂ ∈ σ)
  know_refl : ∀ a ψ, .know a ψ ∈ φ.closure → .know a ψ ∈ σ → ψ ∈ σ

/-- Inclusive-or reading of Definition `def:sigma` (`3bapal.tex:1035`: `ψ ∈ σ ∨ ¬ψ ∈ σ`). -/
structure IsMaximalPhiSetInclusive [DecidableEq A] [DecidableEq P]
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (σ : Finset (AanfFormula A P)) : Prop where
  subset : σ ⊆ extClosure φ fresh
  neg_or : ∀ ψ, .neg ψ ∈ φ.closure → ψ ∈ σ ∨ .neg ψ ∈ σ
  and_iff : ∀ ψ₁ ψ₂, .and ψ₁ ψ₂ ∈ φ.closure → (.and ψ₁ ψ₂ ∈ σ ↔ ψ₁ ∈ σ ∧ ψ₂ ∈ σ)
  know_refl : ∀ a ψ, .know a ψ ∈ φ.closure → .know a ψ ∈ σ → ψ ∈ σ

lemma IsMaximalPhiSet.toInclusive [DecidableEq A] [DecidableEq P]
    {φ : AanfFormula A P} {fresh : FreshIndexing φ} {σ : Finset (AanfFormula A P)}
    (h : IsMaximalPhiSet φ fresh σ) : IsMaximalPhiSetInclusive φ fresh σ where
  subset := h.subset
  neg_or ψ hψ := by
    by_cases hm : ψ ∈ σ
    · exact Or.inl hm
    · exact Or.inr ((h.neg_iff ψ hψ).mpr hm)
  and_iff := h.and_iff
  know_refl := h.know_refl

lemma IsMaximalPhiSet.compNeg_mem_iff [DecidableEq A] [DecidableEq P]
    {φ : AanfFormula A P} {fresh : FreshIndexing φ} {σ : Finset (AanfFormula A P)}
    (hσ : IsMaximalPhiSet φ fresh σ) {ψ : AanfFormula A P} (hψ : ψ ∈ φ.closure) :
    compNeg φ ψ ∈ σ ↔ ψ ∉ σ := by
  unfold compNeg
  split_ifs with hneg
  · exact hσ.neg_iff ψ hneg
  · cases ψ with
    | neg θ =>
      simp only [AanfFormula.negNorm]
      have hiff := hσ.neg_iff θ hψ
      tauto
    | atom _ | and _ _ | know _ _ | annBox _ _ =>
      exact (hneg (φ.neg_mem_closure_of_mem_of_forall_ne_neg hψ fun _ ↦ by simp)).elim

/-- Carrier of an epistemic model whose states are finite formula sets `σ ⊆ cl*(φ)`. -/
structure ClosureModel (A : Type u) (P : Type v) where
  /-- Underlying subset `S^M` of finite formula sets. -/
  worlds : Set (Finset (AanfFormula A P))
  /-- S5 epistemic Kripke structure on `↥worlds`. -/
  kripke : EpistemicModel A P ↥worlds

/-- `φ`-closure model `M ∈ Γ_0(φ)` (Definition `def:cannonicalmodelsets`,
`3bapal.tex:1050-1061`). -/
structure IsZeroClosureModel [DecidableEq A] [DecidableEq P]
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : ClosureModel A P) : Prop where
  maximal : ∀ σ ∈ M.worlds, IsMaximalPhiSet φ fresh σ
  rel_iff : ∀ a (σ τ : ↥M.worlds), M.kripke.Rel a σ τ ↔
    ∀ ψ, .know a ψ ∈ φ.closure → (.know a ψ ∈ σ.1 ↔ .know a ψ ∈ τ.1)
  diamond : ∀ a (σ : ↥M.worlds) ψ, .know a ψ ∈ φ.closure → .neg (.know a ψ) ∈ σ.1 →
    ∃ τ : ↥M.worlds, M.kripke.Rel a σ τ ∧ compNeg φ ψ ∈ τ.1
  val_mem : ∀ p ∈ extVars φ fresh, ∀ σ : ↥M.worlds, σ ∈ M.kripke.val p ↔ .atom p ∈ σ.1
  val_notMem : ∀ p ∉ extVars φ fresh, M.kripke.val p = ∅

/-- Inclusive-or variant of `Γ_0(φ)` using `IsMaximalPhiSetInclusive`. -/
structure IsZeroClosureModelInclusive [DecidableEq A] [DecidableEq P]
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : ClosureModel A P) : Prop where
  maximal : ∀ σ ∈ M.worlds, IsMaximalPhiSetInclusive φ fresh σ
  rel_iff : ∀ a (σ τ : ↥M.worlds), M.kripke.Rel a σ τ ↔
    ∀ ψ, .know a ψ ∈ φ.closure → (.know a ψ ∈ σ.1 ↔ .know a ψ ∈ τ.1)
  diamond : ∀ a (σ : ↥M.worlds) ψ, .know a ψ ∈ φ.closure → .neg (.know a ψ) ∈ σ.1 →
    ∃ τ : ↥M.worlds, M.kripke.Rel a σ τ ∧ compNeg φ ψ ∈ τ.1
  val_mem : ∀ p ∈ extVars φ fresh, ∀ σ : ↥M.worlds, σ ∈ M.kripke.val p ↔ .atom p ∈ σ.1
  val_notMem : ∀ p ∉ extVars φ fresh, M.kripke.val p = ∅

private lemma toFormula_neg_eq (ψ : AanfFormula A P) :
    ψ.neg.toFormula = ψ.toFormula.neg := rfl

private lemma toFormula_and_eq (ψ₁ ψ₂ : AanfFormula A P) :
    (ψ₁.and ψ₂).toFormula = ψ₁.toFormula.and ψ₂.toFormula := rfl

private lemma toFormula_know_eq (a : A) (ψ : AanfFormula A P) :
    (AanfFormula.know a ψ).toFormula = .know a ψ.toFormula := rfl

/-- `0`-closure Truth Lemma: in any `φ`-closure model `M ∈ Γ_0(φ)`, every announcement-box-free
formula `ψ ∈ cl(φ)` (`ψ.quantDepth = 0`) is satisfied at `σ` iff `ψ ∈ σ`. -/
theorem zeroClosureModel_satisfies_iff [DecidableEq A] [DecidableEq P]
    {φ : AanfFormula A P} {fresh : FreshIndexing φ} {M : ClosureModel A P}
    (hM : IsZeroClosureModel φ fresh M) {ψ : AanfFormula A P}
    (hψ : ψ ∈ φ.closure) (hd : ψ.quantDepth = 0) (σ : ↥M.worlds) :
    EpistemicKripke.Satisfies M.kripke σ ψ.toFormula ↔ ψ ∈ σ.1 := by
  induction ψ generalizing σ with
  | atom p =>
    have hp : p ∈ extVars φ fresh :=
      vars_subset_extVars φ fresh ((φ.atom_mem_closure_iff p).mp hψ)
    exact hM.val_mem p hp σ
  | neg θ ih =>
    have hθ : θ ∈ φ.closure := φ.mem_closure_of_neg_mem hψ
    have hdθ : θ.quantDepth = 0 := hd
    simp only [toFormula_neg_eq, EpistemicKripke.satisfies_neg, ih hθ hdθ σ]
    exact ((hM.maximal σ.1 σ.2).neg_iff θ hψ).symm
  | and θ₁ θ₂ ih₁ ih₂ =>
    rcases φ.mem_closure_of_and_mem hψ with ⟨h₁, h₂⟩
    change max θ₁.quantDepth θ₂.quantDepth = 0 at hd
    rw [Nat.max_eq_zero_iff] at hd
    simp only [toFormula_and_eq, EpistemicKripke.satisfies_and, ih₁ h₁ hd.1 σ, ih₂ h₂ hd.2 σ]
    exact ((hM.maximal σ.1 σ.2).and_iff θ₁ θ₂ hψ).symm
  | know a θ ih =>
    have hθ : θ ∈ φ.closure := φ.mem_closure_of_know_mem hψ
    have hdθ : θ.quantDepth = 0 := hd
    simp only [toFormula_know_eq, EpistemicKripke.satisfies_know]
    refine ⟨fun hall ↦ ?_, fun hk τ hrel ↦ ?_⟩
    · by_contra hnot
      have hneg_cl : .neg (.know a θ) ∈ φ.closure :=
        φ.neg_mem_closure_of_mem_of_forall_ne_neg hψ fun _ ↦ by simp
      have hneg_mem : .neg (.know a θ) ∈ σ.1 :=
        ((hM.maximal σ.1 σ.2).neg_iff (.know a θ) hneg_cl).mpr hnot
      rcases hM.diamond a σ θ hψ hneg_mem with ⟨τ, hrel, hτ⟩
      have hnotθ : θ ∉ τ.1 := ((hM.maximal τ.1 τ.2).compNeg_mem_iff hθ).mp hτ
      exact hnotθ ((ih hθ hdθ τ).mp (hall τ hrel))
    · have hkτ : .know a θ ∈ τ.1 := ((hM.rel_iff a σ τ).mp hrel θ hψ).mp hk
      exact (ih hθ hdθ τ).mpr ((hM.maximal τ.1 τ.2).know_refl a θ hψ hkτ)
  | annBox α θ _ _ =>
    simp at hd

/-- Step condition on `[α]□ψ ∈ cl_{x+1}(φ)` from Definition `def:x-closure-model`
(`3bapal.tex:1071-1074`). -/
@[expose]
def AnnBoxClosureStep [DecidableEq A] [DecidableEq P]
    (prev : ClosureModel A P → Prop) (x : ℕ) (φ : AanfFormula A P)
    (fresh : FreshIndexing φ) (M : ClosureModel A P) : Prop :=
  ∀ α ψ, .annBox α ψ ∈ φ.closureLe (x + 1) → ∀ σ : ↥M.worlds,
    (.annBox α ψ ∈ σ.1 ↔
      ∀ (ψ₀ : BoolFormula P), ψ₀.vars ⊆ extVars φ fresh →
        ∀ (hα : σ ∈ EpistemicKripke.truthSet M.kripke (α.toFormula.and ψ₀.toFormula)),
          ∀ (N : ClosureModel A P), prev N →
            ∀ (τ : ↥N.worlds),
              EpistemicKripke.Bisimilar N.kripke τ
                (EpistemicKripke.announce M.kripke (α.toFormula.and ψ₀.toFormula)) ⟨σ, hα⟩ →
                ψ ∈ τ.1)

/-- Cumulative `x`-`φ`-closure model `M ∈ Γ_x(φ)` (Definition `def:x-closure-model`,
`3bapal.tex:1067-1081`). -/
@[expose]
def IsXClosureModel [DecidableEq A] [DecidableEq P] :
    ℕ → ∀ (φ : AanfFormula A P), FreshIndexing φ → ClosureModel A P → Prop
  | 0, φ, fresh, M => IsZeroClosureModel φ fresh M
  | x + 1, φ, fresh, M =>
      IsXClosureModel x φ fresh M ∧
        AnnBoxClosureStep (IsXClosureModel x φ fresh) x φ fresh M

/-- Literal non-cumulative reading of Definition `def:x-closure-model` (`3bapal.tex:1070-1075`). -/
def IsXClosureModelLiteral [DecidableEq A] [DecidableEq P]
    (x : ℕ) (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : ClosureModel A P) : Prop :=
  match x with
  | 0 => IsZeroClosureModel φ fresh M
  | x + 1 =>
      IsZeroClosureModel φ fresh M ∧
        AnnBoxClosureStep (IsXClosureModel x φ fresh) x φ fresh M

/-- Monotonicity `Γ_{x+1}(φ) ⊆ Γ_x(φ)` (`3bapal.tex:1080-1081`). -/
lemma IsXClosureModel.of_succ [DecidableEq A] [DecidableEq P]
    {x : ℕ} {φ : AanfFormula A P} {fresh : FreshIndexing φ} {M : ClosureModel A P}
    (h : IsXClosureModel (x + 1) φ fresh M) : IsXClosureModel x φ fresh M :=
  h.1

lemma IsXClosureModel.toZero [DecidableEq A] [DecidableEq P] :
    ∀ {x : ℕ} {φ : AanfFormula A P} {fresh : FreshIndexing φ} {M : ClosureModel A P},
      IsXClosureModel x φ fresh M → IsZeroClosureModel φ fresh M
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => h.1.toZero

/-- For `x ≤ 1`, cumulative `IsXClosureModel` and literal `IsXClosureModelLiteral` coincide
identically. -/
lemma isXClosureModel_iff_literal_of_le_one [DecidableEq A] [DecidableEq P]
    {x : ℕ} (hx : x ≤ 1) (φ : AanfFormula A P) (fresh : FreshIndexing φ)
    (M : ClosureModel A P) :
    IsXClosureModel x φ fresh M ↔ IsXClosureModelLiteral x φ fresh M := by
  cases x with
  | zero => rfl
  | succ y =>
    have hy : y = 0 := by omega
    subst hy
    rfl

/-- Canonical closure model `M ∈ C(φ) := Γ_{D(φ)}(φ)` (`3bapal.tex:1083`). -/
@[expose]
def IsCanonicalClosureModel [DecidableEq A] [DecidableEq P]
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : ClosureModel A P) : Prop :=
  IsXClosureModel φ.quantDepth φ fresh M

lemma isCanonicalClosureModel_of_quantDepth_eq_one [DecidableEq A] [DecidableEq P]
    {φ : AanfFormula A P} (hqd : φ.quantDepth = 1) (fresh : FreshIndexing φ)
    (M : ClosureModel A P) :
    IsCanonicalClosureModel φ fresh M ↔
      IsZeroClosureModel φ fresh M ∧
        AnnBoxClosureStep (IsZeroClosureModel φ fresh) 0 φ fresh M := by
  unfold IsCanonicalClosureModel
  rw [hqd]
  rfl

/-- Inclusive-or variant of `C(φ)` for `quantDepth = 0` formulas. -/
@[expose]
def IsCanonicalClosureModelInclusive [DecidableEq A] [DecidableEq P]
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : ClosureModel A P) : Prop :=
  IsZeroClosureModelInclusive φ fresh M

/-- Lemma `useful` (`3bapal.tex:1084-1086`): on any `φ`-closure model `M ∈ Γ_0(φ)`, quantifying over
all boolean announcements in `L_pl(P)` is equivalent to quantifying over boolean announcements in
`L_pl(var*(φ))`. -/
theorem zeroClosureModel_satisfies_box_iff [DecidableEq A] [DecidableEq P]
    {φ : AanfFormula A P} {fresh : FreshIndexing φ} {M : ClosureModel A P}
    (hM : IsZeroClosureModel φ fresh M) (σ : ↥M.worlds) (χ : Formula A P) :
    EpistemicKripke.Satisfies M.kripke σ (.box χ) ↔
      ∀ ψ₀ : BoolFormula P, ψ₀.vars ⊆ extVars φ fresh →
        EpistemicKripke.Satisfies M.kripke σ (.ann ψ₀.toFormula χ) := by
  rw [EpistemicKripke.satisfies_box]
  refine ⟨fun hall ψ₀ _ ↦ hall ψ₀, fun hsub θ₀ ↦ ?_⟩
  rcases φ.toFormula.varSet_nonempty with ⟨p₀, hp₀_set⟩
  have hp₀ : p₀ ∈ extVars φ fresh :=
    vars_subset_extVars φ fresh
      ((φ.mem_vars_iff_mem_varSet p₀).mpr (by simpa using hp₀_set))
  let ψ₀ : BoolFormula P :=
    θ₀.bindAtom (fun q ↦ if q ∈ extVars φ fresh then .atom q else .botOf p₀)
  have hψ₀_vars : ψ₀.vars ⊆ extVars φ fresh := by
    intro r hr
    rw [BoolFormula.mem_vars_iff_mem_varSet] at hr
    have hset : ψ₀.varSet ⊆ (extVars φ fresh : Set P) := by
      clear hr
      induction θ₀ with
      | atom q =>
        dsimp [ψ₀]
        split_ifs with hq
        · simp [hq]
        · simp [hp₀]
      | neg η ih => exact ih
      | and η₁ η₂ ih₁ ih₂ => exact Set.union_subset ih₁ ih₂
    exact hset hr
  have hset : ∀ τ : ↥M.worlds,
      τ ∈ EpistemicKripke.truthSet M.kripke ψ₀.toFormula ↔
        τ ∈ EpistemicKripke.truthSet M.kripke θ₀.toFormula := by
    intro τ
    simp only [EpistemicKripke.mem_truthSet_iff, EpistemicKripke.satisfies_boolFormula]
    have heval : ∀ β : BoolFormula P,
        (β.bindAtom (fun q ↦ if q ∈ extVars φ fresh then .atom q else .botOf p₀)).eval
          (fun p ↦ τ ∈ M.kripke.val p) ↔ β.eval (fun p ↦ τ ∈ M.kripke.val p) := by
      intro β
      induction β with
      | atom q =>
        change (if q ∈ extVars φ fresh then BoolFormula.atom q else .botOf p₀).eval
          (fun p ↦ τ ∈ M.kripke.val p) ↔ τ ∈ M.kripke.val q
        split_ifs with hq
        · rfl
        · simp [hM.val_notMem q hq]
      | neg η ih => exact not_congr ih
      | and η₁ η₂ ih₁ ih₂ => exact and_congr ih₁ ih₂
    exact heval θ₀
  have hψ₀_sat := hsub ψ₀ hψ₀_vars
  simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict] at hψ₀_sat ⊢
  intro hστ
  have hσψ : σ ∈ EpistemicKripke.truthSet M.kripke ψ₀.toFormula := (hset σ).mpr hστ
  have hbis : EpistemicKripke.Bisimilar
      (M.kripke.restrict (EpistemicKripke.truthSet M.kripke ψ₀.toFormula)) ⟨σ, hσψ⟩
      (M.kripke.restrict (EpistemicKripke.truthSet M.kripke θ₀.toFormula)) ⟨σ, hστ⟩ :=
    EpistemicKripke.bisimilar_restrict_of_agree
      ⟨⟨σ, σ, rfl⟩, fun _ _ h _ _ ↦ by rw [h], fun _ _ h _ t ht ↦ ⟨t, h ▸ ht, rfl⟩,
        fun _ _ h _ t ht ↦ ⟨t, h.symm ▸ ht, rfl⟩⟩
      (fun _ _ h ↦ h ▸ hset _) rfl hσψ hστ
  exact ((EpistemicKripke.Bisimilar.satisfies_iff hbis) χ).mp (hψ₀_sat hσψ)

end ClosureModels

end Papers.arxiv_1712_05310
