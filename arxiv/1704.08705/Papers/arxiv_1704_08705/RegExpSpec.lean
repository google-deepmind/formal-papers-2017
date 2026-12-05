module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Ganardi, Markus Lohrey, "A universal
   tree balancing theorem", arXiv:1704.08705, https://arxiv.org/abs/1704.08705. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08705.SpecTransduction
public import Papers.arxiv_1704_08705.RegExpKleene
import Mathlib.Tactic.IntervalCases

/-!
# Regular Expression Node Specification for Guarded Transduction

Formalizes **Theorem 6.2 (`theorem-reg-exp`)** of Ganardi and Lohrey, *A universal tree balancing
theorem* (`arXiv:1704.08705`, Section 6.2):

* Given any regular expression `t : Term (regExpSig α)` of size `n` over a finite alphabet `α`,
  one can compute in FOM (hence DLOGTIME-uniform `TC⁰`) an equivalent copy-free circuit
  `t.balancedRegExpCircuit` over `regExpAlgebra α` (Mathlib's `Language α`) in EC-representation of
  size `O(n / log n)` and depth `O(log n)` (`regExp_balance_fom`, `regExp_balance_tc0`).
* Includes a concrete unconditional non-degenerate witness on a size-7 regular expression over
  `Fin 2` (`regExp_balance_witness`).
-/

public section

namespace Papers.arxiv_1704_08705

open scoped Computability
open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage)

section RegExpBalance

/-! ### Finite ranked-alphabet bounds for `regExpSig α` -/

theorem regExpSig_rank_le (α : Type*) [Fintype α] [DecidableEq α]
    (f : (regExpSig α).Sym) : (regExpSig α).rank f ≤ 2 := by
  rcases regExpSig_sym_cases f with ⟨a, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · rw [regExpSig_rank_letter]; decide
  · rw [regExpSig_rank_empty]; decide
  · rw [regExpSig_rank_eps]; decide
  · rw [regExpSig_rank_star]; decide
  · rw [regExpSig_rank_union]
  · rw [regExpSig_rank_concat]

theorem regExpSig_maxRank (α : Type*) [Fintype α] [DecidableEq α] :
    (regExpSig α).toSortedSignature.maxRank = 2 := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun f _ => regExpSig_rank_le α f
  · exact Finset.le_sup (f := (regExpSig α).toSortedSignature.arity)
      (Finset.mem_univ RegExpSym.union)

theorem tslp_regExpSig_maxRank (α : Type*) [Fintype α] [DecidableEq α] :
    (tslpSignature (regExpSig α)).maxRank = 2 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun op _ => ?_
    cases op with
    | termOp f => exact regExpSig_rank_le α f
    | ctxOp f _ => have := regExpSig_rank_le α f; rw [tslpSignature_arity_ctxOp]; omega
    | sub => rw [tslpSignature_arity_sub]
    | comp => rw [tslpSignature_arity_comp]
  · exact Finset.le_sup (f := (tslpSignature (regExpSig α)).arity)
      (Finset.mem_univ TslpOp.comp)

/-- Input edge direction `0` in `tslpSignature (regExpSig α)`. -/
@[expose] def regD0 (α : Type*) [Fintype α] [DecidableEq α] :
    Fin (max 1 (tslpSignature (regExpSig α)).maxRank) :=
  ⟨0, by rw [tslp_regExpSig_maxRank]; decide⟩

/-- Input edge direction `1` in `tslpSignature (regExpSig α)`. -/
@[expose] def regD1 (α : Type*) [Fintype α] [DecidableEq α] :
    Fin (max 1 (tslpSignature (regExpSig α)).maxRank) :=
  ⟨1, by rw [tslp_regExpSig_maxRank]; decide⟩

/-- Output edge direction `0` in `(regExpSig α).toSortedSignature`. -/
@[expose] def regO0 (α : Type*) [Fintype α] [DecidableEq α] :
    Fin (max 1 (regExpSig α).toSortedSignature.maxRank) :=
  ⟨0, by rw [regExpSig_maxRank]; decide⟩

/-- Output edge direction `1` in `(regExpSig α).toSortedSignature`. -/
@[expose] def regO1 (α : Type*) [Fintype α] [DecidableEq α] :
    Fin (max 1 (regExpSig α).toSortedSignature.maxRank) :=
  ⟨1, by rw [regExpSig_maxRank]; decide⟩

/-- The Kleene-star unary context operation `x ↦ x∗` in `tslpSignature (regExpSig α)`. -/
@[expose] def regStarOp (α : Type*) [Fintype α] [DecidableEq α] : TslpOp (regExpSig α) :=
  .ctxOp RegExpSym.star ⟨0, Nat.zero_lt_one⟩

/-! ### 24-color acyclic gadget table for `V₀ ⊔ V₁ ⊔ V₂` -/

/-- The 24 colors used by the guarded transduction for regular expressions. -/
inductive RegColor : Type where
  | v0
  | sub_ax | sub_axb | sub_axbc | sub_star | sub_pstar | sub_pstarq
  | ca | cb | cc | cp | cq | cd
  | cp' | cq' | cd1 | cd2 | cd' | cs | ct | cqt | cqs | cps | cpsq
  deriving DecidableEq

/-- Equivalence between `RegColor` and `Fin 24`. -/
@[expose] def regColorEquiv24 : RegColor ≃ Fin 24 where
  toFun
    | .v0 => 0 | .sub_ax => 1 | .sub_axb => 2 | .sub_axbc => 3
    | .sub_star => 4 | .sub_pstar => 5 | .sub_pstarq => 6
    | .ca => 7 | .cb => 8 | .cc => 9 | .cp => 10 | .cq => 11 | .cd => 12
    | .cp' => 13 | .cq' => 14 | .cd1 => 15 | .cd2 => 16 | .cd' => 17
    | .cs => 18 | .ct => 19 | .cqt => 20 | .cqs => 21 | .cps => 22 | .cpsq => 23
  invFun := fun ⟨n, _⟩ => match n with
    | 0 => .v0 | 1 => .sub_ax | 2 => .sub_axb | 3 => .sub_axbc
    | 4 => .sub_star | 5 => .sub_pstar | 6 => .sub_pstarq
    | 7 => .ca | 8 => .cb | 9 => .cc | 10 => .cp
    | 11 => .cq | 12 => .cd | 13 => .cp' | 14 => .cq'
    | 15 => .cd1 | 16 => .cd2 | 17 => .cd' | 18 => .cs
    | 19 => .ct | 20 => .cqt | 21 => .cqs | 22 => .cps
    | 23 => .cpsq | _ => .v0
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype RegColor := Fintype.ofEquiv (Fin 24) regColorEquiv24.symm

/-- Topological rank of each `RegColor` ensuring acyclicity of intra-node stay edges. -/
@[expose] def regColorRank : RegColor → ℕ
  | .cp' | .cq' | .cd1 => 0
  | .sub_ax | .cd2 => 1
  | .sub_axb | .cd' => 2
  | .sub_axbc | .cs => 3
  | .sub_star | .ct | .cqs | .cps => 4
  | .sub_pstar | .cqt | .cpsq => 5
  | .sub_pstarq | .ca | .cb | .cc | .cp | .cq | .cd => 6
  | .v0 => 7

/-- Gate operation symbols used inside non-terminal regular-expression gadgets. -/
inductive RegNTOp : Type where
  | empty | eps | star | union | concat | copy
  deriving DecidableEq

/-- Lift a `RegNTOp` to a circuit label over `(regExpSig α).toSortedSignature`. -/
@[expose] def RegNTOp.toLabel (α : Type*) [Fintype α] [DecidableEq α] :
    RegNTOp → CircuitLabel (regExpSig α).toSortedSignature
  | .empty => .op RegExpSym.empty
  | .eps => .op RegExpSym.eps
  | .star => .op RegExpSym.star
  | .union => .op RegExpSym.union
  | .concat => .op RegExpSym.concat
  | .copy => .copy

/-- Expected arity (`0`, `1`, or `2`) of a `RegNTOp`. -/
def RegNTOp.expectedArity : RegNTOp → ℕ
  | .empty | .eps => 0
  | .star | .copy => 1
  | .union | .concat => 2

/-- Classification of non-`termOp` TSLP gates by sort and `V₁`/`V₂` star reachability. -/
inductive RegNTKind : Type where
  | subV1 | subV2
  | ctxUnion | ctxConcat0 | ctxConcat1 | ctxStar
  | comp11 | comp12 | comp21 | comp22
  deriving DecidableEq

/-- Equivalence between `RegNTKind` and `Fin 10`. -/
@[expose] def regNTKindEquiv10 : RegNTKind ≃ Fin 10 where
  toFun
    | .subV1 => 0 | .subV2 => 1 | .ctxUnion => 2 | .ctxConcat0 => 3
    | .ctxConcat1 => 4 | .ctxStar => 5 | .comp11 => 6 | .comp12 => 7
    | .comp21 => 8 | .comp22 => 9
  invFun := fun ⟨n, _⟩ => match n with
    | 0 => .subV1 | 1 => .subV2 | 2 => .ctxUnion | 3 => .ctxConcat0
    | 4 => .ctxConcat1 | 5 => .ctxStar | 6 => .comp11 | 7 => .comp12
    | 8 => .comp21 | 9 => .comp22 | _ => .subV1
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype RegNTKind := Fintype.ofEquiv (Fin 10) regNTKindEquiv10.symm

/-- Local gadget table mapping `(RegNTKind, RegColor)` to operation and wire inputs. -/
@[expose] def ntSpec :
    RegNTKind → RegColor →
      Option (RegNTOp × Option (WireTarget 2 RegColor) × Option (WireTarget 2 RegColor))
  -- `sub(p, x)` with `p ∈ V₁`
  | .subV1, .sub_ax => some (.concat, some (.child 0 .ca), some (.child 1 .v0))
  | .subV1, .sub_axb => some (.concat, some (.stay .sub_ax), some (.child 0 .cb))
  | .subV1, .v0 => some (.union, some (.stay .sub_axb), some (.child 0 .cc))
  -- `sub(p, x)` with `p ∈ V₂`
  | .subV2, .sub_ax => some (.concat, some (.child 0 .ca), some (.child 1 .v0))
  | .subV2, .sub_axb => some (.concat, some (.stay .sub_ax), some (.child 0 .cb))
  | .subV2, .sub_axbc => some (.union, some (.stay .sub_axb), some (.child 0 .cc))
  | .subV2, .sub_star => some (.star, some (.stay .sub_axbc), none)
  | .subV2, .sub_pstar => some (.concat, some (.child 0 .cp), some (.stay .sub_star))
  | .subV2, .sub_pstarq => some (.concat, some (.stay .sub_pstar), some (.child 0 .cq))
  | .subV2, .v0 => some (.union, some (.stay .sub_pstarq), some (.child 0 .cd))
  -- `ctxOp union 0/1`
  | .ctxUnion, .ca => some (.eps, none, none)
  | .ctxUnion, .cb => some (.eps, none, none)
  | .ctxUnion, .cc => some (.copy, some (.child 0 .v0), none)
  -- `ctxOp concat 0` (`x ↦ x * y`)
  | .ctxConcat0, .ca => some (.eps, none, none)
  | .ctxConcat0, .cb => some (.copy, some (.child 0 .v0), none)
  | .ctxConcat0, .cc => some (.empty, none, none)
  -- `ctxOp concat 1` (`x ↦ y * x`)
  | .ctxConcat1, .ca => some (.copy, some (.child 0 .v0), none)
  | .ctxConcat1, .cb => some (.eps, none, none)
  | .ctxConcat1, .cc => some (.empty, none, none)
  -- `ctxOp star 0` (`x ↦ x∗`)
  | .ctxStar, .ca => some (.eps, none, none)
  | .ctxStar, .cb => some (.eps, none, none)
  | .ctxStar, .cc => some (.empty, none, none)
  | .ctxStar, .cp => some (.eps, none, none)
  | .ctxStar, .cq => some (.eps, none, none)
  | .ctxStar, .cd => some (.empty, none, none)
  -- `comp(p, q)` with `(V₁, V₁)`
  | .comp11, .cd1 => some (.concat, some (.child 0 .ca), some (.child 1 .cc))
  | .comp11, .cd2 => some (.concat, some (.stay .cd1), some (.child 0 .cb))
  | .comp11, .ca => some (.concat, some (.child 0 .ca), some (.child 1 .ca))
  | .comp11, .cb => some (.concat, some (.child 1 .cb), some (.child 0 .cb))
  | .comp11, .cc => some (.union, some (.stay .cd2), some (.child 0 .cc))
  -- `comp(p, q)` with `(V₁, V₂)`
  | .comp12, .cd1 => some (.concat, some (.child 0 .ca), some (.child 1 .cd))
  | .comp12, .cd2 => some (.concat, some (.stay .cd1), some (.child 0 .cb))
  | .comp12, .ca => some (.copy, some (.child 1 .ca), none)
  | .comp12, .cb => some (.copy, some (.child 1 .cb), none)
  | .comp12, .cc => some (.copy, some (.child 1 .cc), none)
  | .comp12, .cp => some (.concat, some (.child 0 .ca), some (.child 1 .cp))
  | .comp12, .cq => some (.concat, some (.child 1 .cq), some (.child 0 .cb))
  | .comp12, .cd => some (.union, some (.stay .cd2), some (.child 0 .cc))
  -- `comp(p, q)` with `(V₂, V₁)`
  | .comp21, .cd1 => some (.concat, some (.child 0 .ca), some (.child 1 .cc))
  | .comp21, .cd2 => some (.concat, some (.stay .cd1), some (.child 0 .cb))
  | .comp21, .ca => some (.concat, some (.child 0 .ca), some (.child 1 .ca))
  | .comp21, .cb => some (.concat, some (.child 1 .cb), some (.child 0 .cb))
  | .comp21, .cc => some (.union, some (.stay .cd2), some (.child 0 .cc))
  | .comp21, .cp => some (.copy, some (.child 0 .cp), none)
  | .comp21, .cq => some (.copy, some (.child 0 .cq), none)
  | .comp21, .cd => some (.copy, some (.child 0 .cd), none)
  -- `comp(p, q)` with `(V₂, V₂)`
  | .comp22, .cp' => some (.concat, some (.child 0 .ca), some (.child 1 .cp))
  | .comp22, .cq' => some (.concat, some (.child 1 .cq), some (.child 0 .cb))
  | .comp22, .cd1 => some (.concat, some (.child 0 .ca), some (.child 1 .cd))
  | .comp22, .cd2 => some (.concat, some (.stay .cd1), some (.child 0 .cb))
  | .comp22, .cd' => some (.union, some (.stay .cd2), some (.child 0 .cc))
  | .comp22, .cs => some (.star, some (.stay .cd'), none)
  | .comp22, .ct => some (.concat, some (.stay .cs), some (.stay .cp'))
  | .comp22, .cqt => some (.concat, some (.stay .cq'), some (.stay .ct))
  | .comp22, .cqs => some (.concat, some (.stay .cq'), some (.stay .cs))
  | .comp22, .cps => some (.concat, some (.child 0 .cp), some (.stay .cs))
  | .comp22, .cpsq => some (.concat, some (.stay .cps), some (.child 0 .cq))
  | .comp22, .ca => some (.copy, some (.child 1 .ca), none)
  | .comp22, .cb => some (.copy, some (.child 1 .cb), none)
  | .comp22, .cc => some (.union, some (.child 1 .cc), some (.stay .cqt))
  | .comp22, .cp => some (.concat, some (.child 0 .cp), some (.stay .ct))
  | .comp22, .cq => some (.concat, some (.stay .cqs), some (.child 0 .cq))
  | .comp22, .cd => some (.union, some (.stay .cpsq), some (.child 0 .cd))
  | _, _ => none

theorem ntSpec_stay_valid :
    ∀ (k : RegNTKind) (col col' : RegColor) (d : Fin 2),
      match ntSpec k col with
      | none => True
      | some (_, w0, w1) =>
          (if d.val = 0 then w0 else w1) = some (.stay col') →
            (ntSpec k col').isSome = true ∧ regColorRank col' < regColorRank col := by
  intro k col col' d
  cases k <;> cases col <;> fin_cases d <;>
    simp only [ntSpec, ↓reduceIte, Nat.one_ne_zero,
      Option.some.injEq, WireTarget.stay.injEq, reduceCtorEq, false_implies] <;>
    (rintro rfl; simp [regColorRank])

theorem ntSpec_arity_valid :
    ∀ (k : RegNTKind) (col : RegColor) (d : Fin 2),
      match ntSpec k col with
      | none => True
      | some (op, w0, w1) =>
          (if d.val = 0 then w0 else w1).isSome ↔ d.val < op.expectedArity := by
  intro k col d
  cases k <;> cases col <;> fin_cases d <;> simp [ntSpec, RegNTOp.expectedArity]

theorem ntSpec_nonempty : ∀ k : RegNTKind, ∃ col : RegColor, (ntSpec k col).isSome = true :=
  by decide

/-- Predicate selecting the 3 main parameter colors `(ca, cb, cc)` of a `V₁` context node. -/
def isV1MainColor : RegColor → Bool
  | .ca | .cb | .cc => true
  | _ => false

/-- Predicate selecting the 6 main parameter colors `(ca, cb, cc, cp, cq, cd)` of a `V₂` node. -/
def isV2MainColor : RegColor → Bool
  | .ca | .cb | .cc | .cp | .cq | .cd => true
  | _ => false

theorem ntSpec_child_kind :
    ∀ (k : RegNTKind) (col col' : RegColor) (d dir : Fin 2),
      match ntSpec k col with
      | none => True
      | some (_, w0, w1) =>
          (if d.val = 0 then w0 else w1) = some (.child dir col') →
            match k, dir.val with
            | .subV1, 0 => isV1MainColor col' = true
            | .subV1, 1 => col' = .v0
            | .subV2, 0 => isV2MainColor col' = true
            | .subV2, 1 => col' = .v0
            | .ctxUnion, 0 => col' = .v0
            | .ctxConcat0, 0 => col' = .v0
            | .ctxConcat1, 0 => col' = .v0
            | .comp11, 0 => isV1MainColor col' = true
            | .comp11, 1 => isV1MainColor col' = true
            | .comp12, 0 => isV1MainColor col' = true
            | .comp12, 1 => isV2MainColor col' = true
            | .comp21, 0 => isV2MainColor col' = true
            | .comp21, 1 => isV1MainColor col' = true
            | .comp22, 0 => isV2MainColor col' = true
            | .comp22, 1 => isV2MainColor col' = true
            | _, _ => False := by
  intro k col col' d dir
  cases k <;> cases col <;> fin_cases d <;>
    simp only [ntSpec, ↓reduceIte, Nat.one_ne_zero,
      Option.some.injEq, WireTarget.child.injEq, reduceCtorEq, false_implies] <;>
    (rintro ⟨rfl, rfl⟩; simp [isV1MainColor, isV2MainColor])

theorem ntSpec_v1_active :
    ∀ (k : RegNTKind) (col : RegColor),
      (k = .ctxUnion ∨ k = .ctxConcat0 ∨ k = .ctxConcat1 ∨ k = .comp11) →
      isV1MainColor col = true → (ntSpec k col).isSome = true := by
  decide

theorem ntSpec_v2_active :
    ∀ (k : RegNTKind) (col : RegColor),
      (k = .ctxStar ∨ k = .comp12 ∨ k = .comp21 ∨ k = .comp22) →
      isV2MainColor col = true → (ntSpec k col).isSome = true := by
  decide

/-! ### Full node kind, FO recognizers, and `CircuitNodeSpec` for `Reg(α)` -/

/-- Full node kind in a regular-expression TSLP circuit: either `termOp f` or a `RegNTKind`. -/
inductive RegKind (α : Type*) [Fintype α] [DecidableEq α] : Type _ where
  | termOp (f : (regExpSig α).Sym) : RegKind α
  | nonTerm (nk : RegNTKind) : RegKind α

/-- Equivalence between `RegKind α` and `(regExpSig α).Sym ⊕ RegNTKind`. -/
@[expose] def regKindEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    RegKind α ≃ (regExpSig α).Sym ⊕ RegNTKind where
  toFun | .termOp f => .inl f | .nonTerm nk => .inr nk
  invFun | .inl f => .termOp f | .inr nk => .nonTerm nk
  left_inv k := by cases k <;> rfl
  right_inv k := by cases k <;> rfl

instance (α : Type*) [Fintype α] [DecidableEq α] : DecidableEq (RegKind α) :=
  Equiv.decidableEq (regKindEquiv α)

instance (α : Type*) [Fintype α] [DecidableEq α] : Fintype (RegKind α) :=
  Fintype.ofEquiv _ (regKindEquiv α).symm

private theorem reg_gateLabel_eq_op {α : Type*} [Fintype α] [DecidableEq α]
    (C : SortedCircuit (tslpSignature (regExpSig α))) {u : Fin C.size}
    {a b : TslpOp (regExpSig α)} (hl : C.gateLabel u = .op a) :
    (C.gateLabel u = .op b) ↔ a = b := by
  rw [hl]; exact ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩

/-- Semantic node kind of gate `u` in a copy-free TSLP circuit over `regExpSig α`. -/
@[expose] noncomputable def regKindOf {α : Type*} [Fintype α] [DecidableEq α]
    (C : SortedCircuit (tslpSignature (regExpSig α))) (u : Fin C.size) : RegKind α := by
  classical
  exact match C.gateLabel u with
  | .op (.termOp f) => .termOp f
  | .op .sub =>
      match C.graph.succ u (regD0 α) with
      | some p => if CompReach C (regStarOp α) p then .nonTerm .subV2 else .nonTerm .subV1
      | none => .nonTerm .subV1
  | .op (.ctxOp f idx) =>
      match f with
      | .inr k =>
          match k.val, idx.val with
          | 2, _ => .nonTerm .ctxStar
          | 3, _ => .nonTerm .ctxUnion
          | 4, 0 => .nonTerm .ctxConcat0
          | 4, 1 => .nonTerm .ctxConcat1
          | _, _ => .nonTerm .ctxStar
      | .inl _ => .nonTerm .ctxStar
  | .op .comp =>
      match C.graph.succ u (regD0 α), C.graph.succ u (regD1 α) with
      | some p, some q =>
          if CompReach C (regStarOp α) p then
            if CompReach C (regStarOp α) q then .nonTerm .comp22 else .nonTerm .comp21
          else
            if CompReach C (regStarOp α) q then .nonTerm .comp12 else .nonTerm .comp11
      | _, _ => .nonTerm .comp11
  | .copy => .termOp RegExpSym.empty

/-- FOM formula recognizing whether a gate in a balanced TSLP circuit has node kind `k`. -/
noncomputable def regKindFOM (α : Type*) [Fintype α] [DecidableEq α] (c d : ℕ) :
    RegKind α →
      FOMFormula (ecLanguage (max 1 (tslpSignature (regExpSig α)).maxRank)
        (Option (CircuitLabel (tslpSignature (regExpSig α))))) (Fin 1)
  | .termOp f => ecSomeLabelFOM (.op (.termOp f)) 0
  | .nonTerm .subV1 =>
      FOMFormula.and (ecSomeLabelFOM (.op .sub) 0) <|
        FOMFormula.ex <| FOMFormula.and
          (ecOptEdgeFOM (regD0 α) (some 0) none)
          (FOMFormula.not (compReachFOM (regExpSig α) c d (regStarOp α) none))
  | .nonTerm .subV2 =>
      FOMFormula.and (ecSomeLabelFOM (.op .sub) 0) <|
        FOMFormula.ex <| FOMFormula.and
          (ecOptEdgeFOM (regD0 α) (some 0) none)
          (compReachFOM (regExpSig α) c d (regStarOp α) none)
  | .nonTerm .ctxUnion =>
      FOMFormula.or
        (ecSomeLabelFOM (.op (.ctxOp RegExpSym.union ⟨0, Nat.zero_lt_two⟩)) 0)
        (ecSomeLabelFOM (.op (.ctxOp RegExpSym.union ⟨1, Nat.one_lt_two⟩)) 0)
  | .nonTerm .ctxConcat0 =>
      ecSomeLabelFOM (.op (.ctxOp RegExpSym.concat ⟨0, Nat.zero_lt_two⟩)) 0
  | .nonTerm .ctxConcat1 =>
      ecSomeLabelFOM (.op (.ctxOp RegExpSym.concat ⟨1, Nat.one_lt_two⟩)) 0
  | .nonTerm .ctxStar =>
      ecSomeLabelFOM (.op (regStarOp α)) 0
  | .nonTerm .comp11 =>
      FOMFormula.and (ecSomeLabelFOM (.op .comp) 0) <|
        FOMFormula.ex <| FOMFormula.ex <| FOMFormula.and
          (ecOptEdgeFOM (regD0 α) (some (some 0)) (some none)) <| FOMFormula.and
          (ecOptEdgeFOM (regD1 α) (some (some 0)) none) <| FOMFormula.and
          (FOMFormula.not (compReachFOM (regExpSig α) c d (regStarOp α) (some none)))
          (FOMFormula.not (compReachFOM (regExpSig α) c d (regStarOp α) none))
  | .nonTerm .comp12 =>
      FOMFormula.and (ecSomeLabelFOM (.op .comp) 0) <|
        FOMFormula.ex <| FOMFormula.ex <| FOMFormula.and
          (ecOptEdgeFOM (regD0 α) (some (some 0)) (some none)) <| FOMFormula.and
          (ecOptEdgeFOM (regD1 α) (some (some 0)) none) <| FOMFormula.and
          (FOMFormula.not (compReachFOM (regExpSig α) c d (regStarOp α) (some none)))
          (compReachFOM (regExpSig α) c d (regStarOp α) none)
  | .nonTerm .comp21 =>
      FOMFormula.and (ecSomeLabelFOM (.op .comp) 0) <|
        FOMFormula.ex <| FOMFormula.ex <| FOMFormula.and
          (ecOptEdgeFOM (regD0 α) (some (some 0)) (some none)) <| FOMFormula.and
          (ecOptEdgeFOM (regD1 α) (some (some 0)) none) <| FOMFormula.and
          (compReachFOM (regExpSig α) c d (regStarOp α) (some none))
          (FOMFormula.not (compReachFOM (regExpSig α) c d (regStarOp α) none))
  | .nonTerm .comp22 =>
      FOMFormula.and (ecSomeLabelFOM (.op .comp) 0) <|
        FOMFormula.ex <| FOMFormula.ex <| FOMFormula.and
          (ecOptEdgeFOM (regD0 α) (some (some 0)) (some none)) <| FOMFormula.and
          (ecOptEdgeFOM (regD1 α) (some (some 0)) none) <| FOMFormula.and
          (compReachFOM (regExpSig α) c d (regStarOp α) (some none))
          (compReachFOM (regExpSig α) c d (regStarOp α) none)

theorem regExp_ctxOp_cases {α : Type*} [Fintype α] [DecidableEq α]
    (f : (regExpSig α).Sym) (idx : Fin ((regExpSig α).rank f)) :
    (∃ h : f = RegExpSym.star, idx = h ▸ ⟨0, Nat.zero_lt_one⟩) ∨
    (∃ h : f = RegExpSym.union,
      idx = h ▸ ⟨0, Nat.zero_lt_two⟩ ∨ idx = h ▸ ⟨1, Nat.one_lt_two⟩) ∨
    (∃ h : f = RegExpSym.concat,
      idx = h ▸ ⟨0, Nat.zero_lt_two⟩ ∨ idx = h ▸ ⟨1, Nat.one_lt_two⟩) := by
  rcases regExpSig_sym_cases f with ⟨a, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · exact absurd (Nat.lt_of_lt_of_eq idx.isLt (regExpSig_rank_letter a)) (Nat.not_lt_zero _)
  · exact absurd (Nat.lt_of_lt_of_eq idx.isLt (regExpSig_rank_empty α)) (Nat.not_lt_zero _)
  · exact absurd (Nat.lt_of_lt_of_eq idx.isLt (regExpSig_rank_eps α)) (Nat.not_lt_zero _)
  · left; refine ⟨rfl, Fin.ext ?_⟩
    have := Nat.lt_of_lt_of_eq idx.isLt (regExpSig_rank_star α); dsimp only; omega
  · right; left; refine ⟨rfl, ?_⟩
    have := Nat.lt_of_lt_of_eq idx.isLt (regExpSig_rank_union α)
    by_cases h0 : idx.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by dsimp only; omega))
  · right; right; refine ⟨rfl, ?_⟩
    have := Nat.lt_of_lt_of_eq idx.isLt (regExpSig_rank_concat α)
    by_cases h0 : idx.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by dsimp only; omega))

theorem regCircuit_sub_children {α : Type*} [Fintype α] [DecidableEq α]
    (C : SortedCircuit (tslpSignature (regExpSig α))) {u : Fin C.size}
    (hl : C.gateLabel u = .op .sub) :
    ∃ p x, C.graph.succ u (regD0 α) = some p ∧ C.gateSort p = .ctx ∧
      C.graph.succ u (regD1 α) = some x ∧ C.gateSort x = .term := by
  have hwt := C.wellTyped u; rw [hl] at hwt
  have h0 := hwt.2 (regD0 α); have h1 := hwt.2 (regD1 α)
  simp only [tslpSignature_arity_sub, tslpSignature_argSort_sub, regD0, regD1, Nat.zero_lt_two,
    Nat.one_lt_two, ↓reduceDIte, ↓reduceIte, Nat.one_ne_zero] at h0 h1
  obtain ⟨p, hp0, hps⟩ := h0; obtain ⟨x, hx1, hxs⟩ := h1
  exact ⟨p, x, hp0, hps, hx1, hxs⟩

theorem regCircuit_comp_children {α : Type*} [Fintype α] [DecidableEq α]
    (C : SortedCircuit (tslpSignature (regExpSig α))) {u : Fin C.size}
    (hl : C.gateLabel u = .op .comp) :
    ∃ p q, C.graph.succ u (regD0 α) = some p ∧ C.gateSort p = .ctx ∧
      C.graph.succ u (regD1 α) = some q ∧ C.gateSort q = .ctx := by
  have hwt := C.wellTyped u; rw [hl] at hwt
  have h0 := hwt.2 (regD0 α); have h1 := hwt.2 (regD1 α)
  simp only [tslpSignature_arity_comp, tslpSignature_argSort_comp, regD0, regD1, Nat.zero_lt_two,
    Nat.one_lt_two, ↓reduceDIte] at h0 h1
  obtain ⟨p, hp0, hps⟩ := h0; obtain ⟨q, hq1, hqs⟩ := h1
  exact ⟨p, q, hp0, hps, hq1, hqs⟩

theorem regCircuit_ctxOp1_child {α : Type*} [Fintype α] [DecidableEq α]
    (C : SortedCircuit (tslpSignature (regExpSig α))) {u : Fin C.size}
    {f : (regExpSig α).Sym} {idx : Fin ((regExpSig α).rank f)}
    (hr2 : (regExpSig α).rank f = 2) (hl : C.gateLabel u = .op (.ctxOp f idx)) :
    ∃ y, C.graph.succ u (regD0 α) = some y ∧ C.gateSort y = .term := by
  have hwt := C.wellTyped u; rw [hl] at hwt
  have h0 := hwt.2 (regD0 α)
  simp only [tslpSignature_arity_ctxOp, tslpSignature_argSort_ctxOp, regD0, hr2,
    show 0 < 2 - 1 by decide, ↓reduceDIte] at h0
  exact h0

theorem realize_regKindFOM {α : Type*} [Fintype α] [DecidableEq α] {c d : ℕ}
    (C : SortedCircuit (tslpSignature (regExpSig α))) (hcf : C.CopyFree)
    (hdep : C.depth ≤ c * Nat.log 2 C.size + d) (k : RegKind α) (u : Fin 1 → Fin C.size) :
    ((regKindFOM α c d k).Realize (inst := (C.graph.withMarked C.out).toECStructure) u) ↔
      regKindOf C (u 0) = k := by
  let _ := (C.graph.withMarked C.out).toECStructure
  classical
  cases hl0 : C.gateLabel (u 0) with
  | copy => exact absurd hl0 (hcf (u 0))
  | op op0 =>
      obtain ⟨op, hl⟩ : ∃ op : TslpOp (regExpSig α), C.gateLabel (u 0) = .op op := ⟨op0, hl0⟩
      clear hl0 op0
      cases k with
      | termOp f =>
          simp only [regKindFOM, realize_ecSomeLabelFOM, reg_gateLabel_eq_op C hl]
          simp only [regKindOf, hl]
          cases op with
          | termOp g => simp
          | sub =>
              obtain ⟨p, _, hp, _, _, _⟩ := regCircuit_sub_children C hl
              simp only [hp]; split_ifs <;> simp
          | ctxOp g idx =>
              rcases regExp_ctxOp_cases g idx with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
                ⟨rfl, rfl | rfl⟩ <;>
                exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
          | comp =>
              obtain ⟨p, q, hp, _, hq, _⟩ := regCircuit_comp_children C hl
              simp only [hp, hq]; split_ifs <;> simp
      | nonTerm nk =>
          cases nk with
          | subV1 | subV2 =>
              simp only [regKindFOM, FOMFormula.realize_and, FOMFormula.realize_ex,
                FOMFormula.realize_not, realize_ecSomeLabelFOM, realize_ecOptEdgeFOM,
                realize_compReachFOM C hdep, Option.elim_some, Option.elim_none,
                reg_gateLabel_eq_op C hl]
              simp only [regKindOf, hl]
              cases op with
              | sub =>
                  obtain ⟨p, _, hp, _, _, _⟩ := regCircuit_sub_children C hl
                  simp only [hp, true_and, Option.some.injEq, exists_eq_left']
                  split_ifs with hr <;> simp [hr]
              | termOp _ => simp
              | ctxOp g idx =>
                  rcases regExp_ctxOp_cases g idx with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
                    ⟨rfl, rfl | rfl⟩ <;>
                    exact ⟨fun h => (by cases h.1), fun h => (by cases h)⟩
              | comp =>
                  obtain ⟨p, q, hp, _, hq, _⟩ := regCircuit_comp_children C hl
                  simp only [hp, hq]; split_ifs <;> simp
          | ctxUnion =>
              simp only [regKindFOM, FOMFormula.realize_or, realize_ecSomeLabelFOM,
                reg_gateLabel_eq_op C hl]
              simp only [regKindOf, hl]
              cases op with
              | ctxOp g idx =>
                  rcases regExp_ctxOp_cases g idx with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
                    ⟨rfl, rfl | rfl⟩ <;>
                    first | exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
                          | exact ⟨fun _ => rfl, fun _ => Or.inr rfl⟩
                          | exact ⟨(by rintro (h | h) <;> cases h), fun h => (by cases h)⟩
              | termOp _ => simp
              | sub =>
                  obtain ⟨p, _, hp, _, _, _⟩ := regCircuit_sub_children C hl
                  simp only [hp]; split_ifs <;> simp
              | comp =>
                  obtain ⟨p, q, hp, _, hq, _⟩ := regCircuit_comp_children C hl
                  simp only [hp, hq]; split_ifs <;> simp
          | ctxConcat0 | ctxConcat1 | ctxStar =>
              simp only [regKindFOM, realize_ecSomeLabelFOM, reg_gateLabel_eq_op C hl]
              simp only [regKindOf, hl]
              cases op with
              | ctxOp g idx =>
                  rcases regExp_ctxOp_cases g idx with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
                    ⟨rfl, rfl | rfl⟩ <;>
                    first | exact ⟨fun _ => rfl, fun _ => rfl⟩
                          | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
              | termOp _ => simp [regStarOp]
              | sub =>
                  obtain ⟨p, _, hp, _, _, _⟩ := regCircuit_sub_children C hl
                  simp only [hp]; split_ifs <;> simp [regStarOp]
              | comp =>
                  obtain ⟨p, q, hp, _, hq, _⟩ := regCircuit_comp_children C hl
                  simp only [hp, hq]; split_ifs <;> simp [regStarOp]
          | comp11 | comp12 | comp21 | comp22 =>
              simp only [regKindFOM, FOMFormula.realize_and, FOMFormula.realize_ex,
                FOMFormula.realize_not, realize_ecSomeLabelFOM, realize_ecOptEdgeFOM,
                realize_compReachFOM C hdep, Option.elim_some, Option.elim_none,
                reg_gateLabel_eq_op C hl]
              simp only [regKindOf, hl]
              cases op with
              | comp =>
                  obtain ⟨p, q, hp, _, hq, _⟩ := regCircuit_comp_children C hl
                  simp only [hp, hq, true_and, Option.some.injEq]
                  by_cases hp2 : CompReach C (regStarOp α) p <;>
                    by_cases hq2 : CompReach C (regStarOp α) q <;> simp [hp2, hq2]
              | termOp _ => simp
              | sub =>
                  obtain ⟨p, _, hp, _, _, _⟩ := regCircuit_sub_children C hl
                  simp only [hp]; split_ifs <;> simp
              | ctxOp g idx =>
                  rcases regExp_ctxOp_cases g idx with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
                    ⟨rfl, rfl | rfl⟩ <;>
                    exact ⟨fun h => (by cases h.1), fun h => (by cases h)⟩

/-- Lift a 2-direction wire target to the full fan-in of `tslpSignature (regExpSig α)`. -/
@[expose] def liftRegWire (α : Type*) [Fintype α] [DecidableEq α] :
    WireTarget 2 RegColor → WireTarget (max 1 (tslpSignature (regExpSig α)).maxRank) RegColor
  | .stay c => .stay c
  | .child dir c => .child (if dir.val = 0 then regD0 α else regD1 α) c

/-- Local `CircuitNodeSpec` translating balanced TSLPs over `regExpSig α` into circuits. -/
@[expose] noncomputable def regExpNodeSpec (α : Type*) [Fintype α] [DecidableEq α] (c d : ℕ) :
    CircuitNodeSpec (regExpSig α) c d (RegKind α) RegColor where
  colEquiv := regColorEquiv24.trans
    (finCongr ((Fintype.card_congr regColorEquiv24).trans (Fintype.card_fin 24)).symm)
  mainCol := .v0
  mainCol_zero := rfl
  colRank := regColorRank
  maxRank := 7
  colRank_le col := by cases col <;> decide
  kindOf := regKindOf
  kindFOM := regKindFOM α c d
  realize_kindFOM C hcf _ hdep k u := realize_regKindFOM C hcf hdep k u
  active
    | .termOp _, .v0 => true
    | .termOp _, _ => false
    | .nonTerm nk, col => (ntSpec nk col).isSome
  gateLab
    | .termOp f, _ => .op f
    | .nonTerm nk, col =>
        match ntSpec nk col with
        | none => .op RegExpSym.empty
        | some (op, _, _) => op.toLabel α
  wire
    | .termOp f, .v0, idx =>
        if h : idx.val < (regExpSig α).rank f then
          some (.child ⟨idx.val, by
            have := regExpSig_rank_le α f; rw [tslp_regExpSig_maxRank]; omega⟩ .v0)
        else none
    | .termOp _, _, _ => none
    | .nonTerm nk, col, idx =>
        match ntSpec nk col with
        | none => none
        | some (_, w0, w1) => (if idx.val = 0 then w0 else w1).map (liftRegWire α)
  active_nonempty k := by
    cases k with
    | termOp _ => exact ⟨.v0, rfl⟩
    | nonTerm nk => exact ntSpec_nonempty nk
  term_mainCol_active C hcf _ _ u hsort := by
    cases hl : C.gateLabel u with
    | copy => exact absurd hl (hcf u)
    | op op =>
        have hwt := C.wellTyped u; rw [hl, hsort] at hwt
        cases op with
        | termOp f => simp [regKindOf, hl]
        | sub =>
            obtain ⟨p, _, hp, _, _, _⟩ := regCircuit_sub_children C hl
            simp only [regKindOf, hl, hp]
            split_ifs <;> rfl
        | ctxOp _ _ => simp only [tslpSignature_outSort_ctxOp] at hwt; cases hwt.1
        | comp => simp only [tslpSignature_outSort_comp] at hwt; cases hwt.1
  singleton_only_main C hcf hout _ h1 u col hact := by
    have hu_out : u = C.out := Fin.ext (by omega)
    have hsort : C.gateSort u = .term := hu_out ▸ hout
    cases hl : C.gateLabel u with
    | copy => exact absurd hl (hcf u)
    | op op =>
        have hwt := C.wellTyped u; rw [hl, hsort] at hwt
        cases op with
        | termOp f =>
            simp only [regKindOf, hl] at hact
            cases col <;> simp at hact ⊢
        | sub =>
            obtain ⟨p, _, hp, _, _, _⟩ := regCircuit_sub_children C hl
            have hup : u = p := Fin.ext (by omega)
            exact absurd (Relation.TransGen.single ⟨regD0 α, hup ▸ hp⟩) (C.acyclic u)
        | ctxOp _ _ => simp only [tslpSignature_outSort_ctxOp] at hwt; cases hwt.1
        | comp => simp only [tslpSignature_outSort_comp] at hwt; cases hwt.1
  stay_valid k col idx col' hact hw := by
    cases k with
    | termOp f =>
        cases col with
        | v0 => dsimp only at hw; split_ifs at hw; cases hw
        | _ => simp at hact
    | nonTerm nk =>
        dsimp only at hact hw
        have hidx : idx.val < 2 := by
          have := idx.isLt; simpa [regExpSig_maxRank] using this
        have hst := ntSpec_stay_valid nk col col' ⟨idx.val, hidx⟩
        cases hsp : ntSpec nk col with
        | none => rw [hsp] at hact; simp at hact
        | some triple =>
            rcases triple with ⟨op, w0, w1⟩
            rw [hsp] at hw hst; dsimp only at hw hst
            cases hw0 : (if idx.val = 0 then w0 else w1) with
            | none => rw [hw0] at hw; simp at hw
            | some tgt =>
                rw [hw0] at hw
                cases tgt with
                | stay c'' =>
                    simp only [Option.map_some, liftRegWire, Option.some.injEq,
                      WireTarget.stay.injEq] at hw
                    subst hw
                    exact hst hw0
                | child _ _ => simp [liftRegWire] at hw
  child_valid C hcf _ _ u col idx dir col' hact hw := by
    have hterm_active : ∀ v : Fin C.size, C.gateSort v = .term →
        (match regKindOf C v, RegColor.v0 with
          | .termOp _, .v0 => true
          | .termOp _, _ => false
          | .nonTerm nk, c => (ntSpec nk c).isSome) = true := by
      intro v hvs
      cases hlv : C.gateLabel v with
      | copy => exact absurd hlv (hcf v)
      | op opv =>
          have hwtv := C.wellTyped v; rw [hlv, hvs] at hwtv
          cases opv with
          | termOp _ => simp [regKindOf, hlv]
          | sub =>
              obtain ⟨p, _, hp, _, _, _⟩ := regCircuit_sub_children C hlv
              simp only [regKindOf, hlv, hp]; split_ifs <;> rfl
          | ctxOp _ _ => simp only [tslpSignature_outSort_ctxOp] at hwtv; cases hwtv.1
          | comp => simp only [tslpSignature_outSort_comp] at hwtv; cases hwtv.1
    have hctx_v1 : ∀ v : Fin C.size, C.gateSort v = .ctx → ¬ CompReach C (regStarOp α) v →
        isV1MainColor col' = true →
        match regKindOf C v with
        | .termOp _ => False
        | .nonTerm nk => (ntSpec nk col').isSome = true := by
      intro v hvs hnv2 hmc
      cases hlv : C.gateLabel v with
      | copy => exact absurd hlv (hcf v)
      | op opv =>
          have hwtv := C.wellTyped v; rw [hlv, hvs] at hwtv
          cases opv with
          | termOp _ => simp only [tslpSignature_outSort_termOp] at hwtv; cases hwtv.1
          | sub => simp only [tslpSignature_outSort_sub] at hwtv; cases hwtv.1
          | ctxOp g gidx =>
              rcases regExp_ctxOp_cases g gidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
                ⟨rfl, rfl | rfl⟩
              · exact absurd ((compReach_of_ne_comp C (regStarOp α)
                  (by rw [hlv]; rintro ⟨⟩)).mpr hlv) hnv2
              · have hk : regKindOf C v = .nonTerm .ctxUnion := by
                  dsimp only [regKindOf]; rw [hlv]; rfl
                rw [hk]; exact ntSpec_v1_active .ctxUnion col' (Or.inl rfl) hmc
              · have hk : regKindOf C v = .nonTerm .ctxUnion := by
                  dsimp only [regKindOf]; rw [hlv]; rfl
                rw [hk]; exact ntSpec_v1_active .ctxUnion col' (Or.inl rfl) hmc
              · have hk : regKindOf C v = .nonTerm .ctxConcat0 := by
                  dsimp only [regKindOf]; rw [hlv]; rfl
                rw [hk]; exact ntSpec_v1_active .ctxConcat0 col' (Or.inr (Or.inl rfl)) hmc
              · have hk : regKindOf C v = .nonTerm .ctxConcat1 := by
                  dsimp only [regKindOf]; rw [hlv]; rfl
                rw [hk]; exact ntSpec_v1_active .ctxConcat1 col' (Or.inr (Or.inr (Or.inl rfl))) hmc
          | comp =>
              obtain ⟨p, q, hp, _, hq, _⟩ := regCircuit_comp_children C hlv
              have hcr := compReach_comp C (targetOp := regStarOp α) (by rintro ⟨⟩) hlv hp hq
              have hnp : ¬ CompReach C (regStarOp α) p := fun h => hnv2 (hcr.mpr (Or.inl h))
              have hnq : ¬ CompReach C (regStarOp α) q := fun h => hnv2 (hcr.mpr (Or.inr h))
              simp only [regKindOf, hlv, hp, hq, hnp, hnq, ↓reduceIte]
              exact ntSpec_v1_active .comp11 col' (Or.inr (Or.inr (Or.inr rfl))) hmc
    have hctx_v2 : ∀ v : Fin C.size, C.gateSort v = .ctx → CompReach C (regStarOp α) v →
        isV2MainColor col' = true →
        match regKindOf C v with
        | .termOp _ => False
        | .nonTerm nk => (ntSpec nk col').isSome = true := by
      intro v hvs hv2 hmc
      cases hlv : C.gateLabel v with
      | copy => exact absurd hlv (hcf v)
      | op opv =>
          have hwtv := C.wellTyped v; rw [hlv, hvs] at hwtv
          cases opv with
          | termOp _ => simp only [tslpSignature_outSort_termOp] at hwtv; cases hwtv.1
          | sub => simp only [tslpSignature_outSort_sub] at hwtv; cases hwtv.1
          | ctxOp g gidx =>
              have hst := (compReach_of_ne_comp C (regStarOp α)
                (by rw [hlv]; rintro ⟨⟩)).mp hv2
              rw [hlv] at hst; injection hst with hop
              simp only [regStarOp] at hop
              cases hop
              have hk : regKindOf C v = .nonTerm .ctxStar := by
                dsimp only [regKindOf]; rw [hlv]; rfl
              rw [hk]; exact ntSpec_v2_active .ctxStar col' (Or.inl rfl) hmc
          | comp =>
              obtain ⟨p, q, hp, _, hq, _⟩ := regCircuit_comp_children C hlv
              have hcr :=
                (compReach_comp C (targetOp := regStarOp α) (by rintro ⟨⟩) hlv hp hq).mp hv2
              simp only [regKindOf, hlv, hp, hq]
              by_cases hp2 : CompReach C (regStarOp α) p <;>
                by_cases hq2 : CompReach C (regStarOp α) q
              · simp only [hp2, hq2, ↓reduceIte]
                exact ntSpec_v2_active .comp22 col' (Or.inr (Or.inr (Or.inr rfl))) hmc
              · simp only [hp2, hq2, ↓reduceIte]
                exact ntSpec_v2_active .comp21 col' (Or.inr (Or.inr (Or.inl rfl))) hmc
              · simp only [hp2, hq2, ↓reduceIte]
                exact ntSpec_v2_active .comp12 col' (Or.inr (Or.inl rfl)) hmc
              · exact absurd hcr (by tauto)
    cases hl : C.gateLabel u with
    | copy => exact absurd hl (hcf u)
    | op op =>
        cases op with
        | termOp f =>
            simp only [regKindOf, hl] at hact hw
            cases col with
            | v0 =>
                dsimp only at hw
                split_ifs at hw with hlt
                injection hw with hw'; injection hw' with hdir hcol'
                subst hcol'
                have hwt := C.wellTyped u; rw [hl] at hwt
                have hi := hwt.2 dir
                have hdv : dir.val = idx.val := congrArg Fin.val hdir.symm
                simp only [tslpSignature_arity_termOp, tslpSignature_argSort_termOp, hdv, hlt,
                  ↓reduceDIte] at hi
                obtain ⟨v, hsv, hvs⟩ := hi
                exact ⟨v, hsv, hterm_active v hvs⟩
            | _ => simp at hact
        | sub =>
            obtain ⟨p, x, hp, hps, hx, hxs⟩ := regCircuit_sub_children C hl
            have hidx : idx.val < 2 := by
              have := idx.isLt; simpa [regExpSig_maxRank] using this
            by_cases hp2 : CompReach C (regStarOp α) p
            · simp only [regKindOf, hl, hp, hp2, ↓reduceIte] at hact hw
              cases hsp : ntSpec .subV2 col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩
                  rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftRegWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          have hck := ntSpec_child_kind .subV2 col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; have hck' := hck hw0
                          fin_cases d'
                          · simp only [↓reduceIte] at hck' ⊢
                            refine ⟨p, hp, ?_⟩
                            have hv := hctx_v2 p hps hp2 hck'
                            cases hkp : regKindOf C p with
                            | termOp _ => rw [hkp] at hv; exact hv.elim
                            | nonTerm nk => rw [hkp] at hv; exact hv
                          · simp only [Nat.one_ne_zero, ↓reduceIte] at hck' ⊢
                            subst hck'; exact ⟨x, hx, hterm_active x hxs⟩
            · simp only [regKindOf, hl, hp, hp2, ↓reduceIte] at hact hw
              cases hsp : ntSpec .subV1 col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩
                  rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftRegWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          have hck := ntSpec_child_kind .subV1 col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; have hck' := hck hw0
                          fin_cases d'
                          · simp only [↓reduceIte] at hck' ⊢
                            refine ⟨p, hp, ?_⟩
                            have hv := hctx_v1 p hps hp2 hck'
                            cases hkp : regKindOf C p with
                            | termOp _ => rw [hkp] at hv; exact hv.elim
                            | nonTerm nk => rw [hkp] at hv; exact hv
                          · simp only [Nat.one_ne_zero, ↓reduceIte] at hck' ⊢
                            subst hck'; exact ⟨x, hx, hterm_active x hxs⟩
        | ctxOp g gidx =>
            have hidx : idx.val < 2 := by
              have := idx.isLt; simpa [regExpSig_maxRank] using this
            rcases regExp_ctxOp_cases g gidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
            · have hk : regKindOf C u = .nonTerm .ctxStar := by dsimp only [regKindOf]; rw [hl]; rfl
              rw [hk] at hact hw; dsimp only at hact hw
              cases hsp : ntSpec .ctxStar col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩; rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          have hck := ntSpec_child_kind .ctxStar col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; exact False.elim (hck hw0)
            · obtain ⟨y, hy, hys⟩ := regCircuit_ctxOp1_child C (by rfl) hl
              have hk : regKindOf C u = .nonTerm .ctxUnion := by
                dsimp only [regKindOf]; rw [hl]; rfl
              rw [hk] at hact hw; dsimp only at hact hw
              cases hsp : ntSpec .ctxUnion col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩; rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftRegWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          have hck := ntSpec_child_kind .ctxUnion col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; have hck' := hck hw0
                          fin_cases d'
                          · simp only [↓reduceIte] at hck' ⊢
                            subst hck'; exact ⟨y, hy, hterm_active y hys⟩
                          · simp at hck'
            · obtain ⟨y, hy, hys⟩ := regCircuit_ctxOp1_child C (by rfl) hl
              have hk : regKindOf C u = .nonTerm .ctxUnion := by
                dsimp only [regKindOf]; rw [hl]; rfl
              rw [hk] at hact hw; dsimp only at hact hw
              cases hsp : ntSpec .ctxUnion col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩; rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftRegWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          have hck := ntSpec_child_kind .ctxUnion col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; have hck' := hck hw0
                          fin_cases d'
                          · simp only [↓reduceIte] at hck' ⊢
                            subst hck'; exact ⟨y, hy, hterm_active y hys⟩
                          · simp at hck'
            · obtain ⟨y, hy, hys⟩ := regCircuit_ctxOp1_child C (by rfl) hl
              have hk : regKindOf C u = .nonTerm .ctxConcat0 := by
                dsimp only [regKindOf]; rw [hl]; rfl
              rw [hk] at hact hw; dsimp only at hact hw
              cases hsp : ntSpec .ctxConcat0 col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩; rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftRegWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          have hck := ntSpec_child_kind .ctxConcat0 col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; have hck' := hck hw0
                          fin_cases d'
                          · simp only [↓reduceIte] at hck' ⊢
                            subst hck'; exact ⟨y, hy, hterm_active y hys⟩
                          · simp at hck'
            · obtain ⟨y, hy, hys⟩ := regCircuit_ctxOp1_child C (by rfl) hl
              have hk : regKindOf C u = .nonTerm .ctxConcat1 := by
                dsimp only [regKindOf]; rw [hl]; rfl
              rw [hk] at hact hw; dsimp only at hact hw
              cases hsp : ntSpec .ctxConcat1 col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩; rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftRegWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          have hck := ntSpec_child_kind .ctxConcat1 col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; have hck' := hck hw0
                          fin_cases d'
                          · simp only [↓reduceIte] at hck' ⊢
                            subst hck'; exact ⟨y, hy, hterm_active y hys⟩
                          · simp at hck'
        | comp =>
            obtain ⟨p, q, hp, hps, hq, hqs⟩ := regCircuit_comp_children C hl
            have hidx : idx.val < 2 := by
              have := idx.isLt; simpa [regExpSig_maxRank] using this
            by_cases hp2 : CompReach C (regStarOp α) p <;>
              by_cases hq2 : CompReach C (regStarOp α) q
            · simp only [regKindOf, hl, hp, hq, hp2, hq2, ↓reduceIte] at hact hw
              cases hsp : ntSpec .comp22 col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩; rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftRegWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          have hck := ntSpec_child_kind .comp22 col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; have hck' := hck hw0
                          fin_cases d'
                          · simp only [↓reduceIte] at hck' ⊢
                            refine ⟨p, hp, ?_⟩
                            have hv := hctx_v2 p hps hp2 hck'
                            cases hkp : regKindOf C p with
                            | termOp _ => rw [hkp] at hv; exact hv.elim
                            | nonTerm nk => rw [hkp] at hv; exact hv
                          · simp only [Nat.one_ne_zero, ↓reduceIte] at hck' ⊢
                            refine ⟨q, hq, ?_⟩
                            have hv := hctx_v2 q hqs hq2 hck'
                            cases hkq : regKindOf C q with
                            | termOp _ => rw [hkq] at hv; exact hv.elim
                            | nonTerm nk => rw [hkq] at hv; exact hv
            · simp only [regKindOf, hl, hp, hq, hp2, hq2, ↓reduceIte] at hact hw
              cases hsp : ntSpec .comp21 col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩; rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftRegWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          have hck := ntSpec_child_kind .comp21 col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; have hck' := hck hw0
                          fin_cases d'
                          · simp only [↓reduceIte] at hck' ⊢
                            refine ⟨p, hp, ?_⟩
                            have hv := hctx_v2 p hps hp2 hck'
                            cases hkp : regKindOf C p with
                            | termOp _ => rw [hkp] at hv; exact hv.elim
                            | nonTerm nk => rw [hkp] at hv; exact hv
                          · simp only [Nat.one_ne_zero, ↓reduceIte] at hck' ⊢
                            refine ⟨q, hq, ?_⟩
                            have hv := hctx_v1 q hqs hq2 hck'
                            cases hkq : regKindOf C q with
                            | termOp _ => rw [hkq] at hv; exact hv.elim
                            | nonTerm nk => rw [hkq] at hv; exact hv
            · simp only [regKindOf, hl, hp, hq, hp2, hq2, ↓reduceIte] at hact hw
              cases hsp : ntSpec .comp12 col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩; rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftRegWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          have hck := ntSpec_child_kind .comp12 col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; have hck' := hck hw0
                          fin_cases d'
                          · simp only [↓reduceIte] at hck' ⊢
                            refine ⟨p, hp, ?_⟩
                            have hv := hctx_v1 p hps hp2 hck'
                            cases hkp : regKindOf C p with
                            | termOp _ => rw [hkp] at hv; exact hv.elim
                            | nonTerm nk => rw [hkp] at hv; exact hv
                          · simp only [Nat.one_ne_zero, ↓reduceIte] at hck' ⊢
                            refine ⟨q, hq, ?_⟩
                            have hv := hctx_v2 q hqs hq2 hck'
                            cases hkq : regKindOf C q with
                            | termOp _ => rw [hkq] at hv; exact hv.elim
                            | nonTerm nk => rw [hkq] at hv; exact hv
            · simp only [regKindOf, hl, hp, hq, hp2, hq2, ↓reduceIte] at hact hw
              cases hsp : ntSpec .comp11 col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩; rw [hsp] at hw; dsimp only at hw
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw
                      cases tgt with
                      | stay _ => simp [liftRegWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftRegWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          have hck := ntSpec_child_kind .comp11 col c' ⟨idx.val, hidx⟩ d'
                          rw [hsp] at hck; dsimp only at hck; have hck' := hck hw0
                          fin_cases d'
                          · simp only [↓reduceIte] at hck' ⊢
                            refine ⟨p, hp, ?_⟩
                            have hv := hctx_v1 p hps hp2 hck'
                            cases hkp : regKindOf C p with
                            | termOp _ => rw [hkp] at hv; exact hv.elim
                            | nonTerm nk => rw [hkp] at hv; exact hv
                          · simp only [Nat.one_ne_zero, ↓reduceIte] at hck' ⊢
                            refine ⟨q, hq, ?_⟩
                            have hv := hctx_v1 q hqs hq2 hck'
                            cases hkq : regKindOf C q with
                            | termOp _ => rw [hkq] at hv; exact hv.elim
                            | nonTerm nk => rw [hkq] at hv; exact hv
  wire_arity k col hact := by
    cases k with
    | termOp f =>
        cases col with
        | v0 =>
            intro idx; dsimp only; split_ifs with hlt <;> simp [hlt]
        | _ => simp at hact
    | nonTerm nk =>
        dsimp only at hact ⊢
        cases hsp : ntSpec nk col with
        | none => rw [hsp] at hact; simp at hact
        | some triple =>
            rcases triple with ⟨op, w0, w1⟩
            dsimp only
            have har : ∀ idx : Fin (max 1 (regExpSig α).toSortedSignature.maxRank),
                ((if idx.val = 0 then w0 else w1).map (liftRegWire α)).isSome ↔
                  idx.val < op.expectedArity := fun idx => by
              have hidx : idx.val < 2 := by
                have := idx.isLt; simpa [regExpSig_maxRank] using this
              have h1 := ntSpec_arity_valid nk col ⟨idx.val, hidx⟩
              rw [hsp] at h1
              simpa [Option.isSome_map] using h1
            cases op with
            | empty => intro idx; exact har idx
            | eps => intro idx; exact har idx
            | star => intro idx; exact har idx
            | union => intro idx; exact har idx
            | concat => intro idx; exact har idx
            | copy =>
                refine ⟨by simpa only [Fin.val_zero] using
                  (har ⟨0, by rw [regExpSig_maxRank]; decide⟩).mpr Nat.zero_lt_one,
                  fun idx hne => ?_⟩
                have hnot : ¬ ((if idx.val = 0 then w0 else w1).map (liftRegWire α)).isSome := by
                  rw [har idx]; simp [RegNTOp.expectedArity]; omega
                exact Option.not_isSome_iff_eq_none.mp hnot

/-! ### Public specification API lemmas for `regExpNodeSpec` -/

theorem regD0_val (α : Type*) [Fintype α] [DecidableEq α] : (regD0 α).val = 0 := by rfl
theorem regD1_val (α : Type*) [Fintype α] [DecidableEq α] : (regD1 α).val = 1 := by rfl
theorem regStarOp_eq (α : Type*) [Fintype α] [DecidableEq α] :
    regStarOp α = .ctxOp RegExpSym.star ⟨0, Nat.zero_lt_one⟩ := by rfl

section RegExpSpecAPI

variable {α : Type*} [Fintype α] [DecidableEq α] {c d : ℕ}

theorem regExpNodeSpec_kindOf_termOp (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u : Fin C.size} {f : (regExpSig α).Sym} (hl : C.gateLabel u = .op (.termOp f)) :
    (regExpNodeSpec α c d).kindOf C u = .termOp f := by
  simp only [regExpNodeSpec, regKindOf, hl]

theorem regExpNodeSpec_wire_termOp (f : (regExpSig α).Sym) (i : Fin ((regExpSig α).rank f)) :
    (regExpNodeSpec α c d).wire (.termOp f) .v0
      ⟨i.val, lt_of_lt_of_le i.isLt
        (((regExpSig α).toSortedSignature.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
      some (.child ⟨i.val, lt_of_lt_of_le i.isLt
        (((tslpSignature (regExpSig α)).arity_le_maxRank (.termOp f)).trans
          (Nat.le_max_right _ _))⟩ .v0) := by
  simp only [regExpNodeSpec, i.isLt, ↓reduceDIte]

theorem regExpNodeSpec_kindOf_subV1 (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u p : Fin C.size} (hl : C.gateLabel u = .op .sub) (hp : C.graph.succ u (regD0 α) = some p)
    (hnp : ¬ CompReach C (regStarOp α) p) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .subV1 := by
  simp only [regExpNodeSpec, regKindOf, hl, hp, hnp, ↓reduceIte]

theorem regExpNodeSpec_kindOf_subV2 (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u p : Fin C.size} (hl : C.gateLabel u = .op .sub) (hp : C.graph.succ u (regD0 α) = some p)
    (hp2 : CompReach C (regStarOp α) p) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .subV2 := by
  simp only [regExpNodeSpec, regKindOf, hl, hp, hp2, ↓reduceIte]

theorem regExpNodeSpec_kindOf_ctxStar (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u : Fin C.size} (hl : C.gateLabel u = .op (regStarOp α)) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .ctxStar := by
  dsimp only [regExpNodeSpec, regKindOf]; rw [hl]; rfl

theorem regExpNodeSpec_kindOf_ctxUnion0 (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u : Fin C.size} (hl : C.gateLabel u = .op (.ctxOp RegExpSym.union ⟨0, Nat.zero_lt_two⟩)) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .ctxUnion := by
  dsimp only [regExpNodeSpec, regKindOf]; rw [hl]; rfl

theorem regExpNodeSpec_kindOf_ctxUnion1 (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u : Fin C.size} (hl : C.gateLabel u = .op (.ctxOp RegExpSym.union ⟨1, Nat.one_lt_two⟩)) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .ctxUnion := by
  dsimp only [regExpNodeSpec, regKindOf]; rw [hl]; rfl

theorem regExpNodeSpec_kindOf_ctxConcat0 (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u : Fin C.size} (hl : C.gateLabel u = .op (.ctxOp RegExpSym.concat ⟨0, Nat.zero_lt_two⟩)) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .ctxConcat0 := by
  dsimp only [regExpNodeSpec, regKindOf]; rw [hl]; rfl

theorem regExpNodeSpec_kindOf_ctxConcat1 (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u : Fin C.size} (hl : C.gateLabel u = .op (.ctxOp RegExpSym.concat ⟨1, Nat.one_lt_two⟩)) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .ctxConcat1 := by
  dsimp only [regExpNodeSpec, regKindOf]; rw [hl]; rfl

theorem regExpNodeSpec_kindOf_comp11 (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u p q : Fin C.size} (hl : C.gateLabel u = .op .comp)
    (hp : C.graph.succ u (regD0 α) = some p) (hq : C.graph.succ u (regD1 α) = some q)
    (hnp : ¬ CompReach C (regStarOp α) p) (hnq : ¬ CompReach C (regStarOp α) q) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .comp11 := by
  simp only [regExpNodeSpec, regKindOf, hl, hp, hq, hnp, hnq, ↓reduceIte]

theorem regExpNodeSpec_kindOf_comp12 (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u p q : Fin C.size} (hl : C.gateLabel u = .op .comp)
    (hp : C.graph.succ u (regD0 α) = some p) (hq : C.graph.succ u (regD1 α) = some q)
    (hnp : ¬ CompReach C (regStarOp α) p) (hq2 : CompReach C (regStarOp α) q) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .comp12 := by
  simp only [regExpNodeSpec, regKindOf, hl, hp, hq, hnp, hq2, ↓reduceIte]

theorem regExpNodeSpec_kindOf_comp21 (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u p q : Fin C.size} (hl : C.gateLabel u = .op .comp)
    (hp : C.graph.succ u (regD0 α) = some p) (hq : C.graph.succ u (regD1 α) = some q)
    (hp2 : CompReach C (regStarOp α) p) (hnq : ¬ CompReach C (regStarOp α) q) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .comp21 := by
  simp only [regExpNodeSpec, regKindOf, hl, hp, hq, hp2, hnq, ↓reduceIte]

theorem regExpNodeSpec_kindOf_comp22 (C : SortedCircuit (tslpSignature (regExpSig α)))
    {u p q : Fin C.size} (hl : C.gateLabel u = .op .comp)
    (hp : C.graph.succ u (regD0 α) = some p) (hq : C.graph.succ u (regD1 α) = some q)
    (hp2 : CompReach C (regStarOp α) p) (hq2 : CompReach C (regStarOp α) q) :
    (regExpNodeSpec α c d).kindOf C u = .nonTerm .comp22 := by
  simp only [regExpNodeSpec, regKindOf, hl, hp, hq, hp2, hq2, ↓reduceIte]

end RegExpSpecAPI

end RegExpBalance

end Papers.arxiv_1704_08705
