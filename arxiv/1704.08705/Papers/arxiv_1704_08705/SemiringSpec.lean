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
public import Papers.arxiv_1704_08705.SemiringLinFunc
import Mathlib.Tactic.IntervalCases

/-!
# Semiring Node Specification for 16-Form Guarded Transduction

Defines the 12-color acyclic `CircuitNodeSpec` (`semiringNodeSpec`) translating any copy-free
depth-bounded TSLP circuit over `tslpSignature (semiringSig C)` into a circuit (with copy gates)
over `(semiringSig C).toSortedSignature` computing the 16-form linear term functions
`x ↦ c₁? + (a? · x · b?) + c₂?` for arbitrary semirings `(R, +, ·)` without `0`, `1`, or
commutativity of `+` or `·` (Theorem 6.3 of `arXiv:1704.08705`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure

section SemiringSpec

/-! ### Finite ranked-alphabet bounds for `semiringSig C` -/

theorem semiringSig_rank_le (C : Type*) [Fintype C] [DecidableEq C]
    (f : (semiringSig C).Sym) : (semiringSig C).rank f ≤ 2 := by
  rcases semiringSig_sym_cases f with ⟨c, rfl⟩ | rfl | rfl
  · rw [semiringSig_rank_const]; decide
  · rw [semiringSig_rank_add]
  · rw [semiringSig_rank_mul]

theorem semiringSig_maxRank (C : Type*) [Fintype C] [DecidableEq C] :
    (semiringSig C).toSortedSignature.maxRank = 2 := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun f _ => semiringSig_rank_le C f
  · exact Finset.le_sup (f := (semiringSig C).toSortedSignature.arity)
      (Finset.mem_univ SemiringSym.add)

theorem tslp_semiringSig_maxRank (C : Type*) [Fintype C] [DecidableEq C] :
    (tslpSignature (semiringSig C)).maxRank = 2 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun op _ => ?_
    cases op with
    | termOp f => exact semiringSig_rank_le C f
    | ctxOp f _ => have := semiringSig_rank_le C f; rw [tslpSignature_arity_ctxOp]; omega
    | sub => rw [tslpSignature_arity_sub]
    | comp => rw [tslpSignature_arity_comp]
  · exact Finset.le_sup (f := (tslpSignature (semiringSig C)).arity)
      (Finset.mem_univ TslpOp.comp)

/-- Input edge direction `0` in `tslpSignature (semiringSig C)`. -/
@[expose] def semD0 (C : Type*) [Fintype C] [DecidableEq C] :
    Fin (max 1 (tslpSignature (semiringSig C)).maxRank) :=
  ⟨0, by rw [tslp_semiringSig_maxRank]; decide⟩

/-- Input edge direction `1` in `tslpSignature (semiringSig C)`. -/
@[expose] def semD1 (C : Type*) [Fintype C] [DecidableEq C] :
    Fin (max 1 (tslpSignature (semiringSig C)).maxRank) :=
  ⟨1, by rw [tslp_semiringSig_maxRank]; decide⟩

/-- Output edge direction `0` in `(semiringSig C).toSortedSignature`. -/
@[expose] def semO0 (C : Type*) [Fintype C] [DecidableEq C] :
    Fin (max 1 (semiringSig C).toSortedSignature.maxRank) :=
  ⟨0, by rw [semiringSig_maxRank]; decide⟩

/-- Output edge direction `1` in `(semiringSig C).toSortedSignature`. -/
@[expose] def semO1 (C : Type*) [Fintype C] [DecidableEq C] :
    Fin (max 1 (semiringSig C).toSortedSignature.maxRank) :=
  ⟨1, by rw [semiringSig_maxRank]; decide⟩

/-- Left-multiplication context operation `x ↦ y · x` in `tslpSignature (semiringSig C)`. -/
@[expose] def semMul1Op (C : Type*) [Fintype C] [DecidableEq C] : TslpOp (semiringSig C) :=
  .ctxOp SemiringSym.mul ⟨1, Nat.one_lt_two⟩

/-- Right-multiplication context operation `x ↦ x · y` in `tslpSignature (semiringSig C)`. -/
@[expose] def semMul0Op (C : Type*) [Fintype C] [DecidableEq C] : TslpOp (semiringSig C) :=
  .ctxOp SemiringSym.mul ⟨0, Nat.zero_lt_two⟩

/-- Left-addition context operation `x ↦ y + x` in `tslpSignature (semiringSig C)`. -/
@[expose] def semAdd1Op (C : Type*) [Fintype C] [DecidableEq C] : TslpOp (semiringSig C) :=
  .ctxOp SemiringSym.add ⟨1, Nat.one_lt_two⟩

/-- Right-addition context operation `x ↦ x + y` in `tslpSignature (semiringSig C)`. -/
@[expose] def semAdd0Op (C : Type*) [Fintype C] [DecidableEq C] : TslpOp (semiringSig C) :=
  .ctxOp SemiringSym.add ⟨0, Nat.zero_lt_two⟩

/-! ### 4-flag presence signature and 12-color acyclic gadget table -/

/-- Boolean presence flags `(a?, b?, c₁?, c₂?)` for a 16-form semiring linear term function
`x ↦ c₁? + (a? · x · b?) + c₂?`. -/
@[ext] structure SemFlags : Type where
  /-- Whether a left multiplicative factor `a` is present. -/
  hasA : Bool
  /-- Whether a right multiplicative factor `b` is present. -/
  hasB : Bool
  /-- Whether a left additive constant `c₁` is present. -/
  hasC1 : Bool
  /-- Whether a right additive constant `c₂` is present. -/
  hasC2 : Bool
  deriving DecidableEq

/-- Equivalence between `SemFlags` and 4-tuples of Booleans. -/
@[expose] def semFlagsEquiv : SemFlags ≃ Bool × Bool × Bool × Bool where
  toFun f := (f.hasA, f.hasB, f.hasC1, f.hasC2)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv f := by cases f; rfl
  right_inv p := by rcases p with ⟨a, b, c1, c2⟩; rfl

instance : Fintype SemFlags := Fintype.ofEquiv _ semFlagsEquiv.symm

/-- Predicate checking whether at least one of the 4 presence flags is `true`. -/
@[expose] def SemFlags.nonEmpty (f : SemFlags) : Bool :=
  f.hasA || f.hasB || f.hasC1 || f.hasC2

/-- Non-empty flag tuples (at least one of `a, b, c₁, c₂` is present). -/
abbrev NonEmptySemFlags : Type := { f : SemFlags // f.nonEmpty = true }

/-- The 12 colors used by the guarded transduction for semiring expressions. -/
inductive SemColor : Type where
  | v0
  | sub1 | sub2 | sub3
  | sc1L | sc1R | sc2L | sc2R
  | ca | cb | cc1 | cc2
  deriving DecidableEq

/-- Equivalence between `SemColor` and `Fin 12`. -/
@[expose] def semColorEquiv12 : SemColor ≃ Fin 12 where
  toFun
    | .v0 => 0 | .sub1 => 1 | .sub2 => 2 | .sub3 => 3
    | .sc1L => 4 | .sc1R => 5 | .sc2L => 6 | .sc2R => 7
    | .ca => 8 | .cb => 9 | .cc1 => 10 | .cc2 => 11
  invFun
    | ⟨0, _⟩ => .v0 | ⟨1, _⟩ => .sub1 | ⟨2, _⟩ => .sub2 | ⟨3, _⟩ => .sub3
    | ⟨4, _⟩ => .sc1L | ⟨5, _⟩ => .sc1R | ⟨6, _⟩ => .sc2L | ⟨7, _⟩ => .sc2R
    | ⟨8, _⟩ => .ca | ⟨9, _⟩ => .cb | ⟨10, _⟩ => .cc1 | ⟨11, _⟩ => .cc2
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype SemColor := Fintype.ofEquiv (Fin 12) semColorEquiv12.symm

/-- Topological rank of each `SemColor` ensuring acyclicity of intra-node stay edges. -/
@[expose] def semColorRank : SemColor → ℕ
  | .sub1 | .sc1L | .sc2L => 1
  | .sub2 | .sc1R | .sc2R => 2
  | .sub3 | .ca | .cb | .cc1 | .cc2 => 3
  | .v0 => 4

/-- Gate operation symbols used inside non-terminal semiring gadgets. -/
inductive SemNTOp : Type where
  | add | mul | copy
  deriving DecidableEq

/-- Lift a `SemNTOp` to a circuit label over `(semiringSig C).toSortedSignature`. -/
@[expose] def SemNTOp.toLabel (C : Type*) [Fintype C] [DecidableEq C] :
    SemNTOp → CircuitLabel (semiringSig C).toSortedSignature
  | .add => .op SemiringSym.add
  | .mul => .op SemiringSym.mul
  | .copy => .copy

/-- Classification of non-`termOp` TSLP gates by sort and child 4-bit presence flags. -/
inductive SemNTKind : Type where
  | sub (fp : SemFlags)
  | ctxAdd0 | ctxAdd1 | ctxMul0 | ctxMul1
  | comp (fp fq : NonEmptySemFlags)
  deriving DecidableEq

/-- Equivalence between `SemNTKind` and a finite disjoint sum of flag/index types. -/
@[expose] def semNTKindEquiv :
    SemNTKind ≃ SemFlags ⊕ Fin 4 ⊕ (NonEmptySemFlags × NonEmptySemFlags) where
  toFun
    | .sub fp => .inl fp
    | .ctxAdd0 => .inr (.inl 0)
    | .ctxAdd1 => .inr (.inl 1)
    | .ctxMul0 => .inr (.inl 2)
    | .ctxMul1 => .inr (.inl 3)
    | .comp fp fq => .inr (.inr (fp, fq))
  invFun
    | .inl fp => .sub fp
    | .inr (.inl ⟨0, _⟩) => .ctxAdd0
    | .inr (.inl ⟨1, _⟩) => .ctxAdd1
    | .inr (.inl ⟨2, _⟩) => .ctxMul0
    | .inr (.inl ⟨3, _⟩) => .ctxMul1
    | .inr (.inr (fp, fq)) => .comp fp fq
  left_inv k := by cases k <;> rfl
  right_inv x := by
    rcases x with fp | i | ⟨fp, fq⟩
    · rfl
    · fin_cases i <;> rfl
    · rfl

instance : Fintype SemNTKind := Fintype.ofEquiv _ semNTKindEquiv.symm

/-- Local wiring table for all non-`termOp` gates in `semiringNodeSpec`. -/
@[expose] def semNTSpec :
    SemNTKind → SemColor →
      Option (SemNTOp × Option (WireTarget 2 SemColor) × Option (WireTarget 2 SemColor))
  | .sub fp, .sub1 =>
      if fp.hasA then some (.mul, some (.child 0 .ca), some (.child 1 .v0))
      else some (.copy, some (.child 1 .v0), none)
  | .sub fp, .sub2 =>
      if fp.hasB then some (.mul, some (.stay .sub1), some (.child 0 .cb))
      else some (.copy, some (.stay .sub1), none)
  | .sub fp, .sub3 =>
      if fp.hasC1 then some (.add, some (.child 0 .cc1), some (.stay .sub2))
      else some (.copy, some (.stay .sub2), none)
  | .sub fp, .v0 =>
      if fp.hasC2 then some (.add, some (.stay .sub3), some (.child 0 .cc2))
      else some (.copy, some (.stay .sub3), none)
  | .ctxAdd0, .cc2 => some (.copy, some (.child 0 .v0), none)
  | .ctxAdd1, .cc1 => some (.copy, some (.child 0 .v0), none)
  | .ctxMul0, .cb => some (.copy, some (.child 0 .v0), none)
  | .ctxMul1, .ca => some (.copy, some (.child 0 .v0), none)
  | .comp fp fq, .ca =>
      match fp.1.hasA, fq.1.hasA with
      | true, true => some (.mul, some (.child 0 .ca), some (.child 1 .ca))
      | true, false => some (.copy, some (.child 0 .ca), none)
      | false, true => some (.copy, some (.child 1 .ca), none)
      | false, false => none
  | .comp fp fq, .cb =>
      match fp.1.hasB, fq.1.hasB with
      | true, true => some (.mul, some (.child 1 .cb), some (.child 0 .cb))
      | true, false => some (.copy, some (.child 0 .cb), none)
      | false, true => some (.copy, some (.child 1 .cb), none)
      | false, false => none
  | .comp fp fq, .sc1L =>
      if fq.1.hasC1 then
        if fp.1.hasA then some (.mul, some (.child 0 .ca), some (.child 1 .cc1))
        else some (.copy, some (.child 1 .cc1), none)
      else none
  | .comp fp fq, .sc1R =>
      if fq.1.hasC1 then
        if fp.1.hasB then some (.mul, some (.stay .sc1L), some (.child 0 .cb))
        else some (.copy, some (.stay .sc1L), none)
      else none
  | .comp fp fq, .cc1 =>
      match fp.1.hasC1, fq.1.hasC1 with
      | true, true => some (.add, some (.child 0 .cc1), some (.stay .sc1R))
      | true, false => some (.copy, some (.child 0 .cc1), none)
      | false, true => some (.copy, some (.stay .sc1R), none)
      | false, false => none
  | .comp fp fq, .sc2L =>
      if fq.1.hasC2 then
        if fp.1.hasA then some (.mul, some (.child 0 .ca), some (.child 1 .cc2))
        else some (.copy, some (.child 1 .cc2), none)
      else none
  | .comp fp fq, .sc2R =>
      if fq.1.hasC2 then
        if fp.1.hasB then some (.mul, some (.stay .sc2L), some (.child 0 .cb))
        else some (.copy, some (.stay .sc2L), none)
      else none
  | .comp fp fq, .cc2 =>
      match fp.1.hasC2, fq.1.hasC2 with
      | true, true => some (.add, some (.stay .sc2R), some (.child 0 .cc2))
      | true, false => some (.copy, some (.child 0 .cc2), none)
      | false, true => some (.copy, some (.stay .sc2R), none)
      | false, false => none
  | _, _ => none

/-! ### Full node kind, FO recognizers, and `CircuitNodeSpec` for semirings -/

/-- Full node kind in a semiring TSLP circuit: either `termOp f` or a `SemNTKind`. -/
inductive SemKind (C : Type*) [Fintype C] [DecidableEq C] : Type _ where
  | termOp (f : (semiringSig C).Sym) : SemKind C
  | nonTerm (nk : SemNTKind) : SemKind C

/-- Equivalence between `SemKind C` and `(semiringSig C).Sym ⊕ SemNTKind`. -/
@[expose] def semKindEquiv (C : Type*) [Fintype C] [DecidableEq C] :
    SemKind C ≃ (semiringSig C).Sym ⊕ SemNTKind where
  toFun | .termOp f => .inl f | .nonTerm nk => .inr nk
  invFun | .inl f => .termOp f | .inr nk => .nonTerm nk
  left_inv k := by cases k <;> rfl
  right_inv k := by cases k <;> rfl

instance (C : Type*) [Fintype C] [DecidableEq C] : DecidableEq (SemKind C) :=
  Equiv.decidableEq (semKindEquiv C)

instance (C : Type*) [Fintype C] [DecidableEq C] : Fintype (SemKind C) :=
  Fintype.ofEquiv _ (semKindEquiv C).symm

private theorem sem_gateLabel_eq_op {C : Type*} [Fintype C] [DecidableEq C]
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) {u : Fin Circ.size}
    {a b : TslpOp (semiringSig C)} (hl : Circ.gateLabel u = .op a) :
    (Circ.gateLabel u = .op b) ↔ a = b := by
  rw [hl]; exact ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩

theorem semiring_ctxOp_cases {C : Type*} [Fintype C] [DecidableEq C]
    (f : (semiringSig C).Sym) (idx : Fin ((semiringSig C).rank f)) :
    (∃ h : f = SemiringSym.add,
      idx = h ▸ ⟨0, Nat.zero_lt_two⟩ ∨ idx = h ▸ ⟨1, Nat.one_lt_two⟩) ∨
    (∃ h : f = SemiringSym.mul,
      idx = h ▸ ⟨0, Nat.zero_lt_two⟩ ∨ idx = h ▸ ⟨1, Nat.one_lt_two⟩) := by
  rcases semiringSig_sym_cases f with ⟨c, rfl⟩ | rfl | rfl
  · exact absurd (Nat.lt_of_lt_of_eq idx.isLt (semiringSig_rank_const c)) (Nat.not_lt_zero _)
  · left; refine ⟨rfl, ?_⟩
    have := Nat.lt_of_lt_of_eq idx.isLt (semiringSig_rank_add C)
    by_cases h0 : idx.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by dsimp only; omega))
  · right; refine ⟨rfl, ?_⟩
    have := Nat.lt_of_lt_of_eq idx.isLt (semiringSig_rank_mul C)
    by_cases h0 : idx.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by dsimp only; omega))

theorem semCircuit_sub_children {C : Type*} [Fintype C] [DecidableEq C]
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) {u : Fin Circ.size}
    (hl : Circ.gateLabel u = .op .sub) :
    ∃ p x, Circ.graph.succ u (semD0 C) = some p ∧ Circ.gateSort p = .ctx ∧
      Circ.graph.succ u (semD1 C) = some x ∧ Circ.gateSort x = .term := by
  have hwt := Circ.wellTyped u; rw [hl] at hwt
  have h0 := hwt.2 (semD0 C); have h1 := hwt.2 (semD1 C)
  simp only [tslpSignature_arity_sub, tslpSignature_argSort_sub, semD0, semD1, Nat.zero_lt_two,
    Nat.one_lt_two, ↓reduceDIte, ↓reduceIte, Nat.one_ne_zero] at h0 h1
  obtain ⟨p, hp0, hps⟩ := h0; obtain ⟨x, hx1, hxs⟩ := h1
  exact ⟨p, x, hp0, hps, hx1, hxs⟩

theorem semCircuit_comp_children {C : Type*} [Fintype C] [DecidableEq C]
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) {u : Fin Circ.size}
    (hl : Circ.gateLabel u = .op .comp) :
    ∃ p q, Circ.graph.succ u (semD0 C) = some p ∧ Circ.gateSort p = .ctx ∧
      Circ.graph.succ u (semD1 C) = some q ∧ Circ.gateSort q = .ctx := by
  have hwt := Circ.wellTyped u; rw [hl] at hwt
  have h0 := hwt.2 (semD0 C); have h1 := hwt.2 (semD1 C)
  simp only [tslpSignature_arity_comp, tslpSignature_argSort_comp, semD0, semD1, Nat.zero_lt_two,
    Nat.one_lt_two, ↓reduceDIte] at h0 h1
  obtain ⟨p, hp0, hps⟩ := h0; obtain ⟨q, hq1, hqs⟩ := h1
  exact ⟨p, q, hp0, hps, hq1, hqs⟩

theorem semCircuit_ctxOp_child {C : Type*} [Fintype C] [DecidableEq C]
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) {u : Fin Circ.size}
    {f : (semiringSig C).Sym} {idx : Fin ((semiringSig C).rank f)}
    (hr2 : (semiringSig C).rank f = 2) (hl : Circ.gateLabel u = .op (.ctxOp f idx)) :
    ∃ y, Circ.graph.succ u (semD0 C) = some y ∧ Circ.gateSort y = .term := by
  have hwt := Circ.wellTyped u; rw [hl] at hwt; have h0 := hwt.2 (semD0 C)
  simp only [tslpSignature_arity_ctxOp, tslpSignature_argSort_ctxOp, semD0, hr2,
    show 0 < 2 - 1 by decide, ↓reduceDIte] at h0
  exact h0

/-- The 4-bit presence flags of a node `u` in a TSLP circuit over `semiringSig C`. -/
@[expose] noncomputable def semFlagsOf {C : Type*} [Fintype C] [DecidableEq C]
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) (u : Fin Circ.size) : SemFlags := by
  classical
  exact
    { hasA := decide (CompReach Circ (semMul1Op C) u)
      hasB := decide (CompReach Circ (semMul0Op C) u)
      hasC1 := decide (CompReach Circ (semAdd1Op C) u)
      hasC2 := decide (CompReach Circ (semAdd0Op C) u) }

theorem semFlagsOf_nonEmpty_of_ctx {C : Type*} [Fintype C] [DecidableEq C]
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) (hcf : Circ.CopyFree)
    (u : Fin Circ.size) (hsort : Circ.gateSort u = .ctx) :
    (semFlagsOf Circ u).nonEmpty = true := by
  induction u using (Circ.graph.isAcyclic_iff_wf.mp Circ.acyclic).induction with
  | h u ih =>
      cases hl : Circ.gateLabel u with
      | copy => exact absurd hl (hcf u)
      | op op =>
          have hwt := Circ.wellTyped u; rw [hl, hsort] at hwt
          cases op with
          | termOp _ => simp only [tslpSignature_outSort_termOp] at hwt; cases hwt.1
          | sub => simp only [tslpSignature_outSort_sub] at hwt; cases hwt.1
          | ctxOp g gidx =>
              rcases semiring_ctxOp_cases g gidx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
              · have h := (compReach_of_ne_comp Circ (semAdd0Op C)
                  (by rw [hl]; rintro ⟨⟩)).mpr hl
                simp [semFlagsOf, SemFlags.nonEmpty, h]
              · have h := (compReach_of_ne_comp Circ (semAdd1Op C)
                  (by rw [hl]; rintro ⟨⟩)).mpr hl
                simp [semFlagsOf, SemFlags.nonEmpty, h]
              · have h := (compReach_of_ne_comp Circ (semMul0Op C)
                  (by rw [hl]; rintro ⟨⟩)).mpr hl
                simp [semFlagsOf, SemFlags.nonEmpty, h]
              · have h := (compReach_of_ne_comp Circ (semMul1Op C)
                  (by rw [hl]; rintro ⟨⟩)).mpr hl
                simp [semFlagsOf, SemFlags.nonEmpty, h]
          | comp =>
              obtain ⟨p, q, hp, hps, hq, _⟩ := semCircuit_comp_children Circ hl
              have hpne := ih p ⟨semD0 C, hp⟩ hps
              have hA := compReach_comp Circ (targetOp := semMul1Op C) (by rintro ⟨⟩) hl hp hq
              have hB := compReach_comp Circ (targetOp := semMul0Op C) (by rintro ⟨⟩) hl hp hq
              have hC1 := compReach_comp Circ (targetOp := semAdd1Op C) (by rintro ⟨⟩) hl hp hq
              have hC2 := compReach_comp Circ (targetOp := semAdd0Op C) (by rintro ⟨⟩) hl hp hq
              simp only [semFlagsOf, SemFlags.nonEmpty, Bool.or_eq_true,
                decide_eq_true_eq] at hpne ⊢
              rcases hpne with ((h | h) | h) | h
              · exact Or.inl (Or.inl (Or.inl (hA.mpr (Or.inl h))))
              · exact Or.inl (Or.inl (Or.inr (hB.mpr (Or.inl h))))
              · exact Or.inl (Or.inr (hC1.mpr (Or.inl h)))
              · exact Or.inr (hC2.mpr (Or.inl h))

/-- Default non-empty flag tuple used in unreachable fallback branches of `semKindOf`. -/
@[expose] def defaultNonEmptyFlags : NonEmptySemFlags :=
  ⟨⟨true, false, false, false⟩, rfl⟩

/-- Semantic node kind of gate `u` in a copy-free TSLP circuit over `semiringSig C`. -/
@[expose] noncomputable def semKindOf {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) (u : Fin Circ.size) : SemKind C := by
  classical
  exact match Circ.gateLabel u with
  | .op (.termOp f) => .termOp f
  | .op .sub =>
      match Circ.graph.succ u (semD0 C) with
      | some p => .nonTerm (.sub (semFlagsOf Circ p))
      | none => .nonTerm (.sub ⟨false, false, false, false⟩)
  | .op (.ctxOp f idx) =>
      match f with
      | .inr k =>
          match k.val, idx.val with
          | 0, 0 => .nonTerm .ctxAdd0
          | 0, 1 => .nonTerm .ctxAdd1
          | 1, 0 => .nonTerm .ctxMul0
          | 1, 1 => .nonTerm .ctxMul1
          | _, _ => .nonTerm .ctxAdd0
      | .inl _ => .nonTerm .ctxAdd0
  | .op .comp =>
      match Circ.graph.succ u (semD0 C), Circ.graph.succ u (semD1 C) with
      | some p, some q =>
          if hp : (semFlagsOf Circ p).nonEmpty = true then
            if hq : (semFlagsOf Circ q).nonEmpty = true then
              .nonTerm (.comp ⟨semFlagsOf Circ p, hp⟩ ⟨semFlagsOf Circ q, hq⟩)
            else .nonTerm (.comp defaultNonEmptyFlags defaultNonEmptyFlags)
          else .nonTerm (.comp defaultNonEmptyFlags defaultNonEmptyFlags)
      | _, _ => .nonTerm (.comp defaultNonEmptyFlags defaultNonEmptyFlags)
  | .copy => .termOp (SemiringSym.const (Classical.arbitrary C))

private noncomputable def flagMatchFOM (C : Type*) [Fintype C] [DecidableEq C] (c d : ℕ)
    (b : Bool) (op : TslpOp (semiringSig C)) {α : Type} (u : α) :
    FOMFormula (ecLanguage (max 1 (tslpSignature (semiringSig C)).maxRank)
      (Option (CircuitLabel (tslpSignature (semiringSig C))))) α :=
  if b then compReachFOM (semiringSig C) c d op u
  else FOMFormula.not (compReachFOM (semiringSig C) c d op u)

private theorem realize_flagMatchFOM {C : Type*} [Fintype C] [DecidableEq C] {c d : ℕ}
    (Circ : SortedCircuit (tslpSignature (semiringSig C)))
    (hdep : Circ.depth ≤ c * Nat.log 2 Circ.size + d)
    (b : Bool) (op : TslpOp (semiringSig C)) {α : Type} (u : α) (env : α → Fin Circ.size) :
    ((flagMatchFOM C c d b op u).Realize
      (inst := (Circ.graph.withMarked Circ.out).toECStructure) env) ↔
      (by classical exact decide (CompReach Circ op (env u))) = b := by
  let _ := (Circ.graph.withMarked Circ.out).toECStructure
  classical
  cases b
  · simp [flagMatchFOM, realize_compReachFOM Circ hdep]
  · simp [flagMatchFOM, realize_compReachFOM Circ hdep]

private noncomputable def semFlagsFOM (C : Type*) [Fintype C] [DecidableEq C] (c d : ℕ)
    (fl : SemFlags) {α : Type} (u : α) :
    FOMFormula (ecLanguage (max 1 (tslpSignature (semiringSig C)).maxRank)
      (Option (CircuitLabel (tslpSignature (semiringSig C))))) α :=
  FOMFormula.and (flagMatchFOM C c d fl.hasA (semMul1Op C) u) <|
    FOMFormula.and (flagMatchFOM C c d fl.hasB (semMul0Op C) u) <|
      FOMFormula.and (flagMatchFOM C c d fl.hasC1 (semAdd1Op C) u)
        (flagMatchFOM C c d fl.hasC2 (semAdd0Op C) u)

private theorem realize_semFlagsFOM {C : Type*} [Fintype C] [DecidableEq C] {c d : ℕ}
    (Circ : SortedCircuit (tslpSignature (semiringSig C)))
    (hdep : Circ.depth ≤ c * Nat.log 2 Circ.size + d)
    (fl : SemFlags) {α : Type} (u : α) (env : α → Fin Circ.size) :
    ((semFlagsFOM C c d fl u).Realize
      (inst := (Circ.graph.withMarked Circ.out).toECStructure) env) ↔
      semFlagsOf Circ (env u) = fl := by
  let _ := (Circ.graph.withMarked Circ.out).toECStructure
  simp only [semFlagsFOM, FOMFormula.realize_and, realize_flagMatchFOM Circ hdep,
    SemFlags.ext_iff, semFlagsOf]

/-- FOM formula recognizing whether a gate in a balanced semiring TSLP has node kind `k`. -/
noncomputable def semKindFOM (C : Type*) [Fintype C] [DecidableEq C] (c d : ℕ) :
    SemKind C →
      FOMFormula (ecLanguage (max 1 (tslpSignature (semiringSig C)).maxRank)
        (Option (CircuitLabel (tslpSignature (semiringSig C))))) (Fin 1)
  | .termOp f => ecSomeLabelFOM (.op (.termOp f)) 0
  | .nonTerm (.sub fp) =>
      FOMFormula.and (ecSomeLabelFOM (.op .sub) 0) <|
        FOMFormula.ex <| FOMFormula.and
          (ecOptEdgeFOM (semD0 C) (some 0) none)
          (semFlagsFOM C c d fp none)
  | .nonTerm .ctxAdd0 => ecSomeLabelFOM (.op (semAdd0Op C)) 0
  | .nonTerm .ctxAdd1 => ecSomeLabelFOM (.op (semAdd1Op C)) 0
  | .nonTerm .ctxMul0 => ecSomeLabelFOM (.op (semMul0Op C)) 0
  | .nonTerm .ctxMul1 => ecSomeLabelFOM (.op (semMul1Op C)) 0
  | .nonTerm (.comp fp fq) =>
      FOMFormula.and (ecSomeLabelFOM (.op .comp) 0) <|
        FOMFormula.ex <| FOMFormula.ex <| FOMFormula.and
          (ecOptEdgeFOM (semD0 C) (some (some 0)) (some none)) <| FOMFormula.and
          (ecOptEdgeFOM (semD1 C) (some (some 0)) none) <| FOMFormula.and
          (semFlagsFOM C c d fp.1 (some none))
          (semFlagsFOM C c d fq.1 none)

theorem realize_semKindFOM {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {c d : ℕ}
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) (hcf : Circ.CopyFree)
    (hdep : Circ.depth ≤ c * Nat.log 2 Circ.size + d) (k : SemKind C) (u : Fin 1 → Fin Circ.size) :
    ((semKindFOM C c d k).Realize (inst := (Circ.graph.withMarked Circ.out).toECStructure) u) ↔
      semKindOf Circ (u 0) = k := by
  let _ := (Circ.graph.withMarked Circ.out).toECStructure
  cases hl0 : Circ.gateLabel (u 0) with
  | copy => exact absurd hl0 (hcf (u 0))
  | op op0 =>
      obtain ⟨op, hl⟩ : ∃ op : TslpOp (semiringSig C), Circ.gateLabel (u 0) = .op op := ⟨op0, hl0⟩
      clear hl0 op0
      cases k with
      | termOp f =>
          simp only [semKindFOM, realize_ecSomeLabelFOM, sem_gateLabel_eq_op Circ hl]
          simp only [semKindOf, hl]
          cases op with
          | termOp g => simp
          | sub =>
              obtain ⟨p, _, hp, _, _, _⟩ := semCircuit_sub_children Circ hl
              simp [hp]
          | ctxOp g gidx =>
              rcases semiring_ctxOp_cases g gidx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
                exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
          | comp =>
              obtain ⟨p, q, hp, hps, hq, hqs⟩ := semCircuit_comp_children Circ hl
              have hpne := semFlagsOf_nonEmpty_of_ctx Circ hcf p hps
              have hqne := semFlagsOf_nonEmpty_of_ctx Circ hcf q hqs
              simp [hp, hq, hpne, hqne]
      | nonTerm nk =>
          cases nk with
          | sub fp =>
              simp only [semKindFOM, FOMFormula.realize_and, FOMFormula.realize_ex,
                realize_ecSomeLabelFOM, realize_ecOptEdgeFOM, realize_semFlagsFOM Circ hdep,
                Option.elim_some, Option.elim_none, sem_gateLabel_eq_op Circ hl]
              simp only [semKindOf, hl]
              cases op with
              | sub =>
                  obtain ⟨p, _, hp, _, _, _⟩ := semCircuit_sub_children Circ hl
                  simp [hp]
              | termOp _ => simp
              | ctxOp g gidx =>
                  rcases semiring_ctxOp_cases g gidx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
                    exact ⟨fun h => (by cases h.1), fun h => (by cases h)⟩
              | comp =>
                  obtain ⟨p, q, hp, hps, hq, hqs⟩ := semCircuit_comp_children Circ hl
                  have hpne := semFlagsOf_nonEmpty_of_ctx Circ hcf p hps
                  have hqne := semFlagsOf_nonEmpty_of_ctx Circ hcf q hqs
                  simp [hp, hq, hpne, hqne]
          | ctxAdd0 | ctxAdd1 | ctxMul0 | ctxMul1 =>
              simp only [semKindFOM, realize_ecSomeLabelFOM, sem_gateLabel_eq_op Circ hl]
              simp only [semKindOf, hl, semAdd0Op, semAdd1Op, semMul0Op, semMul1Op]
              cases op with
              | ctxOp g gidx =>
                  rcases semiring_ctxOp_cases g gidx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
                    first | exact ⟨fun _ => rfl, fun _ => rfl⟩
                          | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
              | termOp _ => simp
              | sub =>
                  obtain ⟨p, _, hp, _, _, _⟩ := semCircuit_sub_children Circ hl
                  simp [hp]
              | comp =>
                  obtain ⟨p, q, hp, hps, hq, hqs⟩ := semCircuit_comp_children Circ hl
                  have hpne := semFlagsOf_nonEmpty_of_ctx Circ hcf p hps
                  have hqne := semFlagsOf_nonEmpty_of_ctx Circ hcf q hqs
                  simp [hp, hq, hpne, hqne]
          | comp fp fq =>
              simp only [semKindFOM, FOMFormula.realize_and, FOMFormula.realize_ex,
                realize_ecSomeLabelFOM, realize_ecOptEdgeFOM, realize_semFlagsFOM Circ hdep,
                Option.elim_some, Option.elim_none, sem_gateLabel_eq_op Circ hl]
              simp only [semKindOf, hl]
              cases op with
              | comp =>
                  obtain ⟨p, q, hp, hps, hq, hqs⟩ := semCircuit_comp_children Circ hl
                  have hpne := semFlagsOf_nonEmpty_of_ctx Circ hcf p hps
                  have hqne := semFlagsOf_nonEmpty_of_ctx Circ hcf q hqs
                  simp only [hp, hq, hpne, hqne, true_and, Option.some.injEq,
                    ↓reduceDIte, SemKind.nonTerm.injEq, SemNTKind.comp.injEq, Subtype.ext_iff]
                  exact ⟨by rintro ⟨_, _, rfl, rfl, h1, h2⟩; exact ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨p, q, rfl, rfl, h1, h2⟩⟩
              | termOp _ => simp
              | sub =>
                  obtain ⟨p, _, hp, _, _, _⟩ := semCircuit_sub_children Circ hl
                  simp [hp]
              | ctxOp g gidx =>
                  rcases semiring_ctxOp_cases g gidx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
                    exact ⟨fun h => (by cases h.1), fun h => (by cases h)⟩

/-- Lift a 2-direction wire target to the full fan-in of `tslpSignature (semiringSig C)`. -/
@[expose] def liftSemWire (C : Type*) [Fintype C] [DecidableEq C] :
    WireTarget 2 SemColor → WireTarget (max 1 (tslpSignature (semiringSig C)).maxRank) SemColor
  | .stay c => .stay c
  | .child dir c => .child (if dir.val = 0 then semD0 C else semD1 C) c

/-- Activity predicate indicating which colors of `SemColor` are active for a `SemKind`. -/
@[expose] def semActive {C : Type*} [Fintype C] [DecidableEq C] : SemKind C → SemColor → Bool
  | .termOp _, .v0 => true
  | .termOp _, _ => false
  | .nonTerm nk, col => (semNTSpec nk col).isSome

theorem semCtxActive_iff {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) (hcf : Circ.CopyFree)
    {v : Fin Circ.size} (hvs : Circ.gateSort v = .ctx) :
    semActive (semKindOf Circ v) .ca = (semFlagsOf Circ v).hasA ∧
    semActive (semKindOf Circ v) .cb = (semFlagsOf Circ v).hasB ∧
    semActive (semKindOf Circ v) .cc1 = (semFlagsOf Circ v).hasC1 ∧
    semActive (semKindOf Circ v) .cc2 = (semFlagsOf Circ v).hasC2 := by
  classical
  cases hlv : Circ.gateLabel v with
  | copy => exact absurd hlv (hcf v)
  | op opv =>
      have hwt := Circ.wellTyped v; rw [hlv, hvs] at hwt
      cases opv with
      | termOp _ => simp only [tslpSignature_outSort_termOp] at hwt; cases hwt.1
      | sub => simp only [tslpSignature_outSort_sub] at hwt; cases hwt.1
      | ctxOp g gidx =>
          have hA : CompReach Circ (semMul1Op C) v ↔ TslpOp.ctxOp g gidx = semMul1Op C :=
            (compReach_of_ne_comp Circ (semMul1Op C) (by rw [hlv]; rintro ⟨⟩)).trans
              (sem_gateLabel_eq_op Circ hlv)
          have hB : CompReach Circ (semMul0Op C) v ↔ TslpOp.ctxOp g gidx = semMul0Op C :=
            (compReach_of_ne_comp Circ (semMul0Op C) (by rw [hlv]; rintro ⟨⟩)).trans
              (sem_gateLabel_eq_op Circ hlv)
          have hC1 : CompReach Circ (semAdd1Op C) v ↔ TslpOp.ctxOp g gidx = semAdd1Op C :=
            (compReach_of_ne_comp Circ (semAdd1Op C) (by rw [hlv]; rintro ⟨⟩)).trans
              (sem_gateLabel_eq_op Circ hlv)
          have hC2 : CompReach Circ (semAdd0Op C) v ↔ TslpOp.ctxOp g gidx = semAdd0Op C :=
            (compReach_of_ne_comp Circ (semAdd0Op C) (by rw [hlv]; rintro ⟨⟩)).trans
              (sem_gateLabel_eq_op Circ hlv)
          rcases semiring_ctxOp_cases g gidx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
            (simp only [semActive, semKindOf, semFlagsOf, hlv, semNTSpec,
               Option.isSome_none, Option.isSome_some];
             refine ⟨?_, ?_, ?_, ?_⟩ <;>
               (symm; first
                 | (rw [decide_eq_true_eq];
                    (first | rw [hA] | rw [hB] | rw [hC1] | rw [hC2]); rfl)
                 | (rw [decide_eq_false_iff_not];
                    (first | rw [hA] | rw [hB] | rw [hC1] | rw [hC2]);
                    intro h; cases h)))
      | comp =>
          obtain ⟨p, q, hp, hps, hq, hqs⟩ := semCircuit_comp_children Circ hlv
          have hpne := semFlagsOf_nonEmpty_of_ctx Circ hcf p hps
          have hqne := semFlagsOf_nonEmpty_of_ctx Circ hcf q hqs
          have hA := compReach_comp Circ (targetOp := semMul1Op C) (by rintro ⟨⟩) hlv hp hq
          have hB := compReach_comp Circ (targetOp := semMul0Op C) (by rintro ⟨⟩) hlv hp hq
          have hC1 := compReach_comp Circ (targetOp := semAdd1Op C) (by rintro ⟨⟩) hlv hp hq
          have hC2 := compReach_comp Circ (targetOp := semAdd0Op C) (by rintro ⟨⟩) hlv hp hq
          simp only [semActive, semKindOf, hlv, hp, hq, hpne, hqne, ↓reduceDIte, semNTSpec]
          simp only [semFlagsOf]
          refine ⟨?_, ?_, ?_, ?_⟩
          · by_cases h1 : CompReach Circ (semMul1Op C) p <;>
              by_cases h2 : CompReach Circ (semMul1Op C) q <;> simp [hA, h1, h2]
          · by_cases h1 : CompReach Circ (semMul0Op C) p <;>
              by_cases h2 : CompReach Circ (semMul0Op C) q <;> simp [hB, h1, h2]
          · by_cases h1 : CompReach Circ (semAdd1Op C) p <;>
              by_cases h2 : CompReach Circ (semAdd1Op C) q <;> simp [hC1, h1, h2]
          · by_cases h1 : CompReach Circ (semAdd0Op C) p <;>
              by_cases h2 : CompReach Circ (semAdd0Op C) q <;> simp [hC2, h1, h2]

private def semFlagActive (fl : SemFlags) : SemColor → Bool
  | .ca => fl.hasA
  | .cb => fl.hasB
  | .cc1 => fl.hasC1
  | .cc2 => fl.hasC2
  | _ => false

private theorem semNTSpec_stay_valid_sub (fp : SemFlags) (col : SemColor) (d : Fin 2) :
    match semNTSpec (.sub fp) col with
    | none => True
    | some (_, w0, w1) =>
        match (if d.val = 0 then w0 else w1) with
        | some (.stay col') =>
            (semNTSpec (.sub fp) col').isSome = true ∧ semColorRank col' < semColorRank col
        | _ => True := by
  cases col with
  | v0 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases fp.hasC2 <;>
        try (simp [semColorRank]; cases fp.hasC1 <;> rfl)
      all_goals trivial
  | sub1 => fin_cases d <;> dsimp only [semNTSpec] <;> cases fp.hasA <;> trivial
  | sub2 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases fp.hasB <;>
        try (simp [semColorRank]; cases fp.hasA <;> rfl)
      all_goals trivial
  | sub3 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases fp.hasC1 <;>
        try (simp [semColorRank]; cases fp.hasB <;> rfl)
      all_goals trivial
  | _ => trivial

private theorem semNTSpec_stay_valid_ctx (col : SemColor) (d : Fin 2) :
    (∀ nk : SemNTKind,
      (nk = .ctxAdd0 ∨ nk = .ctxAdd1 ∨ nk = .ctxMul0 ∨ nk = .ctxMul1) →
      match semNTSpec nk col with
      | none => True
      | some (_, w0, w1) =>
          match (if d.val = 0 then w0 else w1) with
          | some (.stay col') =>
              (semNTSpec nk col').isSome = true ∧ semColorRank col' < semColorRank col
          | _ => True) := by
  intro nk hnk
  rcases hnk with rfl | rfl | rfl | rfl <;> cases col <;> fin_cases d <;> simp [semNTSpec]

private theorem semNTSpec_stay_valid_comp (fp fq : NonEmptySemFlags) (col : SemColor) (d : Fin 2) :
    match semNTSpec (.comp fp fq) col with
    | none => True
    | some (_, w0, w1) =>
        match (if d.val = 0 then w0 else w1) with
        | some (.stay col') =>
            (semNTSpec (.comp fp fq) col').isSome = true ∧ semColorRank col' < semColorRank col
        | _ => True := by
  cases col with
  | v0 | sub1 | sub2 | sub3 => trivial
  | sc1L =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases fq.1.hasC1 <;> cases fp.1.hasA <;> trivial
  | sc1R =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases hq : fq.1.hasC1 <;> cases hb : fp.1.hasB <;> simp [semColorRank, hq]
      · cases fp.1.hasA <;> rfl
      · cases fp.1.hasA <;> rfl
  | sc2L =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases fq.1.hasC2 <;> cases fp.1.hasA <;> trivial
  | sc2R =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases hq : fq.1.hasC2 <;> cases hb : fp.1.hasB <;> simp [semColorRank, hq]
      · cases fp.1.hasA <;> rfl
      · cases fp.1.hasA <;> rfl
  | ca => fin_cases d <;> dsimp only [semNTSpec] <;> cases fp.1.hasA <;> cases fq.1.hasA <;> trivial
  | cb => fin_cases d <;> dsimp only [semNTSpec] <;> cases fp.1.hasB <;> cases fq.1.hasB <;> trivial
  | cc1 =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases hp : fp.1.hasC1 <;> cases hq : fq.1.hasC1 <;> simp [semColorRank, hq]
      · cases fp.1.hasB <;> rfl
      · cases fp.1.hasB <;> rfl
  | cc2 =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases hp : fp.1.hasC2 <;> cases hq : fq.1.hasC2 <;> simp [semColorRank, hq]
      · cases fp.1.hasB <;> rfl
      · cases fp.1.hasB <;> rfl

private theorem semNTSpec_child_valid_sub (fp : SemFlags) (col : SemColor) (d : Fin 2) :
    match semNTSpec (.sub fp) col with
    | none => True
    | some (_, w0, w1) =>
        match (if d.val = 0 then w0 else w1) with
        | some (.child dir col') =>
            if dir.val = 0 then semFlagActive fp col' = true else col' = .v0
        | _ => True := by
  cases col with
  | v0 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases h : fp.hasC2 <;> simp [semFlagActive, h]
  | sub1 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases h : fp.hasA <;> simp [semFlagActive, h]
  | sub2 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases h : fp.hasB <;> simp [semFlagActive, h]
  | sub3 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases h : fp.hasC1 <;> simp [semFlagActive, h]
  | _ => trivial

private theorem semNTSpec_child_valid_ctx (col : SemColor) (d : Fin 2) :
    ∀ nk : SemNTKind,
      (nk = .ctxAdd0 ∨ nk = .ctxAdd1 ∨ nk = .ctxMul0 ∨ nk = .ctxMul1) →
      match semNTSpec nk col with
      | none => True
      | some (_, w0, w1) =>
          match (if d.val = 0 then w0 else w1) with
          | some (.child dir col') => dir.val = 0 ∧ col' = .v0
          | _ => True := by
  intro nk hnk
  rcases hnk with rfl | rfl | rfl | rfl <;> cases col <;> fin_cases d <;> simp [semNTSpec]

private theorem semNTSpec_child_valid_comp (fp fq : NonEmptySemFlags) (col : SemColor) (d : Fin 2) :
    match semNTSpec (.comp fp fq) col with
    | none => True
    | some (_, w0, w1) =>
        match (if d.val = 0 then w0 else w1) with
        | some (.child dir col') =>
            if dir.val = 0 then semFlagActive fp.1 col' = true else semFlagActive fq.1 col' = true
        | _ => True := by
  cases col with
  | v0 | sub1 | sub2 | sub3 => trivial
  | sc1L =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases h1 : fq.1.hasC1 <;> cases h2 : fp.1.hasA <;> simp [semFlagActive, h1, h2]
  | sc1R =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases h1 : fq.1.hasC1 <;> cases h2 : fp.1.hasB <;> simp [semFlagActive, h2]
  | sc2L =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases h1 : fq.1.hasC2 <;> cases h2 : fp.1.hasA <;> simp [semFlagActive, h1, h2]
  | sc2R =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases h1 : fq.1.hasC2 <;> cases h2 : fp.1.hasB <;> simp [semFlagActive, h2]
  | ca =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases h1 : fp.1.hasA <;> cases h2 : fq.1.hasA <;> simp [semFlagActive, h1, h2]
  | cb =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases h1 : fp.1.hasB <;> cases h2 : fq.1.hasB <;> simp [semFlagActive, h1, h2]
  | cc1 =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases h1 : fp.1.hasC1 <;> cases h2 : fq.1.hasC1 <;> simp [semFlagActive, h1]
  | cc2 =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases h1 : fp.1.hasC2 <;> cases h2 : fq.1.hasC2 <;> simp [semFlagActive, h1]

private def SemNTOp.expectedArity : SemNTOp → ℕ
  | .add | .mul => 2
  | .copy => 1

private theorem semNTSpec_arity_sub (fp : SemFlags) (col : SemColor) (d : Fin 2) :
    match semNTSpec (.sub fp) col with
    | none => True
    | some (op, w0, w1) => (if d.val = 0 then w0 else w1).isSome ↔ d.val < op.expectedArity := by
  cases col with
  | v0 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases fp.hasC2 <;> simp [SemNTOp.expectedArity]
  | sub1 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases fp.hasA <;> simp [SemNTOp.expectedArity]
  | sub2 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases fp.hasB <;> simp [SemNTOp.expectedArity]
  | sub3 =>
      fin_cases d <;> dsimp only [semNTSpec] <;> cases fp.hasC1 <;> simp [SemNTOp.expectedArity]
  | _ => trivial

private theorem semNTSpec_arity_ctx (col : SemColor) (d : Fin 2) :
    ∀ nk : SemNTKind,
      (nk = .ctxAdd0 ∨ nk = .ctxAdd1 ∨ nk = .ctxMul0 ∨ nk = .ctxMul1) →
      match semNTSpec nk col with
      | none => True
      | some (op, w0, w1) =>
          (if d.val = 0 then w0 else w1).isSome ↔ d.val < op.expectedArity := by
  intro nk hnk
  rcases hnk with rfl | rfl | rfl | rfl <;> cases col <;> fin_cases d <;>
    simp [semNTSpec, SemNTOp.expectedArity]

private theorem semNTSpec_arity_comp (fp fq : NonEmptySemFlags) (col : SemColor) (d : Fin 2) :
    match semNTSpec (.comp fp fq) col with
    | none => True
    | some (op, w0, w1) => (if d.val = 0 then w0 else w1).isSome ↔ d.val < op.expectedArity := by
  cases col with
  | v0 | sub1 | sub2 | sub3 => trivial
  | sc1L =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases fq.1.hasC1 <;> cases fp.1.hasA <;> simp [SemNTOp.expectedArity]
  | sc1R =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases fq.1.hasC1 <;> cases fp.1.hasB <;> simp [SemNTOp.expectedArity]
  | sc2L =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases fq.1.hasC2 <;> cases fp.1.hasA <;> simp [SemNTOp.expectedArity]
  | sc2R =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases fq.1.hasC2 <;> cases fp.1.hasB <;> simp [SemNTOp.expectedArity]
  | ca =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases fp.1.hasA <;> cases fq.1.hasA <;> simp [SemNTOp.expectedArity]
  | cb =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases fp.1.hasB <;> cases fq.1.hasB <;> simp [SemNTOp.expectedArity]
  | cc1 =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases fp.1.hasC1 <;> cases fq.1.hasC1 <;> simp [SemNTOp.expectedArity]
  | cc2 =>
      fin_cases d <;> dsimp only [semNTSpec] <;>
        cases fp.1.hasC2 <;> cases fq.1.hasC2 <;> simp [SemNTOp.expectedArity]

private theorem semNTSpec_arity_all (nk : SemNTKind) (col : SemColor) (d : Fin 2) :
    match semNTSpec nk col with
    | none => True
    | some (op, w0, w1) => (if d.val = 0 then w0 else w1).isSome ↔ d.val < op.expectedArity := by
  cases nk with
  | sub fp => exact semNTSpec_arity_sub fp col d
  | ctxAdd0 => exact semNTSpec_arity_ctx col d .ctxAdd0 (Or.inl rfl)
  | ctxAdd1 => exact semNTSpec_arity_ctx col d .ctxAdd1 (Or.inr (Or.inl rfl))
  | ctxMul0 => exact semNTSpec_arity_ctx col d .ctxMul0 (Or.inr (Or.inr (Or.inl rfl)))
  | ctxMul1 => exact semNTSpec_arity_ctx col d .ctxMul1 (Or.inr (Or.inr (Or.inr rfl)))
  | comp fp fq => exact semNTSpec_arity_comp fp fq col d

private theorem semNTSpec_stay_all (nk : SemNTKind) (col : SemColor) (d : Fin 2) :
    match semNTSpec nk col with
    | none => True
    | some (_, w0, w1) =>
        match (if d.val = 0 then w0 else w1) with
        | some (.stay col') =>
            (semNTSpec nk col').isSome = true ∧ semColorRank col' < semColorRank col
        | _ => True := by
  cases nk with
  | sub fp => exact semNTSpec_stay_valid_sub fp col d
  | ctxAdd0 => exact semNTSpec_stay_valid_ctx col d .ctxAdd0 (Or.inl rfl)
  | ctxAdd1 => exact semNTSpec_stay_valid_ctx col d .ctxAdd1 (Or.inr (Or.inl rfl))
  | ctxMul0 => exact semNTSpec_stay_valid_ctx col d .ctxMul0 (Or.inr (Or.inr (Or.inl rfl)))
  | ctxMul1 => exact semNTSpec_stay_valid_ctx col d .ctxMul1 (Or.inr (Or.inr (Or.inr rfl)))
  | comp fp fq => exact semNTSpec_stay_valid_comp fp fq col d

private theorem semFlagActive_ctx {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (Circ : SortedCircuit (tslpSignature (semiringSig C))) (hcf : Circ.CopyFree)
    {v : Fin Circ.size} (hvs : Circ.gateSort v = .ctx) {col : SemColor}
    (hfa : semFlagActive (semFlagsOf Circ v) col = true) :
    semActive (semKindOf Circ v) col = true := by
  have hctx := semCtxActive_iff Circ hcf hvs
  cases col with
  | ca => exact hctx.1.trans hfa
  | cb => exact hctx.2.1.trans hfa
  | cc1 => exact hctx.2.2.1.trans hfa
  | cc2 => exact hctx.2.2.2.trans hfa
  | _ => cases hfa

/-- Local `CircuitNodeSpec` translating balanced TSLPs over `semiringSig C` into circuits. -/
@[expose] noncomputable def semiringNodeSpec (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (c d : ℕ) : CircuitNodeSpec (semiringSig C) c d (SemKind C) SemColor where
  colEquiv := semColorEquiv12.trans
    (finCongr ((Fintype.card_congr semColorEquiv12).trans (Fintype.card_fin 12)).symm)
  mainCol := .v0
  mainCol_zero := rfl
  colRank := semColorRank
  maxRank := 4
  colRank_le col := by cases col <;> decide
  kindOf := semKindOf
  kindFOM := semKindFOM C c d
  realize_kindFOM Circ hcf _ hdep k u := realize_semKindFOM Circ hcf hdep k u
  active := semActive
  gateLab
    | .termOp f, _ => .op f
    | .nonTerm nk, col =>
        match semNTSpec nk col with
        | none => .op (SemiringSym.const (Classical.arbitrary C))
        | some (op, _, _) => op.toLabel C
  wire
    | .termOp f, .v0, idx =>
        if h : idx.val < (semiringSig C).rank f then
          some (.child ⟨idx.val, by
            have := semiringSig_rank_le C f; rw [tslp_semiringSig_maxRank]; omega⟩ .v0)
        else none
    | .termOp _, _, _ => none
    | .nonTerm nk, col, idx =>
        match semNTSpec nk col with
        | none => none
        | some (_, w0, w1) => (if idx.val = 0 then w0 else w1).map (liftSemWire C)
  active_nonempty k := by
    cases k with
    | termOp _ => exact ⟨.v0, rfl⟩
    | nonTerm nk =>
        cases nk with
        | sub fp => exact ⟨.v0, by simp only [semActive, semNTSpec]; cases fp.hasC2 <;> rfl⟩
        | ctxAdd0 => exact ⟨.cc2, rfl⟩
        | ctxAdd1 => exact ⟨.cc1, rfl⟩
        | ctxMul0 => exact ⟨.cb, rfl⟩
        | ctxMul1 => exact ⟨.ca, rfl⟩
        | comp fp fq =>
            have hne := fp.2
            simp only [SemFlags.nonEmpty, Bool.or_eq_true] at hne
            rcases hne with ((h | h) | h) | h
            · exact ⟨.ca, by simp [semActive, semNTSpec, h]; cases fq.1.hasA <;> rfl⟩
            · exact ⟨.cb, by simp [semActive, semNTSpec, h]; cases fq.1.hasB <;> rfl⟩
            · exact ⟨.cc1, by simp [semActive, semNTSpec, h]; cases fq.1.hasC1 <;> rfl⟩
            · exact ⟨.cc2, by simp [semActive, semNTSpec, h]; cases fq.1.hasC2 <;> rfl⟩
  term_mainCol_active Circ hcf _ _ u hsort := by
    cases hl : Circ.gateLabel u with
    | copy => exact absurd hl (hcf u)
    | op op =>
        have hwt := Circ.wellTyped u; rw [hl, hsort] at hwt
        cases op with
        | termOp _ => simp [semActive, semKindOf, hl]
        | sub =>
            obtain ⟨p, _, hp, _, _, _⟩ := semCircuit_sub_children Circ hl
            simp only [semActive, semKindOf, hl, hp, semNTSpec]
            cases (semFlagsOf Circ p).hasC2 <;> rfl
        | ctxOp _ _ => simp only [tslpSignature_outSort_ctxOp] at hwt; cases hwt.1
        | comp => simp only [tslpSignature_outSort_comp] at hwt; cases hwt.1
  singleton_only_main Circ hcf hout _ h1 u col hact := by
    have hu_out : u = Circ.out := Fin.ext (by omega)
    have hsort : Circ.gateSort u = .term := hu_out ▸ hout
    cases hl : Circ.gateLabel u with
    | copy => exact absurd hl (hcf u)
    | op op =>
        have hwt := Circ.wellTyped u; rw [hl, hsort] at hwt
        cases op with
        | termOp _ =>
            simp only [semActive, semKindOf, hl] at hact
            cases col <;> simp at hact ⊢
        | sub =>
            obtain ⟨p, _, hp, _, _, _⟩ := semCircuit_sub_children Circ hl
            have hup : u = p := Fin.ext (by omega)
            exact absurd (Relation.TransGen.single ⟨semD0 C, hup ▸ hp⟩) (Circ.acyclic u)
        | ctxOp _ _ => simp only [tslpSignature_outSort_ctxOp] at hwt; cases hwt.1
        | comp => simp only [tslpSignature_outSort_comp] at hwt; cases hwt.1
  stay_valid k col idx col' hact hw := by
    cases k with
    | termOp f =>
        cases col with
        | v0 => dsimp only at hw; split_ifs at hw; cases hw
        | _ => simp [semActive] at hact
    | nonTerm nk =>
        simp only [semActive] at hact ⊢
        dsimp only at hw
        have hidx : idx.val < 2 := by
          have := idx.isLt; simpa [semiringSig_maxRank] using this
        have hst := semNTSpec_stay_all nk col ⟨idx.val, hidx⟩
        cases hsp : semNTSpec nk col with
        | none => rw [hsp] at hact; simp at hact
        | some triple =>
            rcases triple with ⟨op, w0, w1⟩
            rw [hsp] at hw hst; dsimp only at hw hst
            cases hw0 : (if idx.val = 0 then w0 else w1) with
            | none => rw [hw0] at hw; simp at hw
            | some tgt =>
                rw [hw0] at hw hst
                cases tgt with
                | stay c'' =>
                    simp only [Option.map_some, liftSemWire, Option.some.injEq,
                      WireTarget.stay.injEq] at hw
                    subst hw; exact hst
                | child _ _ => simp [liftSemWire] at hw
  child_valid Circ hcf _ _ u col idx dir col' hact hw := by
    have hterm_active : ∀ v : Fin Circ.size, Circ.gateSort v = .term →
        semActive (semKindOf Circ v) .v0 = true := by
      intro v hvs
      cases hlv : Circ.gateLabel v with
      | copy => exact absurd hlv (hcf v)
      | op opv =>
          have hwtv := Circ.wellTyped v; rw [hlv, hvs] at hwtv
          cases opv with
          | termOp _ => simp [semActive, semKindOf, hlv]
          | sub =>
              obtain ⟨p, _, hp, _, _, _⟩ := semCircuit_sub_children Circ hlv
              simp only [semActive, semKindOf, hlv, hp, semNTSpec]
              cases (semFlagsOf Circ p).hasC2 <;> rfl
          | ctxOp _ _ => simp only [tslpSignature_outSort_ctxOp] at hwtv; cases hwtv.1
          | comp => simp only [tslpSignature_outSort_comp] at hwtv; cases hwtv.1
    have hidx : idx.val < 2 := by
      have := idx.isLt; simpa [semiringSig_maxRank] using this
    cases hl : Circ.gateLabel u with
    | copy => exact absurd hl (hcf u)
    | op op =>
        cases op with
        | termOp f =>
            simp only [semActive, semKindOf, hl] at hact hw
            cases col with
            | v0 =>
                dsimp only at hw; split_ifs at hw with hlt
                injection hw with hw'; injection hw' with hdir hcol'; subst hcol'
                have hwt := Circ.wellTyped u; rw [hl] at hwt; have hi := hwt.2 dir
                have hdv : dir.val = idx.val := congrArg Fin.val hdir.symm
                simp only [tslpSignature_arity_termOp, tslpSignature_argSort_termOp, hdv, hlt,
                  ↓reduceDIte] at hi
                obtain ⟨v, hsv, hvs⟩ := hi
                exact ⟨v, hsv, hterm_active v hvs⟩
            | _ => simp at hact
        | sub =>
            obtain ⟨p, x, hp, hps, hx, hxs⟩ := semCircuit_sub_children Circ hl
            simp only [semActive, semKindOf, hl, hp] at hact hw
            have hcv := semNTSpec_child_valid_sub (semFlagsOf Circ p) col ⟨idx.val, hidx⟩
            cases hsp : semNTSpec (.sub (semFlagsOf Circ p)) col with
            | none => rw [hsp] at hact; simp at hact
            | some triple =>
                rcases triple with ⟨op', w0, w1⟩
                rw [hsp] at hw hcv; dsimp only at hw hcv
                cases hw0 : (if idx.val = 0 then w0 else w1) with
                | none => rw [hw0] at hw; simp at hw
                | some tgt =>
                    rw [hw0] at hw hcv
                    cases tgt with
                    | stay _ => simp [liftSemWire] at hw
                    | child d' c' =>
                        simp only [Option.map_some, liftSemWire, Option.some.injEq,
                          WireTarget.child.injEq] at hw
                        obtain ⟨rfl, rfl⟩ := hw
                        fin_cases d'
                        · simp only [↓reduceIte] at hcv ⊢
                          exact ⟨p, hp, semFlagActive_ctx Circ hcf hps hcv⟩
                        · simp only [Nat.one_ne_zero, ↓reduceIte] at hcv ⊢
                          subst hcv; exact ⟨x, hx, hterm_active x hxs⟩
        | ctxOp g gidx =>
            have hctx_one : ∀ nk : SemNTKind,
                (nk = .ctxAdd0 ∨ nk = .ctxAdd1 ∨ nk = .ctxMul0 ∨ nk = .ctxMul1) →
                semKindOf Circ u = .nonTerm nk →
                (∃ y, Circ.graph.succ u (semD0 C) = some y ∧ Circ.gateSort y = .term) →
                ∃ v, Circ.graph.succ u dir = some v ∧ semActive (semKindOf Circ v) col' = true := by
              intro nk hnk hku ⟨y, hy, hys⟩
              rw [hku] at hact hw; simp only [semActive] at hact; dsimp only at hw
              have hcv := semNTSpec_child_valid_ctx col ⟨idx.val, hidx⟩ nk hnk
              cases hsp : semNTSpec nk col with
              | none => rw [hsp] at hact; simp at hact
              | some triple =>
                  rcases triple with ⟨op', w0, w1⟩
                  rw [hsp] at hw hcv; dsimp only at hw hcv
                  cases hw0 : (if idx.val = 0 then w0 else w1) with
                  | none => rw [hw0] at hw; simp at hw
                  | some tgt =>
                      rw [hw0] at hw hcv
                      cases tgt with
                      | stay _ => simp [liftSemWire] at hw
                      | child d' c' =>
                          simp only [Option.map_some, liftSemWire, Option.some.injEq,
                            WireTarget.child.injEq] at hw
                          obtain ⟨rfl, rfl⟩ := hw
                          obtain ⟨hd0, rfl⟩ := hcv
                          simp only [hd0, ↓reduceIte]
                          exact ⟨y, hy, hterm_active y hys⟩
            rcases semiring_ctxOp_cases g gidx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
            · exact hctx_one .ctxAdd0 (Or.inl rfl)
                (by rw [semKindOf, hl]; rfl)
                (semCircuit_ctxOp_child Circ (by rfl) hl)
            · exact hctx_one .ctxAdd1 (Or.inr (Or.inl rfl))
                (by rw [semKindOf, hl]; rfl)
                (semCircuit_ctxOp_child Circ (by rfl) hl)
            · exact hctx_one .ctxMul0 (Or.inr (Or.inr (Or.inl rfl)))
                (by rw [semKindOf, hl]; rfl)
                (semCircuit_ctxOp_child Circ (by rfl) hl)
            · exact hctx_one .ctxMul1 (Or.inr (Or.inr (Or.inr rfl)))
                (by rw [semKindOf, hl]; rfl)
                (semCircuit_ctxOp_child Circ (by rfl) hl)
        | comp =>
            obtain ⟨p, q, hp, hps, hq, hqs⟩ := semCircuit_comp_children Circ hl
            have hpne := semFlagsOf_nonEmpty_of_ctx Circ hcf p hps
            have hqne := semFlagsOf_nonEmpty_of_ctx Circ hcf q hqs
            simp only [semActive, semKindOf, hl, hp, hq, hpne, hqne, ↓reduceDIte] at hact hw
            have hcv := semNTSpec_child_valid_comp
              ⟨semFlagsOf Circ p, hpne⟩ ⟨semFlagsOf Circ q, hqne⟩ col ⟨idx.val, hidx⟩
            cases hsp : semNTSpec
                (.comp ⟨semFlagsOf Circ p, hpne⟩ ⟨semFlagsOf Circ q, hqne⟩) col with
            | none => rw [hsp] at hact; simp at hact
            | some triple =>
                rcases triple with ⟨op', w0, w1⟩
                rw [hsp] at hw hcv; dsimp only at hw hcv
                cases hw0 : (if idx.val = 0 then w0 else w1) with
                | none => rw [hw0] at hw; simp at hw
                | some tgt =>
                    rw [hw0] at hw hcv
                    cases tgt with
                    | stay _ => simp [liftSemWire] at hw
                    | child d' c' =>
                        simp only [Option.map_some, liftSemWire, Option.some.injEq,
                          WireTarget.child.injEq] at hw
                        obtain ⟨rfl, rfl⟩ := hw
                        fin_cases d'
                        · simp only [↓reduceIte] at hcv ⊢
                          exact ⟨p, hp, semFlagActive_ctx Circ hcf hps hcv⟩
                        · simp only [Nat.one_ne_zero, ↓reduceIte] at hcv ⊢
                          exact ⟨q, hq, semFlagActive_ctx Circ hcf hqs hcv⟩
  wire_arity k col hact := by
    cases k with
    | termOp f =>
        cases col with
        | v0 => intro idx; dsimp only; split_ifs with hlt <;> simp [hlt]
        | _ => simp [semActive] at hact
    | nonTerm nk =>
        simp only [semActive] at hact
        dsimp only
        cases hsp : semNTSpec nk col with
        | none => rw [hsp] at hact; simp at hact
        | some triple =>
            rcases triple with ⟨op, w0, w1⟩
            dsimp only
            have har : ∀ idx : Fin (max 1 (semiringSig C).toSortedSignature.maxRank),
                ((if idx.val = 0 then w0 else w1).map (liftSemWire C)).isSome ↔
                  idx.val < op.expectedArity := fun idx => by
              have hidx : idx.val < 2 := by
                have := idx.isLt; simpa [semiringSig_maxRank] using this
              have h1 := semNTSpec_arity_all nk col ⟨idx.val, hidx⟩; rw [hsp] at h1
              simpa [Option.isSome_map] using h1
            cases op with
            | add => intro idx; exact har idx
            | mul => intro idx; exact har idx
            | copy =>
                refine ⟨by simpa only [Fin.val_zero] using
                  (har ⟨0, by rw [semiringSig_maxRank]; decide⟩).mpr Nat.zero_lt_one,
                  fun idx hne => ?_⟩
                have hnot : ¬ ((if idx.val = 0 then w0 else w1).map (liftSemWire C)).isSome := by
                  rw [har idx]; simp [SemNTOp.expectedArity]; omega
                exact Option.not_isSome_iff_eq_none.mp hnot

/-! ### Public specification API lemmas for `semiringNodeSpec` -/

theorem semD0_val (C : Type*) [Fintype C] [DecidableEq C] : (semD0 C).val = 0 := by rfl
theorem semD1_val (C : Type*) [Fintype C] [DecidableEq C] : (semD1 C).val = 1 := by rfl
theorem semO0_val (C : Type*) [Fintype C] [DecidableEq C] : (semO0 C).val = 0 := by rfl
theorem semO1_val (C : Type*) [Fintype C] [DecidableEq C] : (semO1 C).val = 1 := by rfl

theorem semAdd0Op_arity (C : Type*) [Fintype C] [DecidableEq C] :
    (tslpSignature (semiringSig C)).arity (semAdd0Op C) = 1 := by rfl
theorem semAdd1Op_arity (C : Type*) [Fintype C] [DecidableEq C] :
    (tslpSignature (semiringSig C)).arity (semAdd1Op C) = 1 := by rfl
theorem semMul0Op_arity (C : Type*) [Fintype C] [DecidableEq C] :
    (tslpSignature (semiringSig C)).arity (semMul0Op C) = 1 := by rfl
theorem semMul1Op_arity (C : Type*) [Fintype C] [DecidableEq C] :
    (tslpSignature (semiringSig C)).arity (semMul1Op C) = 1 := by rfl

section SemiringSpecAPI

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {c d : ℕ}

theorem semiringNodeSpec_kindOf_termOp (Circ : SortedCircuit (tslpSignature (semiringSig C)))
    {u : Fin Circ.size} {f : (semiringSig C).Sym} (hl : Circ.gateLabel u = .op (.termOp f)) :
    (semiringNodeSpec C c d).kindOf Circ u = .termOp f := by
  simp only [semiringNodeSpec, semKindOf, hl]
theorem semiringNodeSpec_wire_termOp (f : (semiringSig C).Sym) (i : Fin ((semiringSig C).rank f)) :
    (semiringNodeSpec C c d).wire (.termOp f) .v0
      ⟨i.val, lt_of_lt_of_le i.isLt
        (((semiringSig C).toSortedSignature.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
      some (.child ⟨i.val, lt_of_lt_of_le i.isLt
        (((tslpSignature (semiringSig C)).arity_le_maxRank (.termOp f)).trans
          (Nat.le_max_right _ _))⟩ .v0) := by
  simp only [semiringNodeSpec, i.isLt, ↓reduceDIte]
theorem semiringNodeSpec_kindOf_sub (Circ : SortedCircuit (tslpSignature (semiringSig C)))
    {u p : Fin Circ.size} (hl : Circ.gateLabel u = .op .sub)
    (hp : Circ.graph.succ u (semD0 C) = some p) :
    (semiringNodeSpec C c d).kindOf Circ u = .nonTerm (.sub (semFlagsOf Circ p)) := by
  simp only [semiringNodeSpec, semKindOf, hl, hp]
theorem semiringNodeSpec_kindOf_ctxAdd0 (Circ : SortedCircuit (tslpSignature (semiringSig C)))
    {u : Fin Circ.size} (hl : Circ.gateLabel u = .op (semAdd0Op C)) :
    (semiringNodeSpec C c d).kindOf Circ u = .nonTerm .ctxAdd0 := by
  dsimp only [semiringNodeSpec, semKindOf]; rw [hl]; rfl
theorem semiringNodeSpec_kindOf_ctxAdd1 (Circ : SortedCircuit (tslpSignature (semiringSig C)))
    {u : Fin Circ.size} (hl : Circ.gateLabel u = .op (semAdd1Op C)) :
    (semiringNodeSpec C c d).kindOf Circ u = .nonTerm .ctxAdd1 := by
  dsimp only [semiringNodeSpec, semKindOf]; rw [hl]; rfl
theorem semiringNodeSpec_kindOf_ctxMul0 (Circ : SortedCircuit (tslpSignature (semiringSig C)))
    {u : Fin Circ.size} (hl : Circ.gateLabel u = .op (semMul0Op C)) :
    (semiringNodeSpec C c d).kindOf Circ u = .nonTerm .ctxMul0 := by
  dsimp only [semiringNodeSpec, semKindOf]; rw [hl]; rfl
theorem semiringNodeSpec_kindOf_ctxMul1 (Circ : SortedCircuit (tslpSignature (semiringSig C)))
    {u : Fin Circ.size} (hl : Circ.gateLabel u = .op (semMul1Op C)) :
    (semiringNodeSpec C c d).kindOf Circ u = .nonTerm .ctxMul1 := by
  dsimp only [semiringNodeSpec, semKindOf]; rw [hl]; rfl
theorem semiringNodeSpec_kindOf_comp (Circ : SortedCircuit (tslpSignature (semiringSig C)))
    {u p q : Fin Circ.size} (hl : Circ.gateLabel u = .op .comp)
    (hp : Circ.graph.succ u (semD0 C) = some p) (hq : Circ.graph.succ u (semD1 C) = some q)
    (hpne : (semFlagsOf Circ p).nonEmpty = true) (hqne : (semFlagsOf Circ q).nonEmpty = true) :
    (semiringNodeSpec C c d).kindOf Circ u =
      .nonTerm (.comp ⟨semFlagsOf Circ p, hpne⟩ ⟨semFlagsOf Circ q, hqne⟩) := by
  simp only [semiringNodeSpec, semKindOf, hl, hp, hq, hpne, hqne, ↓reduceDIte]
theorem semiringNodeSpec_sub_active (fp : SemFlags) :
    (semiringNodeSpec C c d).active (.nonTerm (.sub fp)) .sub1 = true ∧
    (semiringNodeSpec C c d).active (.nonTerm (.sub fp)) .sub2 = true ∧
    (semiringNodeSpec C c d).active (.nonTerm (.sub fp)) .sub3 = true := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [semiringNodeSpec, semActive, semNTSpec]; cases fp.hasA <;> rfl
  · dsimp only [semiringNodeSpec, semActive, semNTSpec]; cases fp.hasB <;> rfl
  · dsimp only [semiringNodeSpec, semActive, semNTSpec]; cases fp.hasC1 <;> rfl

theorem semiringNodeSpec_sub_sub1_false {fp : SemFlags} (h : fp.hasA = false) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.sub fp)) .sub1 = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .sub1
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (.child (semD1 C) .v0) := by
  constructor <;> (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire]; rw [h]; rfl)
theorem semiringNodeSpec_sub_sub1_true {fp : SemFlags} (h : fp.hasA = true) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.sub fp)) .sub1 = .op SemiringSym.mul ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .sub1 (semO0 C) =
        some (.child (semD0 C) .ca) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .sub1 (semO1 C) =
        some (.child (semD1 C) .v0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire, semO0, semO1]; rw [h]; rfl)
theorem semiringNodeSpec_sub_sub2_false {fp : SemFlags} (h : fp.hasB = false) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.sub fp)) .sub2 = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .sub2
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some (.stay .sub1) := by
  constructor <;> (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire]; rw [h]; rfl)
theorem semiringNodeSpec_sub_sub2_true {fp : SemFlags} (h : fp.hasB = true) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.sub fp)) .sub2 = .op SemiringSym.mul ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .sub2 (semO0 C) = some (.stay .sub1) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .sub2 (semO1 C) =
        some (.child (semD0 C) .cb) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire, semO0, semO1]; rw [h]; rfl)
theorem semiringNodeSpec_sub_sub3_false {fp : SemFlags} (h : fp.hasC1 = false) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.sub fp)) .sub3 = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .sub3
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some (.stay .sub2) := by
  constructor <;> (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire]; rw [h]; rfl)
theorem semiringNodeSpec_sub_sub3_true {fp : SemFlags} (h : fp.hasC1 = true) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.sub fp)) .sub3 = .op SemiringSym.add ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .sub3 (semO0 C) =
        some (.child (semD0 C) .cc1) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .sub3 (semO1 C) = some (.stay .sub2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire, semO0, semO1]; rw [h]; rfl)
theorem semiringNodeSpec_sub_v0_false {fp : SemFlags} (h : fp.hasC2 = false) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.sub fp)) .v0 = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .v0
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some (.stay .sub3) := by
  constructor <;> (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire]; rw [h]; rfl)
theorem semiringNodeSpec_sub_v0_true {fp : SemFlags} (h : fp.hasC2 = true) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.sub fp)) .v0 = .op SemiringSym.add ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .v0 (semO0 C) = some (.stay .sub3) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.sub fp)) .v0 (semO1 C) =
        some (.child (semD0 C) .cc2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire, semO0, semO1]; rw [h]; rfl)
theorem semiringNodeSpec_comp_ca_ff {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasA = false) (hq : fq.1.hasA = false) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .ca = false := by
  dsimp only [semiringNodeSpec, semActive, semNTSpec]; rw [hp, hq]; rfl
theorem semiringNodeSpec_comp_ca_ft {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasA = false) (hq : fq.1.hasA = true) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .ca = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .ca = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .ca
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (.child (semD1 C) .ca) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire]; rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_ca_tf {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasA = true) (hq : fq.1.hasA = false) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .ca = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .ca = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .ca
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (.child (semD0 C) .ca) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire]; rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_ca_tt {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasA = true) (hq : fq.1.hasA = true) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .ca = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .ca = .op SemiringSym.mul ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .ca (semO0 C) =
        some (.child (semD0 C) .ca) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .ca (semO1 C) =
        some (.child (semD1 C) .ca) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire, semO0, semO1]
     rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_cb_ff {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasB = false) (hq : fq.1.hasB = false) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cb = false := by
  dsimp only [semiringNodeSpec, semActive, semNTSpec]; rw [hp, hq]; rfl
theorem semiringNodeSpec_comp_cb_ft {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasB = false) (hq : fq.1.hasB = true) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cb = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .cb = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cb
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (.child (semD1 C) .cb) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire]; rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_cb_tf {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasB = true) (hq : fq.1.hasB = false) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cb = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .cb = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cb
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (.child (semD0 C) .cb) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire]; rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_cb_tt {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasB = true) (hq : fq.1.hasB = true) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cb = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .cb = .op SemiringSym.mul ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cb (semO0 C) =
        some (.child (semD1 C) .cb) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cb (semO1 C) =
        some (.child (semD0 C) .cb) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire, semO0, semO1]
     rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_sc1_active {fp fq : NonEmptySemFlags} (hqc : fq.1.hasC1 = true) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .sc1L = true ∧
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .sc1R = true := by
  constructor
  · dsimp only [semiringNodeSpec, semActive, semNTSpec]; rw [hqc]; cases fp.1.hasA <;> rfl
  · dsimp only [semiringNodeSpec, semActive, semNTSpec]; rw [hqc]; cases fp.1.hasB <;> rfl
theorem semiringNodeSpec_comp_sc1L_false {fp fq : NonEmptySemFlags}
    (hqc : fq.1.hasC1 = true) (hpa : fp.1.hasA = false) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .sc1L = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc1L
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (.child (semD1 C) .cc1) := by
  constructor <;> (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire]; rw [hqc, hpa]; rfl)
theorem semiringNodeSpec_comp_sc1L_true {fp fq : NonEmptySemFlags}
    (hqc : fq.1.hasC1 = true) (hpa : fp.1.hasA = true) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .sc1L = .op SemiringSym.mul ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc1L (semO0 C) =
        some (.child (semD0 C) .ca) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc1L (semO1 C) =
        some (.child (semD1 C) .cc1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire, semO0, semO1]; rw [hqc, hpa]; rfl)
theorem semiringNodeSpec_comp_sc1R_false {fp fq : NonEmptySemFlags}
    (hqc : fq.1.hasC1 = true) (hpb : fp.1.hasB = false) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .sc1R = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc1R
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some (.stay .sc1L) := by
  constructor <;> (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire]; rw [hqc, hpb]; rfl)
theorem semiringNodeSpec_comp_sc1R_true {fp fq : NonEmptySemFlags}
    (hqc : fq.1.hasC1 = true) (hpb : fp.1.hasB = true) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .sc1R = .op SemiringSym.mul ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc1R (semO0 C) = some (.stay .sc1L) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc1R (semO1 C) =
        some (.child (semD0 C) .cb) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire, semO0, semO1]; rw [hqc, hpb]; rfl)
theorem semiringNodeSpec_comp_cc1_ff {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasC1 = false) (hq : fq.1.hasC1 = false) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cc1 = false := by
  dsimp only [semiringNodeSpec, semActive, semNTSpec]; rw [hp, hq]; rfl
theorem semiringNodeSpec_comp_cc1_ft {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasC1 = false) (hq : fq.1.hasC1 = true) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cc1 = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .cc1 = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cc1
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some (.stay .sc1R) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire]; rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_cc1_tf {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasC1 = true) (hq : fq.1.hasC1 = false) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cc1 = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .cc1 = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cc1
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (.child (semD0 C) .cc1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire]; rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_cc1_tt {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasC1 = true) (hq : fq.1.hasC1 = true) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cc1 = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .cc1 = .op SemiringSym.add ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cc1 (semO0 C) =
        some (.child (semD0 C) .cc1) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cc1 (semO1 C) =
        some (.stay .sc1R) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire, semO0, semO1]
     rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_sc2_active {fp fq : NonEmptySemFlags} (hqc : fq.1.hasC2 = true) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .sc2L = true ∧
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .sc2R = true := by
  constructor
  · dsimp only [semiringNodeSpec, semActive, semNTSpec]; rw [hqc]; cases fp.1.hasA <;> rfl
  · dsimp only [semiringNodeSpec, semActive, semNTSpec]; rw [hqc]; cases fp.1.hasB <;> rfl
theorem semiringNodeSpec_comp_sc2L_false {fp fq : NonEmptySemFlags}
    (hqc : fq.1.hasC2 = true) (hpa : fp.1.hasA = false) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .sc2L = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc2L
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (.child (semD1 C) .cc2) := by
  constructor <;> (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire]; rw [hqc, hpa]; rfl)
theorem semiringNodeSpec_comp_sc2L_true {fp fq : NonEmptySemFlags}
    (hqc : fq.1.hasC2 = true) (hpa : fp.1.hasA = true) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .sc2L = .op SemiringSym.mul ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc2L (semO0 C) =
        some (.child (semD0 C) .ca) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc2L (semO1 C) =
        some (.child (semD1 C) .cc2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire, semO0, semO1]; rw [hqc, hpa]; rfl)
theorem semiringNodeSpec_comp_sc2R_false {fp fq : NonEmptySemFlags}
    (hqc : fq.1.hasC2 = true) (hpb : fp.1.hasB = false) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .sc2R = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc2R
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some (.stay .sc2L) := by
  constructor <;> (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire]; rw [hqc, hpb]; rfl)
theorem semiringNodeSpec_comp_sc2R_true {fp fq : NonEmptySemFlags}
    (hqc : fq.1.hasC2 = true) (hpb : fp.1.hasB = true) :
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .sc2R = .op SemiringSym.mul ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc2R (semO0 C) = some (.stay .sc2L) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .sc2R (semO1 C) =
        some (.child (semD0 C) .cb) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semNTSpec, liftSemWire, semO0, semO1]; rw [hqc, hpb]; rfl)
theorem semiringNodeSpec_comp_cc2_ff {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasC2 = false) (hq : fq.1.hasC2 = false) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cc2 = false := by
  dsimp only [semiringNodeSpec, semActive, semNTSpec]; rw [hp, hq]; rfl
theorem semiringNodeSpec_comp_cc2_ft {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasC2 = false) (hq : fq.1.hasC2 = true) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cc2 = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .cc2 = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cc2
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some (.stay .sc2R) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire]; rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_cc2_tf {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasC2 = true) (hq : fq.1.hasC2 = false) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cc2 = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .cc2 = .copy ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cc2
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ =
        some (.child (semD0 C) .cc2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire]; rw [hp, hq]; rfl)
theorem semiringNodeSpec_comp_cc2_tt {fp fq : NonEmptySemFlags}
    (hp : fp.1.hasC2 = true) (hq : fq.1.hasC2 = true) :
    (semiringNodeSpec C c d).active (.nonTerm (.comp fp fq)) .cc2 = true ∧
    (semiringNodeSpec C c d).gateLab (.nonTerm (.comp fp fq)) .cc2 = .op SemiringSym.add ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cc2 (semO0 C) = some (.stay .sc2R) ∧
    (semiringNodeSpec C c d).wire (.nonTerm (.comp fp fq)) .cc2 (semO1 C) =
        some (.child (semD0 C) .cc2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [semiringNodeSpec, semActive, semNTSpec, liftSemWire, semO0, semO1]
     rw [hp, hq]; rfl)

end SemiringSpecAPI

end SemiringSpec

end Papers.arxiv_1704_08705
