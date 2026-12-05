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

public import Papers.arxiv_1704_08705.AlgEvalNC1Helpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DLOGTIME-Uniform `ℱ(𝒜)-NC¹` Circuit Construction (Theorem 6.1)

Constructs the DLOGTIME-uniform `ℱ(𝒜)-NC¹` circuit family (`AlgEvalParams.toFamily`) and verifies
its FO-uniformity (`sort_spec`, `input_spec`, `op_spec`, `child_spec`, `out_spec`) and logarithmic
depth bound for Theorem 6.1 (`thm-kll`) of `arXiv:1704.08705`.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage)
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

section AlgEvalNC1Build

/-- Gate tags of the `ℱ(𝒜)-NC¹` evaluation circuit. -/
inductive MainTag (bTags M_op : ℕ) : Type where
  | boolGate (t : Fin bTags) : MainTag bTags M_op
  | defTerm : MainTag bTags M_op
  | defCtx : MainTag bTags M_op
  | opGate (k : Fin M_op) : MainTag bTags M_op
  | muxTerm (k : Fin (M_op + 1)) : MainTag bTags M_op
  | muxCtx (k : Fin (M_op + 1)) : MainTag bTags M_op
  deriving DecidableEq

/-- Equivalence between `MainTag bTags M_op` and a finite disjoint sum of `Fin` types. -/
@[expose] def mainTagEquiv (bTags M_op : ℕ) :
    MainTag bTags M_op ≃
      Fin bTags ⊕ Unit ⊕ Unit ⊕ Fin M_op ⊕ Fin (M_op + 1) ⊕ Fin (M_op + 1) where
  toFun := fun
    | .boolGate t => .inl t
    | .defTerm => .inr (.inl ())
    | .defCtx => .inr (.inr (.inl ()))
    | .opGate k => .inr (.inr (.inr (.inl k)))
    | .muxTerm k => .inr (.inr (.inr (.inr (.inl k))))
    | .muxCtx k => .inr (.inr (.inr (.inr (.inr k))))
  invFun := fun
    | .inl t => .boolGate t
    | .inr (.inl ()) => .defTerm
    | .inr (.inr (.inl ())) => .defCtx
    | .inr (.inr (.inr (.inl k))) => .opGate k
    | .inr (.inr (.inr (.inr (.inl k)))) => .muxTerm k
    | .inr (.inr (.inr (.inr (.inr k)))) => .muxCtx k
  left_inv := fun
    | .boolGate _ => rfl | .defTerm => rfl | .defCtx => rfl
    | .opGate _ => rfl | .muxTerm _ => rfl | .muxCtx _ => rfl
  right_inv := fun
    | .inl _ => rfl | .inr (.inl ()) => rfl | .inr (.inr (.inl ())) => rfl
    | .inr (.inr (.inr (.inl _))) => rfl | .inr (.inr (.inr (.inr (.inl _)))) => rfl
    | .inr (.inr (.inr (.inr (.inr _)))) => rfl

instance (bTags M_op : ℕ) : Fintype (MainTag bTags M_op) :=
  Fintype.ofEquiv _ (mainTagEquiv bTags M_op).symm

/-- Parameters for constructing the DLOGTIME-uniform `ℱ(𝒜)-NC¹` evaluation circuit family for a
ranked alphabet `σ` with at least one constant symbol `f₀` and at least one symbol `f₁` of positive
rank. -/
structure AlgEvalParams (σ : RankedAlphabet) where
  /-- A constant symbol `f₀` of rank `0`. -/
  f₀ : σ.Sym
  /-- Proof that `σ.rank f₀ = 0`. -/
  hf0 : σ.rank f₀ = 0
  /-- A symbol `f₁` of positive rank. -/
  f₁ : σ.Sym
  /-- Proof that `0 < σ.rank f₁`. -/
  hf1 : 0 < σ.rank f₁
  /-- Constant slope for the depth bound on `balancedTSLPTree`. -/
  C_d : ℕ
  /-- Dimension of the FOM interpretation computing the balanced TSLP tree. -/
  D_tree : ℕ
  /-- Admissible FOM interpretation from binary word encodings to TSLP trees. -/
  I_tree : FOMInterp (wordLanguage Bool)
    (treeAncLanguage (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ))) D_tree

namespace AlgEvalParams

variable {σ : RankedAlphabet}

/-- Maximum fan-in `max 1 (tslpSignature σ).maxRank` of balanced TSLP trees. -/
abbrev K (_P : AlgEvalParams σ) : ℕ := max 1 (tslpSignature σ).maxRank
/-- Cardinality of the TSLP operation alphabet `TslpOp σ`. -/
abbrev M_op (_P : AlgEvalParams σ) : ℕ := Fintype.card (TslpOp σ)
/-- Bit-width needed to encode a TSLP operation index in `Fin P.M_op`. -/
abbrev C_op (P : AlgEvalParams σ) : ℕ := bitWidth P.M_op
/-- Tuple width sufficient to store path-address codes in `Fin (n ^ H)`. -/
abbrev H (P : AlgEvalParams σ) : ℕ := 3 * P.C_d * bitWidth P.K + bitWidth P.K + 3
/-- Upper bound on the depth of balanced TSLP trees for input length `n`. -/
abbrev D_max (P : AlgEvalParams σ) (n : ℕ) : ℕ := P.C_d * bitWidth n + P.C_d + 1
theorem D_max_eq (P : AlgEvalParams σ) (n : ℕ) :
    P.D_max n = P.C_d * bitWidth n + P.C_d + 1 := by rfl
/-- Layer stride separating consecutive path depths in `mkCirc`. -/
abbrev stride (P : AlgEvalParams σ) : ℕ := P.M_op + 2

theorem hK_ge2 (P : AlgEvalParams σ) : 2 ≤ P.K :=
  le_trans (by simpa [tslpSignature_arity_sub] using (tslpSignature σ).arity_le_maxRank .sub)
    (Nat.le_max_right 1 _)

theorem hH_pos (P : AlgEvalParams σ) : 0 < P.H := by dsimp only [H]; omega

theorem haddr_lt (P : AlgEvalParams σ) {n : ℕ} (hn2 : 2 ≤ n) :
    2 ^ ((P.C_d * bitWidth n + P.C_d + 1) * bitWidth P.K + 1) < n ^ P.H :=
  two_pow_addr_bound hn2

theorem hlen_bd (P : AlgEvalParams σ) {n : ℕ} (hn2 : 2 ≤ n) :
    (P.C_d * bitWidth n + P.C_d + 1) * bitWidth P.K + 1 < n ^ P.H :=
  lt_trans Nat.lt_two_pow_self (P.haddr_lt hn2)

/-- Enumeration of `TslpOp σ` by `Fin P.M_op`. -/
noncomputable def eOp (P : AlgEvalParams σ) : TslpOp σ ≃ Fin P.M_op := Fintype.equivFin (TslpOp σ)

variable (P : AlgEvalParams σ)

/-- FOM formula checking whether the TSLP tree node at path `u` has operation `j`. -/
@[expose] noncomputable def wordPathOpFOM : FOMFormula (wordLanguage Bool) (Fin (P.H + P.C_op)) :=
  FOMFormula.iOr fun op : TslpOp σ =>
    FOMFormula.and
      (isColorTupleFOM P.M_op (P.eOp op) (fun j => Fin.natAdd P.H j))
      ((wordPathHasSpecificOpFOM P.I_tree P.H op).relabel (Fin.castAdd P.C_op))

theorem wordPathOpFOM_eq :
    P.wordPathOpFOM = FOMFormula.iOr fun op : TslpOp σ =>
      FOMFormula.and
        (isColorTupleFOM P.M_op (P.eOp op) (fun j => Fin.natAdd P.H j))
        ((wordPathHasSpecificOpFOM P.I_tree P.H op).relabel (Fin.castAdd P.C_op)) := by rfl

/-- DLOGTIME-uniform Boolean `NC¹` family evaluating `wordPathOpFOM` across all `(u, j)`. -/
noncomputable def bFam :
    UniformBoolNC1MultiFamily (P.H + P.C_op) (fun n _ x v =>
      P.wordPathOpFOM.Realize (inst := wordStructOfFun n x) v) :=
  UniformBoolNC1MultiFamily.ofFOMFormula P.wordPathOpFOM

/-- Gate-tuple dimension inherited from `P.bFam`. -/
noncomputable abbrev dim : ℕ := P.bFam.dim

theorem hHdim : P.H ≤ P.dim := le_trans (Nat.le_add_right P.H P.C_op) P.bFam.dim_ge

theorem hHCdim : P.H + P.C_op ≤ P.dim := P.bFam.dim_ge

/-- Enumeration of `MainTag P.bFam.tags P.M_op` by `Fin`. -/
noncomputable def eTag :
    MainTag P.bFam.tags P.M_op ≃ Fin (Fintype.card (MainTag P.bFam.tags P.M_op)) :=
  Fintype.equivFin (MainTag P.bFam.tags P.M_op)

/-- Projection onto the first `P.H` coordinates encoding a tree path address. -/
@[expose] def firstH {n : ℕ} (u : Fin P.dim → Fin n) : Fin P.H → Fin n :=
  fun i => u ⟨i.val, lt_of_lt_of_le i.isLt P.hHdim⟩

theorem firstH_apply {n : ℕ} (u : Fin P.dim → Fin n) (i : Fin P.H) :
    P.firstH u i = u ⟨i.val, lt_of_lt_of_le i.isLt P.hHdim⟩ := by rfl

/-- All-zero gate-coordinate tuple at input length `n`. -/
@[expose] def zTup {n : ℕ} (hn : 0 < n) : Fin P.dim → Fin n := fun _ => ⟨0, hn⟩

theorem zTup_apply {n : ℕ} (hn : 0 < n) (i : Fin P.dim) : P.zTup hn i = ⟨0, hn⟩ := by rfl

/-- Remaining depth `D_max n - |ρ|` for a valid short path address `ρ`, or `0` otherwise. -/
noncomputable def remDepth {n : ℕ} (u : Fin P.dim → Fin n) : ℕ := by
  classical
  exact if h : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
      addrCode P.K ρ = lexRank (P.firstH u) ∧ ρ.length < P.D_max n then
    P.D_max n - (Classical.choose h.2).length
  else 0

theorem remDepth_of {n : ℕ} (hn2 : 2 ≤ n) (u : Fin P.dim → Fin n) (ρ : List (Fin P.K))
    (hcode : addrCode P.K ρ = lexRank (P.firstH u)) (hlt : ρ.length < P.D_max n) :
    P.remDepth u = P.D_max n - ρ.length := by
  classical
  have hex : 2 ≤ n ∧ ∃ ρ' : List (Fin P.K),
      addrCode P.K ρ' = lexRank (P.firstH u) ∧ ρ'.length < P.D_max n := ⟨hn2, ρ, hcode, hlt⟩
  dsimp only [remDepth]
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex.2
  have heq : Classical.choose hex.2 = ρ := addrCode_injective P.K (hspec.1.trans hcode.symm)
  rw [heq]

theorem remDepth_eq_zero {n : ℕ} (u : Fin P.dim → Fin n)
    (hnot : ¬ (2 ≤ n ∧ ∃ ρ : List (Fin P.K),
      addrCode P.K ρ = lexRank (P.firstH u) ∧ ρ.length < P.D_max n)) :
    P.remDepth u = 0 := by
  classical
  dsimp only [remDepth]
  rw [dite_eq_right hnot]

theorem remDepth_le {n : ℕ} (u : Fin P.dim → Fin n) : P.remDepth u ≤ P.D_max n := by
  classical
  dsimp only [remDepth]; split_ifs <;> omega

theorem childAddr_lt {n : ℕ} {u : Fin P.dim → Fin n} (d : Fin P.K)
    (hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
      addrCode P.K ρ = lexRank (P.firstH u) ∧ ρ.length < P.D_max n) :
    addrCode P.K (Classical.choose hex.2 ++ [d]) < n ^ P.H := by
  have hlen : (Classical.choose hex.2 ++ [d]).length ≤ P.D_max n := by
    simp only [List.length_append, List.length_singleton]
    exact (Classical.choose_spec hex.2).2
  exact lt_trans (lt_of_lt_of_le (addrCode_bounds (by simp : _ ≠ [])).2
    (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1))) (P.haddr_lt hex.1)

/-- Padded gate-coordinate tuple encoding the `d`-th child path `ρ ++ [d]` of `u`. -/
noncomputable def childPad {n : ℕ} (hn : 0 < n) (u : Fin P.dim → Fin n) (d : Fin P.K)
    (hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
      addrCode P.K ρ = lexRank (P.firstH u) ∧ ρ.length < P.D_max n) : Fin P.dim → Fin n :=
  padTuple (d := P.dim) hn (lexEquiv.symm ⟨addrCode P.K (Classical.choose hex.2 ++ [d]),
    P.childAddr_lt d hex⟩)

theorem childPad_apply {n : ℕ} (hn : 0 < n) (u : Fin P.dim → Fin n) (d : Fin P.K)
    (hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
      addrCode P.K ρ = lexRank (P.firstH u) ∧ ρ.length < P.D_max n) (r : Fin P.dim) :
    P.childPad hn u d hex r =
      padTuple (d := P.dim) hn (lexEquiv.symm ⟨addrCode P.K (Classical.choose hex.2 ++ [d]),
        P.childAddr_lt d hex⟩) r := by
  unfold childPad; rfl

theorem firstH_childPad {n : ℕ} (hn : 0 < n) (u : Fin P.dim → Fin n) (d : Fin P.K)
    (hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
      addrCode P.K ρ = lexRank (P.firstH u) ∧ ρ.length < P.D_max n) :
    lexRank (P.firstH (P.childPad hn u d hex)) = addrCode P.K (Classical.choose hex.2 ++ [d]) := by
  have h1 : P.firstH (P.childPad hn u d hex) =
      lexEquiv.symm ⟨addrCode P.K (Classical.choose hex.2 ++ [d]), P.childAddr_lt d hex⟩ := by
    funext i; simp [firstH, childPad, padTuple_apply, i.isLt]
  rw [h1]
  exact congrArg Fin.val (lexEquiv.apply_symm_apply _)

theorem remDepth_childPad {n : ℕ} (hn : 0 < n) (u : Fin P.dim → Fin n) (d : Fin P.K)
    (hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
      addrCode P.K ρ = lexRank (P.firstH u) ∧ ρ.length < P.D_max n) :
    P.remDepth (P.childPad hn u d hex) + 1 = P.remDepth u := by
  set ρ := Classical.choose hex.2
  have hρ : addrCode P.K ρ = lexRank (P.firstH u) ∧ ρ.length < P.D_max n :=
    Classical.choose_spec hex.2
  have hru : P.remDepth u = P.D_max n - ρ.length := P.remDepth_of hex.1 u ρ hρ.1 hρ.2
  have hch_rk : lexRank (P.firstH (P.childPad hn u d hex)) = addrCode P.K (ρ ++ [d]) :=
    P.firstH_childPad hn u d hex
  by_cases hlt' : (ρ ++ [d]).length < P.D_max n
  · have hrc := P.remDepth_of hex.1 (P.childPad hn u d hex) (ρ ++ [d]) hch_rk.symm hlt'
    simp only [List.length_append, List.length_singleton] at hrc hlt'
    omega
  · have hrc : P.remDepth (P.childPad hn u d hex) = 0 := by
      apply P.remDepth_eq_zero
      rintro ⟨_, ρ', hcode', hlt2⟩
      have heq : ρ' = ρ ++ [d] := addrCode_injective P.K (hcode'.trans hch_rk)
      rw [heq] at hlt2; exact hlt' hlt2
    simp only [List.length_append, List.length_singleton] at hlt'
    have hρ_lt : ρ.length < P.D_max n := hρ.2
    omega

/-- Padded coordinate tuple combining path prefix `P.firstH u` with operation selector `j`. -/
@[expose] noncomputable def selPad {n : ℕ} (hn : 0 < n) (u : Fin P.dim → Fin n) (j : Fin P.M_op) :
    Fin P.dim → Fin n :=
  padTuple (d := P.dim) hn (Fin.append (P.firstH u) (colorTuple _ hn P.M_op j))

/-! ### Layered circuit construction `mkCirc` -/

/-- The `n`-th layered algebraic `NC¹` circuit over `(ℬ, ℱ(𝒜))` evaluating balanced TSLP trees. -/
noncomputable def mkCirc (n : ℕ) (hn : 0 < n) :
    AlgInputCircuit (tslpSignature σ)
      (Fin (Fintype.card (MainTag P.bFam.tags P.M_op)) × (Fin P.dim → Fin n)) n :=
  let bC := P.bFam.circuit n hn
  let L0 := max bC.depth 1 + 1
  let Dtot := L0 + P.D_max n * P.stride + (P.M_op + 1)
  { depth := Dtot
    level := fun g => match P.eTag.symm g.1 with
      | .boolGate t => ⟨(bC.level (t, g.2)).val, by
          have := (bC.level (t, g.2)).isLt; omega⟩
      | .defTerm => ⟨0, by omega⟩
      | .defCtx => ⟨1, by omega⟩
      | .opGate _ => ⟨L0 + P.remDepth g.2 * P.stride, by
          have h1 := Nat.mul_le_mul_right P.stride (P.remDepth_le g.2); omega⟩
      | .muxTerm k => ⟨L0 + P.remDepth g.2 * P.stride + (k.val + 1), by
          have h1 := Nat.mul_le_mul_right P.stride (P.remDepth_le g.2)
          have := k.isLt; omega⟩
      | .muxCtx k => ⟨L0 + P.remDepth g.2 * P.stride + (k.val + 1), by
          have h1 := Nat.mul_le_mul_right P.stride (P.remDepth_le g.2)
          have := k.isLt; omega⟩
    gateSort := fun g => match P.eTag.symm g.1 with
      | .boolGate _ => none
      | .defTerm => some .term
      | .defCtx => some .ctx
      | .opGate k => some ((tslpSignature σ).outSort (P.eOp.symm k))
      | .muxTerm _ => some .term
      | .muxCtx _ => some .ctx
    gateLabel := fun g => match P.eTag.symm g.1 with
      | .boolGate t => (bC.toAlgCircuit (tslpSignature σ)).gateLabel (t, g.2)
      | .defTerm => .inr (.algOp (.termOp P.f₀))
      | .defCtx => .inr (.algOp (.ctxOp P.f₁ ⟨0, P.hf1⟩))
      | .opGate k => .inr (.algOp (P.eOp.symm k))
      | .muxTerm _ => .inr (.mux .term)
      | .muxCtx _ => .inr (.mux .ctx)
    child := fun g p => by
      classical
      exact match P.eTag.symm g.1 with
      | .boolGate t =>
          let c := (bC.toAlgCircuit (tslpSignature σ)).child (t, g.2) p
          (P.eTag (.boolGate c.1), c.2)
      | .defTerm => (P.eTag .defTerm, P.zTup hn)
      | .defCtx => (P.eTag .defTerm, P.zTup hn)
      | .opGate k =>
          let op := P.eOp.symm k
          if hp : p.val < (tslpSignature σ).arity op then
            let s := (tslpSignature σ).argSort op ⟨p.val, hp⟩
            if hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
                addrCode P.K ρ = lexRank (P.firstH g.2) ∧ ρ.length < P.D_max n then
              let dK : Fin P.K := ⟨p.val, lt_of_lt_of_le hp
                (((tslpSignature σ).arity_le_maxRank op).trans (Nat.le_max_right 1 _))⟩
              let tgt := match s with
                | .term => MainTag.muxTerm (Fin.last P.M_op)
                | .ctx => MainTag.muxCtx (Fin.last P.M_op)
              (P.eTag tgt, P.childPad hn g.2 dK hex)
            else
              let tgt := match s with
                | .term => MainTag.defTerm
                | .ctx => MainTag.defCtx
              (P.eTag tgt, P.zTup hn)
          else (P.eTag .defTerm, P.zTup hn)
      | .muxTerm k =>
          if hk : k.val = 0 then
            if p.val = 0 then (P.eTag (.boolGate P.bFam.outTag), P.zTup hn)
            else (P.eTag .defTerm, P.zTup hn)
          else
            let j : Fin P.M_op := ⟨k.val - 1, by have := k.isLt; omega⟩
            let prev : Fin (P.M_op + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
            if (tslpSignature σ).outSort (P.eOp.symm j) = .term then
              if p.val = 0 then
                if n = 1 then (P.eTag (.boolGate P.bFam.outTag), P.zTup hn)
                else (P.eTag (.boolGate P.bFam.outTag), P.selPad hn g.2 j)
              else if p.val = 1 then (P.eTag (.muxTerm prev), g.2)
              else (P.eTag (.opGate j), g.2)
            else
              if p.val = 0 then (P.eTag (.boolGate P.bFam.outTag), P.zTup hn)
              else (P.eTag (.muxTerm prev), g.2)
      | .muxCtx k =>
          if hk : k.val = 0 then
            if p.val = 0 then (P.eTag (.boolGate P.bFam.outTag), P.zTup hn)
            else (P.eTag .defCtx, P.zTup hn)
          else
            let j : Fin P.M_op := ⟨k.val - 1, by have := k.isLt; omega⟩
            let prev : Fin (P.M_op + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
            if (tslpSignature σ).outSort (P.eOp.symm j) = .ctx then
              if p.val = 0 then
                if n = 1 then (P.eTag (.boolGate P.bFam.outTag), P.zTup hn)
                else (P.eTag (.boolGate P.bFam.outTag), P.selPad hn g.2 j)
              else if p.val = 1 then (P.eTag (.muxCtx prev), g.2)
              else (P.eTag (.opGate j), g.2)
            else
              if p.val = 0 then (P.eTag (.boolGate P.bFam.outTag), P.zTup hn)
              else (P.eTag (.muxCtx prev), g.2)
    sort_ok := fun g => by
      cases h : P.eTag.symm g.1 with
      | boolGate t => exact (bC.toAlgCircuit (tslpSignature σ)).sort_ok (t, g.2)
      | defTerm => rfl
      | defCtx => rfl
      | opGate _ => rfl
      | muxTerm _ => rfl
      | muxCtx _ => rfl
    child_ok := fun g op hl i => by
      dsimp only at hl ⊢
      cases h : P.eTag.symm g.1 with
      | boolGate t =>
          rw [h] at hl
          have hok := (bC.toAlgCircuit (tslpSignature σ)).child_ok (t, g.2) op hl i
          simp only [Equiv.symm_apply_apply]
          exact ⟨Fin.lt_def.mpr hok.1, hok.2⟩
      | defTerm =>
          rw [h] at hl; injection hl with hop; subst hop
          have hi : i.val < σ.rank P.f₀ := i.isLt
          rw [P.hf0] at hi
          exact absurd hi (Nat.not_lt_zero _)
      | defCtx =>
          rw [h] at hl; injection hl with hop; subst hop
          simp only [Equiv.symm_apply_apply]
          exact ⟨Fin.mk_lt_mk.mpr (by omega), rfl⟩
      | opGate k =>
          rw [h] at hl; injection hl with hop; subst hop
          have hi : i.val < (tslpSignature σ).arity (P.eOp.symm k) := i.isLt
          have hi_eq : (⟨i.val, hi⟩ : Fin ((tslpSignature σ).arity (P.eOp.symm k))) = i :=
            Fin.ext rfl
          simp only [hi, ↓reduceDIte, hi_eq]
          split_ifs with hex
          · let dK : Fin P.K := ⟨i.val, lt_of_lt_of_le hi
              (((tslpSignature σ).arity_le_maxRank _).trans (Nat.le_max_right 1 _))⟩
            have hrc := P.remDepth_childPad hn g.2 dK hex
            have hmul : P.remDepth (P.childPad hn g.2 dK hex) * P.stride + P.stride =
                P.remDepth g.2 * P.stride := by
              rw [← hrc, Nat.add_mul, one_mul]
            simp only [Equiv.symm_apply_apply]
            have hstep : ∀ s : TslpSort,
                (match (match s with
                    | .term => MainTag.muxTerm (Fin.last P.M_op)
                    | .ctx => MainTag.muxCtx (Fin.last P.M_op) : MainTag P.bFam.tags P.M_op) with
                  | .boolGate t => ⟨(bC.level (t, P.childPad hn g.2 dK hex)).val,
                      by have := (bC.level (t, P.childPad hn g.2 dK hex)).isLt
                         dsimp only [Dtot, L0]; omega⟩
                  | .defTerm => ⟨0, by dsimp only [Dtot, L0]; omega⟩
                  | .defCtx => ⟨1, by dsimp only [Dtot, L0]; omega⟩
                  | .opGate _ => ⟨L0 + P.remDepth (P.childPad hn g.2 dK hex) * P.stride,
                      by have h1 := Nat.mul_le_mul_right P.stride
                           (P.remDepth_le (P.childPad hn g.2 dK hex))
                         dsimp only [Dtot, L0]; omega⟩
                  | .muxTerm k' =>
                      ⟨L0 + P.remDepth (P.childPad hn g.2 dK hex) * P.stride + (k'.val + 1),
                      by have h1 := Nat.mul_le_mul_right P.stride
                           (P.remDepth_le (P.childPad hn g.2 dK hex))
                         have := k'.isLt; dsimp only [Dtot, L0]; omega⟩
                  | .muxCtx k' =>
                      ⟨L0 + P.remDepth (P.childPad hn g.2 dK hex) * P.stride + (k'.val + 1),
                      by have h1 := Nat.mul_le_mul_right P.stride
                           (P.remDepth_le (P.childPad hn g.2 dK hex))
                         have := k'.isLt; dsimp only [Dtot, L0]; omega⟩ : Fin (Dtot + 1)) <
                  ⟨L0 + P.remDepth g.2 * P.stride,
                    by have h1 := Nat.mul_le_mul_right P.stride (P.remDepth_le g.2)
                       dsimp only [Dtot, L0]; omega⟩ ∧
                (match (match s with
                    | .term => MainTag.muxTerm (Fin.last P.M_op)
                    | .ctx => MainTag.muxCtx (Fin.last P.M_op) : MainTag P.bFam.tags P.M_op) with
                  | .boolGate _ => none | .defTerm => some .term | .defCtx => some .ctx
                  | .opGate k' => some ((tslpSignature σ).outSort (P.eOp.symm k'))
                  | .muxTerm _ => some .term | .muxCtx _ => some .ctx) = some s := by
              intro s; cases s <;>
                exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [stride] at hmul ⊢; omega), rfl⟩
            exact hstep ((tslpSignature σ).argSort (P.eOp.symm k) i)
          · simp only [Equiv.symm_apply_apply]
            have hstep : ∀ s : TslpSort,
                (match (match s with
                    | .term => MainTag.defTerm
                    | .ctx => MainTag.defCtx : MainTag P.bFam.tags P.M_op) with
                  | .boolGate t => ⟨(bC.level (t, P.zTup hn)).val,
                      by have := (bC.level (t, P.zTup hn)).isLt
                         dsimp only [Dtot, L0]; omega⟩
                  | .defTerm => ⟨0, by dsimp only [Dtot, L0]; omega⟩
                  | .defCtx => ⟨1, by dsimp only [Dtot, L0]; omega⟩
                  | .opGate _ => ⟨L0 + P.remDepth (P.zTup hn) * P.stride,
                      by have h1 := Nat.mul_le_mul_right P.stride (P.remDepth_le (P.zTup hn))
                         dsimp only [Dtot, L0]; omega⟩
                  | .muxTerm k' => ⟨L0 + P.remDepth (P.zTup hn) * P.stride + (k'.val + 1),
                      by have h1 := Nat.mul_le_mul_right P.stride (P.remDepth_le (P.zTup hn))
                         have := k'.isLt; dsimp only [Dtot, L0]; omega⟩
                  | .muxCtx k' => ⟨L0 + P.remDepth (P.zTup hn) * P.stride + (k'.val + 1),
                      by have h1 := Nat.mul_le_mul_right P.stride (P.remDepth_le (P.zTup hn))
                         have := k'.isLt; dsimp only [Dtot, L0]; omega⟩ : Fin (Dtot + 1)) <
                  ⟨L0 + P.remDepth g.2 * P.stride,
                    by have h1 := Nat.mul_le_mul_right P.stride (P.remDepth_le g.2)
                       dsimp only [Dtot, L0]; omega⟩ ∧
                (match (match s with
                    | .term => MainTag.defTerm
                    | .ctx => MainTag.defCtx : MainTag P.bFam.tags P.M_op) with
                  | .boolGate _ => none | .defTerm => some .term | .defCtx => some .ctx
                  | .opGate k' => some ((tslpSignature σ).outSort (P.eOp.symm k'))
                  | .muxTerm _ => some .term | .muxCtx _ => some .ctx) = some s := by
              intro s; cases s <;>
                exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega), rfl⟩
            exact hstep ((tslpSignature σ).argSort (P.eOp.symm k) i)
      | muxTerm k =>
          rw [h] at hl; injection hl with hop; subst hop
          by_cases hk : k.val = 0
          · simp only [hk, ↓reduceDIte]
            by_cases hp0 : i.val = 0
            · simp only [hp0, ↓reduceIte, Equiv.symm_apply_apply]
              exact ⟨Fin.mk_lt_mk.mpr (lt_of_lt_of_le (Fin.isLt _) (by dsimp only [L0]; omega)),
                by simp [boolExtSignature_argSort_mux, hp0]⟩
            · simp only [hp0, ↓reduceIte, Equiv.symm_apply_apply]
              exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                by simp [boolExtSignature_argSort_mux, hp0]⟩
          · simp only [hk, ↓reduceDIte]
            by_cases hst : (tslpSignature σ).outSort
                (P.eOp.symm ⟨k.val - 1, by have := k.isLt; omega⟩) = .term
            · simp only [hst, ↓reduceIte]
              by_cases hp0 : i.val = 0
              · simp only [hp0, ↓reduceIte]
                split_ifs <;>
                · simp only [Equiv.symm_apply_apply]
                  exact ⟨Fin.mk_lt_mk.mpr (lt_of_lt_of_le (Fin.isLt _)
                      (by dsimp only [L0]; omega)),
                    by simp [boolExtSignature_argSort_mux, hp0]⟩
              · by_cases hp1 : i.val = 1
                · simp only [hp0, ↓reduceIte]
                  simp only [hp1, ↓reduceIte, Equiv.symm_apply_apply]
                  exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                    by simp [boolExtSignature_argSort_mux, hp0]⟩
                · simp only [hp0, ↓reduceIte]
                  simp only [hp1, ↓reduceIte, Equiv.symm_apply_apply]
                  exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                    by simp [boolExtSignature_argSort_mux, hp0, hst]⟩
            · simp only [hst, ↓reduceIte]
              by_cases hp0 : i.val = 0
              · simp only [hp0, ↓reduceIte, Equiv.symm_apply_apply]
                exact ⟨Fin.mk_lt_mk.mpr (lt_of_lt_of_le (Fin.isLt _)
                    (by dsimp only [L0]; omega)),
                  by simp [boolExtSignature_argSort_mux, hp0]⟩
              · simp only [hp0, ↓reduceIte, Equiv.symm_apply_apply]
                exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                  by simp [boolExtSignature_argSort_mux, hp0]⟩
      | muxCtx k =>
          rw [h] at hl; injection hl with hop; subst hop
          by_cases hk : k.val = 0
          · simp only [hk, ↓reduceDIte]
            by_cases hp0 : i.val = 0
            · simp only [hp0, ↓reduceIte, Equiv.symm_apply_apply]
              exact ⟨Fin.mk_lt_mk.mpr (lt_of_lt_of_le (Fin.isLt _) (by dsimp only [L0]; omega)),
                by simp [boolExtSignature_argSort_mux, hp0]⟩
            · simp only [hp0, ↓reduceIte, Equiv.symm_apply_apply]
              exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                by simp [boolExtSignature_argSort_mux, hp0]⟩
          · simp only [hk, ↓reduceDIte]
            by_cases hsc : (tslpSignature σ).outSort
                (P.eOp.symm ⟨k.val - 1, by have := k.isLt; omega⟩) = .ctx
            · simp only [hsc, ↓reduceIte]
              by_cases hp0 : i.val = 0
              · simp only [hp0, ↓reduceIte]
                split_ifs <;>
                · simp only [Equiv.symm_apply_apply]
                  exact ⟨Fin.mk_lt_mk.mpr (lt_of_lt_of_le (Fin.isLt _)
                      (by dsimp only [L0]; omega)),
                    by simp [boolExtSignature_argSort_mux, hp0]⟩
              · by_cases hp1 : i.val = 1
                · simp only [hp0, ↓reduceIte]
                  simp only [hp1, ↓reduceIte, Equiv.symm_apply_apply]
                  exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                    by simp [boolExtSignature_argSort_mux, hp0]⟩
                · simp only [hp0, ↓reduceIte]
                  simp only [hp1, ↓reduceIte, Equiv.symm_apply_apply]
                  exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                    by simp [boolExtSignature_argSort_mux, hp0, hsc]⟩
            · simp only [hsc, ↓reduceIte]
              by_cases hp0 : i.val = 0
              · simp only [hp0, ↓reduceIte, Equiv.symm_apply_apply]
                exact ⟨Fin.mk_lt_mk.mpr (lt_of_lt_of_le (Fin.isLt _)
                    (by dsimp only [L0]; omega)),
                  by simp [boolExtSignature_argSort_mux, hp0]⟩
              · simp only [hp0, ↓reduceIte, Equiv.symm_apply_apply]
                exact ⟨Fin.mk_lt_mk.mpr (by dsimp only [L0]; omega),
                  by simp [boolExtSignature_argSort_mux, hp0]⟩ }

/-! ### Pure-`IsFO` uniformity formulas and realization lemmas -/

private noncomputable def zFOM : FOMFormula emptyLanguage (Fin P.dim) :=
  tupleIsZeroFOM P.dim

private theorem realize_zFOM {n : ℕ} (hn : 0 < n) (u : Fin P.dim → Fin n) :
    P.zFOM.Realize u ↔ u = P.zTup hn := by
  rw [zFOM, realize_tupleIsZeroFOM hn P.dim u]
  constructor
  · intro h0; funext i
    have := (Finset.sum_eq_zero_iff.mp (by rwa [lexRank_apply] at h0)) i (Finset.mem_univ i)
    rcases Nat.mul_eq_zero.mp this with h1 | h2
    · exact Fin.ext h1
    · exact absurd h2 (Nat.ne_of_gt (Nat.pow_pos hn))
  · intro h0; subst h0; simp [zTup, lexRank_apply]

private noncomputable def u1EqU2FOM : FOMFormula emptyLanguage (Fin P.dim ⊕ Fin P.dim) :=
  tupleEqL P.dim Sum.inl Sum.inr

private theorem realize_u1EqU2FOM {n : ℕ} (u₁ u₂ : Fin P.dim → Fin n) :
    P.u1EqU2FOM.Realize (Sum.elim u₁ u₂) ↔ u₁ = u₂ := by
  simp only [u1EqU2FOM, realize_tupleEqL, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => lexEquiv.injective (Fin.ext h), fun h => congrArg lexRank h⟩

private noncomputable def isSelPadFOM (j : Fin P.M_op) :
    FOMFormula emptyLanguage (Fin P.dim ⊕ Fin P.dim) :=
  FOMFormula.iAnd fun i : Fin P.dim =>
    if _ : i.val < P.H then FOMFormula.eq (.inr i) (.inl i)
    else if _ : i.val < P.H + P.C_op then
      if j.val.testBit (P.C_op - 1 - (i.val - P.H)) then isOneFOM (.inr i)
      else FOMFormula.isZero (.inr i)
    else FOMFormula.isZero (.inr i)

private theorem isFO_isSelPadFOM (j : Fin P.M_op) : FOMFormula.IsFO (P.isSelPadFOM j) :=
  FOMFormula.isFO_iAnd _ fun i => by
    split_ifs
    · exact FOMFormula.isFO_eq _ _
    · exact isFO_isOneFOM _
    · exact FOMFormula.isFO_isZero _
    · exact FOMFormula.isFO_isZero _

private theorem selPad_apply_lt_H {n : ℕ} (hn : 0 < n) (u₁ : Fin P.dim → Fin n)
    (j : Fin P.M_op) {i : Fin P.dim} (h1 : i.val < P.H) :
    P.selPad hn u₁ j i = u₁ i := by
  have hlt : i.val < P.H + P.C_op := by omega
  have heq : (⟨i.val, hlt⟩ : Fin (P.H + P.C_op)) = Fin.castAdd P.C_op ⟨i.val, h1⟩ := Fin.ext rfl
  simp only [selPad, padTuple_apply, hlt, ↓reduceDIte, heq, Fin.append_left, firstH]

private theorem selPad_apply_mid {n : ℕ} (hn : 0 < n) (u₁ : Fin P.dim → Fin n)
    (j : Fin P.M_op) {i : Fin P.dim} (h1 : ¬ i.val < P.H) (h2 : i.val < P.H + P.C_op) :
    P.selPad hn u₁ j i =
      colorTuple n hn P.M_op j ⟨i.val - P.H, by dsimp only [C_op] at h2 ⊢; omega⟩ := by
  have heq : (⟨i.val, h2⟩ : Fin (P.H + P.C_op)) =
      Fin.natAdd P.H ⟨i.val - P.H, by dsimp only [C_op] at h2 ⊢; omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [selPad, padTuple_apply, h2, ↓reduceDIte, heq, Fin.append_right]

private theorem selPad_apply_ge {n : ℕ} (hn : 0 < n) (u₁ : Fin P.dim → Fin n)
    (j : Fin P.M_op) {i : Fin P.dim} (h2 : ¬ i.val < P.H + P.C_op) :
    P.selPad hn u₁ j i = ⟨0, hn⟩ := by
  simp only [selPad, padTuple_apply, h2, ↓reduceDIte]

private theorem realize_isSelPadFOM {n : ℕ} (hn2 : 2 ≤ n) (j : Fin P.M_op)
    (u₁ u₂ : Fin P.dim → Fin n) :
    (P.isSelPadFOM j).Realize (Sum.elim u₁ u₂) ↔ u₂ = P.selPad (by omega) u₁ j := by
  have hn : 0 < n := by omega
  simp only [isSelPadFOM, FOMFormula.realize_iAnd]
  constructor
  · intro hall; funext i
    have hi := hall i
    by_cases h1 : i.val < P.H
    · simp only [h1, ↓reduceDIte, FOMFormula.realize_eq, Sum.elim_inr, Sum.elim_inl] at hi
      rw [P.selPad_apply_lt_H hn u₁ j h1]; exact hi
    · by_cases h2 : i.val < P.H + P.C_op
      · rw [P.selPad_apply_mid hn u₁ j h1 h2]
        simp only [h1, h2, ↓reduceDIte] at hi
        rw [colorTuple_apply]
        split_ifs at hi ⊢ with hb
        · rw [realize_isOneFOM] at hi
          exact Fin.ext (by dsimp only [Sum.elim_inr] at hi; simp only [hi]; omega)
        · rw [FOMFormula.realize_isZero] at hi
          exact Fin.ext (by dsimp only [Sum.elim_inr] at hi; simp [hi])
      · rw [P.selPad_apply_ge hn u₁ j h2]
        simp only [h1, h2, ↓reduceDIte, FOMFormula.realize_isZero, Sum.elim_inr] at hi
        exact Fin.ext hi
  · intro heq i; subst heq
    by_cases h1 : i.val < P.H
    · simp only [h1, ↓reduceDIte, FOMFormula.realize_eq, Sum.elim_inr, Sum.elim_inl]
      exact P.selPad_apply_lt_H hn u₁ j h1
    · by_cases h2 : i.val < P.H + P.C_op
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs with hb
        · rw [realize_isOneFOM]
          simp only [Sum.elim_inr, P.selPad_apply_mid hn u₁ j h1 h2, colorTuple_apply, hb,
            ↓reduceIte]
          omega
        · rw [FOMFormula.realize_isZero]
          simp [P.selPad_apply_mid hn u₁ j h1 h2, colorTuple_apply, hb]
      · simp only [h1, h2, ↓reduceDIte, FOMFormula.realize_isZero, Sum.elim_inr]
        simp [P.selPad_apply_ge hn u₁ j h2]

private noncomputable def isChildPadAuxFOM (K C_d H dim : ℕ) (hHdim : H ≤ dim) (d : Fin K) :
    FOMFormula emptyLanguage (Fin dim ⊕ Fin dim) :=
  let u1H : Fin H → Fin dim ⊕ Fin dim := fun i => .inl ⟨i.val, lt_of_lt_of_le i.isLt hHdim⟩
  let u2H : Fin H → Fin dim ⊕ Fin dim := fun i => .inr ⟨i.val, lt_of_lt_of_le i.isLt hHdim⟩
  FOMFormula.and
    (isShortAddrFOM K C_d H u1H)
    (FOMFormula.and
      (FOMFormula.exs H (FOMFormula.exs H (FOMFormula.and
        (isValidTupleAddrWithHighL K H (fun i => .inl (.inl (u1H i)))
          (fun i => .inl (.inr i)))
        (FOMFormula.and
          (isValidTupleAddrWithHighL K H (fun i => .inl (.inl (u2H i))) Sum.inr)
          (tupleAddrIsChildL K H d (fun i => .inl (.inl (u1H i))) (fun i => .inl (.inr i))
            (fun i => .inl (.inl (u2H i))) Sum.inr)))))
      (FOMFormula.iAnd fun i : Fin dim =>
        if H ≤ i.val then FOMFormula.isZero (.inr i) else .top))

private theorem isFO_ite {L : FirstOrder.Language} {α : Type*} {p : Prop} [Decidable p]
    {φ ψ : FOMFormula L α} (h1 : FOMFormula.IsFO φ) (h2 : FOMFormula.IsFO ψ) :
    FOMFormula.IsFO (if p then φ else ψ) := by
  split_ifs <;> assumption

private theorem isFO_dite {L : FirstOrder.Language} {α : Type*} {p : Prop} [Decidable p]
    {φ : p → FOMFormula L α} {ψ : ¬p → FOMFormula L α}
    (h1 : ∀ h, FOMFormula.IsFO (φ h)) (h2 : ∀ h, FOMFormula.IsFO (ψ h)) :
    FOMFormula.IsFO (if h : p then φ h else ψ h) := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

private theorem isFO_isChildPadAuxFOM (K C_d H dim : ℕ) (hHdim : H ≤ dim) (d : Fin K) :
    FOMFormula.IsFO (isChildPadAuxFOM K C_d H dim hHdim d) :=
  ⟨isFO_isShortAddrFOM K C_d H _,
    ⟨FOMFormula.isFO_exs H _ (FOMFormula.isFO_exs H _
      ⟨isFO_isValidTupleAddrWithHighL K H _ _,
        ⟨isFO_isValidTupleAddrWithHighL K H _ _,
          isFO_tupleAddrIsChildL K H d _ _ _ _⟩⟩),
      FOMFormula.isFO_iAnd _ fun _ =>
        isFO_ite (FOMFormula.isFO_isZero _) FOMFormula.isFO_top⟩⟩

private theorem realize_isChildPadAuxFOM {n : ℕ} (hn : 0 < n) (K C_d H dim : ℕ) (hH : 0 < H)
    (hHdim : H ≤ dim)
    (hlen_bd : 2 ≤ n → (C_d * bitWidth n + C_d + 1) * bitWidth K + 1 < n ^ H)
    (d : Fin K) (u₁ u₂ : Fin dim → Fin n) :
    (isChildPadAuxFOM K C_d H dim hHdim d).Realize (Sum.elim u₁ u₂) ↔
      (2 ≤ n ∧ ∃ ρ : List (Fin K),
        addrCode K ρ = lexRank (fun i : Fin H => u₁ ⟨i.val, lt_of_lt_of_le i.isLt hHdim⟩) ∧
        ρ.length < C_d * bitWidth n + C_d + 1 ∧
        addrCode K (ρ ++ [d]) =
          lexRank (fun i : Fin H => u₂ ⟨i.val, lt_of_lt_of_le i.isLt hHdim⟩)) ∧
      (∀ i : Fin dim, H ≤ i.val → (u₂ i).val = 0) := by
  let u1H : Fin H → Fin dim ⊕ Fin dim := fun i => .inl ⟨i.val, lt_of_lt_of_le i.isLt hHdim⟩
  let u2H : Fin H → Fin dim ⊕ Fin dim := fun i => .inr ⟨i.val, lt_of_lt_of_le i.isLt hHdim⟩
  let α := ((Fin dim ⊕ Fin dim) ⊕ Fin H) ⊕ Fin H
  let x1 : Fin H → α := fun i => .inl (.inl (u1H i))
  let xh1 : Fin H → α := fun i => .inl (.inr i)
  let x2 : Fin H → α := fun i => .inl (.inl (u2H i))
  let xh2 : Fin H → α := Sum.inr
  simp only [isChildPadAuxFOM, FOMFormula.realize_and, FOMFormula.realize_exs,
    realize_isShortAddrFOM hn K C_d H hH hlen_bd,
    realize_isValidTupleAddrWithHighL hn, FOMFormula.realize_iAnd, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hn2, ρ0, hc0, hlt0⟩, ⟨h1, h2, ⟨ρ₁, hc1, hh1⟩, ⟨ρ₂, hc2, hh2⟩, hch⟩, hpad⟩
    let env : α → Fin n := Sum.elim (Sum.elim (Sum.elim u₁ u₂) h1) h2
    have hc1' : addrCode K ρ₁ = lexRank (fun i => env (x1 i)) := hc1
    have hh1' : lexRank (fun i => env (xh1 i)) = ρ₁.length * bitWidth K := hh1
    have hc2' : addrCode K ρ₂ = lexRank (fun i => env (x2 i)) := hc2
    have hh2' : lexRank (fun i => env (xh2 i)) = ρ₂.length * bitWidth K := hh2
    have hρ₂ : ρ₂ = ρ₁ ++ [d] :=
      (realize_tupleAddrIsChildL (α := α) hn K H d x1 xh1 x2 xh2 env
        hc1' hh1' hc2' hh2').mp hch
    have hρ₁ : ρ₁ = ρ0 := addrCode_injective K (hc1.trans hc0.symm)
    refine ⟨⟨hn2, ρ0, hc0, hlt0, by rw [← hρ₁, ← hρ₂]; exact hc2⟩, fun i hi => ?_⟩
    have hpi := hpad i
    simp only [hi, ↓reduceIte, FOMFormula.realize_isZero, Sum.elim_inr] at hpi
    exact hpi
  · rintro ⟨⟨hn2, ρ, hc1, hlt, hc2⟩, hpad⟩
    have hh1_lt : ρ.length * bitWidth K < n ^ H := by
      have := Nat.mul_le_mul_right (bitWidth K) (Nat.le_of_lt hlt)
      have := hlen_bd hn2; omega
    have hh2_lt : (ρ ++ [d]).length * bitWidth K < n ^ H := by
      have h1 : (ρ ++ [d]).length ≤ C_d * bitWidth n + C_d + 1 := by simp; omega
      have := Nat.mul_le_mul_right (bitWidth K) h1
      have := hlen_bd hn2; omega
    let h1T : Fin H → Fin n := lexEquiv.symm ⟨ρ.length * bitWidth K, hh1_lt⟩
    let h2T : Fin H → Fin n := lexEquiv.symm ⟨(ρ ++ [d]).length * bitWidth K, hh2_lt⟩
    have hh1T : lexRank h1T = ρ.length * bitWidth K :=
      congrArg Fin.val (lexEquiv.apply_symm_apply _)
    have hh2T : lexRank h2T = (ρ ++ [d]).length * bitWidth K :=
      congrArg Fin.val (lexEquiv.apply_symm_apply _)
    refine ⟨⟨hn2, ρ, hc1, hlt⟩, ⟨h1T, h2T, ⟨ρ, hc1, hh1T⟩, ⟨ρ ++ [d], hc2, hh2T⟩, ?_⟩, fun i => ?_⟩
    · let env : α → Fin n := Sum.elim (Sum.elim (Sum.elim u₁ u₂) h1T) h2T
      have hc1' : addrCode K ρ = lexRank (fun i => env (x1 i)) := hc1
      have hh1' : lexRank (fun i => env (xh1 i)) = ρ.length * bitWidth K := hh1T
      have hc2' : addrCode K (ρ ++ [d]) = lexRank (fun i => env (x2 i)) := hc2
      have hh2' : lexRank (fun i => env (xh2 i)) = (ρ ++ [d]).length * bitWidth K := hh2T
      exact (realize_tupleAddrIsChildL (α := α) hn K H d x1 xh1 x2 xh2 env
        hc1' hh1' hc2' hh2').mpr rfl
    · by_cases hi : H ≤ i.val
      · simp only [hi, ↓reduceIte, FOMFormula.realize_isZero, Sum.elim_inr]
        exact hpad i hi
      · simp only [hi, ↓reduceIte, FOMFormula.realize_top]

private noncomputable def isChildPadFOM (d : Fin P.K) :
    FOMFormula emptyLanguage (Fin P.dim ⊕ Fin P.dim) :=
  isChildPadAuxFOM P.K P.C_d P.H P.dim P.hHdim d

private theorem isFO_isChildPadFOM (d : Fin P.K) : FOMFormula.IsFO (P.isChildPadFOM d) :=
  isFO_isChildPadAuxFOM P.K P.C_d P.H P.dim P.hHdim d

private theorem realize_isChildPadFOM {n : ℕ} (hn : 0 < n) (d : Fin P.K)
    (u₁ u₂ : Fin P.dim → Fin n) :
    (P.isChildPadFOM d).Realize (Sum.elim u₁ u₂) ↔
      ∃ hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
        addrCode P.K ρ = lexRank (P.firstH u₁) ∧ ρ.length < P.D_max n,
      u₂ = P.childPad hn u₁ d hex := by
  rw [isChildPadFOM, realize_isChildPadAuxFOM hn P.K P.C_d P.H P.dim P.hH_pos P.hHdim
    (fun hn2 => P.hlen_bd hn2) d u₁ u₂]
  constructor
  · rintro ⟨⟨hn2, ρ, hc1, hlt, hc2⟩, hpad⟩
    have hex : 2 ≤ n ∧ ∃ ρ' : List (Fin P.K),
        addrCode P.K ρ' = lexRank (P.firstH u₁) ∧ ρ'.length < P.D_max n :=
      ⟨hn2, ρ, hc1, hlt⟩
    refine ⟨hex, ?_⟩
    have hρ_eq : ρ = Classical.choose hex.2 :=
      addrCode_injective P.K (hc1.trans (Classical.choose_spec hex.2).1.symm)
    have hf2 : P.firstH u₂ =
        lexEquiv.symm ⟨addrCode P.K (Classical.choose hex.2 ++ [d]), P.childAddr_lt d hex⟩ :=
      lexEquiv.injective (Fin.ext (by
        have hlex : (lexEquiv (P.firstH u₂)).val = lexRank (P.firstH u₂) := rfl
        rw [hlex, lexEquiv.apply_symm_apply]
        exact hc2.symm.trans (by rw [hρ_eq])))
    funext i
    by_cases hi : i.val < P.H
    · have h1' := congrFun hf2 ⟨i.val, hi⟩
      simp only [childPad, padTuple_apply, hi, ↓reduceDIte]
      exact h1'
    · simp only [childPad, padTuple_apply, hi, ↓reduceDIte]
      exact Fin.ext (hpad i (by omega))
  · rintro ⟨hex, rfl⟩
    set ρ := Classical.choose hex.2
    have hρ : addrCode P.K ρ = lexRank (P.firstH u₁) ∧ ρ.length < P.D_max n :=
      Classical.choose_spec hex.2
    have hch_rk : lexRank (P.firstH (P.childPad hn u₁ d hex)) = addrCode P.K (ρ ++ [d]) :=
      P.firstH_childPad hn u₁ d hex
    refine ⟨⟨hex.1, ρ, hρ.1, hρ.2, hch_rk.symm⟩, fun i hi => ?_⟩
    have hnot : ¬ i.val < P.H := by omega
    simp only [childPad, padTuple_apply, hnot, ↓reduceDIte]

/-! ### Assembling the `UniformAlgNC1Family` -/

private noncomputable def childFormulaOf
    (tg₁ tg₂ : Fin (Fintype.card (MainTag P.bFam.tags P.M_op)))
    (p : Fin (max 3 (tslpSignature σ).maxRank)) :
    FOMFormula emptyLanguage (Fin P.dim ⊕ Fin P.dim) :=
  match P.eTag.symm tg₁ with
  | .boolGate t₁ => match P.eTag.symm tg₂ with
      | .boolGate t₂ =>
          if hp : p.val < 2 then P.bFam.childFormula t₁ t₂ ⟨p.val, hp⟩
          else P.bFam.childFormula t₁ t₂ 0
      | _ => .bot
  | .defTerm | .defCtx => if tg₂ = P.eTag .defTerm then P.zFOM.relabel Sum.inr else .bot
  | .opGate k =>
      let op := P.eOp.symm k
      if hp : p.val < (tslpSignature σ).arity op then
        let s := (tslpSignature σ).argSort op ⟨p.val, hp⟩
        let dK : Fin P.K := ⟨p.val, lt_of_lt_of_le hp
          (((tslpSignature σ).arity_le_maxRank op).trans (Nat.le_max_right 1 _))⟩
        let muxTgt := match s with
          | .term => P.eTag (.muxTerm (Fin.last P.M_op))
          | .ctx => P.eTag (.muxCtx (Fin.last P.M_op))
        let defTgt := match s with
          | .term => P.eTag .defTerm
          | .ctx => P.eTag .defCtx
        if tg₂ = muxTgt then P.isChildPadFOM dK
        else if tg₂ = defTgt then
          FOMFormula.and
            (FOMFormula.not (isShortAddrFOM P.K P.C_d P.H
              (fun i => .inl ⟨i.val, lt_of_lt_of_le i.isLt P.hHdim⟩)))
            (P.zFOM.relabel Sum.inr)
        else .bot
      else if tg₂ = P.eTag .defTerm then P.zFOM.relabel Sum.inr else .bot
  | .muxTerm k =>
      if hk : k.val = 0 then
        if p.val = 0 then
          if tg₂ = P.eTag (.boolGate P.bFam.outTag) then P.zFOM.relabel Sum.inr else .bot
        else if tg₂ = P.eTag .defTerm then P.zFOM.relabel Sum.inr else .bot
      else
        let j : Fin P.M_op := ⟨k.val - 1, by have := k.isLt; omega⟩
        let prev : Fin (P.M_op + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
        if (tslpSignature σ).outSort (P.eOp.symm j) = .term then
          if p.val = 0 then
            if tg₂ = P.eTag (.boolGate P.bFam.outTag) then
              FOMFormula.or
                (FOMFormula.and FOMFormula.isSingleton (P.zFOM.relabel Sum.inr))
                (FOMFormula.and (FOMFormula.not FOMFormula.isSingleton) (P.isSelPadFOM j))
            else .bot
          else if p.val = 1 then
            if tg₂ = P.eTag (.muxTerm prev) then P.u1EqU2FOM else .bot
          else if tg₂ = P.eTag (.opGate j) then P.u1EqU2FOM else .bot
        else
          if p.val = 0 then
            if tg₂ = P.eTag (.boolGate P.bFam.outTag) then P.zFOM.relabel Sum.inr else .bot
          else if tg₂ = P.eTag (.muxTerm prev) then P.u1EqU2FOM else .bot
  | .muxCtx k =>
      if hk : k.val = 0 then
        if p.val = 0 then
          if tg₂ = P.eTag (.boolGate P.bFam.outTag) then P.zFOM.relabel Sum.inr else .bot
        else if tg₂ = P.eTag .defCtx then P.zFOM.relabel Sum.inr else .bot
      else
        let j : Fin P.M_op := ⟨k.val - 1, by have := k.isLt; omega⟩
        let prev : Fin (P.M_op + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
        if (tslpSignature σ).outSort (P.eOp.symm j) = .ctx then
          if p.val = 0 then
            if tg₂ = P.eTag (.boolGate P.bFam.outTag) then
              FOMFormula.or
                (FOMFormula.and FOMFormula.isSingleton (P.zFOM.relabel Sum.inr))
                (FOMFormula.and (FOMFormula.not FOMFormula.isSingleton) (P.isSelPadFOM j))
            else .bot
          else if p.val = 1 then
            if tg₂ = P.eTag (.muxCtx prev) then P.u1EqU2FOM else .bot
          else if tg₂ = P.eTag (.opGate j) then P.u1EqU2FOM else .bot
        else
          if p.val = 0 then
            if tg₂ = P.eTag (.boolGate P.bFam.outTag) then P.zFOM.relabel Sum.inr else .bot
          else if tg₂ = P.eTag (.muxCtx prev) then P.u1EqU2FOM else .bot

private theorem childFormulaOf_isFO
    (tg₁ tg₂ : Fin (Fintype.card (MainTag P.bFam.tags P.M_op)))
    (p : Fin (max 3 (tslpSignature σ).maxRank)) :
    FOMFormula.IsFO (P.childFormulaOf tg₁ tg₂ p) := by
  dsimp only [childFormulaOf]
  cases P.eTag.symm tg₁ with
  | boolGate t₁ =>
      cases P.eTag.symm tg₂ with
      | boolGate t₂ =>
          exact isFO_dite (fun _ => P.bFam.child_isFO _ _ _) (fun _ => P.bFam.child_isFO _ _ _)
      | _ => exact FOMFormula.isFO_bot
  | defTerm | defCtx =>
      exact isFO_ite (FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM P.dim)) FOMFormula.isFO_bot
  | opGate k =>
      exact isFO_dite
        (fun _ => isFO_ite (P.isFO_isChildPadFOM _)
          (isFO_ite ⟨isFO_isShortAddrFOM P.K P.C_d P.H _,
              FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM P.dim)⟩
            FOMFormula.isFO_bot))
        (fun _ => isFO_ite (FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM P.dim))
          FOMFormula.isFO_bot)
  | muxTerm k | muxCtx k =>
      exact isFO_dite
        (fun _ => isFO_ite
          (isFO_ite (FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM P.dim)) FOMFormula.isFO_bot)
          (isFO_ite (FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM P.dim)) FOMFormula.isFO_bot))
        (fun _ => isFO_ite
          (isFO_ite
            (isFO_ite ⟨⟨FOMFormula.isFO_isSingleton,
                  FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM P.dim)⟩,
                ⟨FOMFormula.isFO_isSingleton, P.isFO_isSelPadFOM _⟩⟩
              FOMFormula.isFO_bot)
            (isFO_ite (isFO_ite (isFO_tupleEqL P.dim _ _) FOMFormula.isFO_bot)
              (isFO_ite (isFO_tupleEqL P.dim _ _) FOMFormula.isFO_bot)))
          (isFO_ite
            (isFO_ite (FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM P.dim)) FOMFormula.isFO_bot)
            (isFO_ite (isFO_tupleEqL P.dim _ _) FOMFormula.isFO_bot)))

private theorem childFormulaOf_spec (n : ℕ) (hn : 0 < n)
    (tg₁ tg₂ : Fin (Fintype.card (MainTag P.bFam.tags P.M_op)))
    (p : Fin (max 3 (tslpSignature σ).maxRank)) (u₁ u₂ : Fin P.dim → Fin n) :
    (P.mkCirc n hn).child (tg₁, u₁) p = (tg₂, u₂) ↔
      (P.childFormulaOf tg₁ tg₂ p).Realize (Sum.elim u₁ u₂) := by
  dsimp only [mkCirc, childFormulaOf]
  cases h1 : P.eTag.symm tg₁ with
  | boolGate t₁ =>
      cases h2 : P.eTag.symm tg₂ with
      | boolGate t₂ =>
          have htg2 : tg₂ = P.eTag (.boolGate t₂) := by rw [← h2, Equiv.apply_symm_apply]
          simp only [BoolNC1Circuit.toAlgCircuit_child, htg2, Prod.mk.injEq,
            EmbeddingLike.apply_eq_iff_eq, MainTag.boolGate.injEq]
          by_cases hp : p.val < 2
          · simp only [hp, ↓reduceDIte]
            rw [← P.bFam.child_spec n hn t₁ t₂ ⟨p.val, hp⟩ u₁ u₂, Prod.mk.injEq]
          · simp only [hp, ↓reduceDIte]
            rw [← P.bFam.child_spec n hn t₁ t₂ 0 u₁ u₂, Prod.mk.injEq]
      | defTerm => rw [← Equiv.apply_symm_apply P.eTag tg₂, h2]; simp
      | defCtx => rw [← Equiv.apply_symm_apply P.eTag tg₂, h2]; simp
      | opGate _ => rw [← Equiv.apply_symm_apply P.eTag tg₂, h2]; simp
      | muxTerm _ => rw [← Equiv.apply_symm_apply P.eTag tg₂, h2]; simp
      | muxCtx _ => rw [← Equiv.apply_symm_apply P.eTag tg₂, h2]; simp
  | defTerm | defCtx =>
      by_cases htg : tg₂ = P.eTag .defTerm
      · subst htg
        simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
        exact ((P.realize_zFOM hn u₂).trans eq_comm).symm
      · simp [htg, Ne.symm htg]
  | opGate k =>
      by_cases hp : p.val < (tslpSignature σ).arity (P.eOp.symm k)
      · simp only [hp, ↓reduceDIte]
        cases hs : (tslpSignature σ).argSort (P.eOp.symm k) ⟨p.val, hp⟩ with
        | term =>
            have hne : P.eTag (.muxTerm (Fin.last P.M_op)) ≠ P.eTag .defTerm := by
              intro heq; have := P.eTag.injective heq; cases this
            by_cases htg1 : tg₂ = P.eTag (.muxTerm (Fin.last P.M_op))
            · subst htg1
              simp only [↓reduceIte, P.realize_isChildPadFOM hn]
              by_cases hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
                  addrCode P.K ρ = lexRank (P.firstH u₁) ∧ ρ.length < P.D_max n
              · rw [dite_eq_left hex]
                exact ⟨fun h => ⟨hex, (congrArg Prod.snd h).symm⟩,
                  fun ⟨_, hu⟩ => Prod.ext rfl hu.symm⟩
              · rw [dite_eq_right hex]
                exact ⟨fun h => absurd (congrArg Prod.fst h) hne.symm, fun ⟨h, _⟩ => absurd h hex⟩
            · by_cases htg2 : tg₂ = P.eTag .defTerm
              · subst htg2
                simp only [htg1, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_not,
                  realize_isShortAddrFOM hn P.K P.C_d P.H P.hH_pos (fun hn2 => P.hlen_bd hn2),
                  FOMFormula.realize_relabel, Sum.elim_inl, P.realize_zFOM hn]
                by_cases hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
                    addrCode P.K ρ = lexRank (P.firstH u₁) ∧ ρ.length < P.D_max n
                · rw [dite_eq_left hex]
                  exact ⟨fun h => absurd (congrArg Prod.fst h) hne, fun h => absurd hex h.1⟩
                · rw [dite_eq_right hex]
                  exact ⟨fun h => ⟨hex, (congrArg Prod.snd h).symm⟩,
                    fun h => Prod.ext rfl h.2.symm⟩
              · by_cases hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
                    addrCode P.K ρ = lexRank (P.firstH u₁) ∧ ρ.length < P.D_max n
                · rw [dite_eq_left hex]; simp [htg1, htg2, Ne.symm htg1]
                · rw [dite_eq_right hex]; simp [htg1, htg2, Ne.symm htg2]
        | ctx =>
            have hne : P.eTag (.muxCtx (Fin.last P.M_op)) ≠ P.eTag .defCtx := by
              intro heq; have := P.eTag.injective heq; cases this
            by_cases htg1 : tg₂ = P.eTag (.muxCtx (Fin.last P.M_op))
            · subst htg1
              simp only [↓reduceIte, P.realize_isChildPadFOM hn]
              by_cases hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
                  addrCode P.K ρ = lexRank (P.firstH u₁) ∧ ρ.length < P.D_max n
              · rw [dite_eq_left hex]
                exact ⟨fun h => ⟨hex, (congrArg Prod.snd h).symm⟩,
                  fun ⟨_, hu⟩ => Prod.ext rfl hu.symm⟩
              · rw [dite_eq_right hex]
                exact ⟨fun h => absurd (congrArg Prod.fst h) hne.symm, fun ⟨h, _⟩ => absurd h hex⟩
            · by_cases htg2 : tg₂ = P.eTag .defCtx
              · subst htg2
                simp only [htg1, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_not,
                  realize_isShortAddrFOM hn P.K P.C_d P.H P.hH_pos (fun hn2 => P.hlen_bd hn2),
                  FOMFormula.realize_relabel, Sum.elim_inl, P.realize_zFOM hn]
                by_cases hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
                    addrCode P.K ρ = lexRank (P.firstH u₁) ∧ ρ.length < P.D_max n
                · rw [dite_eq_left hex]
                  exact ⟨fun h => absurd (congrArg Prod.fst h) hne, fun h => absurd hex h.1⟩
                · rw [dite_eq_right hex]
                  exact ⟨fun h => ⟨hex, (congrArg Prod.snd h).symm⟩,
                    fun h => Prod.ext rfl h.2.symm⟩
              · by_cases hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
                    addrCode P.K ρ = lexRank (P.firstH u₁) ∧ ρ.length < P.D_max n
                · rw [dite_eq_left hex]; simp [htg1, htg2, Ne.symm htg1]
                · rw [dite_eq_right hex]; simp [htg1, htg2, Ne.symm htg2]
      · simp only [hp, ↓reduceDIte]
        by_cases htg : tg₂ = P.eTag .defTerm
        · subst htg
          simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
          exact ((P.realize_zFOM hn u₂).trans eq_comm).symm
        · simp [htg, Ne.symm htg]
  | muxTerm k =>
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte]
        by_cases hp0 : p.val = 0
        · simp only [hp0, ↓reduceIte]
          by_cases htg : tg₂ = P.eTag (.boolGate P.bFam.outTag)
          · subst htg
            simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
            exact ((P.realize_zFOM hn u₂).trans eq_comm).symm
          · simp [htg, Ne.symm htg]
        · simp only [hp0, ↓reduceIte]
          by_cases htg : tg₂ = P.eTag .defTerm
          · subst htg
            simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
            exact ((P.realize_zFOM hn u₂).trans eq_comm).symm
          · simp [htg, Ne.symm htg]
      · simp only [hk, ↓reduceDIte]
        by_cases hst : (tslpSignature σ).outSort
            (P.eOp.symm ⟨k.val - 1, by have := k.isLt; omega⟩) = .term
        · simp only [hst, ↓reduceIte]
          by_cases hp0 : p.val = 0
          · simp only [hp0, ↓reduceIte]
            by_cases htg : tg₂ = P.eTag (.boolGate P.bFam.outTag)
            · subst htg
              have hcomp : (Sum.elim u₁ u₂ ∘ Sum.inr) = u₂ := rfl
              by_cases hn1 : n = 1
              · simp only [hn1, ↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_or,
                  FOMFormula.realize_and, FOMFormula.realize_not,
                  FOMFormula.realize_isSingleton hn, FOMFormula.realize_relabel, hcomp,
                  not_true_eq_false, false_and, or_false]
                exact ((P.realize_zFOM hn u₂).trans eq_comm).symm
              · have hn2 : 2 ≤ n := by omega
                simp only [hn1, ↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_or,
                  FOMFormula.realize_and, FOMFormula.realize_not,
                  FOMFormula.realize_isSingleton hn, FOMFormula.realize_relabel, hcomp,
                  not_false_eq_true, false_and, false_or]
                exact ((P.realize_isSelPadFOM hn2 _ u₁ u₂).trans eq_comm).symm
            · by_cases hn1 : n = 1 <;> simp [hn1, htg, Ne.symm htg]
          · by_cases hp1 : p.val = 1
            · simp only [hp0, ↓reduceIte]
              simp only [hp1, ↓reduceIte]
              by_cases htg : tg₂ = P.eTag (.muxTerm ⟨k.val - 1, by have := k.isLt; omega⟩)
              · subst htg
                simp only [↓reduceIte, Prod.mk.injEq, true_and, P.realize_u1EqU2FOM]
              · simp [htg, Ne.symm htg]
            · simp only [hp0, ↓reduceIte]
              simp only [hp1, ↓reduceIte]
              by_cases htg : tg₂ = P.eTag (.opGate ⟨k.val - 1, by have := k.isLt; omega⟩)
              · subst htg
                simp only [↓reduceIte, Prod.mk.injEq, true_and, P.realize_u1EqU2FOM]
              · simp [htg, Ne.symm htg]
        · simp only [hst, ↓reduceIte]
          by_cases hp0 : p.val = 0
          · simp only [hp0, ↓reduceIte]
            by_cases htg : tg₂ = P.eTag (.boolGate P.bFam.outTag)
            · subst htg
              simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
              exact ((P.realize_zFOM hn u₂).trans eq_comm).symm
            · simp [htg, Ne.symm htg]
          · simp only [hp0, ↓reduceIte]
            by_cases htg : tg₂ = P.eTag (.muxTerm ⟨k.val - 1, by have := k.isLt; omega⟩)
            · subst htg
              simp only [↓reduceIte, Prod.mk.injEq, true_and, P.realize_u1EqU2FOM]
            · simp [htg, Ne.symm htg]
  | muxCtx k =>
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte]
        by_cases hp0 : p.val = 0
        · simp only [hp0, ↓reduceIte]
          by_cases htg : tg₂ = P.eTag (.boolGate P.bFam.outTag)
          · subst htg
            simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
            exact ((P.realize_zFOM hn u₂).trans eq_comm).symm
          · simp [htg, Ne.symm htg]
        · simp only [hp0, ↓reduceIte]
          by_cases htg : tg₂ = P.eTag .defCtx
          · subst htg
            simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
            exact ((P.realize_zFOM hn u₂).trans eq_comm).symm
          · simp [htg, Ne.symm htg]
      · simp only [hk, ↓reduceDIte]
        by_cases hsc : (tslpSignature σ).outSort
            (P.eOp.symm ⟨k.val - 1, by have := k.isLt; omega⟩) = .ctx
        · simp only [hsc, ↓reduceIte]
          by_cases hp0 : p.val = 0
          · simp only [hp0, ↓reduceIte]
            by_cases htg : tg₂ = P.eTag (.boolGate P.bFam.outTag)
            · subst htg
              have hcomp : (Sum.elim u₁ u₂ ∘ Sum.inr) = u₂ := rfl
              by_cases hn1 : n = 1
              · simp only [hn1, ↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_or,
                  FOMFormula.realize_and, FOMFormula.realize_not,
                  FOMFormula.realize_isSingleton hn, FOMFormula.realize_relabel, hcomp,
                  not_true_eq_false, false_and, or_false]
                exact ((P.realize_zFOM hn u₂).trans eq_comm).symm
              · have hn2 : 2 ≤ n := by omega
                simp only [hn1, ↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_or,
                  FOMFormula.realize_and, FOMFormula.realize_not,
                  FOMFormula.realize_isSingleton hn, FOMFormula.realize_relabel, hcomp,
                  not_false_eq_true, false_and, false_or]
                exact ((P.realize_isSelPadFOM hn2 _ u₁ u₂).trans eq_comm).symm
            · by_cases hn1 : n = 1 <;> simp [hn1, htg, Ne.symm htg]
          · by_cases hp1 : p.val = 1
            · simp only [hp0, ↓reduceIte]
              simp only [hp1, ↓reduceIte]
              by_cases htg : tg₂ = P.eTag (.muxCtx ⟨k.val - 1, by have := k.isLt; omega⟩)
              · subst htg
                simp only [↓reduceIte, Prod.mk.injEq, true_and, P.realize_u1EqU2FOM]
              · simp [htg, Ne.symm htg]
            · simp only [hp0, ↓reduceIte]
              simp only [hp1, ↓reduceIte]
              by_cases htg : tg₂ = P.eTag (.opGate ⟨k.val - 1, by have := k.isLt; omega⟩)
              · subst htg
                simp only [↓reduceIte, Prod.mk.injEq, true_and, P.realize_u1EqU2FOM]
              · simp [htg, Ne.symm htg]
        · simp only [hsc, ↓reduceIte]
          by_cases hp0 : p.val = 0
          · simp only [hp0, ↓reduceIte]
            by_cases htg : tg₂ = P.eTag (.boolGate P.bFam.outTag)
            · subst htg
              simp only [↓reduceIte, Prod.mk.injEq, true_and, FOMFormula.realize_relabel]
              exact ((P.realize_zFOM hn u₂).trans eq_comm).symm
            · simp [htg, Ne.symm htg]
          · simp only [hp0, ↓reduceIte]
            by_cases htg : tg₂ = P.eTag (.muxCtx ⟨k.val - 1, by have := k.isLt; omega⟩)
            · subst htg
              simp only [↓reduceIte, Prod.mk.injEq, true_and, P.realize_u1EqU2FOM]
            · simp [htg, Ne.symm htg]

/-- The assembled DLOGTIME-uniform `ℱ(𝒜)-NC¹` circuit family for `P`. -/
noncomputable def toFamily : UniformAlgNC1Family (tslpSignature σ) (some .term) where
  tags := Fintype.card (MainTag P.bFam.tags P.M_op)
  dim := P.dim
  depthSlope := P.bFam.depthSlope + P.C_d * P.stride
  depthConst := P.bFam.depthConst + (2 * P.C_d + 1) * P.stride + P.M_op + 3
  circuit := P.mkCirc
  depth_le n hn := by
    dsimp only [mkCirc]
    have hB := P.bFam.depth_le n hn
    have hbw := bitWidth_le_log_add_one n
    have hdm : P.D_max n ≤ P.C_d * Nat.log 2 n + (2 * P.C_d + 1) := by
      dsimp only [D_max]
      have := Nat.mul_le_mul_left P.C_d hbw
      rw [Nat.mul_add, mul_one] at this; omega
    have hmul : P.D_max n * P.stride ≤
        (P.C_d * P.stride) * Nat.log 2 n + (2 * P.C_d + 1) * P.stride :=
      calc P.D_max n * P.stride
          ≤ (P.C_d * Nat.log 2 n + (2 * P.C_d + 1)) * P.stride := Nat.mul_le_mul_right _ hdm
        _ = P.C_d * Nat.log 2 n * P.stride + (2 * P.C_d + 1) * P.stride := Nat.add_mul _ _ _
        _ = (P.C_d * P.stride) * Nat.log 2 n + (2 * P.C_d + 1) * P.stride := by
              rw [Nat.mul_right_comm]
    have hslope : (P.bFam.depthSlope + P.C_d * P.stride) * Nat.log 2 n =
        P.bFam.depthSlope * Nat.log 2 n + (P.C_d * P.stride) * Nat.log 2 n :=
      Nat.add_mul _ _ _
    rw [hslope]
    omega
  outGate _ hn := (P.eTag (.muxTerm (Fin.last P.M_op)), P.zTup hn)
  out_sort _ _ := by simp [mkCirc]
  sortFormula tg s := match P.eTag.symm tg with
    | .boolGate _ => if s = none then .top else .bot
    | .defTerm => if s = some .term then .top else .bot
    | .defCtx => if s = some .ctx then .top else .bot
    | .opGate k => if s = some ((tslpSignature σ).outSort (P.eOp.symm k)) then .top else .bot
    | .muxTerm _ => if s = some .term then .top else .bot
    | .muxCtx _ => if s = some .ctx then .top else .bot
  sort_isFO tg s := by
    cases P.eTag.symm tg <;> dsimp only <;> split_ifs <;>
      first | exact FOMFormula.isFO_top | exact FOMFormula.isFO_bot
  sort_spec n hn tg s u := by
    dsimp only [mkCirc]
    cases P.eTag.symm tg with
    | boolGate _ => cases s <;> simp
    | defTerm | muxTerm _ => rcases s with _ | (_ | _) <;> simp
    | defCtx | muxCtx _ => rcases s with _ | (_ | _) <;> simp
    | opGate k =>
        by_cases h : s = some ((tslpSignature σ).outSort (P.eOp.symm k))
        · subst h; simp
        · simp [h, Ne.symm h]
  inputFormula tg := match P.eTag.symm tg with
    | .boolGate t => FOMFormula.and ((P.bFam.kindFormula t .input).relabel Sum.inl)
        (P.bFam.inputFormula t)
    | _ => .bot
  input_isFO tg := by
    cases P.eTag.symm tg with
    | boolGate t => exact ⟨FOMFormula.isFO_relabel _ _ (P.bFam.kind_isFO t .input),
        P.bFam.input_isFO t⟩
    | _ => exact FOMFormula.isFO_bot
  input_spec n hn tg u i := by
    dsimp only [mkCirc]
    cases P.eTag.symm tg with
    | boolGate t =>
        simp only [BoolNC1Circuit.toAlgCircuit_gateLabel, FOMFormula.realize_and,
          FOMFormula.realize_relabel]
        have hcomp : ((Sum.elim u fun _ : Fin 1 => i) ∘ Sum.inl) = u := by funext j; rfl
        rw [hcomp, ← P.bFam.kind_spec n hn t .input u]
        cases hk : (P.bFam.circuit n hn).kind (t, u) with
        | input => simp only [Sum.inl.injEq, true_and]
                   exact P.bFam.input_spec n hn t u i hk
        | const _ | not | and | or => simp
    | defTerm | defCtx | opGate _ | muxTerm _ | muxCtx _ => simp
  opFormula tg op := match P.eTag.symm tg with
    | .boolGate t => match op with
        | .bConst b => P.bFam.kindFormula t (.const b)
        | .bNot => P.bFam.kindFormula t .not
        | .bAnd => P.bFam.kindFormula t .and
        | .bOr => P.bFam.kindFormula t .or
        | _ => .bot
    | .defTerm => if op = .algOp (.termOp P.f₀) then .top else .bot
    | .defCtx => if op = .algOp (.ctxOp P.f₁ ⟨0, P.hf1⟩) then .top else .bot
    | .opGate k => if op = .algOp (P.eOp.symm k) then .top else .bot
    | .muxTerm _ => if op = .mux .term then .top else .bot
    | .muxCtx _ => if op = .mux .ctx then .top else .bot
  op_isFO tg op := by
    cases P.eTag.symm tg with
    | boolGate t =>
        cases op with
        | bConst b => exact P.bFam.kind_isFO t (.const b)
        | bNot => exact P.bFam.kind_isFO t .not
        | bAnd => exact P.bFam.kind_isFO t .and
        | bOr => exact P.bFam.kind_isFO t .or
        | _ => exact FOMFormula.isFO_bot
    | _ => dsimp only; split_ifs <;>
        first | exact FOMFormula.isFO_top | exact FOMFormula.isFO_bot
  op_spec n hn tg op u := by
    dsimp only [mkCirc]
    cases P.eTag.symm tg with
    | boolGate t =>
        simp only [BoolNC1Circuit.toAlgCircuit_gateLabel]
        cases op with
        | bConst b => rw [← P.bFam.kind_spec n hn t (.const b) u]
                      cases (P.bFam.circuit n hn).kind (t, u) <;> simp
        | bNot => rw [← P.bFam.kind_spec n hn t .not u]
                  cases (P.bFam.circuit n hn).kind (t, u) <;> simp
        | bAnd => rw [← P.bFam.kind_spec n hn t .and u]
                  cases (P.bFam.circuit n hn).kind (t, u) <;> simp
        | bOr => rw [← P.bFam.kind_spec n hn t .or u]
                 cases (P.bFam.circuit n hn).kind (t, u) <;> simp
        | algOp _ | mux _ => cases (P.bFam.circuit n hn).kind (t, u) <;> simp
    | defTerm => by_cases h : op = .algOp (.termOp P.f₀)
                 · subst h; simp
                 · simp [h, Ne.symm h]
    | defCtx => by_cases h : op = .algOp (.ctxOp P.f₁ ⟨0, P.hf1⟩)
                · subst h; simp
                · simp [h, Ne.symm h]
    | opGate k => by_cases h : op = .algOp (P.eOp.symm k)
                  · subst h; simp
                  · simp [h, Ne.symm h]
    | muxTerm _ => by_cases h : op = .mux .term
                   · subst h; simp
                   · simp [h, Ne.symm h]
    | muxCtx _ => by_cases h : op = .mux .ctx
                  · subst h; simp
                  · simp [h, Ne.symm h]
  childFormula := P.childFormulaOf
  child_isFO := P.childFormulaOf_isFO
  child_spec := P.childFormulaOf_spec
  outFormula tg := if tg = P.eTag (.muxTerm (Fin.last P.M_op)) then P.zFOM else .bot
  out_isFO tg := by
    split_ifs <;> first | exact isFO_tupleIsZeroFOM P.dim | exact FOMFormula.isFO_bot
  out_spec n hn tg u := by
    by_cases htg : tg = P.eTag (.muxTerm (Fin.last P.M_op))
    · subst htg
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      exact ((P.realize_zFOM hn u).trans eq_comm).symm
    · simp [htg, Ne.symm htg]

/-! ### Accessor lemmas for downstream evaluation proofs -/

theorem toFamily_eval (𝒜 : Algebra σ) {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    (P.toFamily.eval (linearFuncAlgebra 𝒜) hn x : 𝒜.Carrier) =
      SortedCircuit.castSort (boolExtAlgebra (linearFuncAlgebra 𝒜))
        (by simp [mkCirc] :
          (P.mkCirc n hn).gateSort (P.eTag (.muxTerm (Fin.last P.M_op)), P.zTup hn) = some .term)
        ((P.mkCirc n hn).evalGate (linearFuncAlgebra 𝒜) x
          (P.eTag (.muxTerm (Fin.last P.M_op)), P.zTup hn)) := by
  rw [UniformAlgNC1Family.eval_eq]; rfl

theorem mkCirc_gateSort_bool {n : ℕ} (hn : 0 < n) (tg : Fin P.bFam.tags) (u : Fin P.dim → Fin n) :
    (P.mkCirc n hn).gateSort (P.eTag (.boolGate tg), u) = none := by
  simp [mkCirc]

theorem mkCirc_gateSort_muxTerm {n : ℕ} (hn : 0 < n) (k : Fin (P.M_op + 1))
    (u : Fin P.dim → Fin n) :
    (P.mkCirc n hn).gateSort (P.eTag (.muxTerm k), u) = some .term := by
  simp [mkCirc]

theorem mkCirc_gateSort_muxCtx {n : ℕ} (hn : 0 < n) (k : Fin (P.M_op + 1))
    (u : Fin P.dim → Fin n) :
    (P.mkCirc n hn).gateSort (P.eTag (.muxCtx k), u) = some .ctx := by
  simp [mkCirc]

theorem mkCirc_gateSort_opGate {n : ℕ} (hn : 0 < n) (j : Fin P.M_op) (u : Fin P.dim → Fin n) :
    (P.mkCirc n hn).gateSort (P.eTag (.opGate j), u) =
      some ((tslpSignature σ).outSort (P.eOp.symm j)) := by
  simp [mkCirc]

theorem mkCirc_gateLabel_bool {n : ℕ} (hn : 0 < n) (tg : Fin P.bFam.tags)
    (u : Fin P.dim → Fin n) :
    (P.mkCirc n hn).gateLabel (P.eTag (.boolGate tg), u) =
      ((P.bFam.circuit n hn).toAlgCircuit (tslpSignature σ)).gateLabel (tg, u) := by
  simp [mkCirc]

theorem mkCirc_gateLabel_opGate {n : ℕ} (hn : 0 < n) (op : TslpOp σ) (u : Fin P.dim → Fin n) :
    (P.mkCirc n hn).gateLabel (P.eTag (.opGate (P.eOp op)), u) = .inr (.algOp op) := by
  simp [mkCirc]

theorem mkCirc_gateLabel_muxTerm {n : ℕ} (hn : 0 < n) (k : Fin (P.M_op + 1))
    (u : Fin P.dim → Fin n) :
    (P.mkCirc n hn).gateLabel (P.eTag (.muxTerm k), u) = .inr (.mux .term) := by
  simp [mkCirc]

theorem mkCirc_gateLabel_muxCtx {n : ℕ} (hn : 0 < n) (k : Fin (P.M_op + 1))
    (u : Fin P.dim → Fin n) :
    (P.mkCirc n hn).gateLabel (P.eTag (.muxCtx k), u) = .inr (.mux .ctx) := by
  simp [mkCirc]

theorem mkCirc_child_bool {n : ℕ} (hn : 0 < n) (tg : Fin P.bFam.tags) (u : Fin P.dim → Fin n)
    (p : Fin 2) :
    (P.mkCirc n hn).child (P.eTag (.boolGate tg), u) ⟨p.val, by have := p.isLt; omega⟩ =
      (P.eTag (.boolGate ((P.bFam.circuit n hn).child (tg, u) p).1),
        ((P.bFam.circuit n hn).child (tg, u) p).2) := by
  have hp1 : p.val ≤ 1 := by have := p.isLt; omega
  simp [mkCirc, BoolNC1Circuit.toAlgCircuit_child, hp1]

private theorem argSort_congr {σ : RankedAlphabet} {a b : TslpOp σ} (hab : a = b)
    (i : Fin ((tslpSignature σ).arity a)) (j : Fin ((tslpSignature σ).arity b))
    (hij : i.val = j.val) :
    (tslpSignature σ).argSort a i = (tslpSignature σ).argSort b j := by
  subst hab; congr 1; exact Fin.ext hij

theorem mkCirc_child_opGate {n : ℕ} (hn : 0 < n) (op : TslpOp σ) (u : Fin P.dim → Fin n)
    (i : Fin ((tslpSignature σ).arity op))
    (hex : 2 ≤ n ∧ ∃ ρ : List (Fin P.K),
      addrCode P.K ρ = lexRank (P.firstH u) ∧ ρ.length < P.D_max n) :
    (P.mkCirc n hn).child (P.eTag (.opGate (P.eOp op)), u)
        ⟨i.val, lt_of_lt_of_le i.isLt
          (((tslpSignature σ).arity_le_maxRank op).trans (Nat.le_max_right 3 _))⟩ =
      (match (tslpSignature σ).argSort op i with
        | .term => P.eTag (.muxTerm (Fin.last P.M_op))
        | .ctx => P.eTag (.muxCtx (Fin.last P.M_op)),
       P.childPad hn u ⟨i.val, lt_of_lt_of_le i.isLt
          (((tslpSignature σ).arity_le_maxRank op).trans (Nat.le_max_right 1 _))⟩ hex) := by
  have hop : P.eOp.symm (P.eOp op) = op := P.eOp.symm_apply_apply op
  have hi' : i.val < (tslpSignature σ).arity (P.eOp.symm (P.eOp op)) := hop.symm ▸ i.isLt
  dsimp only [mkCirc]
  rw [P.eTag.symm_apply_apply]
  dsimp only
  rw [dite_eq_left hi', dite_eq_left hex]
  have harg : (tslpSignature σ).argSort (P.eOp.symm (P.eOp op)) ⟨i.val, hi'⟩ =
      (tslpSignature σ).argSort op i := argSort_congr hop ⟨i.val, hi'⟩ i rfl
  rw [harg]
  cases (tslpSignature σ).argSort op i <;> rfl

theorem mkCirc_child_muxTerm_true {n : ℕ} (hn : 0 < n) (hne1 : n ≠ 1) {kv : ℕ}
    (hkv : kv + 1 < P.M_op + 1) (u : Fin P.dim → Fin n)
    (hst : (tslpSignature σ).outSort (P.eOp.symm ⟨kv, by omega⟩) = .term) :
    (P.mkCirc n hn).child (P.eTag (.muxTerm ⟨kv + 1, hkv⟩), u) ⟨0, by omega⟩ =
      (P.eTag (.boolGate P.bFam.outTag), P.selPad hn u ⟨kv, by omega⟩) ∧
    (P.mkCirc n hn).child (P.eTag (.muxTerm ⟨kv + 1, hkv⟩), u) ⟨1, by omega⟩ =
      (P.eTag (.muxTerm ⟨kv, by omega⟩), u) ∧
    (P.mkCirc n hn).child (P.eTag (.muxTerm ⟨kv + 1, hkv⟩), u) ⟨2, by omega⟩ =
      (P.eTag (.opGate ⟨kv, by omega⟩), u) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mkCirc, hst, hne1]

theorem mkCirc_child_muxTerm_false {n : ℕ} (hn : 0 < n) {kv : ℕ} (hkv : kv + 1 < P.M_op + 1)
    (u : Fin P.dim → Fin n)
    (hst : (tslpSignature σ).outSort (P.eOp.symm ⟨kv, by omega⟩) ≠ .term) :
    (P.mkCirc n hn).child (P.eTag (.muxTerm ⟨kv + 1, hkv⟩), u) ⟨1, by omega⟩ =
      (P.eTag (.muxTerm ⟨kv, by omega⟩), u) ∧
    (P.mkCirc n hn).child (P.eTag (.muxTerm ⟨kv + 1, hkv⟩), u) ⟨2, by omega⟩ =
      (P.eTag (.muxTerm ⟨kv, by omega⟩), u) := by
  refine ⟨?_, ?_⟩ <;> simp [mkCirc, hst]

theorem mkCirc_child_muxCtx_true {n : ℕ} (hn : 0 < n) (hne1 : n ≠ 1) {kv : ℕ}
    (hkv : kv + 1 < P.M_op + 1) (u : Fin P.dim → Fin n)
    (hsc : (tslpSignature σ).outSort (P.eOp.symm ⟨kv, by omega⟩) = .ctx) :
    (P.mkCirc n hn).child (P.eTag (.muxCtx ⟨kv + 1, hkv⟩), u) ⟨0, by omega⟩ =
      (P.eTag (.boolGate P.bFam.outTag), P.selPad hn u ⟨kv, by omega⟩) ∧
    (P.mkCirc n hn).child (P.eTag (.muxCtx ⟨kv + 1, hkv⟩), u) ⟨1, by omega⟩ =
      (P.eTag (.muxCtx ⟨kv, by omega⟩), u) ∧
    (P.mkCirc n hn).child (P.eTag (.muxCtx ⟨kv + 1, hkv⟩), u) ⟨2, by omega⟩ =
      (P.eTag (.opGate ⟨kv, by omega⟩), u) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mkCirc, hsc, hne1]

theorem mkCirc_child_muxCtx_false {n : ℕ} (hn : 0 < n) {kv : ℕ} (hkv : kv + 1 < P.M_op + 1)
    (u : Fin P.dim → Fin n)
    (hsc : (tslpSignature σ).outSort (P.eOp.symm ⟨kv, by omega⟩) ≠ .ctx) :
    (P.mkCirc n hn).child (P.eTag (.muxCtx ⟨kv + 1, hkv⟩), u) ⟨1, by omega⟩ =
      (P.eTag (.muxCtx ⟨kv, by omega⟩), u) ∧
    (P.mkCirc n hn).child (P.eTag (.muxCtx ⟨kv + 1, hkv⟩), u) ⟨2, by omega⟩ =
      (P.eTag (.muxCtx ⟨kv, by omega⟩), u) := by
  refine ⟨?_, ?_⟩ <;> simp [mkCirc, hsc]

end AlgEvalParams

end AlgEvalNC1Build

end Papers.arxiv_1704_08705
