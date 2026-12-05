module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, Nutan Limaye, Srikanth
   Srinivasan, "Small-depth Multilinear Formula Lower Bounds for Iterated Matrix Multiplication,
   with Applications", arXiv:1710.05481, https://arxiv.org/abs/1710.05481. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Papers.arxiv_1710_05481.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Multilinear Formulas, `Vars`, Gate Decomposition, and Formula Normal Form

This module formalizes Section 2.2 (`sec:mlsetup`) of Chillara, Limaye, and Srinivasan
(`arXiv:1710.05481`) on top of `Cslib.Circuits.Arithmetic.SPFormula` and
`Cslib.Circuits.Arithmetic.SPCircuit`. Lemma 4 (`lem:RY-nf-ckts`) for circuits is formalized in
`Papers.arxiv_1710_05481.CircuitNormalForm`.

## Main definitions

* `Papers.arxiv_1710_05481.formulaSupp`: syntactic variable support `Supp(F)` of an `SPFormula`.
* `Papers.arxiv_1710_05481.IsSemMultilinearFormula`,
  `Papers.arxiv_1710_05481.IsSyntacticMultilinear`,
  `Papers.arxiv_1710_05481.IsSemMultilinearCircuit`: semantic and syntactic multilinearity.
* `Papers.arxiv_1710_05481.IsSigmaPiSigma`, `Papers.arxiv_1710_05481.IsPiSigma`,
  `Papers.arxiv_1710_05481.IsSigmaPi`, `Papers.arxiv_1710_05481.IsPiOnly`: alternating
  `(ΣΠ)^Δ Σ` and `(ΣΠ)^Δ` formula predicates.
* `Papers.arxiv_1710_05481.GatePos`, `Papers.arxiv_1710_05481.GatePos.varsAt`:
  **Definition 1 (`def:Vars`)**, top-down variable assignment `Vars(Φ)` to each gate of a
  syntactically multilinear formula.

## Main results

* `Papers.arxiv_1710_05481.GatePos.supp_subset_varsAt`,
  `Papers.arxiv_1710_05481.GatePos.varsAt_add_child`,
  `Papers.arxiv_1710_05481.mulChildVars_partition`: **Proposition 2 (`prop:vars`)**.
* `Papers.arxiv_1710_05481.exists_decompose_at_gate`: **Lemma 5 (`lem:decompose`)**,
  Raz–Shpilka–Yehudayoff (2008, Claim 5.6) gate decomposition `f = A g + B`.
* `Papers.arxiv_1710_05481.exists_syntactic_sigmaPiSigma_of_multilinear_formula`:
  **Lemma 3 (`lem:RY-nf-formulas`)**, Raz–Yehudayoff (2009, Claims 2.3 and 2.4).
-/

public section

namespace Papers.arxiv_1710_05481

open Function MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Support, semantic multilinearity, and syntactic multilinearity -/

section Basics

variable {K : Type*} {N : ℕ}

/-- The syntactic variable support `Supp(F)` of an `SPFormula`: the set of input variables
appearing in `F`. -/
@[expose] def formulaSupp : SPFormula K N → Finset (Fin N)
  | .input i => {i}
  | .gate (.const _) _ => ∅
  | .gate (.add _ _) args => Finset.univ.biUnion fun j => formulaSupp (args j)
  | .gate (.mul _) args => Finset.univ.biUnion fun j => formulaSupp (args j)

/-- Input leaves have singleton syntactic support. -/
@[simp] theorem formulaSupp_input (i : Fin N) :
    formulaSupp (.input i : SPFormula K N) = {i} := by
  rfl

/-- Constant leaves have empty syntactic support. -/
@[simp] theorem formulaSupp_const (a : K) :
    formulaSupp (SPFormula.const a : SPFormula K N) = ∅ := by
  rfl

/-- The formula `0` has empty syntactic support. -/
theorem formulaSupp_zero :
    formulaSupp (SPFormula.zero : SPFormula K N) = ∅ := by
  simp [formulaSupp]

/-- Support of a sum gate is the union of its children's supports. -/
@[simp] theorem formulaSupp_add {m : ℕ} (c : Fin m → K) (args : Fin m → SPFormula K N) :
    formulaSupp (SPFormula.add c args) = Finset.univ.biUnion fun j => formulaSupp (args j) := by
  rfl

/-- Support of a product gate is the union of its children's supports. -/
@[simp] theorem formulaSupp_mul {m : ℕ} (args : Fin m → SPFormula K N) :
    formulaSupp (SPFormula.mul args) = Finset.univ.biUnion fun j => formulaSupp (args j) := by
  rfl

/-- Every variable appearing in the polynomial computed by `F` appears in `formulaSupp F`. -/
theorem vars_polynomial_subset_formulaSupp [CommSemiring K] (F : SPFormula K N) :
    F.polynomial.vars ⊆ formulaSupp F := by
  induction F with
  | input i => exact vars_X_subset_singleton i
  | gate op args ih =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      change (SPFormula.const a : SPFormula K N).polynomial.vars ⊆ _
      simp
    | add m c =>
      change (SPFormula.add c args).polynomial.vars ⊆ formulaSupp (SPFormula.add c args)
      rw [SPFormula.polynomial_add, formulaSupp_add]
      refine (vars_sum_subset _ _).trans (Finset.biUnion_mono fun j _ => ?_)
      exact (vars_mul _ _).trans (by simpa [vars_C] using ih j)
    | mul m =>
      change (SPFormula.mul args).polynomial.vars ⊆ formulaSupp (SPFormula.mul args)
      rw [SPFormula.polynomial_mul, formulaSupp_mul]
      exact (vars_prod _).trans (Finset.biUnion_mono fun j _ => ih j)

/-- A formula is *semantically multilinear* if every subformula computes a multilinear
polynomial. -/
def IsSemMultilinearFormula [CommSemiring K] : SPFormula K N → Prop
  | .input _ => True
  | .gate op args =>
      IsMultilinear (SPFormula.polynomial (Formula.gate op args)) ∧
        ∀ j, IsSemMultilinearFormula (args j)

/-- Every semantically multilinear formula computes a multilinear polynomial. -/
theorem IsSemMultilinearFormula.isMultilinear_polynomial [CommSemiring K] {F : SPFormula K N}
    (h : IsSemMultilinearFormula F) : IsMultilinear F.polynomial := by
  cases F with
  | input i => exact isMultilinear_X i
  | gate op args => exact h.1

/-- A formula is *syntactically multilinear* if at every multiplication gate, its children have
pairwise disjoint syntactic supports. -/
@[expose] def IsSyntacticMultilinear : SPFormula K N → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate (.add _ _) args => ∀ j, IsSyntacticMultilinear (args j)
  | .gate (.mul _) args =>
      Pairwise (Disjoint on fun j => formulaSupp (args j)) ∧
        ∀ j, IsSyntacticMultilinear (args j)

/-- Syntactic multilinearity implies semantic multilinearity. -/
theorem IsSyntacticMultilinear.isSemMultilinear [CommSemiring K] {F : SPFormula K N}
    (h : IsSyntacticMultilinear F) : IsSemMultilinearFormula F := by
  induction F with
  | input i => trivial
  | gate op args ih =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      exact ⟨isMultilinear_C a, fun j => j.elim0⟩
    | add m c =>
      have hch : ∀ j, IsSemMultilinearFormula (args j) := fun j => ih j (h j)
      refine ⟨?_, hch⟩
      change IsMultilinear (SPFormula.add c args).polynomial
      rw [SPFormula.polynomial_add]
      exact IsMultilinear.sum Finset.univ fun j _ =>
        (hch j).isMultilinear_polynomial.C_mul (c j)
    | mul m =>
      have hch : ∀ j, IsSemMultilinearFormula (args j) := fun j => ih j (h.2 j)
      refine ⟨?_, hch⟩
      change IsMultilinear (SPFormula.mul args).polynomial
      rw [SPFormula.polynomial_mul]
      refine IsMultilinear.prod_of_pairwise_disjoint_vars Finset.univ
        (fun j _ => (hch j).isMultilinear_polynomial) ?_
      intro i _ j _ hij
      exact Disjoint.mono (vars_polynomial_subset_formulaSupp (args i))
        (vars_polynomial_subset_formulaSupp (args j)) (h.1 hij)

/-- Syntactic multilinearity implies the computed polynomial is multilinear. -/
theorem IsSyntacticMultilinear.isMultilinear_polynomial [CommSemiring K] {F : SPFormula K N}
    (h : IsSyntacticMultilinear F) : IsMultilinear F.polynomial :=
  h.isSemMultilinear.isMultilinear_polynomial

/-- Total number of gates (including input gates) of an `SPCircuit`. -/
@[expose] def circuitTotalSize (ckt : SPCircuit K N) : ℕ :=
  ckt.size + N

/-- The polynomial computed at wire `w` of an `SPCircuit`. -/
@[expose] noncomputable def wirePolynomial [CommSemiring K] (ckt : SPCircuit K N)
    (w : Wire N ckt.size) : MvPolynomial (Fin N) K :=
  ckt.program.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w

/-- Input wire `i` evaluates to the polynomial variable `X i`. -/
theorem wirePolynomial_input [CommSemiring K] (ckt : SPCircuit K N) (i : Fin N) :
    wirePolynomial ckt (.input i) = MvPolynomial.X i := rfl

/-- Gate wire `k` evaluates to the gate's operation applied to its input wire polynomials. -/
theorem wirePolynomial_gate [CommSemiring K] (ckt : SPCircuit K N) (k : Fin ckt.size) :
    wirePolynomial ckt (.gate k) =
      sigmaPiInterpretationWith K MvPolynomial.C (ckt.program.lines k).op
        fun a => wirePolynomial ckt ((ckt.program.lines k).wires a) :=
  ckt.program.trace_gate (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X k

/-- An `SPCircuit` is *semantically multilinear* if every wire computes a multilinear
polynomial. -/
@[expose] def IsSemMultilinearCircuit [CommSemiring K] (ckt : SPCircuit K N) : Prop :=
  ∀ w : Wire N ckt.size, IsMultilinear (wirePolynomial ckt w)

/-- Leaf predicate: an input variable or a field constant. -/
@[expose] def IsLeaf : SPFormula K N → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate (.add _ _) _ => False
  | .gate (.mul _) _ => False

/- Alternating `(ΣΠ)^Δ Σ` and `Π (ΣΠ)^Δ Σ` formula predicates (Section 2.2, `sec:mlsetup`). -/
mutual
/-- A formula is a `(ΣΠ)^Δ Σ` formula. -/
@[expose] def IsSigmaPiSigma : ℕ → SPFormula K N → Prop
  | 0, .gate (.add _ _) args => ∀ j, IsLeaf (args j)
  | Δ + 1, .gate (.add _ _) args => ∀ j, IsPiSigma Δ (args j)
  | _, _ => False

/-- A formula is a `Π (ΣΠ)^Δ Σ` formula (a product gate of fan-in at least `1` whose children are
`(ΣΠ)^Δ Σ` formulas). -/
@[expose] def IsPiSigma : ℕ → SPFormula K N → Prop
  | Δ, .gate (.mul m) args => 1 ≤ m ∧ ∀ j, IsSigmaPiSigma Δ (args j)
  | _, _ => False
end

/- Alternating `(ΣΠ)^Δ` and `Π (ΣΠ)^Δ` formula predicates (bottom layer is `Π` over leaves), used
for the upper bounds in Lemma 6 (`lem:IMMubds`). -/
mutual
/-- A formula is a `(ΣΠ)^Δ` formula. -/
@[expose] def IsSigmaPi : ℕ → SPFormula K N → Prop
  | 0, F => IsLeaf F
  | Δ + 1, .gate (.add _ _) args => ∀ j, IsPiOnly Δ (args j)
  | _ + 1, _ => False

/-- A formula is a `Π (ΣΠ)^Δ` formula. -/
@[expose] def IsPiOnly : ℕ → SPFormula K N → Prop
  | 0, .gate (.mul m) args => 1 ≤ m ∧ ∀ j, IsLeaf (args j)
  | Δ + 1, .gate (.mul m) args => 1 ≤ m ∧ ∀ j, IsSigmaPi (Δ + 1) (args j)
  | _, _ => False
end

/-- `(ΣΠ)^0` formulas are precisely leaves. -/
theorem isSigmaPi_zero_iff (F : SPFormula K N) : IsSigmaPi 0 F ↔ IsLeaf F := by
  simp [IsSigmaPi]

/-- Every leaf has product-depth `0`. -/
theorem IsLeaf.productDepth_eq_zero {F : SPFormula K N} (h : IsLeaf F) : F.productDepth = 0 := by
  cases F with
  | input i => rfl
  | gate op args =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      exact SPFormula.productDepth_const a
    | add _ _ => cases h
    | mul _ => cases h

/-- Every leaf computes a polynomial of total degree at most `1`. -/
theorem IsLeaf.totalDegree_le_one [CommSemiring K] {F : SPFormula K N} (h : IsLeaf F) :
    F.polynomial.totalDegree ≤ 1 := by
  cases F with
  | input i => exact totalDegree_X_le i
  | gate op args =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      change (SPFormula.const a : SPFormula K N).polynomial.totalDegree ≤ 1
      simp
    | add _ _ => cases h
    | mul _ => cases h

/-- Every `(ΣΠ)^0 Σ` formula computes a polynomial of total degree at most `1`. -/
theorem IsSigmaPiSigma.totalDegree_le_one_of_zero [CommSemiring K] {F : SPFormula K N}
    (h : IsSigmaPiSigma 0 F) : F.polynomial.totalDegree ≤ 1 := by
  cases F with
  | input _ => cases h
  | gate op args =>
    cases op with
    | const _ => cases h
    | mul _ => cases h
    | add m c =>
      change (SPFormula.add c args).polynomial.totalDegree ≤ 1
      rw [SPFormula.polynomial_add]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      exact (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (h j).totalDegree_le_one)

/-- Product-depth bound for `(ΣΠ)^Δ Σ` formulas. -/
theorem isSigmaPiSigma_productDepth_le :
    ∀ Δ (F : SPFormula K N), IsSigmaPiSigma Δ F → F.productDepth ≤ Δ
  | 0, .gate (.add _ _) args, h => by
    change (SPFormula.add _ args).productDepth ≤ 0
    rw [SPFormula.productDepth_add]
    exact Finset.sup_le fun j _ => le_of_eq (h j).productDepth_eq_zero
  | Δ + 1, .gate (.add _ _) args, h => by
    change (SPFormula.add _ args).productDepth ≤ Δ + 1
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun j _ => ?_
    have hj := h j
    cases harg : args j with
    | input _ => rw [harg] at hj; cases hj
    | gate op' args' =>
      rw [harg] at hj
      cases op' with
      | add _ _ => cases hj
      | const _ => cases hj
      | mul m' =>
        change (SPFormula.mul args').productDepth ≤ Δ + 1
        rw [SPFormula.productDepth_mul]
        exact Nat.add_le_add_right
          (Finset.sup_le fun k _ => isSigmaPiSigma_productDepth_le Δ (args' k) (hj.2 k)) 1
  | 0, .input _, h => False.elim h
  | 0, .gate (.const _) _, h => False.elim h
  | 0, .gate (.mul _) _, h => False.elim h
  | _ + 1, .input _, h => False.elim h
  | _ + 1, .gate (.const _) _, h => False.elim h
  | _ + 1, .gate (.mul _) _, h => False.elim h

/-- Product-depth bound for `(ΣΠ)^Δ` formulas. -/
theorem isSigmaPi_productDepth_le :
    ∀ Δ (F : SPFormula K N), IsSigmaPi Δ F → F.productDepth ≤ Δ
  | 0, F, h => by
    unfold IsSigmaPi at h
    exact le_of_eq h.productDepth_eq_zero
  | 1, .gate (.add _ _) args, h => by
    change (SPFormula.add _ args).productDepth ≤ 1
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun j _ => ?_
    have hj := h j
    cases harg : args j with
    | input _ => rw [harg] at hj; cases hj
    | gate op' args' =>
      rw [harg] at hj
      cases op' with
      | add _ _ => cases hj
      | const _ => cases hj
      | mul m' =>
        change (SPFormula.mul args').productDepth ≤ 1
        rw [SPFormula.productDepth_mul]
        exact Nat.add_le_add_right
          (Finset.sup_le fun k _ => le_of_eq (hj.2 k).productDepth_eq_zero) 1
  | Δ + 2, .gate (.add _ _) args, h => by
    change (SPFormula.add _ args).productDepth ≤ Δ + 2
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun j _ => ?_
    have hj := h j
    cases harg : args j with
    | input _ => rw [harg] at hj; cases hj
    | gate op' args' =>
      rw [harg] at hj
      cases op' with
      | add _ _ => cases hj
      | const _ => cases hj
      | mul m' =>
        change (SPFormula.mul args').productDepth ≤ Δ + 2
        rw [SPFormula.productDepth_mul]
        exact Nat.add_le_add_right
          (Finset.sup_le fun k _ => isSigmaPi_productDepth_le (Δ + 1) (args' k) (hj.2 k)) 1
  | 1, .input _, h => False.elim h
  | 1, .gate (.const _) _, h => False.elim h
  | 1, .gate (.mul _) _, h => False.elim h
  | _ + 2, .input _, h => False.elim h
  | _ + 2, .gate (.const _) _, h => False.elim h
  | _ + 2, .gate (.mul _) _, h => False.elim h

end Basics

/-! ### Gate positions, `Vars(Φ)` (Definition 1, Proposition 2), and Lemma 5 (`lem:decompose`) -/

section VarsAndDecompose

variable {K : Type*} {N : ℕ}

/-- A position (path from the root) identifying a gate `Φ` in a formula `F`. -/
inductive GatePos : SPFormula K N → Type _
  /-- The root gate of `F`. -/
  | here (F : SPFormula K N) : GatePos F
  /-- A gate inside the `j`-th child of a gate node. -/
  | child {op : SigmaPiOp K} {args : Fin op.arity → SPFormula K N}
      (j : Fin op.arity) (p : GatePos (args j)) : GatePos (.gate op args)

/-- The subformula rooted at gate position `p`. -/
@[expose] def GatePos.subformula : {F : SPFormula K N} → GatePos F → SPFormula K N
  | _, .here F => F
  | _, .child _ p => p.subformula

/-- Replace the gate at position `p` by the zero formula `SPFormula.zero`. -/
@[expose] def GatePos.replaceWithZero : {F : SPFormula K N} → GatePos F → SPFormula K N
  | _, .here _ => SPFormula.zero
  | _, .child (op := op) (args := args) j p =>
      .gate op (Function.update args j p.replaceWithZero)

/-- Helper: variables ascribed to the `j`-th child of a product gate `mul args` with ambient
variable set `S` (Definition 1, `def:Vars`). -/
@[expose] def mulChildVars {m : ℕ} (S : Finset (Fin N)) (args : Fin m → SPFormula K N)
    (j : Fin m) : Finset (Fin N) :=
  if j.val + 1 < m then
    formulaSupp (args j)
  else
    S \ (Finset.univ.filter fun i : Fin m => i.val + 1 < m).biUnion fun i => formulaSupp (args i)

/-- **Definition 1 (`def:Vars`)**: top-down variable set `Vars(Φ)` ascribed to gate position `p`
starting from ambient variable set `S` at the root. -/
@[expose] def GatePos.varsAt (S : Finset (Fin N)) :
    {F : SPFormula K N} → GatePos F → Finset (Fin N)
  | _, .here _ => S
  | _, .child (op := .const _) j _ => j.elim0
  | _, .child (op := .add _ _) _ p => p.varsAt S
  | _, .child (op := .mul _) (args := args) j p => p.varsAt (mulChildVars S args j)

/-- **Proposition 2, item 2 (`prop:vars`)**: for a sum gate, every child receives the same `Vars`
set as the parent. -/
theorem GatePos.varsAt_add_child (S : Finset (Fin N)) {m : ℕ} (c : Fin m → K)
    (args : Fin m → SPFormula K N) (j : Fin m) :
    (GatePos.child (op := .add m c) (args := args) j (.here (args j))).varsAt S = S := by
  rfl

/-- **Proposition 2, item 3 (`prop:vars`)**: for a syntactically multilinear product gate of
fan-in `m ≥ 1` with `Supp(Φ) ⊆ S`, the child variable sets `mulChildVars S args j` are pairwise
disjoint and their union is `S`, with `Supp(args j) ⊆ mulChildVars S args j`. -/
theorem mulChildVars_partition {m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin N)}
    {args : Fin m → SPFormula K N}
    (hdisj : Pairwise (Disjoint on fun j => formulaSupp (args j)))
    (hsub : formulaSupp (SPFormula.mul args) ⊆ S) :
    (∀ j, formulaSupp (args j) ⊆ mulChildVars S args j) ∧
      Pairwise (Disjoint on mulChildVars S args) ∧
      Finset.univ.biUnion (mulChildVars S args) = S := by
  let init : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val + 1 < m
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  have hsub_j : ∀ j : Fin m, formulaSupp (args j) ⊆ S := fun j =>
    (Finset.subset_biUnion_of_mem (fun i => formulaSupp (args i)) (Finset.mem_univ j)).trans hsub
  refine ⟨?_, ?_, ?_⟩
  · intro j
    dsimp only [mulChildVars]
    split_ifs with hj
    · exact Finset.Subset.refl _
    · rw [Finset.subset_sdiff]
      refine ⟨hsub_j j, ?_⟩
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      have hi' : i.val + 1 < m := (Finset.mem_filter.mp hi).2
      exact hdisj (fun heq => by rw [← heq] at hi'; omega)
  · intro i j hij
    dsimp only [Function.onFun, mulChildVars]
    split_ifs with hi hj hj
    · exact hdisj hij
    · refine Disjoint.mono_right (Finset.sdiff_subset_sdiff (Finset.Subset.refl S)
        (Finset.subset_biUnion_of_mem (fun k => formulaSupp (args k))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))) ?_
      exact disjoint_sdiff_self_right
    · refine Disjoint.mono_left (Finset.sdiff_subset_sdiff (Finset.Subset.refl S)
        (Finset.subset_biUnion_of_mem (fun k => formulaSupp (args k))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))) ?_
      exact disjoint_sdiff_self_left
    · exact absurd (Fin.ext (by omega)) hij
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mulChildVars]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with hlt
      · exact hsub_j j hj
      · exact (Finset.mem_sdiff.mp hj).1
    · intro hx
      by_cases hmem : x ∈ init.biUnion fun i => formulaSupp (args i)
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hmem
        have hlt : i.val + 1 < m := (Finset.mem_filter.mp hi).2
        exact ⟨i, by simp [hlt, hxi]⟩
      · refine ⟨lastIdx, ?_⟩
        have hnot : ¬ lastIdx.val + 1 < m := by simp [lastIdx]; omega
        simp only [hnot, ↓reduceIte]
        exact Finset.mem_sdiff.mpr ⟨hx, hmem⟩

/-- **Proposition 2, item 1 (`prop:vars`)**: for every gate `p` in a syntactically multilinear
formula `F` with `Supp(F) ⊆ S`, `Supp(Φ) ⊆ Vars(Φ)`. -/
theorem GatePos.supp_subset_varsAt {F : SPFormula K N} {S : Finset (Fin N)}
    (hF : IsSyntacticMultilinear F) (hS : formulaSupp F ⊆ S) (p : GatePos F) :
    formulaSupp p.subformula ⊆ p.varsAt S := by
  induction p generalizing S with
  | here F => exact hS
  | @child op args j p ih =>
    cases op with
    | const _ => exact j.elim0
    | add m c =>
      exact ih (hF j)
        ((Finset.subset_biUnion_of_mem (fun i => formulaSupp (args i)) (Finset.mem_univ j)).trans
          hS)
    | mul m =>
      have hm : 1 ≤ m :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0))
      have hpart := mulChildVars_partition hm hF.1 hS
      exact ih (hF.2 j) (hpart.1 j)

/-- For a syntactically multilinear formula `F` with `Supp(F) ⊆ S`, every gate's `Vars(Φ)` is a
subset of `S`. -/
theorem GatePos.varsAt_subset {F : SPFormula K N} {S : Finset (Fin N)}
    (hF : IsSyntacticMultilinear F) (hS : formulaSupp F ⊆ S) (p : GatePos F) :
    p.varsAt S ⊆ S := by
  induction p generalizing S with
  | here F => exact Finset.Subset.refl S
  | @child op args j p ih =>
    cases op with
    | const _ => exact j.elim0
    | add m c =>
      exact ih (hF j)
        ((Finset.subset_biUnion_of_mem (fun i => formulaSupp (args i)) (Finset.mem_univ j)).trans
          hS)
    | mul m =>
      have hm : 1 ≤ m :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0))
      have hpart := mulChildVars_partition hm hF.1 hS
      have hch_sub : mulChildVars S args j ⊆ S :=
        (Finset.subset_biUnion_of_mem (mulChildVars S args) (Finset.mem_univ j)).trans
          (le_of_eq hpart.2.2)
      exact (ih (hF.2 j) (hpart.1 j)).trans hch_sub

/-- **Lemma 5 (`lem:decompose`, Raz–Shpilka–Yehudayoff 2008 Claim 5.6)**: for any syntactically
multilinear formula `F` with `Supp(F) ⊆ S` and any gate position `p` in `F`, the polynomial
computed by `F` decomposes as
`F.polynomial = A * p.subformula.polynomial + p.replaceWithZero.polynomial`,
where `A` is multilinear and supported on `S \ p.varsAt S`. -/
theorem exists_decompose_at_gate [CommSemiring K] {F : SPFormula K N} {S : Finset (Fin N)}
    (hF : IsSyntacticMultilinear F) (hS : formulaSupp F ⊆ S) (p : GatePos F) :
    ∃ A : MvPolynomial (Fin N) K,
      IsMultilinear A ∧
      A.vars ⊆ S \ p.varsAt S ∧
      F.polynomial = A * p.subformula.polynomial + p.replaceWithZero.polynomial := by
  induction p generalizing S with
  | here F =>
    refine ⟨1, isMultilinear_C 1, by simp, ?_⟩
    simp [GatePos.subformula, GatePos.replaceWithZero]
  | @child op args j p ih =>
    cases op with
    | const _ => exact j.elim0
    | add m c =>
      have hSj : formulaSupp (args j) ⊆ S :=
        (Finset.subset_biUnion_of_mem (fun i => formulaSupp (args i)) (Finset.mem_univ j)).trans hS
      obtain ⟨A, hAml, hAvars, hAeq⟩ := ih (hF j) hSj
      refine ⟨C (c j) * A, hAml.C_mul (c j), ?_, ?_⟩
      · change (C (c j) * A).vars ⊆ S \ p.varsAt S
        exact (vars_mul _ _).trans (by simpa [vars_C] using hAvars)
      · change (SPFormula.add c args).polynomial =
          (C (c j) * A) * p.subformula.polynomial +
            (SPFormula.add c (Function.update args j p.replaceWithZero)).polynomial
        rw [SPFormula.polynomial_add, SPFormula.polynomial_add]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hrest :
            ∑ i ∈ Finset.univ.erase j,
              C (c i) * (Function.update args j p.replaceWithZero i).polynomial =
            ∑ i ∈ Finset.univ.erase j, C (c i) * (args i).polynomial :=
          Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest, Function.update_self, hAeq]
        ring
    | mul m =>
      have hm : 1 ≤ m :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0))
      have hpart := mulChildVars_partition hm hF.1 hS
      let Sj := mulChildVars S args j
      obtain ⟨A', hA'ml, hA'vars, hA'eq⟩ := ih (hF.2 j) (hpart.1 j)
      let P := ∏ i ∈ Finset.univ.erase j, (args i).polynomial
      have hPml : IsMultilinear P := by
        refine IsMultilinear.prod_of_pairwise_disjoint_vars (Finset.univ.erase j)
          (fun i _ => (hF.2 i).isMultilinear_polynomial) ?_
        intro i₁ _ i₂ _ hij
        exact Disjoint.mono (vars_polynomial_subset_formulaSupp (args i₁))
          (vars_polynomial_subset_formulaSupp (args i₂)) (hF.1 hij)
      have hsub_all : ∀ i : Fin m, mulChildVars S args i ⊆ S := fun i =>
        (Finset.subset_biUnion_of_mem (mulChildVars S args) (Finset.mem_univ i)).trans
          (le_of_eq hpart.2.2)
      have hPvars : P.vars ⊆ S \ Sj := by
        refine (vars_prod _).trans (Finset.biUnion_subset.mpr fun i hi => ?_)
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        have hsubi : (args i).polynomial.vars ⊆ mulChildVars S args i :=
          (vars_polynomial_subset_formulaSupp (args i)).trans (hpart.1 i)
        rw [Finset.subset_sdiff]
        exact ⟨hsubi.trans (hsub_all i), Disjoint.mono_left hsubi (hpart.2.1 hij)⟩
      have hA'disj : Disjoint A'.vars P.vars :=
        Disjoint.mono hA'vars hPvars
          (Disjoint.mono_left Finset.sdiff_subset disjoint_sdiff_self_right)
      have hSj_sub : Sj ⊆ S := hsub_all j
      have hp_sub : p.varsAt Sj ⊆ Sj := p.varsAt_subset (hF.2 j) (hpart.1 j)
      refine ⟨A' * P, hA'ml.mul_of_disjoint_vars hPml hA'disj, ?_, ?_⟩
      · change (A' * P).vars ⊆ S \ p.varsAt Sj
        refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
        · exact hA'vars.trans (Finset.sdiff_subset_sdiff hSj_sub (Finset.Subset.refl _))
        · exact hPvars.trans (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hp_sub)
      · change (SPFormula.mul args).polynomial =
          (A' * P) * p.subformula.polynomial +
            (SPFormula.mul (Function.update args j p.replaceWithZero)).polynomial
        rw [SPFormula.polynomial_mul, SPFormula.polynomial_mul]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hrest :
            ∏ i ∈ Finset.univ.erase j,
              (Function.update args j p.replaceWithZero i).polynomial = P :=
          Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest, Function.update_self, hA'eq]
        ring

end VarsAndDecompose

/-! ### Lemma 3 (`lem:RY-nf-formulas`): Multilinear formula to syntactic `(ΣΠ)^Δ Σ` normal form -/

section FormulaNormalForm

variable {K : Type*} {N : ℕ}

/-- Substitute `const 0` for every input variable outside `keep`. -/
def zeroOut [Zero K] (keep : Finset (Fin N)) : SPFormula K N → SPFormula K N
  | .input i => if i ∈ keep then .input i else SPFormula.const 0
  | .gate op args => .gate op fun j => zeroOut keep (args j)

/-- `zeroOut` preserves `nodeCount`. -/
theorem nodeCount_zeroOut [Zero K] (keep : Finset (Fin N)) (F : SPFormula K N) :
    (zeroOut keep F).nodeCount = F.nodeCount := by
  induction F with
  | input i =>
    dsimp only [zeroOut]
    split_ifs <;> simp
  | gate op args ih =>
    simp [zeroOut, Formula.nodeCount_gate, ih]

/-- `zeroOut` preserves `productDepth`. -/
theorem productDepth_zeroOut [Zero K] (keep : Finset (Fin N)) (F : SPFormula K N) :
    (zeroOut keep F).productDepth = F.productDepth := by
  induction F with
  | input i =>
    dsimp only [zeroOut]
    split_ifs <;> simp
  | gate op args ih =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      change (SPFormula.const a : SPFormula K N).productDepth =
        (SPFormula.const a : SPFormula K N).productDepth
      rfl
    | add m c =>
      change (SPFormula.add c fun j => zeroOut keep (args j)).productDepth =
        (SPFormula.add c args).productDepth
      simp [SPFormula.productDepth_add, ih]
    | mul m =>
      change (SPFormula.mul fun j => zeroOut keep (args j)).productDepth =
        (SPFormula.mul args).productDepth
      simp [SPFormula.productDepth_mul, ih]

/-- `zeroOut` restricts the syntactic support to `formulaSupp F ∩ keep`. -/
theorem formulaSupp_zeroOut [Zero K] (keep : Finset (Fin N)) (F : SPFormula K N) :
    formulaSupp (zeroOut keep F) ⊆ formulaSupp F ∩ keep := by
  induction F with
  | input i =>
    dsimp only [zeroOut]
    split_ifs with hi
    · simp [hi]
    · simp
  | gate op args ih =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      change formulaSupp (SPFormula.const a : SPFormula K N) ⊆ _
      simp
    | add m c =>
      change formulaSupp (SPFormula.add c fun j => zeroOut keep (args j)) ⊆
        formulaSupp (SPFormula.add c args) ∩ keep
      rw [formulaSupp_add, formulaSupp_add]
      intro x hx
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      have := ih j hxj
      rw [Finset.mem_inter] at this ⊢
      exact ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, this.1⟩, this.2⟩
    | mul m =>
      change formulaSupp (SPFormula.mul fun j => zeroOut keep (args j)) ⊆
        formulaSupp (SPFormula.mul args) ∩ keep
      rw [formulaSupp_mul, formulaSupp_mul]
      intro x hx
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      have := ih j hxj
      rw [Finset.mem_inter] at this ⊢
      exact ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, this.1⟩, this.2⟩

/-- `zeroOut` preserves syntactic multilinearity. -/
theorem IsSyntacticMultilinear.zeroOut [Zero K] (keep : Finset (Fin N)) {F : SPFormula K N}
    (h : IsSyntacticMultilinear F) : IsSyntacticMultilinear (zeroOut keep F) := by
  induction F with
  | input i =>
    change IsSyntacticMultilinear (if i ∈ keep then .input i else SPFormula.const 0)
    split_ifs <;> trivial
  | gate op args ih =>
    cases op with
    | const a => trivial
    | add m c => exact fun j => ih j (h j)
    | mul m =>
      refine ⟨fun i j hij => ?_, fun j => ih j (h.2 j)⟩
      exact Disjoint.mono
        ((formulaSupp_zeroOut keep (args i)).trans Finset.inter_subset_left)
        ((formulaSupp_zeroOut keep (args j)).trans Finset.inter_subset_left) (h.1 hij)

/-- `zeroOut` preserves the `(ΣΠ)^k Σ` alternating normal form. -/
theorem IsSigmaPiSigma.zeroOut [Zero K] (keep : Finset (Fin N)) :
    ∀ {k : ℕ} {F : SPFormula K N}, IsSigmaPiSigma k F → IsSigmaPiSigma k (zeroOut keep F)
  | 0, .gate (.add _ _) args, h => fun j => by
    dsimp only
    have hj := h j
    cases harg : args j with
    | input i =>
      change IsLeaf (if i ∈ keep then (.input i : SPFormula K N) else SPFormula.const 0)
      split_ifs <;> trivial
    | gate op' _ =>
      rw [harg] at hj
      cases op' with
      | const _ => trivial
      | add _ _ => cases hj
      | mul _ => cases hj
  | k + 1, .gate (.add _ _) args, h => fun j => by
    dsimp only
    have hj := h j
    cases harg : args j with
    | input _ => rw [harg] at hj; cases hj
    | gate op' args' =>
      rw [harg] at hj
      cases op' with
      | const _ => cases hj
      | add _ _ => cases hj
      | mul m' => exact ⟨hj.1, fun l => IsSigmaPiSigma.zeroOut keep (hj.2 l)⟩
  | 0, .input _, h => False.elim h
  | 0, .gate (.const _) _, h => False.elim h
  | 0, .gate (.mul _) _, h => False.elim h
  | _ + 1, .input _, h => False.elim h
  | _ + 1, .gate (.const _) _, h => False.elim h
  | _ + 1, .gate (.mul _) _, h => False.elim h

/-- `zeroOut keep F` evaluates to the substitution setting variables outside `keep` to `0`. -/
theorem polynomial_zeroOut [CommSemiring K] (keep : Finset (Fin N)) (F : SPFormula K N) :
    (zeroOut keep F).polynomial =
      aeval (fun i : Fin N => if i ∈ keep then (X i : MvPolynomial (Fin N) K) else 0)
        F.polynomial := by
  induction F with
  | input i =>
    dsimp only [zeroOut]
    split_ifs with hi <;> simp [hi]
  | gate op args ih =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      change (SPFormula.const a : SPFormula K N).polynomial =
        aeval _ (SPFormula.const a : SPFormula K N).polynomial
      simp
    | add m c =>
      change (SPFormula.add c fun j => zeroOut keep (args j)).polynomial =
        aeval _ (SPFormula.add c args).polynomial
      simp only [SPFormula.polynomial_add, map_sum, map_mul, aeval_C, algebraMap_eq, ih]
    | mul m =>
      change (SPFormula.mul fun j => zeroOut keep (args j)).polynomial =
        aeval _ (SPFormula.mul args).polynomial
      simp only [SPFormula.polynomial_mul, map_prod, ih]

/-- If `F.polynomial.vars ⊆ keep`, then `zeroOut keep F` computes the exact same polynomial. -/
theorem polynomial_zeroOut_eq [CommSemiring K] {keep : Finset (Fin N)} {F : SPFormula K N}
    (hvars : F.polynomial.vars ⊆ keep) : (zeroOut keep F).polynomial = F.polynomial := by
  rw [polynomial_zeroOut]
  have hid : aeval (fun i : Fin N => (X i : MvPolynomial (Fin N) K)) F.polynomial = F.polynomial :=
    AlgHom.congr_fun aeval_X_left F.polynomial
  conv_rhs => rw [← hid]
  refine eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
  simp [hvars hi]

/-- **Raz's syntactic multilinearization (RY09 Claim 2.3)**: any semantically multilinear formula
over a field can be converted to a syntactically multilinear formula computing the same polynomial,
with `formulaSupp F' ⊆ F.polynomial.vars`, no larger `nodeCount`, and no larger `productDepth`. -/
theorem exists_syntactic_of_semMultilinear_formula [Field K] (F : SPFormula K N)
    (hF : IsSemMultilinearFormula F) :
    ∃ F' : SPFormula K N,
      IsSyntacticMultilinear F' ∧
      F'.polynomial = F.polynomial ∧
      formulaSupp F' ⊆ F.polynomial.vars ∧
      F'.nodeCount ≤ F.nodeCount ∧
      F'.productDepth ≤ F.productDepth := by
  classical
  induction F with
  | input i =>
    exact ⟨.input i, trivial, rfl, by simp, le_rfl, le_rfl⟩
  | gate op args ih =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      exact ⟨SPFormula.const a, trivial, rfl, by simp, le_rfl, le_rfl⟩
    | add m c =>
      choose ch hch_syn hch_poly hch_supp hch_size hch_pd using fun j => ih j (hF.2 j)
      let G : SPFormula K N := SPFormula.add c ch
      have hG_poly : G.polynomial = (SPFormula.add c args).polynomial := by
        simp only [G, SPFormula.polynomial_add, hch_poly]
      have hG_syn : IsSyntacticMultilinear G := hch_syn
      refine ⟨zeroOut (SPFormula.add c args).polynomial.vars G, hG_syn.zeroOut _, ?_, ?_, ?_, ?_⟩
      · rw [polynomial_zeroOut_eq (by rw [hG_poly]), hG_poly]
      · exact (formulaSupp_zeroOut _ G).trans Finset.inter_subset_right
      · rw [nodeCount_zeroOut]
        simp only [G, SPFormula.add, Formula.nodeCount_gate]
        exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => hch_size j) 1
      · rw [productDepth_zeroOut]
        change (SPFormula.add c ch).productDepth ≤ (SPFormula.add c args).productDepth
        simp only [SPFormula.productDepth_add]
        exact Finset.sup_mono_fun fun j _ => hch_pd j
    | mul m =>
      by_cases hzero : ∃ j : Fin m, SPFormula.polynomial (args j) = 0
      · obtain ⟨j₀, hj₀⟩ := hzero
        have hP0 : (SPFormula.mul args).polynomial = 0 := by
          rw [SPFormula.polynomial_mul]
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
        refine ⟨SPFormula.const 0, trivial, by simp [hP0], by simp, ?_, ?_⟩
        · exact Formula.nodeCount_pos _
        · simp
      · push Not at hzero
        choose ch hch_syn hch_poly hch_supp hch_size hch_pd using fun j => ih j (hF.2 j)
        have hprod_ml : IsMultilinear (∏ j : Fin m, SPFormula.polynomial (args j)) := by
          simpa [SPFormula.polynomial_mul] using hF.1
        obtain ⟨hpair, hvars_eq⟩ :=
          pairwise_disjoint_vars_of_isMultilinear_prod Finset.univ (fun j _ => hzero j) hprod_ml
        refine ⟨SPFormula.mul ch, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨fun i j hij => ?_, hch_syn⟩
          exact Disjoint.mono (hch_supp i) (hch_supp j)
            (hpair (Finset.mem_univ i) (Finset.mem_univ j) hij)
        · simp only [SPFormula.polynomial_mul, hch_poly]
        · change formulaSupp (SPFormula.mul ch) ⊆ (SPFormula.mul args).polynomial.vars
          rw [formulaSupp_mul, SPFormula.polynomial_mul, hvars_eq]
          exact Finset.biUnion_mono fun j _ => hch_supp j
        · simp only [SPFormula.mul, Formula.nodeCount_gate]
          exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => hch_size j) 1
        · change (SPFormula.mul ch).productDepth ≤ (SPFormula.mul args).productDepth
          simp only [SPFormula.productDepth_mul]
          exact Nat.add_le_add_right (Finset.sup_mono_fun fun j _ => hch_pd j) 1

/-- Wrap a leaf in `k` alternating `Σ(Π(...))` layers to obtain a `(ΣΠ)^k Σ` formula of size
`2 * k + 2`. -/
def padLeafFormula [One K] : ℕ → SPFormula K N → SPFormula K N
  | 0, L => SPFormula.add (fun _ : Fin 1 => (1 : K)) (fun _ => L)
  | k + 1, L => SPFormula.add (fun _ : Fin 1 => (1 : K))
      (fun _ => SPFormula.mul (fun _ : Fin 1 => padLeafFormula k L))

/-- Specification of `padLeafFormula`: alternating `(ΣΠ)^k Σ` form, preserved polynomial and
support, syntactic multilinearity, and exact node count `2 * k + 2`. -/
theorem padLeafFormula_spec [CommSemiring K] (k : ℕ) {L : SPFormula K N} (hL : IsLeaf L) :
    IsSigmaPiSigma k (padLeafFormula k L) ∧
      (padLeafFormula k L).polynomial = L.polynomial ∧
      formulaSupp (padLeafFormula k L) = formulaSupp L ∧
      IsSyntacticMultilinear (padLeafFormula k L) ∧
      (padLeafFormula k L).nodeCount = 2 * k + 2 := by
  induction k with
  | zero =>
    have hncL : L.nodeCount = 1 := by
      cases L with
      | input _ => rfl
      | gate op args =>
        cases op with
        | const _ =>
          have hargs : args = Fin.elim0 := funext fun j => j.elim0
          subst hargs; rfl
        | add _ _ => cases hL
        | mul _ => cases hL
    have hsynL : IsSyntacticMultilinear L := by
      cases L with
      | input _ => trivial
      | gate op _ =>
        cases op with
        | const _ => trivial
        | add _ _ => cases hL
        | mul _ => cases hL
    refine ⟨fun _ => hL, by simp [padLeafFormula], by simp [padLeafFormula], fun _ => hsynL, ?_⟩
    simp [padLeafFormula, SPFormula.add, Formula.nodeCount_gate, hncL]
  | succ k ih =>
    obtain ⟨hsig, hpoly, hsupp, hsyn, hnc⟩ := ih
    refine ⟨fun _ => ⟨le_rfl, fun _ => hsig⟩, by simp [padLeafFormula, hpoly],
      by simp [padLeafFormula, hsupp],
      fun _ => ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => hsyn⟩, ?_⟩
    simp [padLeafFormula, SPFormula.add, SPFormula.mul, Formula.nodeCount_gate, hnc]
    omega

/-- Merge a linear combination of `(ΣΠ)^k Σ` formulas into a single `(ΣΠ)^k Σ` formula by
flattening their top sum gates, saving one node per summand. -/
theorem exists_merge_sigmaPiSigma [CommSemiring K] {k m : ℕ}
    (c : Fin m → K) (F : Fin m → SPFormula K N)
    (hF : ∀ j, IsSigmaPiSigma k (F j)) (hsyn : ∀ j, IsSyntacticMultilinear (F j)) :
    ∃ G : SPFormula K N,
      IsSigmaPiSigma k G ∧
      G.polynomial = ∑ j, C (c j) * (F j).polynomial ∧
      formulaSupp G ⊆ Finset.univ.biUnion (fun j => formulaSupp (F j)) ∧
      IsSyntacticMultilinear G ∧
      G.nodeCount ≤ 1 + ∑ j, ((F j).nodeCount - 1) := by
  classical
  have htop : ∀ j : Fin m, ∃ (r : ℕ) (w : Fin r → K) (ch : Fin r → SPFormula K N),
      F j = SPFormula.add w ch := by
    intro j
    have hj := hF j
    cases hFj : F j with
    | input _ => rw [hFj] at hj; cases k <;> cases hj
    | gate op args =>
      rw [hFj] at hj
      cases op with
      | const _ => cases k <;> cases hj
      | mul _ => cases k <;> cases hj
      | add r w => exact ⟨r, w, args, rfl⟩
  choose r w ch hFeq using htop
  let idxType := Σ j : Fin m, Fin (r j)
  let e : Fin (Fintype.card idxType) ≃ idxType := (Fintype.equivFin idxType).symm
  let w' : Fin (Fintype.card idxType) → K := fun a => c (e a).1 * w (e a).1 (e a).2
  let ch' : Fin (Fintype.card idxType) → SPFormula K N := fun a => ch (e a).1 (e a).2
  refine ⟨SPFormula.add w' ch', ?_, ?_, ?_, ?_, ?_⟩
  · cases k with
    | zero =>
      intro a
      have hj := hF (e a).1
      rw [hFeq (e a).1] at hj
      exact hj (e a).2
    | succ k =>
      intro a
      have hj := hF (e a).1
      rw [hFeq (e a).1] at hj
      exact hj (e a).2
  · rw [SPFormula.polynomial_add]
    have hsum1 : ∑ a : Fin (Fintype.card idxType), C (w' a) * (ch' a).polynomial =
        ∑ p : idxType, C (c p.1 * w p.1 p.2) * (ch p.1 p.2).polynomial :=
      e.sum_comp fun p : idxType => C (c p.1 * w p.1 p.2) * (ch p.1 p.2).polynomial
    rw [hsum1, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hFeq j, SPFormula.polynomial_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, mul_assoc]
  · rw [formulaSupp_add]
    intro x hx
    obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨(e a).1, Finset.mem_univ _, ?_⟩
    rw [hFeq (e a).1, formulaSupp_add]
    exact Finset.mem_biUnion.mpr ⟨(e a).2, Finset.mem_univ _, hxa⟩
  · intro a
    have hj := hsyn (e a).1
    rw [hFeq (e a).1] at hj
    exact hj (e a).2
  · rw [SPFormula.add, Formula.nodeCount_gate]
    have hsum1 : ∑ a : Fin (Fintype.card idxType), (ch' a).nodeCount =
        ∑ p : idxType, (ch p.1 p.2).nodeCount :=
      e.sum_comp fun p : idxType => (ch p.1 p.2).nodeCount
    rw [hsum1, Fintype.sum_sigma, add_comm]
    refine Nat.add_le_add_left ?_ 1
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hFeq j, SPFormula.add, Formula.nodeCount_gate]
    simp

/-- **Alternating `(ΣΠ)^k Σ` normalization (RY09 Claim 2.4)**: any formula `F` with
`F.productDepth ≤ k` converts to a `(ΣΠ)^k Σ` formula computing the same polynomial, preserving
syntactic multilinearity and support inclusion, with size at most
`(2 * k + 1) * F.nodeCount + 1`. -/
theorem exists_sigmaPiSigma_of_productDepth_le [CommSemiring K] (F : SPFormula K N)
    (hsyn : IsSyntacticMultilinear F) :
    ∀ k : ℕ, F.productDepth ≤ k →
      ∃ G : SPFormula K N,
        IsSigmaPiSigma k G ∧
        G.polynomial = F.polynomial ∧
        formulaSupp G ⊆ formulaSupp F ∧
        IsSyntacticMultilinear G ∧
        G.nodeCount ≤ (2 * k + 1) * F.nodeCount + 1 := by
  induction F with
  | input i =>
    intro k _
    obtain ⟨hsig, hpoly, hsupp, hsyn', hnc⟩ :=
      padLeafFormula_spec (K := K) k (L := .input i) trivial
    exact ⟨padLeafFormula k (.input i), hsig, hpoly, by rw [hsupp], hsyn', by simp [hnc]⟩
  | gate op args ih =>
    cases op with
    | const a =>
      intro k _
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      obtain ⟨hsig, hpoly, hsupp, hsyn', hnc⟩ :=
        padLeafFormula_spec (K := K) k (L := SPFormula.const a) trivial
      exact ⟨padLeafFormula k (SPFormula.const a), hsig, hpoly, by rw [hsupp], hsyn',
        by simp [hnc]⟩
    | add m c =>
      intro k hk
      change (SPFormula.add c args).productDepth ≤ k at hk
      rw [SPFormula.productDepth_add] at hk
      have harg_pd : ∀ j, SPFormula.productDepth (args j) ≤ k := fun j =>
        (Finset.le_sup (f := fun i => SPFormula.productDepth (args i)) (Finset.mem_univ j)).trans hk
      choose ch hch_sig hch_poly hch_supp hch_syn hch_nc using
        fun j => ih j (hsyn j) k (harg_pd j)
      obtain ⟨G, hGsig, hGpoly, hGsupp, hGsyn, hGnc⟩ :=
        exists_merge_sigmaPiSigma c ch hch_sig hch_syn
      refine ⟨G, hGsig, ?_, ?_, hGsyn, ?_⟩
      · change G.polynomial = (SPFormula.add c args).polynomial
        rw [hGpoly, SPFormula.polynomial_add]
        exact Finset.sum_congr rfl fun j _ => by rw [hch_poly j]
      · refine hGsupp.trans ?_
        change (Finset.univ.biUnion fun j => formulaSupp (ch j)) ⊆
          formulaSupp (SPFormula.add c args)
        rw [formulaSupp_add]
        exact Finset.biUnion_mono fun j _ => hch_supp j
      · have hsum : ∑ j, ((ch j).nodeCount - 1) ≤ ∑ j, (2 * k + 1) * (args j).nodeCount :=
          Finset.sum_le_sum fun j _ => by have := hch_nc j; omega
        rw [← Finset.mul_sum] at hsum
        rw [Formula.nodeCount_gate]
        calc G.nodeCount ≤ 1 + ∑ j, ((ch j).nodeCount - 1) := hGnc
          _ ≤ 1 + (2 * k + 1) * ∑ j, (args j).nodeCount := Nat.add_le_add_left hsum 1
          _ ≤ (2 * k + 1) * ((∑ j, (args j).nodeCount) + 1) + 1 := by
              rw [Nat.mul_add, Nat.mul_one]; omega
    | mul m =>
      intro k hk
      by_cases hm : m = 0
      · subst hm
        obtain ⟨hsig, hpoly, hsupp, hsyn', hnc⟩ :=
          padLeafFormula_spec (K := K) k (L := SPFormula.const (1 : K)) trivial
        refine ⟨padLeafFormula k (SPFormula.const 1), hsig, ?_, by simp [hsupp], hsyn', ?_⟩
        · change (padLeafFormula k (SPFormula.const 1)).polynomial = (SPFormula.mul args).polynomial
          rw [hpoly, SPFormula.polynomial_const, SPFormula.polynomial_mul]
          simp
        · simp only [Formula.nodeCount_gate, Finset.univ_eq_empty,
            Finset.sum_empty, zero_add, hnc]
          omega
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        change (SPFormula.mul args).productDepth ≤ k at hk
        rw [SPFormula.productDepth_mul] at hk
        have hk1 : 1 ≤ k := by omega
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
        have harg_pd : ∀ j, SPFormula.productDepth (args j) ≤ k' := fun j => by
          have h1 :=
            Finset.le_sup (f := fun i => SPFormula.productDepth (args i)) (Finset.mem_univ j)
          omega
        choose ch hch_sig hch_poly hch_supp hch_syn hch_nc using
          fun j => ih j (hsyn.2 j) k' (harg_pd j)
        let G : SPFormula K N :=
          SPFormula.add (fun _ : Fin 1 => (1 : K)) (fun _ => SPFormula.mul ch)
        refine ⟨G, fun _ => ⟨hm1, hch_sig⟩, ?_, ?_, ?_, ?_⟩
        · change G.polynomial = (SPFormula.mul args).polynomial
          simp [G, SPFormula.polynomial_add, SPFormula.polynomial_mul, hch_poly]
        · change formulaSupp G ⊆ formulaSupp (SPFormula.mul args)
          simp only [G, formulaSupp_add, formulaSupp_mul]
          intro x hx
          obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx'
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hch_supp j hxj⟩
        · intro _
          refine ⟨fun i j hij => Disjoint.mono (hch_supp i) (hch_supp j) (hsyn.1 hij), hch_syn⟩
        · have hnc_G : G.nodeCount = (∑ j, (ch j).nodeCount) + 2 := by
            simp [G, SPFormula.add, SPFormula.mul, Formula.nodeCount_gate]
          have hm_le : m ≤ ∑ j, (args j).nodeCount := by
            calc m = ∑ _ : Fin m, 1 := by simp
              _ ≤ ∑ j, (args j).nodeCount :=
                Finset.sum_le_sum fun j _ => Formula.nodeCount_pos (args j)
          have hsum : ∑ j, (ch j).nodeCount ≤
              (2 * k' + 1) * (∑ j, (args j).nodeCount) + m := by
            calc ∑ j, (ch j).nodeCount
                ≤ ∑ j, ((2 * k' + 1) * (args j).nodeCount + 1) :=
                  Finset.sum_le_sum fun j _ => hch_nc j
              _ = (2 * k' + 1) * (∑ j, (args j).nodeCount) + m := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
          rw [hnc_G, Formula.nodeCount_gate]
          nlinarith

/-- **Lemma 3 (`lem:RY-nf-formulas`, Raz–Yehudayoff 2009 Claims 2.3 and 2.4)**: for any
semantically multilinear formula `F` over a field of product-depth at most `Δ` (`Δ ≥ 1`) and size
at most `s`, there is a syntactically multilinear `(ΣΠ)^Δ Σ` formula `F'` of size at most
`(Δ + 1) ^ 2 * s` computing the same polynomial as `F`. -/
theorem exists_syntactic_sigmaPiSigma_of_multilinear_formula [Field K] {Δ s : ℕ} (hΔ : 1 ≤ Δ)
    (F : SPFormula K N) (hml : IsSemMultilinearFormula F) (hpd : F.productDepth ≤ Δ)
    (hs : F.nodeCount ≤ s) :
    ∃ F' : SPFormula K N,
      IsSyntacticMultilinear F' ∧
      IsSigmaPiSigma Δ F' ∧
      F'.polynomial = F.polynomial ∧
      F'.nodeCount ≤ (Δ + 1) ^ 2 * s := by
  obtain ⟨F₁, hF₁_syn, hF₁_poly, -, hF₁_nc, hF₁_pd⟩ :=
    exists_syntactic_of_semMultilinear_formula F hml
  obtain ⟨F', hF'_sig, hF'_poly, -, hF'_syn, hF'_nc⟩ :=
    exists_sigmaPiSigma_of_productDepth_le F₁ hF₁_syn Δ (hF₁_pd.trans hpd)
  have h1 : 1 ≤ s := le_trans (Formula.nodeCount_pos F) hs
  have hnc_le : F'.nodeCount ≤ (Δ + 1) ^ 2 * s := by
    have hle1 : F₁.nodeCount ≤ s := hF₁_nc.trans hs
    have hle2 : (2 * Δ + 1) * F₁.nodeCount + 1 ≤ (2 * Δ + 1) * s + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hle1) 1
    have hsq : (2 * Δ + 1) * s + 1 ≤ (Δ + 1) ^ 2 * s := by
      have hΔ2 : 1 ≤ Δ ^ 2 * s := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      calc (2 * Δ + 1) * s + 1
          ≤ (2 * Δ + 1) * s + Δ ^ 2 * s := Nat.add_le_add_left hΔ2 _
        _ = (2 * Δ + 1 + Δ ^ 2) * s := (Nat.add_mul _ _ _).symm
        _ = (Δ + 1) ^ 2 * s := by ring
    exact (hF'_nc.trans hle2).trans hsq
  exact ⟨F', hF'_syn, hF'_sig, hF'_poly.trans hF₁_poly, hnc_le⟩

end FormulaNormalForm

end Papers.arxiv_1710_05481
