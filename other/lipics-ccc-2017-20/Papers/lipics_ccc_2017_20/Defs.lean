module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Christian Ikenmeyer, Jeroen
   Zuiddam, "On Algebraic Branching Programs of Small Width", lipics-ccc-2017-20, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import PaperLib.Computability.Circuit.AffineBranchingProgram
public import PaperLib.Computability.Circuit.AlgebraicFormula
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Small-Width Algebraic Branching Programs

This module defines the algebraic complexity classes and closure operators studied by
Bringmann, Ikenmeyer, and Zuiddam (LIPIcs CCC 2017, doi:10.4230/LIPIcs.CCC.2017.20):

- `LabelType` (`wst`, `w`, `wPlus`, `g`) restricting `PaperLib.AffineForm` edge labels
  (Definition 5.1 and Section 6).
- `LayeredABP`: layered width-`k` algebraic branching programs over `PaperLib.AffineForm`,
  represented by boundary vectors and a finite sequence of `k × k` layer matrices, together
  with the path-sum equivalence `LayeredABP.evalPoly_eq_sum_paths`.
- `VPe`, `VPk`, `VPkGen`, `VNPe`, `VNPk`, `VNPkGen` over
  `Cslib.Circuits.Arithmetic.PolynomialFamily`.
- `approxClosure` (`\overline{C}`) and `polyApproxClosure` (`\overline{C}^{poly}`)
  (Definition 2.1), using the rational function field `RatFunc F` (`F(ε)`).
- `nondetClosure` (`N(C)`) (Definition 2.2), using `Cslib.Circuits.Arithmetic.booleanSum`,
  together with its closure-operator properties and `nondetClosure_VP_eq_VNP`.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### Edge Label Restrictions (Definition 5.1 & Section 6) -/

/-- Edge label restriction types for algebraic branching programs:
- `wst`: weakest (`H`), single variables or field constants (Definition 5.1);
- `w`: weak (`S`), simple affine linear forms `α * x_i + β` (Definition 5.1);
- `wPlus`: `S⁺`, affine linear forms in at most two variables `α * x_i + β * x_j + γ` (Section 6);
- `g`: general (`L`), arbitrary affine linear forms `∑ α_i * x_i + β` (Definition 5.1). -/
inductive LabelType : Type
  | wst
  | w
  | wPlus
  | g
  deriving DecidableEq, Repr

/-- Order on edge label types: `wst ≤ w ≤ wPlus ≤ g`. -/
@[expose]
def LabelType.rank : LabelType → ℕ
  | .wst => 0
  | .w => 1
  | .wPlus => 2
  | .g => 3

@[simp] theorem LabelType.rank_wst : LabelType.wst.rank = 0 := rfl
@[simp] theorem LabelType.rank_w : LabelType.w.rank = 1 := rfl
@[simp] theorem LabelType.rank_wPlus : LabelType.wPlus.rank = 2 := rfl
@[simp] theorem LabelType.rank_g : LabelType.g.rank = 3 := rfl

/-- Constant affine form `c` with transparent fields. -/
@[expose]
def affineConst {F σ : Type*} [Zero F] (c : F) : AffineForm F σ :=
  ⟨c, 0⟩

/-- Single-variable affine form `X x` with transparent fields. -/
@[expose]
noncomputable def affineVar {F σ : Type*} [Zero F] [One F] (x : σ) : AffineForm F σ :=
  ⟨0, Finsupp.single x 1⟩

@[simp]
theorem affineConst_const {F σ : Type*} [Zero F] (c : F) :
    (affineConst c : AffineForm F σ).const = c := rfl

@[simp]
theorem affineConst_linear {F σ : Type*} [Zero F] (c : F) :
    (affineConst c : AffineForm F σ).linear = 0 := rfl

@[simp]
theorem affineVar_const {F σ : Type*} [Zero F] [One F] (x : σ) :
    (affineVar x : AffineForm F σ).const = 0 := rfl

@[simp]
theorem affineVar_linear {F σ : Type*} [Zero F] [One F] (x : σ) :
    (affineVar x : AffineForm F σ).linear = Finsupp.single x 1 := rfl

@[simp]
theorem toMvPolynomial_affineConst {F σ : Type*} [CommSemiring F] (c : F) :
    (affineConst c : AffineForm F σ).toMvPolynomial = MvPolynomial.C c := by
  simp [affineConst, AffineForm.toMvPolynomial_mk]

@[simp]
theorem toMvPolynomial_affineVar {F σ : Type*} [CommSemiring F] (x : σ) :
    (affineVar x : AffineForm F σ).toMvPolynomial = MvPolynomial.X x := by
  simp [affineVar, AffineForm.toMvPolynomial_mk]

/-- An affine form `L : AffineForm F σ` satisfies edge label restriction `t : LabelType`. -/
@[expose]
def SatisfiesLabel {F σ : Type*} [Zero F] [One F] (t : LabelType) (L : AffineForm F σ) : Prop :=
  match t with
  | .wst => L.linear = 0 ∨ ∃ x : σ, L.const = 0 ∧ L.linear = Finsupp.single x 1
  | .w => L.linear.support.card ≤ 1
  | .wPlus => L.linear.support.card ≤ 2
  | .g => True

theorem satisfiesLabel_wst_iff {F σ : Type*} [Zero F] [One F] {L : AffineForm F σ} :
    SatisfiesLabel .wst L ↔
      L.linear = 0 ∨ ∃ x : σ, L.const = 0 ∧ L.linear = Finsupp.single x 1 := Iff.rfl

theorem satisfiesLabel_w_iff {F σ : Type*} [Zero F] [One F] {L : AffineForm F σ} :
    SatisfiesLabel .w L ↔ L.linear.support.card ≤ 1 := Iff.rfl

theorem satisfiesLabel_wPlus_iff {F σ : Type*} [Zero F] [One F] {L : AffineForm F σ} :
    SatisfiesLabel .wPlus L ↔ L.linear.support.card ≤ 2 := Iff.rfl

@[simp]
theorem satisfiesLabel_g {F σ : Type*} [Zero F] [One F] (L : AffineForm F σ) :
    SatisfiesLabel .g L := trivial

private theorem card_support_single_le_one {F σ : Type*} [Zero F] (x : σ) (a : F) :
    (Finsupp.single x a).support.card ≤ 1 :=
  Finset.card_le_one.2 fun p hp q hq ↦ by
    rw [Finsupp.mem_support_iff] at hp hq
    have hpx : p = x := by
      by_contra h
      exact hp (Finsupp.single_eq_of_ne h)
    have hqx : q = x := by
      by_contra h
      exact hq (Finsupp.single_eq_of_ne h)
    exact hpx.trans hqx.symm

theorem satisfiesLabel_of_rank_le {F σ : Type*} [Zero F] [One F]
    {t₁ t₂ : LabelType} (ht : t₁.rank ≤ t₂.rank) {L : AffineForm F σ}
    (h : SatisfiesLabel t₁ L) : SatisfiesLabel t₂ L := by
  cases t₁ <;> cases t₂ <;> simp [LabelType.rank] at ht
  · exact h
  · rcases h with h0 | ⟨x, _, hlin⟩
    · simp [SatisfiesLabel, h0]
    · simp only [SatisfiesLabel, hlin]
      exact card_support_single_le_one x 1
  · rcases h with h0 | ⟨x, _, hlin⟩
    · simp [SatisfiesLabel, h0]
    · simp only [SatisfiesLabel, hlin]
      exact le_trans (card_support_single_le_one x 1) (by omega)
  · trivial
  · exact h
  · exact le_trans h (by omega)
  · trivial
  · exact h
  · trivial
  · trivial

@[simp]
theorem satisfiesLabel_affineConst {F σ : Type*} [Zero F] [One F] (t : LabelType) (c : F) :
    SatisfiesLabel t (affineConst c : AffineForm F σ) := by
  apply satisfiesLabel_of_rank_le (t₁ := .wst)
  · cases t <;> decide
  · left; rfl

@[simp]
theorem satisfiesLabel_zero {F σ : Type*} [Zero F] [One F] (t : LabelType) :
    SatisfiesLabel t (0 : AffineForm F σ) := by
  apply satisfiesLabel_of_rank_le (t₁ := .wst)
  · cases t <;> decide
  · left; rfl

@[simp]
theorem satisfiesLabel_affineVar {F σ : Type*} [Zero F] [One F] (t : LabelType) (x : σ) :
    SatisfiesLabel t (affineVar x : AffineForm F σ) := by
  apply satisfiesLabel_of_rank_le (t₁ := .wst)
  · cases t <;> decide
  · right; exact ⟨x, rfl, rfl⟩

/-! ### Layered Width-k Algebraic Branching Programs -/

/-- A layered width-`k` algebraic branching program with `length` internal matrix layers.
Its vertices lie in `length + 1` layers of cardinality `k` (plus source `s` and sink `t`),
with edge labels `src` from `s` to layer `0`, `layers i` from layer `i` to layer `i + 1`,
and `snk` from layer `length` to `t`. -/
@[ext]
structure LayeredABP (F σ : Type*) [Zero F] (k : ℕ) where
  /-- Number of transition layers between internal vertex layers. -/
  length : ℕ
  /-- Edge labels from the source `s` to layer `0`. -/
  src : Fin k → AffineForm F σ
  /-- Transition matrix of edge labels from layer `i` to layer `i + 1`. -/
  layers : Fin length → Matrix (Fin k) (Fin k) (AffineForm F σ)
  /-- Edge labels from layer `length` to the sink `t`. -/
  snk : Fin k → AffineForm F σ

namespace LayeredABP

/-- Total vertex count of a layered width-`k` ABP: source, sink, and `length + 1` layers of
size `k`. -/
@[expose]
def size {F σ : Type*} [Zero F] {k : ℕ} (B : LayeredABP F σ k) : ℕ :=
  k * (B.length + 1) + 2

/-- Product of `m` matrices `M 0 * M 1 * ... * M (m - 1)` in left-to-right order. -/
@[expose]
def matProd {R : Type*} [Semiring R] {k : ℕ} :
    ∀ {m : ℕ}, (Fin m → Matrix (Fin k) (Fin k) R) → Matrix (Fin k) (Fin k) R
  | 0, _ => 1
  | _ + 1, M => M 0 * matProd (fun i ↦ M i.succ)

@[simp]
theorem matProd_zero {R : Type*} [Semiring R] {k : ℕ}
    (M : Fin 0 → Matrix (Fin k) (Fin k) R) : matProd M = 1 := rfl

@[simp]
theorem matProd_succ {R : Type*} [Semiring R] {k m : ℕ}
    (M : Fin (m + 1) → Matrix (Fin k) (Fin k) R) :
    matProd M = M 0 * matProd (fun i ↦ M i.succ) := rfl

theorem matProd_succ_last {R : Type*} [Semiring R] {k m : ℕ}
    (M : Fin (m + 1) → Matrix (Fin k) (Fin k) R) :
    matProd M = matProd (fun i : Fin m ↦ M i.castSucc) * M (Fin.last m) := by
  induction m with
  | zero =>
    rw [matProd_succ, matProd_zero, matProd_zero, Matrix.mul_one, Matrix.one_mul]
    rfl
  | succ m ih =>
    rw [matProd_succ, ih (fun i ↦ M i.succ), matProd_succ, Matrix.mul_assoc]
    rfl

/-- Matrix-product polynomial of a single transition layer. -/
@[expose]
noncomputable def layerMatrix {F σ : Type*} [CommSemiring F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (AffineForm F σ)) :
    Matrix (Fin k) (Fin k) (MvPolynomial σ F) :=
  M.map AffineForm.toMvPolynomial

@[simp]
theorem layerMatrix_apply {F σ : Type*} [CommSemiring F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (AffineForm F σ)) (i j : Fin k) :
    layerMatrix M i j = (M i j).toMvPolynomial := rfl

/-- Multivariate polynomial computed by a layered width-`k` ABP. -/
@[expose]
noncomputable def evalPoly {F σ : Type*} [CommSemiring F] {k : ℕ}
    (B : LayeredABP F σ k) : MvPolynomial σ F :=
  dotProduct (fun i ↦ (B.src i).toMvPolynomial)
    ((matProd (fun l ↦ layerMatrix (B.layers l))).mulVec
      (fun j ↦ (B.snk j).toMvPolynomial))

theorem evalPoly_eq {F σ : Type*} [CommSemiring F] {k : ℕ}
    (B : LayeredABP F σ k) :
    B.evalPoly =
      dotProduct (fun i ↦ (B.src i).toMvPolynomial)
        ((matProd (fun l ↦ layerMatrix (B.layers l))).mulVec
          (fun j ↦ (B.snk j).toMvPolynomial)) := rfl

/-- Entrywise expansion of `matProd` as a sum over layered vertex paths. -/
theorem matProd_apply_eq_sum_paths {R : Type*} [CommSemiring R] {k m : ℕ}
    (M : Fin m → Matrix (Fin k) (Fin k) R) (a b : Fin k) :
    matProd M a b =
      ∑ p : Fin (m + 1) → Fin k,
        if p 0 = a ∧ p (Fin.last m) = b then
          ∏ i : Fin m, M i (p i.castSucc) (p i.succ)
        else 0 := by
  induction m generalizing a with
  | zero =>
    rw [matProd_zero]
    let e : (Fin 1 → Fin k) ≃ Fin k := Equiv.funUnique (Fin 1) (Fin k)
    rw [← Equiv.sum_comp e.symm]
    simp only [e, Fin.last_zero, Equiv.funUnique_symm_apply,
      Finset.univ_eq_empty, Finset.prod_empty, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · rw [ite_eq_right hab]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hab rfl
  | succ m ih =>
    rw [matProd_succ, Matrix.mul_apply]
    simp_rw [ih (fun i ↦ M i.succ), Finset.mul_sum]
    let e : (Fin (m + 2) → Fin k) ≃ Fin k × (Fin (m + 1) → Fin k) :=
      { toFun := fun p ↦ (p 0, fun i ↦ p i.succ)
        invFun := fun ⟨u, q⟩ ↦ Fin.cons (α := fun _ ↦ Fin k) u q
        left_inv := fun p ↦ by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨u, q⟩ ↦ by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hfirst :
        ∑ x : Fin k, ∑ q : Fin (m + 1) → Fin k,
          (if Fin.cons (α := fun _ ↦ Fin k) x q 0 = a ∧
              Fin.cons (α := fun _ ↦ Fin k) x q (Fin.last (m + 1)) = b then
            ∏ i : Fin (m + 1),
              M i (Fin.cons (α := fun _ ↦ Fin k) x q i.castSucc)
                  (Fin.cons (α := fun _ ↦ Fin k) x q i.succ)
          else 0) =
        ∑ q : Fin (m + 1) → Fin k,
          if q (Fin.last m) = b then
            M 0 a (q 0) * ∏ i : Fin m, M i.succ (q i.castSucc) (q i.succ)
          else 0 := by
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, true_and,
          Fin.prod_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ]
      · intro x _ hxa
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [hxa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [show (∑ x : Fin k, ∑ y : Fin (m + 1) → Fin k,
          if e.symm (x, y) 0 = a ∧ e.symm (x, y) (Fin.last (m + 1)) = b then
            ∏ i : Fin (m + 1), M i (e.symm (x, y) i.castSucc) (e.symm (x, y) i.succ)
          else 0) = _ from hfirst]
    have hpart :
        ∑ c : Fin k, ∑ q : Fin (m + 1) → Fin k,
          M 0 a c * (if q 0 = c ∧ q (Fin.last m) = b then
            ∏ i : Fin m, M i.succ (q i.castSucc) (q i.succ) else 0) =
        ∑ q : Fin (m + 1) → Fin k,
          if q (Fin.last m) = b then
            M 0 a (q 0) * ∏ i : Fin m, M i.succ (q i.castSucc) (q i.succ)
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single (q 0)]
      · by_cases h : q (Fin.last m) = b
        · simp [h]
        · simp [h]
      · intro c _ hcq
        have hne : ¬ (q 0 = c ∧ q (Fin.last m) = b) := fun h ↦ hcq h.1.symm
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hpart

/-- Path-sum characterization of `LayeredABP.evalPoly`: `B.evalPoly` is the sum over all
`s`-`t` paths `(p 0, ..., p B.length)` of the product of edge labels along the path. -/
theorem evalPoly_eq_sum_paths {F σ : Type*} [CommSemiring F] {k : ℕ}
    (B : LayeredABP F σ k) :
    B.evalPoly =
      ∑ p : Fin (B.length + 1) → Fin k,
        (B.src (p 0)).toMvPolynomial *
        (∏ i : Fin B.length, (B.layers i (p i.castSucc) (p i.succ)).toMvPolynomial) *
        (B.snk (p (Fin.last B.length))).toMvPolynomial := by
  unfold evalPoly
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
    matProd_apply_eq_sum_paths, layerMatrix, Matrix.map_apply]
  have h2 :
      ∑ a : Fin k, ∑ b : Fin k, ∑ p : Fin (B.length + 1) → Fin k,
        (B.src a).toMvPolynomial *
          ((if p 0 = a ∧ p (Fin.last B.length) = b then
              ∏ i : Fin B.length, (B.layers i (p i.castSucc) (p i.succ)).toMvPolynomial
            else 0) * (B.snk b).toMvPolynomial) =
      ∑ p : Fin (B.length + 1) → Fin k, ∑ a : Fin k, ∑ b : Fin k,
        (B.src a).toMvPolynomial *
          ((if p 0 = a ∧ p (Fin.last B.length) = b then
              ∏ i : Fin B.length, (B.layers i (p i.castSucc) (p i.succ)).toMvPolynomial
            else 0) * (B.snk b).toMvPolynomial) := by
    calc _ = ∑ a : Fin k, ∑ p : Fin (B.length + 1) → Fin k, ∑ b : Fin k, _ :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ p : Fin (B.length + 1) → Fin k, ∑ a : Fin k, ∑ b : Fin k, _ := Finset.sum_comm
  rw [h2]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single (p 0)]
  · rw [Finset.sum_eq_single (p (Fin.last B.length))]
    · simp [mul_assoc]
    · intro b _ hb
      have hne : ¬ (p 0 = p 0 ∧ p (Fin.last B.length) = b) := fun h ↦ hb h.2.symm
      rw [ite_eq_right hne, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : ¬ (p 0 = a ∧ p (Fin.last B.length) = b) := fun h ↦ ha h.1.symm
    rw [ite_eq_right hne, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every edge label of `B` satisfies restriction `t : LabelType`. -/
@[expose]
def HasLabelType {F σ : Type*} [Zero F] [One F] {k : ℕ} (t : LabelType)
    (B : LayeredABP F σ k) : Prop :=
  (∀ i, SatisfiesLabel t (B.src i)) ∧
  (∀ l i j, SatisfiesLabel t (B.layers l i j)) ∧
  (∀ j, SatisfiesLabel t (B.snk j))

theorem hasLabelType_iff {F σ : Type*} [Zero F] [One F] {k : ℕ} {t : LabelType}
    {B : LayeredABP F σ k} :
    B.HasLabelType t ↔
      (∀ i, SatisfiesLabel t (B.src i)) ∧
      (∀ l i j, SatisfiesLabel t (B.layers l i j)) ∧
      (∀ j, SatisfiesLabel t (B.snk j)) := Iff.rfl

theorem HasLabelType.mono {F σ : Type*} [Zero F] [One F] {k : ℕ}
    {t₁ t₂ : LabelType} (ht : t₁.rank ≤ t₂.rank) {B : LayeredABP F σ k}
    (hB : B.HasLabelType t₁) : B.HasLabelType t₂ :=
  ⟨fun i ↦ satisfiesLabel_of_rank_le ht (hB.1 i),
   fun l i j ↦ satisfiesLabel_of_rank_le ht (hB.2.1 l i j),
   fun j ↦ satisfiesLabel_of_rank_le ht (hB.2.2 j)⟩

/-- Boundary vectors `src` and `snk` have constant entries (`Γ_k ∈ F^{1×k}`, `Γ_1 ∈ F^{k×1}`). -/
@[expose]
def HasConstBoundary {F σ : Type*} [Zero F] {k : ℕ} (B : LayeredABP F σ k) : Prop :=
  (∀ i, (B.src i).linear = 0) ∧ (∀ j, (B.snk j).linear = 0)

theorem hasConstBoundary_iff {F σ : Type*} [Zero F] {k : ℕ} {B : LayeredABP F σ k} :
    B.HasConstBoundary ↔ (∀ i, (B.src i).linear = 0) ∧ (∀ j, (B.snk j).linear = 0) := Iff.rfl

theorem evalPoly_width_one {F σ : Type*} [CommSemiring F] (B : LayeredABP F σ 1) :
    B.evalPoly =
      (B.src 0).toMvPolynomial *
        (∏ l : Fin B.length, (B.layers l 0 0).toMvPolynomial) *
        (B.snk 0).toMvPolynomial := by
  rw [evalPoly_eq_sum_paths]
  simp

end LayeredABP

/-! ### Algebraic Complexity Classes: `VP_e`, `VP_k^*`, `VP`, `VNP` -/

/-- `VPe F`: families of polynomials in polynomially many variables computable by fan-in-2
arithmetic formulas (`PaperLib.AlgebraicFormula`) of polynomially bounded leaf size. -/
@[expose]
def VPe (F : Type u) [Field F] : Set (PolynomialFamily F) :=
  { f | PolynomiallyBounded f.vars ∧
        ∃ (s : ℕ → ℕ), PolynomiallyBounded s ∧
          ∀ n, ∃ φ : AlgebraicFormula F (Fin (f.vars n)),
            φ.leafSize ≤ s n ∧ φ.toMvPolynomial = f.poly n }

theorem mem_VPe_iff {F : Type u} [Field F] {f : PolynomialFamily F} :
    f ∈ VPe F ↔
      PolynomiallyBounded f.vars ∧
      ∃ (s : ℕ → ℕ), PolynomiallyBounded s ∧
        ∀ n, ∃ φ : AlgebraicFormula F (Fin (f.vars n)),
          φ.leafSize ≤ s n ∧ φ.toMvPolynomial = f.poly n := Iff.rfl

/-- **Section 1 (`VP_s`)**: families of polynomials in polynomially many variables computable by
polynomially sized algebraic branching programs (`PaperLib.AlgebraicBranchingProgram`). -/
@[expose]
def VPs (F : Type u) [Field F] : Set (PolynomialFamily F) :=
  { f | PolynomiallyBounded f.vars ∧
        ∃ (s : ℕ → ℕ), PolynomiallyBounded s ∧
          ∀ n, ∃ B : AlgebraicBranchingProgram F (Fin (f.vars n)),
            B.edgeSize ≤ s n ∧ B.toMvPolynomial = f.poly n }

theorem mem_VPs_iff {F : Type u} [Field F] {f : PolynomialFamily F} :
    f ∈ VPs F ↔
      PolynomiallyBounded f.vars ∧
      ∃ (s : ℕ → ℕ), PolynomiallyBounded s ∧
        ∀ n, ∃ B : AlgebraicBranchingProgram F (Fin (f.vars n)),
          B.edgeSize ≤ s n ∧ B.toMvPolynomial = f.poly n := Iff.rfl

/-- **Valiant (1979), Section 1**: `VPe F ⊆ VPs F`. -/
theorem VPe_subset_VPs (F : Type u) [Field F] : VPe F ⊆ VPs F := by
  rintro f ⟨hv, s, hs, hφ⟩
  refine ⟨hv, s, hs, fun n ↦ ?_⟩
  obtain ⟨φ, hle, heq⟩ := hφ n
  exact ⟨AlgebraicBranchingProgram.ofFormula φ,
    (AlgebraicBranchingProgram.edgeSize_ofFormula_le φ).trans hle,
    (AlgebraicBranchingProgram.toMvPolynomial_ofFormula φ).trans heq⟩

/-- `VPk k t F`: families of polynomials in polynomially many variables computable by
polynomial-size width-`k` `t`-ABPs (Definition 5.1). -/
@[expose]
def VPk (k : ℕ) (t : LabelType) (F : Type u) [Field F] : Set (PolynomialFamily F) :=
  { f | PolynomiallyBounded f.vars ∧
        ∃ (L : ℕ → ℕ), PolynomiallyBounded L ∧
          ∀ n, ∃ B : LayeredABP F (Fin (f.vars n)) k,
            B.HasLabelType t ∧ B.length ≤ L n ∧ B.evalPoly = f.poly n }

theorem mem_VPk_iff {k : ℕ} {t : LabelType} {F : Type u} [Field F] {f : PolynomialFamily F} :
    f ∈ VPk k t F ↔
      PolynomiallyBounded f.vars ∧
      ∃ (L : ℕ → ℕ), PolynomiallyBounded L ∧
        ∀ n, ∃ B : LayeredABP F (Fin (f.vars n)) k,
          B.HasLabelType t ∧ B.length ≤ L n ∧ B.evalPoly = f.poly n := Iff.rfl

/-- `VPkGen k F` (`VP_k`): width-`k` general ABPs (`t = .g`). -/
abbrev VPkGen (k : ℕ) (F : Type u) [Field F] : Set (PolynomialFamily F) :=
  VPk k .g F

theorem VPk_mono_label {k : ℕ} {t₁ t₂ : LabelType} (ht : t₁.rank ≤ t₂.rank)
    (F : Type u) [Field F] : VPk k t₁ F ⊆ VPk k t₂ F := by
  rintro f ⟨hv, L, hL, hB⟩
  refine ⟨hv, L, hL, fun n ↦ ?_⟩
  obtain ⟨B, hBt, hlen, hev⟩ := hB n
  exact ⟨B, hBt.mono ht, hlen, hev⟩

theorem VPk_mono_width {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : LabelType)
    (F : Type u) [Field F] : VPk k₁ t F ⊆ VPk k₂ t F := by
  rintro f ⟨hv, L, hL, hB⟩
  refine ⟨hv, L, hL, fun n ↦ ?_⟩
  obtain ⟨B, hBt, hlen, hev⟩ := hB n
  let B' : LayeredABP F (Fin (f.vars n)) k₂ :=
    { length := B.length
      src := fun i ↦ if h : i.val < k₁ then B.src ⟨i.val, h⟩ else 0
      layers := fun l i j ↦
        if hi : i.val < k₁ then
          if hj : j.val < k₁ then B.layers l ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else 0
      snk := fun j ↦ if h : j.val < k₁ then B.snk ⟨j.val, h⟩ else 0 }
  refine ⟨B', ?_, hlen, ?_⟩
  · refine ⟨fun i ↦ ?_, fun l i j ↦ ?_, fun j ↦ ?_⟩
    · dsimp [B']; split_ifs with h
      · exact hBt.1 ⟨i.val, h⟩
      · exact satisfiesLabel_zero t
    · dsimp [B']; split_ifs with hi hj
      · exact hBt.2.1 l ⟨i.val, hi⟩ ⟨j.val, hj⟩
      · exact satisfiesLabel_zero t
      · exact satisfiesLabel_zero t
    · dsimp [B']; split_ifs with h
      · exact hBt.2.2 ⟨j.val, h⟩
      · exact satisfiesLabel_zero t
  · rw [← hev, B'.evalPoly_eq_sum_paths, B.evalPoly_eq_sum_paths]
    let emb : (Fin (B.length + 1) → Fin k₁) ↪ (Fin (B.length + 1) → Fin k₂) :=
      ⟨fun p i ↦ Fin.castLE hk (p i), fun p₁ p₂ h ↦ by
        funext i
        have := congrFun h i
        exact Fin.ext (by simpa using congrArg Fin.val this)⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hemb : ∀ i, (emb p i).val = (p i).val := fun _ ↦ rfl
      have hsrc : B'.src (emb p 0) = B.src (p 0) := by
        simp [B', hemb, (p 0).isLt]
      have hsnk : B'.snk (emb p (Fin.last B.length)) = B.snk (p (Fin.last B.length)) := by
        simp [B', hemb, (p (Fin.last B.length)).isLt]
      have hlay : ∀ i : Fin B.length,
          B'.layers i (emb p i.castSucc) (emb p i.succ) = B.layers i (p i.castSucc) (p i.succ) := by
        intro i
        simp [B', hemb, (p i.castSucc).isLt, (p i.succ).isLt]
      change (B'.src (emb p 0)).toMvPolynomial *
          (∏ i : Fin B.length, (B'.layers i (emb p i.castSucc) (emb p i.succ)).toMvPolynomial) *
          (B'.snk (emb p (Fin.last B.length))).toMvPolynomial = _
      rw [hsrc, hsnk]
      simp_rw [hlay]
    · intro p _ hp
      have hbad : ∃ i : Fin (B.length + 1), ¬ (p i).val < k₁ := by
        by_contra hall
        push Not at hall
        apply hp
        rw [Finset.mem_map]
        exact ⟨fun i ↦ ⟨(p i).val, hall i⟩, Finset.mem_univ _, by funext i; ext; rfl⟩
      obtain ⟨i, hi⟩ := hbad
      by_cases h0 : i = 0
      · subst h0
        have : B'.src (p 0) = 0 := by simp [B', hi]
        rw [this, AffineForm.toMvPolynomial_zero, zero_mul, zero_mul]
      · have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun hv ↦ h0 (Fin.ext hv))
        let j : Fin B.length := ⟨i.val - 1, by omega⟩
        have hj : j.succ = i := Fin.ext (by simp [j]; omega)
        have hzero : (B'.layers j (p j.castSucc) (p j.succ)).toMvPolynomial = 0 := by
          rw [hj]
          have : B'.layers j (p j.castSucc) (p i) = 0 := by simp [B', hi]
          rw [this, AffineForm.toMvPolynomial_zero]
        have hprod :
            ∏ l : Fin B.length, (B'.layers l (p l.castSucc) (p l.succ)).toMvPolynomial = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hzero
        change (B'.src (p 0)).toMvPolynomial *
            (∏ l : Fin B.length, (B'.layers l (p l.castSucc) (p l.succ)).toMvPolynomial) *
            (B'.snk (p (Fin.last B.length))).toMvPolynomial = 0
        rw [hprod, mul_zero, zero_mul]

/-! ### Definition 2.1: Approximation Closure and Poly-Approximation Closure -/

/-- The formal approximation parameter `ε` in the rational function field `RatFunc F` (`F(ε)`). -/
@[expose]
noncomputable def eps (F : Type u) [Field F] : RatFunc F :=
  algebraMap (Polynomial F) (RatFunc F) Polynomial.X

theorem eps_eq (F : Type u) [Field F] :
    eps F = algebraMap (Polynomial F) (RatFunc F) Polynomial.X := rfl

theorem eps_ne_zero (F : Type u) [Field F] : eps F ≠ 0 := by
  unfold eps
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))]
  exact Polynomial.X_ne_zero

/-- `ApproxPoly f e g` asserts that `g ∈ F(ε)[x₁, ..., xₙ]` has the form
`f(x) + ε * f₁(x) + ... + ε^e * f_e(x)` with each `f_i ∈ F[x₁, ..., xₙ]`. -/
@[expose]
def ApproxPoly {F : Type u} [Field F] {n : ℕ} (f : MvPolynomial (Fin n) F) (e : ℕ)
    (g : MvPolynomial (Fin n) (RatFunc F)) : Prop :=
  ∃ cs : Fin (e + 1) → MvPolynomial (Fin n) F,
    cs 0 = f ∧
    g = ∑ i : Fin (e + 1),
      MvPolynomial.C (eps F ^ i.val) *
        MvPolynomial.map (algebraMap F (RatFunc F)) (cs i)

theorem approxPoly_iff {F : Type u} [Field F] {n : ℕ} {f : MvPolynomial (Fin n) F} {e : ℕ}
    {g : MvPolynomial (Fin n) (RatFunc F)} :
    ApproxPoly f e g ↔
      ∃ cs : Fin (e + 1) → MvPolynomial (Fin n) F,
        cs 0 = f ∧
        g = ∑ i : Fin (e + 1),
          MvPolynomial.C (eps F ^ i.val) *
            MvPolynomial.map (algebraMap F (RatFunc F)) (cs i) := Iff.rfl

theorem approxPoly_self {F : Type u} [Field F] {n : ℕ} (f : MvPolynomial (Fin n) F) :
    ApproxPoly f 0 (MvPolynomial.map (algebraMap F (RatFunc F)) f) :=
  ⟨fun _ ↦ f, rfl, by simp⟩

theorem ApproxPoly.mono {F : Type u} [Field F] {n : ℕ} {f : MvPolynomial (Fin n) F}
    {e₁ e₂ : ℕ} (he : e₁ ≤ e₂) {g : MvPolynomial (Fin n) (RatFunc F)}
    (h : ApproxPoly f e₁ g) : ApproxPoly f e₂ g := by
  obtain ⟨cs, h0, hg⟩ := h
  refine ⟨fun i ↦ if hi : i.val < e₁ + 1 then cs ⟨i.val, hi⟩ else 0, ?_, ?_⟩
  · simp [h0]
  · rw [hg]
    symm
    rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin (e₁ + 1))).map
      (Fin.castLEEmb (Nat.add_le_add_right he 1))) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    · intro i _ hi
      have hge : ¬ i.val < e₁ + 1 := by
        intro hlt
        apply hi
        rw [Finset.mem_map]
        exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
      simp [hge]

/-- **Definition 2.1 (Approximation closure `C̄`)**: a family `(f_n)` over `F` is in
`approxClosure C F` iff there exist error degrees `e : ℕ → ℕ` and a family
`g ∈ C (RatFunc F)` with `g.vars = f.vars` and `ApproxPoly (f.poly n) (e n) (g.poly n)`
for all `n`. -/
@[expose]
def approxClosure (C : ∀ (K : Type u) [Field K], Set (PolynomialFamily K))
    (F : Type u) [Field F] : Set (PolynomialFamily F) :=
  { f | ∃ (e : ℕ → ℕ) (g : PolynomialFamily (RatFunc F)),
          g ∈ C (RatFunc F) ∧
          ∃ hv : ∀ n, g.vars n = f.vars n,
            ∀ n, ApproxPoly (f.poly n) (e n) (MvPolynomial.rename (Fin.cast (hv n)) (g.poly n)) }

theorem mem_approxClosure_iff {C : ∀ (K : Type u) [Field K], Set (PolynomialFamily K)}
    {F : Type u} [Field F] {f : PolynomialFamily F} :
    f ∈ approxClosure C F ↔
      ∃ (e : ℕ → ℕ) (g : PolynomialFamily (RatFunc F)),
        g ∈ C (RatFunc F) ∧
        ∃ hv : ∀ n, g.vars n = f.vars n,
          ∀ n, ApproxPoly (f.poly n) (e n) (MvPolynomial.rename (Fin.cast (hv n)) (g.poly n)) :=
  Iff.rfl

/-- **Definition 2.1 (Poly-approximation closure `C̄^{poly}`)**: same as `approxClosure`,
with the additional requirement `PolynomiallyBounded e`. -/
@[expose]
def polyApproxClosure (C : ∀ (K : Type u) [Field K], Set (PolynomialFamily K))
    (F : Type u) [Field F] : Set (PolynomialFamily F) :=
  { f | ∃ (e : ℕ → ℕ) (g : PolynomialFamily (RatFunc F)),
          PolynomiallyBounded e ∧
          g ∈ C (RatFunc F) ∧
          ∃ hv : ∀ n, g.vars n = f.vars n,
            ∀ n, ApproxPoly (f.poly n) (e n) (MvPolynomial.rename (Fin.cast (hv n)) (g.poly n)) }

theorem mem_polyApproxClosure_iff {C : ∀ (K : Type u) [Field K], Set (PolynomialFamily K)}
    {F : Type u} [Field F] {f : PolynomialFamily F} :
    f ∈ polyApproxClosure C F ↔
      ∃ (e : ℕ → ℕ) (g : PolynomialFamily (RatFunc F)),
        PolynomiallyBounded e ∧
        g ∈ C (RatFunc F) ∧
        ∃ hv : ∀ n, g.vars n = f.vars n,
          ∀ n, ApproxPoly (f.poly n) (e n) (MvPolynomial.rename (Fin.cast (hv n)) (g.poly n)) :=
  Iff.rfl

theorem polyApproxClosure_subset_approxClosure
    (C : ∀ (K : Type u) [Field K], Set (PolynomialFamily K))
    (F : Type u) [Field F] :
    polyApproxClosure C F ⊆ approxClosure C F := by
  rintro f ⟨e, g, _, hg, hv, happ⟩
  exact ⟨e, g, hg, hv, happ⟩

theorem approxClosure_mono
    {C₁ C₂ : ∀ (K : Type u) [Field K], Set (PolynomialFamily K)}
    (hC : ∀ (K : Type u) [Field K], C₁ K ⊆ C₂ K)
    (F : Type u) [Field F] :
    approxClosure C₁ F ⊆ approxClosure C₂ F := by
  rintro f ⟨e, g, hg, hv, happ⟩
  exact ⟨e, g, hC (RatFunc F) hg, hv, happ⟩

theorem polyApproxClosure_mono
    {C₁ C₂ : ∀ (K : Type u) [Field K], Set (PolynomialFamily K)}
    (hC : ∀ (K : Type u) [Field K], C₁ K ⊆ C₂ K)
    (F : Type u) [Field F] :
    polyApproxClosure C₁ F ⊆ polyApproxClosure C₂ F := by
  rintro f ⟨e, g, he, hg, hv, happ⟩
  exact ⟨e, g, he, hC (RatFunc F) hg, hv, happ⟩

/-! ### Definition 2.2: Nondeterminism Closure `N(C)` -/

/-- **Definition 2.2 (Nondeterminism closure `N(C)`)**: `(f_n) ∈ nondetClosure C` iff there
exist `g ∈ C` and polynomially bounded `p, q : ℕ → ℕ` such that for each `n`,
`g.vars (q n) = f.vars n + p n` and
`f.poly n = booleanSum (p n) (MvPolynomial.rename (Fin.cast (hv n)) (g.poly (q n)))`. -/
@[expose]
def nondetClosure {F : Type u} [CommSemiring F]
    (C : Set (PolynomialFamily F)) : Set (PolynomialFamily F) :=
  { f | ∃ (g : PolynomialFamily F) (p q : ℕ → ℕ),
          g ∈ C ∧ PolynomiallyBounded p ∧ PolynomiallyBounded q ∧
          ∃ hv : ∀ n, g.vars (q n) = f.vars n + p n,
            ∀ n, f.poly n =
              booleanSum (p n) (MvPolynomial.rename (Fin.cast (hv n)) (g.poly (q n))) }

theorem mem_nondetClosure_iff {F : Type u} [CommSemiring F]
    {C : Set (PolynomialFamily F)} {f : PolynomialFamily F} :
    f ∈ nondetClosure C ↔
      ∃ (g : PolynomialFamily F) (p q : ℕ → ℕ),
        g ∈ C ∧ PolynomiallyBounded p ∧ PolynomiallyBounded q ∧
        ∃ hv : ∀ n, g.vars (q n) = f.vars n + p n,
          ∀ n, f.poly n =
            booleanSum (p n) (MvPolynomial.rename (Fin.cast (hv n)) (g.poly (q n))) :=
  Iff.rfl

/-- `VNPe F := N(VPe F)`. -/
abbrev VNPe (F : Type u) [Field F] : Set (PolynomialFamily F) :=
  nondetClosure (VPe F)

/-- `VNPk k t F := N(VPk k t F)` (`VNP_k^*`). -/
abbrev VNPk (k : ℕ) (t : LabelType) (F : Type u) [Field F] : Set (PolynomialFamily F) :=
  nondetClosure (VPk k t F)

/-- `VNPkGen k F := VNPk k .g F` (`VNP_k`). -/
abbrev VNPkGen (k : ℕ) (F : Type u) [Field F] : Set (PolynomialFamily F) :=
  VNPk k .g F

theorem subset_nondetClosure {F : Type u} [CommSemiring F]
    (C : Set (PolynomialFamily F)) : C ⊆ nondetClosure C := by
  intro f hf
  refine ⟨f, fun _ ↦ 0, id, hf, PolynomiallyBounded.const 0, PolynomiallyBounded.id,
    fun _ ↦ rfl, fun n ↦ ?_⟩
  simp

theorem nondetClosure_mono {F : Type u} [CommSemiring F]
    {C₁ C₂ : Set (PolynomialFamily F)} (h : C₁ ⊆ C₂) :
    nondetClosure C₁ ⊆ nondetClosure C₂ := by
  rintro f ⟨g, p, q, hg, hp, hq, hv, heq⟩
  exact ⟨g, p, q, h hg, hp, hq, hv, heq⟩

/-- Nested `booleanSum` collapses into a single `booleanSum` over `p₁ + p₂` variables. -/
theorem booleanSum_booleanSum {F : Type u} [CommSemiring F] {n p₁ p₂ : ℕ}
    (P : MvPolynomial (Fin (n + p₁ + p₂)) F) :
    booleanSum p₁ (booleanSum p₂ P) =
      booleanSum (p₁ + p₂) (MvPolynomial.rename (Fin.cast (Nat.add_assoc n p₁ p₂)) P) := by
  unfold booleanSum
  simp_rw [map_sum]
  let e : (Fin p₁ → Bool) × (Fin p₂ → Bool) ≃ (Fin (p₁ + p₂) → Bool) :=
    { toFun := fun ⟨e₁, e₂⟩ ↦ Fin.append e₁ e₂
      invFun := fun e ↦ (fun i ↦ e (Fin.castAdd p₂ i), fun j ↦ e (Fin.natAdd p₁ j))
      left_inv := fun ⟨e₁, e₂⟩ ↦ by
        ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun e ↦ by
        funext i
        induction i using Fin.addCases with
        | left i => simp [Fin.append_left]
        | right j => simp [Fin.append_right] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
  rw [projection_projection]
  change (projection _ : _ →ₐ[F] _) P =
    ((projection _).comp (MvPolynomial.rename (Fin.cast (Nat.add_assoc n p₁ p₂)))) P
  congr 1
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, rename_X, projection_X]
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      have hidx : Fin.cast (Nat.add_assoc n p₁ p₂) (Fin.castAdd p₂ (Fin.castAdd p₁ i)) =
          Fin.castAdd (p₁ + p₂) i := by ext; rfl
      rw [hidx]
      simp [booleanAssignment, Fin.append_left, e]
    | right j =>
      have hidx : Fin.cast (Nat.add_assoc n p₁ p₂) (Fin.castAdd p₂ (Fin.natAdd n j)) =
          Fin.natAdd n (Fin.castAdd p₂ j) := by ext; simp
      rw [hidx]
      simp [booleanAssignment, Fin.append_left, Fin.append_right, e]
  | right j =>
    have hidx : Fin.cast (Nat.add_assoc n p₁ p₂) (Fin.natAdd (n + p₁) j) =
        Fin.natAdd n (Fin.natAdd p₁ j) := by ext; simp [Nat.add_assoc]
    rw [hidx]
    simp [booleanAssignment, Fin.append_right, e]

/-- `booleanSum` commutes with `MvPolynomial.rename (Fin.cast _)`. -/
theorem rename_cast_booleanSum {F : Type u} [CommSemiring F] {a b p : ℕ} (h : a = b)
    (P : MvPolynomial (Fin (a + p)) F) :
    MvPolynomial.rename (Fin.cast h) (booleanSum p P) =
      booleanSum p (MvPolynomial.rename (Fin.cast (by rw [h])) P) := by
  subst h
  simp

/-- **Remark in Definition 2.2**: `C ↦ N(C)` is idempotent (`N(N(C)) = N(C)`), hence a
closure operator together with `subset_nondetClosure` and `nondetClosure_mono`. -/
theorem nondetClosure_idempotent {F : Type u} [CommSemiring F]
    (C : Set (PolynomialFamily F)) :
    nondetClosure (nondetClosure C) = nondetClosure C := by
  refine Set.Subset.antisymm ?_ (subset_nondetClosure _)
  rintro f ⟨g, p₁, q₁, ⟨h, p₂, q₂, hh, hp₂, hq₂, hv₂, heq₂⟩, hp₁, hq₁, hv₁, heq₁⟩
  refine ⟨h, fun n ↦ p₁ n + p₂ (q₁ n), fun n ↦ q₂ (q₁ n), hh,
    hp₁.add (hp₂.comp hq₁), hq₂.comp hq₁, ?_, ?_⟩
  · intro n
    rw [hv₂ (q₁ n), hv₁ n, Nat.add_assoc]
  · intro n
    rw [heq₁ n, heq₂ (q₁ n), rename_cast_booleanSum, booleanSum_booleanSum,
      MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    congr 2

/-- `nondetClosure (VP F)` coincides with `Cslib.Circuits.Arithmetic.VNP F`. -/
theorem nondetClosure_VP_eq_VNP (F : Type u) [Field F] :
    nondetClosure (Cslib.Circuits.Arithmetic.VP F) = Cslib.Circuits.Arithmetic.VNP F := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro f ⟨g, p, q, hg, _hp, hq, hv, heq⟩
    refine ⟨p, fun n ↦ MvPolynomial.rename (Fin.cast (hv n)) (g.poly (q n)), ?_, heq⟩
    refine VP.of_isPProjection hg ?_ ?_
    · refine ⟨q, hq, fun n ↦ ⟨fun i ↦ Sum.inl (Fin.cast (hv n) i), ?_⟩⟩
      change (projection (fun i ↦ Sum.inl (Fin.cast (hv n) i)) : _ →ₐ[F] _) (g.poly (q n)) =
        (MvPolynomial.rename (Fin.cast (hv n)) : _ →ₐ[F] _) (g.poly (q n))
      congr 1
      refine MvPolynomial.algHom_ext fun i ↦ by simp
    · exact (VP.isPFamily hg).1.comp hq |>.mono_of_le fun n ↦ by
        change f.vars n + p n ≤ g.vars (q n)
        rw [hv n]
  · rintro f ⟨m, g, hg, heq⟩
    have hm : PolynomiallyBounded m :=
      (VP.isPFamily hg).1.mono_of_le fun n ↦ Nat.le_add_left _ _
    exact ⟨⟨fun n ↦ f.vars n + m n, g⟩, m, id, hg, hm, PolynomiallyBounded.id,
      fun _ ↦ rfl, fun n ↦ by simpa using heq n⟩

end Papers.lipics_ccc_2017_20
