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

public import Papers.lipics_ccc_2017_20.Defs
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Width-1 Algebraic Branching Program Classes

This module formalizes Sections 5.2, 5.3, and 5.4 of Bringmann, Ikenmeyer, and Zuiddam
(LIPIcs CCC 2017, doi:10.4230/LIPIcs.CCC.2017.20) on standard Lean axioms.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### 1. Width-1 ABP Product Characterization -/

namespace LayeredABP

/-- The ordered list of `B.length + 2` affine linear forms multiplied by a width-1 ABP `B`. -/
def widthOneFactors {F σ : Type*} [Zero F] (B : LayeredABP F σ 1) : List (AffineForm F σ) :=
  B.src 0 :: (List.ofFn fun l : Fin B.length ↦ B.layers l 0 0) ++ [B.snk 0]

theorem widthOneFactors_length {F σ : Type*} [Zero F] (B : LayeredABP F σ 1) :
    B.widthOneFactors.length = B.length + 2 := by simp [widthOneFactors]

private theorem prod_map_ofFn {R : Type*} [CommMonoid R] :
    ∀ {n : ℕ} (f : Fin n → R), (List.ofFn f).prod = ∏ i : Fin n, f i
  | 0, _ => by simp
  | _ + 1, f => by rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, prod_map_ofFn]

theorem prod_widthOneFactors {F σ : Type*} [CommSemiring F] (B : LayeredABP F σ 1) :
    (B.widthOneFactors.map AffineForm.toMvPolynomial).prod = B.evalPoly := by
  rw [B.evalPoly_width_one, widthOneFactors]
  simp [List.prod_cons, List.prod_append, prod_map_ofFn, mul_assoc]

theorem hasLabelType_width_one_iff {F σ : Type*} [Zero F] [One F] {t : LabelType}
    {B : LayeredABP F σ 1} :
    B.HasLabelType t ↔ ∀ ℓ ∈ B.widthOneFactors, SatisfiesLabel t ℓ := by
  rw [B.hasLabelType_iff]
  refine ⟨fun hB ℓ hℓ ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun l i j ↦ ?_, fun j ↦ ?_⟩⟩
  · simp only [widthOneFactors, List.cons_append, List.mem_cons, List.mem_append,
      List.mem_ofFn, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with rfl | ⟨l, rfl⟩ | rfl
    · exact hB.1 0
    · exact hB.2.1 l 0 0
    · exact hB.2.2 0
  · fin_cases i; exact h _ (by simp [widthOneFactors])
  · fin_cases i; fin_cases j; exact h _ (by simp [widthOneFactors])
  · fin_cases j; exact h _ (by simp [widthOneFactors])

/-- Build a width-1 layered ABP computing the product of a list of affine linear forms. -/
@[expose] def ofWidthOneFactors {F σ : Type*} [Zero F] [One F] (L : List (AffineForm F σ)) :
    LayeredABP F σ 1 where
  length := L.length
  src _ := affineConst 1
  layers l _ _ := L.get l
  snk _ := affineConst 1

theorem ofWidthOneFactors_length {F σ : Type*} [Zero F] [One F] (L : List (AffineForm F σ)) :
    (ofWidthOneFactors L).length = L.length := rfl

theorem ofWidthOneFactors_evalPoly {F σ : Type*} [CommSemiring F] (L : List (AffineForm F σ)) :
    (ofWidthOneFactors L).evalPoly = (L.map AffineForm.toMvPolynomial).prod := by
  rw [evalPoly_width_one]
  simp only [ofWidthOneFactors, toMvPolynomial_affineConst, map_one, one_mul, mul_one]
  induction L with
  | nil => change (∏ l : Fin 0, ([].get l : AffineForm F σ).toMvPolynomial) = _; simp
  | cons a as ih =>
    change (∏ l : Fin (as.length + 1), ((a :: as).get l).toMvPolynomial) = _
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons]; exact congrArg (a.toMvPolynomial * ·) ih

theorem ofWidthOneFactors_hasLabelType {F σ : Type*} [Zero F] [One F] {t : LabelType}
    {L : List (AffineForm F σ)} (hL : ∀ ℓ ∈ L, SatisfiesLabel t ℓ) :
    (ofWidthOneFactors L).HasLabelType t := by
  rw [hasLabelType_iff]
  exact ⟨fun _ ↦ satisfiesLabel_affineConst t 1, fun l _ _ ↦ hL _ (List.get_mem L l),
    fun _ ↦ satisfiesLabel_affineConst t 1⟩

end LayeredABP

private theorem single_ne_zero {α : Type*} (x : α) : Finsupp.single x (1 : ℕ) ≠ 0 := fun h ↦ by
  have := congrArg (fun u ↦ u x) h; simp at this

private theorem single_eq_single_iff {α : Type*} (a b : α) :
    Finsupp.single a (1 : ℕ) = Finsupp.single b 1 ↔ a = b :=
  ⟨fun h ↦ by by_contra hab; have := congrArg (fun u ↦ u a) h; simp [hab] at this,
    fun h ↦ by rw [h]⟩

private theorem affineForm_coeff_zero {F σ : Type*} [CommSemiring F] (ℓ : AffineForm F σ) :
    ℓ.toMvPolynomial.coeff 0 = ℓ.const := by
  classical
  rw [AffineForm.toMvPolynomial_mk, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_C, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finsupp.sum,
    MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_C_mul]

private theorem affineForm_coeff_single {F σ : Type*} [CommSemiring F] (ℓ : AffineForm F σ)
    (x : σ) : ℓ.toMvPolynomial.coeff (Finsupp.single x 1) = ℓ.linear x := by
  classical
  rw [AffineForm.toMvPolynomial_mk, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_C, ite_eq_right fun h ↦ absurd h.symm (single_ne_zero x), zero_add,
    Finsupp.sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, single_eq_single_iff]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [hyx]
  · intro hx; simp [Finsupp.notMem_support_iff.mp hx]

private theorem satisfiesLabel_rename_of_inj {F σ τ : Type*} [CommSemiring F] {t : LabelType}
    {f : σ → τ} (_ : Function.Injective f) {ℓ : AffineForm F σ} (hℓ : SatisfiesLabel t ℓ) :
    SatisfiesLabel t (ℓ.rename f) := by
  classical
  have hconst : (ℓ.rename f).const = ℓ.const := by
    have h := congrArg (fun p : MvPolynomial τ F ↦ p.coeff 0) (AffineForm.toMvPolynomial_rename f ℓ)
    rw [affineForm_coeff_zero, AffineForm.toMvPolynomial_mk, map_add,
      MvPolynomial.rename_C, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
      ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), Finsupp.sum, map_sum,
      MvPolynomial.coeff_sum] at h
    simpa [MvPolynomial.coeff_C_mul] using h
  have hlin : ∀ y : τ, (ℓ.rename f).linear y =
      ∑ x ∈ ℓ.linear.support, if f x = y then ℓ.linear x else 0 := fun y ↦ by
    have h := congrArg (fun p : MvPolynomial τ F ↦ p.coeff (Finsupp.single y 1))
      (AffineForm.toMvPolynomial_rename f ℓ)
    rw [affineForm_coeff_single] at h
    rw [AffineForm.toMvPolynomial_mk, map_add, MvPolynomial.rename_C, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_C,
      ite_eq_right fun h0 ↦ absurd h0.symm (single_ne_zero y), zero_add, Finsupp.sum, map_sum,
      MvPolynomial.coeff_sum] at h
    simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, single_eq_single_iff, eq_comm] using h
  cases t with
  | wst =>
    rcases satisfiesLabel_wst_iff.mp hℓ with h0 | ⟨x, hc, hlin0⟩
    · exact satisfiesLabel_wst_iff.mpr (Or.inl (by ext y; simp [hlin y, h0]))
    · refine satisfiesLabel_wst_iff.mpr (Or.inr ⟨f x, hconst.trans hc, ?_⟩)
      by_cases h1 : (1 : F) = 0
      · ext y; simp [hlin y, hlin0, h1]
      · ext y; rw [hlin y, hlin0, Finsupp.support_single x h1, Finset.sum_singleton]
        simp [Finsupp.single_apply, eq_comm]
  | w | wPlus =>
    have hsub : (ℓ.rename f).linear.support ⊆ ℓ.linear.support.image f := fun y hy ↦ by
      rw [Finsupp.mem_support_iff, hlin y] at hy; by_contra hnot; apply hy
      exact Finset.sum_eq_zero fun x hx ↦
        ite_eq_right fun hfx ↦ hnot (Finset.mem_image.mpr ⟨x, hx, hfx⟩)
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    first
    | exact satisfiesLabel_w_iff.mpr (hcard.trans (satisfiesLabel_w_iff.mp hℓ))
    | exact satisfiesLabel_wPlus_iff.mpr (hcard.trans (satisfiesLabel_wPlus_iff.mp hℓ))
  | g => exact satisfiesLabel_g _

/-! ### 2. Proposition 5.8: `VPk 1 .g F ⊆ VPk 2 .wst F` -/

section Proposition5_8

private def listMatProd {R : Type*} [Semiring R] {k : ℕ} :
    List (Matrix (Fin k) (Fin k) R) → Matrix (Fin k) (Fin k) R
  | [] => 1
  | M :: Ms => M * listMatProd Ms

private theorem listMatProd_append {R : Type*} [Semiring R] {k : ℕ}
    (L₁ L₂ : List (Matrix (Fin k) (Fin k) R)) :
    listMatProd (L₁ ++ L₂) = listMatProd L₁ * listMatProd L₂ := by
  induction L₁ with
  | nil => simp [listMatProd]
  | cons M Ms ih => simp [listMatProd, ih, Matrix.mul_assoc]

private theorem matProd_map_get {A R : Type*} [Semiring R] {k : ℕ} (L : List A)
    (f : A → Matrix (Fin k) (Fin k) R) :
    LayeredABP.matProd (fun i : Fin L.length ↦ f (L.get i)) = listMatProd (L.map f) := by
  induction L with
  | nil => simp [LayeredABP.matProd_zero, listMatProd]
  | cons M Ms ih =>
    rw [LayeredABP.matProd_succ, List.map_cons, listMatProd]; exact congrArg (f M * ·) ih

private def shearMat {R : Type*} [Zero R] [One R] (p : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, p; 0, 1]

private theorem shearMat_mul {R : Type*} [CommSemiring R] (p q : R) :
    shearMat p * shearMat q = shearMat (p + q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shearMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private noncomputable def termBlock {F σ : Type*} [Field F] (a : F) (x : σ) :
    List (Matrix (Fin 2) (Fin 2) (AffineForm F σ)) :=
  [ !![affineConst a, 0; 0, affineConst 1], !![affineConst 1, affineVar x; 0, affineConst 1],
    !![affineConst a⁻¹, 0; 0, affineConst 1] ]

private theorem termBlock_wst {F σ : Type*} [Field F] (a : F) (x : σ) :
    ∀ M ∈ termBlock a x, ∀ i j, SatisfiesLabel .wst (M i j) := fun M hM i j ↦ by
  simp only [termBlock, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl <;> (fin_cases i <;> fin_cases j <;> simp)

private theorem termBlock_prod {F σ : Type*} [Field F] {a : F} (ha : a ≠ 0) (x : σ) :
    listMatProd ((termBlock a x).map LayeredABP.layerMatrix) = shearMat (C a * X x) := by
  simp only [termBlock, List.map_cons, List.map_nil, listMatProd, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [LayeredABP.layerMatrix_apply, shearMat, Matrix.mul_apply, Fin.sum_univ_two,
      ← map_mul, mul_inv_cancel₀ ha]

private noncomputable def affineBlock {F σ : Type*} [Field F] (ℓ : AffineForm F σ) :
    List (Matrix (Fin 2) (Fin 2) (AffineForm F σ)) :=
  [!![affineConst 1, affineConst ℓ.const; 0, affineConst 1]] ++
    (ℓ.linear.support.toList.flatMap fun x ↦ termBlock (ℓ.linear x) x) ++
    [!![0, 0; affineConst 1, 0]]

private theorem affineBlock_wst {F σ : Type*} [Field F] (ℓ : AffineForm F σ) :
    ∀ M ∈ affineBlock ℓ, ∀ i j, SatisfiesLabel .wst (M i j) := fun M hM i j ↦ by
  simp only [affineBlock, List.mem_append, List.mem_singleton, List.mem_flatMap] at hM
  rcases hM with (rfl | ⟨x, _, hx⟩) | rfl
  · fin_cases i <;> fin_cases j <;> simp
  · exact termBlock_wst _ _ M hx i j
  · fin_cases i <;> fin_cases j <;> simp

private theorem affineBlock_length {F σ : Type*} [Field F] (ℓ : AffineForm F σ) :
    (affineBlock ℓ).length = 3 * ℓ.linear.support.card + 2 := by
  simp only [affineBlock, List.length_append, List.length_singleton, List.length_flatMap]
  have hmap : (ℓ.linear.support.toList.map fun x ↦ (termBlock (ℓ.linear x) x).length).sum =
      3 * ℓ.linear.support.card := by
    have hlen : ∀ x, (termBlock (ℓ.linear x) x).length = 3 := fun _ ↦ rfl
    simp [hlen, Finset.length_toList, mul_comm]
  omega

private theorem flatMap_termBlock_prod {F σ : Type*} [Field F] (f : σ →₀ F)
    (L : List σ) (hL : ∀ x ∈ L, f x ≠ 0) :
    listMatProd ((L.flatMap fun x ↦ termBlock (f x) x).map LayeredABP.layerMatrix) =
      shearMat ((L.map fun x ↦ C (f x) * X x).sum) := by
  induction L with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [listMatProd, shearMat]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, listMatProd_append,
      termBlock_prod (hL x (List.mem_cons.mpr (Or.inl rfl))) x,
      ih (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)), shearMat_mul, List.map_cons, List.sum_cons]

private theorem sum_toList_eq_sum {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hperm : (insert a s).toList.Perm (a :: s.toList) :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_cons.mpr
        ⟨by simp [ha], Finset.nodup_toList _⟩)).mpr fun _ ↦ by simp [Finset.mem_toList]
    rw [(hperm.map f).sum_eq, List.map_cons, List.sum_cons, ih, Finset.sum_insert ha]

private theorem affineBlock_prod {F σ : Type*} [Field F] (ℓ : AffineForm F σ) :
    listMatProd ((affineBlock ℓ).map LayeredABP.layerMatrix) = !![ℓ.toMvPolynomial, 0; 1, 0] := by
  simp only [affineBlock, List.map_append, List.map_singleton, listMatProd_append]
  have h1 : listMatProd [LayeredABP.layerMatrix (!![affineConst 1, affineConst ℓ.const; 0,
      affineConst 1] : Matrix (Fin 2) (Fin 2) (AffineForm F σ))] = shearMat (C ℓ.const) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [listMatProd, LayeredABP.layerMatrix_apply, shearMat]
  have h2 : listMatProd ((ℓ.linear.support.toList.flatMap fun x ↦
      termBlock (ℓ.linear x) x).map LayeredABP.layerMatrix) =
      shearMat (ℓ.linear.sum fun x a ↦ C a * X x) := by
    rw [flatMap_termBlock_prod ℓ.linear ℓ.linear.support.toList
      (fun x hx ↦ Finsupp.mem_support_iff.mp (Finset.mem_toList.mp hx))]
    congr 1; exact sum_toList_eq_sum ℓ.linear.support (fun x ↦ C (ℓ.linear x) * X x)
  have h3 : listMatProd [LayeredABP.layerMatrix (!![0, 0; affineConst 1, 0] :
      Matrix (Fin 2) (Fin 2) (AffineForm F σ))] = !![(0 : MvPolynomial σ F), 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [listMatProd, LayeredABP.layerMatrix_apply]
  rw [h1, h2, h3, shearMat_mul, (AffineForm.toMvPolynomial_mk ℓ.const ℓ.linear).symm]
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem vecMul_affineBlock_flatMap {F σ : Type*} [Field F]
    (L : List (AffineForm F σ)) (p : MvPolynomial σ F) :
    Matrix.vecMul ![p, 0] (listMatProd ((L.flatMap affineBlock).map LayeredABP.layerMatrix)) =
      ![p * (L.map AffineForm.toMvPolynomial).prod, 0] := by
  induction L generalizing p with
  | nil => ext i; fin_cases i <;> simp [listMatProd, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  | cons ℓ ℓs ih =>
    rw [List.flatMap_cons, List.map_append, listMatProd_append, ← Matrix.vecMul_vecMul,
      affineBlock_prod]
    have hstep : Matrix.vecMul ![p, 0] !![ℓ.toMvPolynomial, 0; 1, 0] =
        ![p * ℓ.toMvPolynomial, 0] := by
      ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hstep, ih (p * ℓ.toMvPolynomial), List.map_cons, List.prod_cons, mul_assoc]

private theorem length_flatMap_le_mul {α β : Type*} (L : List α) (g : α → List β) (k : ℕ)
    (hle : ∀ x ∈ L, (g x).length ≤ k) : (L.flatMap g).length ≤ L.length * k := by
  induction L with | nil => simp | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := hle a (List.mem_cons.mpr (Or.inl rfl))
    have := ih fun x hx ↦ hle x (List.mem_cons_of_mem _ hx); nlinarith

/-- **Proposition 5.8**: every polynomial family in `VPk 1 .g F` belongs to `VPk 2 .wst F`. -/
theorem proposition_5_8 (F : Type u) [Field F] : VPk 1 .g F ⊆ VPk 2 .wst F := by
  intro f hf; obtain ⟨hv, L, hL, hB⟩ := (mem_VPk_iff).mp hf
  refine (mem_VPk_iff).mpr ⟨hv, fun n ↦ (L n + 2) * (3 * f.vars n + 2),
    (hL.add (PolynomiallyBounded.const 2)).mul
      (((PolynomiallyBounded.const 3).mul hv).add (PolynomiallyBounded.const 2)), fun n ↦ ?_⟩
  obtain ⟨B, _, hlen, hev⟩ := hB n
  let Ms := B.widthOneFactors.flatMap affineBlock
  let B' : LayeredABP F (Fin (f.vars n)) 2 :=
    { length := Ms.length, src := ![affineConst 1, 0], layers := fun l ↦ Ms.get l,
      snk := ![affineConst 1, 0] }
  refine ⟨B', ?_, ?_, ?_⟩
  · rw [LayeredABP.hasLabelType_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [B'], fun l i j ↦ ?_,
      fun j ↦ by fin_cases j <;> simp [B']⟩
    have hmem : Ms.get l ∈ Ms := List.get_mem Ms l
    simp only [Ms, List.mem_flatMap] at hmem
    obtain ⟨ℓ, _, hM⟩ := hmem; exact affineBlock_wst ℓ _ hM i j
  · change Ms.length ≤ (L n + 2) * (3 * f.vars n + 2)
    have hms := length_flatMap_le_mul B.widthOneFactors affineBlock (3 * f.vars n + 2) fun ℓ _ ↦ by
      rw [affineBlock_length]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_left 3 (by simpa using Finset.card_le_univ ℓ.linear.support)) 2
    calc Ms.length ≤ B.widthOneFactors.length * (3 * f.vars n + 2) := hms
      _ = (B.length + 2) * (3 * f.vars n + 2) := by rw [B.widthOneFactors_length]
      _ ≤ (L n + 2) * (3 * f.vars n + 2) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hlen 2)
  · rw [← hev, ← B.prod_widthOneFactors, LayeredABP.evalPoly_eq]
    dsimp only [B']
    rw [show (fun i ↦ ((![affineConst 1, 0] : Fin 2 → AffineForm F (Fin (f.vars n)))
        i).toMvPolynomial) = ![1, 0] from by ext i; fin_cases i <;> simp,
      matProd_map_get Ms LayeredABP.layerMatrix, Matrix.dotProduct_mulVec,
      vecMul_affineBlock_flatMap]
    simp [dotProduct, Fin.sum_univ_two]

end Proposition5_8

/-! ### 3. Proposition 5.9: Strict Inclusions Among Width-1 Classes and `VPk 2 .wst` -/

section Proposition5_9

private noncomputable def degPolyHom {F σ : Type*} [CommSemiring F] :
    MvPolynomial σ F →ₐ[F] Polynomial (MvPolynomial σ F) :=
  MvPolynomial.aeval fun x ↦ Polynomial.C (MvPolynomial.X x) * Polynomial.X

private theorem degPolyHom_X {F σ : Type*} [CommSemiring F] (x : σ) :
    degPolyHom (X x : MvPolynomial σ F) = Polynomial.C (X x) * Polynomial.X := by simp [degPolyHom]

private theorem degPolyHom_affineForm {F σ : Type*} [CommSemiring F] (ℓ : AffineForm F σ) :
    degPolyHom ℓ.toMvPolynomial =
      Polynomial.C (C ℓ.const) +
        Polynomial.C (ℓ.linear.sum fun x a ↦ C a * X x) * Polynomial.X := by
  rw [AffineForm.toMvPolynomial_mk, map_add]
  have hC : ∀ c : F, degPolyHom (C c : MvPolynomial σ F) = Polynomial.C (C c) := fun c ↦ by
    simp [degPolyHom]
  rw [hC]; congr 1; rw [Finsupp.sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, hC, degPolyHom_X, ← mul_assoc, ← Polynomial.C_mul]

private theorem natDegree_degPolyHom_affineForm_le {F σ : Type*} [CommSemiring F]
    (ℓ : AffineForm F σ) : (degPolyHom ℓ.toMvPolynomial).natDegree ≤ 1 := by
  rw [degPolyHom_affineForm]
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le))

private theorem degPolyHom_affineForm_natDegree_eq_zero {F σ : Type*} [CommRing F] [IsDomain F]
    (ℓ : AffineForm F σ) (h0 : (degPolyHom ℓ.toMvPolynomial).natDegree = 0) :
    ℓ.toMvPolynomial = C ℓ.const := by
  have hlin : (ℓ.linear.sum fun x a ↦ C a * X x) = 0 := by
    by_contra hne
    have h1 : (degPolyHom ℓ.toMvPolynomial).natDegree = 1 := by
      rw [degPolyHom_affineForm, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;>
        simp [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hne) Polynomial.X_ne_zero]
    omega
  rw [AffineForm.toMvPolynomial_mk, hlin, add_zero]

private theorem prod_degPolyHom_ne_zero {F σ : Type*} [CommRing F] [IsDomain F]
    (L : List (AffineForm F σ)) (hne : ∀ ℓ ∈ L, degPolyHom ℓ.toMvPolynomial ≠ 0) :
    degPolyHom (L.map AffineForm.toMvPolynomial).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact mul_ne_zero (hne a (List.mem_cons.mpr (Or.inl rfl)))
      (ih fun b hb ↦ hne b (List.mem_cons_of_mem _ hb))

private theorem natDegree_degPolyHom_prod {F σ : Type*} [CommRing F] [IsDomain F]
    (L : List (AffineForm F σ)) (hne : ∀ ℓ ∈ L, degPolyHom ℓ.toMvPolynomial ≠ 0) :
    (degPolyHom (L.map AffineForm.toMvPolynomial).prod).natDegree =
      (L.map fun ℓ ↦ (degPolyHom ℓ.toMvPolynomial).natDegree).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.sum_cons,
      Polynomial.natDegree_mul (hne a (List.mem_cons.mpr (Or.inl rfl)))
        (prod_degPolyHom_ne_zero as (fun b hb ↦ hne b (List.mem_cons_of_mem _ hb))),
      ih fun b hb ↦ hne b (List.mem_cons_of_mem _ hb)]

private theorem natTrailingDegree_degPolyHom_prod {F σ : Type*} [CommRing F] [IsDomain F]
    (L : List (AffineForm F σ)) (hne : ∀ ℓ ∈ L, degPolyHom ℓ.toMvPolynomial ≠ 0) :
    (degPolyHom (L.map AffineForm.toMvPolynomial).prod).natTrailingDegree =
      (L.map fun ℓ ↦ (degPolyHom ℓ.toMvPolynomial).natTrailingDegree).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.sum_cons,
      Polynomial.natTrailingDegree_mul (hne a (List.mem_cons.mpr (Or.inl rfl)))
        (prod_degPolyHom_ne_zero as (fun b hb ↦ hne b (List.mem_cons_of_mem _ hb))),
      ih fun b hb ↦ hne b (List.mem_cons_of_mem _ hb)]

private theorem X_eq_monomial_one {F σ : Type*} [CommSemiring F] (x : σ) :
    (X x : MvPolynomial σ F) = MvPolynomial.monomial (Finsupp.single x 1) 1 := rfl

private theorem exists_monomial_of_wst_prod {F σ : Type*} [CommSemiring F]
    (L : List (AffineForm F σ)) (hL : ∀ ℓ ∈ L, SatisfiesLabel .wst ℓ) :
    ∃ (m : σ →₀ ℕ) (c : F), (L.map AffineForm.toMvPolynomial).prod = MvPolynomial.monomial m c := by
  induction L with
  | nil => exact ⟨0, 1, by simp⟩
  | cons ℓ ℓs ih =>
    obtain ⟨m, c, hm⟩ := ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons, hm]
    rcases satisfiesLabel_wst_iff.mp (hL ℓ (List.mem_cons.mpr (Or.inl rfl))) with
        h0 | ⟨x, hc, hlin⟩
    · exact ⟨m, ℓ.const * c, by rw [AffineForm.toMvPolynomial_mk, h0, Finsupp.sum_zero_index,
        add_zero, ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul_monomial, zero_add]⟩
    · exact ⟨Finsupp.single x 1 + m, c, by rw [AffineForm.toMvPolynomial_mk, hc, hlin, map_zero,
        zero_add, Finsupp.sum_single_index (by simp), map_one, one_mul, X_eq_monomial_one,
        MvPolynomial.monomial_mul_monomial, one_mul]⟩

private theorem list_forall_eq_of_sum_eq {α : Type*} (L : List α) (f g : α → ℕ)
    (hle : ∀ x ∈ L, f x ≤ g x) (hsum : (L.map f).sum = (L.map g).sum) : ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => intro _ h; cases h
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha := hle a (List.mem_cons.mpr (Or.inl rfl))
    have hle_as : (as.map f).sum ≤ (as.map g).sum := by
      clear hsum ha ih; induction as with
      | nil => simp
      | cons b bs ih' =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hle b (by simp)) (ih' fun c hc ↦ hle c (by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')))
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact ih (fun y hy ↦ hle y (List.mem_cons_of_mem _ hy)) (by omega) x hx'

private theorem exists_monomial_of_w_prod_of_isHomogeneous {F σ : Type*} [Field F]
    (L : List (AffineForm F σ)) (hL : ∀ ℓ ∈ L, SatisfiesLabel .w ℓ)
    {d : ℕ} (hdeg : degPolyHom (L.map AffineForm.toMvPolynomial).prod =
      Polynomial.C (L.map AffineForm.toMvPolynomial).prod * Polynomial.X ^ d) :
    ∃ (m : σ →₀ ℕ) (c : F), (L.map AffineForm.toMvPolynomial).prod = MvPolynomial.monomial m c := by
  by_cases hp : (L.map AffineForm.toMvPolynomial).prod = 0
  · exact ⟨0, 0, by simp [hp]⟩
  have hne : ∀ ℓ ∈ L, degPolyHom ℓ.toMvPolynomial ≠ 0 := fun ℓ hℓ h0 ↦ by
    have hprod0 : degPolyHom (L.map AffineForm.toMvPolynomial).prod = 0 := by
      rw [map_list_prod]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨ℓ.toMvPolynomial, List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩,
        h0⟩)
    rw [hdeg, mul_eq_zero] at hprod0
    exact hprod0.elim (fun hc ↦ hp (Polynomial.C_eq_zero.mp hc))
      (fun hx ↦ pow_ne_zero d Polynomial.X_ne_zero hx)
  have hsum_deg : (L.map fun ℓ ↦ (degPolyHom ℓ.toMvPolynomial).natDegree).sum = d := by
    rw [← natDegree_degPolyHom_prod L hne, hdeg, Polynomial.natDegree_C_mul hp,
      Polynomial.natDegree_X_pow]
  have hsum_trail : (L.map fun ℓ ↦ (degPolyHom ℓ.toMvPolynomial).natTrailingDegree).sum = d := by
    rw [← natTrailingDegree_degPolyHom_prod L hne, hdeg,
      Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr hp)
        (pow_ne_zero d Polynomial.X_ne_zero),
      Polynomial.natTrailingDegree_C, Polynomial.natTrailingDegree_X_pow, zero_add]
  have htrail_eq_deg := list_forall_eq_of_sum_eq L _ _
    (fun ℓ _ ↦ Polynomial.natTrailingDegree_le_natDegree _) (hsum_trail.trans hsum_deg.symm)
  have hmono_each : ∀ ℓ ∈ L, ∃ (m : σ →₀ ℕ) (c : F),
      ℓ.toMvPolynomial = MvPolynomial.monomial m c := fun ℓ hℓ ↦ by
    have hcard : ℓ.linear.support.card ≤ 1 := satisfiesLabel_w_iff.mp (hL ℓ hℓ)
    have hdeg_le := natDegree_degPolyHom_affineForm_le ℓ
    have hte := htrail_eq_deg ℓ hℓ
    by_cases hnd0 : (degPolyHom ℓ.toMvPolynomial).natDegree = 0
    · exact ⟨0, ℓ.const, by rw [degPolyHom_affineForm_natDegree_eq_zero ℓ hnd0, monomial_zero']⟩
    · have hc0 : (degPolyHom ℓ.toMvPolynomial).coeff 0 = 0 :=
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      rw [degPolyHom_affineForm] at hc0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_mul_X_zero,
        add_zero, MvPolynomial.C_eq_zero] at hc0
      by_cases hne_supp : ℓ.linear.support.Nonempty
      · obtain ⟨x, hx⟩ := hne_supp
        have hsupp : ℓ.linear.support = {x} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hx,
            fun y hy ↦ Finset.card_le_one.1 hcard y hy x hx⟩
        exact ⟨Finsupp.single x 1, ℓ.linear x, by
          rw [AffineForm.toMvPolynomial_mk, hc0, map_zero, zero_add, Finsupp.sum, hsupp,
            Finset.sum_singleton, MvPolynomial.C_mul_X_eq_monomial]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne_supp
        exact ⟨0, 0, by rw [AffineForm.toMvPolynomial_mk, hc0, map_zero, zero_add, Finsupp.sum,
          hne_supp, Finset.sum_empty, map_zero]⟩
  clear hdeg hp hne hsum_deg hsum_trail htrail_eq_deg hL
  induction L with
  | nil => exact ⟨0, 1, by simp⟩
  | cons a as ih =>
    obtain ⟨m₁, c₁, h₁⟩ := hmono_each a (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨m₂, c₂, h₂⟩ := ih fun b hb ↦ hmono_each b (List.mem_cons_of_mem _ hb)
    exact ⟨m₁ + m₂, c₁ * c₂, by
      rw [List.map_cons, List.prod_cons, h₁, h₂, MvPolynomial.monomial_mul_monomial]⟩

private theorem exists_two_affine_of_deg_two {F σ : Type*} [Field F]
    (L : List (AffineForm F σ))
    (hdeg : (degPolyHom (L.map AffineForm.toMvPolynomial).prod).natDegree = 2) :
    ∃ ℓ₁ ℓ₂ : AffineForm F σ,
      (L.map AffineForm.toMvPolynomial).prod = ℓ₁.toMvPolynomial * ℓ₂.toMvPolynomial := by
  have hne : ∀ ℓ ∈ L, degPolyHom ℓ.toMvPolynomial ≠ 0 := fun ℓ hℓ h0 ↦ by
    have hprod0 : degPolyHom (L.map AffineForm.toMvPolynomial).prod = 0 := by
      rw [map_list_prod]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨ℓ.toMvPolynomial, List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩,
        h0⟩)
    rw [hprod0, Polynomial.natDegree_zero] at hdeg; omega
  suffices ∀ (k : ℕ) (L : List (AffineForm F σ)),
      (∀ ℓ ∈ L, degPolyHom ℓ.toMvPolynomial ≠ 0) →
      (L.map fun ℓ ↦ (degPolyHom ℓ.toMvPolynomial).natDegree).sum = k →
      (k = 0 → ∃ c : F, (L.map AffineForm.toMvPolynomial).prod = C c) ∧
      (k = 1 → ∃ ℓ₁ : AffineForm F σ, (L.map AffineForm.toMvPolynomial).prod = ℓ₁.toMvPolynomial) ∧
      (k = 2 → ∃ ℓ₁ ℓ₂ : AffineForm F σ,
        (L.map AffineForm.toMvPolynomial).prod = ℓ₁.toMvPolynomial * ℓ₂.toMvPolynomial) from
    (this 2 L hne ((natDegree_degPolyHom_prod L hne).symm.trans hdeg)).2.2 rfl
  intro k L; induction L generalizing k with
  | nil =>
    intro _ hsum; simp only [List.map_nil, List.sum_nil] at hsum
    exact ⟨fun _ ↦ ⟨1, by simp⟩, fun h1 ↦ by omega, fun h2 ↦ by omega⟩
  | cons a as ih =>
    intro hne' hsum; simp only [List.map_cons, List.sum_cons] at hsum
    have hda := natDegree_degPolyHom_affineForm_le a
    set s := (as.map fun ℓ ↦ (degPolyHom ℓ.toMvPolynomial).natDegree).sum
    have ihs := ih s (fun b hb ↦ hne' b (List.mem_cons_of_mem _ hb)) rfl
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := ihs.1 (by omega)
      exact ⟨a.const * c, by rw [List.map_cons, List.prod_cons,
        degPolyHom_affineForm_natDegree_eq_zero a (by omega), hc, map_mul]⟩
    · by_cases ha0 : (degPolyHom a.toMvPolynomial).natDegree = 0
      · obtain ⟨ℓ₁, hℓ₁⟩ := ihs.2.1 (by omega)
        exact ⟨a.const • ℓ₁, by rw [List.map_cons, List.prod_cons,
          degPolyHom_affineForm_natDegree_eq_zero a ha0, hℓ₁, AffineForm.toMvPolynomial_smul]⟩
      · obtain ⟨c, hc⟩ := ihs.1 (by omega)
        exact ⟨c • a, by rw [List.map_cons, List.prod_cons, hc,
          AffineForm.toMvPolynomial_smul, mul_comm]⟩
    · by_cases ha0 : (degPolyHom a.toMvPolynomial).natDegree = 0
      · obtain ⟨ℓ₁, ℓ₂, hℓ⟩ := ihs.2.2 (by omega)
        exact ⟨a.const • ℓ₁, ℓ₂, by rw [List.map_cons, List.prod_cons,
          degPolyHom_affineForm_natDegree_eq_zero a ha0, hℓ, AffineForm.toMvPolynomial_smul,
          mul_assoc]⟩
      · obtain ⟨ℓ₁, hℓ₁⟩ := ihs.2.1 (by omega)
        exact ⟨a, ℓ₁, by rw [List.map_cons, List.prod_cons, hℓ₁]⟩

private theorem coeff_X_mul_X {F : Type*} [CommSemiring F] {n : ℕ} (i j : Fin n)
    (m : Fin n →₀ ℕ) :
    (X i * X j : MvPolynomial (Fin n) F).coeff m =
      if m = Finsupp.single i 1 + Finsupp.single j 1 then 1 else 0 := by
  rw [X_eq_monomial_one i, X_eq_monomial_one j, monomial_mul_monomial, one_mul, coeff_monomial]
  simp only [eq_comm]

private theorem coeff_X_eq {F : Type*} [CommSemiring F] {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) :
    (X i : MvPolynomial (Fin n) F).coeff m = if m = Finsupp.single i 1 then 1 else 0 := by
  rw [X_eq_monomial_one i, coeff_monomial]
  simp only [eq_comm]

private theorem affineForm_lin_sum {F : Type*} [CommSemiring F] {n : ℕ}
    (ℓ : AffineForm F (Fin n)) :
    ℓ.toMvPolynomial = C ℓ.const + ∑ i : Fin n, C (ℓ.linear i) * X i := by
  rw [AffineForm.toMvPolynomial_mk, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]

private theorem coeff_affine_mul_X_mul_X {F : Type*} [CommSemiring F] {n : ℕ}
    (ℓ₁ ℓ₂ : AffineForm F (Fin n)) (i j : Fin n) :
    (ℓ₁.toMvPolynomial * ℓ₂.toMvPolynomial).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      ℓ₁.linear i * ℓ₂.linear j + (if i = j then 0 else ℓ₁.linear j * ℓ₂.linear i) := by
  classical
  have hne0 : Finsupp.single i (1 : ℕ) + Finsupp.single j 1 ≠ 0 := fun h ↦ by
    have := congrArg (fun u ↦ u i) h; simp at this
  have hnes : ∀ r : Fin n, Finsupp.single i (1 : ℕ) + Finsupp.single j 1 ≠ Finsupp.single r 1 :=
    fun r h ↦ by
      have hsum := congrArg (fun u : Fin n →₀ ℕ ↦ ∑ x : Fin n, u x) h
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum; omega
  have hlin0 : ∀ a : Fin n → F,
      (∑ r : Fin n, C (a r) * X r).coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := fun a ↦ by
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [MvPolynomial.coeff_C_mul, coeff_X_eq, ite_eq_right fun h ↦ hnes r h, mul_zero]
  rw [affineForm_lin_sum, affineForm_lin_sum, add_mul, mul_add, mul_add, ← map_mul,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.coeff_C,
    ite_eq_right fun h ↦ hne0 h.symm, zero_add, MvPolynomial.coeff_C_mul, hlin0, mul_zero,
    zero_add, mul_comm _ (C ℓ₂.const), MvPolynomial.coeff_C_mul, hlin0, mul_zero, zero_add]
  simp only [Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ x y : Fin n,
      (C (ℓ₁.linear x) * X x * (C (ℓ₂.linear y) * X y)).coeff
        (Finsupp.single i 1 + Finsupp.single j 1) =
      if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then ℓ₁.linear x * ℓ₂.linear y else 0 := fun x y ↦ by
    rw [show C (ℓ₁.linear x) * X x * (C (ℓ₂.linear y) * X y) =
      C (ℓ₁.linear x * ℓ₂.linear y) * (X x * X y) by rw [map_mul]; ring,
      MvPolynomial.coeff_C_mul, coeff_X_mul_X]
    by_cases hxy : (x = i ∧ y = j) ∨ (x = j ∧ y = i)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h), ite_eq_left_iff.mpr (fun h ↦ absurd
        (by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact add_comm _ _]) h), mul_one]
    · rw [ite_eq_right (fun h ↦ hxy h), ite_eq_right (fun heq' ↦ hxy ?_), mul_zero]
      have hx := congrArg (fun u ↦ u x) heq'
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ↓reduceIte] at hx
      by_cases hxi : x = i
      · subst hxi; refine Or.inl ⟨rfl, ?_⟩; by_contra _hyj
        have hy := congrArg (fun u ↦ u y) heq'
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hy
        split_ifs at hy <;> simp_all
      · have hxj : x = j := by by_contra hxj; split_ifs at hx <;> simp_all
        subst hxj; refine Or.inr ⟨rfl, ?_⟩; by_contra _hyi
        have hy := congrArg (fun u ↦ u y) heq'
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hy
        split_ifs at hy <;> simp_all
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_zero, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i] <;> simp +contextual
    · exact fun x _ hxi ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by tauto)
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hij, Finset.sum_eq_add i j hij]
    · rw [Finset.sum_eq_single j (fun _ _ hyj ↦ ite_eq_right fun _ ↦ by tauto)
        (fun hj ↦ absurd (Finset.mem_univ j) hj),
        Finset.sum_eq_single i (fun _ _ hyi ↦ ite_eq_right fun _ ↦ by tauto)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [hij, add_comm]
    · exact fun c _ ⟨hci, hcj⟩ ↦ Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun _ ↦ by tauto
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private theorem ne_single_pair {n : ℕ} {i j k l : Fin n}
    (hne : ({i, j} : Finset (Fin n)) ≠ {k, l}) :
    Finsupp.single i (1 : ℕ) + Finsupp.single j 1 ≠ Finsupp.single k 1 + Finsupp.single l 1 := by
  intro heq'; apply hne; ext x
  have hx := congrArg (fun u ↦ u x) heq'
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.mem_insert,
    Finset.mem_singleton] at hx ⊢
  by_cases hxi : i = x <;> by_cases hxj : j = x <;> by_cases hxk : k = x <;>
    by_cases hxl : l = x <;> simp_all [eq_comm]

private theorem quad_four_ne_mul_affine {F : Type*} [Field F] (ℓ₁ ℓ₂ : AffineForm F (Fin 4)) :
    (X (0 : Fin 4) * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) F) ≠
      ℓ₁.toMvPolynomial * ℓ₂.toMvPolynomial := by
  intro heq; let a := ℓ₁.linear; let b := ℓ₂.linear
  have hq : ∀ (i j : Fin 4),
      ({i, j} : Finset (Fin 4)) ≠ {0, 1} → ({i, j} : Finset (Fin 4)) ≠ {2, 3} →
      a i * b j + (if i = j then 0 else a j * b i) = 0 := fun i j h1 h2 ↦ by
    have h := congrArg (fun p : MvPolynomial (Fin 4) F ↦
      p.coeff (Finsupp.single i 1 + Finsupp.single j 1)) heq
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_X, coeff_X_mul_X,
      ite_eq_right (ne_single_pair h1), ite_eq_right (ne_single_pair h2),
      coeff_affine_mul_X_mul_X] at h
    simpa using h.symm
  have h01 : a 0 * b 1 + a 1 * b 0 = 1 := by
    have h := congrArg (fun p : MvPolynomial (Fin 4) F ↦
      p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) heq
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_X, coeff_X_mul_X,
      ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), ite_eq_right (ne_single_pair (by decide)),
      coeff_affine_mul_X_mul_X] at h; simpa using h.symm
  have h23 : a 2 * b 3 + a 3 * b 2 = 1 := by
    have h := congrArg (fun p : MvPolynomial (Fin 4) F ↦
      p.coeff (Finsupp.single 2 1 + Finsupp.single 3 1)) heq
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_X, coeff_X_mul_X,
      ite_eq_right (ne_single_pair (by decide)), ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'),
      coeff_affine_mul_X_mul_X] at h; simpa using h.symm
  have e00 : a 0 * b 0 = 0 := by simpa using hq 0 0 (by decide) (by decide)
  have e11 : a 1 * b 1 = 0 := by simpa using hq 1 1 (by decide) (by decide)
  have e02 : a 0 * b 2 + a 2 * b 0 = 0 := by simpa using hq 0 2 (by decide) (by decide)
  have e03 : a 0 * b 3 + a 3 * b 0 = 0 := by simpa using hq 0 3 (by decide) (by decide)
  have e12 : a 1 * b 2 + a 2 * b 1 = 0 := by simpa using hq 1 2 (by decide) (by decide)
  have e13 : a 1 * b 3 + a 3 * b 1 = 0 := by simpa using hq 1 3 (by decide) (by decide)
  rcases mul_eq_zero.mp e00 with ha0 | hb0
  · rw [ha0, zero_mul, zero_add] at h01 e02 e03; have hb0_ne := right_ne_zero_of_mul_eq_one h01
    rw [(mul_eq_zero.mp e02).resolve_right hb0_ne,
      (mul_eq_zero.mp e03).resolve_right hb0_ne] at h23; simp at h23
  · rw [hb0, mul_zero, add_zero] at h01; have ha0_ne := left_ne_zero_of_mul_eq_one h01
    have ha1 := (mul_eq_zero.mp e11).resolve_right (right_ne_zero_of_mul_eq_one h01)
    rw [ha1, zero_mul, zero_add] at e12 e13; rw [hb0, mul_zero, add_zero] at e02 e03
    rw [(mul_eq_zero.mp e02).resolve_left ha0_ne,
      (mul_eq_zero.mp e03).resolve_left ha0_ne] at h23; simp at h23

/-- **Proposition 5.9**: strict inclusions
`VPk 1 .wst F ⊂ VPk 1 .w F ⊂ VPk 1 .g F ⊂ VPk 2 .wst F` over any field `F`. -/
theorem proposition_5_9 (F : Type u) [Field F] :
    VPk 1 .wst F ⊂ VPk 1 .w F ∧ VPk 1 .w F ⊂ VPk 1 .g F ∧ VPk 1 .g F ⊂ VPk 2 .wst F := by
  refine ⟨⟨VPk_mono_label (by decide) F, ?_⟩,
    ⟨VPk_mono_label (by decide) F, ?_⟩, ⟨proposition_5_8 F, ?_⟩⟩
  · intro hsub; let f : PolynomialFamily F := ⟨fun _ ↦ 1, fun _ ↦ 1 + X 0⟩
    have hf_w : f ∈ VPk 1 .w F := by
      refine (mem_VPk_iff).mpr ⟨PolynomiallyBounded.const 1, fun _ ↦ 1,
        PolynomiallyBounded.const 1, fun _ ↦ ?_⟩
      let ℓ : AffineForm F (Fin 1) := ⟨1, Finsupp.single 0 1⟩
      refine ⟨LayeredABP.ofWidthOneFactors [ℓ], LayeredABP.ofWidthOneFactors_hasLabelType
        (fun q hq ↦ by rw [List.mem_singleton.mp hq, satisfiesLabel_w_iff]
                       exact Finset.card_le_one.2 fun a _ b _ ↦ by fin_cases a; fin_cases b; rfl),
        le_rfl, by simp [LayeredABP.ofWidthOneFactors_evalPoly, AffineForm.toMvPolynomial_mk, ℓ, f]⟩
    obtain ⟨_, _, _, hB⟩ := (mem_VPk_iff).mp (hsub hf_w); obtain ⟨B, hBt, _, hev⟩ := hB 0
    obtain ⟨m, c, hm⟩ := exists_monomial_of_wst_prod B.widthOneFactors
      (LayeredABP.hasLabelType_width_one_iff.mp hBt)
    rw [B.prod_widthOneFactors, hev] at hm
    change (1 + X (0 : Fin 1) : MvPolynomial (Fin 1) F) = MvPolynomial.monomial m c at hm
    have h0 : (1 + X (0 : Fin 1) : MvPolynomial (Fin 1) F).coeff 0 = 1 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_one,
        MvPolynomial.coeff_X, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right (single_ne_zero (0 : Fin 1)), add_zero]
    have h1 : (1 + X (0 : Fin 1) : MvPolynomial (Fin 1) F).coeff (Finsupp.single 0 1) = 1 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_one,
        MvPolynomial.coeff_X, ite_eq_right (fun h ↦ (single_ne_zero (0 : Fin 1)) h.symm),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
    rw [hm, MvPolynomial.coeff_monomial] at h0 h1
    by_cases hm0 : m = 0 <;> [subst hm0; skip]
    · simp [(single_ne_zero (0 : Fin 1)).symm] at h1
    · simp [hm0] at h0
  · intro hsub; let f : PolynomialFamily F := ⟨fun _ ↦ 2, fun _ ↦ (X 0 + X 1) ^ 2⟩
    have hf_g : f ∈ VPk 1 .g F := by
      refine (mem_VPk_iff).mpr ⟨PolynomiallyBounded.const 2, fun _ ↦ 2,
        PolynomiallyBounded.const 2, fun _ ↦ ?_⟩
      let ℓ : AffineForm F (Fin 2) := ⟨0, Finsupp.single 0 1 + Finsupp.single 1 1⟩
      have hℓ : ℓ.toMvPolynomial = X 0 + X 1 := by
        rw [AffineForm.toMvPolynomial_mk, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_two]; simp
      exact ⟨LayeredABP.ofWidthOneFactors [ℓ, ℓ], LayeredABP.ofWidthOneFactors_hasLabelType
        (fun _ _ ↦ satisfiesLabel_g _), le_rfl,
        by simp [LayeredABP.ofWidthOneFactors_evalPoly, hℓ, sq, f]⟩
    obtain ⟨_, _, _, hB⟩ := (mem_VPk_iff).mp (hsub hf_g); obtain ⟨B, hBt, _, hev⟩ := hB 0
    have hdeg : degPolyHom (B.widthOneFactors.map AffineForm.toMvPolynomial).prod =
        Polynomial.C (B.widthOneFactors.map AffineForm.toMvPolynomial).prod * Polynomial.X ^ 2 := by
      rw [B.prod_widthOneFactors, hev]; simp only [f, map_pow, map_add, degPolyHom_X]; ring
    obtain ⟨m, c, hm⟩ := exists_monomial_of_w_prod_of_isHomogeneous B.widthOneFactors
      (LayeredABP.hasLabelType_width_one_iff.mp hBt) hdeg
    rw [B.prod_widthOneFactors, hev] at hm
    change ((X (0 : Fin 2) + X 1) ^ 2 : MvPolynomial (Fin 2) F) = MvPolynomial.monomial m c at hm
    have hsq_exp : ((X (0 : Fin 2) + X 1) ^ 2 : MvPolynomial (Fin 2) F) =
        X 0 * X 0 + C 2 * (X 0 * X 1) + X 1 * X 1 := by rw [map_ofNat]; ring
    have h0 : ((X (0 : Fin 2) + X 1) ^ 2 : MvPolynomial (Fin 2) F).coeff
        (Finsupp.single 0 1 + Finsupp.single 0 1) = 1 := by
      rw [hsq_exp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, coeff_X_mul_X, MvPolynomial.coeff_C_mul, coeff_X_mul_X, coeff_X_mul_X,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right (ne_single_pair (by decide)),
        ite_eq_right (ne_single_pair (by decide))]; simp
    have h1 : ((X (0 : Fin 2) + X 1) ^ 2 : MvPolynomial (Fin 2) F).coeff
        (Finsupp.single 1 1 + Finsupp.single 1 1) = 1 := by
      rw [hsq_exp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, coeff_X_mul_X, MvPolynomial.coeff_C_mul, coeff_X_mul_X, coeff_X_mul_X,
        ite_eq_right (ne_single_pair (by decide)), ite_eq_right (ne_single_pair (by decide)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; simp
    rw [hm, MvPolynomial.coeff_monomial] at h0 h1
    by_cases hm0 : m = Finsupp.single 0 1 + Finsupp.single 0 1
    · subst hm0; simp [ne_single_pair (by decide : ({0, 0} : Finset (Fin 2)) ≠ {1, 1})] at h1
    · simp [hm0] at h0
  · intro hsub; let f : PolynomialFamily F := ⟨fun _ ↦ 4, fun _ ↦ X 0 * X 1 + X 2 * X 3⟩
    have hf_2 : f ∈ VPk 2 .wst F := by
      refine (mem_VPk_iff).mpr ⟨PolynomiallyBounded.const 4, fun _ ↦ 0,
        PolynomiallyBounded.const 0, fun _ ↦ ?_⟩
      let B : LayeredABP F (Fin 4) 2 :=
        { length := 0, src := ![affineVar 0, affineVar 2], layers := Fin.elim0,
          snk := ![affineVar 1, affineVar 3] }
      refine ⟨B, ?_, le_rfl, by rw [B.evalPoly_eq]; simp [B, LayeredABP.matProd_zero,
        dotProduct, Fin.sum_univ_two, f]⟩
      rw [LayeredABP.hasLabelType_iff]
      exact ⟨fun i ↦ by fin_cases i <;> simp [B], fun l ↦ l.elim0,
        fun j ↦ by fin_cases j <;> simp [B]⟩
    obtain ⟨_, _, _, hB⟩ := (mem_VPk_iff).mp (hsub hf_2); obtain ⟨B, _, _, hev⟩ := hB 0
    have hprod_eq : (B.widthOneFactors.map AffineForm.toMvPolynomial).prod =
        X 0 * X 1 + X 2 * X 3 := by rw [B.prod_widthOneFactors, hev]
    have hne_q : (X (0 : Fin 4) * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) F) ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun p : MvPolynomial (Fin 4) F ↦
        p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h0
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_X, coeff_X_mul_X,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), ite_eq_right (ne_single_pair (by decide))]
        at h; simp at h
    have hdeg : (degPolyHom (B.widthOneFactors.map AffineForm.toMvPolynomial).prod).natDegree =
        2 := by
      rw [hprod_eq, show degPolyHom (X (0 : Fin 4) * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) F) =
          Polynomial.C (X 0 * X 1 + X 2 * X 3) * Polynomial.X ^ 2 by
        simp only [map_add, map_mul, degPolyHom_X]; ring,
        Polynomial.natDegree_C_mul hne_q, Polynomial.natDegree_X_pow]
    obtain ⟨ℓ₁, ℓ₂, hℓ⟩ := exists_two_affine_of_deg_two B.widthOneFactors hdeg
    exact quad_four_ne_mul_affine ℓ₁ ℓ₂ (hprod_eq.symm.trans hℓ)

end Proposition5_9

/-! ### 4. Proposition 5.10: Width-1 ABP Classes are Closed Under Approximation -/

section Proposition5_10

private def HasLimitAtZero {F : Type u} [Field F] (u : RatFunc F) (c : F) : Prop :=
  ∃ a b : Polynomial F, b.coeff 0 ≠ 0 ∧
    u * algebraMap (Polynomial F) (RatFunc F) b = algebraMap (Polynomial F) (RatFunc F) a ∧
    a.coeff 0 = c * b.coeff 0

private theorem HasLimitAtZero.unique {F : Type u} [Field F] {u : RatFunc F} {c₁ c₂ : F}
    (h₁ : HasLimitAtZero u c₁) (h₂ : HasLimitAtZero u c₂) : c₁ = c₂ := by
  obtain ⟨a₁, b₁, hb₁, hu₁, hc₁⟩ := h₁; obtain ⟨a₂, b₂, hb₂, hu₂, hc₂⟩ := h₂
  have hpoly : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective (Polynomial F) (RatFunc F)
    (by rw [map_mul, map_mul, ← hu₁, ← hu₂]; ring)
  have h0 := congrArg (fun p : Polynomial F ↦ p.coeff 0) hpoly
  simp only [Polynomial.mul_coeff_zero, hc₁, hc₂] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h0 :
    (c₁ - c₂) * (b₁.coeff 0 * b₂.coeff 0) = 0)).resolve_right (mul_ne_zero hb₁ hb₂))

private theorem hasLimitAtZero_algebraMap {F : Type u} [Field F] (c : F) :
    HasLimitAtZero (algebraMap F (RatFunc F) c) c :=
  ⟨Polynomial.C c, 1, by simp,
    by simp [IsScalarTower.algebraMap_apply F (Polynomial F) (RatFunc F)], by simp⟩

private theorem hasLimitAtZero_zero {F : Type u} [Field F] : HasLimitAtZero (0 : RatFunc F) 0 := by
  simpa using hasLimitAtZero_algebraMap (0 : F)

private theorem hasLimitAtZero_one {F : Type u} [Field F] : HasLimitAtZero (1 : RatFunc F) 1 := by
  simpa using hasLimitAtZero_algebraMap (1 : F)

private theorem hasLimitAtZero_eps {F : Type u} [Field F] : HasLimitAtZero (eps F) 0 :=
  ⟨Polynomial.X, 1, by simp, by simp [eps_eq], by simp⟩

private theorem HasLimitAtZero.add {F : Type u} [Field F] {u v : RatFunc F} {c₁ c₂ : F}
    (h₁ : HasLimitAtZero u c₁) (h₂ : HasLimitAtZero v c₂) : HasLimitAtZero (u + v) (c₁ + c₂) := by
  obtain ⟨a₁, b₁, hb₁, hu₁, hc₁⟩ := h₁; obtain ⟨a₂, b₂, hb₂, hu₂, hc₂⟩ := h₂
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by simp [hb₁, hb₂], ?_, by simp [hc₁, hc₂]; ring⟩
  simp only [map_add, map_mul]
  linear_combination (algebraMap (Polynomial F) (RatFunc F) b₂) * hu₁ +
    (algebraMap (Polynomial F) (RatFunc F) b₁) * hu₂

private theorem HasLimitAtZero.mul {F : Type u} [Field F] {u v : RatFunc F} {c₁ c₂ : F}
    (h₁ : HasLimitAtZero u c₁) (h₂ : HasLimitAtZero v c₂) : HasLimitAtZero (u * v) (c₁ * c₂) := by
  obtain ⟨a₁, b₁, hb₁, hu₁, hc₁⟩ := h₁; obtain ⟨a₂, b₂, hb₂, hu₂, hc₂⟩ := h₂
  refine ⟨a₁ * a₂, b₁ * b₂, by simp [hb₁, hb₂], ?_, by simp [hc₁, hc₂]; ring⟩
  simp only [map_mul]
  linear_combination (v * algebraMap (Polynomial F) (RatFunc F) b₂) * hu₁ +
    (algebraMap (Polynomial F) (RatFunc F) a₁) * hu₂

private theorem HasLimitAtZero.pow {F : Type u} [Field F] {u : RatFunc F} {c : F}
    (h : HasLimitAtZero u c) (k : ℕ) : HasLimitAtZero (u ^ k) (c ^ k) := by
  induction k with
  | zero => simpa using hasLimitAtZero_one (F := F)
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul h

private theorem HasLimitAtZero.finset_sum {F ι : Type*} [Field F] {s : Finset ι}
    {u : ι → RatFunc F} {c : ι → F} (h : ∀ i ∈ s, HasLimitAtZero (u i) (c i)) :
    HasLimitAtZero (∑ i ∈ s, u i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLimitAtZero_zero (F := F)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem poly_factor_X_pow {F : Type u} [Field F] {p : Polynomial F} (hp : p ≠ 0) :
    ∃ (m : ℕ) (p' : Polynomial F), p'.coeff 0 ≠ 0 ∧ p = Polynomial.X ^ m * p' := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases h0 : p.coeff 0 = 0
    · obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
      have hq_ne : q ≠ 0 := by rintro rfl; simp only [mul_zero] at hq; exact hp hq
      obtain ⟨m, p', hp', hqp⟩ := ih q.natDegree
        (by rw [← hn, hq, Polynomial.natDegree_X_mul hq_ne]; omega) hq_ne rfl
      exact ⟨m + 1, p', hp', by rw [hq, hqp, pow_succ', mul_assoc]⟩
    · exact ⟨0, p, h0, by simp⟩

private theorem exists_order_ratFunc {F : Type u} [Field F] {r : RatFunc F} (hr : r ≠ 0) :
    ∃ (k : ℤ) (c : F), c ≠ 0 ∧ HasLimitAtZero (eps F ^ (-k) * r) c := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial F)) r
  have hb_ne : (b : Polynomial F) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    rw [ha0, map_zero] at hab
    exact hr ((mul_eq_zero.mp hab).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hb_ne))
  obtain ⟨m, a', ha', ha_eq⟩ := poly_factor_X_pow ha_ne
  obtain ⟨n, b', hb', hb_eq⟩ := poly_factor_X_pow hb_ne
  refine ⟨(m : ℤ) - n, a'.coeff 0 / b'.coeff 0, div_ne_zero ha' hb',
    a', b', hb', ?_, by field_simp [hb']⟩
  have heps := eps_ne_zero F
  have h1 : r * (eps F ^ n * algebraMap (Polynomial F) (RatFunc F) b') =
      eps F ^ m * algebraMap (Polynomial F) (RatFunc F) a' := by
    simpa [ha_eq, hb_eq, map_mul, map_pow, eps_eq] using hab
  have hpow : eps F ^ (-((m : ℤ) - n)) * eps F ^ (m : ℤ) = eps F ^ (n : ℤ) := by
    rw [← zpow_add₀ heps]; congr 1; ring
  have hn0 : eps F ^ (n : ℤ) ≠ 0 := zpow_ne_zero n heps
  calc eps F ^ (-((m : ℤ) - n)) * r * algebraMap (Polynomial F) (RatFunc F) b'
      = eps F ^ (-((m : ℤ) - n)) * (eps F ^ (n : ℤ))⁻¹ *
          (r * (eps F ^ (n : ℤ) * algebraMap (Polynomial F) (RatFunc F) b')) := by field_simp [hn0]
    _ = eps F ^ (-((m : ℤ) - n)) * (eps F ^ (n : ℤ))⁻¹ *
          (eps F ^ (m : ℤ) * algebraMap (Polynomial F) (RatFunc F) a') := by
        simpa only [zpow_natCast] using
          congrArg (eps F ^ (-((m : ℤ) - n)) * (eps F ^ (n : ℤ))⁻¹ * ·) h1
    _ = (eps F ^ (-((m : ℤ) - n)) * eps F ^ (m : ℤ)) * (eps F ^ (n : ℤ))⁻¹ *
          algebraMap (Polynomial F) (RatFunc F) a' := by ring
    _ = algebraMap (Polynomial F) (RatFunc F) a' := by rw [hpow, mul_inv_cancel₀ hn0, one_mul]

private def PolyHasLimitAtZero {F : Type u} [Field F] {σ : Type*}
    (g : MvPolynomial σ (RatFunc F)) (f : MvPolynomial σ F) : Prop :=
  ∀ m : σ →₀ ℕ, HasLimitAtZero (g.coeff m) (f.coeff m)

private theorem PolyHasLimitAtZero.unique {F : Type u} [Field F] {σ : Type*}
    {g : MvPolynomial σ (RatFunc F)} {f₁ f₂ : MvPolynomial σ F}
    (h₁ : PolyHasLimitAtZero g f₁) (h₂ : PolyHasLimitAtZero g f₂) : f₁ = f₂ :=
  MvPolynomial.ext _ _ fun m ↦ (h₁ m).unique (h₂ m)

private theorem PolyHasLimitAtZero.mul {F : Type u} [Field F] {σ : Type*}
    {g₁ g₂ : MvPolynomial σ (RatFunc F)} {f₁ f₂ : MvPolynomial σ F}
    (h₁ : PolyHasLimitAtZero g₁ f₁) (h₂ : PolyHasLimitAtZero g₂ f₂) :
    PolyHasLimitAtZero (g₁ * g₂) (f₁ * f₂) := by
  classical
  intro m; rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  exact HasLimitAtZero.finset_sum fun p _ ↦ (h₁ p.1).mul (h₂ p.2)

private theorem PolyHasLimitAtZero.of_approxPoly {F : Type u} [Field F] {n e : ℕ}
    {f : MvPolynomial (Fin n) F} {g : MvPolynomial (Fin n) (RatFunc F)}
    (h : ApproxPoly f e g) : PolyHasLimitAtZero g f := by
  obtain ⟨cs, h0, hg⟩ := approxPoly_iff.mp h
  intro m; rw [hg, MvPolynomial.coeff_sum]
  rw [show f.coeff m = ∑ i : Fin (e + 1), if i = 0 then f.coeff m else 0 by simp]
  refine HasLimitAtZero.finset_sum fun i _ ↦ ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  by_cases hi : i = 0
  · subst hi; simp [h0, hasLimitAtZero_algebraMap]
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv)
    have hpow : HasLimitAtZero (eps F ^ i.val) 0 := by
      simpa [zero_pow (Nat.ne_of_gt hpos)] using (hasLimitAtZero_eps (F := F)).pow i.val
    simpa [hi] using hpow.mul (hasLimitAtZero_algebraMap ((cs i).coeff m))

private theorem rescale_affineForm_ratFunc {F : Type u} [Field F] {σ : Type*}
    {t : LabelType} (ℓ : AffineForm (RatFunc F) σ) (hℓ : SatisfiesLabel t ℓ)
    (hne : ℓ.toMvPolynomial ≠ 0) :
    ∃ (d : ℤ) (k : AffineForm F σ), SatisfiesLabel t k ∧ k.toMvPolynomial ≠ 0 ∧
      PolyHasLimitAtZero (C (eps F ^ (-d)) * ℓ.toMvPolynomial) k.toMvPolynomial := by
  classical
  cases t with
  | wst =>
    rcases satisfiesLabel_wst_iff.mp hℓ with hlin | ⟨x, hc, hlin⟩
    · have hc_ne : ℓ.const ≠ 0 := fun hc0 ↦
        hne (by rw [AffineForm.toMvPolynomial_mk, hc0, hlin]; simp)
      obtain ⟨d, c, hc', hlim⟩ := exists_order_ratFunc hc_ne
      refine ⟨d, affineConst c, satisfiesLabel_affineConst .wst c, by simpa using hc', fun m ↦ ?_⟩
      rw [AffineForm.toMvPolynomial_mk, hlin, Finsupp.sum_zero_index, add_zero,
        toMvPolynomial_affineConst, ← map_mul, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
      split_ifs <;> first | exact hlim | exact hasLimitAtZero_zero
    · refine ⟨0, affineVar x, satisfiesLabel_affineVar .wst x, by simp [X_ne_zero x], fun m ↦ ?_⟩
      rw [neg_zero, zpow_zero, map_one, one_mul, AffineForm.toMvPolynomial_mk, hc, hlin,
        map_zero, zero_add, Finsupp.sum_single_index (by simp), map_one, one_mul,
        toMvPolynomial_affineVar, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      split_ifs <;> first | exact hasLimitAtZero_one | exact hasLimitAtZero_zero
  | w | wPlus | g =>
    let coeffVal : Option σ → RatFunc F | none => ℓ.const | some x => ℓ.linear x
    let S : Finset (Option σ) := (if ℓ.const = 0 then ∅ else {none}) ∪ ℓ.linear.support.image some
    have hS_ne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; apply hne
      have hc0 : ℓ.const = 0 := by
        by_contra h; have hmem : none ∈ S := by simp [S, h]
        rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
      have hlin0 : ℓ.linear = 0 := by
        ext x; by_contra hx
        have hmem : some x ∈ S := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x, Finsupp.mem_support_iff.mpr hx, rfl⟩)
        rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
      rw [AffineForm.toMvPolynomial_mk, hc0, hlin0]; simp
    have hS_nz : ∀ o ∈ S, coeffVal o ≠ 0 := fun o ho ↦ by
      simp only [S, Finset.mem_union, Finset.mem_image] at ho
      rcases ho with h1 | ⟨x, hx, rfl⟩
      · split_ifs at h1 with hc0
        · exact absurd h1 (Finset.notMem_empty _)
        · rw [Finset.mem_singleton.mp h1]; exact hc0
      · exact Finsupp.mem_support_iff.mp hx
    choose ord limVal hlim_nz hlim_ok using fun o : S ↦ exists_order_ratFunc (hS_nz o.1 o.2)
    obtain ⟨o₀, _, ho₀_min⟩ := (Finset.univ : Finset S).exists_min_image ord
      ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩, Finset.mem_univ _⟩
    let d : ℤ := ord o₀
    have hlim_all : ∀ o : S, HasLimitAtZero (eps F ^ (-d) * coeffVal o.1)
        (if ord o = d then limVal o else 0) := fun o ↦ by
      have hle : d ≤ ord o := ho₀_min o (Finset.mem_univ o)
      by_cases heq : ord o = d
      · simpa [heq] using hlim_ok o
      · simp only [heq, ↓reduceIte]
        let n : ℕ := (ord o - d).toNat; have hn_pos : 0 < n := by omega
        rw [show eps F ^ (-d) * coeffVal o.1 = eps F ^ n * (eps F ^ (-ord o) * coeffVal o.1) by
          rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (eps_ne_zero F)]; congr 2; omega]
        simpa [zero_pow (Nat.ne_of_gt hn_pos)] using
          ((hasLimitAtZero_eps (F := F)).pow n).mul (hlim_ok o)
    let c₀ : F := if h : (none : Option σ) ∈ S then
      if ord ⟨none, h⟩ = d then limVal ⟨none, h⟩ else 0 else 0
    let linFun : σ → F := fun x ↦ if h : (some x : Option σ) ∈ S then
      if ord ⟨some x, h⟩ = d then limVal ⟨some x, h⟩ else 0 else 0
    have hnot_in_S : ∀ x, x ∉ ℓ.linear.support → (some x : Option σ) ∉ S := fun x hx hmem ↦ by
      simp only [S, Finset.mem_union, Finset.mem_image, Option.some.injEq, exists_eq_right] at hmem
      rcases hmem with hleft | hright
      · split_ifs at hleft <;> simp at hleft
      · exact hx hright
    let linSupp : σ →₀ F := Finsupp.onFinset ℓ.linear.support linFun fun x hx ↦ by
      by_contra hnot; exact hx (by simp [linFun, hnot_in_S x hnot])
    let k : AffineForm F σ := ⟨c₀, linSupp⟩
    have hsupp_sub : k.linear.support ⊆ ℓ.linear.support := fun x hx ↦ by
      rw [Finsupp.mem_support_iff] at hx; change linFun x ≠ 0 at hx
      by_contra hnot; exact hx (by simp [linFun, hnot_in_S x hnot])
    have hk_lim_const : HasLimitAtZero (eps F ^ (-d) * ℓ.const) k.const := by
      change HasLimitAtZero (eps F ^ (-d) * coeffVal none) c₀
      by_cases h : (none : Option σ) ∈ S
      · simpa [c₀, h] using hlim_all ⟨none, h⟩
      · have hc0 : ℓ.const = 0 := by by_contra hc; exact h (by simp [S, hc])
        simp only [c₀, h, coeffVal, hc0, ↓reduceDIte, mul_zero]; exact hasLimitAtZero_zero
    have hk_lim_lin : ∀ x, HasLimitAtZero (eps F ^ (-d) * ℓ.linear x) (k.linear x) := fun x ↦ by
      change HasLimitAtZero (eps F ^ (-d) * coeffVal (some x)) (linFun x)
      by_cases h : (some x : Option σ) ∈ S
      · simpa [linFun, h] using hlim_all ⟨some x, h⟩
      · have hx0 : ℓ.linear x = 0 := by
          by_contra hx; exact h (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x, Finsupp.mem_support_iff.mpr hx, rfl⟩))
        simp only [linFun, h, coeffVal, hx0, ↓reduceDIte, mul_zero]; exact hasLimitAtZero_zero
    have hk_ne : k.toMvPolynomial ≠ 0 := fun hk0 ↦ by
      rcases ho₀ : o₀.1 with _ | x
      · have hconst0 := congrArg (fun p : MvPolynomial σ F ↦ p.coeff 0) hk0
        rw [affineForm_coeff_zero, AddMonoidAlgebra.coeff_zero] at hconst0
        have hmem : (none : Option σ) ∈ S := ho₀ ▸ o₀.2
        have hsub : (⟨none, hmem⟩ : S) = o₀ := Subtype.ext ho₀.symm
        exact hlim_nz o₀ ((by simp only [c₀, hmem, ↓reduceDIte, show ord ⟨none, hmem⟩ = d from
          by rw [hsub], ↓reduceIte]; exact congrArg limVal hsub : c₀ =
            limVal o₀).symm.trans hconst0)
      · have hlin0 := congrArg (fun p : MvPolynomial σ F ↦ p.coeff (Finsupp.single x 1)) hk0
        rw [affineForm_coeff_single, AddMonoidAlgebra.coeff_zero] at hlin0
        have hmem : (some x : Option σ) ∈ S := ho₀ ▸ o₀.2
        have hsub : (⟨some x, hmem⟩ : S) = o₀ := Subtype.ext ho₀.symm
        exact hlim_nz o₀ ((by simp only [linFun, hmem, ↓reduceDIte, show ord ⟨some x, hmem⟩ = d from
          by rw [hsub], ↓reduceIte]; exact congrArg limVal hsub : linFun x =
            limVal o₀).symm.trans hlin0)
    refine ⟨d, k, ?_, hk_ne, fun m ↦ ?_⟩
    · have hcard_le : k.linear.support.card ≤ ℓ.linear.support.card := Finset.card_le_card hsupp_sub
      first
      | exact satisfiesLabel_w_iff.mpr (le_trans hcard_le (satisfiesLabel_w_iff.mp hℓ))
      | exact satisfiesLabel_wPlus_iff.mpr (le_trans hcard_le (satisfiesLabel_wPlus_iff.mp hℓ))
      | exact satisfiesLabel_g k
    · rw [MvPolynomial.coeff_C_mul, AffineForm.toMvPolynomial_mk, AffineForm.toMvPolynomial_mk]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.sum, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C, MvPolynomial.coeff_X, mul_add,
        Finset.mul_sum]
      refine HasLimitAtZero.add (by split_ifs <;> first | exact hk_lim_const |
          simpa using hasLimitAtZero_zero (F := F)) ?_
      rw [Finset.sum_subset hsupp_sub fun x _ hx ↦ by
        rw [Finsupp.notMem_support_iff.mp hx, zero_mul]]
      refine HasLimitAtZero.finset_sum fun x _ ↦ ?_
      split_ifs <;> first | simpa using hk_lim_lin x | simpa using hasLimitAtZero_zero (F := F)

private theorem rescale_list_ratFunc {F : Type u} [Field F] {σ : Type*}
    {t : LabelType} (L : List (AffineForm (RatFunc F) σ))
    (hL : ∀ ℓ ∈ L, SatisfiesLabel t ℓ) (hne : ∀ ℓ ∈ L, ℓ.toMvPolynomial ≠ 0) :
    ∃ (D : ℤ) (K : List (AffineForm F σ)), K.length = L.length ∧
      (∀ k ∈ K, SatisfiesLabel t k) ∧ (K.map AffineForm.toMvPolynomial).prod ≠ 0 ∧
      PolyHasLimitAtZero (C (eps F ^ (-D)) * (L.map AffineForm.toMvPolynomial).prod)
        (K.map AffineForm.toMvPolynomial).prod := by
  classical
  induction L with
  | nil =>
    refine ⟨0, [], rfl, (by simp), (by simp), fun m ↦ ?_⟩
    simp only [neg_zero, zpow_zero, map_one, one_mul, List.map_nil, List.prod_nil]
    change HasLimitAtZero
      ((1 : MvPolynomial σ (RatFunc F)).coeff m) ((1 : MvPolynomial σ F).coeff m)
    rw [MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    split_ifs <;> first | exact hasLimitAtZero_one | exact hasLimitAtZero_zero
  | cons ℓ ℓs ih =>
    obtain ⟨d, k, hk_lbl, hk_ne, hk_lim⟩ := rescale_affineForm_ratFunc ℓ
      (hL ℓ (List.mem_cons.mpr (Or.inl rfl))) (hne ℓ (List.mem_cons.mpr (Or.inl rfl)))
    obtain ⟨D, K, hlen, hK_lbl, hK_ne, hK_lim⟩ := ih
      (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)) (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx))
    refine ⟨d + D, k :: K, by simp [hlen], fun q hq ↦ ?_, mul_ne_zero hk_ne hK_ne, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact hk_lbl
      · exact hK_lbl q hq'
    · rw [show C (eps F ^ (-(d + D))) * ((ℓ :: ℓs).map AffineForm.toMvPolynomial).prod =
        (C (eps F ^ (-d)) * ℓ.toMvPolynomial) *
          (C (eps F ^ (-D)) * (ℓs.map AffineForm.toMvPolynomial).prod) by
        rw [List.map_cons, List.prod_cons, neg_add, zpow_add₀ (eps_ne_zero F), map_mul]; ring,
        List.map_cons, List.prod_cons]
      exact hk_lim.mul hK_lim

private theorem satisfiesLabel_mapRange {F G : Type*} [Semiring F] [Semiring G]
    (φ : F →+* G) {σ : Type*} {t : LabelType} (ℓ : AffineForm F σ) (hℓ : SatisfiesLabel t ℓ) :
    SatisfiesLabel t (⟨φ ℓ.const, ℓ.linear.mapRange φ (map_zero φ)⟩ : AffineForm G σ) := by
  cases t with
  | wst =>
    rcases satisfiesLabel_wst_iff.mp hℓ with hlin | ⟨x, hc, hlin⟩
    · exact satisfiesLabel_wst_iff.mpr (Or.inl (by simp [hlin]))
    · refine satisfiesLabel_wst_iff.mpr (Or.inr ⟨x, by simp [hc], ?_⟩)
      ext y; by_cases hy : x = y <;> simp [hlin, hy]
  | w =>
    exact satisfiesLabel_w_iff.mpr (le_trans
      (Finset.card_le_card (Finsupp.support_mapRange (f := φ) (hf := map_zero φ)))
      (satisfiesLabel_w_iff.mp hℓ))
  | wPlus =>
    exact satisfiesLabel_wPlus_iff.mpr (le_trans
      (Finset.card_le_card (Finsupp.support_mapRange (f := φ) (hf := map_zero φ)))
      (satisfiesLabel_wPlus_iff.mp hℓ))
  | g => exact satisfiesLabel_g _

private theorem VPk_one_subset_polyApproxClosure (t : LabelType) (F : Type u) [Field F] :
    VPk 1 t F ⊆ polyApproxClosure (VPk 1 t) F := by
  intro f hf; obtain ⟨hv, L, hL, hB⟩ := (mem_VPk_iff).mp hf
  let mapForm : ∀ {n : ℕ}, AffineForm F (Fin n) → AffineForm (RatFunc F) (Fin n) :=
    fun ℓ ↦ ⟨algebraMap F (RatFunc F) ℓ.const,
      ℓ.linear.mapRange (algebraMap F (RatFunc F)) (map_zero _)⟩
  have hmap_poly : ∀ {n : ℕ} (ℓ : AffineForm F (Fin n)), (mapForm ℓ).toMvPolynomial =
      MvPolynomial.map (algebraMap F (RatFunc F)) ℓ.toMvPolynomial := fun ℓ ↦ by
    rw [AffineForm.toMvPolynomial_mk, AffineForm.toMvPolynomial_mk, map_add, MvPolynomial.map_C]
    congr 1; rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    simp only [Finsupp.sum, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  let g : PolynomialFamily (RatFunc F) :=
    ⟨f.vars, fun n ↦ MvPolynomial.map (algebraMap F (RatFunc F)) (f.poly n)⟩
  refine (mem_polyApproxClosure_iff).mpr ⟨fun _ ↦ 0, g, PolynomiallyBounded.const 0, ?_,
    fun _ ↦ rfl, fun n ↦ by simpa [g] using approxPoly_self (f.poly n)⟩
  refine (mem_VPk_iff).mpr ⟨hv, L, hL, fun n ↦ ?_⟩
  obtain ⟨B, hBt, hlen, hev⟩ := hB n
  let B' : LayeredABP (RatFunc F) (Fin (f.vars n)) 1 :=
    { length := B.length, src := fun i ↦ mapForm (B.src i),
      layers := fun l i j ↦ mapForm (B.layers l i j), snk := fun j ↦ mapForm (B.snk j) }
  refine ⟨B', ?_, hlen, ?_⟩
  · rw [LayeredABP.hasLabelType_iff] at hBt ⊢
    exact ⟨fun i ↦ satisfiesLabel_mapRange _ _ (hBt.1 i),
      fun l i j ↦ satisfiesLabel_mapRange _ _ (hBt.2.1 l i j),
      fun j ↦ satisfiesLabel_mapRange _ _ (hBt.2.2 j)⟩
  · dsimp only [g]; rw [← hev, LayeredABP.evalPoly_width_one, LayeredABP.evalPoly_width_one]
    simp only [B', hmap_poly, map_mul, map_prod]

/-- **Proposition 5.10**: `VPk 1 t F` is closed under approximation for every `t : LabelType`
and every field `F`. -/
theorem proposition_5_10 (t : LabelType) (F : Type u) [Field F] :
    VPk 1 t F = approxClosure (VPk 1 t) F := by
  refine Set.Subset.antisymm
    ((VPk_one_subset_polyApproxClosure t F).trans (polyApproxClosure_subset_approxClosure _ F)) ?_
  intro f hf; obtain ⟨e, g, hg, hv, happ⟩ := (mem_approxClosure_iff).mp hf
  obtain ⟨hgv, L, hL, hB⟩ := (mem_VPk_iff).mp hg
  have hfv : PolynomiallyBounded f.vars := by
    have : f.vars = g.vars := funext fun n ↦ (hv n).symm; exact this ▸ hgv
  refine (mem_VPk_iff).mpr ⟨hfv, fun n ↦ L n + 2, hL.add (PolynomiallyBounded.const 2), fun n ↦ ?_⟩
  obtain ⟨B, hBt, hlen, hev⟩ := hB n
  let factors := B.widthOneFactors.map (AffineForm.rename (Fin.cast (hv n)))
  have hcast_inj : Function.Injective (Fin.cast (hv n)) := fun a b h ↦
    Fin.ext (by simpa using congrArg Fin.val h)
  have hfac_lbl : ∀ ℓ ∈ factors, SatisfiesLabel t ℓ := fun ℓ hℓ ↦ by
    rcases List.mem_map.mp hℓ with ⟨ℓ₀, hℓ₀, rfl⟩
    exact satisfiesLabel_rename_of_inj hcast_inj
      (LayeredABP.hasLabelType_width_one_iff.mp hBt ℓ₀ hℓ₀)
  have hfac_prod : (factors.map AffineForm.toMvPolynomial).prod =
      MvPolynomial.rename (Fin.cast (hv n)) (g.poly n) := by
    rw [← hev, ← B.prod_widthOneFactors, map_list_prod]
    simp [factors, List.map_map, Function.comp_def, AffineForm.toMvPolynomial_rename]
  have hlim_g : PolyHasLimitAtZero (factors.map AffineForm.toMvPolynomial).prod (f.poly n) := by
    rw [hfac_prod]; exact PolyHasLimitAtZero.of_approxPoly (happ n)
  have hzero_case : f.poly n = 0 → ∃ B₀ : LayeredABP F (Fin (f.vars n)) 1,
      B₀.HasLabelType t ∧ B₀.length ≤ L n + 2 ∧ B₀.evalPoly = f.poly n := fun hf0 ↦
    ⟨LayeredABP.ofWidthOneFactors [0], LayeredABP.ofWidthOneFactors_hasLabelType (fun q hq ↦ by
      rw [List.mem_singleton.mp hq]; exact satisfiesLabel_zero t),
      by simp [LayeredABP.ofWidthOneFactors_length],
      by simp [LayeredABP.ofWidthOneFactors_evalPoly, hf0]⟩
  by_cases hhas0 : ∃ ℓ ∈ factors, ℓ.toMvPolynomial = 0
  · obtain ⟨ℓ, hℓ, hℓ0⟩ := hhas0
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨ℓ, hℓ, hℓ0⟩)] at hlim_g
    exact hzero_case (hlim_g.unique fun m ↦ by
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact hasLimitAtZero_zero)
  · push Not at hhas0
    obtain ⟨D, K, hKlen, hKlbl, hKne, hKlim⟩ := rescale_list_ratFunc factors hfac_lbl hhas0
    rcases lt_trichotomy D 0 with hneg | rfl | hpos
    · let r : ℕ := (-D).toNat; have hr_pos : 0 < r := by omega
      have hlim0 : PolyHasLimitAtZero
          (C (eps F ^ (-D)) * (factors.map AffineForm.toMvPolynomial).prod) 0 := fun m ↦ by
        rw [MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_zero, show -D = (r : ℤ) by omega,
          zpow_natCast]
        simpa [zero_pow (Nat.ne_of_gt hr_pos)] using
          ((hasLimitAtZero_eps (F := F)).pow r).mul (hlim_g m)
      exact absurd (hKlim.unique hlim0) hKne
    · refine ⟨LayeredABP.ofWidthOneFactors K, LayeredABP.ofWidthOneFactors_hasLabelType hKlbl,
        by rw [LayeredABP.ofWidthOneFactors_length, hKlen]
           simp only [factors, List.length_map, B.widthOneFactors_length]; omega,
        by rw [LayeredABP.ofWidthOneFactors_evalPoly, hlim_g.unique (by simpa using hKlim)]⟩
    · let r : ℕ := D.toNat; have hr_pos : 0 < r := by omega
      have hlim0 : PolyHasLimitAtZero (factors.map AffineForm.toMvPolynomial).prod 0 := fun m ↦ by
        rw [show (factors.map AffineForm.toMvPolynomial).prod =
          C (eps F ^ r) * (C (eps F ^ (-D)) * (factors.map AffineForm.toMvPolynomial).prod) by
          rw [← mul_assoc, ← map_mul, ← zpow_natCast, ← zpow_add₀ (eps_ne_zero F),
            show (r : ℤ) + -D = 0 by omega, zpow_zero, map_one, one_mul],
          MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_zero]
        simpa [zero_pow (Nat.ne_of_gt hr_pos)] using
          ((hasLimitAtZero_eps (F := F)).pow r).mul (hKlim m)
      exact hzero_case (hlim_g.unique hlim0)

/-- Corollary of Proposition 5.10: `VPk 1 t F` also equals `polyApproxClosure (VPk 1 t) F`. -/
theorem proposition_5_10_poly (t : LabelType) (F : Type u) [Field F] :
    VPk 1 t F = polyApproxClosure (VPk 1 t) F :=
  Set.Subset.antisymm (VPk_one_subset_polyApproxClosure t F)
    ((polyApproxClosure_subset_approxClosure _ F).trans (proposition_5_10 t F).symm.subset)

end Proposition5_10

/-! ### 5. Proposition 5.11 and Remark 5.12: Nondeterminism in Width-1 ABPs -/

section Proposition5_11

private noncomputable def restrictX {F : Type*} [Zero F] {n p : ℕ}
    (ℓ : AffineForm F (Fin (n + p))) : AffineForm F (Fin n) :=
  ⟨ℓ.const, Finsupp.equivFunOnFinite.symm fun i ↦ ℓ.linear (Fin.castAdd p i)⟩

private def evalB {F : Type*} [Semiring F] {n p : ℕ}
    (e : Fin p → Bool) (ℓ : AffineForm F (Fin (n + p))) : F :=
  ℓ.const + ∑ j : Fin p, ℓ.linear (Fin.natAdd n j) * (bif e j then 1 else 0)

private theorem projection_booleanAssignment_of_xOnly {F : Type*} [CommSemiring F] {n p : ℕ}
    (e : Fin p → Bool) (ℓ : AffineForm F (Fin (n + p)))
    (hx : ∀ j : Fin p, ℓ.linear (Fin.natAdd n j) = 0) :
    projection (booleanAssignment e) ℓ.toMvPolynomial = (restrictX ℓ).toMvPolynomial := by
  rw [AffineForm.toMvPolynomial_mk, AffineForm.toMvPolynomial_mk, map_add, projection_C]
  congr 1; rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum, Fin.sum_univ_add]
  have hright : ∑ j : Fin p, (projection (booleanAssignment e))
      (C (ℓ.linear (Fin.natAdd n j)) * X (Fin.natAdd n j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hx j]
  rw [hright, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [restrictX, booleanAssignment, Fin.append_left]

private theorem projection_booleanAssignment_of_bOnly {F : Type*} [CommSemiring F] {n p : ℕ}
    (e : Fin p → Bool) (ℓ : AffineForm F (Fin (n + p)))
    (hb : ∀ i : Fin n, ℓ.linear (Fin.castAdd p i) = 0) :
    projection (booleanAssignment e) ℓ.toMvPolynomial = C (evalB e ℓ) := by
  rw [AffineForm.toMvPolynomial_mk, map_add, projection_C, evalB, map_add, map_sum]
  congr 1; rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum, Fin.sum_univ_add]
  have hleft : ∑ i : Fin n, (projection (booleanAssignment e))
      (C (ℓ.linear (Fin.castAdd p i)) * X (Fin.castAdd p i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hb i]
  rw [hleft, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by cases h : e j <;> simp [booleanAssignment, h]

private theorem restrictX_satisfiesLabel {F : Type*} [Zero F] [One F] {n p : ℕ}
    {t : LabelType} {ℓ : AffineForm F (Fin (n + p))} (hℓ : SatisfiesLabel t ℓ) :
    SatisfiesLabel t (restrictX ℓ) := by
  cases t with
  | wst =>
    rcases satisfiesLabel_wst_iff.mp hℓ with hlin | ⟨z, hc, hlin⟩
    · exact satisfiesLabel_wst_iff.mpr (Or.inl (by ext i; simp [restrictX, hlin]))
    · induction z using Fin.addCases with
      | left i =>
        refine satisfiesLabel_wst_iff.mpr (Or.inr ⟨i, hc, ?_⟩)
        ext i'; simp [restrictX, hlin, Finsupp.single_apply]
      | right j =>
        refine satisfiesLabel_wst_iff.mpr (Or.inl ?_)
        ext i; simp [restrictX, hlin, show Fin.natAdd n j ≠ Fin.castAdd p i from fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega]
  | w | wPlus =>
    have hcard : (restrictX ℓ).linear.support.card ≤ ℓ.linear.support.card := by
      let emb : Fin n ↪ Fin (n + p) := ⟨Fin.castAdd p, fun _ _ h ↦
        Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub : (restrictX ℓ).linear.support.map emb ⊆ ℓ.linear.support := fun z hz ↦ by
        rcases Finset.mem_map.mp hz with ⟨i, hi, rfl⟩
        rw [Finsupp.mem_support_iff] at hi ⊢; dsimp [restrictX, emb] at hi ⊢; exact hi
      exact (Finset.card_map emb).symm.trans_le (Finset.card_le_card hsub)
    first
    | exact satisfiesLabel_w_iff.mpr (le_trans hcard (satisfiesLabel_w_iff.mp hℓ))
    | exact satisfiesLabel_wPlus_iff.mpr (le_trans hcard (satisfiesLabel_wPlus_iff.mp hℓ))
  | g => exact satisfiesLabel_g _

private theorem list_perm_filter {α : Type*} (p : α → Bool) (L : List α) :
    L.Perm (L.filter (fun x ↦ !p x) ++ L.filter p) := by
  induction L with | nil => simp | cons a as ih =>
    by_cases ha : p a
    · simp only [List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (ih.cons a).trans List.perm_middle.symm
    · have ha' : p a = false := Bool.eq_false_iff.mpr ha
      simp only [List.filter_cons, ha', Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]; exact ih.cons a

private theorem VPk_one_eq_VNPk_one_of_rank_le_one {t : LabelType} (ht : t.rank ≤ 1)
    (F : Type u) [Field F] : VPk 1 t F = VNPk 1 t F := by
  classical
  refine Set.Subset.antisymm (subset_nondetClosure _) ?_
  intro f hf; obtain ⟨g, p, q, hg, _hp, hq, hv, heq⟩ := (mem_nondetClosure_iff).mp hf
  obtain ⟨hgv, L, hL, hB⟩ := (mem_VPk_iff).mp hg
  have hfv : PolynomiallyBounded f.vars :=
    (hgv.comp hq).mono_of_le fun n ↦ by dsimp only; rw [hv n]; exact Nat.le_add_right _ _
  refine (mem_VPk_iff).mpr ⟨hfv, fun n ↦ L (q n) + 3,
    (hL.comp hq).add (PolynomiallyBounded.const 3), fun n ↦ ?_⟩
  obtain ⟨B, hBt, hlen, hev⟩ := hB (q n)
  let factors := B.widthOneFactors.map (AffineForm.rename (Fin.cast (hv n)))
  have hcast_inj : Function.Injective (Fin.cast (hv n)) := fun a b h ↦
    Fin.ext (by simpa using congrArg Fin.val h)
  have hfac_lbl : ∀ ℓ ∈ factors, SatisfiesLabel t ℓ := fun ℓ hℓ ↦ by
    rcases List.mem_map.mp hℓ with ⟨ℓ₀, hℓ₀, rfl⟩
    exact satisfiesLabel_rename_of_inj hcast_inj
      (LayeredABP.hasLabelType_width_one_iff.mp hBt ℓ₀ hℓ₀)
  have hfac_card : ∀ ℓ ∈ factors, ℓ.linear.support.card ≤ 1 := fun ℓ hℓ ↦
    satisfiesLabel_w_iff.mp (satisfiesLabel_of_rank_le ht (hfac_lbl ℓ hℓ))
  let isXOnly : AffineForm F (Fin (f.vars n + p n)) → Bool :=
    fun ℓ ↦ decide (∀ j : Fin (p n), ℓ.linear (Fin.natAdd (f.vars n) j) = 0)
  let xFactors := factors.filter isXOnly; let bFactors := factors.filter fun ℓ ↦ !isXOnly ℓ
  have hx_prop : ∀ ℓ ∈ xFactors, ∀ j : Fin (p n), ℓ.linear (Fin.natAdd (f.vars n) j) = 0 :=
    fun ℓ hℓ ↦ of_decide_eq_true (List.mem_filter.mp hℓ).2
  have hb_prop : ∀ ℓ ∈ bFactors, ∀ i : Fin (f.vars n),
      ℓ.linear (Fin.castAdd (p n) i) = 0 := fun ℓ hℓ i ↦ by
    obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hℓ
    have hex_j : ∃ j : Fin (p n), ℓ.linear (Fin.natAdd (f.vars n) j) ≠ 0 := by
      have : ¬ ∀ j : Fin (p n), ℓ.linear (Fin.natAdd (f.vars n) j) = 0 := by
        simpa [isXOnly] using hnot
      push Not at this; exact this
    obtain ⟨j, hj⟩ := hex_j; by_contra hi
    have heq_idx := Finset.card_le_one.1 (hfac_card ℓ hmem) (Fin.castAdd (p n) i)
      (Finsupp.mem_support_iff.mpr hi) (Fin.natAdd (f.vars n) j) (Finsupp.mem_support_iff.mpr hj)
    have hval := congrArg Fin.val heq_idx
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have := i.isLt; omega
  let cSum : F := ∑ e : Fin (p n) → Bool, (bFactors.map fun ℓ ↦ evalB e ℓ).prod
  let outFactors : List (AffineForm F (Fin (f.vars n))) :=
    affineConst cSum :: xFactors.map restrictX
  refine ⟨LayeredABP.ofWidthOneFactors outFactors,
    LayeredABP.ofWidthOneFactors_hasLabelType ?_, ?_, ?_⟩
  · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
    · exact satisfiesLabel_affineConst t cSum
    · rcases List.mem_map.mp hq' with ⟨ℓ, hℓ, rfl⟩
      exact restrictX_satisfiesLabel (hfac_lbl ℓ (List.mem_filter.mp hℓ).1)
  · rw [LayeredABP.ofWidthOneFactors_length]
    have hle : xFactors.length ≤ factors.length := List.length_filter_le _ _
    have hfac_len : factors.length = B.length + 2 := by simp [factors, B.widthOneFactors_length]
    simp only [outFactors, List.length_cons, List.length_map]; omega
  · rw [LayeredABP.ofWidthOneFactors_evalPoly, heq n, ← hev, ← B.prod_widthOneFactors]
    have hprod_ren : MvPolynomial.rename (Fin.cast (hv n))
        (B.widthOneFactors.map AffineForm.toMvPolynomial).prod =
        (factors.map AffineForm.toMvPolynomial).prod := by
      rw [map_list_prod]; simp [factors, List.map_map, Function.comp_def,
        AffineForm.toMvPolynomial_rename]
    rw [hprod_ren, booleanSum]
    have hsplit : ∀ (e : Fin (p n) → Bool),
        projection (booleanAssignment e) (factors.map AffineForm.toMvPolynomial).prod =
          C ((bFactors.map fun ℓ ↦ evalB e ℓ).prod) *
            ((xFactors.map restrictX).map AffineForm.toMvPolynomial).prod := fun e ↦ by
      have hperm : (factors.map AffineForm.toMvPolynomial).prod =
          (bFactors.map AffineForm.toMvPolynomial).prod *
            (xFactors.map AffineForm.toMvPolynomial).prod := by
        rw [((list_perm_filter isXOnly factors).map AffineForm.toMvPolynomial).prod_eq,
          List.map_append, List.prod_append]
      rw [hperm, map_mul, map_list_prod, map_list_prod]; congr 1
      · rw [map_list_prod]; congr 1; rw [List.map_map, List.map_map]
        exact List.map_congr_left fun ℓ hℓ ↦
          projection_booleanAssignment_of_bOnly e ℓ (hb_prop ℓ hℓ)
      · rw [List.map_map, List.map_map]; exact congrArg List.prod
          (List.map_congr_left fun ℓ hℓ ↦ projection_booleanAssignment_of_xOnly e ℓ (hx_prop ℓ hℓ))
    simp_rw [hsplit, ← Finset.sum_mul, ← map_sum]; simp [outFactors, cSum]

/-- **Proposition 5.11 (part 1, `wst`)**: `VPk 1 .wst F = VNPk 1 .wst F` over any field `F`. -/
theorem proposition_5_11_wst (F : Type u) [Field F] : VPk 1 .wst F = VNPk 1 .wst F :=
  VPk_one_eq_VNPk_one_of_rank_le_one (by decide) F

/-- **Proposition 5.11 (part 1, `w`)**: `VPk 1 .w F = VNPk 1 .w F` over any field `F`. -/
theorem proposition_5_11_w (F : Type u) [Field F] : VPk 1 .w F = VNPk 1 .w F :=
  VPk_one_eq_VNPk_one_of_rank_le_one (by decide) F

private theorem coeff_poly2 {F : Type*} [CommSemiring F] (c₀ c₁ c₂ d₀ d₁ d₂ : F)
    (m : Fin 2 →₀ ℕ) :
    (C c₀ + C c₁ * X 0 + C c₂ * X 1 + C d₀ * (X 0 * X 0) + C d₁ * (X 0 * X 1) +
      C d₂ * (X 1 * X 1) : MvPolynomial (Fin 2) F).coeff m =
    (if 0 = m then c₀ else 0) + (if m = Finsupp.single 0 1 then c₁ else 0) +
      (if m = Finsupp.single 1 1 then c₂ else 0) +
      (if m = Finsupp.single 0 1 + Finsupp.single 0 1 then d₀ else 0) +
      (if m = Finsupp.single 0 1 + Finsupp.single 1 1 then d₁ else 0) +
      (if m = Finsupp.single 1 1 + Finsupp.single 1 1 then d₂ else 0) := by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
    MvPolynomial.coeff_C_mul, coeff_X_eq, coeff_X_mul_X, mul_ite, mul_one, mul_zero]

private theorem twoMul_ne_mul_affine {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (ℓ₁ ℓ₂ : AffineForm F (Fin 2)) :
    (2 * X (0 : Fin 2) * X 1 + X 0 + X 1 + 1 : MvPolynomial (Fin 2) F) ≠
      ℓ₁.toMvPolynomial * ℓ₂.toMvPolynomial := by
  intro heq
  let α₀ := ℓ₁.const; let α₁ := ℓ₁.linear 0; let α₂ := ℓ₁.linear 1
  let β₀ := ℓ₂.const; let β₁ := ℓ₂.linear 0; let β₂ := ℓ₂.linear 1
  have heq' : (C 1 + C 1 * X 0 + C 1 * X 1 + C 0 * (X 0 * X 0) + C 2 * (X 0 * X 1) +
      C 0 * (X 1 * X 1) : MvPolynomial (Fin 2) F) =
      C (α₀ * β₀) + C (α₀ * β₁ + α₁ * β₀) * X 0 + C (α₀ * β₂ + α₂ * β₀) * X 1 +
      C (α₁ * β₁) * (X 0 * X 0) + C (α₁ * β₂ + α₂ * β₁) * (X 0 * X 1) +
      C (α₂ * β₂) * (X 1 * X 1) := by
    have hprod : ℓ₁.toMvPolynomial * ℓ₂.toMvPolynomial =
        C (α₀ * β₀) + C (α₀ * β₁ + α₁ * β₀) * X 0 + C (α₀ * β₂ + α₂ * β₀) * X 1 +
        C (α₁ * β₁) * (X 0 * X 0) + C (α₁ * β₂ + α₂ * β₁) * (X 0 * X 1) +
        C (α₂ * β₂) * (X 1 * X 1) := by
      rw [affineForm_lin_sum, affineForm_lin_sum, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [map_add, map_mul]; ring
    rw [← hprod, ← heq]; simp only [map_zero, map_one, map_ofNat]; ring
  have extF (m : Fin 2 →₀ ℕ) := by
    have h := congrArg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff m) heq'
    rwa [coeff_poly2, coeff_poly2] at h
  have e0 : (1 : F) = α₀ * β₀ := by simpa [Finsupp.ext_iff, Fin.forall_fin_two] using extF 0
  have e1 : (1 : F) = α₀ * β₁ + α₁ * β₀ := by
    simpa [Finsupp.ext_iff, Fin.forall_fin_two] using extF (Finsupp.single 0 1)
  have e2 : (1 : F) = α₀ * β₂ + α₂ * β₀ := by
    simpa [Finsupp.ext_iff, Fin.forall_fin_two] using extF (Finsupp.single 1 1)
  have hnorm (m : Fin 2 →₀ ℕ) := extF m
  have e11 : α₁ = 0 ∨ β₁ = 0 := by
    have h := hnorm (Finsupp.single 0 1 + Finsupp.single 0 1)
    simp only [Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Finsupp.zero_apply] at h; norm_num at h; exact h
  have e22 : α₂ = 0 ∨ β₂ = 0 := by
    have h := hnorm (Finsupp.single 1 1 + Finsupp.single 1 1)
    simp only [Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Finsupp.zero_apply] at h; norm_num at h; exact h
  have e12 : (2 : F) = α₁ * β₂ + α₂ * β₁ := by
    have h := hnorm (Finsupp.single 0 1 + Finsupp.single 1 1)
    simp only [Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Finsupp.zero_apply] at h; norm_num at h; exact h
  rcases e11 with hα₁ | hβ₁
  · rw [hα₁, zero_mul, add_zero] at e1; rw [hα₁, zero_mul, zero_add] at e12
    have hβ₂ : β₂ = 0 := e22.resolve_left (left_ne_zero_of_mul (e12 ▸ h2))
    rw [hβ₂, mul_zero, zero_add] at e2
    rw [mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e0.symm) (e0.symm.trans e1)] at e2
    exact one_ne_zero (by linear_combination -e2 + e12)
  · rw [hβ₁, mul_zero, zero_add] at e1; rw [hβ₁, mul_zero, add_zero] at e12
    have hα₂ : α₂ = 0 := e22.resolve_right (right_ne_zero_of_mul (e12 ▸ h2))
    rw [hα₂, zero_mul, add_zero] at e2
    rw [mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e0.symm) (e0.symm.trans e1)] at e2
    exact one_ne_zero (by linear_combination -e2 + e12)

/-- **Proposition 5.11 (part 2, `g`)**: `VPk 1 .g F ⊂ VNPk 1 .g F` when `ringChar F ≠ 2`. -/
theorem proposition_5_11_g (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VPk 1 .g F ⊂ VNPk 1 .g F := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  refine ⟨subset_nondetClosure _, fun hsub ↦ ?_⟩
  let f : PolynomialFamily F := ⟨fun _ ↦ 2, fun _ ↦ 2 * X 0 * X 1 + X 0 + X 1 + 1⟩
  have hf_vnp : f ∈ VNPk 1 .g F := by
    let g : PolynomialFamily F := ⟨fun _ ↦ 3, fun _ ↦ (X 0 + X 2) * (X 1 + X 2)⟩
    have hg : g ∈ VPk 1 .g F := by
      refine (mem_VPk_iff).mpr ⟨PolynomiallyBounded.const 3, fun _ ↦ 2,
        PolynomiallyBounded.const 2, fun _ ↦ ?_⟩
      let ℓ₁ : AffineForm F (Fin 3) := ⟨0, Finsupp.single 0 1 + Finsupp.single 2 1⟩
      let ℓ₂ : AffineForm F (Fin 3) := ⟨0, Finsupp.single 1 1 + Finsupp.single 2 1⟩
      have h1 : ℓ₁.toMvPolynomial = X 0 + X 2 := by
        rw [AffineForm.toMvPolynomial_mk, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three]; simp
      have h2' : ℓ₂.toMvPolynomial = X 1 + X 2 := by
        rw [AffineForm.toMvPolynomial_mk, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three]; simp
      exact ⟨LayeredABP.ofWidthOneFactors [ℓ₁, ℓ₂],
        LayeredABP.ofWidthOneFactors_hasLabelType (fun _ _ ↦ satisfiesLabel_g _), le_rfl,
        by simp [LayeredABP.ofWidthOneFactors_evalPoly, h1, h2', g]⟩
    refine (mem_nondetClosure_iff).mpr ⟨g, fun _ ↦ 1, id, hg, PolynomiallyBounded.const 1,
      PolynomiallyBounded.id, fun _ ↦ rfl, fun _ ↦ ?_⟩
    simp only [f, g, id_eq, Fin.cast_refl, MvPolynomial.rename_id, booleanSum]
    let e0 : Fin 1 → Bool := fun _ ↦ false; let e1 : Fin 1 → Bool := fun _ ↦ true
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {e0, e1} := by
      ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h : e 0 <;> [left; right] <;> (funext i; fin_cases i; exact h)
    rw [huniv, Finset.sum_pair (fun h ↦ by simpa [e0, e1] using congrFun h 0)]
    simp only [map_mul, map_add, AlgHom.id_apply, projection_X, booleanAssignment, e0, e1]
    have happ (b : F) :
        Fin.append Sum.inl (fun _ : Fin 1 ↦ Sum.inr b) 0 = Sum.inl 0 ∧
        Fin.append Sum.inl (fun _ : Fin 1 ↦ Sum.inr b) 1 = Sum.inl 1 ∧
        Fin.append Sum.inl (fun _ : Fin 1 ↦ Sum.inr b) 2 = Sum.inr b :=
      ⟨by rw [show (0 : Fin 3) = Fin.castAdd 1 (0 : Fin 2) from rfl, Fin.append_left],
       by rw [show (1 : Fin 3) = Fin.castAdd 1 (1 : Fin 2) from rfl, Fin.append_left],
       by rw [show (2 : Fin 3) = Fin.natAdd 2 (0 : Fin 1) from rfl, Fin.append_right]⟩
    simp only [Bool.cond_false, Bool.cond_true, (happ 0).1, (happ 0).2.1, (happ 0).2.2,
      (happ 1).1, (happ 1).2.1, (happ 1).2.2]; simp; ring
  obtain ⟨_, _, _, hB⟩ := (mem_VPk_iff).mp (hsub hf_vnp); obtain ⟨B, _, _, hev⟩ := hB 0
  have hprod_eq : (B.widthOneFactors.map AffineForm.toMvPolynomial).prod =
      2 * X 0 * X 1 + X 0 + X 1 + 1 := by rw [B.prod_widthOneFactors, hev]
  have hne_lead : (2 * X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) F) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun p : MvPolynomial (Fin 2) F ↦
      p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h0
    rw [show (2 * X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) F) = C 2 * (X 0 * X 1) by
      rw [map_ofNat]; ring, MvPolynomial.coeff_C_mul, coeff_X_mul_X,
      AddMonoidAlgebra.coeff_zero] at h; exact h2 (by simpa using h)
  have hdeg : (degPolyHom (B.widthOneFactors.map AffineForm.toMvPolynomial).prod).natDegree =
    2 := by
    rw [hprod_eq]
    rw [show degPolyHom (2 * X (0 : Fin 2) * X 1 + X 0 + X 1 + 1 : MvPolynomial (Fin 2) F) =
        Polynomial.C (2 * X 0 * X 1) * Polynomial.X ^ 2 +
          (Polynomial.C (X 0 + X 1) * Polynomial.X + Polynomial.C 1) by
      simp only [map_add, map_mul, map_ofNat, map_one, degPolyHom_X]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul hne_lead, Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_C_mul hne_lead, Polynomial.natDegree_X_pow]
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        (max_lt (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  obtain ⟨ℓ₁, ℓ₂, hℓ⟩ := exists_two_affine_of_deg_two B.widthOneFactors hdeg
  exact twoMul_ne_mul_affine h2 ℓ₁ ℓ₂ (hprod_eq.symm.trans hℓ)

/-- **Remark 5.12**: strict inclusions `VNPk 1 .wst F ⊂ VNPk 1 .w F ⊂ VNPk 1 .g F`
(holding over every field `F`, in particular when `ringChar F ≠ 2`). -/
theorem remark_5_12 (F : Type u) [Field F] :
    VNPk 1 .wst F ⊂ VNPk 1 .w F ∧ VNPk 1 .w F ⊂ VNPk 1 .g F := by
  rw [← proposition_5_11_wst F, ← proposition_5_11_w F]
  exact ⟨(proposition_5_9 F).1, (proposition_5_9 F).2.1.trans_subset (subset_nondetClosure _)⟩

end Proposition5_11

end Papers.lipics_ccc_2017_20
