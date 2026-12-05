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
public import Papers.lipics_ccc_2017_20.FormulaSimAndInterp
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2017_20.BrentDepthReduction

/-!
# Ben-Or–Cleve Simulation and Width-1 `VNP` via `VNP_1^{w+}` and `VNP_1^g`

This module formalizes Section 6 of Bringmann, Ikenmeyer, and Zuiddam (LIPIcs CCC 2017,
`doi:10.4230/LIPIcs.CCC.2017.20`) on standard Lean axioms:

- **Theorem 6.1** (`VPe_subset_VPk_three_wst`, `VPk_three_wst_eq_VPe`, `theorem_6_1`):
  Ben-Or and Cleve's width-3 simulation (`VPk k t F = VPe F` for all `k ≥ 3` and every edge
  label type `t : LabelType`, over any field `F`), proved via Brent's depth reduction
  (`PaperLib.AlgebraicFormula.exists_depth_le_log`) and `3 × 3` elementary, permutation, and
  diagonal primitive matrices, combined with `proposition_7_1`.
- **Section 6 `VNP_1^{w+}` and `VNP_1^g` Characterizations** (`VPe_subset_VNPk_one_wPlus`,
  `VNPk_one_wPlus_eq_VNPe`, `VPe_subset_VNPk_one_g`, `VNPk_one_g_eq_VNPe`): whenever
  `ringChar F ≠ 2`, simulating the Ben-Or–Cleve width-3 primitive product as a hypercube sum over
  affine linear forms in at most two variables yields `VNPk 1 .wPlus F = VNPe F` and hence
  `VNPk 1 .g F = VNPe F` (giving the Section 6 proof of Theorem 4.2 once composed with
  `VNPe F = VNP F` from `ValiantVNP`).
- **Theorem 6.2** (`VNPk_one_w_ssubset_VNPk_one_wPlus`, `theorem_6_2_VNPe`): the strict inclusion
  `VNPk 1 .w F ⊂ VNPk 1 .wPlus F` (holding over every field `F`, witnessed by `X 0 + X 1`) and
  `VNPk 1 .wPlus F = VNPe F` when `ringChar F ≠ 2` (yielding `VNPk 1 .w F ⊂ VNPk 1 .wPlus F = VNP F`
  once composed with `VNPe F = VNP F`).
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### 1. Theorem 6.1: Ben-Or–Cleve Width-3 Simulation (`VPk k t = VPe` for `k ≥ 3`) -/

section Theorem6_1

/-- Primitive `3 × 3` matrices used in the Ben-Or–Cleve construction:
- `elem h`: lower-triangular elementary matrix `M(h)` with `h` a variable or constant (`wst`);
- `perm π`: permutation matrix `M_π` for `π ∈ S_3`;
- `diag a b c`: diagonal matrix `diag(a, b, c)` with field constants `a, b, c`. -/
private inductive Prim3 (F σ : Type*) [Zero F] [One F] where
  | elem (h : AffineForm F σ) (hwst : SatisfiesLabel .wst h)
  | perm (π : Equiv.Perm (Fin 3))
  | diag (a b c : F)

private noncomputable def prim3ToMatrix {F σ : Type*} [Zero F] [One F] :
    Prim3 F σ → Matrix (Fin 3) (Fin 3) (AffineForm F σ)
  | .elem h _ => !![affineConst 1, 0, 0; h, affineConst 1, 0; 0, 0, affineConst 1]
  | .perm π => Matrix.of fun i j ↦ if i = π j then affineConst 1 else 0
  | .diag a b c => !![affineConst a, 0, 0; 0, affineConst b, 0; 0, 0, affineConst c]

private theorem prim3ToMatrix_wst {F σ : Type*} [Zero F] [One F] (A : Prim3 F σ) :
    ∀ i j : Fin 3, SatisfiesLabel .wst (prim3ToMatrix A i j) := by
  intro i j
  cases A with
  | elem h hwst =>
    fin_cases i <;> fin_cases j <;> simp [prim3ToMatrix, hwst]
  | perm π =>
    dsimp only [prim3ToMatrix, Matrix.of_apply]
    split_ifs <;> simp
  | diag a b c =>
    fin_cases i <;> fin_cases j <;> simp [prim3ToMatrix]

private noncomputable def elemMat {R : Type*} [Zero R] [One R] (p : R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; p, 1, 0; 0, 0, 1]

private def permMat {R : Type*} [Zero R] [One R] (π : Equiv.Perm (Fin 3)) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if i = π j then 1 else 0

private def diagMat {R : Type*} [Zero R] (a b c : R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![a, 0, 0; 0, b, 0; 0, 0, c]

private theorem layerMatrix_prim3ToMatrix_elem {F σ : Type*} [CommSemiring F]
    (h : AffineForm F σ) (hwst : SatisfiesLabel .wst h) :
    LayeredABP.layerMatrix (prim3ToMatrix (.elem h hwst)) = elemMat h.toMvPolynomial := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LayeredABP.layerMatrix_apply, prim3ToMatrix, elemMat]

private theorem layerMatrix_prim3ToMatrix_perm {F σ : Type*} [CommSemiring F]
    (π : Equiv.Perm (Fin 3)) :
    LayeredABP.layerMatrix (prim3ToMatrix (F := F) (σ := σ) (.perm π)) = permMat π := by
  ext i j
  simp only [LayeredABP.layerMatrix_apply, prim3ToMatrix, permMat, Matrix.of_apply]
  split_ifs <;> simp

private theorem layerMatrix_prim3ToMatrix_diag {F σ : Type*} [CommSemiring F] (a b c : F) :
    LayeredABP.layerMatrix (prim3ToMatrix (F := F) (σ := σ) (.diag a b c)) =
      diagMat (C a) (C b) (C c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LayeredABP.layerMatrix_apply, prim3ToMatrix, diagMat]

private theorem elemMat_add {R : Type*} [CommSemiring R] (p q : R) :
    elemMat p * elemMat q = elemMat (p + q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elemMat, Matrix.mul_apply, Fin.sum_univ_three]

private def perm23 : Equiv.Perm (Fin 3) where
  toFun
    | 0 => 0
    | 1 => 2
    | 2 => 1
  invFun
    | 0 => 0
    | 1 => 2
    | 2 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def perm123 : Equiv.Perm (Fin 3) where
  toFun
    | 0 => 1
    | 1 => 2
    | 2 => 0
  invFun
    | 0 => 2
    | 1 => 0
    | 2 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def perm132 : Equiv.Perm (Fin 3) :=
  perm123.symm

private theorem elemMat_mul_identity {R : Type*} [CommRing R] (p q : R) :
    let H : Matrix (Fin 3) (Fin 3) R :=
      diagMat 1 (-1) 1 * permMat perm123 * elemMat q * permMat perm132 * elemMat p
    permMat perm23 * (H * H) * permMat perm23 = elemMat (p * q) := by
  intro H
  have hconj : permMat perm123 * elemMat q * permMat perm132 =
      !![1, 0, 0; 0, 1, 0; 0, q, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [permMat, elemMat, perm123, perm132, Matrix.mul_apply, Fin.sum_univ_three]
  have hH : H = !![1, 0, 0; -p, -1, 0; p * q, q, 1] := by
    dsimp only [H]
    rw [Matrix.mul_assoc (diagMat 1 (-1) 1) (permMat perm123) (elemMat q),
      Matrix.mul_assoc (diagMat 1 (-1) 1) (permMat perm123 * elemMat q) (permMat perm132),
      hconj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat, elemMat, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hH2 : H * H = !![1, 0, 0; 0, 1, 0; p * q, 0, 1] := by
    rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [hH2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [permMat, elemMat, perm23, Matrix.mul_apply, Fin.sum_univ_three]

private noncomputable def compileFormulaPrim3 {F : Type*} [CommRing F] {v : ℕ} :
    AlgebraicFormula F (Fin v) → List (Prim3 F (Fin v))
  | .const c => [.elem (affineConst c) (satisfiesLabel_affineConst .wst c)]
  | .var x => [.elem (affineVar x) (satisfiesLabel_affineVar .wst x)]
  | .add φ₁ φ₂ => compileFormulaPrim3 φ₁ ++ compileFormulaPrim3 φ₂
  | .mul φ₁ φ₂ =>
      let half :=
        [.diag 1 (-1) 1, .perm perm123] ++ compileFormulaPrim3 φ₂ ++
          [.perm perm132] ++ compileFormulaPrim3 φ₁
      [.perm perm23] ++ half ++ half ++ [.perm perm23]

private theorem compileFormulaPrim3_length_le {F : Type*} [CommRing F] {v : ℕ}
    (φ : AlgebraicFormula F (Fin v)) :
    (compileFormulaPrim3 φ).length ≤ 4 ^ (formulaDepth φ + 1) - 3 := by
  induction φ with
  | const c => simp [compileFormulaPrim3]
  | var x => simp [compileFormulaPrim3]
  | add φ₁ φ₂ ih₁ ih₂ =>
      simp only [compileFormulaPrim3, List.length_append, formulaDepth_add]
      have h1 : 4 ^ (formulaDepth φ₁ + 1) ≤ 4 ^ (max (formulaDepth φ₁) (formulaDepth φ₂) + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (le_max_left _ _) 1)
      have h2 : 4 ^ (formulaDepth φ₂ + 1) ≤ 4 ^ (max (formulaDepth φ₁) (formulaDepth φ₂) + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (le_max_right _ _) 1)
      have hpow : 1 ≤ 4 ^ (max (formulaDepth φ₁) (formulaDepth φ₂) + 1) :=
        Nat.one_le_pow _ _ (by decide)
      rw [show max (formulaDepth φ₁) (formulaDepth φ₂) + 1 + 1 =
        (max (formulaDepth φ₁) (formulaDepth φ₂) + 1) + 1 from rfl, pow_succ']
      omega
  | mul φ₁ φ₂ ih₁ ih₂ =>
      simp only [compileFormulaPrim3, List.length_append, List.length_cons, List.length_nil,
        formulaDepth_mul]
      have h1 : 4 ^ (formulaDepth φ₁ + 1) ≤ 4 ^ (max (formulaDepth φ₁) (formulaDepth φ₂) + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (le_max_left _ _) 1)
      have h2 : 4 ^ (formulaDepth φ₂ + 1) ≤ 4 ^ (max (formulaDepth φ₁) (formulaDepth φ₂) + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (le_max_right _ _) 1)
      have hpow : 1 ≤ 4 ^ (max (formulaDepth φ₁) (formulaDepth φ₂) + 1) :=
        Nat.one_le_pow _ _ (by decide)
      rw [show max (formulaDepth φ₁) (formulaDepth φ₂) + 1 + 1 =
        (max (formulaDepth φ₁) (formulaDepth φ₂) + 1) + 1 from rfl, pow_succ']
      omega

private theorem compileFormulaPrim3_prod {F : Type*} [CommRing F] {v : ℕ}
    (φ : AlgebraicFormula F (Fin v)) :
    ((compileFormulaPrim3 φ).map fun A ↦ LayeredABP.layerMatrix (prim3ToMatrix A)).prod =
      elemMat φ.toMvPolynomial := by
  induction φ with
  | const c =>
      simp [compileFormulaPrim3, layerMatrix_prim3ToMatrix_elem]
  | var x =>
      simp [compileFormulaPrim3, layerMatrix_prim3ToMatrix_elem]
  | add φ₁ φ₂ ih₁ ih₂ =>
      simp only [compileFormulaPrim3, List.map_append, List.prod_append, ih₁, ih₂,
        AlgebraicFormula.toMvPolynomial_add, elemMat_add]
  | mul φ₁ φ₂ ih₁ ih₂ =>
      simp only [compileFormulaPrim3, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one,
        layerMatrix_prim3ToMatrix_perm, layerMatrix_prim3ToMatrix_diag, map_neg, map_one,
        ih₁, ih₂, AlgebraicFormula.toMvPolynomial_mul]
      simpa only [Matrix.mul_assoc] using elemMat_mul_identity φ₁.toMvPolynomial φ₂.toMvPolynomial

private theorem matProd_map_get {A R : Type*} [Semiring R] {k : ℕ} (L : List A)
    (f : A → Matrix (Fin k) (Fin k) R) :
    LayeredABP.matProd (fun i : Fin L.length ↦ f (L.get i)) = (L.map f).prod := by
  induction L with
  | nil => simp [LayeredABP.matProd_zero]
  | cons a as ih =>
      rw [LayeredABP.matProd_succ, List.map_cons, List.prod_cons]
      exact congrArg (f a * ·) ih

private theorem diag_neg_one_elemMat_eval {R : Type*} [CommRing R] (p : R) :
    dotProduct ![1, 1, 1] ((diagMat (-1) 1 0 * elemMat p).mulVec ![1, 1, 1]) = p := by
  simp [diagMat, elemMat, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_three]

private theorem pow_four_log_le_pow_eight {s : ℕ} (hs : 1 ≤ s) :
    4 ^ (4 * Nat.log 2 s + 5) ≤ 1024 * s ^ 8 := by
  rw [pow_add, mul_comm _ (4 ^ 5)]
  refine Nat.mul_le_mul_left 1024 ?_
  rw [show 4 * Nat.log 2 s = Nat.log 2 s * 4 from mul_comm _ _, pow_mul]
  calc (4 ^ Nat.log 2 s) ^ 4
      = ((2 ^ 2) ^ Nat.log 2 s) ^ 4 := rfl
    _ = (2 ^ Nat.log 2 s) ^ 8 := by
        rw [← pow_mul, ← pow_mul, show 2 * (Nat.log 2 s * 4) = Nat.log 2 s * 8 by ring, pow_mul]
    _ ≤ s ^ 8 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 8

private theorem exists_prim3_rep_of_mem_VPe {F : Type u} [Field F] {f : PolynomialFamily F}
    (hf : f ∈ VPe F) :
    ∃ L : ℕ → ℕ, PolynomiallyBounded L ∧
      ∀ n, ∃ As : List (Prim3 F (Fin (f.vars n))),
        As.length ≤ L n ∧
        dotProduct ![1, 1, 1]
          ((LayeredABP.matProd (fun i : Fin As.length ↦
            LayeredABP.layerMatrix (prim3ToMatrix (As.get i)))).mulVec ![1, 1, 1]) = f.poly n := by
  obtain ⟨_, s, hs, hφ⟩ := hf
  refine ⟨fun n ↦ 1024 * (s n + 1) ^ 8 + 1, by fun_prop, fun n ↦ ?_⟩
  obtain ⟨φ, hleaf, hpoly⟩ := hφ n
  obtain ⟨ψ, hψ_poly, hψ_depth⟩ := exists_depth_le_log φ
  let As : List (Prim3 F (Fin (f.vars n))) := .diag (-1) 1 0 :: compileFormulaPrim3 ψ
  refine ⟨As, ?_, ?_⟩
  · have hlen := compileFormulaPrim3_length_le ψ
    have hlog : Nat.log 2 φ.leafSize ≤ Nat.log 2 (s n + 1) :=
      Nat.log_mono_right (by omega)
    have hpow1 : 4 ^ (formulaDepth ψ + 1) ≤ 4 ^ (4 * Nat.log 2 (s n + 1) + 5) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 4 ^ (4 * Nat.log 2 (s n + 1) + 5) ≤ 1024 * (s n + 1) ^ 8 :=
      pow_four_log_le_pow_eight (by omega)
    simp only [As, List.length_cons]
    omega
  · rw [matProd_map_get As (fun A ↦ LayeredABP.layerMatrix (prim3ToMatrix A))]
    simp only [As, List.map_cons, List.prod_cons, layerMatrix_prim3ToMatrix_diag,
      compileFormulaPrim3_prod, map_neg, map_one, map_zero]
    rw [diag_neg_one_elemMat_eval, hψ_poly, hpoly]

/-- **Theorem 6.1 (inclusion `VPe ⊆ VP_3^{wst}`)**: every polynomial family in `VPe F` is
computable by a polynomial-size width-3 `wst`-ABP over `F`. -/
theorem VPe_subset_VPk_three_wst (F : Type u) [Field F] :
    VPe F ⊆ VPk 3 .wst F := by
  intro f hf
  obtain ⟨L, hL, hAs⟩ := exists_prim3_rep_of_mem_VPe hf
  refine ⟨hf.1, L, hL, fun n ↦ ?_⟩
  obtain ⟨As, hlen, heval⟩ := hAs n
  let B : LayeredABP F (Fin (f.vars n)) 3 :=
    { length := As.length
      src := fun _ ↦ affineConst 1
      layers := fun i ↦ prim3ToMatrix (As.get i)
      snk := fun _ ↦ affineConst 1 }
  refine ⟨B, ?_, hlen, ?_⟩
  · refine ⟨fun _ ↦ satisfiesLabel_affineConst .wst 1,
      fun i a b ↦ prim3ToMatrix_wst (As.get i) a b,
      fun _ ↦ satisfiesLabel_affineConst .wst 1⟩
  · rw [LayeredABP.evalPoly_eq]
    have hvec : (fun _ : Fin 3 ↦ (1 : MvPolynomial (Fin (f.vars n)) F)) = ![1, 1, 1] := by
      ext i; fin_cases i <;> rfl
    simpa only [B, toMvPolynomial_affineConst, C_1, hvec] using heval

/-- Width-3 `wst`-ABPs characterize `VPe` over any field `F`: `VPk 3 .wst F = VPe F`. -/
theorem VPk_three_wst_eq_VPe (F : Type u) [Field F] :
    VPk 3 .wst F = VPe F :=
  Set.Subset.antisymm (proposition_7_1 (by decide) .wst F) (VPe_subset_VPk_three_wst F)

/-- **Theorem 6.1 (Ben-Or and Cleve)**: for every `k ≥ 3`, every edge label restriction
`t : LabelType`, and every field `F`, `VPk k t F = VPe F`. -/
theorem theorem_6_1 (k : ℕ) (hk : 3 ≤ k) (t : LabelType) (F : Type u) [Field F] :
    VPk k t F = VPe F := by
  refine Set.Subset.antisymm (proposition_7_1 (by omega) t F) ?_
  exact (VPe_subset_VPk_three_wst F).trans
    ((VPk_mono_width hk .wst F).trans (VPk_mono_label (by cases t <;> decide) F))

end Theorem6_1

/-! ### 2. Section 6 `VNP_1^{w+}` and `VNP_1^g` Simulations (`char F ≠ 2`) -/

section WidthOneWPlusSimulation

private noncomputable def twoVarForm {F σ : Type*} [Ring F]
    (a b : F) (u w : σ) (c : F) : AffineForm F σ :=
  a • affineVar u + b • affineVar w + affineConst c

private theorem toMvPolynomial_twoVarForm {F σ : Type*} [CommRing F]
    (a b : F) (u w : σ) (c : F) :
    (twoVarForm a b u w c).toMvPolynomial = C a * X u + C b * X w + C c := by
  simp [twoVarForm]

private theorem smul_affineVar_linear_apply {F σ : Type*} [Ring F] [DecidableEq σ]
    (c : F) (u z : σ) :
    (c • (affineVar u : AffineForm F σ)).linear z = if u = z then c else 0 := by
  change (affineVar u : AffineForm F σ).linear.mapRange (c * ·) (mul_zero c) z = _
  simp only [affineVar_linear, Finsupp.mapRange_apply, Finsupp.single_apply]
  split_ifs <;> simp

private theorem satisfiesLabel_wPlus_twoVarForm {F σ : Type*} [Ring F]
    (a b : F) (u w : σ) (c : F) :
    SatisfiesLabel .wPlus (twoVarForm a b u w c) := by
  classical
  rw [satisfiesLabel_wPlus_iff]
  have hsub : (twoVarForm a b u w c).linear.support ⊆ ({u, w} : Finset σ) := fun z hz ↦ by
    rw [Finsupp.mem_support_iff] at hz
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hz
    simp only [twoVarForm, AffineForm.add_linear, Finsupp.add_apply, affineConst_linear,
      add_zero, smul_affineVar_linear_apply]
    simp [Ne.symm hnot.1, Ne.symm hnot.2]
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private noncomputable def oneVarForm {F σ : Type*} [Ring F]
    (a : F) (u : σ) (c : F) : AffineForm F σ :=
  a • affineVar u + affineConst c

private theorem toMvPolynomial_oneVarForm {F σ : Type*} [CommRing F]
    (a : F) (u : σ) (c : F) :
    (oneVarForm a u c).toMvPolynomial = C a * X u + C c := by
  simp [oneVarForm]

private theorem satisfiesLabel_wPlus_oneVarForm {F σ : Type*} [Ring F]
    (a : F) (u : σ) (c : F) :
    SatisfiesLabel .wPlus (oneVarForm a u c) := by
  classical
  rw [satisfiesLabel_wPlus_iff]
  have hsub : (oneVarForm a u c).linear.support ⊆ ({u} : Finset σ) := fun z hz ↦ by
    rw [Finsupp.mem_support_iff] at hz
    by_contra hnot
    simp only [Finset.mem_singleton] at hnot
    apply hz
    simp only [oneVarForm, AffineForm.add_linear, affineConst_linear, add_zero,
      smul_affineVar_linear_apply]
    simp [Ne.symm hnot]
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem matProd_apply_sum_paths_all {R : Type*} [CommSemiring R] {k m : ℕ}
    (M : Fin m → Matrix (Fin k) (Fin k) R) :
    dotProduct (fun _ ↦ 1) ((LayeredABP.matProd M).mulVec (fun _ ↦ 1)) =
      ∑ p : Fin (m + 1) → Fin k, ∏ i : Fin m, M i (p i.castSucc) (p i.succ) := by
  simp only [dotProduct, Matrix.mulVec, mul_one, one_mul,
    LayeredABP.matProd_apply_eq_sum_paths]
  calc ∑ a : Fin k, ∑ b : Fin k, ∑ p : Fin (m + 1) → Fin k,
        (if p 0 = a ∧ p (Fin.last m) = b then ∏ i : Fin m, M i (p i.castSucc) (p i.succ) else 0)
      = ∑ a : Fin k, ∑ p : Fin (m + 1) → Fin k, ∑ b : Fin k,
          (if p 0 = a ∧ p (Fin.last m) = b then
            ∏ i : Fin m, M i (p i.castSucc) (p i.succ) else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p : Fin (m + 1) → Fin k, ∑ a : Fin k, ∑ b : Fin k,
          (if p 0 = a ∧ p (Fin.last m) = b then
            ∏ i : Fin m, M i (p i.castSucc) (p i.succ) else 0) :=
        Finset.sum_comm
    _ = ∑ p : Fin (m + 1) → Fin k, ∏ i : Fin m, M i (p i.castSucc) (p i.succ) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single (p 0)]
        · rw [Finset.sum_eq_single (p (Fin.last m))]
          · simp
          · intro b _ hb
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h

private def simBoolCount (k : ℕ) : ℕ :=
  (k + 1) * 3 + ((k + 1) * 4 + k * 3)

private def simBoolEquiv (k : ℕ) :
    Fin (simBoolCount k) ≃
      (Fin (k + 1) × Fin 3) ⊕ (Fin (k + 1) × Fin 4) ⊕ (Fin k × Fin 3) :=
  finSumFinEquiv.symm.trans <| Equiv.sumCongr finProdFinEquiv.symm <|
    finSumFinEquiv.symm.trans <| Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm

private def simPackEquiv (k : ℕ) :
    ((Fin (k + 1) → Fin 3 → Bool) × (Fin (k + 1) → Fin 4 → Bool) ×
      (Fin k → Fin 3 → Bool)) ≃ (Fin (simBoolCount k) → Bool) where
  toFun := fun ⟨b, auxV, auxA⟩ idx ↦
    match simBoolEquiv k idx with
    | Sum.inl (i, r) => b i r
    | Sum.inr (Sum.inl (i, r)) => auxV i r
    | Sum.inr (Sum.inr (i, r)) => auxA i r
  invFun := fun e ↦
    (fun i r ↦ e ((simBoolEquiv k).symm (Sum.inl (i, r))),
     fun i r ↦ e ((simBoolEquiv k).symm (Sum.inr (Sum.inl (i, r)))),
     fun i r ↦ e ((simBoolEquiv k).symm (Sum.inr (Sum.inr (i, r)))))
  left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp
  right_inv := fun e ↦ by
    funext idx
    cases h : simBoolEquiv k idx with
    | inl ir =>
        simp [show idx = (simBoolEquiv k).symm (Sum.inl ir) from (Equiv.eq_symm_apply _).mpr h]
    | inr r1 =>
        cases r1 with
        | inl ir =>
            simp [show idx = (simBoolEquiv k).symm (Sum.inr (Sum.inl ir)) from
              (Equiv.eq_symm_apply _).mpr h]
        | inr ir =>
            simp [show idx = (simBoolEquiv k).symm (Sum.inr (Sum.inr ir)) from
              (Equiv.eq_symm_apply _).mpr h]

private noncomputable def bIdx {v k : ℕ} (i : Fin (k + 1)) (r : Fin 3) :
    Fin (v + simBoolCount k) :=
  Fin.natAdd v ((simBoolEquiv k).symm (Sum.inl (i, r)))

private noncomputable def auxVIdx {v k : ℕ} (i : Fin (k + 1)) (r : Fin 4) :
    Fin (v + simBoolCount k) :=
  Fin.natAdd v ((simBoolEquiv k).symm (Sum.inr (Sum.inl (i, r))))

private noncomputable def auxAIdx {v k : ℕ} (i : Fin k) (r : Fin 3) :
    Fin (v + simBoolCount k) :=
  Fin.natAdd v ((simBoolEquiv k).symm (Sum.inr (Sum.inr (i, r))))

private noncomputable def vertexForms {F : Type u} [Field F] (v k : ℕ) (i : Fin (k + 1)) :
    List (AffineForm F (Fin (v + simBoolCount k))) :=
  [ twoVarForm 1 (-2) (bIdx i 0) (auxVIdx i 0) 1,
    twoVarForm 1 (-2) (bIdx i 1) (auxVIdx i 0) 1,
    twoVarForm 1 (-2) (bIdx i 2) (auxVIdx i 0) 1,
    twoVarForm (-1) (-2) (bIdx i 0) (auxVIdx i 1) 1,
    twoVarForm 1 (-2) (bIdx i 1) (auxVIdx i 1) 1,
    twoVarForm (-1) (-2) (bIdx i 0) (auxVIdx i 2) 1,
    twoVarForm 1 (-2) (bIdx i 2) (auxVIdx i 2) 1,
    twoVarForm (-1) (-2) (bIdx i 1) (auxVIdx i 3) 1,
    twoVarForm 1 (-2) (bIdx i 2) (auxVIdx i 3) 1 ]

private theorem vertexForms_wPlus {F : Type u} [Field F] (v k : ℕ) (i : Fin (k + 1)) :
    ∀ ℓ ∈ vertexForms (F := F) v k i, SatisfiesLabel .wPlus ℓ := by
  intro ℓ hℓ
  simp only [vertexForms, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact satisfiesLabel_wPlus_twoVarForm _ _ _ _ _

private theorem vertexForms_length {F : Type u} [Field F] (v k : ℕ) (i : Fin (k + 1)) :
    (vertexForms (F := F) v k i).length = 9 := rfl

private noncomputable def elemFirstForm {F : Type u} [Field F] {v k : ℕ}
    (i : Fin k) (h : AffineForm F (Fin v)) : AffineForm F (Fin (v + simBoolCount k)) := by
  classical
  let cIdx : Fin (v + simBoolCount k) := auxAIdx i 0
  exact if hlin : h.linear = 0 then oneVarForm (-2) cIdx (2 - h.const)
  else
    let x := Classical.choose (Finsupp.support_nonempty_iff.mpr hlin)
    twoVarForm (-1) (-2) (Fin.castAdd (simBoolCount k) x) cIdx 2

private theorem elemFirstForm_wPlus {F : Type u} [Field F] {v k : ℕ}
    (i : Fin k) (h : AffineForm F (Fin v)) :
    SatisfiesLabel .wPlus (elemFirstForm (F := F) i h) := by
  classical
  unfold elemFirstForm
  split_ifs
  · exact satisfiesLabel_wPlus_oneVarForm _ _ _
  · exact satisfiesLabel_wPlus_twoVarForm _ _ _ _ _

private noncomputable def eqForms {F : Type u} [Field F] {σ : Type*} (u w : σ) :
    List (AffineForm F σ) :=
  [twoVarForm (-1) (-1) u w 1, twoVarForm (-1) (-1) u w 1]

private noncomputable def prim3Forms {F : Type u} [Field F] (v k : ℕ) (i : Fin k) :
    Prim3 F (Fin v) → List (AffineForm F (Fin (v + simBoolCount k)))
  | .elem h _ =>
      [ elemFirstForm i h,
        twoVarForm 1 (-2) (bIdx i.castSucc 0) (auxAIdx i 1) 1,
        twoVarForm (-1) (-2) (bIdx i.succ 0) (auxAIdx i 1) 2,
        twoVarForm (-2) (-2) (auxAIdx i 0) (auxAIdx i 1) 1,
        twoVarForm 1 (-2) (bIdx i.castSucc 1) (auxAIdx i 2) 0,
        twoVarForm 1 (-2) (bIdx i.succ 1) (auxAIdx i 2) 1 ] ++
        eqForms (bIdx i.castSucc 2) (bIdx i.succ 2)
  | .perm π =>
      eqForms (bIdx i.castSucc (π 0)) (bIdx i.succ 0) ++
        eqForms (bIdx i.castSucc (π 1)) (bIdx i.succ 1) ++
        eqForms (bIdx i.castSucc (π 2)) (bIdx i.succ 2)
  | .diag a b c =>
      [ twoVarForm a (-2) (bIdx i.castSucc 0) (auxAIdx i 0) 1,
        twoVarForm b (-2) (bIdx i.castSucc 1) (auxAIdx i 0) 1,
        twoVarForm c (-2) (bIdx i.castSucc 2) (auxAIdx i 0) 1 ] ++
        eqForms (bIdx i.castSucc 0) (bIdx i.succ 0) ++
        eqForms (bIdx i.castSucc 1) (bIdx i.succ 1) ++
        eqForms (bIdx i.castSucc 2) (bIdx i.succ 2)

private theorem prim3Forms_wPlus {F : Type u} [Field F] (v k : ℕ) (i : Fin k)
    (A : Prim3 F (Fin v)) : ∀ ℓ ∈ prim3Forms (F := F) v k i A, SatisfiesLabel .wPlus ℓ := by
  intro ℓ hℓ
  cases A with
  | elem h _ =>
      simp only [prim3Forms, eqForms, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hℓ
      rcases hℓ with (rfl | hrest) | (rfl | rfl)
      · exact elemFirstForm_wPlus i h
      · rcases hrest with rfl | rfl | rfl | rfl | rfl <;>
          exact satisfiesLabel_wPlus_twoVarForm _ _ _ _ _
      · exact satisfiesLabel_wPlus_twoVarForm _ _ _ _ _
      · exact satisfiesLabel_wPlus_twoVarForm _ _ _ _ _
  | perm π =>
      simp only [prim3Forms, eqForms, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hℓ
      rcases hℓ with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
        exact satisfiesLabel_wPlus_twoVarForm _ _ _ _ _
  | diag a b c =>
      simp only [prim3Forms, eqForms, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hℓ
      rcases hℓ with (((rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | (rfl | rfl) <;>
        exact satisfiesLabel_wPlus_twoVarForm _ _ _ _ _

private theorem prim3Forms_length_le {F : Type u} [Field F] (v k : ℕ) (i : Fin k)
    (A : Prim3 F (Fin v)) : (prim3Forms (F := F) v k i A).length ≤ 9 := by
  cases A <;> simp [prim3Forms, eqForms]

private noncomputable def simFactorList {F : Type u} [Field F] {v : ℕ}
    (As : List (Prim3 F (Fin v))) : List (AffineForm F (Fin (v + simBoolCount As.length))) :=
  (List.finRange (As.length + 1)).flatMap (vertexForms v As.length) ++
    (List.finRange As.length).flatMap (fun i ↦ prim3Forms v As.length i (As.get i))

private theorem simFactorList_wPlus {F : Type u} [Field F] {v : ℕ}
    (As : List (Prim3 F (Fin v))) :
    ∀ ℓ ∈ simFactorList As, SatisfiesLabel .wPlus ℓ := by
  intro ℓ hℓ
  simp only [simFactorList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hℓ
  rcases hℓ with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact vertexForms_wPlus v As.length i ℓ hi
  · exact prim3Forms_wPlus v As.length i (As.get i) ℓ hi

private theorem length_flatMap_le_mul' {α β : Type*} (L : List α) (g : α → List β) (m : ℕ)
    (hle : ∀ x ∈ L, (g x).length ≤ m) : (L.flatMap g).length ≤ L.length * m := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := hle a (List.mem_cons.mpr (Or.inl rfl))
      have has := ih fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem simFactorList_length_le {F : Type u} [Field F] {v : ℕ}
    (As : List (Prim3 F (Fin v))) :
    (simFactorList As).length ≤ 18 * As.length + 9 := by
  have h1 : ((List.finRange (As.length + 1)).flatMap (vertexForms (F := F) v As.length)).length ≤
      (As.length + 1) * 9 := by
    have hle := length_flatMap_le_mul' (List.finRange (As.length + 1))
      (vertexForms (F := F) v As.length) 9 (fun i _ ↦ by rw [vertexForms_length])
    simpa [List.length_finRange] using hle
  have h2 : ((List.finRange As.length).flatMap
      (fun i ↦ prim3Forms (F := F) v As.length i (As.get i))).length ≤ As.length * 9 := by
    have hle := length_flatMap_le_mul' (List.finRange As.length)
      (fun i ↦ prim3Forms (F := F) v As.length i (As.get i)) 9
      (fun i _ ↦ prim3Forms_length_le v As.length i (As.get i))
    simpa [List.length_finRange] using hle
  simp only [simFactorList, List.length_append]
  omega

private noncomputable def boolVal {F : Type*} [CommRing F] {v : ℕ} (b : Bool)
    : MvPolynomial (Fin v) F :=
  if b then 1 else 0

private theorem proj_bIdx {F : Type u} [Field F] {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (auxV : Fin (k + 1) → Fin 4 → Bool)
    (auxA : Fin k → Fin 3 → Bool) (i : Fin (k + 1)) (r : Fin 3) :
    projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
      (X (bIdx (v := v) i r) : MvPolynomial (Fin (v + simBoolCount k)) F) = boolVal (b i r) := by
  simp [bIdx, booleanAssignment, simPackEquiv, boolVal]

private theorem proj_auxVIdx {F : Type u} [Field F] {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (auxV : Fin (k + 1) → Fin 4 → Bool)
    (auxA : Fin k → Fin 3 → Bool) (i : Fin (k + 1)) (r : Fin 4) :
    projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
      (X (auxVIdx (v := v) i r) : MvPolynomial (Fin (v + simBoolCount k)) F) =
      boolVal (auxV i r) := by
  simp [auxVIdx, booleanAssignment, simPackEquiv, boolVal]

private theorem proj_auxAIdx {F : Type u} [Field F] {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (auxV : Fin (k + 1) → Fin 4 → Bool)
    (auxA : Fin k → Fin 3 → Bool) (i : Fin k) (r : Fin 3) :
    projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
      (X (auxAIdx (v := v) i r) : MvPolynomial (Fin (v + simBoolCount k)) F) =
      boolVal (auxA i r) := by
  simp [auxAIdx, booleanAssignment, simPackEquiv, boolVal]

private theorem proj_xVar {F : Type u} [Field F] {v k : ℕ}
    (e : Fin (simBoolCount k) → Bool) (x : Fin v) :
    projection (booleanAssignment e)
      (X (Fin.castAdd (simBoolCount k) x) : MvPolynomial (Fin (v + simBoolCount k)) F) = X x := by
  simp [booleanAssignment]

private noncomputable def vertexEval {F : Type u} [Field F] {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (i : Fin (k + 1)) (u : Fin 4 → Bool) :
    MvPolynomial (Fin v) F :=
  (boolVal (b i 0) - 2 * boolVal (u 0) + 1) *
  (boolVal (b i 1) - 2 * boolVal (u 0) + 1) *
  (boolVal (b i 2) - 2 * boolVal (u 0) + 1) *
  ((-boolVal (b i 0) - 2 * boolVal (u 1) + 1) * (boolVal (b i 1) - 2 * boolVal (u 1) + 1)) *
  ((-boolVal (b i 0) - 2 * boolVal (u 2) + 1) * (boolVal (b i 2) - 2 * boolVal (u 2) + 1)) *
  ((-boolVal (b i 1) - 2 * boolVal (u 3) + 1) * (boolVal (b i 2) - 2 * boolVal (u 3) + 1))

private theorem proj_vertexForms {F : Type u} [Field F] {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (auxV : Fin (k + 1) → Fin 4 → Bool)
    (auxA : Fin k → Fin 3 → Bool) (i : Fin (k + 1)) :
    projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
      ((vertexForms (F := F) v k i).map AffineForm.toMvPolynomial).prod =
      vertexEval b i (auxV i) := by
  simp only [vertexForms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_mul, toMvPolynomial_twoVarForm, map_add, map_sub, map_neg, map_ofNat, map_one, one_mul,
    neg_mul, ← sub_eq_add_neg, proj_bIdx, proj_auxVIdx, vertexEval, mul_assoc]

private def fin4BoolEquiv : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun u := (u 0, u 1, u 2, u 3)
  invFun | (a, b, c, d) => ![a, b, c, d]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv | (a, b, c, d) => rfl

private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun u := (u 0, u 1, u 2)
  invFun | (a, b, c) => ![a, b, c]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv | (a, b, c) => rfl

private def isOneHot3 (b : Fin 3 → Bool) : Bool :=
  (b 0 && !b 1 && !b 2) || (!b 0 && b 1 && !b 2) || (!b 0 && !b 1 && b 2)

private theorem isOneHot3_iff (b : Fin 3 → Bool) :
    isOneHot3 b = true ↔ ∃ p : Fin 3, ∀ r : Fin 3, b r = decide (r = p) := by
  constructor
  · intro h
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> simp [isOneHot3, h0, h1, h2] at h
    · refine ⟨2, fun r ↦ by fin_cases r <;> simp [h0, h1, h2]⟩
    · refine ⟨1, fun r ↦ by fin_cases r <;> simp [h0, h1, h2]⟩
    · refine ⟨0, fun r ↦ by fin_cases r <;> simp [h0, h1, h2]⟩
  · rintro ⟨p, hp⟩
    fin_cases p <;> simp [isOneHot3, hp 0, hp 1, hp 2]

private theorem sum_bool_pair_mvPoly {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {v : ℕ}
    (x y : MvPolynomial (Fin v) F) :
    C ((2 : F)⁻¹) * ∑ b : Bool, (x + 1 - 2 * boolVal b) * (y + 1 - 2 * boolVal b) =
      1 + x * y := by
  rw [Fintype.sum_bool]
  simp only [boolVal, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, sub_zero]
  have hsum : (x + 1 - 2) * (y + 1 - 2) + (x + 1) * (y + 1) = C (2 : F) * (1 + x * y) := by
    rw [map_ofNat]; ring
  rw [hsum, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul]

private theorem sum_bool_triple_mvPoly {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {v : ℕ}
    (x y z : MvPolynomial (Fin v) F) :
    C ((2 : F)⁻¹) * ∑ b : Bool,
        (x + 1 - 2 * boolVal b) * (y + 1 - 2 * boolVal b) * (z + 1 - 2 * boolVal b) =
      x + y + z + x * y * z := by
  rw [Fintype.sum_bool]
  simp only [boolVal, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, sub_zero]
  have hsum : (x + 1 - 2) * (y + 1 - 2) * (z + 1 - 2) + (x + 1) * (y + 1) * (z + 1) =
      C (2 : F) * (x + y + z + x * y * z) := by
    rw [map_ofNat]; ring
  rw [hsum, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul]

private theorem sum_prod_four_bool {R : Type*} [CommSemiring R]
    (f0 f1 f2 f3 : Bool → R) :
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, f0 a * f1 b * f2 c * f3 d =
      (∑ a : Bool, f0 a) * (∑ b : Bool, f1 b) * (∑ c : Bool, f2 c) * (∑ d : Bool, f3 d) := by
  simp only [Fintype.sum_bool]
  ring

private theorem sum_vertexEval {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (i : Fin (k + 1)) :
    C ((2 : F)⁻¹ ^ 4) * ∑ u : Fin 4 → Bool, vertexEval (F := F) b i u =
      if isOneHot3 (b i) then (1 : MvPolynomial (Fin v) F) else 0 := by
  rw [← Equiv.sum_comp fin4BoolEquiv.symm]
  simp only [Fintype.sum_prod_type, fin4BoolEquiv, Equiv.coe_fn_symm_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vertexEval]
  have hshape :
      (∑ a : Bool, ∑ b1 : Bool, ∑ c : Bool, ∑ d : Bool,
        (boolVal (F := F) (v := v) (b i 0) - 2 * boolVal a + 1) *
        (boolVal (b i 1) - 2 * boolVal a + 1) *
        (boolVal (b i 2) - 2 * boolVal a + 1) *
        ((-boolVal (b i 0) - 2 * boolVal b1 + 1) * (boolVal (b i 1) - 2 * boolVal b1 + 1)) *
        ((-boolVal (b i 0) - 2 * boolVal c + 1) * (boolVal (b i 2) - 2 * boolVal c + 1)) *
        ((-boolVal (b i 1) - 2 * boolVal d + 1) * (boolVal (b i 2) - 2 * boolVal d + 1))) =
      (∑ a : Bool, (boolVal (b i 0) + 1 - 2 * boolVal a) *
        (boolVal (b i 1) + 1 - 2 * boolVal a) * (boolVal (b i 2) + 1 - 2 * boolVal a)) *
      (∑ b1 : Bool, (-boolVal (b i 0) + 1 - 2 * boolVal b1) *
        (boolVal (b i 1) + 1 - 2 * boolVal b1)) *
      (∑ c : Bool, (-boolVal (b i 0) + 1 - 2 * boolVal c) *
        (boolVal (b i 2) + 1 - 2 * boolVal c)) *
      (∑ d : Bool, (-boolVal (b i 1) + 1 - 2 * boolVal d) *
        (boolVal (b i 2) + 1 - 2 * boolVal d)) := by
    rw [← sum_prod_four_bool]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b1 _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [sub_add_eq_add_sub, mul_assoc]
  rw [hshape, show (C ((2 : F)⁻¹ ^ 4) : MvPolynomial (Fin v) F) =
      C (2⁻¹) * C (2⁻¹) * C (2⁻¹) * C (2⁻¹) by rw [← map_mul, ← map_mul, ← map_mul]; ring_nf]
  rw [show C ((2 : F)⁻¹) * C (2⁻¹) * C (2⁻¹) * C (2⁻¹) *
        ((∑ a : Bool, (boolVal (b i 0) + 1 - 2 * boolVal a) *
          (boolVal (b i 1) + 1 - 2 * boolVal a) * (boolVal (b i 2) + 1 - 2 * boolVal a)) *
        (∑ b1 : Bool, (-boolVal (b i 0) + 1 - 2 * boolVal b1) *
          (boolVal (b i 1) + 1 - 2 * boolVal b1)) *
        (∑ c : Bool, (-boolVal (b i 0) + 1 - 2 * boolVal c) *
          (boolVal (b i 2) + 1 - 2 * boolVal c)) *
        (∑ d : Bool, (-boolVal (b i 1) + 1 - 2 * boolVal d) *
          (boolVal (b i 2) + 1 - 2 * boolVal d))) =
      (C (2⁻¹) * ∑ a : Bool, (boolVal (b i 0) + 1 - 2 * boolVal a) *
          (boolVal (b i 1) + 1 - 2 * boolVal a) * (boolVal (b i 2) + 1 - 2 * boolVal a)) *
      (C (2⁻¹) * ∑ b1 : Bool, (-boolVal (b i 0) + 1 - 2 * boolVal b1) *
          (boolVal (b i 1) + 1 - 2 * boolVal b1)) *
      (C (2⁻¹) * ∑ c : Bool, (-boolVal (b i 0) + 1 - 2 * boolVal c) *
          (boolVal (b i 2) + 1 - 2 * boolVal c)) *
      (C (2⁻¹) * ∑ d : Bool, (-boolVal (b i 1) + 1 - 2 * boolVal d) *
          (boolVal (b i 2) + 1 - 2 * boolVal d)) by ring]
  rw [sum_bool_triple_mvPoly h2, sum_bool_pair_mvPoly h2, sum_bool_pair_mvPoly h2,
    sum_bool_pair_mvPoly h2]
  cases h0 : b i 0 <;> cases h1 : b i 1 <;> cases h2b : b i 2 <;>
    simp [isOneHot3, h0, h1, h2b, boolVal]

private noncomputable def eqEval {F : Type u} [Field F] {v : ℕ} (a b : Bool) :
    MvPolynomial (Fin v) F :=
  ((-boolVal a - boolVal b + 1) : MvPolynomial (Fin v) F) * (-boolVal a - boolVal b + 1)

private theorem eqEval_eq {F : Type u} [Field F] {v : ℕ} (a b : Bool) :
    eqEval (F := F) (v := v) a b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [eqEval, boolVal]

private theorem proj_eqForms {F : Type u} [Field F] {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (auxV : Fin (k + 1) → Fin 4 → Bool)
    (auxA : Fin k → Fin 3 → Bool) (i₁ i₂ : Fin (k + 1)) (r₁ r₂ : Fin 3) :
    projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
      ((eqForms (F := F) (bIdx i₁ r₁) (bIdx i₂ r₂)).map AffineForm.toMvPolynomial).prod =
      eqEval (v := v) (b i₁ r₁) (b i₂ r₂) := by
  simp only [eqForms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_mul, toMvPolynomial_twoVarForm, map_add, map_neg, map_one, proj_bIdx, eqEval]
  ring

private theorem proj_elemFirstForm {F : Type u} [Field F] {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (auxV : Fin (k + 1) → Fin 4 → Bool)
    (auxA : Fin k → Fin 3 → Bool) (i : Fin k) (h : AffineForm F (Fin v))
    (hwst : SatisfiesLabel .wst h) :
    projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
      (elemFirstForm (F := F) i h).toMvPolynomial =
      2 - h.toMvPolynomial - 2 * boolVal (auxA i 0) := by
  classical
  unfold elemFirstForm
  split_ifs with hlin
  · rw [toMvPolynomial_oneVarForm, map_add, map_mul, projection_C, projection_C, proj_auxAIdx]
    rw [AffineForm.toMvPolynomial_mk, hlin, Finsupp.sum_zero_index, add_zero, map_sub, map_neg,
      map_ofNat]
    ring
  · set x := Classical.choose (Finsupp.support_nonempty_iff.mpr hlin)
    rcases satisfiesLabel_wst_iff.mp hwst with h0 | ⟨y, hc, hsy⟩
    · exact absurd h0 hlin
    · have hxmem : x ∈ h.linear.support :=
        Classical.choose_spec (Finsupp.support_nonempty_iff.mpr hlin)
      have hxy : x = y := by
        rw [hsy] at hxmem
        exact Finset.mem_singleton.mp (Finset.mem_of_subset Finsupp.support_single_subset hxmem)
      have hpoly : h.toMvPolynomial = X x := by
        rw [AffineForm.toMvPolynomial_mk, hc, hsy, hxy, map_zero, zero_add,
          Finsupp.sum_single_index (by simp), map_one, one_mul]
      rw [toMvPolynomial_twoVarForm, map_add, map_add, map_mul, map_mul, projection_C,
        projection_C, projection_C, proj_xVar, proj_auxAIdx, hpoly]
      simp only [map_neg, map_one, map_ofNat]
      ring

private noncomputable def prim3Eval {F : Type u} [Field F] {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (i : Fin k) (a : Fin 3 → Bool) :
    Prim3 F (Fin v) → MvPolynomial (Fin v) F
  | .elem h _ =>
      (2 - h.toMvPolynomial - 2 * boolVal (a 0)) *
      (boolVal (b i.castSucc 0) - 2 * boolVal (a 1) + 1) *
      (-boolVal (b i.succ 0) - 2 * boolVal (a 1) + 2) *
      (-2 * boolVal (a 0) - 2 * boolVal (a 1) + 1) *
      (boolVal (b i.castSucc 1) - 2 * boolVal (a 2)) *
      (boolVal (b i.succ 1) - 2 * boolVal (a 2) + 1) *
      eqEval (b i.castSucc 2) (b i.succ 2)
  | .perm π =>
      eqEval (b i.castSucc (π 0)) (b i.succ 0) *
      eqEval (b i.castSucc (π 1)) (b i.succ 1) *
      eqEval (b i.castSucc (π 2)) (b i.succ 2)
  | .diag x y z =>
      (C x * boolVal (b i.castSucc 0) - 2 * boolVal (a 0) + 1) *
      (C y * boolVal (b i.castSucc 1) - 2 * boolVal (a 0) + 1) *
      (C z * boolVal (b i.castSucc 2) - 2 * boolVal (a 0) + 1) *
      eqEval (b i.castSucc 0) (b i.succ 0) *
      eqEval (b i.castSucc 1) (b i.succ 1) *
      eqEval (b i.castSucc 2) (b i.succ 2)

private theorem proj_prim3Forms {F : Type u} [Field F] {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (auxV : Fin (k + 1) → Fin 4 → Bool)
    (auxA : Fin k → Fin 3 → Bool) (i : Fin k) (A : Prim3 F (Fin v)) :
    projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
      ((prim3Forms (F := F) v k i A).map AffineForm.toMvPolynomial).prod =
      prim3Eval b i (auxA i) A := by
  cases A with
  | elem h hwst =>
      simp only [prim3Forms, List.map_append, List.prod_append, map_mul, proj_eqForms]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
        proj_elemFirstForm b auxV auxA i h hwst]
      simp only [toMvPolynomial_twoVarForm, map_add, map_sub, map_mul, proj_bIdx, proj_auxAIdx,
        map_neg, map_one, map_zero, map_ofNat, one_mul, neg_mul, add_zero, ← sub_eq_add_neg,
        prim3Eval, mul_assoc]
  | perm π =>
      simp only [prim3Forms, List.map_append, List.prod_append, map_mul, proj_eqForms,
        prim3Eval, mul_assoc]
  | diag x y z =>
      simp only [prim3Forms, List.map_append, List.prod_append, map_mul, proj_eqForms]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
        toMvPolynomial_twoVarForm, map_add, map_sub, projection_C, proj_bIdx, proj_auxAIdx,
        map_neg, map_one, map_ofNat, neg_mul, ← sub_eq_add_neg, prim3Eval, mul_assoc]

private theorem sum_prim3Eval {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {v k : ℕ}
    (b : Fin (k + 1) → Fin 3 → Bool) (i : Fin k) (A : Prim3 F (Fin v))
    (p q : Fin 3) (hb1 : ∀ r : Fin 3, b i.castSucc r = decide (r = p))
    (hb2 : ∀ r : Fin 3, b i.succ r = decide (r = q)) :
    C ((2 : F)⁻¹ ^ 3) * ∑ a : Fin 3 → Bool, prim3Eval (F := F) b i a A =
      LayeredABP.layerMatrix (prim3ToMatrix A) p q := by
  have hinv8 : (C ((2 : F)⁻¹ ^ 3) : MvPolynomial (Fin v) F) * C (8 : F) = 1 := by
    rw [← map_mul, show (2 : F)⁻¹ ^ 3 * 8 = 1 by field_simp [h2]; norm_num, map_one]
  cases A with
  | elem h _ =>
      rw [layerMatrix_prim3ToMatrix_elem, ← Equiv.sum_comp fin3BoolEquiv.symm]
      simp only [Fintype.sum_prod_type, fin3BoolEquiv, Equiv.coe_fn_symm_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, prim3Eval]
      have hsplit :
          ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool,
            (2 - h.toMvPolynomial - 2 * boolVal a0) *
            (boolVal (b i.castSucc 0) - 2 * boolVal a1 + 1) *
            (-boolVal (b i.succ 0) - 2 * boolVal a1 + 2) *
            (-2 * boolVal a0 - 2 * boolVal a1 + 1) *
            (boolVal (b i.castSucc 1) - 2 * boolVal a2) *
            (boolVal (b i.succ 1) - 2 * boolVal a2 + 1) *
            eqEval (b i.castSucc 2) (b i.succ 2) =
          (∑ a0 : Bool, (1 - h.toMvPolynomial + 1 - 2 * boolVal a0) *
            ∑ a1 : Bool, (boolVal (b i.castSucc 0) + 1 - 2 * boolVal a1) *
              ((-boolVal (b i.succ 0) + 1) + 1 - 2 * boolVal a1) *
              (-2 * boolVal a0 + 1 - 2 * boolVal a1)) *
          (∑ a2 : Bool, (boolVal (b i.castSucc 1) - 1 + 1 - 2 * boolVal a2) *
            (boolVal (b i.succ 1) + 1 - 2 * boolVal a2)) *
          eqEval (b i.castSucc 2) (b i.succ 2) := by
        rw [mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a0 _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ ↦ ?_
        have h1 : (2 : MvPolynomial (Fin v) F) - h.toMvPolynomial - 2 * boolVal a0 =
            1 - h.toMvPolynomial + 1 - 2 * boolVal a0 := by ring
        have h2' : (-boolVal (b i.succ 0) : MvPolynomial (Fin v) F) - 2 * boolVal a1 + 2 =
            (-boolVal (b i.succ 0) + 1) + 1 - 2 * boolVal a1 := by ring
        have h3 : (boolVal (b i.castSucc 1) : MvPolynomial (Fin v) F) - 2 * boolVal a2 =
            boolVal (b i.castSucc 1) - 1 + 1 - 2 * boolVal a2 := by ring
        rw [h1, h2', h3]
        simp only [sub_add_eq_add_sub, mul_assoc]
      have hpush : (C ((2 : F)⁻¹) : MvPolynomial (Fin v) F) *
          ∑ a0 : Bool, (1 - h.toMvPolynomial + 1 - 2 * boolVal a0) *
            ∑ a1 : Bool, (boolVal (b i.castSucc 0) + 1 - 2 * boolVal a1) *
              ((-boolVal (b i.succ 0) + 1) + 1 - 2 * boolVal a1) *
              (-2 * boolVal a0 + 1 - 2 * boolVal a1) =
          ∑ a0 : Bool, (1 - h.toMvPolynomial + 1 - 2 * boolVal a0) *
            (C (2⁻¹) * ∑ a1 : Bool, (boolVal (b i.castSucc 0) + 1 - 2 * boolVal a1) *
              ((-boolVal (b i.succ 0) + 1) + 1 - 2 * boolVal a1) *
              (-2 * boolVal a0 + 1 - 2 * boolVal a1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a0 _ ↦ ?_
        rw [mul_left_comm]
      rw [hsplit, show (C ((2 : F)⁻¹ ^ 3) : MvPolynomial (Fin v) F) =
          C (2⁻¹) * C (2⁻¹) * C (2⁻¹) by rw [← map_mul, ← map_mul]; ring_nf]
      rw [show C ((2 : F)⁻¹) * C (2⁻¹) * C (2⁻¹) *
            ((∑ a0 : Bool, (1 - h.toMvPolynomial + 1 - 2 * boolVal a0) *
              ∑ a1 : Bool, (boolVal (b i.castSucc 0) + 1 - 2 * boolVal a1) *
                ((-boolVal (b i.succ 0) + 1) + 1 - 2 * boolVal a1) *
                (-2 * boolVal a0 + 1 - 2 * boolVal a1)) *
            (∑ a2 : Bool, (boolVal (b i.castSucc 1) - 1 + 1 - 2 * boolVal a2) *
              (boolVal (b i.succ 1) + 1 - 2 * boolVal a2)) *
            eqEval (b i.castSucc 2) (b i.succ 2)) =
          (C (2⁻¹) * (C (2⁻¹) * ∑ a0 : Bool, (1 - h.toMvPolynomial + 1 - 2 * boolVal a0) *
              ∑ a1 : Bool, (boolVal (b i.castSucc 0) + 1 - 2 * boolVal a1) *
                ((-boolVal (b i.succ 0) + 1) + 1 - 2 * boolVal a1) *
                (-2 * boolVal a0 + 1 - 2 * boolVal a1))) *
            (C (2⁻¹) * ∑ a2 : Bool, (boolVal (b i.castSucc 1) - 1 + 1 - 2 * boolVal a2) *
              (boolVal (b i.succ 1) + 1 - 2 * boolVal a2)) *
            eqEval (b i.castSucc 2) (b i.succ 2) by ring, hpush]
      simp_rw [sum_bool_triple_mvPoly h2, sum_bool_pair_mvPoly h2]
      have hterm_eq : ∀ a0 : Bool,
          (boolVal (F := F) (v := v) (b i.castSucc 0) + (-boolVal (b i.succ 0) + 1) +
            (-2 * boolVal a0) +
            boolVal (b i.castSucc 0) * (-boolVal (b i.succ 0) + 1) * (-2 * boolVal a0)) *
            (1 + (boolVal (b i.castSucc 1) - 1) * boolVal (b i.succ 1)) *
            eqEval (b i.castSucc 2) (b i.succ 2) =
          (boolVal (b i.castSucc 0) - boolVal (b i.succ 0) + 1 - 2 * boolVal a0) *
            (1 + (boolVal (b i.castSucc 1) - 1) * boolVal (b i.succ 1)) *
            eqEval (b i.castSucc 2) (b i.succ 2) := by
        intro a0
        cases a0 <;> fin_cases p <;> fin_cases q <;>
          simp [hb1, hb2, eqEval_eq, boolVal, sub_eq_add_neg]
      have hmul : (C ((2 : F)⁻¹) * ∑ a0 : Bool, (1 - h.toMvPolynomial + 1 - 2 * boolVal a0) *
            (boolVal (b i.castSucc 0) + (-boolVal (b i.succ 0) + 1) + (-2 * boolVal a0) +
              boolVal (b i.castSucc 0) * (-boolVal (b i.succ 0) + 1) * (-2 * boolVal a0))) *
            (1 + (boolVal (b i.castSucc 1) - 1) * boolVal (b i.succ 1)) *
            eqEval (b i.castSucc 2) (b i.succ 2) =
          (C ((2 : F)⁻¹) * ∑ a0 : Bool, (1 - h.toMvPolynomial + 1 - 2 * boolVal a0) *
            (boolVal (b i.castSucc 0) - boolVal (b i.succ 0) + 1 - 2 * boolVal a0)) *
            (1 + (boolVal (b i.castSucc 1) - 1) * boolVal (b i.succ 1)) *
            eqEval (b i.castSucc 2) (b i.succ 2) := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        refine Finset.sum_congr rfl fun a0 _ ↦ ?_
        have h' := congrArg ((1 - h.toMvPolynomial + 1 - 2 * boolVal a0) * ·) (hterm_eq a0)
        exact congrArg (C ((2 : F)⁻¹) * ·) (by simpa only [mul_assoc] using h')
      rw [hmul, sum_bool_pair_mvPoly h2]
      fin_cases p <;> fin_cases q <;>
        simp [elemMat, eqEval_eq, hb1, hb2, boolVal]
  | perm π =>
      rw [layerMatrix_prim3ToMatrix_perm, permMat, Matrix.of_apply]
      simp only [prim3Eval, eqEval_eq, hb1, hb2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      rw [show ((2 ^ 3 : ℕ) : MvPolynomial (Fin v) F) = C (8 : F) by rw [map_ofNat]; norm_num,
        ← mul_assoc, hinv8, one_mul]
      fin_cases q
      · by_cases hpeq : p = π 0
        · subst hpeq; simp [π.injective.eq_iff]
        · simp [hpeq, Ne.symm hpeq]
      · by_cases hpeq : p = π 1
        · subst hpeq; simp [π.injective.eq_iff]
        · simp [hpeq, Ne.symm hpeq]
      · by_cases hpeq : p = π 2
        · subst hpeq; simp [π.injective.eq_iff]
        · simp [hpeq, Ne.symm hpeq]
  | diag x y z =>
      rw [layerMatrix_prim3ToMatrix_diag, ← Equiv.sum_comp fin3BoolEquiv.symm]
      simp only [Fintype.sum_prod_type, fin3BoolEquiv, Equiv.coe_fn_symm_mk,
        Matrix.cons_val_zero, prim3Eval]
      have hsplit :
          (∑ a0 : Bool, ∑ _ : Bool, ∑ _ : Bool,
            (C x * boolVal (v := v) (b i.castSucc 0) - 2 * boolVal a0 + 1) *
            (C y * boolVal (b i.castSucc 1) - 2 * boolVal a0 + 1) *
            (C z * boolVal (b i.castSucc 2) - 2 * boolVal a0 + 1) *
            eqEval (b i.castSucc 0) (b i.succ 0) *
            eqEval (b i.castSucc 1) (b i.succ 1) *
            eqEval (b i.castSucc 2) (b i.succ 2)) =
          C (4 : F) *
            (∑ a0 : Bool, (C x * boolVal (b i.castSucc 0) + 1 - 2 * boolVal a0) *
              (C y * boolVal (b i.castSucc 1) + 1 - 2 * boolVal a0) *
              (C z * boolVal (b i.castSucc 2) + 1 - 2 * boolVal a0)) *
            eqEval (b i.castSucc 0) (b i.succ 0) *
            eqEval (b i.castSucc 1) (b i.succ 1) *
            eqEval (b i.castSucc 2) (b i.succ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
          map_ofNat, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a0 _ ↦ ?_
        have h4 : (4 : MvPolynomial (Fin v) F) = 2 * 2 := by norm_num
        simp only [sub_add_eq_add_sub, h4, Nat.cast_ofNat, mul_assoc]
      have hc3 : (C ((2 : F)⁻¹ ^ 3) : MvPolynomial (Fin v) F) = C ((2 : F)⁻¹ ^ 2) * C (2⁻¹) := by
        rw [← map_mul]; ring_nf
      rw [hsplit, hc3, show (C ((2 : F)⁻¹ ^ 2) * C (2⁻¹)) *
          (C (4 : F) * (∑ a0 : Bool, _) * eqEval (b i.castSucc 0) (b i.succ 0) *
            eqEval (b i.castSucc 1) (b i.succ 1) * eqEval (b i.castSucc 2) (b i.succ 2)) =
          (C ((2 : F)⁻¹ ^ 2) * C 4) *
          (C (2⁻¹) * ∑ a0 : Bool, (C x * boolVal (b i.castSucc 0) + 1 - 2 * boolVal a0) *
            (C y * boolVal (b i.castSucc 1) + 1 - 2 * boolVal a0) *
            (C z * boolVal (b i.castSucc 2) + 1 - 2 * boolVal a0)) *
          eqEval (b i.castSucc 0) (b i.succ 0) *
          eqEval (b i.castSucc 1) (b i.succ 1) *
          eqEval (b i.castSucc 2) (b i.succ 2) by ring]
      have hinv4 : (C ((2 : F)⁻¹ ^ 2) : MvPolynomial (Fin v) F) * C 4 = 1 := by
        rw [← map_mul, show (2 : F)⁻¹ ^ 2 * 4 = 1 by field_simp [h2]; norm_num, map_one]
      rw [hinv4, one_mul, sum_bool_triple_mvPoly h2]
      fin_cases p <;> fin_cases q <;>
        simp [diagMat, eqEval_eq, hb1, hb2, boolVal]

private theorem prod_map_finRange {R : Type*} [CommMonoid R] {m : ℕ} (f : Fin m → R) :
    ((List.finRange m).map f).prod = ∏ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.finRange_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ, List.map_map]
      exact congrArg (f 0 * ·) (ih (f ∘ Fin.succ))

private theorem sum_simFactorList_eq_poly {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {v : ℕ}
    (As : List (Prim3 F (Fin v))) :
    booleanSum (simBoolCount As.length)
      (C ((2 : F)⁻¹ ^ (4 * (As.length + 1) + 3 * As.length)) *
        ((simFactorList As).map AffineForm.toMvPolynomial).prod) =
      dotProduct ![1, 1, 1]
        ((LayeredABP.matProd (fun i : Fin As.length ↦
          LayeredABP.layerMatrix (prim3ToMatrix (As.get i)))).mulVec ![1, 1, 1]) := by
  set k := As.length
  rw [booleanSum, ← Equiv.sum_comp (simPackEquiv k)]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (b : Fin (k + 1) → Fin 3 → Bool) (auxV : Fin (k + 1) → Fin 4 → Bool)
      (auxA : Fin k → Fin 3 → Bool),
      projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
        (C ((2 : F)⁻¹ ^ (4 * (As.length + 1) + 3 * As.length)) *
          ((simFactorList As).map AffineForm.toMvPolynomial).prod) =
        (C ((2 : F)⁻¹ ^ (4 * (k + 1))) * ∏ i : Fin (k + 1), vertexEval b i (auxV i)) *
        (C ((2 : F)⁻¹ ^ (3 * k)) * ∏ i : Fin k, prim3Eval b i (auxA i) (As.get i)) := by
    intro b auxV auxA
    rw [map_mul, projection_C, simFactorList, List.map_append, List.prod_append, map_mul]
    have hV : projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
        (((List.finRange (k + 1)).flatMap (vertexForms (F := F) v k)).map
          AffineForm.toMvPolynomial).prod =
        ∏ i : Fin (k + 1), vertexEval b i (auxV i) := by
      have hflat : ∀ (L : List (Fin (k + 1))),
          projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
            ((L.flatMap (vertexForms (F := F) v k)).map AffineForm.toMvPolynomial).prod =
            (L.map fun i ↦ vertexEval b i (auxV i)).prod := fun L ↦ by
        induction L with
        | nil => simp
        | cons i is ih =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, map_mul, ih,
              List.map_cons, List.prod_cons, proj_vertexForms]
      rw [hflat, prod_map_finRange]
    have hA : projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
        (((List.finRange k).flatMap (fun i ↦ prim3Forms (F := F) v k i (As.get i))).map
          AffineForm.toMvPolynomial).prod =
        ∏ i : Fin k, prim3Eval b i (auxA i) (As.get i) := by
      have hflat : ∀ (L : List (Fin k)),
          projection (booleanAssignment (simPackEquiv k (b, auxV, auxA)))
            ((L.flatMap (fun i ↦ prim3Forms (F := F) v k i (As.get i))).map
              AffineForm.toMvPolynomial).prod =
            (L.map fun i ↦ prim3Eval b i (auxA i) (As.get i)).prod := fun L ↦ by
        induction L with
        | nil => simp
        | cons i is ih =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, map_mul, ih,
              List.map_cons, List.prod_cons, proj_prim3Forms]
      rw [hflat, prod_map_finRange]
    rw [hV, hA, pow_add, map_mul]
    ring
  simp_rw [hterm]
  have hfactor : ∀ b : Fin (k + 1) → Fin 3 → Bool,
      (∑ auxV : Fin (k + 1) → Fin 4 → Bool, ∑ auxA : Fin k → Fin 3 → Bool,
        (C ((2 : F)⁻¹ ^ (4 * (k + 1))) * ∏ i : Fin (k + 1), vertexEval (F := F) b i (auxV i)) *
        (C ((2 : F)⁻¹ ^ (3 * k)) * ∏ i : Fin k, prim3Eval b i (auxA i) (As.get i))) =
      (∏ i : Fin (k + 1), if isOneHot3 (b i) then (1 : MvPolynomial (Fin v) F) else 0) *
      (∏ i : Fin k, C ((2 : F)⁻¹ ^ 3) * ∑ a : Fin 3 → Bool, prim3Eval b i a (As.get i)) := by
    intro b
    have hsplit_sum :
        (∑ auxV : Fin (k + 1) → Fin 4 → Bool, ∑ auxA : Fin k → Fin 3 → Bool,
          (C ((2 : F)⁻¹ ^ (4 * (k + 1))) * ∏ i : Fin (k + 1), vertexEval (F := F) b i (auxV i)) *
          (C ((2 : F)⁻¹ ^ (3 * k)) * ∏ i : Fin k, prim3Eval b i (auxA i) (As.get i))) =
        (C ((2 : F)⁻¹ ^ (4 * (k + 1))) * ∏ i : Fin (k + 1),
            ∑ u : Fin 4 → Bool, vertexEval (F := F) b i u) *
        (C ((2 : F)⁻¹ ^ (3 * k)) * ∏ i : Fin k,
            ∑ a : Fin 3 → Bool, prim3Eval b i a (As.get i)) := by
      calc ∑ auxV : Fin (k + 1) → Fin 4 → Bool, ∑ auxA : Fin k → Fin 3 → Bool,
            (C ((2 : F)⁻¹ ^ (4 * (k + 1))) *
              ∏ i : Fin (k + 1), vertexEval (F := F) b i (auxV i)) *
            (C ((2 : F)⁻¹ ^ (3 * k)) * ∏ i : Fin k, prim3Eval b i (auxA i) (As.get i))
          = ∑ auxV : Fin (k + 1) → Fin 4 → Bool,
              (C ((2 : F)⁻¹ ^ (4 * (k + 1))) *
                ∏ i : Fin (k + 1), vertexEval (F := F) b i (auxV i)) *
              (C ((2 : F)⁻¹ ^ (3 * k)) * ∑ auxA : Fin k → Fin 3 → Bool,
                ∏ i : Fin k, prim3Eval b i (auxA i) (As.get i)) := by
            refine Finset.sum_congr rfl fun auxV _ ↦ ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = (C ((2 : F)⁻¹ ^ (4 * (k + 1))) * ∑ auxV : Fin (k + 1) → Fin 4 → Bool,
                ∏ i : Fin (k + 1), vertexEval (F := F) b i (auxV i)) *
              (C ((2 : F)⁻¹ ^ (3 * k)) * ∏ i : Fin k,
                ∑ a : Fin 3 → Bool, prim3Eval b i a (As.get i)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, Fintype.prod_sum]
        _ = (C ((2 : F)⁻¹ ^ (4 * (k + 1))) * ∏ i : Fin (k + 1),
                ∑ u : Fin 4 → Bool, vertexEval (F := F) b i u) *
              (C ((2 : F)⁻¹ ^ (3 * k)) * ∏ i : Fin k,
                ∑ a : Fin 3 → Bool, prim3Eval b i a (As.get i)) := by
            rw [Fintype.prod_sum (fun i u ↦ vertexEval (F := F) b i u)]
    rw [hsplit_sum]
    congr 1
    · have hc : (C ((2 : F)⁻¹ ^ (4 * (k + 1))) : MvPolynomial (Fin v) F) =
          ∏ _i : Fin (k + 1), C ((2 : F)⁻¹ ^ 4) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow, ← pow_mul, mul_comm]
      rw [hc, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ sum_vertexEval h2 b i
    · have hc : (C ((2 : F)⁻¹ ^ (3 * k)) : MvPolynomial (Fin v) F) =
          ∏ _i : Fin k, C ((2 : F)⁻¹ ^ 3) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow, ← pow_mul, mul_comm]
      rw [hc, ← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  let oneHotEmb : (Fin (k + 1) → Fin 3) ↪ (Fin (k + 1) → Fin 3 → Bool) :=
    ⟨fun p i r ↦ decide (r = p i), fun p₁ p₂ hp ↦ by
      funext i
      have h := congrFun (congrFun hp i) (p₁ i)
      simpa [decide_eq_true_iff] using h.symm⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.map oneHotEmb) (Finset.subset_univ _)]
  · have hvec : (![1, 1, 1] : Fin 3 → MvPolynomial (Fin v) F) = fun _ ↦ 1 := by
      ext i; fin_cases i <;> rfl
    rw [Finset.sum_map, hvec, matProd_apply_sum_paths_all]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hV1 : ∏ i : Fin (k + 1),
        (if isOneHot3 (oneHotEmb p i) then (1 : MvPolynomial (Fin v) F) else 0) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hoh : isOneHot3 (oneHotEmb p i) = true :=
        (isOneHot3_iff _).mpr ⟨p i, fun r ↦ rfl⟩
      simp [hoh]
    rw [hV1, one_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact sum_prim3Eval h2 (oneHotEmb p) i (As.get i) (p i.castSucc) (p i.succ)
      (fun r ↦ rfl) (fun r ↦ rfl)
  · intro b _ hb
    have hnot : ∃ i : Fin (k + 1), isOneHot3 (b i) = false := by
      by_contra hall
      push Not at hall
      apply hb
      have heach : ∀ i : Fin (k + 1), ∃ p : Fin 3, ∀ r : Fin 3, b i r = decide (r = p) := fun i ↦
        (isOneHot3_iff (b i)).mp (Bool.eq_true_of_not_eq_false (fun h ↦ hall i h))
      choose p hp using heach
      exact Finset.mem_map.mpr ⟨p, Finset.mem_univ _, by funext i r; exact (hp i r).symm⟩
    obtain ⟨i, hi⟩ := hnot
    have hprod0 : ∏ j : Fin (k + 1),
        (if isOneHot3 (b j) then (1 : MvPolynomial (Fin v) F) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod0, zero_mul]

/-- **Section 6 (`VPe ⊆ VNP_1^{w+}`)**: when `ringChar F ≠ 2`, every polynomial family in
`VPe F` belongs to `VNPk 1 .wPlus F`. -/
theorem VPe_subset_VNPk_one_wPlus (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VPe F ⊆ VNPk 1 .wPlus F := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  intro f hf
  obtain ⟨L, hL, hAs⟩ := exists_prim3_rep_of_mem_VPe hf
  choose As hAs_len hAs_eval using hAs
  let p : ℕ → ℕ := fun n ↦ simBoolCount (As n).length
  let g : PolynomialFamily F :=
    { vars := fun n ↦ f.vars n + p n
      poly := fun n ↦ C ((2 : F)⁻¹ ^ (4 * ((As n).length + 1) + 3 * (As n).length)) *
        ((simFactorList (As n)).map AffineForm.toMvPolynomial).prod }
  have hp : PolynomiallyBounded p := by
    refine (((PolynomiallyBounded.const 10).mul hL).add
      (PolynomiallyBounded.const 7)).mono_of_le fun n ↦ ?_
    have hlen := hAs_len n
    simp only [p, simBoolCount]
    omega
  have hg : g ∈ VPk 1 .wPlus F := by
    refine ⟨hf.1.add hp, fun n ↦ 18 * L n + 10,
      ((PolynomiallyBounded.const 18).mul hL).add (PolynomiallyBounded.const 10), fun n ↦ ?_⟩
    let facs := affineConst ((2 : F)⁻¹ ^ (4 * ((As n).length + 1) + 3 * (As n).length)) ::
      simFactorList (As n)
    let B : LayeredABP F (Fin (g.vars n)) 1 :=
      { length := facs.length
        src := fun _ ↦ affineConst 1
        layers := fun l _ _ ↦ facs.get l
        snk := fun _ ↦ affineConst 1 }
    refine ⟨B, ?_, ?_, ?_⟩
    · refine ⟨fun _ ↦ satisfiesLabel_affineConst .wPlus 1, fun l _ _ ↦ ?_,
        fun _ ↦ satisfiesLabel_affineConst .wPlus 1⟩
      have hmem := List.get_mem facs l
      rcases List.mem_cons.mp hmem with hhead | hmem'
      · change SatisfiesLabel .wPlus (facs.get l)
        rw [hhead]
        exact satisfiesLabel_affineConst .wPlus _
      · exact simFactorList_wPlus (As n) _ hmem'
    · change facs.length ≤ 18 * L n + 10
      have h1 := simFactorList_length_le (As n)
      have h2' := hAs_len n
      simp only [facs, List.length_cons]
      omega
    · rw [LayeredABP.evalPoly_width_one]
      have hprod : (∏ l : Fin facs.length, (B.layers l 0 0).toMvPolynomial) =
          (facs.map AffineForm.toMvPolynomial).prod := by
        change (∏ l : Fin facs.length, (facs.get l).toMvPolynomial) = _
        have h : ∀ (L : List (AffineForm F (Fin (g.vars n)))),
            (∏ l : Fin L.length, (L.get l).toMvPolynomial) =
              (L.map AffineForm.toMvPolynomial).prod := fun L ↦ by
          induction L with
          | nil => simp
          | cons a as ih =>
              dsimp only [List.length_cons]
              rw [List.map_cons, List.prod_cons, Fin.prod_univ_succ]
              exact congrArg ((a.toMvPolynomial) * ·) ih
        exact h facs
      simp only [B, toMvPolynomial_affineConst, map_one, one_mul, mul_one]
      rw [hprod]
      simp [facs, g]
  refine ⟨g, p, id, hg, hp, PolynomiallyBounded.id, fun _ ↦ rfl, fun n ↦ ?_⟩
  simp only [id_eq, Fin.cast_refl, MvPolynomial.rename_id]
  exact (hAs_eval n).symm.trans (sum_simFactorList_eq_poly h2 (As n)).symm

/-- **Section 6 (`VNP_1^{w+} = VNPe`)**: when `ringChar F ≠ 2`, `VNPk 1 .wPlus F = VNPe F`.
Composing with `VNPe F = VNP F` (Theorem 4.1 in `ValiantVNP`) gives `VNPk 1 .wPlus F = VNP F`. -/
theorem VNPk_one_wPlus_eq_VNPe (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VNPk 1 .wPlus F = VNPe F := by
  refine Set.Subset.antisymm ?_ ?_
  · exact nondetClosure_mono (proposition_7_1 (by decide) .wPlus F)
  · have hsub := nondetClosure_mono (VPe_subset_VNPk_one_wPlus F hchar)
    rwa [nondetClosure_idempotent] at hsub

/-- **Section 6 (`VPe ⊆ VNP_1^g`)**: when `ringChar F ≠ 2`, every polynomial family in `VPe F`
belongs to `VNPk 1 .g F`. -/
theorem VPe_subset_VNPk_one_g (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VPe F ⊆ VNPk 1 .g F :=
  (VPe_subset_VNPk_one_wPlus F hchar).trans
    (nondetClosure_mono (VPk_mono_label (by decide) F))

/-- **Section 6 proof of Theorem 4.2 (`VNP_1^g = VNPe`)**: when `ringChar F ≠ 2`,
`VNPk 1 .g F = VNPe F`. Composing with `VNPe F = VNP F` gives `VNPk 1 .g F = VNP F`. -/
theorem VNPk_one_g_eq_VNPe (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VNPk 1 .g F = VNPe F := by
  refine Set.Subset.antisymm ?_ ?_
  · exact nondetClosure_mono (proposition_7_1 (by decide) .g F)
  · rw [← VNPk_one_wPlus_eq_VNPe F hchar]
    exact nondetClosure_mono (VPk_mono_label (by decide) F)

end WidthOneWPlusSimulation

/-! ### 3. Theorem 6.2: Strict Separation `VNP_1^w ⊂ VNP_1^{w+}` and `VNP_1^{w+} = VNPe` -/

section Theorem6_2

private noncomputable def evalB {F : Type*} [Semiring F] {n p : ℕ}
    (e : Fin p → Bool) (ℓ : AffineForm F (Fin (n + p))) : F :=
  ℓ.const + ∑ j : Fin p, ℓ.linear (Fin.natAdd n j) * (if e j then 1 else 0)

private noncomputable def restrictVar0 {F : Type*} [CommRing F] {p : ℕ}
    (ℓ : AffineForm F (Fin (2 + p))) : MvPolynomial (Fin 2) F :=
  C ℓ.const + C (ℓ.linear (Fin.castAdd p 0)) * X 0

private noncomputable def restrictVar1 {F : Type*} [CommRing F] {p : ℕ}
    (ℓ : AffineForm F (Fin (2 + p))) : MvPolynomial (Fin 2) F :=
  C ℓ.const + C (ℓ.linear (Fin.castAdd p 1)) * X 1

private theorem proj_w_factor_split {F : Type*} [Field F] {p : ℕ}
    (e : Fin p → Bool) (ℓ : AffineForm F (Fin (2 + p)))
    (hw : SatisfiesLabel .w ℓ) :
    (ℓ.linear (Fin.castAdd p 0) = 0 ∧ ℓ.linear (Fin.castAdd p 1) = 0 ∧
      projection (booleanAssignment e) ℓ.toMvPolynomial = C (evalB e ℓ)) ∨
    (ℓ.linear (Fin.castAdd p 0) ≠ 0 ∧
      projection (booleanAssignment e) ℓ.toMvPolynomial = restrictVar0 ℓ) ∨
    (ℓ.linear (Fin.castAdd p 1) ≠ 0 ∧
      projection (booleanAssignment e) ℓ.toMvPolynomial = restrictVar1 ℓ) := by
  have hcard : ℓ.linear.support.card ≤ 1 := satisfiesLabel_w_iff.mp hw
  have hproj : projection (booleanAssignment e) ℓ.toMvPolynomial =
      C ℓ.const +
      ((∑ i : Fin 2, C (ℓ.linear (Fin.castAdd p i)) * X i) +
      C (∑ j : Fin p, ℓ.linear (Fin.natAdd 2 j) * (if e j then 1 else 0))) := by
    rw [AffineForm.toMvPolynomial_mk, map_add, projection_C,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum, Fin.sum_univ_add]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [booleanAssignment, Fin.append_left]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases he : e j <;> simp [booleanAssignment, he]
  by_cases h0 : ℓ.linear (Fin.castAdd p 0) = 0
  · by_cases h1 : ℓ.linear (Fin.castAdd p 1) = 0
    · left; refine ⟨h0, h1, ?_⟩
      rw [hproj, Fin.sum_univ_two, h0, h1]
      simp [evalB]
    · right; right; refine ⟨h1, ?_⟩
      have hjb : ∀ j : Fin p, ℓ.linear (Fin.natAdd 2 j) = 0 := fun j ↦ by
        by_contra hj
        have heq := Finset.card_le_one.1 hcard
          (Fin.castAdd p 1) (Finsupp.mem_support_iff.mpr h1)
          (Fin.natAdd 2 j) (Finsupp.mem_support_iff.mpr hj)
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      rw [hproj, Fin.sum_univ_two, h0]
      simp [hjb, restrictVar1]
  · right; left; refine ⟨h0, ?_⟩
    have h1 : ℓ.linear (Fin.castAdd p 1) = 0 := by
      by_contra h1ne
      have heq := Finset.card_le_one.1 hcard
        (Fin.castAdd p 0) (Finsupp.mem_support_iff.mpr h0)
        (Fin.castAdd p 1) (Finsupp.mem_support_iff.mpr h1ne)
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castAdd] at hv
      omega
    have hjb : ∀ j : Fin p, ℓ.linear (Fin.natAdd 2 j) = 0 := fun j ↦ by
      by_contra hj
      have heq := Finset.card_le_one.1 hcard
        (Fin.castAdd p 0) (Finsupp.mem_support_iff.mpr h0)
        (Fin.natAdd 2 j) (Finsupp.mem_support_iff.mpr hj)
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    rw [hproj, Fin.sum_univ_two, h1]
    simp [hjb, restrictVar0]

private theorem eval_restrictVar0 {F : Type*} [CommRing F] {p : ℕ}
    (ℓ : AffineForm F (Fin (2 + p))) (a b : F) :
    MvPolynomial.eval ![a, b] (restrictVar0 ℓ) = ℓ.const + ℓ.linear (Fin.castAdd p 0) * a := by
  simp [restrictVar0]

private theorem eval_restrictVar1 {F : Type*} [CommRing F] {p : ℕ}
    (ℓ : AffineForm F (Fin (2 + p))) (a b : F) :
    MvPolynomial.eval ![a, b] (restrictVar1 ℓ) = ℓ.const + ℓ.linear (Fin.castAdd p 1) * b := by
  simp [restrictVar1]

/-- **Theorem 6.2 (strict separation)**: `VNPk 1 .w F ⊂ VNPk 1 .wPlus F` over every field `F`,
witnessed by `X 0 + X 1`. -/
theorem VNPk_one_w_ssubset_VNPk_one_wPlus (F : Type u) [Field F] :
    VNPk 1 .w F ⊂ VNPk 1 .wPlus F := by
  classical
  refine ⟨nondetClosure_mono (VPk_mono_label (by decide) F), fun hsub ↦ ?_⟩
  let f : PolynomialFamily F := ⟨fun _ ↦ 2, fun _ ↦ X 0 + X 1⟩
  have hf_wPlus : f ∈ VNPk 1 .wPlus F := by
    refine subset_nondetClosure (VPk 1 .wPlus F) ?_
    refine ⟨PolynomiallyBounded.const 2, fun _ ↦ 0, PolynomiallyBounded.const 0, fun _ ↦ ?_⟩
    let ℓ : AffineForm F (Fin 2) := twoVarForm 1 1 0 1 0
    let B : LayeredABP F (Fin 2) 1 :=
      { length := 0
        src := fun _ ↦ ℓ
        layers := Fin.elim0
        snk := fun _ ↦ affineConst 1 }
    refine ⟨B, ?_, le_rfl, ?_⟩
    · refine ⟨fun _ ↦ satisfiesLabel_wPlus_twoVarForm 1 1 0 1 0, fun l ↦ l.elim0,
        fun _ ↦ satisfiesLabel_affineConst .wPlus 1⟩
    · rw [LayeredABP.evalPoly_width_one]
      simp [B, ℓ, toMvPolynomial_twoVarForm, f]
  obtain ⟨g, p, q, hg, _, _, hv, heq⟩ := (mem_nondetClosure_iff).mp (hsub hf_wPlus)
  obtain ⟨_, _, _, hB⟩ := (mem_VPk_iff).mp hg
  obtain ⟨B, hBt, _, hev⟩ := hB (q 0)
  let rawFactors : List (AffineForm F (Fin (g.vars (q 0)))) :=
    B.src 0 :: (List.ofFn fun l : Fin B.length ↦ B.layers l 0 0) ++ [B.snk 0]
  let castForm (ℓ₀ : AffineForm F (Fin (g.vars (q 0)))) : AffineForm F (Fin (f.vars 0 + p 0)) :=
    ⟨ℓ₀.const, ℓ₀.linear.mapDomain (Fin.cast (hv 0))⟩
  let factors := rawFactors.map castForm
  have hfac_w : ∀ ℓ ∈ factors, SatisfiesLabel .w ℓ := fun ℓ hℓ ↦ by
    rcases List.mem_map.mp hℓ with ⟨ℓ₀, hℓ₀, rfl⟩
    have hw₀ : SatisfiesLabel .w ℓ₀ := by
      simp only [rawFactors, List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn,
        List.not_mem_nil, or_false] at hℓ₀
      rcases hℓ₀ with rfl | ⟨l, rfl⟩ | rfl
      · exact hBt.1 0
      · exact hBt.2.1 l 0 0
      · exact hBt.2.2 0
    have hcard : ℓ₀.linear.support.card ≤ 1 := satisfiesLabel_w_iff.mp hw₀
    rw [satisfiesLabel_w_iff]
    exact (Finset.card_le_card Finsupp.mapDomain_support).trans (Finset.card_image_le.trans hcard)
  have hcast_poly : ∀ ℓ₀, (castForm ℓ₀).toMvPolynomial =
      MvPolynomial.rename (Fin.cast (hv 0)) ℓ₀.toMvPolynomial := fun ℓ₀ ↦ by
    rw [AffineForm.toMvPolynomial_mk, AffineForm.toMvPolynomial_mk, map_add, MvPolynomial.rename_C,
      Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]), Finsupp.sum, Finsupp.sum,
      map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
    simp [MvPolynomial.rename_X]
  have hprod_eq : (factors.map AffineForm.toMvPolynomial).prod =
      MvPolynomial.rename (Fin.cast (hv 0)) (g.poly (q 0)) := by
    have hraw : (rawFactors.map AffineForm.toMvPolynomial).prod = B.evalPoly := by
      rw [B.evalPoly_width_one]
      have hof : ((List.ofFn fun l : Fin B.length ↦ B.layers l 0 0).map
          AffineForm.toMvPolynomial).prod =
            ∏ l : Fin B.length, (B.layers l 0 0).toMvPolynomial := by
        have h : ∀ {m : ℕ} (u : Fin m → AffineForm F (Fin (g.vars (q 0)))),
            ((List.ofFn u).map AffineForm.toMvPolynomial).prod =
              ∏ l : Fin m, (u l).toMvPolynomial := by
          intro m u
          induction m with
          | zero => simp
          | succ m ih =>
              rw [List.ofFn_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ, ih]
        exact h (fun l ↦ B.layers l 0 0)
      simp only [rawFactors, List.cons_append, List.map_cons, List.map_append, List.map_nil,
        List.prod_cons, List.prod_append, List.prod_nil, mul_one, hof, mul_assoc]
    rw [← hev, ← hraw, map_list_prod]
    simp [factors, List.map_map, Function.comp_def, hcast_poly]
  have hf0 : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) F) =
      booleanSum (p 0) (factors.map AffineForm.toMvPolynomial).prod := by
    rw [hprod_eq]; exact heq 0
  let L0 := factors.filter fun ℓ ↦ decide (ℓ.linear (Fin.castAdd (p 0) 0) ≠ 0)
  let L1 := factors.filter fun ℓ ↦ decide (ℓ.linear (Fin.castAdd (p 0) 1) ≠ 0)
  let Lb := factors.filter fun ℓ ↦
    decide (ℓ.linear (Fin.castAdd (p 0) 0) = 0 ∧ ℓ.linear (Fin.castAdd (p 0) 1) = 0)
  let P0 : MvPolynomial (Fin 2) F := (L0.map restrictVar0).prod
  let P1 : MvPolynomial (Fin 2) F := (L1.map restrictVar1).prod
  let cSum : F := ∑ e : Fin (p 0) → Bool, (Lb.map (evalB e)).prod
  have hsplit : ∀ e : Fin (p 0) → Bool,
      projection (booleanAssignment e) (factors.map AffineForm.toMvPolynomial).prod =
        C ((Lb.map (evalB e)).prod) * P0 * P1 := fun e ↦ by
    suffices hL : ∀ L : List (AffineForm F (Fin (2 + p 0))),
        (∀ ℓ ∈ L, SatisfiesLabel .w ℓ) →
        projection (booleanAssignment e) (L.map AffineForm.toMvPolynomial).prod =
          C ((L.filter (fun ℓ ↦ decide (ℓ.linear (Fin.castAdd (p 0) 0) = 0 ∧
              ℓ.linear (Fin.castAdd (p 0) 1) = 0))).map (evalB e)).prod *
          ((L.filter (fun ℓ ↦ decide (ℓ.linear (Fin.castAdd (p 0) 0) ≠ 0))).map
              restrictVar0).prod *
          ((L.filter (fun ℓ ↦ decide (ℓ.linear (Fin.castAdd (p 0) 1) ≠ 0))).map
              restrictVar1).prod from hL factors hfac_w
    intro L hLw
    induction L with
    | nil => simp
    | cons ℓ ℓs ih =>
        have ih' := ih fun x hx ↦ hLw x (List.mem_cons_of_mem _ hx)
        have hdisj : ¬(ℓ.linear (Fin.castAdd (p 0) 0) ≠ 0 ∧
            ℓ.linear (Fin.castAdd (p 0) 1) ≠ 0) := fun ⟨h0, h1⟩ ↦ by
          have heq' := Finset.card_le_one.1
            (satisfiesLabel_w_iff.mp (hLw ℓ (List.mem_cons.mpr (Or.inl rfl))))
            (Fin.castAdd (p 0) 0) (Finsupp.mem_support_iff.mpr h0)
            (Fin.castAdd (p 0) 1) (Finsupp.mem_support_iff.mpr h1)
          have hv' := congrArg Fin.val heq'; simp only [Fin.val_castAdd] at hv'; omega
        rw [List.map_cons, List.prod_cons, map_mul, ih']
        rcases proj_w_factor_split e ℓ (hLw ℓ (List.mem_cons.mpr (Or.inl rfl))) with
          ⟨h0, h1, hproj⟩ | ⟨h0, hproj⟩ | ⟨h1, hproj⟩
        · simp only [List.filter_cons, h0, h1, ne_eq, not_true_eq_false, decide_false,
            and_self, decide_true, ↓reduceIte, Bool.false_eq_true, List.map_cons,
            List.prod_cons, map_mul, hproj]
          ring
        · have h1 : ℓ.linear (Fin.castAdd (p 0) 1) = 0 := by_contra fun h ↦ hdisj ⟨h0, h⟩
          simp only [List.filter_cons, h0, h1, ne_eq, not_false_eq_true, not_true_eq_false,
            decide_true, false_and, decide_false, ↓reduceIte, Bool.false_eq_true, List.map_cons,
            List.prod_cons, hproj]
          ring
        · have h0 : ℓ.linear (Fin.castAdd (p 0) 0) = 0 := by_contra fun h ↦ hdisj ⟨h, h1⟩
          simp only [List.filter_cons, h0, h1, ne_eq, not_false_eq_true, not_true_eq_false,
            decide_true, and_false, decide_false, ↓reduceIte, Bool.false_eq_true, List.map_cons,
            List.prod_cons, hproj]
          ring
  have hfactor : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) F) = C cSum * P0 * P1 := by
    rw [hf0, booleanSum]
    simp_rw [hsplit]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum]
  have hP0_indep : ∀ a b : F, MvPolynomial.eval ![a, b] P0 = MvPolynomial.eval ![a, 0] P0 := by
    intro a b
    dsimp only [P0]
    induction L0 with
    | nil => simp
    | cons ℓ ℓs ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, eval_restrictVar0, ih]
  have hP1_indep : ∀ a b : F, MvPolynomial.eval ![a, b] P1 = MvPolynomial.eval ![0, b] P1 := by
    intro a b
    dsimp only [P1]
    induction L1 with
    | nil => simp
    | cons ℓ ℓs ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, eval_restrictVar1, ih]
  have h00 := congrArg (MvPolynomial.eval ![0, 0]) hfactor
  have h10 := congrArg (MvPolynomial.eval ![1, 0]) hfactor
  have h01 := congrArg (MvPolynomial.eval ![0, 1]) hfactor
  simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_add] at h00 h10 h01
  rw [hP1_indep 1 0] at h10
  rw [hP0_indep 0 1] at h01
  set u0 := MvPolynomial.eval ![0, 0] P0
  set v0 := MvPolynomial.eval ![0, 0] P1
  have hc_ne : cSum ≠ 0 := fun hc0 ↦ by simp [hc0] at h10
  have hv0_ne : v0 ≠ 0 := fun hv0 ↦ by simp [hv0] at h10
  have hu0_ne : u0 ≠ 0 := fun hu0 ↦ by simp [hu0] at h01
  exact mul_ne_zero (mul_ne_zero hc_ne hu0_ne) hv0_ne h00.symm

/-- **Theorem 6.2 (`VNP_1^w ⊂ VNP_1^{w+} = VNPe`)**: when `ringChar F ≠ 2`,
`VNPk 1 .w F ⊂ VNPk 1 .wPlus F` and `VNPk 1 .wPlus F = VNPe F`. -/
theorem theorem_6_2_VNPe (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VNPk 1 .w F ⊂ VNPk 1 .wPlus F ∧ VNPk 1 .wPlus F = VNPe F :=
  ⟨VNPk_one_w_ssubset_VNPk_one_wPlus F, VNPk_one_wPlus_eq_VNPe F hchar⟩

end Theorem6_2

end Papers.lipics_ccc_2017_20
