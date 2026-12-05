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
public import Papers.lipics_ccc_2017_20.BrentDepthReduction
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width-2 Approximation Simulation of Formulas and Primitive Q-Matrices

This module formalizes Section 3 (and the Section 5 remark on `VPk 2 .wst`) of Bringmann,
Ikenmeyer, and Zuiddam (LIPIcs CCC 2017, doi:10.4230/LIPIcs.CCC.2017.20) under standard Lean
axioms:

- **Primitive Q-matrices & `QApprox`**: `QMat`, `IsPrimitiveQMat`, `qMatListToABP`, `QApprox`.
- **Lemmas 3.2, 3.3, 3.4**: addition (`lemma_3_2_addition`), squaring (`lemma_3_3_squaring`), and
  multiplication (`lemma_3_4_multiplication`) over primitive Q-matrix products.
- **Propositions 3.5 & 3.6**: simulation of depth-`d` formulas (`proposition_3_5`) and `VPe`
  families (`proposition_3_6`).
- **Theorem 3.1 & Section 5 Remark** (`theorem_3_1_wst`, `theorem_3_1`): when `ringChar F ≠ 2`,
  `VPe F ⊆ polyApproxClosure (VPk 2 .wst) F` and `VPe F ⊆ polyApproxClosure (VPk 2 .g) F`.
- **Example 3.7** (`example_3_7_pair`, `example_3_7_sum8`): explicit width-2 approximation of
  `x₁ x₂` and `x₁ x₂ + x₃ x₄ + ... + x₁₅ x₁₆`.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### 1. Primitive Q-Matrices and `QApprox` -/

/-- The `2 × 2` Q-matrix `Q(f) = !![f, 1; 1, 0]`. -/
@[expose]
def QMat {R : Type*} [Zero R] [One R] (f : R) : Matrix (Fin 2) (Fin 2) R := !![f, 1; 1, 0]

@[simp]
theorem QMat_zero_zero {R : Type*} [Zero R] [One R] (f : R) : QMat f 0 0 = f := rfl

@[simp]
theorem QMat_zero_one {R : Type*} [Zero R] [One R] (f : R) : QMat f 0 1 = 1 := rfl

@[simp]
theorem QMat_one_zero {R : Type*} [Zero R] [One R] (f : R) : QMat f 1 0 = 1 := rfl

@[simp]
theorem QMat_one_one {R : Type*} [Zero R] [One R] (f : R) : QMat f 1 1 = 0 := rfl

theorem QMat_transpose {R : Type*} [Zero R] [One R] (f : R) :
    Matrix.transpose (QMat f) = QMat f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem QMat_map {A B : Type*} [Zero A] [One A] [Zero B] [One B] (φ : A → B)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (f : A) :
    (QMat f).map φ = QMat (φ f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1]

theorem layerMatrix_QMat_affine {F σ : Type*} [CommSemiring F] (L : AffineForm F σ) :
    LayeredABP.layerMatrix !![L, affineConst 1; affineConst 1, affineConst 0] =
      QMat L.toMvPolynomial := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A `2 × 2` matrix of affine forms is a *primitive Q-matrix* if it has the form `Q(L)` where
`L` is a field constant or a single variable (`SatisfiesLabel .wst L`). -/
@[expose]
def IsPrimitiveQMat {F σ : Type*} [Zero F] [One F]
    (M : Matrix (Fin 2) (Fin 2) (AffineForm F σ)) : Prop :=
  ∃ L : AffineForm F σ, SatisfiesLabel .wst L ∧
    M = !![L, affineConst 1; affineConst 1, affineConst 0]

private lemma isPrimitiveQMat_QMat_const {F σ : Type*} [Zero F] [One F] (c : F) :
    IsPrimitiveQMat (!![affineConst c, affineConst 1; affineConst 1, affineConst 0] :
      Matrix (Fin 2) (Fin 2) (AffineForm F σ)) :=
  ⟨affineConst c, satisfiesLabel_affineConst .wst c, rfl⟩

private lemma isPrimitiveQMat_QMat_var {F σ : Type*} [Zero F] [One F] (x : σ) :
    IsPrimitiveQMat (!![affineVar x, affineConst 1; affineConst 1, affineConst 0] :
      Matrix (Fin 2) (Fin 2) (AffineForm F σ)) :=
  ⟨affineVar x, satisfiesLabel_affineVar .wst x, rfl⟩

/-- Converts a list of `2 × 2` affine-form matrices into a width-2 `LayeredABP` computing the
upper-left entry `(Ms.map layerMatrix).prod 0 0`. -/
@[expose]
def qMatListToABP {F σ : Type*} [Zero F] [One F]
    (Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm F σ))) : LayeredABP F σ 2 where
  length := Ms.length
  src := ![affineConst 1, affineConst 0]
  layers l := Ms.get l
  snk := ![affineConst 1, affineConst 0]

theorem qMatListToABP_length {F σ : Type*} [Zero F] [One F]
    (Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm F σ))) :
    (qMatListToABP Ms).length = Ms.length := rfl

theorem qMatListToABP_hasLabelType_wst {F σ : Type*} [Zero F] [One F]
    {Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm F σ))}
    (hMs : ∀ M ∈ Ms, IsPrimitiveQMat M) : (qMatListToABP Ms).HasLabelType .wst := by
  refine ⟨fun i ↦ ?_, fun l i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp [qMatListToABP]
  · obtain ⟨L, hL, hM⟩ := hMs (Ms.get l) (List.get_mem _ _)
    change SatisfiesLabel .wst (Ms.get l i j)
    rw [hM]; fin_cases i <;> fin_cases j <;> simp [hL]
  · fin_cases j <;> simp [qMatListToABP]

private lemma matProd_get_eq_list_prod {F σ R : Type*} [Zero F] [Semiring R] {k : ℕ}
    (f : Matrix (Fin 2) (Fin 2) (AffineForm F σ) → Matrix (Fin k) (Fin k) R) :
    ∀ Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm F σ)),
      LayeredABP.matProd (fun l : Fin Ms.length ↦ f (Ms.get l)) = (Ms.map f).prod
  | [] => LayeredABP.matProd_zero _
  | M :: Ms => by
    rw [LayeredABP.matProd_succ, List.map_cons, List.prod_cons]
    congr 1; exact matProd_get_eq_list_prod f Ms

theorem qMatListToABP_evalPoly {F σ : Type*} [CommSemiring F]
    (Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm F σ))) :
    (qMatListToABP Ms).evalPoly = (Ms.map LayeredABP.layerMatrix).prod 0 0 := by
  rw [LayeredABP.evalPoly_eq]
  change (fun i ↦ ((qMatListToABP Ms).src i).toMvPolynomial) ⬝ᵥ
      (LayeredABP.matProd (fun l : Fin Ms.length ↦ LayeredABP.layerMatrix (Ms.get l))).mulVec
        (fun j ↦ ((qMatListToABP Ms).snk j).toMvPolynomial) = _
  rw [matProd_get_eq_list_prod]
  simp only [qMatListToABP, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, toMvPolynomial_affineConst, map_one, map_zero,
    one_mul, mul_one, zero_mul, mul_zero, add_zero]

/-- `QApprox f k e M` asserts `M ∈ Q(f) + O(ε^k)` with error degree at most `e`. -/
@[expose]
def QApprox {F : Type u} [Field F] {n : ℕ} (f : MvPolynomial (Fin n) F) (k e : ℕ)
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) (RatFunc F))) : Prop :=
  ∀ i j : Fin 2, ∃ cs : Fin (e + 1) → MvPolynomial (Fin n) F,
    cs 0 = QMat f i j ∧
    (∀ r : Fin (e + 1), 1 ≤ r.val → r.val < k → cs r = 0) ∧
    M i j = ∑ r : Fin (e + 1),
      MvPolynomial.C (eps F ^ r.val) * MvPolynomial.map (algebraMap F (RatFunc F)) (cs r)

theorem QApprox.approxPoly_zero_zero {F : Type u} [Field F] {n k e : ℕ}
    {f : MvPolynomial (Fin n) F}
    {M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) (RatFunc F))}
    (h : QApprox f k e M) : ApproxPoly f e (M 0 0) := by
  obtain ⟨cs, h0, -, hM⟩ := h 0 0; exact ⟨cs, by simpa using h0, hM⟩

private noncomputable def mvMapAlgHom {F : Type u} [Field F] (n : ℕ) :
    MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) (RatFunc F) where
  toFun := MvPolynomial.map (algebraMap F (RatFunc F))
  map_one' := map_one _
  map_zero' := map_zero _
  map_add' := fun _ _ ↦ map_add _ _ _
  map_mul' := fun _ _ ↦ map_mul _ _ _

private noncomputable def evalEpsHom {F : Type u} [Field F] {n : ℕ} :
    Polynomial (MvPolynomial (Fin n) F) →+* MvPolynomial (Fin n) (RatFunc F) :=
  Polynomial.eval₂RingHom (mvMapAlgHom n) (MvPolynomial.C (eps F))

private lemma evalEpsHom_C {F : Type u} [Field F] {n : ℕ} (a : MvPolynomial (Fin n) F) :
    evalEpsHom (Polynomial.C a) = MvPolynomial.map (algebraMap F (RatFunc F)) a := by
  simp [evalEpsHom, mvMapAlgHom]

private lemma evalEpsHom_X {F : Type u} [Field F] {n : ℕ} :
    (evalEpsHom (F := F) (n := n)) Polynomial.X = MvPolynomial.C (eps F) := by
  simp [evalEpsHom]

private lemma evalEpsHom_monomial {F : Type u} [Field F] {n : ℕ} (r : ℕ)
    (a : MvPolynomial (Fin n) F) :
    evalEpsHom (Polynomial.monomial r a) =
      MvPolynomial.C (eps F ^ r) * MvPolynomial.map (algebraMap F (RatFunc F)) a := by
  simp [evalEpsHom, mvMapAlgHom, Polynomial.eval₂_monomial, mul_comm]

private lemma qApprox_iff_exists_polyMat {F : Type u} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (k e : ℕ)
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) (RatFunc F))) :
    QApprox f k e M ↔
      ∃ P : Matrix (Fin 2) (Fin 2) (Polynomial (MvPolynomial (Fin n) F)),
        (∀ i j, (P i j).natDegree ≤ e) ∧
        (∀ i j, (P i j).coeff 0 = QMat f i j) ∧
        (∀ i j r, 1 ≤ r → r < k → (P i j).coeff r = 0) ∧
        M = P.map evalEpsHom := by
  constructor
  · intro h; choose cs h0 hk hM using fun i j ↦ h i j
    let P : Matrix (Fin 2) (Fin 2) (Polynomial (MvPolynomial (Fin n) F)) :=
      fun i j ↦ ∑ r : Fin (e + 1), Polynomial.monomial r.val (cs i j r)
    refine ⟨P, fun i j ↦ Polynomial.natDegree_sum_le_of_forall_le Finset.univ _
      (fun r _ ↦ (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp r.isLt)),
      ?_, ?_, ?_⟩
    · intro i j
      change Polynomial.lcoeff _ 0 (P i j) = QMat f i j
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single (0 : Fin (e + 1))]
      · simpa using h0 i j
      · intro r _ hr; exact Finsupp.single_eq_of_ne (fun hv ↦ hr (Fin.ext hv.symm))
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i j r hr1 hrk
      change Polynomial.lcoeff _ r (P i j) = 0
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases htr : t.val = r
      · subst htr; simp [hk i j t hr1 hrk]
      · exact Finsupp.single_eq_of_ne (Ne.symm htr)
    · refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.map_apply]; dsimp only [P]; rw [map_sum]
      simp_rw [evalEpsHom_monomial]; exact hM i j
  · rintro ⟨P, hdeg, h0, hk, rfl⟩ i j
    refine ⟨fun r ↦ (P i j).coeff r.val, h0 i j, fun r hr1 hrk ↦ hk i j r.val hr1 hrk, ?_⟩
    have hsum := (P i j).as_sum_range' (e + 1) (Nat.lt_succ_of_le (hdeg i j))
    rw [Matrix.map_apply]
    conv_lhs => arg 2; rw [hsum]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ evalEpsHom_monomial r.val _

private lemma matrix_map_mul {A B : Type*} [Semiring A] [Semiring B] {m n p : ℕ}
    (f : A →+* B) (M : Matrix (Fin m) (Fin n) A) (N : Matrix (Fin n) (Fin p) A) :
    (M * N).map f = M.map f * N.map f :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, map_sum]

private lemma coeff_mul_eq_zero_of_lt {R : Type*} [Semiring R] {k : ℕ} {p q : Polynomial R}
    (hp : ∀ r, 1 ≤ r → r < k → p.coeff r = 0)
    (hq : ∀ r, 1 ≤ r → r < k → q.coeff r = 0) :
    ∀ r, 1 ≤ r → r < k → (p * q).coeff r = 0 := fun r hr1 hrk ↦ by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, zero_add] at hsum; rw [hq x.2 (by omega) (by omega), mul_zero]
  · rw [hp x.1 h1 (by omega), zero_mul]

private lemma natDegree_mat_mul_le {R : Type*} [CommSemiring R] {k d₁ d₂ : ℕ}
    {A B : Matrix (Fin k) (Fin k) (Polynomial R)}
    (hA : ∀ i j, (A i j).natDegree ≤ d₁) (hB : ∀ i j, (B i j).natDegree ≤ d₂) :
    ∀ i j, ((A * B) i j).natDegree ≤ d₁ + d₂ := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact Polynomial.natDegree_sum_le_of_forall_le Finset.univ _
    fun p _ ↦ Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hA i p) (hB p j))

/-! ### 2. Lemmas 3.2, 3.3, and 3.4: Addition, Squaring, and Multiplication -/

/-- **Lemma 3.2 (Addition)**: if `F ∈ Q(f) + O(ε^k)` (error degree `e_f`) and
`G ∈ Q(g) + O(ε^k)` (error degree `e_g`), then `F * Q(0) * G ∈ Q(f + g) + O(ε^k)` with error
degree at most `e_f + e_g`. -/
theorem lemma_3_2_addition {F : Type u} [Field F] {n k e_f e_g : ℕ}
    {f g : MvPolynomial (Fin n) F}
    {M_f M_g : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) (RatFunc F))}
    (hF : QApprox f k e_f M_f) (hG : QApprox g k e_g M_g) :
    QApprox (f + g) k (e_f + e_g) (M_f * QMat 0 * M_g) := by
  obtain ⟨PF, hPFd, hPF0, hPFk, rfl⟩ := (qApprox_iff_exists_polyMat f k e_f M_f).mp hF
  obtain ⟨PG, hPGd, hPG0, hPGk, rfl⟩ := (qApprox_iff_exists_polyMat g k e_g M_g).mp hG
  let PQ0 : Matrix (Fin 2) (Fin 2) (Polynomial (MvPolynomial (Fin n) F)) :=
    (QMat 0).map Polynomial.C
  have hQ0_map : (QMat (0 : MvPolynomial (Fin n) (RatFunc F))) = PQ0.map evalEpsHom :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [PQ0, QMat]
  have hPQ0d : ∀ i j, (PQ0 i j).natDegree ≤ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [PQ0, QMat]
  rw [qApprox_iff_exists_polyMat]
  refine ⟨PF * PQ0 * PG, natDegree_mat_mul_le (natDegree_mat_mul_le hPFd hPQ0d) hPGd,
    fun i j ↦ ?_, fun i j r hr1 hrk ↦ ?_, by rw [hQ0_map, matrix_map_mul, matrix_map_mul]⟩
  · have hev : (PF * PQ0 * PG).map (Polynomial.evalRingHom 0) = QMat f * QMat 0 * QMat g := by
      rw [matrix_map_mul, matrix_map_mul]
      congr 1
      · congr 1
        · exact Matrix.ext fun a b ↦ by
            simpa [← Polynomial.coeff_zero_eq_eval_zero] using hPF0 a b
        · exact Matrix.ext fun a b ↦ by simp [PQ0]
      · exact Matrix.ext fun a b ↦ by
          simpa [← Polynomial.coeff_zero_eq_eval_zero] using hPG0 a b
    have hq : QMat f * QMat 0 * QMat g = QMat (f + g) := Matrix.ext fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [QMat, Matrix.mul_apply]; ring
    have hev_ij := congrFun (congrFun hev i) j
    rw [Matrix.map_apply, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero, hq]
      at hev_ij
    exact hev_ij
  · have hPQ0k : ∀ a b t, 1 ≤ t → t < k → (PQ0 a b).coeff t = 0 := fun a b t ht1 _ ↦ by
      dsimp only [PQ0]
      rw [Matrix.map_apply, Polynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have h1 : ∀ a b t, 1 ≤ t → t < k → ((PF * PQ0) a b).coeff t = 0 := fun a b t ht1 htk ↦ by
      have hm : ((PF * PQ0) a b) = ∑ p : Fin 2, PF a p * PQ0 p b := Matrix.mul_apply
      change Polynomial.lcoeff _ t (∑ p : Fin 2, PF a p * PQ0 p b) = 0
      rw [← hm, hm, map_sum]
      exact Finset.sum_eq_zero fun p _ ↦ coeff_mul_eq_zero_of_lt (hPFk a p) (hPQ0k p b) t ht1 htk
    have hm2 : ((PF * PQ0 * PG) i j) = ∑ p : Fin 2, (PF * PQ0) i p * PG p j := Matrix.mul_apply
    change Polynomial.lcoeff _ r ((PF * PQ0 * PG) i j) = 0
    rw [hm2, map_sum]
    exact Finset.sum_eq_zero fun p _ ↦ coeff_mul_eq_zero_of_lt (h1 i p) (hPGk p j) r hr1 hrk

private lemma lemma_3_2_addition_list {F : Type u} [Field F] {n k e_f e_g : ℕ}
    {f g : MvPolynomial (Fin n) F}
    {Ms₁ Ms₂ : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n)))}
    (hMs₁ : ∀ M ∈ Ms₁, IsPrimitiveQMat M) (hMs₂ : ∀ M ∈ Ms₂, IsPrimitiveQMat M)
    (hF : QApprox f k e_f (Ms₁.map LayeredABP.layerMatrix).prod)
    (hG : QApprox g k e_g (Ms₂.map LayeredABP.layerMatrix).prod) :
    ∃ Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n))),
      (∀ M ∈ Ms, IsPrimitiveQMat M) ∧ Ms.length = Ms₁.length + Ms₂.length + 1 ∧
      QApprox (f + g) k (e_f + e_g) (Ms.map LayeredABP.layerMatrix).prod := by
  let Q0 : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n)) :=
    !![affineConst 0, affineConst 1; affineConst 1, affineConst 0]
  refine ⟨Ms₁ ++ [Q0] ++ Ms₂, fun M hM ↦ ?_, by simp; omega, ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hM
    rcases hM with (hM | rfl) | hM
    · exact hMs₁ M hM
    · exact isPrimitiveQMat_QMat_const 0
    · exact hMs₂ M hM
  · have hlay : LayeredABP.layerMatrix Q0 = QMat (0 : MvPolynomial (Fin n) (RatFunc F)) :=
      Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Q0, LayeredABP.layerMatrix_apply]
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, hlay]
    exact lemma_3_2_addition hF hG

private noncomputable def divXPow {R : Type*} [Semiring R] (m : ℕ) (p : Polynomial R) :
    Polynomial R :=
  ∑ r ∈ Finset.range (p.natDegree + 1), Polynomial.monomial r (p.coeff (r + m))

private lemma coeff_divXPow {R : Type*} [Semiring R] (m : ℕ) (p : Polynomial R) (r : ℕ) :
    (divXPow m p).coeff r = p.coeff (r + m) := by
  change Polynomial.lcoeff R r (divXPow m p) = _
  simp only [divXPow, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hr : r < p.natDegree + 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro t _ htr; exact Finsupp.single_eq_of_ne (Ne.symm htr)
    · intro hmem; exact absurd (Finset.mem_range.mpr hr) hmem
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro t ht; have hlt : t < p.natDegree + 1 := Finset.mem_range.mp ht
      exact Finsupp.single_eq_of_ne (by omega)

private lemma natDegree_divXPow_le {R : Type*} [Semiring R] (m : ℕ) (p : Polynomial R) :
    (divXPow m p).natDegree ≤ p.natDegree - m :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ by
    rw [coeff_divXPow]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma X_pow_mul_divXPow {R : Type*} [Semiring R] (m : ℕ) (p : Polynomial R)
    (hp : ∀ r < m, p.coeff r = 0) : Polynomial.X ^ m * divXPow m p = p := by
  ext r; rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hr
  · rw [coeff_divXPow, Nat.sub_add_cancel hr]
  · exact (hp r (by omega)).symm

private lemma poly_eq_C_add_X_cube_mul {R : Type*} [Ring R] (p : Polynomial R)
    (h1 : p.coeff 1 = 0) (h2 : p.coeff 2 = 0) :
    p = Polynomial.C (p.coeff 0) + Polynomial.X ^ 3 * divXPow 3 (p - Polynomial.C (p.coeff 0)) := by
  rw [X_pow_mul_divXPow 3 (p - Polynomial.C (p.coeff 0))]
  · exact (add_sub_cancel _ _).symm
  · intro r hr
    match r with | 0 => simp | 1 => simp [h1] | 2 => simp [h2] | _ + 3 => omega

private noncomputable def sqListA (F : Type u) [Field F] (n : ℕ) :
    List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n))) :=
  [ !![affineConst (-(eps F)⁻¹), affineConst 1; affineConst 1, affineConst 0],
    !![affineConst (eps F), affineConst 1; affineConst 1, affineConst 0],
    !![affineConst (-(eps F)⁻¹), affineConst 1; affineConst 1, affineConst 0] ]

private noncomputable def sqListB (F : Type u) [Field F] (n : ℕ) (s : RatFunc F) :
    List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n))) :=
  [ !![affineConst 1, affineConst 1; affineConst 1, affineConst 0],
    !![affineConst (-1), affineConst 1; affineConst 1, affineConst 0],
    !![affineConst 1, affineConst 1; affineConst 1, affineConst 0],
    !![affineConst s, affineConst 1; affineConst 1, affineConst 0] ]

private noncomputable def sqListC (F : Type u) [Field F] (n : ℕ) :
    List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n))) :=
  [ !![affineConst (-(eps F)⁻¹), affineConst 1; affineConst 1, affineConst 0],
    !![affineConst (eps F - 1), affineConst 1; affineConst 1, affineConst 0],
    !![affineConst 1, affineConst 1; affineConst 1, affineConst 0],
    !![affineConst ((eps F)⁻¹ - 1), affineConst 1; affineConst 1, affineConst 0] ]

private lemma layerMatrix_QMat_const {F : Type u} [Field F] (n : ℕ) (c : RatFunc F) :
    LayeredABP.layerMatrix (!![affineConst c, affineConst 1; affineConst 1, affineConst 0] :
      Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n))) =
    (!![c, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (RatFunc F)).map MvPolynomial.C :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [LayeredABP.layerMatrix_apply]

private lemma sqListA_prod {F : Type u} [Field F] (n : ℕ) :
    ((sqListA F n).map LayeredABP.layerMatrix).prod =
      (!![-(eps F)⁻¹, 0; 0, eps F] : Matrix (Fin 2) (Fin 2) (RatFunc F)).map MvPolynomial.C := by
  have he : eps F ≠ 0 := eps_ne_zero F
  have hmat : (!![-(eps F)⁻¹, 1; 1, 0] * !![eps F, 1; 1, 0] * !![-(eps F)⁻¹, 1; 1, 0] :
      Matrix (Fin 2) (Fin 2) (RatFunc F)) = !![-(eps F)⁻¹, 0; 0, eps F] :=
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, mul_inv_cancel₀ he, inv_mul_cancel₀ he]
  simp only [sqListA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    layerMatrix_QMat_const, ← matrix_map_mul, ← Matrix.mul_assoc, hmat]

private lemma sqListB_prod {F : Type u} [Field F] (n : ℕ) (s : RatFunc F) :
    ((sqListB F n s).map LayeredABP.layerMatrix).prod =
      (!![s, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (RatFunc F)).map MvPolynomial.C := by
  have hmat : (!![1, 1; 1, 0] * !![-1, 1; 1, 0] * !![1, 1; 1, 0] * !![s, 1; 1, 0] :
      Matrix (Fin 2) (Fin 2) (RatFunc F)) = !![s, 1; -1, 0] :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  simp only [sqListB, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    layerMatrix_QMat_const, ← matrix_map_mul, ← Matrix.mul_assoc, hmat]

private lemma sqListC_prod {F : Type u} [Field F] (n : ℕ) :
    ((sqListC F n).map LayeredABP.layerMatrix).prod =
      (!![(eps F)⁻¹, 0; 0, eps F] : Matrix (Fin 2) (Fin 2) (RatFunc F)).map MvPolynomial.C := by
  have he : eps F ≠ 0 := eps_ne_zero F
  have hmat : (!![-(eps F)⁻¹, 1; 1, 0] * !![eps F - 1, 1; 1, 0] * !![1, 1; 1, 0] *
      !![(eps F)⁻¹ - 1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (RatFunc F)) =
      !![(eps F)⁻¹, 0; 0, eps F] :=
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> field_simp [he] <;> ring
  simp only [sqListC, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    layerMatrix_QMat_const, ← matrix_map_mul, ← Matrix.mul_assoc, hmat]

private lemma coeff_sq_template {R : Type*} [CommRing R] (f sg : R)
    (P : Matrix (Fin 2) (Fin 2) (Polynomial R))
    (h0 : ∀ i j, (P i j).coeff 0 = QMat f i j)
    (h1 : ∀ i j, (P i j).coeff 1 = 0) (h2 : ∀ i j, (P i j).coeff 2 = 0) :
    let Ap : Matrix (Fin 2) (Fin 2) (Polynomial R) := !![-1, 0; 0, Polynomial.X ^ 2]
    let Bp : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
      !![Polynomial.C sg * Polynomial.X ^ 2, 1; -1, 0]
    let Cp : Matrix (Fin 2) (Fin 2) (Polynomial R) := !![1, 0; 0, Polynomial.X ^ 2]
    let H := Ap * P * Bp * P * Cp
    (∀ i j, (H i j).coeff 0 = 0) ∧ (∀ i j, (H i j).coeff 1 = 0) ∧
    (∀ i j, (H i j).coeff 2 = QMat (-(sg * f ^ 2)) i j) := by
  intro Ap Bp Cp H
  let P₀ : Matrix (Fin 2) (Fin 2) (Polynomial R) := (QMat f).map Polynomial.C
  let Rm : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
    P.map fun p ↦ divXPow 3 (p - Polynomial.C (p.coeff 0))
  have hP : P = P₀ + (Polynomial.X (R := R) ^ 3) • Rm := Matrix.ext fun i j ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, P₀, Rm]
    rw [← h0 i j]; exact poly_eq_C_add_X_cube_mul (P i j) (h1 i j) (h2 i j)
  let H₀ := Ap * P₀ * Bp * P₀ * Cp
  let t : Polynomial R := Polynomial.X ^ 3
  have hM : Ap * P * Bp = Ap * P₀ * Bp + t • (Ap * Rm * Bp) := by
    rw [hP, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hE : H = H₀ + t • (Ap * P₀ * Bp * Rm * Cp + Ap * Rm * Bp * P₀ * Cp +
      t • (Ap * Rm * Bp * Rm * Cp)) := by
    calc H = (Ap * P₀ * Bp + t • (Ap * Rm * Bp)) * (P₀ + t • Rm) * Cp := by
          dsimp only [H]; rw [hM, hP]
      _ = H₀ + t • (Ap * P₀ * Bp * Rm * Cp + Ap * Rm * Bp * P₀ * Cp +
          t • (Ap * Rm * Bp * Rm * Cp)) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
          H₀]; abel
  have hcoeff_lt : ∀ i j k, k < 3 → (H i j).coeff k = (H₀ i j).coeff k := fun i j k hk ↦ by
    rw [hE, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
  have hH₀ : H₀ = !![Polynomial.C (-(sg * f ^ 2)) * Polynomial.X ^ 2,
      Polynomial.C (-(sg * f)) * Polynomial.X ^ 4 + Polynomial.X ^ 2;
      Polynomial.C (sg * f) * Polynomial.X ^ 4 + Polynomial.X ^ 2,
      Polynomial.C sg * Polynomial.X ^ 6] := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [H₀, Ap, Bp, Cp, P₀, QMat, Matrix.mul_apply, Matrix.map_apply, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two] <;> ring
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hcoeff_lt i j 0 (by decide), hH₀]
    fin_cases i <;> fin_cases j <;> simp [-map_neg, -map_mul, -map_pow]
  · rw [hcoeff_lt i j 1 (by decide), hH₀]
    fin_cases i <;> fin_cases j <;> simp [-map_neg, -map_mul, -map_pow]
  · rw [hcoeff_lt i j 2 (by decide), hH₀]
    fin_cases i <;> fin_cases j <;> simp [QMat, -map_neg, -map_mul, -map_pow]

private lemma lemma_3_3_aux {F : Type u} [Field F] {n e_f : ℕ}
    {f : MvPolynomial (Fin n) F} (sg : F)
    {Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n)))}
    (hMs : ∀ M ∈ Ms, IsPrimitiveQMat M)
    (hF : QApprox f 3 e_f (Ms.map LayeredABP.layerMatrix).prod) :
    ∃ Ms' : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n))),
      (∀ M ∈ Ms', IsPrimitiveQMat M) ∧ Ms'.length = 2 * Ms.length + 11 ∧
      QApprox (-(MvPolynomial.C sg * f ^ 2)) 1 (2 * e_f + 4)
        (Ms'.map LayeredABP.layerMatrix).prod := by
  let s_rat : RatFunc F := algebraMap F (RatFunc F) sg * eps F ^ 2
  let Ms' := sqListA F n ++ Ms ++ sqListB F n s_rat ++ Ms ++ sqListC F n
  refine ⟨Ms', fun M hM ↦ ?_, by simp [Ms', sqListA, sqListB, sqListC]; omega, ?_⟩
  · simp only [Ms', List.mem_append, sqListA, sqListB, sqListC, List.mem_cons,
      List.not_mem_nil, or_false] at hM
    rcases hM with ((((rfl | rfl | rfl) | hM) | (rfl | rfl | rfl | rfl)) | hM) |
      (rfl | rfl | rfl | rfl) <;>
      first | exact isPrimitiveQMat_QMat_const _ | exact hMs M hM
  · obtain ⟨PF, hPFd, hPF0, hPFk, hPFm⟩ := (qApprox_iff_exists_polyMat f 3 e_f _).mp hF
    let Ap : Matrix (Fin 2) (Fin 2) (Polynomial (MvPolynomial (Fin n) F)) :=
      !![-1, 0; 0, Polynomial.X ^ 2]
    let Bp : Matrix (Fin 2) (Fin 2) (Polynomial (MvPolynomial (Fin n) F)) :=
      !![Polynomial.C (MvPolynomial.C sg) * Polynomial.X ^ 2, 1; -1, 0]
    let Cp : Matrix (Fin 2) (Fin 2) (Polynomial (MvPolynomial (Fin n) F)) :=
      !![1, 0; 0, Polynomial.X ^ 2]
    let H := Ap * PF * Bp * PF * Cp
    have hH_coeff := coeff_sq_template f (MvPolynomial.C sg) PF hPF0
      (fun i j ↦ hPFk i j 1 le_rfl (by decide)) (fun i j ↦ hPFk i j 2 (by decide) (by decide))
    have hH_deg : ∀ i j, (H i j).natDegree ≤ 2 * e_f + 6 := fun i j ↦ by
      have hAd : ∀ a b, (Ap a b).natDegree ≤ 2 := fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp [Ap]
      have hBd : ∀ a b, (Bp a b).natDegree ≤ 2 := fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp [Bp, Polynomial.natDegree_C_mul_X_pow_le]
      have hCd : ∀ a b, (Cp a b).natDegree ≤ 2 := fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp [Cp]
      have h1 : (H i j).natDegree ≤ 2 + e_f + 2 + e_f + 2 :=
        natDegree_mat_mul_le (natDegree_mat_mul_le
          (natDegree_mat_mul_le (natDegree_mat_mul_le hAd hPFd) hBd) hPFd) hCd i j
      omega
    let Hdiv := H.map (divXPow 2)
    rw [qApprox_iff_exists_polyMat]
    refine ⟨Hdiv, fun i j ↦ (natDegree_divXPow_le 2 (H i j)).trans (by have := hH_deg i j; omega),
      fun i j ↦ by
        change (Hdiv i j).coeff 0 = QMat (-(MvPolynomial.C sg * f ^ 2)) i j
        dsimp only [Hdiv]
        rw [Matrix.map_apply, coeff_divXPow]
        exact hH_coeff.2.2 i j,
      fun _ _ _ hr1 _ ↦ absurd hr1 (by omega), ?_⟩
    have hX2 : H = (Polynomial.X (R := MvPolynomial (Fin n) F) ^ 2) • Hdiv :=
      Matrix.ext fun i j ↦ (X_pow_mul_divXPow 2 (H i j) fun r hr ↦
        if hr0 : r = 0 then hr0 ▸ hH_coeff.1 i j
        else if hr1 : r = 1 then hr1 ▸ hH_coeff.2.1 i j
        else absurd hr (by omega)).symm
    have hevA : (MvPolynomial.C (eps F) : MvPolynomial (Fin n) (RatFunc F)) •
        ((sqListA F n).map LayeredABP.layerMatrix).prod = Ap.map evalEpsHom := by
      rw [sqListA_prod]; exact Matrix.ext fun i j ↦ by
        rw [Matrix.smul_apply, smul_eq_mul]
        fin_cases i <;> fin_cases j
        · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin n) (RatFunc F)) *
              (-MvPolynomial.C (eps F)⁻¹) = -1 by simpa [Ap, evalEpsHom_X] using this
          rw [mul_neg, ← map_mul, mul_inv_cancel₀ (eps_ne_zero F), map_one]
        · simp [Ap]
        · simp [Ap]
        · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin n) (RatFunc F)) *
              MvPolynomial.C (eps F) = MvPolynomial.C (eps F) ^ 2 by
            simpa [Ap, evalEpsHom_X] using this
          ring
    have hevB : ((sqListB F n s_rat).map LayeredABP.layerMatrix).prod = Bp.map evalEpsHom := by
      rw [sqListB_prod]; exact Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Bp, s_rat, evalEpsHom_X, evalEpsHom_C]
    have hevC : (MvPolynomial.C (eps F) : MvPolynomial (Fin n) (RatFunc F)) •
        ((sqListC F n).map LayeredABP.layerMatrix).prod = Cp.map evalEpsHom := by
      rw [sqListC_prod]; exact Matrix.ext fun i j ↦ by
        rw [Matrix.smul_apply, smul_eq_mul]
        fin_cases i <;> fin_cases j
        · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin n) (RatFunc F)) *
              MvPolynomial.C (eps F)⁻¹ = 1 by simpa [Cp, evalEpsHom_X] using this
          rw [← map_mul, mul_inv_cancel₀ (eps_ne_zero F), map_one]
        · simp [Cp]
        · simp [Cp]
        · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin n) (RatFunc F)) *
              MvPolynomial.C (eps F) = MvPolynomial.C (eps F) ^ 2 by
            simpa [Cp, evalEpsHom_X] using this
          ring
    have hscale : (MvPolynomial.C (eps F ^ 2) : MvPolynomial (Fin n) (RatFunc F)) •
          (Ms'.map LayeredABP.layerMatrix).prod =
        (MvPolynomial.C (eps F ^ 2) : MvPolynomial (Fin n) (RatFunc F)) • Hdiv.map evalEpsHom := by
      calc (MvPolynomial.C (eps F ^ 2) : MvPolynomial (Fin n) (RatFunc F)) •
            (Ms'.map LayeredABP.layerMatrix).prod
          = ((MvPolynomial.C (eps F) : MvPolynomial (Fin n) (RatFunc F)) •
                ((sqListA F n).map LayeredABP.layerMatrix).prod) *
              (Ms.map LayeredABP.layerMatrix).prod *
              ((sqListB F n s_rat).map LayeredABP.layerMatrix).prod *
              (Ms.map LayeredABP.layerMatrix).prod *
              ((MvPolynomial.C (eps F) : MvPolynomial (Fin n) (RatFunc F)) •
                ((sqListC F n).map LayeredABP.layerMatrix).prod) := by
            simp only [Ms', List.map_append, List.prod_append, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, pow_two, map_mul]
        _ = (Ap * PF * Bp * PF * Cp).map evalEpsHom := by
            rw [hevA, hPFm, hevB, hevC]; simp only [matrix_map_mul]
        _ = MvPolynomial.C (eps F ^ 2) • Hdiv.map evalEpsHom := by
            conv_lhs => change H.map evalEpsHom; rw [hX2]
            exact Matrix.ext fun i j ↦ by simp [evalEpsHom_X]
    have hC_ne : MvPolynomial.C (eps F ^ 2) ≠ (0 : MvPolynomial (Fin n) (RatFunc F)) := by
      rw [ne_eq, MvPolynomial.C_eq_zero]; exact pow_ne_zero 2 (eps_ne_zero F)
    exact Matrix.ext fun i j ↦ mul_left_cancel₀ hC_ne (by
      simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hscale i) j)

/-- **Lemma 3.3 (Squaring)**: given a length-`n` product of primitive Q-matrices in
`Q(f) + O(ε^3)` with error degree `e_f`, there exist length-`2n + 11` products of primitive
Q-matrices in `Q(-f^2) + O(ε)` and `Q(f^2) + O(ε)` with error degree at most `2 e_f + 4`. -/
theorem lemma_3_3_squaring {F : Type u} [Field F] {n e_f : ℕ}
    {f : MvPolynomial (Fin n) F}
    {Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n)))}
    (hMs : ∀ M ∈ Ms, IsPrimitiveQMat M)
    (hF : QApprox f 3 e_f (Ms.map LayeredABP.layerMatrix).prod) :
    (∃ Ms₁ : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n))),
      (∀ M ∈ Ms₁, IsPrimitiveQMat M) ∧ Ms₁.length = 2 * Ms.length + 11 ∧
      QApprox (-f ^ 2) 1 (2 * e_f + 4) (Ms₁.map LayeredABP.layerMatrix).prod) ∧
    (∃ Ms₂ : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n))),
      (∀ M ∈ Ms₂, IsPrimitiveQMat M) ∧ Ms₂.length = 2 * Ms.length + 11 ∧
      QApprox (f ^ 2) 1 (2 * e_f + 4) (Ms₂.map LayeredABP.layerMatrix).prod) :=
  ⟨by simpa using lemma_3_3_aux 1 hMs hF, by simpa using lemma_3_3_aux (-1) hMs hF⟩

/-- **Lemma 3.4 (Multiplication)**: when `ringChar F ≠ 2`, given length-`n` and length-`m`
products of primitive Q-matrices in `Q((2 : F)⁻¹ • f) + O(ε^3)` and `Q(g) + O(ε^3)` of error
degrees `e_f` and `e_g`, there is a length-`4n + 4m + 37` product of primitive Q-matrices in
`Q(f * g) + O(ε)` of error degree at most `4 e_f + 4 e_g + 12`. -/
theorem lemma_3_4_multiplication {F : Type u} [Field F] (hchar : ringChar F ≠ 2) {n e_f e_g : ℕ}
    {f g : MvPolynomial (Fin n) F}
    {Ms₁ Ms₂ : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n)))}
    (hMs₁ : ∀ M ∈ Ms₁, IsPrimitiveQMat M) (hMs₂ : ∀ M ∈ Ms₂, IsPrimitiveQMat M)
    (hF : QApprox ((2 : F)⁻¹ • f) 3 e_f (Ms₁.map LayeredABP.layerMatrix).prod)
    (hG : QApprox g 3 e_g (Ms₂.map LayeredABP.layerMatrix).prod) :
    ∃ Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin n))),
      (∀ M ∈ Ms, IsPrimitiveQMat M) ∧ Ms.length = 4 * Ms₁.length + 4 * Ms₂.length + 37 ∧
      QApprox (f * g) 1 (4 * e_f + 4 * e_g + 12) (Ms.map LayeredABP.layerMatrix).prod := by
  obtain ⟨Ms_sum, hMs_sum, hlen_sum, hQ_sum⟩ := lemma_3_2_addition_list hMs₁ hMs₂ hF hG
  obtain ⟨H₁, hH₁_prim, hH₁_len, hH₁_q⟩ := (lemma_3_3_squaring hMs₁ hF).1
  obtain ⟨H₂, hH₂_prim, hH₂_len, hH₂_q⟩ := (lemma_3_3_squaring hMs₂ hG).1
  obtain ⟨H₃, hH₃_prim, hH₃_len, hH₃_q⟩ := (lemma_3_3_squaring hMs_sum hQ_sum).2
  obtain ⟨H₁₂, hH₁₂_prim, hH₁₂_len, hH₁₂_q⟩ :=
    lemma_3_2_addition_list hH₁_prim hH₂_prim hH₁_q hH₂_q
  obtain ⟨H, hH_prim, hH_len, hH_q⟩ :=
    lemma_3_2_addition_list hH₁₂_prim hH₃_prim hH₁₂_q hH₃_q
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hid : -((2 : F)⁻¹ • f) ^ 2 + (-g ^ 2) + ((2 : F)⁻¹ • f + g) ^ 2 = f * g := by
    rw [MvPolynomial.smul_eq_C_mul]
    calc -(MvPolynomial.C (2 : F)⁻¹ * f) ^ 2 + -g ^ 2 + (MvPolynomial.C (2 : F)⁻¹ * f + g) ^ 2
        = MvPolynomial.C (2 : F) * MvPolynomial.C (2 : F)⁻¹ * (f * g) := by rw [map_ofNat]; ring
      _ = f * g := by rw [← map_mul, mul_inv_cancel₀ h2, map_one, one_mul]
  rw [hid] at hH_q
  have hlen_H : H.length = 4 * Ms₁.length + 4 * Ms₂.length + 37 := by
    rw [hH_len, hH₁₂_len, hH₁_len, hH₂_len, hH₃_len, hlen_sum]; ring
  have he_H : (2 * e_f + 4 + (2 * e_g + 4)) + (2 * (e_f + e_g) + 4) = 4 * e_f + 4 * e_g + 12 := by
    ring
  exact ⟨H, hH_prim, hlen_H, he_H ▸ hH_q⟩

/-! ### 3. Propositions 3.5, 3.6 and Theorem 3.1 (+ Section 5 Remark) -/

private lemma comp_X_cube_injective (F : Type u) [Field F] :
    Function.Injective (Polynomial.compRingHom (Polynomial.X ^ 3 : Polynomial F)) := by
  rw [injective_iff_map_eq_zero]; intro p hp; by_contra hp0
  change p.comp (Polynomial.X ^ 3) = 0 at hp
  have hdeg : (p.comp (Polynomial.X ^ 3)).natDegree = p.natDegree * 3 := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  by_cases hpd : p.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hpd
    simp only [Polynomial.C_comp] at hp; exact hp0 hp
  · have hpos : 0 < (p.comp (Polynomial.X ^ 3)).natDegree := by omega
    rw [hp, Polynomial.natDegree_zero] at hpos; omega

private noncomputable def epsCube (F : Type u) [Field F] : RatFunc F →+* RatFunc F :=
  IsFractionRing.lift
    (g := (algebraMap (Polynomial F) (RatFunc F)).comp
      (Polynomial.compRingHom (Polynomial.X ^ 3)))
    ((IsFractionRing.injective (Polynomial F) (RatFunc F)).comp (comp_X_cube_injective F))

private lemma epsCube_algebraMap {F : Type u} [Field F] (a : F) :
    epsCube F (algebraMap F (RatFunc F) a) = algebraMap F (RatFunc F) a := by
  change IsFractionRing.lift _ (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C a)) = _
  rw [IsFractionRing.lift_algebraMap, IsScalarTower.algebraMap_apply F (Polynomial F) (RatFunc F)]
  simp [Polynomial.compRingHom]

private lemma epsCube_eps {F : Type u} [Field F] : epsCube F (eps F) = eps F ^ 3 := by
  rw [eps_eq]
  change IsFractionRing.lift _ (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) = _
  rw [IsFractionRing.lift_algebraMap]; simp [Polynomial.compRingHom, map_pow]

private noncomputable def mapAffineConst {A B σ : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (f : A →+* B) (L : AffineForm A σ) : AffineForm B σ :=
  ⟨f L.const, L.linear.mapRange f (map_zero f)⟩

private lemma satisfiesLabel_wst_mapAffineConst {A B σ : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) {L : AffineForm A σ} (hL : SatisfiesLabel .wst L) :
    SatisfiesLabel .wst (mapAffineConst f L) := by
  rw [satisfiesLabel_wst_iff] at hL ⊢
  rcases hL with h0 | ⟨x, hc, hlin⟩
  · exact Or.inl (by simp [mapAffineConst, h0])
  · exact Or.inr ⟨x, by simp [mapAffineConst, hc], by simp [mapAffineConst, hlin,
    Finsupp.mapRange_single]⟩

private lemma toMvPolynomial_mapAffineConst {A B σ : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (L : AffineForm A σ) :
    (mapAffineConst f L).toMvPolynomial = MvPolynomial.map f L.toMvPolynomial := by
  rw [AffineForm.toMvPolynomial_mk, AffineForm.toMvPolynomial_mk, map_add, MvPolynomial.map_C]
  congr 1; dsimp only [mapAffineConst]
  rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  change (L.linear.sum fun x a ↦ MvPolynomial.C (f a) * MvPolynomial.X x) =
    (MvPolynomial.map f) (L.linear.sum fun x a ↦ MvPolynomial.C a * MvPolynomial.X x)
  rw [map_finsuppSum]; exact Finsupp.sum_congr fun x _ ↦ by simp

private lemma qApprox_evalEpsPow3 {F : Type u} [Field F] {n e : ℕ}
    {f : MvPolynomial (Fin n) F}
    {M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) (RatFunc F))}
    (h : QApprox f 1 e M) :
    QApprox f 3 (3 * e) (M.map (MvPolynomial.map (epsCube F))) := by
  intro i j; obtain ⟨cs, h0, -, hM⟩ := h i j
  refine ⟨fun r ↦ if r.val % 3 = 0 then cs ⟨r.val / 3, by omega⟩ else 0,
    by simpa using h0, fun r hr1 hr3 ↦ by simp [show r.val % 3 ≠ 0 by omega], ?_⟩
  simp only [Matrix.map_apply, hM, map_sum]; symm
  let emb : Fin (e + 1) ↪ Fin (3 * e + 1) :=
    ⟨fun q ↦ ⟨3 * q.val, by omega⟩, fun a b hab ↦ Fin.ext (by
      have hval := congrArg Fin.val hab; change 3 * a.val = 3 * b.val at hval; omega)⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hmod : (emb q).val % 3 = 0 := by change (3 * q.val) % 3 = 0; omega
    have hdiv : (emb q).val / 3 = q.val := by change (3 * q.val) / 3 = q.val; omega
    simp only [hmod, ↓reduceIte, map_mul, MvPolynomial.map_C, map_pow, epsCube_eps,
      MvPolynomial.map_map]
    have hcomp : (epsCube F).comp (algebraMap F (RatFunc F)) = algebraMap F (RatFunc F) := by
      ext a; exact epsCube_algebraMap a
    rw [hcomp]
    congr 1
    · rw [show (emb q).val = 3 * q.val from rfl, pow_mul]
    · congr 1; congr 1; exact Fin.ext hdiv
  · intro r _ hr
    have hmod : r.val % 3 ≠ 0 := fun h0m ↦ by
      apply hr
      refine Finset.mem_map.mpr ⟨⟨r.val / 3, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change 3 * (r.val / 3) = r.val
      omega
    simp [hmod]

private lemma qApprox_single_const_mul {F : Type u} [Field F] (hchar : ringChar F ≠ 2) {v : ℕ}
    (α : F) (L : AffineForm (RatFunc F) (Fin v)) (p : MvPolynomial (Fin v) F)
    (hLp : QApprox p 3 0 (([!![L, affineConst 1; affineConst 1, affineConst 0]] : List _).map
      LayeredABP.layerMatrix).prod)
    (hL : IsPrimitiveQMat !![L, affineConst 1; affineConst 1, affineConst 0]) :
    ∃ Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v))),
      (∀ M ∈ Ms, IsPrimitiveQMat M) ∧ Ms.length = 45 ∧
      QApprox (MvPolynomial.C α * p) 1 12 (Ms.map LayeredABP.layerMatrix).prod := by
  let M₁ : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v)) :=
    !![affineConst (algebraMap F (RatFunc F) ((2 : F)⁻¹ * α)), affineConst 1;
       affineConst 1, affineConst 0]
  have hQ₁ : QApprox ((2 : F)⁻¹ • MvPolynomial.C α) 3 0
      (([M₁] : List _).map LayeredABP.layerMatrix).prod := by
    rw [qApprox_iff_exists_polyMat]
    refine ⟨(QMat ((2 : F)⁻¹ • MvPolynomial.C α)).map Polynomial.C,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun i j r hr _ ↦ by
        rw [Matrix.map_apply, Polynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)],
      Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [M₁, LayeredABP.layerMatrix_apply, evalEpsHom_C, MvPolynomial.smul_eq_C_mul]
  exact lemma_3_4_multiplication hchar
    (fun M hM ↦ by
      simp only [List.mem_singleton] at hM; subst hM; exact isPrimitiveQMat_QMat_const _)
    (fun M hM ↦ by simp only [List.mem_singleton] at hM; subst hM; exact hL) hQ₁ hLp

private lemma proposition_3_5_aux {F : Type u} [Field F] (hchar : ringChar F ≠ 2) {v : ℕ} :
    ∀ (d : ℕ) (φ : AlgebraicFormula F (Fin v)), formulaDepth φ ≤ d → ∀ (α : F),
      ∃ Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v))),
        (∀ M ∈ Ms, IsPrimitiveQMat M) ∧ Ms.length % 2 = 1 ∧ Ms.length ≤ 45 * 9 ^ d ∧
        QApprox (MvPolynomial.C α * φ.toMvPolynomial) 1 (12 * 25 ^ d)
          (Ms.map LayeredABP.layerMatrix).prod
  | d, .const β, _, α => by
    let M₂ : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v)) :=
      !![affineConst (algebraMap F (RatFunc F) β), affineConst 1; affineConst 1, affineConst 0]
    have hQ₂ : QApprox (MvPolynomial.C β) 3 0
        (([M₂] : List _).map LayeredABP.layerMatrix).prod := by
      rw [qApprox_iff_exists_polyMat]
      refine ⟨(QMat (MvPolynomial.C β)).map Polynomial.C, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
        fun i j r hr _ ↦ by
          rw [Matrix.map_apply, Polynomial.coeff_C,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)],
        Matrix.ext fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp [M₂, LayeredABP.layerMatrix_apply, evalEpsHom_C]
    obtain ⟨Ms, hMs, hlen, hQ⟩ :=
      qApprox_single_const_mul hchar α _ _ hQ₂ (isPrimitiveQMat_QMat_const _)
    have h9 : 1 ≤ 9 ^ d := Nat.one_le_pow _ _ (by decide)
    have h25 : 1 ≤ 25 ^ d := Nat.one_le_pow _ _ (by decide)
    obtain ⟨P, hPd, hP0, hPk, hPm⟩ := (qApprox_iff_exists_polyMat _ _ _ _).mp hQ
    rw [AlgebraicFormula.toMvPolynomial_const]
    exact ⟨Ms, hMs, by omega, by omega, (qApprox_iff_exists_polyMat _ _ _ _).mpr
      ⟨P, fun i j ↦ (hPd i j).trans (by omega), hP0, hPk, hPm⟩⟩
  | d, .var x, _, α => by
    let M₂ : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v)) :=
      !![affineVar x, affineConst 1; affineConst 1, affineConst 0]
    have hQ₂ : QApprox (MvPolynomial.X x) 3 0
        (([M₂] : List _).map LayeredABP.layerMatrix).prod := by
      rw [qApprox_iff_exists_polyMat]
      refine ⟨(QMat (MvPolynomial.X x)).map Polynomial.C, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
        fun i j r hr _ ↦ by
          rw [Matrix.map_apply, Polynomial.coeff_C,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)],
        Matrix.ext fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp [M₂, LayeredABP.layerMatrix_apply, evalEpsHom_C]
    obtain ⟨Ms, hMs, hlen, hQ⟩ :=
      qApprox_single_const_mul hchar α _ _ hQ₂ (isPrimitiveQMat_QMat_var _)
    have h9 : 1 ≤ 9 ^ d := Nat.one_le_pow _ _ (by decide)
    have h25 : 1 ≤ 25 ^ d := Nat.one_le_pow _ _ (by decide)
    obtain ⟨P, hPd, hP0, hPk, hPm⟩ := (qApprox_iff_exists_polyMat _ _ _ _).mp hQ
    rw [AlgebraicFormula.toMvPolynomial_var]
    exact ⟨Ms, hMs, by omega, by omega, (qApprox_iff_exists_polyMat _ _ _ _).mpr
      ⟨P, fun i j ↦ (hPd i j).trans (by omega), hP0, hPk, hPm⟩⟩
  | 0, .add φ₁ φ₂, hd, _ => by simp only [formulaDepth_add] at hd; omega
  | 0, .mul φ₁ φ₂, hd, _ => by simp only [formulaDepth_mul] at hd; omega
  | d + 1, .add φ₁ φ₂, hd, α => by
    simp only [formulaDepth_add] at hd
    obtain ⟨Ms₁, hMs₁, hodd₁, hlen₁, hQ₁⟩ := proposition_3_5_aux hchar d φ₁ (by omega) α
    obtain ⟨Ms₂, hMs₂, hodd₂, hlen₂, hQ₂⟩ := proposition_3_5_aux hchar d φ₂ (by omega) α
    obtain ⟨Ms, hMs, hlen, hQ⟩ := lemma_3_2_addition_list hMs₁ hMs₂ hQ₁ hQ₂
    refine ⟨Ms, hMs, by omega, by rw [pow_succ]; omega, ?_⟩
    rw [AlgebraicFormula.toMvPolynomial_add, mul_add]
    obtain ⟨P, hPd, hP0, hPk, hPm⟩ := (qApprox_iff_exists_polyMat _ _ _ _).mp hQ
    exact (qApprox_iff_exists_polyMat _ _ _ _).mpr
      ⟨P, fun i j ↦ (hPd i j).trans (by rw [pow_succ]; omega), hP0, hPk, hPm⟩
  | d + 1, .mul φ₁ φ₂, hd, α => by
    simp only [formulaDepth_mul] at hd
    obtain ⟨Ms₁, hMs₁, hodd₁, hlen₁, hQ₁⟩ :=
      proposition_3_5_aux hchar d φ₁ (by omega) ((2 : F)⁻¹ * α)
    obtain ⟨Ms₂, hMs₂, hodd₂, hlen₂, hQ₂⟩ := proposition_3_5_aux hchar d φ₂ (by omega) 1
    let lift3 : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v))) →
        List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v))) :=
      List.map (Matrix.map · (mapAffineConst (epsCube F)))
    have h_lift_prim : ∀ Ms, (∀ M ∈ Ms, IsPrimitiveQMat M) →
        ∀ M ∈ lift3 Ms, IsPrimitiveQMat M := fun Ms hMs M hM ↦ by
      obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hM
      obtain ⟨L, hL, rfl⟩ := hMs N hN
      refine ⟨mapAffineConst (epsCube F) L, satisfiesLabel_wst_mapAffineConst _ hL,
        Matrix.ext fun i j ↦ AffineForm.ext ?_ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [mapAffineConst]
      · fin_cases i <;> fin_cases j <;> simp [mapAffineConst]
    have h_lift_prod : ∀ Ms, ((lift3 Ms).map LayeredABP.layerMatrix).prod =
        ((Ms.map LayeredABP.layerMatrix).prod).map (MvPolynomial.map (epsCube F)) := fun Ms ↦ by
      induction Ms with
      | nil => exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [lift3]
      | cons M Ms ih =>
        simp only [lift3, List.map_cons, List.prod_cons, ih, matrix_map_mul]
        congr 1; exact Matrix.ext fun i j ↦ toMvPolynomial_mapAffineConst (epsCube F) (M i j)
    have hQ₁' : QApprox ((2 : F)⁻¹ • (MvPolynomial.C α * φ₁.toMvPolynomial)) 3
        (3 * (12 * 25 ^ d)) (((lift3 Ms₁).map LayeredABP.layerMatrix).prod) := by
      rw [h_lift_prod, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
      exact qApprox_evalEpsPow3 hQ₁
    have hQ₂' : QApprox φ₂.toMvPolynomial 3 (3 * (12 * 25 ^ d))
        (((lift3 Ms₂).map LayeredABP.layerMatrix).prod) := by
      rw [h_lift_prod]
      have h1 : MvPolynomial.C (1 : F) * φ₂.toMvPolynomial = φ₂.toMvPolynomial := by simp
      exact qApprox_evalEpsPow3 (h1 ▸ hQ₂)
    obtain ⟨Ms, hMs, hlen, hQ⟩ := lemma_3_4_multiplication hchar
      (h_lift_prim Ms₁ hMs₁) (h_lift_prim Ms₂ hMs₂) hQ₁' hQ₂'
    have h9 : 1 ≤ 9 ^ d := Nat.one_le_pow _ _ (by decide)
    have h25 : 1 ≤ 25 ^ d := Nat.one_le_pow _ _ (by decide)
    have hlen1' : (lift3 Ms₁).length = Ms₁.length := by simp [lift3]
    have hlen2' : (lift3 Ms₂).length = Ms₂.length := by simp [lift3]
    refine ⟨Ms, hMs, by omega, by rw [hlen, hlen1', hlen2', pow_succ]; omega, ?_⟩
    rw [AlgebraicFormula.toMvPolynomial_mul, ← mul_assoc]
    obtain ⟨P, hPd, hP0, hPk, hPm⟩ := (qApprox_iff_exists_polyMat _ _ _ _).mp hQ
    exact (qApprox_iff_exists_polyMat _ _ _ _).mpr
      ⟨P, fun i j ↦ (hPd i j).trans (by rw [pow_succ]; omega), hP0, hPk, hPm⟩

/-- **Proposition 3.5**: when `ringChar F ≠ 2`, for any algebraic formula `φ` of depth `d` and
any constant `α : F`, there is a list `Ms` of primitive Q-matrices over `RatFunc F` of odd length
`≤ 45 * 9 ^ d` whose product satisfies `QApprox (C α * φ.toMvPolynomial) 1 (12 * 25 ^ d)`. -/
theorem proposition_3_5 {F : Type u} [Field F] (hchar : ringChar F ≠ 2) {v : ℕ}
    (φ : AlgebraicFormula F (Fin v)) (α : F) :
    ∃ Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v))),
      (∀ M ∈ Ms, IsPrimitiveQMat M) ∧ Ms.length % 2 = 1 ∧
      Ms.length ≤ 45 * 9 ^ formulaDepth φ ∧
      QApprox (MvPolynomial.C α * φ.toMvPolynomial) 1 (12 * 25 ^ formulaDepth φ)
        (Ms.map LayeredABP.layerMatrix).prod :=
  proposition_3_5_aux hchar (formulaDepth φ) φ le_rfl α

private lemma pow_four_log_le_of_le_pow_two {b k m : ℕ} (hb : b ≤ 2 ^ k) :
    b ^ (4 * Nat.log 2 m + 4) ≤ b ^ 4 * (m + 1) ^ (4 * k) := by
  rw [pow_add, pow_mul, mul_comm _ (b ^ 4)]
  refine Nat.mul_le_mul_left (b ^ 4) ?_
  by_cases hm : m = 0
  · subst hm; simp
  · calc (b ^ 4) ^ Nat.log 2 m
        ≤ ((2 ^ k) ^ 4) ^ Nat.log 2 m := Nat.pow_le_pow_left (Nat.pow_le_pow_left hb 4) _
      _ = (2 ^ Nat.log 2 m) ^ (4 * k) := by
        rw [← pow_mul, ← pow_mul, show k * (4 * Nat.log 2 m) = Nat.log 2 m * (4 * k) by ring,
          pow_mul]
      _ ≤ (m + 1) ^ (4 * k) :=
          Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 hm).trans (Nat.le_succ m)) _

/-- **Proposition 3.6**: when `ringChar F ≠ 2`, for every `f ∈ VPe F`, there exist polynomially
bounded functions `L, e : ℕ → ℕ` such that for each `n`, a product of at most `L n` (and an odd
number of) primitive Q-matrices lies in `Q(f.poly n) + O(ε)` with error degree at most `e n`. -/
theorem proposition_3_6 {F : Type u} [Field F] (hchar : ringChar F ≠ 2) {f : PolynomialFamily F}
    (hf : f ∈ VPe F) :
    ∃ L e : ℕ → ℕ, PolynomiallyBounded L ∧ PolynomiallyBounded e ∧
      ∀ n, ∃ Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin (f.vars n)))),
        (∀ M ∈ Ms, IsPrimitiveQMat M) ∧ Ms.length % 2 = 1 ∧ Ms.length ≤ L n ∧
        QApprox (f.poly n) 1 (e n) (Ms.map LayeredABP.layerMatrix).prod := by
  obtain ⟨_, s, hs, hφ⟩ := hf
  let L : ℕ → ℕ := fun n ↦ 45 * (9 ^ 4 * (s n + 1) ^ 16)
  let e : ℕ → ℕ := fun n ↦ 12 * (25 ^ 4 * (s n + 1) ^ 20)
  refine ⟨L, e, by dsimp [L]; fun_prop, by dsimp [e]; fun_prop, fun n ↦ ?_⟩
  obtain ⟨φ, hleaf, hpoly⟩ := hφ n
  obtain ⟨ψ, hψ_poly, hψ_depth⟩ := exists_depth_le_log φ
  obtain ⟨Ms, hMs, hodd, hlen, hQ⟩ := proposition_3_5 hchar ψ 1
  have h1 : MvPolynomial.C (1 : F) * ψ.toMvPolynomial = f.poly n := by
    rw [map_one, one_mul, hψ_poly, hpoly]
  rw [h1] at hQ
  have hlog := Nat.log_mono_right (b := 2) hleaf
  have h9 : 45 * 9 ^ formulaDepth ψ ≤ L n := Nat.mul_le_mul_left 45
    ((Nat.pow_le_pow_right (by decide) (hψ_depth.trans (by omega))).trans
      (pow_four_log_le_of_le_pow_two (b := 9) (k := 4) (by decide)))
  have h25 : 12 * 25 ^ formulaDepth ψ ≤ e n := Nat.mul_le_mul_left 12
    ((Nat.pow_le_pow_right (by decide) (hψ_depth.trans (by omega))).trans
      (pow_four_log_le_of_le_pow_two (b := 25) (k := 5) (by decide)))
  refine ⟨Ms, hMs, hodd, hlen.trans h9, ?_⟩
  obtain ⟨P, hPd, hP0, hPk, hPm⟩ := (qApprox_iff_exists_polyMat _ _ _ _).mp hQ
  exact (qApprox_iff_exists_polyMat _ _ _ _).mpr ⟨P, fun i j ↦ (hPd i j).trans h25, hP0, hPk, hPm⟩

/-- **Section 5 Remark (strengthening of Theorem 3.1)**: when `ringChar F ≠ 2`,
`VPe F ⊆ polyApproxClosure (VPk 2 .wst) F`. -/
theorem theorem_3_1_wst (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VPe F ⊆ polyApproxClosure (VPk 2 .wst) F := by
  intro f hf
  obtain ⟨L, e, hL, he, hMs⟩ := proposition_3_6 hchar hf
  choose Ms hMs_prim _ hMs_len hMs_q using hMs
  let B : ∀ n, LayeredABP (RatFunc F) (Fin (f.vars n)) 2 := fun n ↦ qMatListToABP (Ms n)
  refine ⟨e, ⟨f.vars, fun n ↦ (B n).evalPoly⟩, he,
    ⟨hf.1, L, hL, fun n ↦ ⟨B n, qMatListToABP_hasLabelType_wst (hMs_prim n), hMs_len n, rfl⟩⟩,
    fun _ ↦ rfl, fun n ↦ ?_⟩
  simpa [B, qMatListToABP_evalPoly] using (hMs_q n).approxPoly_zero_zero

/-- **Theorem 3.1**: when `ringChar F ≠ 2`, `VPe F ⊆ polyApproxClosure (VPk 2 .g) F`. -/
theorem theorem_3_1 (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VPe F ⊆ polyApproxClosure (VPk 2 .g) F :=
  (theorem_3_1_wst F hchar).trans
    (polyApproxClosure_mono (fun K _ ↦ VPk_mono_label (by decide) K) F)

/-! ### 4. Example 3.7: Explicit Width-2 Approximation of `x₁ x₂ + ... + x₁₅ x₁₆` -/

/-- The 4-matrix `2 × 2` product `F(x₁, x₂)` from Example 3.7. -/
noncomputable def ex37Matrices {F : Type u} [Field F] {v : ℕ} (x₁ x₂ : Fin v) :
    List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v))) :=
  [ !![affineConst (eps F)⁻¹ + (-((2 : RatFunc F)⁻¹ * eps F)) • affineVar x₁,
       (-((2 : RatFunc F)⁻¹ * (eps F)⁻¹)) • affineVar x₁;
       affineConst (eps F ^ 3), affineConst (eps F)],
    !![((2 : RatFunc F)⁻¹ * eps F ^ 2) • affineVar x₁ + (-(eps F ^ 2)) • affineVar x₂ +
         affineConst 1,
       (2 : RatFunc F)⁻¹ • affineVar x₁ + (-1 : RatFunc F) • affineVar x₂;
       affineConst (eps F ^ 2), affineConst 1],
    !![((2 : RatFunc F)⁻¹ * eps F ^ 2) • affineVar x₁ + affineConst 1,
       (-(2 : RatFunc F)⁻¹) • affineVar x₁;
       affineConst (-(eps F ^ 2)), affineConst 1],
    !![((2 : RatFunc F)⁻¹ * (eps F)⁻¹) • affineVar x₁ + (eps F)⁻¹ • affineVar x₂,
       affineConst (eps F);
       affineConst (eps F)⁻¹, affineConst 0] ]

/-- **Example 3.7 (Single Pair)**: when `ringChar F ≠ 2`, the 4-matrix product `F(x₁, x₂)`
satisfies `QApprox (X x₁ * X x₂) 1 8`. -/
theorem example_3_7_pair {F : Type u} [Field F] (hchar : ringChar F ≠ 2) {v : ℕ}
    (x₁ x₂ : Fin v) :
    QApprox (F := F) (MvPolynomial.X x₁ * MvPolynomial.X x₂) 1 8
      (((ex37Matrices (F := F) x₁ x₂).map LayeredABP.layerMatrix).prod) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have he : eps F ≠ 0 := eps_ne_zero F
  let c2inv : MvPolynomial (Fin v) F := MvPolynomial.C (2 : F)⁻¹
  let u : MvPolynomial (Fin v) F := MvPolynomial.X x₁
  let w : MvPolynomial (Fin v) F := MvPolynomial.X x₂
  let M₁ : Matrix (Fin 2) (Fin 2) (Polynomial (MvPolynomial (Fin v) F)) :=
    !![1 - Polynomial.C (c2inv * u) * Polynomial.X ^ 2, -Polynomial.C (c2inv * u);
       Polynomial.X ^ 4, Polynomial.X ^ 2]
  let M₂ : Matrix (Fin 2) (Fin 2) (Polynomial (MvPolynomial (Fin v) F)) :=
    !![Polynomial.C (c2inv * u - w) * Polynomial.X ^ 2 + 1, Polynomial.C (c2inv * u - w);
       Polynomial.X ^ 2, 1]
  let M₃ : Matrix (Fin 2) (Fin 2) (Polynomial (MvPolynomial (Fin v) F)) :=
    !![Polynomial.C (c2inv * u) * Polynomial.X ^ 2 + 1, -Polynomial.C (c2inv * u);
       -Polynomial.X ^ 2, 1]
  let M₄ : Matrix (Fin 2) (Fin 2) (Polynomial (MvPolynomial (Fin v) F)) :=
    !![Polynomial.C (c2inv * u + w), Polynomial.X ^ 2; 1, 0]
  let H := M₁ * M₂ * M₃ * M₄
  have hdeg : ∀ i j, (H i j).natDegree ≤ 10 := fun i j ↦ by
    have hd1 : ∀ a b, (M₁ a b).natDegree ≤ 4 := fun a b ↦ by
      fin_cases a <;> fin_cases b <;>
        dsimp only [M₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide)))
      · exact (Polynomial.natDegree_neg _).le.trans
          ((Polynomial.natDegree_C _).le.trans (by decide))
      · exact Polynomial.natDegree_X_pow_le 4
      · exact (Polynomial.natDegree_X_pow_le 2).trans (by decide)
    have hd2 : ∀ a b, (M₂ a b).natDegree ≤ 2 := fun a b ↦ by
      fin_cases a <;> fin_cases b <;>
        dsimp only [M₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_C_mul_X_pow_le _ _) (by simp))
      · exact (Polynomial.natDegree_C _).le.trans (by decide)
      · exact Polynomial.natDegree_X_pow_le 2
      · simp
    have hd3 : ∀ a b, (M₃ a b).natDegree ≤ 2 := fun a b ↦ by
      fin_cases a <;> fin_cases b <;>
        dsimp only [M₃, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_C_mul_X_pow_le _ _) (by simp))
      · exact (Polynomial.natDegree_neg _).le.trans
          ((Polynomial.natDegree_C _).le.trans (by decide))
      · exact (Polynomial.natDegree_neg _).le.trans (Polynomial.natDegree_X_pow_le 2)
      · simp
    have hd4 : ∀ a b, (M₄ a b).natDegree ≤ 2 := fun a b ↦ by
      fin_cases a <;> fin_cases b <;>
        dsimp only [M₄, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact (Polynomial.natDegree_C _).le.trans (by decide)
      · exact Polynomial.natDegree_X_pow_le 2
      · simp
      · simp
    have hm : (H i j).natDegree ≤ 4 + 2 + 2 + 2 := natDegree_mat_mul_le
      (natDegree_mat_mul_le (natDegree_mat_mul_le hd1 hd2) hd3) hd4 i j
    omega
  have hc : ∀ i j, (H i j).coeff 0 = 0 ∧ (H i j).coeff 1 = 0 ∧
      (H i j).coeff 2 = QMat (u * w) i j := fun i j ↦ by
    let a := c2inv * u
    let b := c2inv * u - w
    let d := c2inv * u + w
    have hmul2 : 2 * c2inv = 1 := by
      simp [c2inv, ← map_ofNat (MvPolynomial.C) 2, ← map_mul, mul_inv_cancel₀ h2]
    have h12 : M₁ * M₂ =
        !![-Polynomial.C (a * b) * Polynomial.X ^ 4 + Polynomial.C (b - 2 * a) * Polynomial.X ^ 2 +
          1,
           -Polynomial.C (a * b) * Polynomial.X ^ 2 + Polynomial.C (b - a);
           Polynomial.C b * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 4,
           Polynomial.C b * Polynomial.X ^ 4 + Polynomial.X ^ 2] :=
      Matrix.ext fun r c ↦ by
        fin_cases r <;> fin_cases c <;>
          simp [M₁, M₂, a, b, Matrix.mul_apply, -map_mul, -map_add, -map_sub, -map_neg] <;>
          simp only [map_sub, map_neg, map_mul, map_ofNat] <;> ring
    have h34 : M₃ * M₄ =
        !![Polynomial.C (a * d) * Polynomial.X ^ 2 + Polynomial.C (d - a),
           Polynomial.C a * Polynomial.X ^ 4 + Polynomial.X ^ 2;
           -Polynomial.C d * Polynomial.X ^ 2 + 1,
           -Polynomial.X ^ 4] :=
      Matrix.ext fun r c ↦ by
        fin_cases r <;> fin_cases c <;> simp [M₃, M₄, a, d, Matrix.mul_apply] <;> ring
    have hH_eq : H =
        !![Polynomial.C (u * w) * Polynomial.X ^ 2 +
            Polynomial.C (a * d * (b - 2 * a) - a * b * (d - a) + a * b * d) * Polynomial.X ^ 4 -
            Polynomial.C (a ^ 2 * b * d) * Polynomial.X ^ 6,
           Polynomial.X ^ 2 + Polynomial.C (a * (b - 2 * a)) * Polynomial.X ^ 6 -
            Polynomial.C (a ^ 2 * b) * Polynomial.X ^ 8;
           Polynomial.X ^ 2 + Polynomial.C (2 * a * d - a * b) * Polynomial.X ^ 6 +
            Polynomial.C (a * b * d) * Polynomial.X ^ 8,
           Polynomial.C (a * b) * Polynomial.X ^ 10 +
            Polynomial.C (2 * a) * Polynomial.X ^ 8 + Polynomial.X ^ 6] := by
      rw [show H = (M₁ * M₂) * (M₃ * M₄) from Matrix.mul_assoc _ _ _, h12, h34]
      refine Matrix.ext fun r c ↦ ?_
      fin_cases r <;> fin_cases c
      · have h0 : d - a + (b - a) = 0 := by dsimp [a, b, d]; ring
        have h2c : (b - 2 * a) * (d - a) + a * d - d * (b - a) - a * b = u * w := by
          dsimp [a, b, d]
          linear_combination (norm := ring) (u * w) * hmul2
        suffices (-Polynomial.C (a * b) * Polynomial.X ^ 4 +
              Polynomial.C (b - 2 * a) * Polynomial.X ^ 2 + 1) *
            (Polynomial.C (a * d) * Polynomial.X ^ 2 + Polynomial.C (d - a)) +
            (-Polynomial.C (a * b) * Polynomial.X ^ 2 + Polynomial.C (b - a)) *
            (-Polynomial.C d * Polynomial.X ^ 2 + 1) =
          Polynomial.C (u * w) * Polynomial.X ^ 2 +
            Polynomial.C (a * d * (b - 2 * a) - a * b * (d - a) + a * b * d) * Polynomial.X ^ 4 -
            Polynomial.C (a ^ 2 * b * d) * Polynomial.X ^ 6 by
          simpa [Matrix.mul_apply, -map_mul, -map_add, -map_sub, -map_neg] using this
        calc (-Polynomial.C (a * b) * Polynomial.X ^ 4 +
                Polynomial.C (b - 2 * a) * Polynomial.X ^ 2 + 1) *
              (Polynomial.C (a * d) * Polynomial.X ^ 2 + Polynomial.C (d - a)) +
              (-Polynomial.C (a * b) * Polynomial.X ^ 2 + Polynomial.C (b - a)) *
              (-Polynomial.C d * Polynomial.X ^ 2 + 1)
            = Polynomial.C (d - a + (b - a)) +
              Polynomial.C ((b - 2 * a) * (d - a) + a * d - d * (b - a) - a * b) *
                Polynomial.X ^ 2 +
              Polynomial.C (a * d * (b - 2 * a) - a * b * (d - a) + a * b * d) *
                Polynomial.X ^ 4 -
              Polynomial.C (a ^ 2 * b * d) * Polynomial.X ^ 6 := by
                simp only [map_add, map_sub, map_mul, map_pow]; ring
          _ = _ := by rw [h0, h2c, map_zero, zero_add]
      · simp [Matrix.mul_apply, map_ofNat]; ring
      · have h4c : b + d - 2 * a = 0 := by dsimp [a, b, d]; ring
        suffices (Polynomial.C b * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 4) *
            (Polynomial.C (a * d) * Polynomial.X ^ 2 + Polynomial.C (d - a)) +
            (Polynomial.C b * Polynomial.X ^ 4 + Polynomial.X ^ 2) *
            (-Polynomial.C d * Polynomial.X ^ 2 + 1) =
          Polynomial.X ^ 2 + Polynomial.C (2 * a * d - a * b) * Polynomial.X ^ 6 +
            Polynomial.C (a * b * d) * Polynomial.X ^ 8 by
          simpa [Matrix.mul_apply, -map_mul, -map_add, -map_sub, -map_neg] using this
        calc (Polynomial.C b * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 4) *
              (Polynomial.C (a * d) * Polynomial.X ^ 2 + Polynomial.C (d - a)) +
              (Polynomial.C b * Polynomial.X ^ 4 + Polynomial.X ^ 2) *
              (-Polynomial.C d * Polynomial.X ^ 2 + 1)
            = Polynomial.X ^ 2 + Polynomial.C (b + d - 2 * a) * Polynomial.X ^ 4 +
              Polynomial.C (2 * a * d - a * b) * Polynomial.X ^ 6 +
              Polynomial.C (a * b * d) * Polynomial.X ^ 8 := by
                simp only [map_add, map_sub, map_mul, map_ofNat]; ring
          _ = _ := by rw [h4c, map_zero, zero_mul, add_zero]
      · simp [Matrix.mul_apply, map_ofNat]; ring
    rw [hH_eq]
    fin_cases i <;> fin_cases j <;>
      simp [QMat, -map_mul, -map_add, -map_sub, -map_neg]
  let Hdiv := H.map (divXPow 2)
  rw [qApprox_iff_exists_polyMat]
  refine ⟨Hdiv, fun i j ↦ (natDegree_divXPow_le 2 (H i j)).trans (by have := hdeg i j; omega),
    fun i j ↦ by simp [Hdiv, coeff_divXPow, (hc i j).2.2, u, w],
    fun _ _ _ hr _ ↦ absurd hr (by omega), ?_⟩
  have hX2 : H = (Polynomial.X (R := MvPolynomial (Fin v) F) ^ 2) • Hdiv :=
    Matrix.ext fun i j ↦ (X_pow_mul_divXPow 2 (H i j) fun r hr ↦
      if hr0 : r = 0 then hr0 ▸ (hc i j).1
      else if hr1 : r = 1 then hr1 ▸ (hc i j).2.1
      else absurd hr (by omega)).symm
  have hc2_rat : MvPolynomial.map (algebraMap F (RatFunc F)) c2inv =
      MvPolynomial.C ((2 : RatFunc F)⁻¹) := by simp [c2inv, map_inv₀, map_ofNat]
  let A₀ : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v)) :=
    !![affineConst (eps F)⁻¹ + (-((2 : RatFunc F)⁻¹ * eps F)) • affineVar x₁,
       (-((2 : RatFunc F)⁻¹ * (eps F)⁻¹)) • affineVar x₁;
       affineConst (eps F ^ 3), affineConst (eps F)]
  let A₁ : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v)) :=
    !![((2 : RatFunc F)⁻¹ * eps F ^ 2) • affineVar x₁ + (-(eps F ^ 2)) • affineVar x₂ +
         affineConst 1,
       (2 : RatFunc F)⁻¹ • affineVar x₁ + (-1 : RatFunc F) • affineVar x₂;
       affineConst (eps F ^ 2), affineConst 1]
  let A₂ : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v)) :=
    !![((2 : RatFunc F)⁻¹ * eps F ^ 2) • affineVar x₁ + affineConst 1,
       (-(2 : RatFunc F)⁻¹) • affineVar x₁;
       affineConst (-(eps F ^ 2)), affineConst 1]
  let A₃ : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v)) :=
    !![((2 : RatFunc F)⁻¹ * (eps F)⁻¹) • affineVar x₁ + (eps F)⁻¹ • affineVar x₂,
       affineConst (eps F);
       affineConst (eps F)⁻¹, affineConst 0]
  have hinv : (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) *
      MvPolynomial.C (eps F)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ he, map_one]
  have hm1 : (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) •
      LayeredABP.layerMatrix A₀ = M₁.map evalEpsHom :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j
      · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) *
            (MvPolynomial.C (eps F)⁻¹ +
              -(MvPolynomial.C (2 : RatFunc F)⁻¹ * MvPolynomial.C (eps F) * MvPolynomial.X x₁)) =
            1 - MvPolynomial.C (2 : RatFunc F)⁻¹ * MvPolynomial.X x₁ * MvPolynomial.C (eps F) ^ 2 by
          simpa [A₀, LayeredABP.layerMatrix_apply, M₁, u, hc2_rat, evalEpsHom_X, evalEpsHom_C]
            using this
        rw [mul_add, ← map_mul, mul_inv_cancel₀ he, map_one]; ring
      · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) *
            (MvPolynomial.C (2 : RatFunc F)⁻¹ * MvPolynomial.C (eps F)⁻¹ * MvPolynomial.X x₁) =
            MvPolynomial.C (2 : RatFunc F)⁻¹ * MvPolynomial.X x₁ by
          simpa [A₀, LayeredABP.layerMatrix_apply, M₁, u, hc2_rat, evalEpsHom_X, evalEpsHom_C]
            using this
        calc (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) *
              (MvPolynomial.C (2 : RatFunc F)⁻¹ * MvPolynomial.C (eps F)⁻¹ * MvPolynomial.X x₁)
            = MvPolynomial.C (2 : RatFunc F)⁻¹ *
                ((MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) *
                  MvPolynomial.C (eps F)⁻¹) * MvPolynomial.X x₁ := by ring
          _ = MvPolynomial.C (2 : RatFunc F)⁻¹ * MvPolynomial.X x₁ := by rw [hinv, mul_one]
      · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) *
            MvPolynomial.C (eps F) ^ 3 = MvPolynomial.C (eps F) ^ 4 by
          simpa [A₀, LayeredABP.layerMatrix_apply, M₁, u, hc2_rat, evalEpsHom_X, evalEpsHom_C]
            using this
        ring
      · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) *
            MvPolynomial.C (eps F) = MvPolynomial.C (eps F) ^ 2 by
          simpa [A₀, LayeredABP.layerMatrix_apply, M₁, u, hc2_rat, evalEpsHom_X, evalEpsHom_C]
            using this
        ring
  have hm2 : LayeredABP.layerMatrix A₁ = M₂.map evalEpsHom :=
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [A₁, LayeredABP.layerMatrix_apply, M₂, u, w, hc2_rat, evalEpsHom_X, evalEpsHom_C,
          map_pow]
      all_goals ring
  have hm3 : LayeredABP.layerMatrix A₂ = M₃.map evalEpsHom :=
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [A₂, LayeredABP.layerMatrix_apply, M₃, u, hc2_rat, evalEpsHom_X, evalEpsHom_C,
          map_pow]
      ring
  have hm4 : (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) •
      LayeredABP.layerMatrix A₃ = M₄.map evalEpsHom :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j
      · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) *
            (MvPolynomial.C (2 : RatFunc F)⁻¹ * MvPolynomial.C (eps F)⁻¹ * MvPolynomial.X x₁ +
              MvPolynomial.C (eps F)⁻¹ * MvPolynomial.X x₂) =
            MvPolynomial.C (2 : RatFunc F)⁻¹ * MvPolynomial.X x₁ + MvPolynomial.X x₂ by
          simpa [A₃, LayeredABP.layerMatrix_apply, M₄, u, w, hc2_rat, evalEpsHom_X, evalEpsHom_C]
            using this
        rw [mul_add]; simp only [← mul_assoc, ← map_mul]
        rw [mul_right_comm (eps F) _ (eps F)⁻¹, mul_inv_cancel₀ he, one_mul, map_one, one_mul]
      · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) *
            MvPolynomial.C (eps F) = MvPolynomial.C (eps F) ^ 2 by
          simpa [A₃, LayeredABP.layerMatrix_apply, M₄, u, w, hc2_rat, evalEpsHom_X, evalEpsHom_C]
            using this
        ring
      · suffices (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) *
            MvPolynomial.C (eps F)⁻¹ = 1 by
          simpa [A₃, LayeredABP.layerMatrix_apply, M₄, u, w, hc2_rat, evalEpsHom_X, evalEpsHom_C]
            using this
        rw [← map_mul, mul_inv_cancel₀ he, map_one]
      · simp [A₃, LayeredABP.layerMatrix_apply, M₄]
  have hscale :
      (MvPolynomial.C (eps F ^ 2) : MvPolynomial (Fin v) (RatFunc F)) •
          ((ex37Matrices (F := F) x₁ x₂).map LayeredABP.layerMatrix).prod =
        (MvPolynomial.C (eps F ^ 2) : MvPolynomial (Fin v) (RatFunc F)) • Hdiv.map evalEpsHom := by
    calc (MvPolynomial.C (eps F ^ 2) : MvPolynomial (Fin v) (RatFunc F)) •
          ((ex37Matrices (F := F) x₁ x₂).map LayeredABP.layerMatrix).prod
        = ((MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) •
              LayeredABP.layerMatrix A₀) *
            LayeredABP.layerMatrix A₁ * LayeredABP.layerMatrix A₂ *
            ((MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) •
              LayeredABP.layerMatrix A₃) := by
          symm
          calc ((MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) •
                  LayeredABP.layerMatrix A₀) *
                LayeredABP.layerMatrix A₁ * LayeredABP.layerMatrix A₂ *
                ((MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) •
                  LayeredABP.layerMatrix A₃)
              = (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) •
                  (LayeredABP.layerMatrix A₀ * LayeredABP.layerMatrix A₁ *
                    LayeredABP.layerMatrix A₂ *
                    ((MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) •
                      LayeredABP.layerMatrix A₃)) := by
                rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            _ = (MvPolynomial.C (eps F ^ 2) : MvPolynomial (Fin v) (RatFunc F)) •
                  ((ex37Matrices (F := F) x₁ x₂).map LayeredABP.layerMatrix).prod := by
                change (MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) •
                  (LayeredABP.layerMatrix A₀ * LayeredABP.layerMatrix A₁ *
                    LayeredABP.layerMatrix A₂ *
                    ((MvPolynomial.C (eps F) : MvPolynomial (Fin v) (RatFunc F)) •
                      LayeredABP.layerMatrix A₃)) =
                  (MvPolynomial.C (eps F ^ 2) : MvPolynomial (Fin v) (RatFunc F)) •
                    (LayeredABP.layerMatrix A₀ * (LayeredABP.layerMatrix A₁ *
                      (LayeredABP.layerMatrix A₂ * (LayeredABP.layerMatrix A₃ * 1))))
                rw [Matrix.mul_smul, smul_smul, ← map_mul, ← pow_two, Matrix.mul_one,
                  Matrix.mul_assoc, Matrix.mul_assoc]
      _ = H.map evalEpsHom := by rw [hm1, hm2, hm3, hm4]; simp only [H, matrix_map_mul]
      _ = MvPolynomial.C (eps F ^ 2) • Hdiv.map evalEpsHom := by
          conv_lhs => rw [hX2]
          exact Matrix.ext fun i j ↦ by simp [evalEpsHom_X]
  have hC_ne : MvPolynomial.C (eps F ^ 2) ≠ (0 : MvPolynomial (Fin v) (RatFunc F)) := by
    rw [ne_eq, MvPolynomial.C_eq_zero]; exact pow_ne_zero 2 he
  exact Matrix.ext fun i j ↦ mul_left_cancel₀ hC_ne (by
    simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hscale i) j)

/-- Chained matrix list from Example 3.7 approximating `∑ i : Fin 8, x_{2i} x_{2i+1}`. -/
noncomputable def ex37Chain {F : Type u} [Field F] :
    List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin 16))) :=
  let Q0 : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin 16)) :=
    !![affineConst 0, affineConst 1; affineConst 1, affineConst 0]
  ex37Matrices 0 1 ++ [Q0] ++ ex37Matrices 2 3 ++ [Q0] ++
  ex37Matrices 4 5 ++ [Q0] ++ ex37Matrices 6 7 ++ [Q0] ++
  ex37Matrices 8 9 ++ [Q0] ++ ex37Matrices 10 11 ++ [Q0] ++
  ex37Matrices 12 13 ++ [Q0] ++ ex37Matrices 14 15

/-- **Example 3.7 (16-variable sum)**: when `ringChar F ≠ 2`, the width-2 ABP `qMatListToABP
ex37Chain` computes an approximation of `x₀ x₁ + x₂ x₃ + ... + x₁₄ x₁₅` of error degree `64`. -/
theorem example_3_7_sum8 {F : Type u} [Field F] (hchar : ringChar F ≠ 2) :
    ApproxPoly
      (∑ i : Fin 8,
        MvPolynomial.X (⟨2 * i.val, by omega⟩ : Fin 16) *
        MvPolynomial.X (⟨2 * i.val + 1, by omega⟩ : Fin 16))
      64 (qMatListToABP (ex37Chain (F := F))).evalPoly := by
  have hpair : ∀ a b : Fin 16,
      QApprox (F := F) (MvPolynomial.X a * MvPolynomial.X b) 1 8
        (((ex37Matrices a b).map LayeredABP.layerMatrix).prod) :=
    fun a b ↦ example_3_7_pair hchar a b
  let Q0 : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin 16)) :=
    !![affineConst 0, affineConst 1; affineConst 1, affineConst 0]
  have hQ0 : LayeredABP.layerMatrix Q0 = QMat (0 : MvPolynomial (Fin 16) (RatFunc F)) :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Q0, LayeredABP.layerMatrix_apply]
  have hstep : ∀ {e₁ e₂ : ℕ} {f₁ f₂ : MvPolynomial (Fin 16) F}
      {L₁ L₂ : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin 16)))},
      QApprox f₁ 1 e₁ (L₁.map LayeredABP.layerMatrix).prod →
      QApprox f₂ 1 e₂ (L₂.map LayeredABP.layerMatrix).prod →
      QApprox (f₁ + f₂) 1 (e₁ + e₂) ((L₁ ++ [Q0] ++ L₂).map LayeredABP.layerMatrix).prod := by
    intro e₁ e₂ f₁ f₂ L₁ L₂ h1 h2
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, hQ0]
    exact lemma_3_2_addition h1 h2
  have hchain :
      QApprox (F := F) (∑ i : Fin 8,
          MvPolynomial.X (⟨2 * i.val, by omega⟩ : Fin 16) *
          MvPolynomial.X (⟨2 * i.val + 1, by omega⟩ : Fin 16))
        1 64 ((ex37Chain (F := F)).map LayeredABP.layerMatrix).prod := by
    have hsum_eq :
        (∑ i : Fin 8,
            MvPolynomial.X (⟨2 * i.val, by omega⟩ : Fin 16) *
            MvPolynomial.X (⟨2 * i.val + 1, by omega⟩ : Fin 16)) =
          (((((((MvPolynomial.X (0 : Fin 16) : MvPolynomial (Fin 16) F) * MvPolynomial.X 1 +
            MvPolynomial.X 2 * MvPolynomial.X 3) +
            MvPolynomial.X 4 * MvPolynomial.X 5) + MvPolynomial.X 6 * MvPolynomial.X 7) +
            MvPolynomial.X 8 * MvPolynomial.X 9) + MvPolynomial.X 10 * MvPolynomial.X 11) +
            MvPolynomial.X 12 * MvPolynomial.X 13) + MvPolynomial.X 14 * MvPolynomial.X 15 := by
      simp only [Fin.sum_univ_eight]; rfl
    rw [hsum_eq]
    exact hstep (hstep (hstep (hstep (hstep (hstep (hstep (hpair 0 1) (hpair 2 3)) (hpair 4 5))
      (hpair 6 7)) (hpair 8 9)) (hpair 10 11)) (hpair 12 13)) (hpair 14 15)
  rw [qMatListToABP_evalPoly]
  exact hchain.approxPoly_zero_zero

end Papers.lipics_ccc_2017_20
