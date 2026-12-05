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
public import Papers.lipics_ccc_2017_20.WidthTwoIndg
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Papers.lipics_ccc_2017_20.FormulaSimAndInterp
import PaperLib.RingTheory.MvPolynomial.GridInterpolation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width-2 ABP Label Separations (`VP₂^w ⊊ VP₂`)

This module proves Lemma 5.6, Theorem 5.7, Theorem 5.3, and Theorem 5.2 (`VPk 2 .w F ⊊ VPk 2 .g F`)
from Bringmann, Ikenmeyer, and Zuiddam (LIPIcs CCC 2017, doi:10.4230/LIPIcs.CCC.2017.20) under
standard Lean axioms, building on `WidthTwoIndg`.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits.Arithmetic MvPolynomial
open scoped Matrix

universe u

/-! ### 1. Algebraic Closure Roots, Singular 2×2 Factorization, and ABP Splitting -/

private lemma infinite_of_isAlgClosed (F : Type*) [Field F] [IsAlgClosed F] : Infinite F := by
  by_contra hnot; rw [not_infinite_iff_finite] at hnot; have : Fintype F := Fintype.ofFinite F
  let p : Polynomial F := 1 + ∏ a : F, (Polynomial.X - Polynomial.C a)
  have hdeg : (∏ a : F, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card F := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]; simp
  have hp_deg : p.natDegree = Fintype.card F := by
    dsimp only [p]; rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt, hdeg]
    rw [Polynomial.natDegree_one, hdeg]; exact Fintype.card_pos (α := F)
  have hp_ne : p.degree ≠ 0 := fun h0 ↦ by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    have := Fintype.card_pos (α := F); omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hp_ne
  have hev : p.eval α = 1 := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (by simp), add_zero]
  rw [Polynomial.IsRoot.def, hev] at hα; exact one_ne_zero hα

private lemma exists_eval_ne_zero_fin {F : Type*} [Field F] [Infinite F] {m : ℕ}
    {q : MvPolynomial (Fin m) F} (hq : q ≠ 0) :
    ∃ v : Fin m → F, MvPolynomial.eval v q ≠ 0 := by
  have hex : ∀ i : Fin m, ∃ S : Finset F, S.card = q.degreeOf i + 1 :=
    fun i ↦ Infinite.exists_subset_card_eq F (q.degreeOf i + 1)
  choose S hS using hex; by_contra hall; push Not at hall
  exact hq (PaperLib.MvPolynomial.eq_zero_of_degreeOf_lt_card_of_eval_eq_zero
    (S := S) (fun i ↦ by rw [hS i]; omega) (fun x _ ↦ hall x))

private lemma finSuccEquiv_rename_succ {F : Type*} [CommSemiring F] {m : ℕ}
    (c : MvPolynomial (Fin m) F) :
    MvPolynomial.finSuccEquiv F m (MvPolynomial.rename Fin.succ c) = Polynomial.C c := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes,
      Polynomial.algebraMap_apply, MvPolynomial.C_eq_algebraMap]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih => simp [map_mul, ih, MvPolynomial.finSuccEquiv_X_succ]

lemma exists_eval_eq_zero_of_not_nonzero_const {F σ : Type*} [Field F] [IsAlgClosed F]
    {p : MvPolynomial σ F} (hp : ¬ ∃ c : F, c ≠ 0 ∧ p = MvPolynomial.C c) :
    ∃ v : σ → F, MvPolynomial.eval v p = 0 := by
  classical
  have : Infinite F := infinite_of_isAlgClosed F
  by_cases hp0 : p = 0
  · exact ⟨0, by simp [hp0]⟩
  let S : Finset σ := p.support.biUnion Finsupp.support
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdeg0 : p.totalDegree = 0 := Nat.eq_zero_of_le_zero <| by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm ↦ ?_
      have hm0 : m.support = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        have : x ∈ S := Finset.mem_biUnion.mpr ⟨m, hm, hx⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      simp [Finsupp.sum, hm0]
    obtain ⟨c, rfl⟩ := eq_C_of_totalDegree_eq_zero hdeg0
    exact hp ⟨c, MvPolynomial.C_ne_zero.mp hp0, rfl⟩
  have hcard_pos : 0 < S.card := hS_ne.card_pos
  let m : ℕ := S.card - 1
  have hm_eq : S.card = m + 1 := by omega
  let e : Fin (m + 1) ≃ S := (S.equivFinOfCardEq hm_eq).symm
  let q : MvPolynomial (Fin (m + 1)) F :=
    MvPolynomial.aeval (fun x : σ ↦ if h : x ∈ S then MvPolynomial.X (e.symm ⟨x, h⟩) else 0) p
  have hren : MvPolynomial.rename (fun i : Fin (m + 1) ↦ (e i).1) q = p := by
    dsimp only [q]; conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, MvPolynomial.rename_C, Finsupp.prod, map_prod, map_prod]
    congr 1; refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨d, hd, hx⟩
    rw [map_pow, map_pow, MvPolynomial.aeval_X, dite_eq_left_of_eq_true (eq_true hxS),
      MvPolynomial.rename_X, Equiv.apply_symm_apply]
  let Q : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m q
  have hQ_pos : 0 < Q.natDegree := by
    by_contra h0
    have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hq_ren : q = MvPolynomial.rename Fin.succ (Q.coeff 0) :=
      (MvPolynomial.finSuccEquiv F m).injective (by rw [finSuccEquiv_rename_succ]; exact hQeq)
    obtain ⟨d₀, hd₀_supp, he0_mem⟩ := Finset.mem_biUnion.mp (e 0).2
    have hp_ren : p = MvPolynomial.rename (fun j : Fin m ↦ (e j.succ).1) (Q.coeff 0) := by
      rw [← hren, hq_ren, MvPolynomial.rename_rename]; rfl
    have hzero : p.coeff d₀ = 0 := by
      rw [hp_ren, MvPolynomial.coeff_rename_eq_zero]; intro d' hd'
      have hval : (d'.mapDomain (fun j : Fin m ↦ (e j.succ).1)) (e 0).1 = 0 := by
        rw [Finsupp.mapDomain, Finsupp.sum_apply]
        exact Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne fun h ↦
          Fin.succ_ne_zero j (e.injective (Subtype.ext h.symm))
      rw [hd'] at hval; exact absurd hval (Finsupp.mem_support_iff.mp he0_mem)
    exact (MvPolynomial.mem_support_iff.mp hd₀_supp) hzero
  have hQ_ne : Q ≠ 0 := fun h ↦ by rw [h] at hQ_pos; simp at hQ_pos
  obtain ⟨v', hv'⟩ := exists_eval_ne_zero_fin (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  let r : Polynomial F := Q.map (MvPolynomial.eval v')
  have hr_deg : r.natDegree = Q.natDegree := Polynomial.natDegree_map_eq_iff.mpr (Or.inl hv')
  have hr_ne : r.degree ≠ 0 := fun h0 ↦ by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root r hr_ne
  let w : Fin (m + 1) → F := Fin.cons α v'
  refine ⟨fun x ↦ if h : x ∈ S then w (e.symm ⟨x, h⟩) else 0, ?_⟩
  have hfun : (fun x ↦ if h : x ∈ S then w (e.symm ⟨x, h⟩) else 0) ∘
      (fun i : Fin (m + 1) ↦ (e i).1) = w := by funext i; simp [(e i).2]
  rw [← hren, MvPolynomial.eval_rename, hfun, MvPolynomial.eval_eq_eval_mv_eval']; exact hα

lemma affineForm_toMvPolynomial_eq {F σ : Type*} [CommSemiring F] (L : AffineForm F σ) :
    L.toMvPolynomial =
      MvPolynomial.C L.const + L.linear.sum fun x a ↦ MvPolynomial.C a * MvPolynomial.X x :=
  AffineForm.toMvPolynomial_mk L.const L.linear

lemma eq_vecMulVec_of_det_eq_zero {F : Type*} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F} (hdet : A.det = 0) :
    ∃ u v : Fin 2 → F, A = Matrix.vecMulVec u v := by
  have h : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by simpa [Matrix.det_fin_two] using hdet
  by_cases ha : A 0 0 ≠ 0
  · refine ⟨![1, A 1 0 / A 0 0], ![A 0 0, A 0 1], ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · simp
    · simp
    · change A 1 0 = (A 1 0 / A 0 0) * A 0 0; field_simp [ha]
    · change A 1 1 = (A 1 0 / A 0 0) * A 0 1; field_simp [ha]; linear_combination h
  · push Not at ha
    by_cases hb : A 0 1 ≠ 0
    · have hc : A 1 0 = 0 :=
        (mul_eq_zero.mp (by rwa [ha, zero_mul, zero_sub, neg_eq_zero] at h)).resolve_left hb
      refine ⟨![A 0 1, A 1 1], ![0, 1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc]
    · push Not at hb
      refine ⟨![0, 1], ![A 1 0, A 1 1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb]

private lemma matProd_cast_len {R : Type*} [Semiring R] {k a b : ℕ} (h : a = b)
    (M : Fin a → Matrix (Fin k) (Fin k) R) :
    LayeredABP.matProd M = LayeredABP.matProd (fun i : Fin b ↦ M (Fin.cast h.symm i)) := by
  subst h; rfl

private lemma matProd_split_at {R : Type*} [Semiring R] {k m : ℕ}
    (M : Fin m → Matrix (Fin k) (Fin k) R) (l : Fin m) :
    LayeredABP.matProd M =
      LayeredABP.matProd (fun i : Fin l.val ↦ M ⟨i.val, by omega⟩) * M l *
        LayeredABP.matProd (fun j : Fin (m - 1 - l.val) ↦ M ⟨l.val + 1 + j.val, by omega⟩) := by
  induction m with
  | zero => exact l.elim0
  | succ m ih =>
    cases l using Fin.cases with
    | zero =>
      rw [LayeredABP.matProd_succ]
      have h0 : LayeredABP.matProd (fun i : Fin (0 : Fin (m + 1)).val ↦ M ⟨i.val, by omega⟩) = 1 :=
        LayeredABP.matProd_zero _
      rw [h0, Matrix.one_mul]; congr 1
      rw [matProd_cast_len (by simp : m = m + 1 - 1 - (0 : Fin (m + 1)).val)]
      congr 1; funext j; congr 1; ext; rw [Fin.val_succ, Fin.val_cast]
      change j.val + 1 = 0 + 1 + j.val; omega
    | succ l =>
      have hleft : LayeredABP.matProd (fun i : Fin l.succ.val ↦ M ⟨i.val, by omega⟩) =
          M 0 * LayeredABP.matProd (fun i : Fin l.val ↦ M ⟨i.val + 1, by omega⟩) := by
        rw [matProd_cast_len (Fin.val_succ l), LayeredABP.matProd_succ]; rfl
      have hright : LayeredABP.matProd (fun j : Fin (m - 1 - l.val) ↦
          M (⟨l.val + 1 + j.val, by omega⟩ : Fin m).succ) =
          LayeredABP.matProd (fun j : Fin (m + 1 - 1 - l.succ.val) ↦
            M ⟨l.succ.val + 1 + j.val, by omega⟩) := by
        rw [matProd_cast_len (by simp; omega : m - 1 - l.val = m + 1 - 1 - l.succ.val)]
        congr 1; funext j; congr 1; ext; simp [Fin.val_cast]; omega
      calc LayeredABP.matProd M
          = M 0 * LayeredABP.matProd (fun i : Fin m ↦ M i.succ) := LayeredABP.matProd_succ M
        _ = M 0 * (LayeredABP.matProd (fun i : Fin l.val ↦ M ⟨i.val + 1, by omega⟩) *
              M l.succ * LayeredABP.matProd (fun j : Fin (m - 1 - l.val) ↦
                M (⟨l.val + 1 + j.val, by omega⟩ : Fin m).succ)) := by
              rw [ih (fun i ↦ M i.succ) l]; rfl
        _ = (M 0 * LayeredABP.matProd (fun i : Fin l.val ↦ M ⟨i.val + 1, by omega⟩)) *
              M l.succ * LayeredABP.matProd (fun j : Fin (m + 1 - 1 - l.succ.val) ↦
                M ⟨l.succ.val + 1 + j.val, by omega⟩) := by
              rw [hright]; simp only [Matrix.mul_assoc]
        _ = LayeredABP.matProd (fun i : Fin l.succ.val ↦ M ⟨i.val, by omega⟩) * M l.succ *
              LayeredABP.matProd (fun j : Fin (m + 1 - 1 - l.succ.val) ↦
                M ⟨l.succ.val + 1 + j.val, by omega⟩) := by rw [← hleft]

lemma evalPoly_eq_zero_of_layer_zero {F σ : Type*} [CommSemiring F] {k : ℕ}
    (B : LayeredABP F σ k) (l : Fin B.length)
    (hl : LayeredABP.layerMatrix (B.layers l) = 0) : B.evalPoly = 0 := by
  rw [LayeredABP.evalPoly_eq]
  have hmp : LayeredABP.matProd (fun r : Fin B.length ↦ LayeredABP.layerMatrix (B.layers r)) = 0 :=
    by rw [matProd_split_at (fun r : Fin B.length ↦ LayeredABP.layerMatrix (B.layers r)) l,
      hl, Matrix.mul_zero, Matrix.zero_mul]
  rw [hmp, Matrix.zero_mulVec, dotProduct_zero]

/-- Left sub-ABP obtained by cutting a width-2 ABP `B` before layer `l` with sink vector `u`. -/
@[expose] noncomputable def splitLeftABP {F σ : Type*} [Zero F]
    (B : LayeredABP F σ 2) (l : Fin B.length) (u : Fin 2 → F) : LayeredABP F σ 2 where
  length := l.val
  src := B.src
  layers := fun i ↦ B.layers ⟨i.val, by omega⟩
  snk := fun i ↦ affineConst (u i)

/-- Right sub-ABP obtained by cutting a width-2 ABP `B` after layer `l` with source vector `v`. -/
@[expose] noncomputable def splitRightABP {F σ : Type*} [Zero F]
    (B : LayeredABP F σ 2) (l : Fin B.length) (v : Fin 2 → F) : LayeredABP F σ 2 where
  length := B.length - 1 - l.val
  src := fun j ↦ affineConst (v j)
  layers := fun j ↦ B.layers ⟨l.val + 1 + j.val, by omega⟩
  snk := B.snk

@[simp] lemma splitRightABP_length {F σ : Type*} [Zero F]
    (B : LayeredABP F σ 2) (l : Fin B.length) (v : Fin 2 → F) :
    (splitRightABP B l v).length = B.length - 1 - l.val := rfl

@[simp] lemma splitRightABP_src {F σ : Type*} [Zero F]
    (B : LayeredABP F σ 2) (l : Fin B.length) (v : Fin 2 → F) (j : Fin 2) :
    (splitRightABP B l v).src j = affineConst (v j) := rfl

lemma splitRightABP_layers {F σ : Type*} [Zero F]
    (B : LayeredABP F σ 2) (l : Fin B.length) (v : Fin 2 → F)
    (j : Fin (B.length - 1 - l.val)) :
    (splitRightABP B l v).layers j = B.layers ⟨l.val + 1 + j.val, by omega⟩ := rfl

@[simp] lemma splitRightABP_snk {F σ : Type*} [Zero F]
    (B : LayeredABP F σ 2) (l : Fin B.length) (v : Fin 2 → F) :
    (splitRightABP B l v).snk = B.snk := rfl

lemma evalPoly_split_vecMulVec {F σ : Type*} [CommSemiring F]
    (B : LayeredABP F σ 2) (l : Fin B.length) (u v : Fin 2 → F)
    (hl : LayeredABP.layerMatrix (B.layers l) = (Matrix.vecMulVec u v).map MvPolynomial.C) :
    B.evalPoly = (splitLeftABP B l u).evalPoly * (splitRightABP B l v).evalPoly := by
  rw [LayeredABP.evalPoly_eq, matProd_split_at (fun i ↦ LayeredABP.layerMatrix (B.layers i)) l, hl]
  simp only [LayeredABP.evalPoly_eq, splitLeftABP, splitRightABP, toMvPolynomial_affineConst,
    ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  generalize (fun i ↦ (B.src i).toMvPolynomial) = s
  generalize (LayeredABP.matProd fun i : Fin l.val ↦
    LayeredABP.layerMatrix (B.layers ⟨i.val, by omega⟩)) = A
  generalize ((LayeredABP.matProd fun j : Fin (B.length - 1 - l.val) ↦
    LayeredABP.layerMatrix (B.layers ⟨l.val + 1 + j.val, by omega⟩)).mulVec
      fun j ↦ (B.snk j).toMvPolynomial) = w
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_two, map_mul]; ring

lemma evalPoly_eq_map_of_layers {F σ τ : Type*} [CommSemiring F]
    (φ : MvPolynomial σ F →ₐ[F] MvPolynomial τ F)
    (B₁ : LayeredABP F τ 2) (B₀ : LayeredABP F σ 2) (hlen : B₁.length = B₀.length)
    (hsrc : ∀ i, (B₁.src i).toMvPolynomial = φ (B₀.src i).toMvPolynomial)
    (hlay : ∀ (l : Fin B₁.length) i j,
      (B₁.layers l i j).toMvPolynomial = φ (B₀.layers (Fin.cast hlen l) i j).toMvPolynomial)
    (hsnk : ∀ j, (B₁.snk j).toMvPolynomial = φ (B₀.snk j).toMvPolynomial) :
    B₁.evalPoly = φ B₀.evalPoly := by
  rw [LayeredABP.evalPoly_eq_sum_paths, LayeredABP.evalPoly_eq_sum_paths, map_sum]
  let eP : (Fin (B₁.length + 1) → Fin 2) ≃ (Fin (B₀.length + 1) → Fin 2) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _)
  rw [← Equiv.sum_comp eP.symm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp0 : eP.symm p 0 = p 0 := rfl
  have hplast : eP.symm p (Fin.last B₁.length) = p (Fin.last B₀.length) := by
    dsimp only [eP]; ext; simp
  simp only [map_mul, map_prod, hp0, hplast, hsrc, hsnk]
  congr 1; congr 1
  refine Finset.prod_equiv (finCongr hlen) (fun _ ↦ by simp) fun i _ ↦ ?_
  have hi1 : eP.symm p i.castSucc = p (finCongr hlen i).castSucc := by dsimp only [eP]; congr 1
  have hi2 : eP.symm p i.succ = p (finCongr hlen i).succ := by dsimp only [eP]; congr 1
  rw [hi1, hi2, hlay]; rfl

lemma factor_or_linear_of_C_mul_indg {F σ : Type*} [Field F]
    {q : MvPolynomial σ F} (Cabp : LayeredABP F σ 2)
    (hCc : Cabp.HasConstBoundary) (hCi : ∀ r, IsIndg (Cabp.layers r))
    (c : F) (hpeq : q = MvPolynomial.C c * Cabp.evalPoly) :
    q.totalDegree ≤ 1 ∨
      ∃ g₁ g₂ : MvPolynomial σ F,
        0 < g₁.totalDegree ∧ 0 < g₂.totalDegree ∧ topHomogeneousPart q = g₁ * g₂ := by
  obtain ⟨L, hL⟩ := theorem_5_5 Cabp hCc hCi
  rw [hpeq]; refine factor_or_linear_of_prod_affine (L := affineConst c :: L) ?_
  rw [topHomogeneousPart_C_mul, hL, List.map_cons, List.prod_cons, toMvPolynomial_affineConst]

lemma factor_or_linear_of_mul_deg {F σ : Type*} [CommRing F] [IsDomain F]
    {q p₁ p₂ : MvPolynomial σ F} (hq : q = p₁ * p₂)
    (hdeg : (p₁.totalDegree = 0 ∧ p₂.totalDegree = 0) ∨
      (0 < p₁.totalDegree ∧ 0 < p₂.totalDegree)) :
    q.totalDegree ≤ 1 ∨
      ∃ g₁ g₂ : MvPolynomial σ F,
        0 < g₁.totalDegree ∧ 0 < g₂.totalDegree ∧ topHomogeneousPart q = g₁ * g₂ := by
  rw [hq]; rcases hdeg with ⟨hL0, hR0⟩ | ⟨hLpos, hRpos⟩
  · exact Or.inl ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
  · exact Or.inr ⟨topHomogeneousPart p₁, topHomogeneousPart p₂,
      by rwa [totalDegree_topHomogeneousPart], by rwa [totalDegree_topHomogeneousPart],
      topHomogeneousPart_mul _ _⟩

lemma four_case_trichotomy {L : ℕ} {Bad : Finset (Fin L)} (hBad : Bad.Nonempty)
    {α : Fin L → Type*} (P : ∀ l, α l → Prop) (dL dR : ∀ l, α l → ℕ)
    (hP : ∀ l ∈ Bad, ∃ a, P l a) :
    (∃ l ∈ Bad, ∃ a, P l a ∧ ((dL l a = 0 ∧ dR l a = 0) ∨ (0 < dL l a ∧ 0 < dR l a))) ∨
    (∃ a, P (Bad.min' hBad) a ∧ 0 < dL _ a ∧ dR _ a = 0) ∨
    (∃ a, P (Bad.max' hBad) a ∧ dL _ a = 0 ∧ 0 < dR _ a) ∨
    (∃ lStar ∈ Bad, (∃ a, P lStar a ∧ dL lStar a = 0 ∧ 0 < dR lStar a) ∧
      ∀ k ∈ Bad, lStar < k → ∀ a, P k a → dR k a = 0) := by
  classical
  by_cases h1 : ∃ l ∈ Bad, ∃ a, P l a ∧ ((dL l a = 0 ∧ dR l a = 0) ∨ (0 < dL l a ∧ 0 < dR l a))
  · exact Or.inl h1
  by_cases h2 : ∃ a, P (Bad.min' hBad) a ∧ 0 < dL _ a ∧ dR _ a = 0
  · exact Or.inr (Or.inl h2)
  by_cases h3 : ∃ a, P (Bad.max' hBad) a ∧ dL _ a = 0 ∧ 0 < dR _ a
  · exact Or.inr (Or.inr (Or.inl h3))
  right; right; right
  let RDom (l : Fin L) : Prop := ∃ a, P l a ∧ dL l a = 0 ∧ 0 < dR l a
  have hR_min : RDom (Bad.min' hBad) := by
    have hmem := Finset.min'_mem Bad hBad; obtain ⟨a, ha⟩ := hP _ hmem
    by_cases hL0 : dL _ a = 0 <;> by_cases hR0 : dR _ a = 0
    · exact absurd ⟨_, hmem, a, ha, Or.inl ⟨hL0, hR0⟩⟩ h1
    · exact ⟨a, ha, hL0, Nat.pos_of_ne_zero hR0⟩
    · exact absurd ⟨a, ha, Nat.pos_of_ne_zero hL0, hR0⟩ h2
    · exact absurd ⟨_, hmem, a, ha, Or.inr ⟨Nat.pos_of_ne_zero hL0, Nat.pos_of_ne_zero hR0⟩⟩ h1
  let RSet := Bad.filter RDom
  have hRSet : RSet.Nonempty := ⟨Bad.min' hBad, Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, hR_min⟩⟩
  let lStar := RSet.max' hRSet
  have hlStar := Finset.mem_filter.mp (Finset.max'_mem RSet hRSet)
  refine ⟨lStar, hlStar.1, hlStar.2, fun k hk hgt a ha ↦ ?_⟩
  by_contra hRpos; by_cases hL0 : dL k a = 0
  · exact not_le_of_gt hgt (Finset.le_max' RSet k
      (Finset.mem_filter.mpr ⟨hk, ⟨a, ha, hL0, Nat.pos_of_ne_zero hRpos⟩⟩))
  · exact h1 ⟨k, hk, a, ha, Or.inr ⟨Nat.pos_of_ne_zero hL0, Nat.pos_of_ne_zero hRpos⟩⟩

private noncomputable def mapAffineForm {F K σ : Type*} [CommSemiring F] [CommSemiring K]
    (φ : F →+* K) (L : AffineForm F σ) : AffineForm K σ :=
  ⟨φ L.const, L.linear.mapRange φ (map_zero φ)⟩

private lemma toMvPolynomial_mapAffineForm {F K σ : Type*} [CommSemiring F] [CommSemiring K]
    (φ : F →+* K) (L : AffineForm F σ) :
    (mapAffineForm φ L).toMvPolynomial = MvPolynomial.map φ L.toMvPolynomial := by
  rw [mapAffineForm, AffineForm.toMvPolynomial_mk, affineForm_toMvPolynomial_eq L, map_add,
    MvPolynomial.map_C]
  congr 1; rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp), Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by simp

/-- Base-change of a layered ABP along a ring homomorphism `φ : F →+* K`. -/
noncomputable def mapLayeredABP {F K σ : Type*} [CommSemiring F] [CommSemiring K]
    {k : ℕ} (φ : F →+* K) (B : LayeredABP F σ k) : LayeredABP K σ k where
  length := B.length
  src := fun i ↦ mapAffineForm φ (B.src i)
  layers := fun l i j ↦ mapAffineForm φ (B.layers l i j)
  snk := fun j ↦ mapAffineForm φ (B.snk j)

lemma evalPoly_mapLayeredABP {F K σ : Type*} [CommSemiring F] [CommSemiring K]
    {k : ℕ} (φ : F →+* K) (B : LayeredABP F σ k) :
    (mapLayeredABP φ B).evalPoly = MvPolynomial.map φ B.evalPoly := by
  rw [LayeredABP.evalPoly_eq_sum_paths, LayeredABP.evalPoly_eq_sum_paths, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [mapLayeredABP, toMvPolynomial_mapAffineForm, map_mul, map_prod]; rfl

private lemma hasLabelType_w_mapLayeredABP {F K σ : Type*} [CommSemiring F] [CommSemiring K]
    {k : ℕ} (φ : F →+* K) {B : LayeredABP F σ k} (hB : B.HasLabelType .w) :
    (mapLayeredABP φ B).HasLabelType .w := by
  have hcard : ∀ L : AffineForm F σ, SatisfiesLabel .w L → SatisfiesLabel .w (mapAffineForm φ L) :=
    fun L hL ↦ (Finset.card_le_card
      (Finsupp.support_mapRange (f := φ) (hf := map_zero φ) (g := L.linear))).trans hL
  exact ⟨fun i ↦ hcard _ (hB.1 i), fun l i j ↦ hcard _ (hB.2.1 l i j), fun j ↦ hcard _ (hB.2.2 j)⟩

private noncomputable def partialEvalABP {F σ : Type*} [CommSemiring F] {k : ℕ}
    (a : σ → Option F) (B : LayeredABP F σ k) : LayeredABP F σ k where
  length := B.length
  src := fun i ↦ (B.src i).partialEval a
  layers := fun l ↦ (B.layers l).map (AffineForm.partialEval a)
  snk := fun j ↦ (B.snk j).partialEval a

private lemma evalPoly_partialEvalABP {F σ : Type*} [CommSemiring F] {k : ℕ}
    (a : σ → Option F) (B : LayeredABP F σ k) :
    (partialEvalABP a B).evalPoly = partialEval a B.evalPoly := by
  rw [LayeredABP.evalPoly_eq_sum_paths, LayeredABP.evalPoly_eq_sum_paths, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [partialEvalABP, Matrix.map_apply, toMvPolynomial_partialEval_eq, map_mul, map_prod]
  rfl

private lemma partialEval_isIndg {F σ : Type*} [CommRing F]
    (a : σ → Option F) {M : Matrix (Fin 2) (Fin 2) (AffineForm F σ)} (hM : IsIndg M) :
    IsIndg (M.map (AffineForm.partialEval a)) := by
  obtain ⟨c, hc, hdet⟩ := isIndg_iff.mp hM
  refine isIndg_iff.mpr ⟨c, hc, ?_⟩
  have hmap : LayeredABP.layerMatrix (M.map (AffineForm.partialEval a)) =
      (partialEval a).toRingHom.mapMatrix (LayeredABP.layerMatrix M) :=
    Matrix.ext fun i j ↦ toMvPolynomial_partialEval_eq a (M i j)
  rw [hmap, ← RingHom.map_det, hdet]; exact partialEval_C a c

private lemma hasConstBoundary_partialEvalABP {F σ : Type*} [CommRing F] {k : ℕ}
    (a : σ → Option F) {B : LayeredABP F σ k} (hconst : B.HasConstBoundary) :
    (partialEvalABP a B).HasConstBoundary := by
  classical
  have hlin : ∀ L : AffineForm F σ, L.linear = 0 → (L.partialEval a).linear = 0 := fun L hL ↦ by
    have hpoly : (L.partialEval a).toMvPolynomial = MvPolynomial.C L.const := by
      rw [toMvPolynomial_partialEval_eq, affineForm_toMvPolynomial_eq, hL]; simp
    ext x
    have hc := congrArg (fun p : MvPolynomial σ F ↦ p.coeff (Finsupp.single x 1)) hpoly
    rw [affineForm_toMvPolynomial_eq] at hc
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_linearPart_single] at hc
    have hne : (0 : σ →₀ ℕ) ≠ Finsupp.single x 1 := fun h ↦ by
      have := congrArg (fun f : σ →₀ ℕ ↦ f x) h; simp at this
    simp only [MvPolynomial.coeff_C, hne, ↓reduceIte, zero_add] at hc; exact hc
  exact ⟨fun i ↦ hlin _ (hconst.1 i), fun j ↦ hlin _ (hconst.2 j)⟩

/-! ### 2. Lemma 5.6 and Theorem 5.7 (Weak Width-2 ABPs) -/

/-- **Lemma 5.6** ([2]): if a width-2 `w`-ABP `B` has an inner layer `B.layers l` whose four
entries contain four distinct variables in their linear supports, then there exists a partial
assignment fixing at most `4` variables that annihilates `B.evalPoly`. -/
theorem lemma_5_6 {F σ : Type*} [Field F] (B : LayeredABP F σ 2)
    (hw : B.HasLabelType .w)
    (h4 : ∃ (l : Fin B.length) (x : Fin 2 × Fin 2 → σ),
      Function.Injective x ∧ ∀ p : Fin 2 × Fin 2, x p ∈ (B.layers l p.1 p.2).linear.support) :
    ∃ (a : σ → Option F) (S : Finset σ),
      S.card ≤ 4 ∧ (∀ y ∉ S, a y = none) ∧ partialEval a B.evalPoly = 0 := by
  classical
  obtain ⟨l, x, hx_inj, hx_mem⟩ := h4
  let S : Finset σ := Finset.univ.image x
  have hS_card : S.card ≤ 4 :=
    Finset.card_image_le.trans (by decide : (Finset.univ : Finset (Fin 2 × Fin 2)).card ≤ 4)
  let a : σ → Option F := fun y ↦
    if h : ∃ p : Fin 2 × Fin 2, x p = y then
      let p := h.choose
      some (-(B.layers l p.1 p.2).const / (B.layers l p.1 p.2).linear (x p))
    else none
  refine ⟨a, S, hS_card, ?_, ?_⟩
  · intro y hy; exact dite_eq_right_iff.mpr fun ⟨p, hp⟩ ↦
      absurd (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩) hy
  · rw [← evalPoly_partialEvalABP]
    refine evalPoly_eq_zero_of_layer_zero (partialEvalABP a B) l (Matrix.ext fun i j ↦ ?_)
    rw [LayeredABP.layerMatrix_apply, Matrix.zero_apply]
    change ((B.layers l i j).partialEval a).toMvPolynomial = 0
    let L := B.layers l i j
    have hmem : x (i, j) ∈ L.linear.support := hx_mem (i, j)
    have hsupp_eq : L.linear.support = {x (i, j)} := by
      ext z; simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ Finset.card_le_one.mp (hw.2.1 l i j) z hz (x (i, j)) hmem, fun hz ↦ hz ▸ hmem⟩
    have hax : a (x (i, j)) = some (-L.const / L.linear (x (i, j))) := by
      have hex : ∃ p : Fin 2 × Fin 2, x p = x (i, j) := ⟨(i, j), rfl⟩
      have hch : hex.choose = (i, j) := hx_inj hex.choose_spec
      simp only [a, hex, ↓reduceDIte, hch]; rfl
    rw [toMvPolynomial_partialEval_eq, affineForm_toMvPolynomial_eq, map_add, partialEval_C,
      Finsupp.sum, hsupp_eq, Finset.sum_singleton, map_mul, partialEval_C, partialEval_X, hax,
      ← map_mul, ← map_add, mul_div_cancel₀ _ (Finsupp.mem_support_iff.mp hmem),
      add_neg_cancel, map_zero]

private noncomputable def layerVars {F σ : Type*} [Zero F] [DecidableEq σ]
    (M : Matrix (Fin 2) (Fin 2) (AffineForm F σ)) : Finset σ :=
  Finset.univ.biUnion fun p : Fin 2 × Fin 2 ↦ (M p.1 p.2).linear.support

private lemma card_layerVars_le_three_or_four_vars {F σ : Type*} [Zero F] [DecidableEq σ]
    {M : Matrix (Fin 2) (Fin 2) (AffineForm F σ)}
    (hw : ∀ i j, (M i j).linear.support.card ≤ 1) :
    (layerVars M).card ≤ 3 ∨
      ∃ x : Fin 2 × Fin 2 → σ,
        Function.Injective x ∧ ∀ p : Fin 2 × Fin 2, x p ∈ (M p.1 p.2).linear.support := by
  have hle4 : (layerVars M).card ≤ 4 :=
    Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun (p : Fin 2 × Fin 2) _ ↦ hw p.1 p.2).trans (by decide))
  by_cases h3 : (layerVars M).card ≤ 3
  · exact Or.inl h3
  right; have hcard4 : (layerVars M).card = 4 := by omega
  have hne : ∀ p : Fin 2 × Fin 2, (M p.1 p.2).linear.support.Nonempty := fun p ↦ by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hlt : (layerVars M).card ≤ 3 := by
      calc (layerVars M).card ≤ ∑ q : Fin 2 × Fin 2, (M q.1 q.2).linear.support.card :=
            Finset.card_biUnion_le
        _ = (M p.1 p.2).linear.support.card +
              ∑ q ∈ Finset.univ.erase p, (M q.1 q.2).linear.support.card :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
        _ ≤ 0 + ∑ _q ∈ Finset.univ.erase p, 1 := by
            rw [hemp, Finset.card_empty]
            exact Nat.add_le_add_left (Finset.sum_le_sum fun q _ ↦ hw q.1 q.2) 0
        _ = 3 := by simp
    omega
  let x : Fin 2 × Fin 2 → σ := fun p ↦ (hne p).choose
  have hx_mem : ∀ p, x p ∈ (M p.1 p.2).linear.support := fun p ↦ (hne p).choose_spec
  have hsub : layerVars M ⊆ Finset.univ.image x := fun z hz ↦ by
    obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_image.mpr
      ⟨p, Finset.mem_univ p, (Finset.card_le_one.mp (hw p.1 p.2) z hzp (x p) (hx_mem p)).symm⟩
  have himg_card : (Finset.univ.image x).card = (Finset.univ : Finset (Fin 2 × Fin 2)).card :=
    le_antisymm Finset.card_image_le
      ((by decide : (Finset.univ : Finset (Fin 2 × Fin 2)).card = 4) ▸
        hcard4 ▸ Finset.card_le_card hsub)
  exact ⟨x, fun p q h ↦
    Finset.injOn_of_card_image_eq himg_card (Finset.mem_univ p) (Finset.mem_univ q) h, hx_mem⟩

private lemma partialEval_matrix_eq_const_of_supp {F σ : Type*} [Field F] [IsAlgClosed F]
    [DecidableEq σ] {M : Matrix (Fin 2) (Fin 2) (AffineForm F σ)} (hnot : ¬ IsIndg M) :
    ∃ (a : σ → Option F) (u v : Fin 2 → F),
      (∀ x, (a x).isSome ↔ x ∈ layerVars M) ∧
      LayeredABP.layerMatrix (M.map (AffineForm.partialEval a)) =
        (Matrix.vecMulVec u v).map MvPolynomial.C := by
  obtain ⟨x₀, hx₀⟩ := exists_eval_eq_zero_of_not_nonzero_const (fun h ↦ hnot (isIndg_iff.mpr h))
  let a : σ → Option F := fun y ↦ if y ∈ layerVars M then some (x₀ y) else none
  let A : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ (M i j).eval x₀
  have hmat : LayeredABP.layerMatrix (M.map (AffineForm.partialEval a)) = A.map MvPolynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [LayeredABP.layerMatrix_apply, Matrix.map_apply, A, Matrix.of_apply,
      toMvPolynomial_partialEval_eq, ← AffineForm.eval_toMvPolynomial]
    rw [affineForm_toMvPolynomial_eq, map_add, partialEval_C, map_add, MvPolynomial.eval_C,
      Finsupp.sum, map_sum, map_sum, map_add, map_sum]
    congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyM : y ∈ layerVars M := Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ (i, j), hy⟩
    simp only [a, hyM, ↓reduceIte, map_mul, partialEval_C, partialEval_X, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
  have hAdet : A.det = 0 := by
    have hmap : (MvPolynomial.eval x₀).mapMatrix (LayeredABP.layerMatrix M) = A :=
      Matrix.ext fun i j ↦ by simp [LayeredABP.layerMatrix_apply, A]
    rw [← hmap, ← RingHom.map_det]; exact hx₀
  obtain ⟨u, v, hAuv⟩ := eq_vecMulVec_of_det_eq_zero hAdet
  exact ⟨a, u, v, fun y ↦ by dsimp only [a]; split_ifs with h <;> simp [h],
    hmat.trans (by rw [hAuv])⟩

private lemma partialEval_comp_of_agree {F σ : Type*} [CommSemiring F]
    {a b : σ → Option F} (hab : ∀ x c, a x = some c → b x = some c) :
    ∃ r : σ → Option F, ∀ p : MvPolynomial σ F,
      partialEval b p = partialEval r (partialEval a p) := by
  let r : σ → Option F := fun x ↦ match a x with | none => b x | some _ => none
  refine ⟨r, fun p ↦ ?_⟩
  change (partialEval b : MvPolynomial σ F →ₐ[F] MvPolynomial σ F) p =
    ((partialEval r).comp (partialEval a)) p
  congr 1; refine MvPolynomial.algHom_ext fun x ↦ ?_; simp only [AlgHom.comp_apply, partialEval_X]
  cases ha : a x with | none => simp [r, ha] | some c => simp [hab x c ha]

private lemma partialEval_affine_congr {F σ : Type*} [CommSemiring F]
    {a b : σ → Option F} {L : AffineForm F σ} (h : ∀ x ∈ L.linear.support, a x = b x) :
    (L.partialEval a).toMvPolynomial = (L.partialEval b).toMvPolynomial := by
  rw [toMvPolynomial_partialEval_eq, toMvPolynomial_partialEval_eq,
    affineForm_toMvPolynomial_eq, map_add, map_add, partialEval_C, partialEval_C,
    Finsupp.sum, map_sum, map_sum]
  congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [map_mul, map_mul, partialEval_C, partialEval_C, partialEval_X, partialEval_X, h x hx]

private lemma layerVars_partialEval_subset {F σ : Type*} [CommRing F] [DecidableEq σ]
    (a : σ → Option F) (M : Matrix (Fin 2) (Fin 2) (AffineForm F σ)) :
    layerVars (M.map (AffineForm.partialEval a)) ⊆ layerVars M := by
  intro x hx; obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, ?_⟩; by_contra hnot
  have hne0 : (0 : σ →₀ ℕ) ≠ Finsupp.single x 1 := fun h ↦ by
    have := congrArg (fun f : σ →₀ ℕ ↦ f x) h; simp at this
  have hcoeff0 : ((M p.1 p.2).partialEval a).toMvPolynomial.coeff (Finsupp.single x 1) = 0 := by
    rw [toMvPolynomial_partialEval_eq, affineForm_toMvPolynomial_eq, map_add, partialEval_C,
      Finsupp.sum, map_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), zero_add, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyx : y ≠ x := fun h ↦ hnot (h ▸ hy)
    rw [map_mul, partialEval_C, partialEval_X, MvPolynomial.coeff_C_mul]
    cases a y with
    | none =>
      rw [MvPolynomial.coeff_X]
      have hne : Finsupp.single y 1 ≠ Finsupp.single x 1 := fun h ↦ by
        have := congrArg (fun f : σ →₀ ℕ ↦ f y) h; simp [Finsupp.single_eq_of_ne hyx] at this
      simp [hne]
    | some c => rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), mul_zero]
  have hcoeff1 : ((M p.1 p.2).partialEval a).toMvPolynomial.coeff (Finsupp.single x 1) =
      ((M p.1 p.2).partialEval a).linear x := by
    rw [affineForm_toMvPolynomial_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), zero_add,
      coeff_linearPart_single]
  exact Finsupp.mem_support_iff.mp hxp (hcoeff1 ▸ hcoeff0)

private lemma theorem_5_7_case4 {F σ : Type*} [Field F] [IsAlgClosed F] [DecidableEq σ]
    (B' : LayeredABP F σ 2) (hconst : B'.HasConstBoundary)
    (hle3 : ∀ l : Fin B'.length, (layerVars (B'.layers l)).card ≤ 3)
    (lStar : Fin B'.length) (a₁ : σ → Option F) (u₁ v₁ : Fin 2 → F)
    (ha₁_dom : ∀ x, (a₁ x).isSome ↔ x ∈ layerVars (B'.layers lStar))
    (ha₁_mat : LayeredABP.layerMatrix ((partialEvalABP a₁ B').layers lStar) =
      (Matrix.vecMulVec u₁ v₁).map MvPolynomial.C)
    (hL₁0 : (splitLeftABP (partialEvalABP a₁ B') lStar u₁).evalPoly.totalDegree = 0)
    (hk_all : ∀ k : Fin B'.length, ¬ IsIndg (B'.layers k) → lStar < k →
      ∀ (a : σ → Option F) (u v : Fin 2 → F),
        (∀ x, (a x).isSome ↔ x ∈ layerVars (B'.layers k)) →
        LayeredABP.layerMatrix ((partialEvalABP a B').layers k) =
          (Matrix.vecMulVec u v).map MvPolynomial.C →
        (splitRightABP (partialEvalABP a B') k v).evalPoly.totalDegree = 0) :
    ∃ (a : σ → Option F) (S : Finset σ),
      S.card ≤ 6 ∧ (∀ x ∉ S, a x = none) ∧
      let q := partialEval a B'.evalPoly
      q.totalDegree ≤ 1 ∨
        ∃ g₁ g₂ : MvPolynomial σ F,
          0 < g₁.totalDegree ∧ 0 < g₂.totalDegree ∧ topHomogeneousPart q = g₁ * g₂ := by
  classical
  have ha₁_none : ∀ x ∉ layerVars (B'.layers lStar), a₁ x = none := fun x hx ↦ by
    cases h : a₁ x with | none => rfl | some _ => exact absurd ((ha₁_dom x).mp (by simp [h])) hx
  have hsp₁_eq : partialEval a₁ B'.evalPoly =
      (splitLeftABP (partialEvalABP a₁ B') lStar u₁).evalPoly *
        (splitRightABP (partialEvalABP a₁ B') lStar v₁).evalPoly := by
    rw [← evalPoly_partialEvalABP]
    exact evalPoly_split_vecMulVec (partialEvalABP a₁ B') lStar u₁ v₁ ha₁_mat
  obtain ⟨c₁, hc₁⟩ := eq_C_of_totalDegree_eq_zero hL₁0
  let B_R := splitRightABP (partialEvalABP a₁ B') lStar v₁
  have hBR_const : B_R.HasConstBoundary :=
    ⟨fun _ ↦ rfl, (hasConstBoundary_partialEvalABP a₁ hconst).2⟩
  let BadR : Finset (Fin B_R.length) := Finset.univ.filter fun j ↦ ¬ IsIndg (B_R.layers j)
  by_cases hBadR : BadR = ∅
  · have hindgR : ∀ j, IsIndg (B_R.layers j) := fun j ↦ by
      by_contra hnot
      exact Finset.notMem_empty j (hBadR ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
    exact ⟨a₁, layerVars (B'.layers lStar), (hle3 lStar).trans (by decide), ha₁_none,
      factor_or_linear_of_C_mul_indg B_R hBR_const hindgR c₁ (by rw [hsp₁_eq, hc₁])⟩
  have hBadR_ne : BadR.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBadR
  let j₀ : Fin B_R.length := BadR.min' hBadR_ne
  have hj₀_lt : j₀.val < B'.length - 1 - lStar.val := j₀.isLt
  have hj₀_not : ¬ IsIndg (B_R.layers j₀) :=
    (Finset.mem_filter.mp (Finset.min'_mem BadR hBadR_ne)).2
  let k : Fin B'.length := ⟨lStar.val + 1 + j₀.val, by omega⟩
  have hk_gt : lStar < k := by change lStar.val < lStar.val + 1 + j₀.val; omega
  have hk_bad : ¬ IsIndg (B'.layers k) := fun hind ↦ hj₀_not (partialEval_isIndg a₁ hind)
  obtain ⟨a₂, u₂, v₂, ha₂_dom, ha₂_mat⟩ := partialEval_matrix_eq_const_of_supp hj₀_not
  let a₁₂ : σ → Option F := fun x ↦ match a₁ x with | some c => some c | none => a₂ x
  have hsub_BR : layerVars (B_R.layers j₀) ⊆ layerVars (B'.layers k) :=
    layerVars_partialEval_subset a₁ (B'.layers k)
  have ha₁₂_none : ∀ x ∉ layerVars (B'.layers lStar) ∪ layerVars (B'.layers k), a₁₂ x = none := by
    intro x hx; rw [Finset.mem_union, not_or] at hx
    have h2 : a₂ x = none := by
      cases h : a₂ x with
      | none => rfl | some _ => exact absurd (hsub_BR ((ha₂_dom x).mp (by simp [h]))) hx.2
    simp [a₁₂, ha₁_none x hx.1, h2]
  have ha₁₂_comp : ∀ p : MvPolynomial σ F, partialEval a₁₂ p = partialEval a₂ (partialEval a₁ p) :=
    fun p ↦ by
      change (partialEval a₁₂ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F) p =
        ((partialEval a₂).comp (partialEval a₁)) p
      congr 1; refine MvPolynomial.algHom_ext fun x ↦ ?_
      simp only [AlgHom.comp_apply, partialEval_X]; cases h1 : a₁ x <;> simp [a₁₂, h1]
  let a_k : σ → Option F := fun x ↦
    if x ∈ layerVars (B'.layers k) then some ((a₁₂ x).getD 0) else none
  let a₁₂' : σ → Option F := fun x ↦ match a₁₂ x with
    | some c => some c | none => if x ∈ layerVars (B'.layers k) then some 0 else none
  have ha₁₂'_none : ∀ x ∉ layerVars (B'.layers lStar) ∪ layerVars (B'.layers k), a₁₂' x = none :=
    fun x hx ↦ by
      have hk_not : x ∉ layerVars (B'.layers k) := fun hk ↦ hx (Finset.mem_union_right _ hk)
      simp [a₁₂', ha₁₂_none x hx, hk_not]
  have ha₁₂'_ext_ak : ∀ x c, a_k x = some c → a₁₂' x = some c := fun x c h ↦ by
    dsimp only [a_k] at h; split_ifs at h with hxk
    simp only [Option.some.injEq] at h
    cases h12 : a₁₂ x <;> simp [h12] at h <;> simp [a₁₂', h12, hxk, h]
  obtain ⟨r_extra, hr_extra⟩ := partialEval_comp_of_agree (a := a₁₂) (b := a₁₂')
    (fun x c h ↦ by simp [a₁₂', h])
  obtain ⟨r_from_k, hr_from_k⟩ := partialEval_comp_of_agree ha₁₂'_ext_ak
  have hak_mat : LayeredABP.layerMatrix ((partialEvalABP a_k B').layers k) =
      (Matrix.vecMulVec u₂ v₂).map MvPolynomial.C := by
    refine Matrix.ext fun r c ↦ ?_
    rw [LayeredABP.layerMatrix_apply]
    change (AffineForm.partialEval a_k (B'.layers k r c)).toMvPolynomial = _
    rw [partialEval_affine_congr (b := a₁₂') fun x hx ↦ by
      have hxk : x ∈ layerVars (B'.layers k) :=
        Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ (r, c), hx⟩
      have hval : a_k x = some ((a₁₂ x).getD 0) := by simp [a_k, hxk]
      rw [hval, ha₁₂'_ext_ak x _ hval]]
    rw [toMvPolynomial_partialEval_eq, hr_extra, ha₁₂_comp]
    have h2 : partialEval a₂ (partialEval a₁ (B'.layers k r c).toMvPolynomial) =
        LayeredABP.layerMatrix ((B_R.layers j₀).map (AffineForm.partialEval a₂)) r c := by
      rw [LayeredABP.layerMatrix_apply, Matrix.map_apply]
      change partialEval a₂ (partialEval a₁ (B'.layers k r c).toMvPolynomial) =
        (AffineForm.partialEval a₂ (AffineForm.partialEval a₁ (B'.layers k r c))).toMvPolynomial
      rw [toMvPolynomial_partialEval_eq, toMvPolynomial_partialEval_eq]
    rw [h2, ha₂_mat, Matrix.map_apply, partialEval_C]
  have hrR0 : (splitRightABP (partialEvalABP a_k B') k v₂).evalPoly.totalDegree = 0 :=
    hk_all k hk_bad hk_gt a_k u₂ v₂
      (fun x ↦ by dsimp only [a_k]; split_ifs with h <;> simp [h]) hak_mat
  obtain ⟨c₂, hc₂⟩ := eq_C_of_totalDegree_eq_zero
    (Nat.eq_zero_of_le_zero ((totalDegree_partialEval_le r_from_k _).trans hrR0.le))
  let B_R' := partialEvalABP r_extra (partialEvalABP a₂ B_R)
  let B_mid := splitLeftABP B_R' j₀ u₂
  have hBR'_j₀ : LayeredABP.layerMatrix (B_R'.layers j₀) =
      (Matrix.vecMulVec u₂ v₂).map MvPolynomial.C := by
    refine Matrix.ext fun r c ↦ ?_
    rw [LayeredABP.layerMatrix_apply]
    change (AffineForm.partialEval r_extra (AffineForm.partialEval a₂
      (B_R.layers j₀ r c))).toMvPolynomial = _
    rw [toMvPolynomial_partialEval_eq]
    have h2 : (AffineForm.partialEval a₂ (B_R.layers j₀ r c)).toMvPolynomial =
        LayeredABP.layerMatrix ((B_R.layers j₀).map (AffineForm.partialEval a₂)) r c := by
      rw [LayeredABP.layerMatrix_apply, Matrix.map_apply]
    rw [h2, ha₂_mat, Matrix.map_apply, partialEval_C]
  have hright_match : (splitRightABP B_R' j₀ v₂).evalPoly =
      partialEval r_from_k (splitRightABP (partialEvalABP a_k B') k v₂).evalPoly := by
    have hlen : (splitRightABP B_R' j₀ v₂).length = (splitRightABP B' k v₂).length := by
      simp only [B_R', partialEvalABP, B_R, splitRightABP, k]; omega
    have h1 : (splitRightABP B_R' j₀ v₂).evalPoly =
        partialEval a₁₂' (splitRightABP B' k v₂).evalPoly := by
      refine evalPoly_eq_map_of_layers (partialEval a₁₂') (splitRightABP B_R' j₀ v₂)
        (splitRightABP B' k v₂) hlen (fun i ↦ by simp [splitRightABP]) (fun l i j ↦ ?_)
        (fun j ↦ ?_)
      · have hl : l.val < B'.length - 1 - lStar.val - 1 - j₀.val := by
          simpa [B_R', partialEvalABP, B_R, splitRightABP] using l.isLt
        have hidx : (⟨lStar.val + 1 + (j₀.val + 1 + l.val), by omega⟩ : Fin B'.length) =
            ⟨k.val + 1 + (Fin.cast hlen l).val,
              by rw [Fin.val_cast]; dsimp only [k]; omega⟩ := by
          ext; simp only [k, Fin.val_cast]; omega
        simp only [splitRightABP, B_R', B_R, partialEvalABP, Matrix.map_apply,
          toMvPolynomial_partialEval_eq]
        rw [hidx, ← ha₁₂_comp, ← hr_extra]; rfl
      · simp only [splitRightABP, B_R', B_R, partialEvalABP, toMvPolynomial_partialEval_eq]
        rw [← ha₁₂_comp, ← hr_extra]
    have h2 : (splitRightABP (partialEvalABP a_k B') k v₂).evalPoly =
        partialEval a_k (splitRightABP B' k v₂).evalPoly :=
      evalPoly_eq_map_of_layers (partialEval a_k) (splitRightABP (partialEvalABP a_k B') k v₂)
        (splitRightABP B' k v₂) rfl (fun i ↦ by simp [splitRightABP])
        (fun _ _ _ ↦ toMvPolynomial_partialEval_eq _ _) (fun _ ↦ toMvPolynomial_partialEval_eq _ _)
    rw [h1, hr_from_k, h2]
  have hfinal_eq : partialEval a₁₂' B'.evalPoly = MvPolynomial.C (c₁ * c₂) * B_mid.evalPoly := by
    rw [hr_extra, ha₁₂_comp, hsp₁_eq, hc₁, map_mul, partialEval_C, map_mul, partialEval_C,
      ← evalPoly_partialEvalABP a₂ B_R, ← evalPoly_partialEvalABP r_extra (partialEvalABP a₂ B_R),
      evalPoly_split_vecMulVec B_R' j₀ u₂ v₂ hBR'_j₀, hright_match, hc₂, map_mul]; ring
  refine ⟨a₁₂', layerVars (B'.layers lStar) ∪ layerVars (B'.layers k),
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hle3 lStar) (hle3 k)), ha₁₂'_none,
    factor_or_linear_of_C_mul_indg B_mid
      ⟨(hasConstBoundary_partialEvalABP r_extra
        (hasConstBoundary_partialEvalABP a₂ hBR_const)).1, fun _ ↦ rfl⟩ ?_ (c₁ * c₂) hfinal_eq⟩
  intro j
  have hj_isLt : j.val < j₀.val := j.isLt
  have hj_indg : IsIndg (B_R.layers ⟨j.val, by omega⟩) := by
    by_contra hnot
    exact not_le_of_gt (show (⟨j.val, by omega⟩ : Fin B_R.length) < j₀ from hj_isLt)
      (Finset.min'_le BadR _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
  exact partialEval_isIndg r_extra (partialEval_isIndg a₂ hj_indg)

/-- **Theorem 5.7** ([2]): over an algebraically closed field `F`, for every width-2 `w`-ABP `B`,
there exists a partial assignment `a` fixing at most `6` variables such that `q := partialEval a
B.evalPoly` either has `q.totalDegree ≤ 1` or has `topHomogeneousPart q = g₁ * g₂` for two
positive-degree polynomials `g₁, g₂`. -/
theorem theorem_5_7 {F σ : Type*} [Field F] [IsAlgClosed F]
    (B : LayeredABP F σ 2) (hw : B.HasLabelType .w) :
    ∃ (a : σ → Option F) (S : Finset σ),
      S.card ≤ 6 ∧ (∀ x ∉ S, a x = none) ∧
      let q := partialEval a B.evalPoly
      q.totalDegree ≤ 1 ∨
        ∃ g₁ g₂ : MvPolynomial σ F,
          0 < g₁.totalDegree ∧ 0 < g₂.totalDegree ∧ topHomogeneousPart q = g₁ * g₂ := by
  classical
  obtain ⟨B', hw', hconst, -, hev⟩ := B.exists_constBoundary_of_hasLabelType hw
  rw [← hev]; clear hev B hw
  by_cases h4 : ∃ (l : Fin B'.length) (x : Fin 2 × Fin 2 → σ),
      Function.Injective x ∧ ∀ p : Fin 2 × Fin 2, x p ∈ (B'.layers l p.1 p.2).linear.support
  · obtain ⟨a, S, hScard, hSnone, hzero⟩ := lemma_5_6 B' hw' h4
    exact ⟨a, S, by omega, hSnone, Or.inl (by simp [hzero])⟩
  have hle3 : ∀ l : Fin B'.length, (layerVars (B'.layers l)).card ≤ 3 := fun l ↦
    (card_layerVars_le_three_or_four_vars (fun i j ↦ hw'.2.1 l i j)).resolve_right
      fun ⟨x, hinj, hmem⟩ ↦ h4 ⟨l, x, hinj, hmem⟩
  let Bad : Finset (Fin B'.length) := Finset.univ.filter fun l ↦ ¬ IsIndg (B'.layers l)
  by_cases hBad : Bad = ∅
  · have hindg : ∀ l, IsIndg (B'.layers l) := fun l ↦ by
      by_contra hnot
      exact Finset.notMem_empty l (hBad ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ l, hnot⟩)
    refine ⟨fun _ ↦ none, ∅, by simp, fun _ _ ↦ rfl,
      factor_or_linear_of_C_mul_indg B' hconst hindg 1 ?_⟩
    have hid : partialEval (fun _ ↦ none : σ → Option F) = AlgHom.id F (MvPolynomial σ F) :=
      MvPolynomial.algHom_ext fun x ↦ by simp
    rw [hid]; simp
  have hBad_ne : Bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBad
  let IsSplit (l : Fin B'.length) (t : (σ → Option F) × (Fin 2 → F) × (Fin 2 → F)) : Prop :=
    (∀ x, (t.1 x).isSome ↔ x ∈ layerVars (B'.layers l)) ∧
    LayeredABP.layerMatrix ((partialEvalABP t.1 B').layers l) =
      (Matrix.vecMulVec t.2.1 t.2.2).map MvPolynomial.C
  let leftP (l : Fin B'.length) (t : (σ → Option F) × (Fin 2 → F) × (Fin 2 → F)) :=
    (splitLeftABP (partialEvalABP t.1 B') l t.2.1).evalPoly
  let rightP (l : Fin B'.length) (t : (σ → Option F) × (Fin 2 → F) × (Fin 2 → F)) :=
    (splitRightABP (partialEvalABP t.1 B') l t.2.2).evalPoly
  have hsplit_eq : ∀ l t, IsSplit l t →
      partialEval t.1 B'.evalPoly = leftP l t * rightP l t := fun l t h ↦ by
    rw [← evalPoly_partialEvalABP]
    exact evalPoly_split_vecMulVec (partialEvalABP t.1 B') l t.2.1 t.2.2 h.2
  have hnone_sp : ∀ l t, IsSplit l t → ∀ x ∉ layerVars (B'.layers l), t.1 x = none :=
    fun l t h x hx ↦ by
      cases hax : t.1 x with
      | none => rfl | some _ => exact absurd ((h.1 x).mp (by simp [hax])) hx
  have hPex : ∀ l ∈ Bad, ∃ t, IsSplit l t := fun l hl ↦ by
    obtain ⟨a, u, v, hdom, hmat⟩ :=
      partialEval_matrix_eq_const_of_supp (Finset.mem_filter.mp hl).2
    exact ⟨(a, u, v), hdom, hmat⟩
  rcases four_case_trichotomy hBad_ne IsSplit (fun l t ↦ (leftP l t).totalDegree)
      (fun l t ↦ (rightP l t).totalDegree) hPex with
    ⟨l, -, t, hsp, hdeg⟩ | ⟨t, hsp, -, hR0⟩ | ⟨t, hsp, hL0, -⟩ |
    ⟨lStar, -, ⟨t₁, hsp₁, hL₁0, -⟩, hk_all⟩
  · exact ⟨t.1, layerVars (B'.layers l), (hle3 l).trans (by decide), hnone_sp l t hsp,
      factor_or_linear_of_mul_deg (hsplit_eq l t hsp) hdeg⟩
  · let l_min := Bad.min' hBad_ne; obtain ⟨c, hc⟩ := eq_C_of_totalDegree_eq_zero hR0
    refine ⟨t.1, layerVars (B'.layers l_min), (hle3 l_min).trans (by decide),
      hnone_sp l_min t hsp, factor_or_linear_of_C_mul_indg
        (splitLeftABP (partialEvalABP t.1 B') l_min t.2.1)
        ⟨(hasConstBoundary_partialEvalABP t.1 hconst).1, fun _ ↦ rfl⟩ ?_ c
        (by rw [hsplit_eq l_min t hsp, hc, mul_comm])⟩
    intro r
    have hr_isLt : r.val < l_min.val := r.isLt
    have hr_indg : IsIndg (B'.layers ⟨r.val, by omega⟩) := by
      by_contra hnot
      exact not_le_of_gt (show (⟨r.val, by omega⟩ : Fin B'.length) < l_min from hr_isLt)
        (Finset.min'_le Bad _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
    exact partialEval_isIndg t.1 hr_indg
  · let l_max := Bad.max' hBad_ne; obtain ⟨c, hc⟩ := eq_C_of_totalDegree_eq_zero hL0
    refine ⟨t.1, layerVars (B'.layers l_max), (hle3 l_max).trans (by decide),
      hnone_sp l_max t hsp, factor_or_linear_of_C_mul_indg
        (splitRightABP (partialEvalABP t.1 B') l_max t.2.2)
        ⟨fun _ ↦ rfl, (hasConstBoundary_partialEvalABP t.1 hconst).2⟩ ?_ c
        (by rw [hsplit_eq l_max t hsp, hc])⟩
    intro r; have hr_isLt : r.val < B'.length - 1 - l_max.val := r.isLt
    have hr_indg : IsIndg (B'.layers ⟨l_max.val + 1 + r.val, by omega⟩) := by
      by_contra hnot
      exact not_le_of_gt (show l_max < ⟨l_max.val + 1 + r.val, by omega⟩ by
        change l_max.val < l_max.val + 1 + r.val; omega)
        (Finset.le_max' Bad _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
    exact partialEval_isIndg t.1 hr_indg
  · exact theorem_5_7_case4 B' hconst hle3 lStar t₁.1 t₁.2.1 t₁.2.2 hsp₁.1 hsp₁.2 hL₁0
      (fun k hk hgt a u v hdom hmat ↦
        hk_all k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hgt (a, u, v) ⟨hdom, hmat⟩)

/-! ### 3. Theorem 5.3 and Theorem 5.2 (`VPk 2 .w F ⊂ VPk 2 .g F`) -/

/-- The 28-variable separating polynomial of Theorem 5.3:
`(x₀ + ... + x₆)(x₇ + ... + x₁₃) + (x₁₄ + ... + x₂₀)(x₂₁ + ... + x₂₇)`. -/
noncomputable def sepPoly53 (F : Type*) [CommSemiring F] : MvPolynomial (Fin 28) F :=
  (∑ i : Fin 7, MvPolynomial.X ⟨i.val, by omega⟩) *
    (∑ i : Fin 7, MvPolynomial.X ⟨7 + i.val, by omega⟩) +
  (∑ i : Fin 7, MvPolynomial.X ⟨14 + i.val, by omega⟩) *
    (∑ i : Fin 7, MvPolynomial.X ⟨21 + i.val, by omega⟩)

private lemma four_var_quad_not_prod_lin {F : Type*} [Field F]
    {L₁ L₂ : MvPolynomial (Fin 4) F} (h₁ : L₁.IsHomogeneous 1) :
    MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 +
      MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3 ≠ L₁ * L₂ := by
  intro heq
  let α : Fin 4 → F := fun i ↦ L₁.coeff (Finsupp.single i 1)
  let β : Fin 4 → F := fun i ↦ L₂.coeff (Finsupp.single i 1)
  have hQ : ∀ m : Fin 4 →₀ ℕ,
      (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 +
        MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3).coeff m =
      (if m = Finsupp.single 0 1 + Finsupp.single 1 1 then (1 : F) else 0) +
      (if m = Finsupp.single 2 1 + Finsupp.single 3 1 then (1 : F) else 0) := fun m ↦ by
    have hmon : ∀ a b : Fin 4, MvPolynomial.X a * MvPolynomial.X b =
        (MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : F)) := fun a b ↦ by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
        (fun _ _ _ ↦ pow_add _ _ _)]; simp
    rw [hmon 0 1, hmon 2 3, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    congr 1 <;> [simp [eq_comm]; simp [eq_comm]]
  have hne : ∀ {m₁ m₂ : Fin 4 →₀ ℕ} (k : Fin 4), m₁ k ≠ m₂ k → m₁ ≠ m₂ :=
    fun k h he ↦ h (congrArg (fun g ↦ g k) he)
  have h00 : α 0 * β 0 = 0 := by
    have h := congrArg (fun p : MvPolynomial (Fin 4) F ↦ p.coeff (Finsupp.single 0 2)) heq
    rw [coeff_mul_homOne_xx h₁ 0, hQ] at h
    have h1 : Finsupp.single (0 : Fin 4) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
      hne 0 (by simp)
    have h2 : Finsupp.single (0 : Fin 4) 2 ≠ Finsupp.single 2 1 + Finsupp.single 3 1 :=
      hne 0 (by simp)
    simp only [h1, h2, ↓reduceIte, add_zero] at h; exact h.symm
  have h01 : α 0 * β 1 + α 1 * β 0 = 1 := by
    have h := congrArg (fun p : MvPolynomial (Fin 4) F ↦
      p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) heq
    rw [coeff_mul_homOne_xy h₁ (by decide : (0 : Fin 4) ≠ 1), hQ] at h
    have h12 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 ≠
        Finsupp.single 2 1 + Finsupp.single 3 1 := hne 0 (by simp)
    simp only [h12, ↓reduceIte, add_zero] at h; exact h.symm
  have h23 : α 2 * β 3 + α 3 * β 2 = 1 := by
    have h := congrArg (fun p : MvPolynomial (Fin 4) F ↦
      p.coeff (Finsupp.single 2 1 + Finsupp.single 3 1)) heq
    rw [coeff_mul_homOne_xy h₁ (by decide : (2 : Fin 4) ≠ 3), hQ] at h
    have h12 : Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1 ≠
        Finsupp.single 0 1 + Finsupp.single 1 1 := hne 0 (by simp)
    simp only [h12, ↓reduceIte, zero_add] at h; exact h.symm
  have h02 : α 0 * β 2 + α 2 * β 0 = 0 := by
    have h := congrArg (fun p : MvPolynomial (Fin 4) F ↦
      p.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)) heq
    rw [coeff_mul_homOne_xy h₁ (by decide : (0 : Fin 4) ≠ 2), hQ] at h
    have h1 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ≠
        Finsupp.single 0 1 + Finsupp.single 1 1 := hne 2 (by simp)
    have h2 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ≠
        Finsupp.single 2 1 + Finsupp.single 3 1 := hne 0 (by simp)
    simp only [h1, h2, ↓reduceIte, add_zero] at h; exact h.symm
  have h03 : α 0 * β 3 + α 3 * β 0 = 0 := by
    have h := congrArg (fun p : MvPolynomial (Fin 4) F ↦
      p.coeff (Finsupp.single 0 1 + Finsupp.single 3 1)) heq
    rw [coeff_mul_homOne_xy h₁ (by decide : (0 : Fin 4) ≠ 3), hQ] at h
    have h1 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1 ≠
        Finsupp.single 0 1 + Finsupp.single 1 1 := hne 3 (by simp)
    have h2 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1 ≠
        Finsupp.single 2 1 + Finsupp.single 3 1 := hne 0 (by simp)
    simp only [h1, h2, ↓reduceIte, add_zero] at h; exact h.symm
  rcases mul_eq_zero.mp h00 with ha0 | hb0
  · rw [ha0, zero_mul, zero_add] at h01 h02 h03
    have hb0_ne : β 0 ≠ 0 := right_ne_zero_of_mul_eq_one h01
    rw [(mul_eq_zero.mp h02).resolve_right hb0_ne,
      (mul_eq_zero.mp h03).resolve_right hb0_ne, zero_mul, zero_mul, add_zero] at h23
    exact zero_ne_one h23
  · rw [hb0, mul_zero, add_zero] at h01 h02 h03
    have ha0_ne : α 0 ≠ 0 := left_ne_zero_of_mul_eq_one h01
    rw [(mul_eq_zero.mp h02).resolve_left ha0_ne,
      (mul_eq_zero.mp h03).resolve_left ha0_ne, mul_zero, mul_zero, add_zero] at h23
    exact zero_ne_one h23

private lemma aeval_homOne_preserves_hom {F σ τ : Type*} [CommSemiring F]
    (f : σ → MvPolynomial τ F) (hf : ∀ x, (f x).IsHomogeneous 1)
    (n : ℕ) (p : MvPolynomial σ F) (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval f p).IsHomogeneous n := by
  classical
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hd_deg : Finsupp.degree d = n := by
    by_contra hne; exact (MvPolynomial.mem_support_iff.mp hd) (hp.coeff_eq_zero hne)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
  have hprod_hom : ∀ (s : Finset σ),
      (∏ x ∈ s, f x ^ d x).IsHomogeneous (∑ x ∈ s, d x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one τ F
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hpow : (f x ^ d x).IsHomogeneous (d x) := by simpa [mul_one] using (hf x).pow (d x)
      exact hpow.mul ih
  have hpr := hprod_hom d.support; rw [← Finsupp.degree_apply, hd_deg] at hpr
  simpa [map_pow, zero_add] using (MvPolynomial.isHomogeneous_C τ (p.coeff d)).mul hpr

private lemma aeval_homOne_homogeneousComponent {F σ τ : Type*} [CommSemiring F]
    (f : σ → MvPolynomial τ F) (hf : ∀ x, (f x).IsHomogeneous 1)
    (n : ℕ) (p : MvPolynomial σ F) :
    MvPolynomial.aeval f (p.homogeneousComponent n) =
      (MvPolynomial.aeval f p).homogeneousComponent n := by
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  rw [map_sum, map_sum, Finset.sum_eq_single n]
  · exact (homogeneousComponent_eq_self_of_isHomogeneous
      (aeval_homOne_preserves_hom f hf n _
        (MvPolynomial.homogeneousComponent_isHomogeneous n p))).symm
  · intro b _ hbn
    exact homogeneousComponent_eq_zero_of_isHomogeneous_ne hbn.symm
      (aeval_homOne_preserves_hom f hf b _ (MvPolynomial.homogeneousComponent_isHomogeneous b p))
  · intro hn
    have hlt : p.totalDegree < n := by simp only [Finset.mem_range, not_lt] at hn; omega
    rw [homogeneousComponent_eq_zero_of_totalDegree_lt hlt, map_zero, map_zero]

/-- **Theorem 5.3**: over any field `F`, `sepPoly53 F` is computable by a width-2 `g`-ABP of
length `≤ 1`, and is not computable by any width-2 `w`-ABP. -/
theorem theorem_5_3 (F : Type*) [Field F] :
    (∃ B : LayeredABP F (Fin 28) 2,
      B.HasLabelType .g ∧ B.length ≤ 1 ∧ B.evalPoly = sepPoly53 F) ∧
    (∀ B : LayeredABP F (Fin 28) 2, B.HasLabelType .w → B.evalPoly ≠ sepPoly53 F) := by
  constructor
  · let blk : Fin 4 → AffineForm F (Fin 28) := fun r ↦
      ⟨0, ∑ i : Fin 7, Finsupp.single ⟨7 * r.val + i.val, by omega⟩ 1⟩
    let B : LayeredABP F (Fin 28) 2 :=
      { length := 0, src := ![blk 0, blk 2], layers := Fin.elim0, snk := ![blk 1, blk 3] }
    refine ⟨B, ⟨fun _ ↦ trivial, fun l ↦ l.elim0, fun _ ↦ trivial⟩, Nat.zero_le 1, ?_⟩
    have hsum_finsupp : ∀ (s : Finset (Fin 7)) (g : Fin 7 → Fin 28 →₀ F),
        (∑ i ∈ s, g i).sum (fun x a ↦ MvPolynomial.C a * MvPolynomial.X x) =
          ∑ i ∈ s, (g i).sum (fun x a ↦ MvPolynomial.C a * MvPolynomial.X x) := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi,
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul]), ih]
    have hblk : ∀ r : Fin 4, (blk r).toMvPolynomial =
        ∑ i : Fin 7, MvPolynomial.X ⟨7 * r.val + i.val, by omega⟩ := fun r ↦ by
      simp only [blk]
      rw [AffineForm.toMvPolynomial_mk, map_zero, zero_add, hsum_finsupp]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [LayeredABP.evalPoly_eq, LayeredABP.matProd_zero, Matrix.one_mulVec]
    simp only [B, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hblk,
      sepPoly53]
    have h0 : (∑ i : Fin 7, MvPolynomial.X (⟨7 * (0 : Fin 4).val + i.val, by omega⟩ : Fin 28) :
        MvPolynomial (Fin 28) F) = ∑ i : Fin 7, MvPolynomial.X ⟨i.val, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ by congr 1; ext; simp
    have h1 : (∑ i : Fin 7, MvPolynomial.X (⟨7 * (1 : Fin 4).val + i.val, by omega⟩ : Fin 28) :
        MvPolynomial (Fin 28) F) = ∑ i : Fin 7, MvPolynomial.X ⟨7 + i.val, by omega⟩ := rfl
    have h2 : (∑ i : Fin 7, MvPolynomial.X (⟨7 * (2 : Fin 4).val + i.val, by omega⟩ : Fin 28) :
        MvPolynomial (Fin 28) F) = ∑ i : Fin 7, MvPolynomial.X ⟨14 + i.val, by omega⟩ := rfl
    have h3 : (∑ i : Fin 7, MvPolynomial.X (⟨7 * (3 : Fin 4).val + i.val, by omega⟩ : Fin 28) :
        MvPolynomial (Fin 28) F) = ∑ i : Fin 7, MvPolynomial.X ⟨21 + i.val, by omega⟩ := rfl
    rw [h0, h1, h2, h3]
  · intro B hw hev
    let K := AlgebraicClosure F
    let φ : F →+* K := algebraMap F K
    let B' : LayeredABP K (Fin 28) 2 := mapLayeredABP φ B
    have hev' : B'.evalPoly = sepPoly53 K := by
      rw [evalPoly_mapLayeredABP, hev, sepPoly53, sepPoly53]; simp [map_add, map_mul, map_sum]
    obtain ⟨a, S, hScard, hSnone, hres⟩ := theorem_5_7 B' (hasLabelType_w_mapLayeredABP φ hw)
    rw [hev'] at hres
    have hex_unfixed : ∀ r : Fin 4, ∃ i : Fin 7, (⟨7 * r.val + i.val, by omega⟩ : Fin 28) ∉ S := by
      intro r; by_contra hall; push Not at hall
      let emb : Fin 7 ↪ Fin 28 :=
        ⟨fun i ↦ ⟨7 * r.val + i.val, by omega⟩, fun i j h ↦ by
          have := congrArg Fin.val h; exact Fin.ext (by simp at this; omega)⟩
      have h7 : 7 ≤ S.card :=
        (by simp : 7 = (Finset.univ.map emb).card) ▸ Finset.card_le_card fun x hx ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact hall i
      omega
    choose i_u hi_u using hex_unfixed
    let v : Fin 4 → Fin 28 := fun r ↦ ⟨7 * r.val + (i_u r).val, by omega⟩
    have hv_inj : Function.Injective v := fun r₁ r₂ h ↦ by
      have := congrArg Fin.val h; dsimp only [v] at this; exact Fin.ext (by omega)
    let fspec : Fin 28 → MvPolynomial (Fin 4) K := fun x ↦
      if x = v 0 then MvPolynomial.X 0 else if x = v 1 then MvPolynomial.X 1
      else if x = v 2 then MvPolynomial.X 2 else if x = v 3 then MvPolynomial.X 3 else 0
    have hfspec : ∀ x : Fin 28, (fspec x).IsHomogeneous 1 := fun x ↦ by
      dsimp only [fspec]; split_ifs
      · exact MvPolynomial.isHomogeneous_X K 0
      · exact MvPolynomial.isHomogeneous_X K 1
      · exact MvPolynomial.isHomogeneous_X K 2
      · exact MvPolynomial.isHomogeneous_X K 3
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    let spec : MvPolynomial (Fin 28) K →ₐ[K] MvPolynomial (Fin 4) K := MvPolynomial.aeval fspec
    have hblk_eval : ∀ r : Fin 4, ∃ c : K,
        spec (partialEval a (∑ i : Fin 7, MvPolynomial.X ⟨7 * r.val + i.val, by omega⟩)) =
          MvPolynomial.X r + MvPolynomial.C c := fun r ↦ by
      rw [map_sum, map_sum]
      let c : K := ∑ i ∈ Finset.univ.erase (i_u r),
        match a ⟨7 * r.val + i.val, by omega⟩ with | none => 0 | some val => val
      refine ⟨c, ?_⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i_u r))]
      congr 1
      · have hvr : (⟨7 * r.val + (i_u r).val, by omega⟩ : Fin 28) = v r := rfl
        rw [hvr, partialEval_X, hSnone (v r) (hi_u r)]
        simp only [spec, MvPolynomial.aeval_X, fspec]; fin_cases r <;> simp [hv_inj.eq_iff]
      · simp only [c, map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne_v : ∀ r' : Fin 4, (⟨7 * r.val + i.val, by omega⟩ : Fin 28) ≠ v r' := fun r' h ↦ by
          have hval := congrArg Fin.val h; dsimp only [v] at hval
          have hrr : r = r' := Fin.ext (by omega); subst hrr
          exact Finset.ne_of_mem_erase hi (Fin.ext (by omega))
        rw [partialEval_X]
        cases a ⟨7 * r.val + i.val, by omega⟩ <;>
          simp [spec, fspec, hne_v 0, hne_v 1, hne_v 2, hne_v 3]
    obtain ⟨c₀, hc₀⟩ := hblk_eval 0; obtain ⟨c₁, hc₁⟩ := hblk_eval 1
    obtain ⟨c₂, hc₂⟩ := hblk_eval 2; obtain ⟨c₃, hc₃⟩ := hblk_eval 3
    let q := partialEval a (sepPoly53 K)
    have hspec_q_hc2 : (spec q).homogeneousComponent 2 =
        MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 +
          MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3 := by
      have hspec_q : spec q =
          (MvPolynomial.X (0 : Fin 4) + MvPolynomial.C c₀) *
            (MvPolynomial.X 1 + MvPolynomial.C c₁) +
          (MvPolynomial.X 2 + MvPolynomial.C c₂) *
            (MvPolynomial.X 3 + MvPolynomial.C c₃) := by
        dsimp only [q, sepPoly53]; rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul]
        have h0 : (∑ i : Fin 7, MvPolynomial.X (⟨i.val, by omega⟩ : Fin 28) :
            MvPolynomial (Fin 28) K) =
            ∑ i : Fin 7, MvPolynomial.X ⟨7 * (0 : Fin 4).val + i.val, by omega⟩ :=
          Finset.sum_congr rfl fun i _ ↦ by congr 1; ext; simp
        have h1 : (∑ i : Fin 7, MvPolynomial.X (⟨7 + i.val, by omega⟩ : Fin 28) :
            MvPolynomial (Fin 28) K) =
            ∑ i : Fin 7, MvPolynomial.X ⟨7 * (1 : Fin 4).val + i.val, by omega⟩ := rfl
        have h2 : (∑ i : Fin 7, MvPolynomial.X (⟨14 + i.val, by omega⟩ : Fin 28) :
            MvPolynomial (Fin 28) K) =
            ∑ i : Fin 7, MvPolynomial.X ⟨7 * (2 : Fin 4).val + i.val, by omega⟩ := rfl
        have h3 : (∑ i : Fin 7, MvPolynomial.X (⟨21 + i.val, by omega⟩ : Fin 28) :
            MvPolynomial (Fin 28) K) =
            ∑ i : Fin 7, MvPolynomial.X ⟨7 * (3 : Fin 4).val + i.val, by omega⟩ := rfl
        rw [h0, h1, h2, h3, hc₀, hc₁, hc₂, hc₃]
      have hexp : spec q =
          (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 +
            MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3) +
          (MvPolynomial.C c₁ * MvPolynomial.X 0 + MvPolynomial.C c₀ * MvPolynomial.X 1 +
            MvPolynomial.C c₃ * MvPolynomial.X 2 + MvPolynomial.C c₂ * MvPolynomial.X 3 +
            MvPolynomial.C (c₀ * c₁ + c₂ * c₃)) := by
        rw [hspec_q, map_add, map_mul, map_mul]; ring
      rw [hexp, map_add]
      have hhom2 : (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 +
          MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3 : MvPolynomial (Fin 4) K).IsHomogeneous 2 :=
        ((MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 1)).add
          ((MvPolynomial.isHomogeneous_X K 2).mul (MvPolynomial.isHomogeneous_X K 3))
      have hlin : ∀ (c : K) (i : Fin 4), (MvPolynomial.C c * MvPolynomial.X i).totalDegree < 2 :=
        fun c i ↦ Nat.lt_succ_of_le <| (MvPolynomial.totalDegree_mul _ _).trans <| by
          rw [MvPolynomial.totalDegree_C, zero_add, ← toMvPolynomial_affineVar]
          exact (affineVar i : AffineForm K (Fin 4)).totalDegree_toMvPolynomial_le_one
      have hconst_lt : (MvPolynomial.C (c₀ * c₁ + c₂ * c₃) : MvPolynomial (Fin 4) K).totalDegree <
          2 := by rw [MvPolynomial.totalDegree_C]; decide
      have hdeg1 : (MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 4) +
          MvPolynomial.C c₀ * MvPolynomial.X 1 + MvPolynomial.C c₃ * MvPolynomial.X 2 +
          MvPolynomial.C c₂ * MvPolynomial.X 3 + MvPolynomial.C (c₀ * c₁ + c₂ * c₃)).totalDegree <
            2 :=
        (MvPolynomial.totalDegree_add _ _).trans_lt <| max_lt
          ((MvPolynomial.totalDegree_add _ _).trans_lt <| max_lt
            ((MvPolynomial.totalDegree_add _ _).trans_lt <| max_lt
              ((MvPolynomial.totalDegree_add _ _).trans_lt <| max_lt (hlin _ _) (hlin _ _))
              (hlin _ _)) (hlin _ _)) hconst_lt
      rw [homogeneousComponent_eq_self_of_isHomogeneous hhom2,
        homogeneousComponent_eq_zero_of_totalDegree_lt hdeg1, add_zero]
    have hq_deg : q.totalDegree = 2 := by
      have hq_le : q.totalDegree ≤ 2 := by
        refine (totalDegree_partialEval_le a (sepPoly53 K)).trans ?_; rw [sepPoly53]
        have hsum1 : ∀ (k : ℕ) (hk : k + 7 ≤ 28),
            (∑ i : Fin 7, MvPolynomial.X (⟨k + i.val, by omega⟩ : Fin 28) :
              MvPolynomial (Fin 28) K).totalDegree ≤ 1 := fun k _ ↦
          MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ by
            rw [← toMvPolynomial_affineVar]
            exact (affineVar _ : AffineForm K (Fin 28)).totalDegree_toMvPolynomial_le_one
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_mul _ _).trans
            (Nat.add_le_add (by simpa using hsum1 0 (by omega)) (hsum1 7 (by omega))))
          ((MvPolynomial.totalDegree_mul _ _).trans
            (Nat.add_le_add (hsum1 14 (by omega)) (hsum1 21 (by omega)))))
      apply le_antisymm hq_le; by_contra hlt; push Not at hlt
      have h0 : (spec q).homogeneousComponent 2 = 0 := by
        rw [← aeval_homOne_homogeneousComponent fspec hfspec,
          homogeneousComponent_eq_zero_of_totalDegree_lt hlt, map_zero]
      rw [hspec_q_hc2] at h0
      exact four_var_quad_not_prod_lin (L₁ := 0) (L₂ := 0)
        (MvPolynomial.isHomogeneous_zero _ _ _) (by simpa using h0)
    rcases hres with hlin | ⟨g₁, g₂, h1, h2, hprod⟩
    · change q.totalDegree ≤ 1 at hlin; omega
    · have hhc := hc2_eq_mul_of_top_mul hq_deg h1 h2 hprod
      have hspec_eq : MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 +
          MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3 =
          spec (g₁.homogeneousComponent 1) * spec (g₂.homogeneousComponent 1) := by
        rw [← hspec_q_hc2, ← aeval_homOne_homogeneousComponent fspec hfspec, hhc, map_mul]
      exact four_var_quad_not_prod_lin (aeval_homOne_preserves_hom fspec hfspec 1 _
        (MvPolynomial.homogeneousComponent_isHomogeneous 1 g₁)) hspec_eq

/-- Constant polynomial family `(sepPoly53 F)` in 28 variables. -/
noncomputable def sepFamily53 (F : Type u) [CommSemiring F] : PolynomialFamily F where
  vars := fun _ ↦ 28
  poly := fun _ ↦ sepPoly53 F

/-- **Theorem 5.2**: over any field `F`, `VPk 2 .w F ⊂ VPk 2 .g F`. -/
theorem theorem_5_2 (F : Type u) [Field F] :
    VPk 2 .w F ⊆ VPk 2 .g F ∧ VPk 2 .w F ≠ VPk 2 .g F := by
  refine ⟨VPk_mono_label (by decide) F, fun heq ↦ ?_⟩
  obtain ⟨⟨B, hg, hlen, hev⟩, hneg⟩ := theorem_5_3 F
  have hmem_g : sepFamily53 F ∈ VPk 2 .g F :=
    ⟨PolynomiallyBounded.const 28, fun _ ↦ 1, PolynomiallyBounded.const 1,
      fun _ ↦ ⟨B, hg, hlen, hev⟩⟩
  rw [← heq] at hmem_g; obtain ⟨_, _, _, hB⟩ := hmem_g; obtain ⟨B', hw, -, hev'⟩ := hB 0
  exact hneg B' hw hev'

end Papers.lipics_ccc_2017_20
