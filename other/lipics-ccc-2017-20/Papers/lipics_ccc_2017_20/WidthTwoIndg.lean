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
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Inherently Nondegenerate Width-2 ABPs (Definition 5.4 and Theorem 5.5)

This module establishes the boundary normalization helper, the highest-degree homogeneous part
`topHomogeneousPart` (`H(p)`), partial variable evaluation `partialEval`, Definition 5.4 (`IsIndg`),
and Theorem 5.5 ([2, Thm. 3.9 and Lem. 4.7]) from Section 5.1 of Bringmann, Ikenmeyer, and Zuiddam
(LIPIcs CCC 2017, doi:10.4230/LIPIcs.CCC.2017.20) under standard Lean axioms.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib MvPolynomial
open scoped Matrix

/-! ### 1. Boundary Normalization, Top Homogeneous Part, Partial Evaluation, and `IsIndg` -/

/-- Normalizes any `LayeredABP` of label type `t` to one with constant `1` boundary vectors,
length `B.length + 2`, the same label type `t`, and the same evaluated polynomial. -/
theorem LayeredABP.exists_constBoundary_of_hasLabelType {F σ : Type*} [CommSemiring F] {k : ℕ}
    {t : LabelType} (B : LayeredABP F σ k) (hB : B.HasLabelType t) :
    ∃ B' : LayeredABP F σ k,
      B'.HasLabelType t ∧ B'.HasConstBoundary ∧ B'.length = B.length + 2 ∧
      B'.evalPoly = B.evalPoly := by
  classical
  let Dsrc : Matrix (Fin k) (Fin k) (AffineForm F σ) :=
    Matrix.of fun i j ↦ if i = j then B.src i else 0
  let Dsnk : Matrix (Fin k) (Fin k) (AffineForm F σ) :=
    Matrix.of fun i j ↦ if i = j then B.snk i else 0
  let layers' : Fin (B.length + 2) → Matrix (Fin k) (Fin k) (AffineForm F σ) :=
    fun l ↦
      if h0 : l.val = 0 then Dsrc
      else if hl : l.val ≤ B.length then B.layers ⟨l.val - 1, by omega⟩
      else Dsnk
  let B' : LayeredABP F σ k :=
    { length := B.length + 2
      src := fun _ ↦ affineConst 1
      layers := layers'
      snk := fun _ ↦ affineConst 1 }
  refine ⟨B', ?_, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl, ?_⟩
  · refine ⟨fun _ ↦ satisfiesLabel_affineConst t 1, fun l i j ↦ ?_,
      fun _ ↦ satisfiesLabel_affineConst t 1⟩
    dsimp only [B', layers']
    split_ifs with h0 hl
    · dsimp only [Dsrc, Matrix.of_apply]; split_ifs
      · exact hB.1 i
      · exact satisfiesLabel_zero t
    · exact hB.2.1 _ i j
    · dsimp only [Dsnk, Matrix.of_apply]; split_ifs
      · exact hB.2.2 i
      · exact satisfiesLabel_zero t
  · have hprod : LayeredABP.matProd (fun l : Fin (B.length + 2) ↦
        LayeredABP.layerMatrix (layers' l)) =
      LayeredABP.layerMatrix Dsrc *
        LayeredABP.matProd (fun l : Fin B.length ↦ LayeredABP.layerMatrix (B.layers l)) *
        LayeredABP.layerMatrix Dsnk := by
      rw [LayeredABP.matProd_succ, LayeredABP.matProd_succ_last, ← Matrix.mul_assoc]
      have h0 : layers' 0 = Dsrc := by simp [layers']
      have hlast : layers' (Fin.last B.length).succ = Dsnk := by
        have h1 : (Fin.last B.length).succ.val ≠ 0 := by simp
        have h2 : ¬ (Fin.last B.length).succ.val ≤ B.length := by simp
        simp only [layers', h1, h2, ↓reduceDIte]
      have hmid : ∀ l : Fin B.length, layers' l.castSucc.succ = B.layers l := fun l ↦ by
        have h1 : l.castSucc.succ.val ≠ 0 := by simp
        have h2 : l.castSucc.succ.val ≤ B.length := by simp
        simp only [layers', h1, h2, ↓reduceDIte]
        exact congrArg B.layers (Fin.ext (by simp))
      have hmid' : (fun l : Fin B.length ↦ LayeredABP.layerMatrix (layers' l.castSucc.succ)) =
          fun l ↦ LayeredABP.layerMatrix (B.layers l) := by
        funext l; rw [hmid l]
      rw [h0, hlast, hmid']
    rw [LayeredABP.evalPoly_eq, LayeredABP.evalPoly_eq]
    dsimp only [B']
    rw [hprod]
    simp only [toMvPolynomial_affineConst, map_one]
    have hsnk : (LayeredABP.layerMatrix Dsnk).mulVec (fun _ ↦ (1 : MvPolynomial σ F)) =
        fun j ↦ (B.snk j).toMvPolynomial := by
      funext i
      simp only [Matrix.mulVec, dotProduct, LayeredABP.layerMatrix_apply, Dsnk, Matrix.of_apply,
        mul_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsrc : dotProduct (fun _ ↦ (1 : MvPolynomial σ F))
        ((LayeredABP.layerMatrix Dsrc).mulVec
          ((LayeredABP.matProd (fun l ↦ LayeredABP.layerMatrix (B.layers l))).mulVec
            (fun j ↦ (B.snk j).toMvPolynomial))) =
        dotProduct (fun i ↦ (B.src i).toMvPolynomial)
          ((LayeredABP.matProd (fun l ↦ LayeredABP.layerMatrix (B.layers l))).mulVec
            (fun j ↦ (B.snk j).toMvPolynomial)) := by
      simp only [dotProduct, Matrix.mulVec, one_mul, LayeredABP.layerMatrix_apply, Dsrc,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsnk, hsrc]

/-- Highest-degree homogeneous part `H(p)` of a multivariate polynomial `p`. -/
noncomputable def topHomogeneousPart {F σ : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) : MvPolynomial σ F :=
  p.homogeneousComponent p.totalDegree

theorem topHomogeneousPart_eq {F σ : Type*} [CommSemiring F] (p : MvPolynomial σ F) :
    topHomogeneousPart p = p.homogeneousComponent p.totalDegree := by rfl

/-- Partial evaluation of a multivariate polynomial under `a : σ → Option F`, replacing `X x`
with `C c` whenever `a x = some c` and leaving `X x` unchanged whenever `a x = none`. -/
noncomputable def partialEval {F σ : Type*} [CommSemiring F] (a : σ → Option F) :
    MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  MvPolynomial.aeval fun x ↦ match a x with
    | none => MvPolynomial.X x
    | some c => MvPolynomial.C c

@[simp]
theorem partialEval_X {F σ : Type*} [CommSemiring F] (a : σ → Option F) (x : σ) :
    partialEval a (MvPolynomial.X x) =
      match a x with | none => MvPolynomial.X x | some c => MvPolynomial.C c := by
  cases h : a x <;> simp [partialEval, h]

theorem partialEval_C {F σ : Type*} [CommSemiring F] (a : σ → Option F) (c : F) :
    partialEval a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [partialEval]

theorem toMvPolynomial_partialEval_eq {F σ : Type*} [CommSemiring F]
    (a : σ → Option F) (L : AffineForm F σ) :
    (L.partialEval a).toMvPolynomial = partialEval a L.toMvPolynomial := by
  rw [AffineForm.toMvPolynomial_partialEval]; rfl

/-- **Definition 5.4**: a `2 × 2` matrix `M` of affine linear forms is inherently nondegenerate
(`indg`) when its determinant is a nonzero field constant. -/
def IsIndg {F σ : Type*} [CommRing F] (M : Matrix (Fin 2) (Fin 2) (AffineForm F σ)) : Prop :=
  ∃ c : F, c ≠ 0 ∧ (LayeredABP.layerMatrix M).det = MvPolynomial.C c

theorem isIndg_iff {F σ : Type*} [CommRing F]
    {M : Matrix (Fin 2) (Fin 2) (AffineForm F σ)} :
    IsIndg M ↔ ∃ c : F, c ≠ 0 ∧ (LayeredABP.layerMatrix M).det = MvPolynomial.C c := by rfl

/-! ### 2. Homogeneous Components, Total Degree, and Factoring Helpers -/

theorem isHomogeneous_topHomogeneousPart {F σ : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) :
    (topHomogeneousPart p).IsHomogeneous p.totalDegree :=
  MvPolynomial.homogeneousComponent_isHomogeneous _ _

theorem totalDegree_le_of_isHomogeneous {F σ : Type*} [CommSemiring F] {n : ℕ}
    {p : MvPolynomial σ F} (hp : p.IsHomogeneous n) : p.totalDegree ≤ n := by
  by_cases h0 : p = 0
  · subst h0; simp
  · exact (hp.totalDegree h0).le

theorem homogeneousComponent_eq_self_of_isHomogeneous {F σ : Type*} [CommSemiring F] {n : ℕ}
    {p : MvPolynomial σ F} (hp : p.IsHomogeneous n) :
    p.homogeneousComponent n = p := by
  simpa using MvPolynomial.homogeneousComponent_of_mem (m := n) (n := n) hp

theorem homogeneousComponent_eq_zero_of_isHomogeneous_ne {F σ : Type*} [CommSemiring F]
    {m n : ℕ} {p : MvPolynomial σ F} (hmn : m ≠ n) (hp : p.IsHomogeneous n) :
    p.homogeneousComponent m = 0 := by
  simpa [hmn] using MvPolynomial.homogeneousComponent_of_mem (m := m) (n := n) hp

theorem topHomogeneousPart_ne_zero {F σ : Type*} [CommSemiring F]
    {p : MvPolynomial σ F} (hp : p ≠ 0) :
    topHomogeneousPart p ≠ 0 := by
  have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun s ↦ Finsupp.degree s) hsup
  have hdeg : p.totalDegree = Finsupp.degree m := by
    apply le_antisymm
    · rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun s hs ↦ hmax s hs
    · exact MvPolynomial.le_totalDegree hm
  intro h0
  have hc := congrArg (fun q : MvPolynomial σ F ↦ q.coeff m) h0
  rw [topHomogeneousPart, MvPolynomial.coeff_homogeneousComponent,
    ite_eq_left_iff.mpr (fun h ↦ absurd hdeg.symm h), AddMonoidAlgebra.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

theorem totalDegree_topHomogeneousPart {F σ : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) :
    (topHomogeneousPart p).totalDegree = p.totalDegree := by
  by_cases hp : p = 0
  · subst hp; simp [topHomogeneousPart]
  · exact (isHomogeneous_topHomogeneousPart p).totalDegree (topHomogeneousPart_ne_zero hp)

theorem homogeneousComponent_eq_zero_of_totalDegree_lt {F σ : Type*} [CommSemiring F]
    {p : MvPolynomial σ F} {n : ℕ} (h : p.totalDegree < n) :
    p.homogeneousComponent n = 0 := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hd
  · by_contra hc
    have hle : Finsupp.degree d ≤ p.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
    omega
  · rfl

theorem homogeneousComponent_mul_of_le {F σ : Type*} [CommSemiring F]
    {p q : MvPolynomial σ F} {d₁ d₂ : ℕ}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    (p * q).homogeneousComponent (d₁ + d₂) =
      p.homogeneousComponent d₁ * q.homogeneousComponent d₂ := by
  classical
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hm
  · refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    have hsum : Finsupp.degree ab.1 + Finsupp.degree ab.2 = d₁ + d₂ := by
      rw [← map_add, hab, hm]
    by_cases h1 : Finsupp.degree ab.1 = d₁
    · have h2 : Finsupp.degree ab.2 = d₂ := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
    · by_cases h1gt : d₁ < Finsupp.degree ab.1
      · have hp0 : p.coeff ab.1 = 0 := by
          by_contra hc
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
          rw [Finsupp.sum, ← Finsupp.degree_apply] at hle
          omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), hp0, zero_mul, zero_mul]
      · have h2gt : d₂ < Finsupp.degree ab.2 := by omega
        have hq0 : q.coeff ab.2 = 0 := by
          by_contra hc
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
          rw [Finsupp.sum, ← Finsupp.degree_apply] at hle
          omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), hq0, mul_zero, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso; apply hm
      rw [← hab, map_add, h1, h2]
    · simp
    · simp
    · simp

theorem totalDegree_mul_of_ne_zero {F σ : Type*} [CommRing F] [IsDomain F]
    {p q : MvPolynomial σ F} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul p q)
  have hne : (p * q).homogeneousComponent (p.totalDegree + q.totalDegree) ≠ 0 := by
    rw [homogeneousComponent_mul_of_le le_rfl le_rfl]
    exact mul_ne_zero (topHomogeneousPart_ne_zero hp) (topHomogeneousPart_ne_zero hq)
  by_contra hlt
  push Not at hlt
  exact hne (homogeneousComponent_eq_zero_of_totalDegree_lt hlt)

theorem topHomogeneousPart_mul {F σ : Type*} [CommRing F] [IsDomain F]
    (p q : MvPolynomial σ F) :
    topHomogeneousPart (p * q) = topHomogeneousPart p * topHomogeneousPart q := by
  by_cases hp : p = 0
  · subst hp; simp [topHomogeneousPart]
  by_cases hq : q = 0
  · subst hq; simp [topHomogeneousPart]
  simp only [topHomogeneousPart, totalDegree_mul_of_ne_zero hp hq]
  exact homogeneousComponent_mul_of_le le_rfl le_rfl

theorem totalDegree_C_mul_of_ne_zero {F σ : Type*} [CommRing F] [IsDomain F]
    {c : F} (hc : c ≠ 0) (p : MvPolynomial σ F) :
    (MvPolynomial.C c * p).totalDegree = p.totalDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [totalDegree_mul_of_ne_zero (MvPolynomial.C_ne_zero.mpr hc) hp,
      MvPolynomial.totalDegree_C, zero_add]

theorem topHomogeneousPart_C_mul {F σ : Type*} [CommRing F] [IsDomain F]
    (c : F) (p : MvPolynomial σ F) :
    topHomogeneousPart (MvPolynomial.C c * p) = MvPolynomial.C c * topHomogeneousPart p := by
  by_cases hc : c = 0
  · subst hc; simp [topHomogeneousPart]
  · simp only [topHomogeneousPart, totalDegree_C_mul_of_ne_zero hc]
    rw [← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, map_smul]

theorem topHomogeneousPart_add_of_lt {F σ : Type*} [CommSemiring F] {m : ℕ}
    {p r : MvPolynomial σ F} (hp_hom : p.IsHomogeneous m) (hp_ne : p ≠ 0)
    (hr : r.totalDegree < m) :
    topHomogeneousPart (p + r) = p := by
  have hdeg_p : p.totalDegree = m := hp_hom.totalDegree hp_ne
  have hhc : (p + r).homogeneousComponent m = p := by
    rw [map_add, homogeneousComponent_eq_self_of_isHomogeneous hp_hom,
      homogeneousComponent_eq_zero_of_totalDegree_lt hr, add_zero]
  have hdeg : (p + r).totalDegree = m := by
    apply le_antisymm
    · exact (MvPolynomial.totalDegree_add p r).trans (max_le hdeg_p.le hr.le)
    · by_contra hlt
      push Not at hlt
      exact hp_ne (hhc ▸ homogeneousComponent_eq_zero_of_totalDegree_lt hlt)
  rw [topHomogeneousPart, hdeg, hhc]

theorem eq_C_of_totalDegree_eq_zero {F σ : Type*} [CommSemiring F]
    {p : MvPolynomial σ F} (hp : p.totalDegree = 0) :
    ∃ c : F, p = MvPolynomial.C c := by
  classical
  refine ⟨p.coeff 0, ?_⟩
  ext d
  by_cases hd : d = 0
  · subst hd; simp
  · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd)]
    by_contra hc
    have hle : Finsupp.degree d ≤ 0 := hp ▸ MvPolynomial.le_totalDegree
      (MvPolynomial.mem_support_iff.mpr hc)
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hd
    have hpos : 0 < d x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    have hle' : d x ≤ Finsupp.degree d :=
      Finset.single_le_sum (f := fun x ↦ d x) (fun _ _ ↦ Nat.zero_le _) hx
    omega

private lemma totalDegree_finset_prod_le {F σ ι : Type*} [CommSemiring F]
    (s : Finset ι) (g : ι → MvPolynomial σ F) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem totalDegree_aeval_le {F σ τ : Type*} [CommSemiring F]
    (f : σ → MvPolynomial τ F) (hf : ∀ x, (f x).totalDegree ≤ 1) (p : MvPolynomial σ F) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [show (algebraMap F (MvPolynomial τ F)) (p.coeff m) = MvPolynomial.C (p.coeff m) from rfl,
    MvPolynomial.totalDegree_C, zero_add]
  have hprod : (m.prod fun i k ↦ f i ^ k).totalDegree ≤ Finsupp.degree m := by
    rw [Finsupp.prod]
    refine (totalDegree_finset_prod_le m.support (fun i ↦ f i ^ m i)).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc (f i ^ m i).totalDegree ≤ m i * (f i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ m i * 1 := Nat.mul_le_mul_left _ (hf i)
      _ = m i := mul_one _
  exact hprod.trans (MvPolynomial.le_totalDegree hm)

theorem totalDegree_partialEval_le {F σ : Type*} [CommSemiring F]
    (a : σ → Option F) (p : MvPolynomial σ F) :
    (partialEval a p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_aeval_le _ (fun x ↦ ?_) p
  cases a x
  · rw [← toMvPolynomial_affineVar]
    exact (affineVar x : AffineForm F σ).totalDegree_toMvPolynomial_le_one
  · simp

/-- If `topHomogeneousPart q` is a product of affine linear forms over a domain `F`, then either
`q.totalDegree ≤ 1` or `topHomogeneousPart q` factors as a product of two positive-degree
polynomials. -/
theorem factor_or_linear_of_prod_affine {F σ : Type*} [CommRing F] [IsDomain F]
    {q : MvPolynomial σ F} {L : List (AffineForm F σ)}
    (hL : topHomogeneousPart q = (L.map AffineForm.toMvPolynomial).prod) :
    q.totalDegree ≤ 1 ∨
      ∃ g₁ g₂ : MvPolynomial σ F,
        0 < g₁.totalDegree ∧ 0 < g₂.totalDegree ∧ topHomogeneousPart q = g₁ * g₂ := by
  by_cases hdeg : q.totalDegree ≤ 1
  · exact Or.inl hdeg
  right
  have hHdeg : 2 ≤ (topHomogeneousPart q).totalDegree := by
    rw [totalDegree_topHomogeneousPart]; omega
  suffices ∀ (ps : List (MvPolynomial σ F)),
      (∀ p ∈ ps, p.totalDegree ≤ 1) → 2 ≤ ps.prod.totalDegree →
      ∃ g₁ g₂ : MvPolynomial σ F, 0 < g₁.totalDegree ∧ 0 < g₂.totalDegree ∧ ps.prod = g₁ * g₂ by
    obtain ⟨g₁, g₂, h1, h2, hprod⟩ := this (L.map AffineForm.toMvPolynomial)
      (by
        intro p hp
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
        exact a.totalDegree_toMvPolynomial_le_one)
      (hL ▸ hHdeg)
    exact ⟨g₁, g₂, h1, h2, hL.trans hprod⟩
  intro ps
  induction ps with
  | nil => intro _ h; simp at h
  | cons p rest ih =>
    intro hle hprod
    have hprod_ne : (p :: rest).prod ≠ 0 := by intro h; rw [h] at hprod; simp at hprod
    rw [List.prod_cons] at hprod hprod_ne
    have hp_ne : p ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hrest_ne : rest.prod ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hp_le : p.totalDegree ≤ 1 := hle p List.mem_cons_self
    have hdeg_eq : (p * rest.prod).totalDegree = p.totalDegree + rest.prod.totalDegree :=
      totalDegree_mul_of_ne_zero hp_ne hrest_ne
    by_cases hp0 : p.totalDegree = 0
    · have hrest2 : 2 ≤ rest.prod.totalDegree := by omega
      obtain ⟨g₁, g₂, h1, h2, hsplit⟩ := ih (fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)) hrest2
      have hg₁_ne : g₁ ≠ 0 := by intro h; subst h; simp at h1
      refine ⟨p * g₁, g₂, ?_, h2, ?_⟩
      · rw [totalDegree_mul_of_ne_zero hp_ne hg₁_ne, hp0, zero_add]; exact h1
      · rw [List.prod_cons, hsplit, mul_assoc]
    · have hp_pos : 0 < p.totalDegree := Nat.pos_of_ne_zero hp0
      have hrest_pos : 0 < rest.prod.totalDegree := by omega
      exact ⟨p, rest.prod, hp_pos, hrest_pos, List.prod_cons⟩

theorem hc2_eq_mul_of_top_mul {F σ : Type*} [CommRing F] [IsDomain F]
    {q g₁ g₂ : MvPolynomial σ F} (hq : q.totalDegree = 2)
    (h1 : 0 < g₁.totalDegree) (h2 : 0 < g₂.totalDegree)
    (hprod : topHomogeneousPart q = g₁ * g₂) :
    q.homogeneousComponent 2 = g₁.homogeneousComponent 1 * g₂.homogeneousComponent 1 := by
  have hg₁_ne : g₁ ≠ 0 := by intro h; subst h; simp at h1
  have hg₂_ne : g₂ ≠ 0 := by intro h; subst h; simp at h2
  have hsum : g₁.totalDegree + g₂.totalDegree = 2 := by
    rw [← totalDegree_mul_of_ne_zero hg₁_ne hg₂_ne, ← hprod, totalDegree_topHomogeneousPart, hq]
  have h1' : g₁.totalDegree ≤ 1 := by omega
  have h2' : g₂.totalDegree ≤ 1 := by omega
  have hself : (topHomogeneousPart q).homogeneousComponent 2 = topHomogeneousPart q :=
    homogeneousComponent_eq_self_of_isHomogeneous (hq ▸ isHomogeneous_topHomogeneousPart q)
  calc q.homogeneousComponent 2
      = topHomogeneousPart q := by rw [topHomogeneousPart_eq, hq]
    _ = (topHomogeneousPart q).homogeneousComponent 2 := hself.symm
    _ = (g₁ * g₂).homogeneousComponent (1 + 1) := by rw [hprod]
    _ = g₁.homogeneousComponent 1 * g₂.homogeneousComponent 1 :=
        homogeneousComponent_mul_of_le (d₁ := 1) (d₂ := 1) h1' h2'

/-! ### 3. Theorem 5.5: Inherently Nondegenerate Width-2 ABPs -/

theorem isHomogeneous_linearPart {F σ : Type*} [CommSemiring F] (f : σ →₀ F) :
    (f.sum fun x a ↦ MvPolynomial.C a * MvPolynomial.X x).IsHomogeneous 1 := by
  rw [Finsupp.sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ ↦ ?_
  simpa [zero_add] using
    (MvPolynomial.isHomogeneous_C σ (f x)).mul (MvPolynomial.isHomogeneous_X F x)

theorem coeff_linearPart_single {F σ : Type*} [CommSemiring F] (f : σ →₀ F) (x : σ) :
    (f.sum fun y a ↦ MvPolynomial.C a * MvPolynomial.X y).coeff (Finsupp.single x 1) = f x := by
  classical
  rw [Finsupp.sum, MvPolynomial.coeff_sum]
  have hterm : ∀ y : σ, (MvPolynomial.C (f y) * MvPolynomial.X y).coeff (Finsupp.single x 1) =
      if y = x then f y else 0 := fun y ↦ by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : Finsupp.single y 1 ≠ Finsupp.single x 1 := by
        intro h
        have := congrArg (fun g : σ →₀ ℕ ↦ g y) h
        simp [Finsupp.single_eq_of_ne hyx] at this
      simp [hyx, hne]
  simp_rw [hterm]
  by_cases hx : x ∈ f.support
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro h; exact absurd hx h
  · rw [Finset.sum_eq_zero]
    · symm; exact Finsupp.notMem_support_iff.mp hx
    · intro y hy
      have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
      simp [hyx]

theorem eq_linearPart_of_isHomogeneous_one {F σ : Type*} [CommSemiring F]
    {p : MvPolynomial σ F} (hp : p.IsHomogeneous 1) :
    ∃ f : σ →₀ F, p = f.sum fun x a ↦ MvPolynomial.C a * MvPolynomial.X x := by
  classical
  let f : σ →₀ F := Finsupp.onFinset (p.support.biUnion Finsupp.support)
    (fun x ↦ p.coeff (Finsupp.single x 1)) (fun x hx ↦
      Finset.mem_biUnion.mpr ⟨Finsupp.single x 1, MvPolynomial.mem_support_iff.mpr hx, by simp⟩)
  refine ⟨f, ?_⟩
  ext d
  by_cases hsum : Finsupp.degree d = 1
  · have hsupp : d.support.card = 1 := by
      have hpos : 0 < d.support.card := by
        by_contra h0
        have hemp : d.support = ∅ := Finset.card_eq_zero.mp (by omega)
        have : Finsupp.degree d = 0 := by rw [Finsupp.degree_apply, hemp]; simp
        omega
      by_contra hne
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < d.support.card)
      have hx1 : 1 ≤ d x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
      have hy1 : 1 ≤ d y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
      have hge : d x + d y ≤ Finsupp.degree d := by
        rw [Finsupp.degree_apply]
        calc d x + d y = ∑ z ∈ ({x, y} : Finset σ), d z := (Finset.sum_pair hxy).symm
          _ ≤ ∑ z ∈ d.support, d z :=
              Finset.sum_le_sum_of_subset
                (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      omega
    obtain ⟨x, hxeq⟩ := Finset.card_eq_one.mp hsupp
    have hdx : d x = 1 := by
      rw [Finsupp.degree_apply, hxeq, Finset.sum_singleton] at hsum; exact hsum
    have hd_eq : d = Finsupp.single x 1 := by
      ext y
      by_cases hyx : y = x
      · subst hyx; simp [hdx]
      · rw [Finsupp.single_eq_of_ne hyx]
        have : y ∉ d.support := by rw [hxeq]; simp [hyx]
        exact Finsupp.notMem_support_iff.mp this
    subst hd_eq
    rw [coeff_linearPart_single]
    simp [f]
  · rw [hp.coeff_eq_zero hsum]
    symm
    exact (isHomogeneous_linearPart f).coeff_eq_zero hsum

theorem coeff_mul_homOne_xy {F σ : Type*} [CommRing F]
    {p q : MvPolynomial σ F} (hp : p.IsHomogeneous 1)
    {x y : σ} (hxy : x ≠ y) :
    (p * q).coeff (Finsupp.single x 1 + Finsupp.single y 1) =
      p.coeff (Finsupp.single x 1) * q.coeff (Finsupp.single y 1) +
        p.coeff (Finsupp.single y 1) * q.coeff (Finsupp.single x 1) := by
  classical
  rw [MvPolynomial.coeff_mul]
  let m₁ : (σ →₀ ℕ) × (σ →₀ ℕ) := (Finsupp.single x 1, Finsupp.single y 1)
  let m₂ : (σ →₀ ℕ) × (σ →₀ ℕ) := (Finsupp.single y 1, Finsupp.single x 1)
  have hm12 : m₁ ≠ m₂ := by
    intro h
    have h1 := congrArg (fun z : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ z.1 x) h
    simp [m₁, m₂, Finsupp.single_eq_of_ne hxy] at h1
  have hm1_mem : m₁ ∈ Finset.antidiagonal (Finsupp.single x 1 + Finsupp.single y 1) :=
    Finset.mem_antidiagonal.mpr rfl
  have hm2_mem : m₂ ∈ Finset.antidiagonal (Finsupp.single x 1 + Finsupp.single y 1) :=
    Finset.mem_antidiagonal.mpr (add_comm _ _)
  rw [← Finset.sum_subset (s₁ := ({m₁, m₂} : Finset _))
    (Finset.insert_subset hm1_mem (Finset.singleton_subset_iff.mpr hm2_mem))]
  · rw [Finset.sum_pair hm12]
  · intro ab hab hnot
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha1 : Finsupp.degree ab.1 = 1
    · exfalso
      have hsupp_ne : ab.1.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro h0; rw [h0, map_zero] at ha1; exact one_ne_zero ha1.symm
      obtain ⟨z, hz⟩ := hsupp_ne
      have hz1 : 1 ≤ ab.1 z := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz)
      have hz_le : ab.1 z ≤ (Finsupp.single x 1 + Finsupp.single y 1 : σ →₀ ℕ) z := by
        rw [← hab]; exact Nat.le_add_right _ _
      have hz_xy : z = x ∨ z = y := by
        by_contra h
        push Not at h
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h.1, Finsupp.single_eq_of_ne h.2] at hz_le
        omega
      have hab1_eq : ab.1 = Finsupp.single z 1 := by
        ext w
        by_cases hwz : w = z
        · subst hwz
          have hle : ab.1 w ≤ Finsupp.degree ab.1 :=
            Finset.single_le_sum (f := fun t ↦ ab.1 t) (fun _ _ ↦ Nat.zero_le _) hz
          simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hwz]
          by_contra hw0
          have hw_mem : w ∈ ab.1.support := Finsupp.mem_support_iff.mpr hw0
          have hw1 : 1 ≤ ab.1 w := Nat.pos_of_ne_zero hw0
          have hge : ab.1 z + ab.1 w ≤ Finsupp.degree ab.1 := by
            rw [Finsupp.degree_apply]
            calc ab.1 z + ab.1 w = ∑ t ∈ ({z, w} : Finset σ), ab.1 t :=
                  (Finset.sum_pair (Ne.symm hwz)).symm
              _ ≤ ∑ t ∈ ab.1.support, ab.1 t :=
                  Finset.sum_le_sum_of_subset
                    (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hw_mem))
          omega
      rcases hz_xy with rfl | rfl
      · have hab2 : ab.2 = Finsupp.single y 1 := by
          have := hab; rw [hab1_eq] at this; exact add_left_cancel this
        have heq : ab = m₁ := Prod.ext hab1_eq hab2
        exact hnot (heq ▸ Finset.mem_insert_self m₁ {m₂})
      · have hab2 : ab.2 = Finsupp.single x 1 := by
          have := hab; rw [hab1_eq, add_comm (Finsupp.single x 1)] at this
          exact add_left_cancel this
        have heq : ab = m₂ := Prod.ext hab1_eq hab2
        rw [heq] at hnot
        exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))
    · rw [hp.coeff_eq_zero ha1, zero_mul]

theorem coeff_mul_homOne_xx {F σ : Type*} [CommRing F]
    {p q : MvPolynomial σ F} (hp : p.IsHomogeneous 1) (x : σ) :
    (p * q).coeff (Finsupp.single x 2) =
      p.coeff (Finsupp.single x 1) * q.coeff (Finsupp.single x 1) := by
  classical
  rw [MvPolynomial.coeff_mul]
  let m : (σ →₀ ℕ) × (σ →₀ ℕ) := (Finsupp.single x 1, Finsupp.single x 1)
  have hm_mem : m ∈ Finset.antidiagonal (Finsupp.single x 2) := by
    rw [Finset.mem_antidiagonal]
    ext y
    by_cases hy : y = x
    · subst hy; simp [m]
    · simp [m, Finsupp.single_eq_of_ne hy]
  rw [Finset.sum_eq_single m]
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha1 : Finsupp.degree ab.1 = 1
    · exfalso
      have hsupp_ne : ab.1.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro h0; rw [h0, map_zero] at ha1; exact one_ne_zero ha1.symm
      obtain ⟨z, hz⟩ := hsupp_ne
      have hz1 : 1 ≤ ab.1 z := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz)
      have hz_le : ab.1 z ≤ Finsupp.single x 2 z := by
        rw [← hab]; exact Nat.le_add_right _ _
      have hzx : z = x := by
        by_contra h
        rw [Finsupp.single_eq_of_ne h] at hz_le; omega
      subst hzx
      have hab1 : ab.1 = Finsupp.single z 1 := by
        ext w
        by_cases hwz : w = z
        · subst hwz
          have hle : ab.1 w ≤ Finsupp.degree ab.1 :=
            Finset.single_le_sum (f := fun t ↦ ab.1 t) (fun _ _ ↦ Nat.zero_le _) hz
          simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hwz]
          have hle : ab.1 w ≤ Finsupp.single z 2 w := by
            rw [← hab]; exact Nat.le_add_right _ _
          rw [Finsupp.single_eq_of_ne hwz] at hle; omega
      have hab2 : ab.2 = Finsupp.single z 1 := by
        have h12 : Finsupp.single z 2 = Finsupp.single z 1 + Finsupp.single z 1 := by
          ext w; by_cases hw : w = z <;> simp [hw, Finsupp.single_eq_of_ne]
        rw [hab1, h12] at hab
        exact add_left_cancel hab
      exact hne (Prod.ext hab1 hab2)
    · rw [hp.coeff_eq_zero ha1, zero_mul]
  · intro h; exact absurd hm_mem h

/-- Core nilpotent linear-matrix factorization (works in every characteristic, including char 2):
if `P` is a `2 × 2` matrix of homogeneous degree-1 polynomials with `trace P = 0` and `det P = 0`,
then `P = ℓ • (vecMulVec u v).map C` for a homogeneous degree-1 polynomial `ℓ` and vectors `u, v`
with `dotProduct v u = 0`. -/
private lemma nilpotent_homOne_matrix_factor {F σ : Type*} [Field F]
    {P : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F)}
    (hP_hom : ∀ i j, (P i j).IsHomogeneous 1)
    (htr : P.trace = 0) (hdet : P.det = 0) :
    ∃ (ℓ : MvPolynomial σ F) (u v : Fin 2 → F),
      ℓ.IsHomogeneous 1 ∧ dotProduct v u = 0 ∧
      P = ℓ • (Matrix.vecMulVec u v).map MvPolynomial.C := by
  have hd : P 1 1 = -P 0 0 := by
    have h : P 0 0 + P 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    exact eq_neg_of_add_eq_zero_right h
  have hsq : P 0 0 * P 0 0 + P 0 1 * P 1 0 = 0 := by
    have h : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 0 := by
      simpa [Matrix.det_fin_two] using hdet
    rw [hd] at h
    linear_combination -h
  by_cases hb : P 0 1 = 0
  · have ha : P 0 0 = 0 := by
      rw [hb, zero_mul, add_zero] at hsq
      exact mul_self_eq_zero.mp hsq
    refine ⟨P 1 0, ![0, 1], ![1, 0], hP_hom 1 0, by simp [dotProduct, Fin.sum_univ_two], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hd]
  · have hne0 : ∃ x₀ : σ, (P 0 1).coeff (Finsupp.single x₀ 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hb
      obtain ⟨f, hf⟩ := eq_linearPart_of_isHomogeneous_one (hP_hom 0 1)
      rw [hf]
      have hf0 : f = 0 := by
        ext x
        have := hall x
        rwa [hf, coeff_linearPart_single] at this
      simp [hf0]
    obtain ⟨x₀, hx₀⟩ := hne0
    let a := P 0 0
    let b := P 0 1
    let c := P 1 0
    let α : F := a.coeff (Finsupp.single x₀ 1) / b.coeff (Finsupp.single x₀ 1)
    let γ : F := c.coeff (Finsupp.single x₀ 1) / b.coeff (Finsupp.single x₀ 1)
    have hγ : γ = -(α ^ 2) := by
      have hc0 := congrArg (fun p : MvPolynomial σ F ↦ p.coeff (Finsupp.single x₀ 2)) hsq
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
        Finsupp.zero_apply] at hc0
      rw [coeff_mul_homOne_xx (hP_hom 0 0) x₀, coeff_mul_homOne_xx (hP_hom 0 1) x₀] at hc0
      dsimp only [α, γ, a, b, c]
      field_simp [hx₀]
      linear_combination hc0
    let a' : MvPolynomial σ F := a - MvPolynomial.C α * b
    let c' : MvPolynomial σ F := c - MvPolynomial.C γ * b
    let d' : MvPolynomial σ F := c' + MvPolynomial.C (2 * α) * a'
    have hmul_hom : ∀ (k : F) {p : MvPolynomial σ F}, p.IsHomogeneous 1 →
        (MvPolynomial.C k * p).IsHomogeneous 1 := fun k p hp ↦ by
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C σ k).mul hp
    have ha'_hom : a'.IsHomogeneous 1 := (hP_hom 0 0).sub (hmul_hom α (hP_hom 0 1))
    have hc'_hom : c'.IsHomogeneous 1 := (hP_hom 1 0).sub (hmul_hom γ (hP_hom 0 1))
    have hd'_hom : d'.IsHomogeneous 1 := hc'_hom.add (hmul_hom (2 * α) ha'_hom)
    have ha'_x0 : a'.coeff (Finsupp.single x₀ 1) = 0 := by
      dsimp only [a', α]
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul]
      rw [div_mul_cancel₀ _ hx₀, sub_self]
    have hc'_x0 : c'.coeff (Finsupp.single x₀ 1) = 0 := by
      dsimp only [c', γ]
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul]
      rw [div_mul_cancel₀ _ hx₀, sub_self]
    have hd'_x0 : d'.coeff (Finsupp.single x₀ 1) = 0 := by
      dsimp only [d']
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, hc'_x0,
        ha'_x0, mul_zero, add_zero]
    have hrel : a' * a' + b * d' = 0 := by
      have ha_eq : a = a' + MvPolynomial.C α * b := by simp [a']
      have hc_eq : c = c' - MvPolynomial.C (α ^ 2) * b := by
        simp [c', hγ, map_neg, sub_eq_add_neg]
      have hsq' : a * a + b * c = 0 := hsq
      rw [ha_eq, hc_eq, map_pow] at hsq'
      have h2 : MvPolynomial.C (2 * α) = (2 : MvPolynomial σ F) * MvPolynomial.C α := by
        rw [map_mul, map_ofNat]
      dsimp only [d']
      rw [h2]
      linear_combination hsq'
    have hd'_zero : d' = 0 := by
      obtain ⟨fd, hfd⟩ := eq_linearPart_of_isHomogeneous_one hd'_hom
      rw [hfd]
      suffices fd = 0 by simp [this]
      ext y
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hyx : y = x₀
      · subst hyx; rw [← coeff_linearPart_single fd y, ← hfd]; exact hd'_x0
      · have hxy : x₀ ≠ y := Ne.symm hyx
        have hc_xy := congrArg
          (fun p : MvPolynomial σ F ↦ p.coeff (Finsupp.single x₀ 1 + Finsupp.single y 1)) hrel
        simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
          Finsupp.zero_apply] at hc_xy
        rw [coeff_mul_homOne_xy ha'_hom hxy, coeff_mul_homOne_xy (hP_hom 0 1) hxy,
          ha'_x0, hd'_x0] at hc_xy
        simp only [zero_mul, mul_zero, add_zero, zero_add] at hc_xy
        have hdy : d'.coeff (Finsupp.single y 1) = 0 := (mul_eq_zero.mp hc_xy).resolve_left hx₀
        rwa [hfd, coeff_linearPart_single] at hdy
    have ha'_zero : a' = 0 := by
      rw [hd'_zero, mul_zero, add_zero] at hrel
      exact mul_self_eq_zero.mp hrel
    have hc'_zero : c' = 0 := by
      simpa [d', ha'_zero] using hd'_zero
    have ha_eq : P 0 0 = MvPolynomial.C α * P 0 1 := sub_eq_zero.mp ha'_zero
    have hc_eq : P 1 0 = MvPolynomial.C (-(α ^ 2)) * P 0 1 := by
      rw [← hγ]; exact sub_eq_zero.mp hc'_zero
    refine ⟨P 0 1, ![1, -α], ![α, 1], hP_hom 0 1, by simp [dotProduct, Fin.sum_univ_two], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ha_eq, hc_eq, hd, mul_comm, sq, map_neg, map_mul]

/-- Every `IsIndg` matrix factors as `A₀.map C * (1 + ℓ • (vecMulVec u v).map C)` with
`A₀` invertible, `ℓ` homogeneous of degree 1, and `dotProduct v u = 0`. -/
private lemma isIndg_factor {F σ : Type*} [Field F]
    {M : Matrix (Fin 2) (Fin 2) (AffineForm F σ)} (hM : IsIndg M) :
    ∃ (A₀ : Matrix (Fin 2) (Fin 2) F) (ℓ : MvPolynomial σ F) (u v : Fin 2 → F),
      IsUnit A₀.det ∧ ℓ.IsHomogeneous 1 ∧ dotProduct v u = 0 ∧
      LayeredABP.layerMatrix M =
        A₀.map MvPolynomial.C * (1 + ℓ • (Matrix.vecMulVec u v).map MvPolynomial.C) := by
  obtain ⟨c, hc, hdet⟩ := hM
  let A₀ : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ (M i j).const
  let N : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F) :=
    Matrix.of fun i j ↦ (M i j).linear.sum fun x a ↦ MvPolynomial.C a * MvPolynomial.X x
  have hdecomp : LayeredABP.layerMatrix M = A₀.map MvPolynomial.C + N := by
    ext i j
    simp [LayeredABP.layerMatrix_apply, A₀, N,
      AffineForm.toMvPolynomial_mk (M i j).const (M i j).linear]
  have hA0_det : A₀.det = c := by
    have hev := congrArg (MvPolynomial.eval (0 : σ → F)) hdet
    rw [MvPolynomial.eval_C, RingHom.map_det (MvPolynomial.eval (0 : σ → F))] at hev
    have hmap : (MvPolynomial.eval (0 : σ → F)).mapMatrix (LayeredABP.layerMatrix M) = A₀ := by
      ext i j
      simp [LayeredABP.layerMatrix_apply, A₀,
        AffineForm.toMvPolynomial_mk (M i j).const (M i j).linear, Finsupp.sum, map_sum]
    rw [hmap] at hev
    exact hev
  have hunit : IsUnit A₀.det := hA0_det ▸ hc.isUnit
  let P : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F) := A₀⁻¹.map MvPolynomial.C * N
  have hmul : A₀.map MvPolynomial.C * (1 + P) = LayeredABP.layerMatrix M := by
    rw [mul_add, mul_one, hdecomp, ← Matrix.mul_assoc, ← Matrix.map_mul,
      Matrix.mul_nonsing_inv A₀ hunit, Matrix.map_one MvPolynomial.C (map_zero _) (map_one _),
      Matrix.one_mul]
  have hP_hom : ∀ i j, (P i j).IsHomogeneous 1 := fun i j ↦ by
    simp only [P, Matrix.mul_apply, Matrix.map_apply, N, Matrix.of_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ ↦ ?_
    simpa [zero_add] using
      (MvPolynomial.isHomogeneous_C σ (A₀⁻¹ i r)).mul (isHomogeneous_linearPart (M r j).linear)
  have hdet1 : (1 + P).det = 1 := by
    have h1 : MvPolynomial.C c = MvPolynomial.C c * (1 + P).det := by
      calc MvPolynomial.C c = (LayeredABP.layerMatrix M).det := hdet.symm
        _ = (A₀.map MvPolynomial.C * (1 + P)).det := by rw [hmul]
        _ = (A₀.map MvPolynomial.C).det * (1 + P).det := Matrix.det_mul _ _
        _ = MvPolynomial.C A₀.det * (1 + P).det := by
            rw [RingHom.map_det (MvPolynomial.C : F →+* MvPolynomial σ F)]; rfl
        _ = MvPolynomial.C c * (1 + P).det := by rw [hA0_det]
    have hCunit : IsUnit (MvPolynomial.C c : MvPolynomial σ F) :=
      (hc.isUnit).map (MvPolynomial.C : F →+* MvPolynomial σ F)
    exact hCunit.mul_left_cancel (by rw [mul_one]; exact h1.symm)
  have htr_det : P.trace + P.det = 0 := by
    have h : (1 + P).det = 1 + P.trace + P.det := by
      simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]; ring
    rw [h] at hdet1
    linear_combination hdet1
  have htr_hom : P.trace.IsHomogeneous 1 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    exact (hP_hom 0 0).add (hP_hom 1 1)
  have hdet_hom : P.det.IsHomogeneous 2 := by
    simp only [Matrix.det_fin_two]
    exact ((hP_hom 0 0).mul (hP_hom 1 1)).sub ((hP_hom 0 1).mul (hP_hom 1 0))
  have htr0 : P.trace = 0 := by
    have hhc := congrArg (MvPolynomial.homogeneousComponent 1) htr_det
    rw [map_add, map_zero, homogeneousComponent_eq_self_of_isHomogeneous htr_hom,
      homogeneousComponent_eq_zero_of_isHomogeneous_ne (by decide : 1 ≠ 2) hdet_hom,
      add_zero] at hhc
    exact hhc
  have hdet0 : P.det = 0 := by
    rw [htr0, zero_add] at htr_det; exact htr_det
  obtain ⟨ℓ, u, v, hℓ, huv, hPeq⟩ := nilpotent_homOne_matrix_factor hP_hom htr0 hdet0
  exact ⟨A₀, ℓ, u, v, hunit, hℓ, huv, by rw [← hmul, hPeq]⟩

private lemma vecMulVec_mul_vecMulVec {R : Type*} [CommSemiring R] {k : ℕ}
    (u₁ v₁ u₂ v₂ : Fin k → R) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ =
      dotProduct v₁ u₂ • Matrix.vecMulVec u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma ortho_fin2_proportional {F : Type*} [Field F] {v u₁ u₂ : Fin 2 → F}
    (hv : v ≠ 0) (hu₁ : u₁ ≠ 0) (h1 : dotProduct v u₁ = 0) (h2 : dotProduct v u₂ = 0) :
    ∃ α : F, u₂ = α • u₁ := by
  have h1' : v 0 * u₁ 0 + v 1 * u₁ 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using h1
  have h2' : v 0 * u₂ 0 + v 1 * u₂ 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using h2
  have hcross : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := by
    by_cases hv0 : v 0 ≠ 0
    · apply mul_left_cancel₀ hv0
      linear_combination u₂ 1 * h1' - u₁ 1 * h2'
    · push Not at hv0
      have hv1 : v 1 ≠ 0 := by
        intro h; apply hv; funext i; fin_cases i <;> assumption
      apply mul_left_cancel₀ hv1
      linear_combination -u₂ 0 * h1' + u₁ 0 * h2'
  by_cases hu0 : u₁ 0 ≠ 0
  · refine ⟨u₂ 0 / u₁ 0, ?_⟩
    funext i; fin_cases i
    · change u₂ 0 = (u₂ 0 / u₁ 0) * u₁ 0; field_simp [hu0]
    · change u₂ 1 = (u₂ 0 / u₁ 0) * u₁ 1; field_simp [hu0]; linear_combination hcross
  · push Not at hu0
    have hu1 : u₁ 1 ≠ 0 := by
      intro h; apply hu₁; funext i; fin_cases i <;> assumption
    refine ⟨u₂ 1 / u₁ 1, ?_⟩
    funext i; fin_cases i
    · change u₂ 0 = (u₂ 1 / u₁ 1) * u₁ 0
      rw [hu0, mul_zero]
      rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hcross
      exact (mul_eq_zero.mp hcross).resolve_left hu1
    · change u₂ 1 = (u₂ 1 / u₁ 1) * u₁ 1; field_simp [hu1]

private noncomputable def elemFactor {F σ : Type*} [CommRing F]
    (t : MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F)) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial σ F) :=
  1 + t.1 • (Matrix.vecMulVec t.2.1 t.2.2).map MvPolynomial.C

private lemma elemFactor_mul_constMat {F σ : Type*} [Field F]
    (t : MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F))
    {A : Matrix (Fin 2) (Fin 2) F} (hA : IsUnit A.det) :
    elemFactor t * A.map MvPolynomial.C =
      A.map MvPolynomial.C *
        elemFactor (t.1, A⁻¹.mulVec t.2.1, Aᵀ.mulVec t.2.2) := by
  simp only [elemFactor, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul]
  congr 2
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  congr 1
  have hmul : A * Matrix.vecMulVec (A⁻¹.mulVec t.2.1) (Aᵀ.mulVec t.2.2) =
      Matrix.vecMulVec t.2.1 t.2.2 * A := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    have hleft : (∑ r : Fin 2, A i r * (∑ s : Fin 2, A⁻¹ r s * t.2.1 s)) = t.2.1 i := by
      have h1 : (A * A⁻¹).mulVec t.2.1 i = t.2.1 i := by
        rw [Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec] at h1
      exact h1
    calc ∑ r : Fin 2,
            A i r * ((∑ s : Fin 2, A⁻¹ r s * t.2.1 s) * (∑ k : Fin 2, A k j * t.2.2 k))
        = (∑ r : Fin 2, A i r * (∑ s : Fin 2, A⁻¹ r s * t.2.1 s)) *
            (∑ k : Fin 2, A k j * t.2.2 k) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = t.2.1 i * ∑ k : Fin 2, A k j * t.2.2 k := by rw [hleft]
      _ = ∑ k : Fin 2, t.2.1 i * t.2.2 k * A k j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  exact hmul.symm

private lemma dotProduct_conj_eq {F : Type*} [Field F] {A : Matrix (Fin 2) (Fin 2) F}
    (hA : IsUnit A.det) (u v : Fin 2 → F) :
    dotProduct (Aᵀ.mulVec v) (A⁻¹.mulVec u) = dotProduct v u := by
  calc dotProduct (Aᵀ.mulVec v) (A⁻¹.mulVec u)
      = dotProduct v (A.mulVec (A⁻¹.mulVec u)) := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    _ = dotProduct v ((A * A⁻¹).mulVec u) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct v u := by rw [Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]

private lemma matProd_isIndg_normalForm {F σ : Type*} [Field F] :
    ∀ {m : ℕ} (M : Fin m → Matrix (Fin 2) (Fin 2) (AffineForm F σ)),
      (∀ l, IsIndg (M l)) →
      ∃ (G : Matrix (Fin 2) (Fin 2) F)
        (L : List (MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F))),
        IsUnit G.det ∧
        (∀ t ∈ L, t.1.IsHomogeneous 1 ∧ dotProduct t.2.2 t.2.1 = 0) ∧
        LayeredABP.matProd (fun l ↦ LayeredABP.layerMatrix (M l)) =
          G.map MvPolynomial.C * (L.map elemFactor).prod
  | 0, _, _ =>
      ⟨1, [], by simp, by simp, by
        simp [Matrix.map_one MvPolynomial.C (map_zero _) (map_one _)]⟩
  | m + 1, M, hM => by
      obtain ⟨A₀, ℓ, u, v, hA₀, hℓ, huv, hM0⟩ := isIndg_factor (hM 0)
      obtain ⟨G, L, hG, hL, hrest⟩ :=
        matProd_isIndg_normalForm (fun l : Fin m ↦ M l.succ) (fun l ↦ hM l.succ)
      refine ⟨A₀ * G, (ℓ, G⁻¹.mulVec u, Gᵀ.mulVec v) :: L, ?_, ?_, ?_⟩
      · rw [Matrix.det_mul]; exact hA₀.mul hG
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | htL
        · exact ⟨hℓ, by rw [dotProduct_conj_eq hG, huv]⟩
        · exact hL t htL
      · rw [LayeredABP.matProd_succ, hM0, hrest, List.map_cons, List.prod_cons, Matrix.map_mul]
        have hstep :
            (1 + ℓ • (Matrix.vecMulVec u v).map MvPolynomial.C) * G.map MvPolynomial.C =
              G.map MvPolynomial.C * elemFactor (ℓ, G⁻¹.mulVec u, Gᵀ.mulVec v) :=
          elemFactor_mul_constMat (ℓ, u, v) hG
        calc A₀.map MvPolynomial.C * (1 + ℓ • (Matrix.vecMulVec u v).map MvPolynomial.C) *
                (G.map MvPolynomial.C * (L.map elemFactor).prod)
            = A₀.map MvPolynomial.C *
                ((1 + ℓ • (Matrix.vecMulVec u v).map MvPolynomial.C) * G.map MvPolynomial.C) *
                (L.map elemFactor).prod := by simp [Matrix.mul_assoc]
          _ = A₀.map MvPolynomial.C *
                (G.map MvPolynomial.C * elemFactor (ℓ, G⁻¹.mulVec u, Gᵀ.mulVec v)) *
                (L.map elemFactor).prod := by rw [hstep]
          _ = A₀.map MvPolynomial.C * G.map MvPolynomial.C *
                (elemFactor (ℓ, G⁻¹.mulVec u, Gᵀ.mulVec v) * (L.map elemFactor).prod) := by
              simp [Matrix.mul_assoc]

private noncomputable def evalChain {F σ : Type*} [CommRing F]
    (s₀ t₀ : Fin 2 → F) (L : List (MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F))) :
    MvPolynomial σ F :=
  dotProduct (MvPolynomial.C ∘ s₀) (((L.map elemFactor).prod).mulVec (MvPolynomial.C ∘ t₀))

private lemma list_split_at {α : Type*} :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length),
      l = l.take i ++ l.get ⟨i, hi⟩ :: l.drop (i + 1)
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, hi => by
      have hi' : i < xs.length := by simp at hi; omega
      have h := congrArg (x :: ·) (list_split_at xs i hi')
      exact h

private lemma prod_elemFactor_split {F σ : Type*} [CommRing F] :
    ∀ (L : List (MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F))),
      (∀ t ∈ L, t.1.IsHomogeneous 1) →
      ∃ R : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F),
        (∀ i j, L.length = 0 → R i j = 0) ∧
        (∀ i j, 0 < L.length → (R i j).totalDegree < L.length) ∧
        (L.map elemFactor).prod =
          (L.map Prod.fst).prod •
            ((L.map fun t ↦ Matrix.vecMulVec t.2.1 t.2.2).prod).map MvPolynomial.C + R
  | [], _ =>
      ⟨0, fun _ _ _ ↦ rfl, fun _ _ h ↦ by simp at h, by
        simp [Matrix.map_one MvPolynomial.C (map_zero _) (map_one _)]⟩
  | t :: rest, hhom => by
      obtain ⟨R, hR0, hRlt, hprod⟩ :=
        prod_elemFactor_split rest (fun x hx ↦ hhom x (List.mem_cons_of_mem _ hx))
      have ht_deg : t.1.totalDegree ≤ 1 :=
        totalDegree_le_of_isHomogeneous (hhom t List.mem_cons_self)
      have hrest_prod_deg : (rest.map Prod.fst).prod.totalDegree ≤ rest.length := by
        have : ∀ (K : List (MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F))),
            (∀ x ∈ K, x.1.IsHomogeneous 1) → (K.map Prod.fst).prod.totalDegree ≤ K.length := by
          intro K
          induction K with
          | nil => intro _; simp
          | cons a as iha =>
            intro ha
            rw [List.map_cons, List.prod_cons, List.length_cons]
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have h1 := totalDegree_le_of_isHomogeneous (ha a List.mem_cons_self)
            have h2 := iha (fun x hx ↦ ha x (List.mem_cons_of_mem _ hx))
            omega
        exact this rest (fun x hx ↦ hhom x (List.mem_cons_of_mem _ hx))
      let Mrest : Matrix (Fin 2) (Fin 2) F := (rest.map fun x ↦ Matrix.vecMulVec x.2.1 x.2.2).prod
      let R' : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F) :=
        (rest.map Prod.fst).prod • Mrest.map (MvPolynomial.C (σ := σ)) + R +
          t.1 • ((Matrix.vecMulVec t.2.1 t.2.2).map (MvPolynomial.C (σ := σ)) * R)
      refine ⟨R', fun _ _ h ↦ by simp at h, fun i j _ ↦ ?_, ?_⟩
      · have hdeg1 :
            (((rest.map Prod.fst).prod • Mrest.map (MvPolynomial.C (σ := σ))) i j).totalDegree <
              (t :: rest).length := by
          simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, List.length_cons]
          refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
          rw [MvPolynomial.totalDegree_C, add_zero]; omega
        have hdeg2 : (R i j).totalDegree < (t :: rest).length := by
          rw [List.length_cons]
          by_cases hlen : rest.length = 0
          · rw [hR0 i j hlen]; simp
          · exact (hRlt i j (Nat.pos_of_ne_zero hlen)).trans (Nat.lt_succ_self _)
        have hdeg3 :
            ((t.1 • ((Matrix.vecMulVec t.2.1 t.2.2).map (MvPolynomial.C (σ :=
              σ)) * R)) i j).totalDegree <
              (t :: rest).length := by
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul,
            List.length_cons]
          by_cases hlen : rest.length = 0
          · have hzero :
                ∑ k : Fin 2, MvPolynomial.C (Matrix.vecMulVec t.2.1 t.2.2 i k) * R k j = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by rw [hR0 k j hlen, mul_zero]
            rw [hzero, mul_zero, MvPolynomial.totalDegree_zero]; omega
          · refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
            have hsum_lt : (∑ k : Fin 2,
                MvPolynomial.C (Matrix.vecMulVec t.2.1 t.2.2 i k) * R k j).totalDegree <
                  rest.length := by
              refine (MvPolynomial.totalDegree_finsetSum_le (s := Finset.univ)
                (d := rest.length - 1) fun k _ ↦ ?_).trans_lt (by omega)
              refine (MvPolynomial.totalDegree_mul _ _).trans ?_
              rw [MvPolynomial.totalDegree_C, zero_add]
              have := hRlt k j (Nat.pos_of_ne_zero hlen)
              omega
            omega
        dsimp only [R']
        exact (MvPolynomial.totalDegree_add _ _).trans_lt
          (max_lt ((MvPolynomial.totalDegree_add _ _).trans_lt (max_lt hdeg1 hdeg2)) hdeg3)
      · rw [List.map_cons, List.prod_cons, hprod, List.map_cons, List.prod_cons,
          List.map_cons, List.prod_cons, Matrix.map_mul]
        dsimp only [elemFactor, R', Mrest]
        rw [add_mul, one_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.smul_mul]
        abel

private lemma prod_vecMulVec_chain {F σ : Type*} [Field F] :
    ∀ (L : List (MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F)))
      (hL : L ≠ []),
      (∀ i (hi : i + 1 < L.length),
        dotProduct (L.get ⟨i, by omega⟩).2.2 (L.get ⟨i + 1, hi⟩).2.1 ≠ 0) →
      ∃ c : F, c ≠ 0 ∧
        (L.map fun t ↦ Matrix.vecMulVec t.2.1 t.2.2).prod =
          c • Matrix.vecMulVec (L.head hL).2.1 (L.getLast hL).2.2
  | [], hL, _ => absurd rfl hL
  | [_], _, _ => ⟨1, one_ne_zero, by simp⟩
  | t₁ :: t₂ :: rest, _, hadj => by
      have hadj' : ∀ i (hi : i + 1 < (t₂ :: rest).length),
          dotProduct ((t₂ :: rest).get ⟨i, by omega⟩).2.2
            ((t₂ :: rest).get ⟨i + 1, hi⟩).2.1 ≠ 0 := fun i hi ↦ by
        simpa using hadj (i + 1) (by simpa using hi)
      obtain ⟨c, hc, hprod⟩ := prod_vecMulVec_chain (t₂ :: rest) (List.cons_ne_nil _ _) hadj'
      have h0 : dotProduct t₁.2.2 t₂.2.1 ≠ 0 := by simpa using hadj 0 (by simp)
      refine ⟨dotProduct t₁.2.2 t₂.2.1 * c, mul_ne_zero h0 hc, ?_⟩
      rw [List.map_cons, List.prod_cons, hprod, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
        smul_smul, mul_comm c]
      rfl

private lemma list_prod_ne_zero_of_forall {R : Type*} [Semiring R] [NoZeroDivisors R] [Nontrivial R]
    :
    ∀ (l : List R), (∀ x ∈ l, x ≠ 0) → l.prod ≠ 0
  | [], _ => one_ne_zero
  | a :: as, h => by
      rw [List.prod_cons]
      exact mul_ne_zero (h a List.mem_cons_self)
        (list_prod_ne_zero_of_forall as fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

private lemma topHomogeneousPart_evalChain_prod_affine {F σ : Type*} [Field F] :
    ∀ (n : ℕ) (s₀ t₀ : Fin 2 → F) (L : List (MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F))),
      L.length ≤ n →
      (∀ t ∈ L, t.1.IsHomogeneous 1 ∧ dotProduct t.2.2 t.2.1 = 0) →
      ∃ fs : List (AffineForm F σ),
        topHomogeneousPart (evalChain s₀ t₀ L) = (fs.map AffineForm.toMvPolynomial).prod
  | n, s₀, t₀, L, hlen, hL => by
      match L with
      | [] =>
          refine ⟨[affineConst (dotProduct s₀ t₀)], ?_⟩
          have hev :
              evalChain s₀ t₀ ([] : List (MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F))) =
                MvPolynomial.C (dotProduct s₀ t₀) := by
            simp [evalChain, dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_add, map_mul]
          rw [hev, topHomogeneousPart, MvPolynomial.totalDegree_C,
            homogeneousComponent_eq_self_of_isHomogeneous (MvPolynomial.isHomogeneous_C σ _)]
          simp
      | a :: rest =>
          cases n with
          | zero => simp at hlen
          | succ n =>
            have hlen' : rest.length ≤ n := by simpa using hlen
            by_cases htriv : ∃ i : Fin (a :: rest).length,
                ((a :: rest).get i).1 = 0 ∨ ((a :: rest).get i).2.1 = 0 ∨
                  ((a :: rest).get i).2.2 = 0
            · obtain ⟨i, hi⟩ := htriv
              let L' := (a :: rest).eraseIdx i.val
              have hsplit : a :: rest = (a :: rest).take i.val ++
                  (a :: rest).get i :: (a :: rest).drop (i.val + 1) :=
                list_split_at (a :: rest) i.val i.isLt
              have hL'_eq : L' = (a :: rest).take i.val ++ (a :: rest).drop (i.val + 1) :=
                List.eraseIdx_eq_take_drop_succ _ _
              have helem1 : elemFactor ((a :: rest).get i) = 1 := by
                rcases hi with h0 | hu | hv
                · rw [elemFactor, h0, zero_smul, add_zero]
                · rw [elemFactor, hu]
                  have hz : (Matrix.vecMulVec (0 : Fin 2 → F) ((a :: rest).get i).2.2).map
                      (MvPolynomial.C (σ := σ)) = 0 := by
                    ext r c; simp
                  rw [hz, smul_zero, add_zero]
                · rw [elemFactor, hv]
                  have hz : (Matrix.vecMulVec ((a :: rest).get i).2.1 (0 : Fin 2 → F)).map
                      (MvPolynomial.C (σ := σ)) = 0 := by
                    ext r c; simp
                  rw [hz, smul_zero, add_zero]
              have hprod_eq : ((a :: rest).map elemFactor).prod = (L'.map elemFactor).prod := by
                conv_lhs => rw [hsplit]
                rw [hL'_eq, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
                  helem1, one_mul, List.map_append, List.prod_append]
              have hev_eq : evalChain s₀ t₀ (a :: rest) = evalChain s₀ t₀ L' := by
                simp only [evalChain, hprod_eq]
              rw [hev_eq]
              refine topHomogeneousPart_evalChain_prod_affine n s₀ t₀ L' ?_ ?_
              · rw [List.length_eraseIdx_of_lt i.isLt]
                simp only [List.length_cons] at hlen ⊢; omega
              · intro x hx; exact hL x (List.mem_of_mem_eraseIdx hx)
            push Not at htriv
            by_cases hhead : dotProduct s₀ a.2.1 = 0
            · have hev_eq : evalChain s₀ t₀ (a :: rest) = evalChain s₀ t₀ rest := by
                simp only [evalChain, List.map_cons, List.prod_cons, elemFactor,
                  ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
                  Matrix.smul_mulVec]
                rw [dotProduct_add, dotProduct_smul]
                suffices dotProduct (MvPolynomial.C ∘ s₀)
                    (((Matrix.vecMulVec a.2.1 a.2.2).map MvPolynomial.C).mulVec
                      ((rest.map elemFactor).prod.mulVec (MvPolynomial.C ∘ t₀))) = 0 by
                  rw [this, smul_zero, add_zero]
                generalize ((rest.map elemFactor).prod.mulVec (MvPolynomial.C ∘ t₀)) = w
                have hs : MvPolynomial.C (dotProduct s₀ a.2.1) = (0 : MvPolynomial σ F) := by
                  rw [hhead, map_zero]
                simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.vecMulVec_apply,
                  Function.comp_apply, Fin.sum_univ_two, map_add, map_mul] at hs ⊢
                linear_combination (MvPolynomial.C (a.2.2 0) * w 0 +
                  MvPolynomial.C (a.2.2 1) * w 1) * hs
              rw [hev_eq]
              exact topHomogeneousPart_evalChain_prod_affine n s₀ t₀ rest hlen'
                (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
            by_cases hlast : dotProduct ((a :: rest).getLast (List.cons_ne_nil _ _)).2.2 t₀ = 0
            · let L' := (a :: rest).dropLast
              let b := (a :: rest).getLast (List.cons_ne_nil _ _)
              have hsplit : a :: rest = L' ++ [b] := (List.dropLast_append_getLast _).symm
              have hev_eq : evalChain s₀ t₀ (a :: rest) = evalChain s₀ t₀ L' := by
                simp only [evalChain]
                conv_lhs => rw [hsplit]
                rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
                  ← Matrix.mulVec_mulVec]
                have hmv : (elemFactor b).mulVec (MvPolynomial.C ∘ t₀) = MvPolynomial.C ∘ t₀ := by
                  simp only [elemFactor, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
                  suffices ((Matrix.vecMulVec b.2.1 b.2.2).map MvPolynomial.C).mulVec
                      (MvPolynomial.C ∘ t₀) = 0 by
                    rw [this, smul_zero, add_zero]
                  have ht : MvPolynomial.C (dotProduct b.2.2 t₀) = (0 : MvPolynomial σ F) := by
                    rw [hlast, map_zero]
                  funext i
                  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.vecMulVec_apply,
                    Function.comp_apply, Pi.zero_apply, Fin.sum_univ_two, map_add, map_mul] at ht ⊢
                  linear_combination MvPolynomial.C (b.2.1 i) * ht
                rw [hmv]
              rw [hev_eq]
              refine topHomogeneousPart_evalChain_prod_affine n s₀ t₀ L' ?_ ?_
              · rw [List.length_dropLast]; simp only [List.length_cons] at hlen ⊢; omega
              · intro x hx; exact hL x (List.dropLast_subset _ hx)
            by_cases hadj : ∃ (i : ℕ) (hi : i + 1 < (a :: rest).length),
                dotProduct ((a :: rest).get ⟨i, by omega⟩).2.2
                  ((a :: rest).get ⟨i + 1, hi⟩).2.1 = 0
            · obtain ⟨i, hi, hortho⟩ := hadj
              let t₁ := (a :: rest).get ⟨i, by omega⟩
              let t₂ := (a :: rest).get ⟨i + 1, hi⟩
              have ht₁_mem : t₁ ∈ a :: rest := List.get_mem _ _
              have ht₂_mem : t₂ ∈ a :: rest := List.get_mem _ _
              have hv₁_ne : t₁.2.2 ≠ 0 := (htriv ⟨i, by omega⟩).2.2
              have hu₁_ne : t₁.2.1 ≠ 0 := (htriv ⟨i, by omega⟩).2.1
              obtain ⟨α, hα⟩ := ortho_fin2_proportional hv₁_ne hu₁_ne (hL t₁ ht₁_mem).2 hortho
              have hα' : t₂.2.1 = α • t₁.2.1 := hα
              have hv₂_u₁ : dotProduct t₂.2.2 t₁.2.1 = 0 := by
                have h2 := (hL t₂ ht₂_mem).2
                rw [hα', dotProduct_smul, smul_eq_mul] at h2
                have hα_ne : α ≠ 0 := by
                  intro h0; subst h0; simp only [zero_smul] at hα'
                  exact (htriv ⟨i + 1, hi⟩).2.1 hα'
                exact (mul_eq_zero.mp h2).resolve_left hα_ne
              have hu₁_v₁ : dotProduct t₁.2.1 t₁.2.2 = 0 := by
                rw [dotProduct_comm]; exact (hL t₁ ht₁_mem).2
              have hu₁_v₂ : dotProduct t₁.2.1 t₂.2.2 = 0 := by
                rw [dotProduct_comm]; exact hv₂_u₁
              obtain ⟨β, hβ⟩ := ortho_fin2_proportional hu₁_ne hv₁_ne hu₁_v₁ hu₁_v₂
              let tmerged : MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F) :=
                (t₁.1 + MvPolynomial.C (α * β) * t₂.1, t₁.2.1, t₁.2.2)
              have hmerge_prod : elemFactor t₁ * elemFactor t₂ = elemFactor tmerged := by
                have hN₂ : Matrix.vecMulVec t₂.2.1 t₂.2.2 =
                    (α * β) • Matrix.vecMulVec t₁.2.1 t₁.2.2 := by
                  ext r c
                  simp only [hα', hβ, Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply,
                    smul_eq_mul]
                  ring
                have hN₁_sq :
                    Matrix.vecMulVec t₁.2.1 t₁.2.2 * Matrix.vecMulVec t₁.2.1 t₁.2.2 = 0 := by
                  rw [vecMulVec_mul_vecMulVec, (hL t₁ ht₁_mem).2, zero_smul]
                have hN₁_map_sq :
                    (Matrix.vecMulVec t₁.2.1 t₁.2.2).map (MvPolynomial.C (σ := σ)) *
                      (Matrix.vecMulVec t₁.2.1 t₁.2.2).map (MvPolynomial.C (σ := σ)) = 0 := by
                  rw [← Matrix.map_mul, hN₁_sq]
                  ext r c; simp
                simp only [elemFactor, hN₂, tmerged]
                have hmap_smul :
                    ((α * β) • Matrix.vecMulVec t₁.2.1 t₁.2.2).map (MvPolynomial.C (σ := σ)) =
                      MvPolynomial.C (σ := σ) (α * β) •
                        (Matrix.vecMulVec t₁.2.1 t₁.2.2).map (MvPolynomial.C (σ := σ)) := by
                  ext r c; simp [map_mul]
                rw [hmap_smul, smul_smul, add_mul, mul_add, mul_add, one_mul, mul_one]
                simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, hN₁_map_sq, smul_zero,
                  add_zero]
                rw [add_assoc, ← add_smul]
                congr 2; ring
              let L' := (a :: rest).take i ++ tmerged :: (a :: rest).drop (i + 2)
              have hsplit : a :: rest =
                  (a :: rest).take i ++ t₁ :: t₂ :: (a :: rest).drop (i + 2) := by
                have h1 := list_split_at (a :: rest) i (by omega)
                have h2 : (a :: rest).drop (i + 1) = t₂ :: (a :: rest).drop (i + 2) := by
                  have := List.drop_eq_getElem_cons (l := a :: rest) (i := i + 1) hi
                  simp [t₂, this]
                rw [h2] at h1
                exact h1
              have hev_eq : evalChain s₀ t₀ (a :: rest) = evalChain s₀ t₀ L' := by
                simp only [evalChain]
                conv_lhs => rw [hsplit]
                simp only [L', List.map_append, List.map_cons, List.prod_append, List.prod_cons,
                  ← Matrix.mul_assoc]
                rw [Matrix.mul_assoc ((List.take i (a :: rest)).map elemFactor).prod, hmerge_prod]
              rw [hev_eq]
              refine topHomogeneousPart_evalChain_prod_affine n s₀ t₀ L' ?_ ?_
              · simp only [L', List.length_append, List.length_cons, List.length_take,
                  List.length_drop]
                simp only [List.length_cons] at hlen hi ⊢
                omega
              · intro x hx
                simp only [L', List.mem_append, List.mem_cons] at hx
                rcases hx with hx1 | rfl | hx2
                · exact hL x (List.mem_of_mem_take hx1)
                · have hmul_hom : (MvPolynomial.C (α * β) * t₂.1).IsHomogeneous 1 := by
                    simpa [zero_add] using
                      (MvPolynomial.isHomogeneous_C σ (α * β)).mul (hL t₂ ht₂_mem).1
                  exact ⟨(hL t₁ ht₁_mem).1.add hmul_hom, (hL t₁ ht₁_mem).2⟩
                · exact hL x (List.mem_of_mem_drop hx2)
            push Not at hadj
            obtain ⟨c_chain, hc_chain, hchain⟩ :=
              prod_vecMulVec_chain (a :: rest) (List.cons_ne_nil _ _) hadj
            obtain ⟨R, _, hRlt, hprod_split⟩ :=
              prod_elemFactor_split (a :: rest) (fun x hx ↦ (hL x hx).1)
            let c_top : F := c_chain * dotProduct s₀ a.2.1 *
              dotProduct ((a :: rest).getLast (List.cons_ne_nil _ _)).2.2 t₀
            have hc_top : c_top ≠ 0 := mul_ne_zero (mul_ne_zero hc_chain hhead) hlast
            let P_top : MvPolynomial σ F :=
              MvPolynomial.C c_top * ((a :: rest).map Prod.fst).prod
            let R_poly : MvPolynomial σ F :=
              dotProduct (MvPolynomial.C ∘ s₀) (R.mulVec (MvPolynomial.C ∘ t₀))
            have hev_split : evalChain s₀ t₀ (a :: rest) = P_top + R_poly := by
              simp only [evalChain, hprod_split, hchain, Matrix.add_mulVec, Matrix.smul_mulVec,
                dotProduct_add, dotProduct_smul, R_poly]
              congr 1
              have hscal : dotProduct (MvPolynomial.C (σ := σ) ∘ s₀)
                  (((c_chain • Matrix.vecMulVec a.2.1
                    ((a :: rest).getLast (List.cons_ne_nil _ _)).2.2).map
                      (MvPolynomial.C (σ := σ))).mulVec
                      (MvPolynomial.C (σ := σ) ∘ t₀)) = MvPolynomial.C (σ := σ) c_top := by
                simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.smul_apply,
                  Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul, Fin.sum_univ_two,
                  c_top, map_add, map_mul]
                ring
              rw [List.head_cons, hscal, smul_eq_mul, mul_comm]
            have hP_hom : P_top.IsHomogeneous (a :: rest).length := by
              have hprod_hom : ∀ (K : List (MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F))),
                  (∀ x ∈ K, x.1.IsHomogeneous 1) →
                  (K.map Prod.fst).prod.IsHomogeneous K.length := by
                intro K
                induction K with
                | nil => intro _; simpa using MvPolynomial.isHomogeneous_one σ F
                | cons x xs ihx =>
                  intro hx
                  rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
                  exact (hx x List.mem_cons_self).mul
                    (ihx fun y hy ↦ hx y (List.mem_cons_of_mem _ hy))
              simpa [P_top, zero_add] using
                (MvPolynomial.isHomogeneous_C σ c_top).mul
                  (hprod_hom (a :: rest) (fun x hx ↦ (hL x hx).1))
            have hP_ne : P_top ≠ 0 := by
              refine mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc_top) ?_
              refine list_prod_ne_zero_of_forall _ fun x hx ↦ ?_
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
              exact (htriv i).1
            have hR_lt : R_poly.totalDegree < (a :: rest).length := by
              have hm : 0 < (a :: rest).length := List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
              have hle : R_poly.totalDegree ≤ (a :: rest).length - 1 := by
                simp only [R_poly, dotProduct, Matrix.mulVec, Function.comp_apply]
                refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
                refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                rw [MvPolynomial.totalDegree_C, zero_add]
                refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
                refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                rw [MvPolynomial.totalDegree_C, add_zero]
                have := hRlt i j hm; omega
              omega
            have htop : topHomogeneousPart (evalChain s₀ t₀ (a :: rest)) = P_top := by
              rw [hev_split]; exact topHomogeneousPart_add_of_lt hP_hom hP_ne hR_lt
            have hlist : ∀ (K : List (MvPolynomial σ F × (Fin 2 → F) × (Fin 2 → F))),
                (∀ x ∈ K, x.1.IsHomogeneous 1) →
                ∃ fs : List (AffineForm F σ),
                  (fs.map AffineForm.toMvPolynomial).prod = (K.map Prod.fst).prod := by
              intro K
              induction K with
              | nil => intro _; exact ⟨[], rfl⟩
              | cons x xs ihx =>
                intro hx
                obtain ⟨f, hf⟩ := eq_linearPart_of_isHomogeneous_one (hx x List.mem_cons_self)
                obtain ⟨fs, hfs⟩ := ihx (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy))
                refine ⟨⟨0, f⟩ :: fs, ?_⟩
                simp only [List.map_cons, List.prod_cons, hfs, AffineForm.toMvPolynomial_mk,
                  map_zero, zero_add, hf]
            obtain ⟨fs, hfs⟩ := hlist (a :: rest) (fun x hx ↦ (hL x hx).1)
            refine ⟨affineConst c_top :: fs, ?_⟩
            rw [htop, List.map_cons, List.prod_cons, toMvPolynomial_affineConst, hfs]

/-- **Theorem 5.5** ([2, Thm. 3.9 and Lem. 4.7]): over any field `F`, if a width-2 layered ABP
`B` has constant boundary vectors and all inner layer matrices are inherently nondegenerate
(`IsIndg`), then the highest-degree homogeneous part `H(B.evalPoly)` is a product of affine linear
forms. -/
theorem theorem_5_5 {F σ : Type*} [Field F] (B : LayeredABP F σ 2)
    (hconst : B.HasConstBoundary) (hindg : ∀ l, IsIndg (B.layers l)) :
    ∃ L : List (AffineForm F σ),
      topHomogeneousPart B.evalPoly = (L.map AffineForm.toMvPolynomial).prod := by
  obtain ⟨G, L, _, hL, hmat⟩ := matProd_isIndg_normalForm B.layers hindg
  let s₀ : Fin 2 → F := Gᵀ.mulVec fun i ↦ (B.src i).const
  let t₀ : Fin 2 → F := fun j ↦ (B.snk j).const
  have hev : B.evalPoly = evalChain s₀ t₀ L := by
    rw [LayeredABP.evalPoly_eq, hmat]
    have hsrc : (fun i ↦ (B.src i).toMvPolynomial) = fun i ↦ MvPolynomial.C (B.src i).const := by
      funext i
      simp [AffineForm.toMvPolynomial_mk (B.src i).const (B.src i).linear, hconst.1 i]
    have hsnk : (fun j ↦ (B.snk j).toMvPolynomial) = fun j ↦ MvPolynomial.C (B.snk j).const := by
      funext j
      simp [AffineForm.toMvPolynomial_mk (B.snk j).const (B.snk j).linear, hconst.2 j]
    rw [hsrc, hsnk]
    simp only [evalChain, ← Matrix.mulVec_mulVec]
    have hcomp : (MvPolynomial.C ∘ t₀ : Fin 2 → MvPolynomial σ F) =
        fun j ↦ MvPolynomial.C (B.snk j).const := rfl
    rw [hcomp]
    generalize ((L.map elemFactor).prod.mulVec fun j ↦ MvPolynomial.C (B.snk j).const) = w
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Function.comp_apply, s₀,
      Matrix.transpose_apply, Fin.sum_univ_two, map_add, map_mul]
    ring
  rw [hev]
  exact topHomogeneousPart_evalChain_prod_affine L.length s₀ t₀ L le_rfl hL

end Papers.lipics_ccc_2017_20
