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
public import Papers.lipics_ccc_2017_20.WidthTwoSeparations

import Papers.lipics_ccc_2017_20.FormulaSimAndInterp
import Papers.lipics_ccc_2017_20.WidthTwoIndg
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Allender–Wang Width-2 Lower Bound and `VP₂ ⊊ VPₑ`

This module formalizes the Allender–Wang width-2 ABP lower bound (`x₁x₂ + ... + x₁₅x₁₆ ∉ VP₂`)
over every field `F` (including characteristic `2`) and deduces the strict separation
`VPk 2 .g F ⊂ VPe F` (`VP₂ ⊊ VPₑ`, combined with Proposition 7.1) from Bringmann, Ikenmeyer,
and Zuiddam (LIPIcs CCC 2017, doi:10.4230/LIPIcs.CCC.2017.20) under standard Lean axioms.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits.Arithmetic MvPolynomial
open scoped Matrix

universe u


/-! ### 4. Allender–Wang Width-2 Lower Bound (`x₁x₂ + ... + x₁₅x₁₆ ∉ VP₂`) -/

/-- The 16-variable quadratic form `x₀x₁ + x₂x₃ + ... + x₁₄x₁₅` of Allender and Wang [2]. -/
noncomputable def allenderWangPoly (F : Type*) [CommSemiring F] : MvPolynomial (Fin 16) F :=
  ∑ i : Fin 8, MvPolynomial.X ⟨2 * i.val, by omega⟩ * MvPolynomial.X ⟨2 * i.val + 1, by omega⟩

/-- Constant polynomial family `(allenderWangPoly F)` in 16 variables. -/
noncomputable def allenderWangFamily (F : Type u) [CommSemiring F] : PolynomialFamily F where
  vars := fun _ ↦ 16
  poly := fun _ ↦ allenderWangPoly F

private noncomputable def restrictPoly {F : Type*} [CommSemiring F] {n m : ℕ}
    (x₀ : Fin n → F) (T : (Fin m → F) →ₗ[F] (Fin n → F)) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval fun i ↦
    MvPolynomial.C (x₀ i) + ∑ j : Fin m, MvPolynomial.C (T (Pi.single j 1) i) * MvPolynomial.X j

private lemma eval_restrictPoly {F : Type*} [CommSemiring F] {n m : ℕ}
    (x₀ : Fin n → F) (T : (Fin m → F) →ₗ[F] (Fin n → F))
    (p : MvPolynomial (Fin n) F) (y : Fin m → F) :
    MvPolynomial.eval y (restrictPoly x₀ T p) = MvPolynomial.eval (x₀ + T y) p := by
  have h1 : (MvPolynomial.eval y).comp (restrictPoly x₀ T).toRingHom =
      MvPolynomial.eval (x₀ + T y) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ by simp [restrictPoly]) (fun i ↦ ?_)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, restrictPoly,
      MvPolynomial.aeval_X, MvPolynomial.eval_X, map_add, MvPolynomial.eval_C, map_sum,
      map_mul, Pi.add_apply]
    congr 1; have hy : y = ∑ j : Fin m, y j • Pi.single j (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy, map_sum]
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact congrArg (fun f : MvPolynomial (Fin n) F →+* F ↦ f p) h1

private lemma totalDegree_restrictPoly_le {F : Type*} [CommSemiring F] {n m : ℕ}
    (x₀ : Fin n → F) (T : (Fin m → F) →ₗ[F] (Fin n → F)) (p : MvPolynomial (Fin n) F) :
    (restrictPoly x₀ T p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_aeval_le _ (fun i ↦ ?_) p
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, ← toMvPolynomial_affineVar]
  exact (affineVar j : AffineForm F (Fin m)).totalDegree_toMvPolynomial_le_one

private lemma restrictPoly_comp {F : Type*} [CommSemiring F] {n m k : ℕ}
    (x₁ : Fin n → F) (T₁ : (Fin m → F) →ₗ[F] (Fin n → F))
    (x₂ : Fin m → F) (T₂ : (Fin k → F) →ₗ[F] (Fin m → F)) (p : MvPolynomial (Fin n) F) :
    restrictPoly x₂ T₂ (restrictPoly x₁ T₁ p) =
      restrictPoly (x₁ + T₁ x₂) (T₁.comp T₂) p := by
  change ((restrictPoly x₂ T₂).comp (restrictPoly x₁ T₁)) p =
    restrictPoly (x₁ + T₁ x₂) (T₁.comp T₂) p
  congr 1; refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, restrictPoly, MvPolynomial.aeval_X, map_add, map_sum, map_mul,
    MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap, Pi.add_apply, LinearMap.comp_apply]
  have hbasis : ∀ (v : Fin m → F), T₁ v i = ∑ j : Fin m, T₁ (Pi.single j 1) i * v j := fun v ↦ by
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
  rw [Finset.sum_comm]
  have hterm : ∑ r : Fin k, ∑ j : Fin m,
      MvPolynomial.C (σ := Fin k) (T₁ (Pi.single j 1) i * T₂ (Pi.single r 1) j) *
        MvPolynomial.X r =
      ∑ r : Fin k, MvPolynomial.C (σ := Fin k) (T₁ (T₂ (Pi.single r 1)) i) * MvPolynomial.X r :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [← Finset.sum_mul, ← map_sum, ← hbasis (T₂ (Pi.single r 1))]
  have hc : ∑ j : Fin m, MvPolynomial.C (σ := Fin k) (T₁ (Pi.single j 1) i * x₂ j) =
      MvPolynomial.C (σ := Fin k) (T₁ x₂ i) := by rw [← map_sum, ← hbasis x₂]
  rw [hterm, hc, ← add_assoc]

private noncomputable def restrictAffine {F : Type*} [CommSemiring F] {n m : ℕ}
    (x₀ : Fin n → F) (T : (Fin m → F) →ₗ[F] (Fin n → F)) (L : AffineForm F (Fin n)) :
    AffineForm F (Fin m) :=
  ⟨L.eval x₀, Finsupp.equivFunOnFinite.symm fun j ↦
    L.linear.sum fun i a ↦ a * T (Pi.single j 1) i⟩

private lemma toMvPolynomial_restrictAffine {F : Type*} [CommSemiring F] {n m : ℕ}
    (x₀ : Fin n → F) (T : (Fin m → F) →ₗ[F] (Fin n → F)) (L : AffineForm F (Fin n)) :
    (restrictAffine x₀ T L).toMvPolynomial = restrictPoly x₀ T L.toMvPolynomial := by
  have hev : L.eval x₀ = L.const + ∑ i : Fin n, L.linear i * x₀ i := by
    rw [← AffineForm.eval_toMvPolynomial, affineForm_toMvPolynomial_eq, map_add,
      MvPolynomial.eval_C,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [restrictAffine, AffineForm.toMvPolynomial_mk, hev, map_add, map_sum,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hsymm : ∀ j : Fin m,
      (Finsupp.equivFunOnFinite.symm fun j ↦ L.linear.sum fun i a ↦ a * T (Pi.single j 1) i) j =
        ∑ i : Fin n, L.linear i * T (Pi.single j 1) i := fun j ↦ by
    change L.linear.sum (fun i a ↦ a * T (Pi.single j 1) i) = _
    exact Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  simp_rw [hsymm, map_sum, Finset.sum_mul]
  rw [affineForm_toMvPolynomial_eq, map_add, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]
  simp only [restrictPoly, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap, map_mul,
    MvPolynomial.aeval_X, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_assoc]; congr 1; rw [Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]

private noncomputable def restrictABP {F : Type*} [CommSemiring F] {n m k : ℕ}
    (x₀ : Fin n → F) (T : (Fin m → F) →ₗ[F] (Fin n → F)) (B : LayeredABP F (Fin n) k) :
    LayeredABP F (Fin m) k where
  length := B.length
  src := fun i ↦ restrictAffine x₀ T (B.src i)
  layers := fun l ↦ (B.layers l).map (restrictAffine x₀ T)
  snk := fun j ↦ restrictAffine x₀ T (B.snk j)

private lemma evalPoly_restrictABP {F : Type*} [CommSemiring F] {n m k : ℕ}
    (x₀ : Fin n → F) (T : (Fin m → F) →ₗ[F] (Fin n → F)) (B : LayeredABP F (Fin n) k) :
    (restrictABP x₀ T B).evalPoly = restrictPoly x₀ T B.evalPoly := by
  rw [LayeredABP.evalPoly_eq_sum_paths, LayeredABP.evalPoly_eq_sum_paths, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [restrictABP, Matrix.map_apply, toMvPolynomial_restrictAffine, map_mul, map_prod]; rfl

private lemma hasConstBoundary_restrictABP {F : Type*} [CommSemiring F] {n m k : ℕ}
    (x₀ : Fin n → F) (T : (Fin m → F) →ₗ[F] (Fin n → F)) {B : LayeredABP F (Fin n) k}
    (hconst : B.HasConstBoundary) : (restrictABP x₀ T B).HasConstBoundary := by
  have hlin : ∀ L : AffineForm F (Fin n), L.linear = 0 → (restrictAffine x₀ T L).linear = 0 :=
    fun L hL ↦ by ext j; change L.linear.sum (fun i a ↦ a * T (Pi.single j 1) i) = 0; simp [hL]
  exact ⟨fun i ↦ hlin _ (hconst.1 i), fun j ↦ hlin _ (hconst.2 j)⟩

private lemma restrict_isIndg {F : Type*} [CommRing F] {n m : ℕ}
    (x₀ : Fin n → F) (T : (Fin m → F) →ₗ[F] (Fin n → F))
    {M : Matrix (Fin 2) (Fin 2) (AffineForm F (Fin n))} (hM : IsIndg M) :
    IsIndg (M.map (restrictAffine x₀ T)) := by
  obtain ⟨c, hc, hdet⟩ := isIndg_iff.mp hM; refine isIndg_iff.mpr ⟨c, hc, ?_⟩
  have hmap : LayeredABP.layerMatrix (M.map (restrictAffine x₀ T)) =
      (restrictPoly x₀ T).toRingHom.mapMatrix (LayeredABP.layerMatrix M) :=
    Matrix.ext fun i j ↦ toMvPolynomial_restrictAffine x₀ T (M i j)
  rw [hmap, ← RingHom.map_det, hdet]; simp [restrictPoly]

private noncomputable def layerLinMap {F : Type*} [CommSemiring F] {n : ℕ}
    (M : Matrix (Fin 2) (Fin 2) (AffineForm F (Fin n))) :
    (Fin n → F) →ₗ[F] (Fin 2 × Fin 2 → F) where
  toFun v p := (M p.1 p.2).linear.sum fun i a ↦ a * v i
  map_add' v w := by
    funext p; simp only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext p; simp only [Finsupp.sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma restrictAffine_eq_const_on_ker {F : Type*} [CommSemiring F] {n m : ℕ}
    (x₀ : Fin n → F) (T : (Fin m → F) →ₗ[F] (Fin n → F))
    (M : Matrix (Fin 2) (Fin 2) (AffineForm F (Fin n)))
    (hker : ∀ y, T y ∈ LinearMap.ker (layerLinMap M)) (i j : Fin 2) :
    (restrictAffine x₀ T (M i j)).toMvPolynomial = MvPolynomial.C ((M i j).eval x₀) := by
  have hlin : (restrictAffine x₀ T (M i j)).linear = 0 := by
    ext r; change (M i j).linear.sum (fun s a ↦ a * T (Pi.single r 1) s) = 0
    exact congrFun (LinearMap.mem_ker.mp (hker (Pi.single r 1))) (i, j)
  rw [affineForm_toMvPolynomial_eq, hlin]; simp [restrictAffine]

private noncomputable def submoduleEmbed {K : Type*} [Field K] {n : ℕ}
    (W : Submodule K (Fin n → K)) : (Fin (Module.finrank K W) → K) →ₗ[K] (Fin n → K) :=
  W.subtype.comp (Module.finBasis K W).equivFun.symm.toLinearMap

private lemma submoduleEmbed_injective {K : Type*} [Field K] {n : ℕ}
    (W : Submodule K (Fin n → K)) : Function.Injective (submoduleEmbed W) :=
  W.injective_subtype.comp (Module.finBasis K W).equivFun.symm.injective

private lemma submoduleEmbed_mem {K : Type*} [Field K] {n : ℕ}
    (W : Submodule K (Fin n → K)) (y : Fin (Module.finrank K W) → K) :
    submoduleEmbed W y ∈ W :=
  ((Module.finBasis K W).equivFun.symm y).2

private lemma restrictPoly_le_submodule {K : Type*} [Field K] {n : ℕ}
    {W₁ W₂ : Submodule K (Fin n → K)} (hW : W₂ ≤ W₁)
    {x₁ x₂ : Fin n → K} (hx : x₂ - x₁ ∈ W₁) :
    ∃ (y₀ : Fin (Module.finrank K W₁) → K)
      (S : (Fin (Module.finrank K W₂) → K) →ₗ[K] (Fin (Module.finrank K W₁) → K)),
      ∀ p : MvPolynomial (Fin n) K,
        restrictPoly x₂ (submoduleEmbed W₂) p =
          restrictPoly y₀ S (restrictPoly x₁ (submoduleEmbed W₁) p) := by
  let b₁ := Module.finBasis K W₁
  let y₀ : Fin (Module.finrank K W₁) → K := b₁.equivFun ⟨x₂ - x₁, hx⟩
  let S : (Fin (Module.finrank K W₂) → K) →ₗ[K] (Fin (Module.finrank K W₁) → K) :=
    b₁.equivFun.toLinearMap.comp
      ((Submodule.inclusion hW).comp (Module.finBasis K W₂).equivFun.symm.toLinearMap)
  refine ⟨y₀, S, fun p ↦ ?_⟩; rw [restrictPoly_comp]
  have hx_eq : x₁ + submoduleEmbed W₁ y₀ = x₂ := by
    have h1 : submoduleEmbed W₁ y₀ = x₂ - x₁ := by
      change ((b₁.equivFun.symm (b₁.equivFun ⟨x₂ - x₁, hx⟩)) : Fin n → K) = x₂ - x₁
      rw [LinearEquiv.symm_apply_apply]
    rw [h1]; abel
  have hT_eq : (submoduleEmbed W₁).comp S = submoduleEmbed W₂ := by
    refine LinearMap.ext fun y ↦ ?_
    change ((b₁.equivFun.symm (b₁.equivFun (Submodule.inclusion hW
      ((Module.finBasis K W₂).equivFun.symm y)))) : Fin n → K) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  rw [hx_eq, hT_eq]

private lemma width2_gABP_case4 {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (B' : LayeredABP K (Fin n) 2) (hconst : B'.HasConstBoundary)
    (hker_le3 : ∀ l : Fin B'.length,
      n ≤ Module.finrank K (LinearMap.ker (layerLinMap (B'.layers l))) + 3)
    (lStar : Fin B'.length) (x₁ : Fin n → K) (u₁ v₁ : Fin 2 → K)
    (hsp₁ : (Matrix.of fun i j ↦ (B'.layers lStar i j).eval x₁) = Matrix.vecMulVec u₁ v₁)
    (hL₁0 : MvPolynomial.totalDegree (splitLeftABP (restrictABP x₁
      (submoduleEmbed (LinearMap.ker (layerLinMap (B'.layers lStar)))) B') lStar u₁).evalPoly = 0)
    (hk_all : ∀ k : Fin B'.length, ¬ IsIndg (B'.layers k) → lStar < k →
      ∀ (x : Fin n → K) (u v : Fin 2 → K),
        (Matrix.of fun i j ↦ (B'.layers k i j).eval x) = Matrix.vecMulVec u v →
        MvPolynomial.totalDegree (splitRightABP (restrictABP x
          (submoduleEmbed (LinearMap.ker (layerLinMap (B'.layers k)))) B') k v).evalPoly = 0) :
    ∃ (m : ℕ) (x₀ : Fin n → K) (T : (Fin m → K) →ₗ[K] (Fin n → K)),
      n ≤ m + 6 ∧ Function.Injective T ∧
      let q := restrictPoly x₀ T B'.evalPoly
      q.totalDegree ≤ 1 ∨
        ∃ g₁ g₂ : MvPolynomial (Fin m) K,
          0 < g₁.totalDegree ∧ 0 < g₂.totalDegree ∧ topHomogeneousPart q = g₁ * g₂ := by
  classical
  let W_l (l : Fin B'.length) : Submodule K (Fin n → K) := LinearMap.ker (layerLinMap (B'.layers l))
  have hsp₁_eq : restrictPoly x₁ (submoduleEmbed (W_l lStar)) B'.evalPoly =
      (splitLeftABP (restrictABP x₁ (submoduleEmbed (W_l lStar)) B') lStar u₁).evalPoly *
      (splitRightABP (restrictABP x₁ (submoduleEmbed (W_l lStar)) B') lStar v₁).evalPoly := by
    rw [← evalPoly_restrictABP]
    refine evalPoly_split_vecMulVec (restrictABP x₁ (submoduleEmbed (W_l lStar)) B') lStar u₁ v₁ ?_
    refine Matrix.ext fun i j ↦ ?_
    change (restrictAffine x₁ (submoduleEmbed (W_l lStar)) (B'.layers lStar i j)).toMvPolynomial = _
    rw [restrictAffine_eq_const_on_ker x₁ (submoduleEmbed (W_l lStar)) (B'.layers lStar)
      (fun y ↦ submoduleEmbed_mem (W_l lStar) y) i j]
    simpa [Matrix.of_apply] using congrArg
      (MvPolynomial.C (σ := Fin (Module.finrank K (W_l lStar)))) (congrFun (congrFun hsp₁ i) j)
  obtain ⟨c₁, hc₁⟩ := eq_C_of_totalDegree_eq_zero hL₁0
  let B_R := splitRightABP (restrictABP x₁ (submoduleEmbed (W_l lStar)) B') lStar v₁
  have hBR_const : B_R.HasConstBoundary :=
    ⟨fun _ ↦ rfl, (hasConstBoundary_restrictABP _ _ hconst).2⟩
  let BadR : Finset (Fin B_R.length) := Finset.univ.filter fun j ↦ ¬ IsIndg (B_R.layers j)
  by_cases hBadR : BadR = ∅
  · have hindgR : ∀ j, IsIndg (B_R.layers j) := fun j ↦ by
      by_contra hnot
      exact Finset.notMem_empty j (hBadR ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
    exact ⟨Module.finrank K (W_l lStar), x₁, submoduleEmbed (W_l lStar),
      (by simpa [W_l] using hker_le3 lStar : n ≤ Module.finrank K (W_l lStar) + 3).trans
        (by omega), submoduleEmbed_injective _,
      factor_or_linear_of_C_mul_indg B_R hBR_const hindgR c₁ (by rw [hsp₁_eq, hc₁])⟩
  have hBadR_ne : BadR.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBadR
  let j₀ : Fin B_R.length := BadR.min' hBadR_ne
  have hj₀_lt : j₀.val < B'.length - 1 - lStar.val := j₀.isLt
  have hj₀_not : ¬ IsIndg (B_R.layers j₀) :=
    (Finset.mem_filter.mp (Finset.min'_mem BadR hBadR_ne)).2
  let k : Fin B'.length := ⟨lStar.val + 1 + j₀.val, by omega⟩
  have hk_gt : lStar < k := by change lStar.val < lStar.val + 1 + j₀.val; omega
  have hk_bad : ¬ IsIndg (B'.layers k) := fun hind ↦ hj₀_not (restrict_isIndg _ _ hind)
  obtain ⟨y₂, hy₂⟩ :=
    exists_eval_eq_zero_of_not_nonzero_const (fun h ↦ hj₀_not (isIndg_iff.mpr h))
  let x₂ : Fin n → K := x₁ + submoduleEmbed (W_l lStar) y₂
  have hx₂_sub : x₂ - x₁ ∈ W_l lStar := by
    have : x₂ - x₁ = submoduleEmbed (W_l lStar) y₂ := by simp [x₂]
    rw [this]; exact submoduleEmbed_mem (W_l lStar) y₂
  have hdet₂ : (Matrix.of fun i j ↦ (B'.layers k i j).eval x₂).det = 0 := by
    have hmap : (MvPolynomial.eval y₂).mapMatrix (LayeredABP.layerMatrix (B_R.layers j₀)) =
        Matrix.of fun i j ↦ (B'.layers k i j).eval x₂ := by
      refine Matrix.ext fun i j ↦ ?_
      change MvPolynomial.eval y₂ (restrictAffine x₁ (submoduleEmbed (W_l lStar))
        (B'.layers k i j)).toMvPolynomial = (B'.layers k i j).eval x₂
      rw [toMvPolynomial_restrictAffine, eval_restrictPoly, AffineForm.eval_toMvPolynomial]
    rw [← hmap, ← RingHom.map_det]; exact hy₂
  obtain ⟨u₂, v₂, hsp₂⟩ := eq_vecMulVec_of_det_eq_zero hdet₂
  have hrR0 : MvPolynomial.totalDegree
      (splitRightABP (restrictABP x₂ (submoduleEmbed (W_l k)) B') k v₂).evalPoly = 0 :=
    hk_all k hk_bad hk_gt x₂ u₂ v₂ hsp₂
  let W₁₂ : Submodule K (Fin n → K) := W_l lStar ⊓ W_l k
  have hW₁₂_codim : n ≤ Module.finrank K W₁₂ + 6 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W_l lStar) (W_l k)
    have hsup : Module.finrank K ↥(W_l lStar ⊔ W_l k) ≤ n :=
      (Submodule.finrank_le _).trans (Module.finrank_fin_fun K).le
    have hk1 := hker_le3 lStar; have hk2 := hker_le3 k
    dsimp only [W₁₂, W_l] at h1 hsup hk1 hk2 ⊢; omega
  obtain ⟨y_from_1, S_from_1, hfac1⟩ := restrictPoly_le_submodule (W₁ := W_l lStar) (W₂ := W₁₂)
    inf_le_left hx₂_sub
  obtain ⟨y_from_2, S_from_2, hfac2⟩ := restrictPoly_le_submodule (W₁ := W_l k) (W₂ := W₁₂)
    (x₁ := x₂) (x₂ := x₂) inf_le_right (by rw [sub_self]; exact Submodule.zero_mem _)
  obtain ⟨c₂, hc₂⟩ := eq_C_of_totalDegree_eq_zero
    (Nat.eq_zero_of_le_zero ((totalDegree_restrictPoly_le y_from_2 S_from_2 _).trans hrR0.le))
  let B_R' := restrictABP y_from_1 S_from_1 B_R
  let B_mid := splitLeftABP B_R' j₀ u₂
  have hBR'_j₀ : LayeredABP.layerMatrix (B_R'.layers j₀) =
      (Matrix.vecMulVec u₂ v₂).map MvPolynomial.C := by
    refine Matrix.ext fun r c ↦ ?_
    change (restrictAffine y_from_1 S_from_1 (restrictAffine x₁ (submoduleEmbed (W_l lStar))
      (B'.layers k r c))).toMvPolynomial = _
    rw [toMvPolynomial_restrictAffine, toMvPolynomial_restrictAffine, ← hfac1,
      ← toMvPolynomial_restrictAffine,
      restrictAffine_eq_const_on_ker x₂ (submoduleEmbed W₁₂) (B'.layers k)
        (fun y ↦ (submoduleEmbed_mem W₁₂ y).2) r c]
    simpa [Matrix.of_apply] using congrArg
      (MvPolynomial.C (σ := Fin (Module.finrank K W₁₂))) (congrFun (congrFun hsp₂ r) c)
  have hright_match : (splitRightABP B_R' j₀ v₂).evalPoly =
      restrictPoly y_from_2 S_from_2
        (splitRightABP (restrictABP x₂ (submoduleEmbed (W_l k)) B') k v₂).evalPoly := by
    have hlen : (splitRightABP B_R' j₀ v₂).length = (splitRightABP B' k v₂).length := by
      have hL := splitRightABP_length B_R' j₀ v₂
      have hR := splitRightABP_length B' k v₂
      have hBR : B_R.length = B'.length - 1 - lStar.val :=
        splitRightABP_length (restrictABP x₁ (submoduleEmbed (W_l lStar)) B') lStar v₁
      have hBR' : B_R'.length = B_R.length := rfl
      have hk : k.val = lStar.val + 1 + j₀.val := rfl
      omega
    have h1 : (splitRightABP B_R' j₀ v₂).evalPoly =
        restrictPoly x₂ (submoduleEmbed W₁₂) (splitRightABP B' k v₂).evalPoly := by
      refine evalPoly_eq_map_of_layers (restrictPoly x₂ (submoduleEmbed W₁₂))
        (splitRightABP B_R' j₀ v₂) (splitRightABP B' k v₂) hlen
        (fun i ↦ (congrArg AffineForm.toMvPolynomial (splitRightABP_src B_R' j₀ v₂ i)).trans
          (by rw [splitRightABP_src]; simp [restrictPoly]))
        (fun l i j ↦ ?_) (fun j ↦ ?_)
      · have hl : l.val < B'.length - 1 - lStar.val - 1 - j₀.val := by
          have hlt : l.val < (splitRightABP B_R' j₀ v₂).length := l.isLt
          have hlen1 := splitRightABP_length B_R' j₀ v₂
          have hBR : B_R.length = B'.length - 1 - lStar.val :=
            splitRightABP_length (restrictABP x₁ (submoduleEmbed (W_l lStar)) B') lStar v₁
          have hBR' : B_R'.length = B_R.length := rfl
          omega
        have hidx : (⟨lStar.val + 1 + (j₀.val + 1 + l.val), by omega⟩ : Fin B'.length) =
            ⟨k.val + 1 + (Fin.cast hlen l).val,
              by rw [Fin.val_cast]; dsimp only [k]; omega⟩ := by
          ext; simp only [k, Fin.val_cast]; omega
        change (restrictAffine y_from_1 S_from_1 (restrictAffine x₁ (submoduleEmbed (W_l lStar))
          (B'.layers ⟨lStar.val + 1 + (j₀.val + 1 + l.val), by omega⟩ i j))).toMvPolynomial = _
        rw [hidx, toMvPolynomial_restrictAffine, toMvPolynomial_restrictAffine, ← hfac1]; rfl
      · change (restrictAffine y_from_1 S_from_1 (restrictAffine x₁ (submoduleEmbed (W_l lStar))
          (B'.snk j))).toMvPolynomial = _
        rw [toMvPolynomial_restrictAffine, toMvPolynomial_restrictAffine, ← hfac1]; rfl
    have h2 : (splitRightABP (restrictABP x₂ (submoduleEmbed (W_l k)) B') k v₂).evalPoly =
        restrictPoly x₂ (submoduleEmbed (W_l k)) (splitRightABP B' k v₂).evalPoly :=
      evalPoly_eq_map_of_layers (restrictPoly x₂ (submoduleEmbed (W_l k)))
        (splitRightABP (restrictABP x₂ (submoduleEmbed (W_l k)) B') k v₂)
        (splitRightABP B' k v₂) rfl
        (fun i ↦ (congrArg AffineForm.toMvPolynomial
          (splitRightABP_src (restrictABP x₂ (submoduleEmbed (W_l k)) B') k v₂ i)).trans
          (by rw [splitRightABP_src]; simp [restrictPoly]))
        (fun _ _ _ ↦ toMvPolynomial_restrictAffine _ _ _)
        (fun _ ↦ toMvPolynomial_restrictAffine _ _ _)
    rw [h1, hfac2, h2]
  have hfinal_eq : restrictPoly x₂ (submoduleEmbed W₁₂) B'.evalPoly =
      MvPolynomial.C (c₁ * c₂) * B_mid.evalPoly := by
    rw [hfac1, hsp₁_eq, hc₁, map_mul]
    have hC₁ : restrictPoly y_from_1 S_from_1 (MvPolynomial.C c₁) = MvPolynomial.C c₁ := by
      simp [restrictPoly]
    rw [hC₁, ← evalPoly_restrictABP]
    change MvPolynomial.C c₁ * B_R'.evalPoly = _
    rw [evalPoly_split_vecMulVec B_R' j₀ u₂ v₂ hBR'_j₀, hright_match, hc₂, map_mul]; ring
  refine ⟨Module.finrank K W₁₂, x₂, submoduleEmbed W₁₂, hW₁₂_codim, submoduleEmbed_injective W₁₂,
    factor_or_linear_of_C_mul_indg B_mid
      ⟨(hasConstBoundary_restrictABP _ _ hBR_const).1, fun _ ↦ rfl⟩ ?_ (c₁ * c₂) hfinal_eq⟩
  intro j
  have hj_isLt : j.val < j₀.val := j.isLt
  have hj_indg : IsIndg (B_R.layers ⟨j.val, by omega⟩) := by
    by_contra hnot
    exact not_le_of_gt (show (⟨j.val, by omega⟩ : Fin B_R.length) < j₀ from hj_isLt)
      (Finset.min'_le BadR _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
  exact restrict_isIndg _ _ hj_indg

private lemma width2_gABP_codim6_restriction {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (B : LayeredABP K (Fin n) 2) :
    ∃ (m : ℕ) (x₀ : Fin n → K) (T : (Fin m → K) →ₗ[K] (Fin n → K)),
      n ≤ m + 6 ∧ Function.Injective T ∧
      let q := restrictPoly x₀ T B.evalPoly
      q.totalDegree ≤ 1 ∨
        ∃ g₁ g₂ : MvPolynomial (Fin m) K,
          0 < g₁.totalDegree ∧ 0 < g₂.totalDegree ∧ topHomogeneousPart q = g₁ * g₂ := by
  classical
  obtain ⟨B', -, hconst, -, hev⟩ := B.exists_constBoundary_of_hasLabelType
    (t := .g) ⟨fun _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩
  rw [← hev]; clear hev B
  have hfin_n : Module.finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  by_cases hsurj : ∃ l : Fin B'.length, LinearMap.range (layerLinMap (B'.layers l)) = ⊤
  · obtain ⟨l, hl⟩ := hsurj
    let cvec : Fin 2 × Fin 2 → K := fun p ↦ -(B'.layers l p.1 p.2).const
    obtain ⟨x₀, hx₀⟩ := LinearMap.mem_range.mp (hl.symm ▸ Submodule.mem_top : cvec ∈ _)
    let W := LinearMap.ker (layerLinMap (B'.layers l))
    have hcodim : n ≤ Module.finrank K W + 4 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (layerLinMap (B'.layers l))
      have hr4 : Module.finrank K (LinearMap.range (layerLinMap (B'.layers l))) ≤ 4 :=
        (Submodule.finrank_le _).trans (by simp)
      dsimp only [W]; rw [hfin_n] at hrn; omega
    refine ⟨Module.finrank K W, x₀, submoduleEmbed W, by omega, submoduleEmbed_injective W,
      Or.inl ?_⟩
    have hzero : restrictPoly x₀ (submoduleEmbed W) B'.evalPoly = 0 := by
      rw [← evalPoly_restrictABP]
      refine evalPoly_eq_zero_of_layer_zero (restrictABP x₀ (submoduleEmbed W) B') l
        (Matrix.ext fun i j ↦ ?_)
      change (restrictAffine x₀ (submoduleEmbed W) (B'.layers l i j)).toMvPolynomial = 0
      rw [restrictAffine_eq_const_on_ker x₀ (submoduleEmbed W) (B'.layers l)
        (fun y ↦ submoduleEmbed_mem W y) i j]
      have hev0 : (B'.layers l i j).eval x₀ = 0 := by
        have h := congrFun hx₀ (i, j)
        change (B'.layers l i j).linear.sum (fun r a ↦ a * x₀ r) = -(B'.layers l i j).const at h
        rw [← AffineForm.eval_toMvPolynomial, affineForm_toMvPolynomial_eq, map_add,
          MvPolynomial.eval_C, Finsupp.sum, map_sum]
        have hsum : ∑ x ∈ (B'.layers l i j).linear.support,
            MvPolynomial.eval x₀ (MvPolynomial.C ((B'.layers l i j).linear x) * MvPolynomial.X x) =
            -(B'.layers l i j).const := by simpa [Finsupp.sum] using h
        rw [hsum, add_neg_cancel]
      rw [hev0, map_zero]
    simp [hzero]
  push Not at hsurj
  let W_l (l : Fin B'.length) : Submodule K (Fin n → K) := LinearMap.ker (layerLinMap (B'.layers l))
  have hker_le3 : ∀ l : Fin B'.length, n ≤ Module.finrank K (W_l l) + 3 := fun l ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker (layerLinMap (B'.layers l))
    have hlt4 : Module.finrank K (LinearMap.range (layerLinMap (B'.layers l))) < 4 := by
      have hfin4 : Module.finrank K (Fin 2 × Fin 2 → K) = 4 := by simp
      by_contra hge
      have heq4 : Module.finrank K (LinearMap.range (layerLinMap (B'.layers l))) =
          Module.finrank K (Fin 2 × Fin 2 → K) := by
        have := Submodule.finrank_le (LinearMap.range (layerLinMap (B'.layers l))); omega
      exact hsurj l (Submodule.eq_top_of_finrank_eq heq4)
    dsimp only [W_l]; rw [hfin_n] at hrn; omega
  let Bad : Finset (Fin B'.length) := Finset.univ.filter fun l ↦ ¬ IsIndg (B'.layers l)
  by_cases hBad : Bad = ∅
  · have hindg : ∀ l, IsIndg (B'.layers l) := fun l ↦ by
      by_contra hnot
      exact Finset.notMem_empty l (hBad ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ l, hnot⟩)
    have hid : restrictPoly (0 : Fin n → K) LinearMap.id B'.evalPoly = B'.evalPoly := by
      have : restrictPoly (0 : Fin n → K) LinearMap.id = AlgHom.id K (MvPolynomial (Fin n) K) := by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        simp only [restrictPoly, MvPolynomial.aeval_X, Pi.zero_apply, map_zero, zero_add,
          LinearMap.id_apply, AlgHom.id_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [this]; rfl
    exact ⟨n, 0, LinearMap.id, by omega, Function.injective_id,
      factor_or_linear_of_C_mul_indg B' hconst hindg 1 (by rw [hid]; simp)⟩
  have hBad_ne : Bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBad
  let IsSplitG (l : Fin B'.length) (t : (Fin n → K) × (Fin 2 → K) × (Fin 2 → K)) : Prop :=
    (Matrix.of fun i j ↦ (B'.layers l i j).eval t.1) = Matrix.vecMulVec t.2.1 t.2.2
  let leftG (l : Fin B'.length) (t : (Fin n → K) × (Fin 2 → K) × (Fin 2 → K)) :=
    (splitLeftABP (restrictABP t.1 (submoduleEmbed (W_l l)) B') l t.2.1).evalPoly
  let rightG (l : Fin B'.length) (t : (Fin n → K) × (Fin 2 → K) × (Fin 2 → K)) :=
    (splitRightABP (restrictABP t.1 (submoduleEmbed (W_l l)) B') l t.2.2).evalPoly
  have hsplitG_eq : ∀ l t, IsSplitG l t →
      restrictPoly t.1 (submoduleEmbed (W_l l)) B'.evalPoly = leftG l t * rightG l t := by
    intro l t hsp; rw [← evalPoly_restrictABP]
    refine evalPoly_split_vecMulVec (restrictABP t.1 (submoduleEmbed (W_l l)) B') l t.2.1 t.2.2 ?_
    refine Matrix.ext fun i j ↦ ?_
    change (restrictAffine t.1 (submoduleEmbed (W_l l)) (B'.layers l i j)).toMvPolynomial = _
    rw [restrictAffine_eq_const_on_ker t.1 (submoduleEmbed (W_l l)) (B'.layers l)
      (fun y ↦ submoduleEmbed_mem (W_l l) y) i j]
    simpa [Matrix.of_apply] using congrArg
      (MvPolynomial.C (σ := Fin (Module.finrank K (W_l l)))) (congrFun (congrFun hsp i) j)
  have hPex : ∀ l ∈ Bad, ∃ t, IsSplitG l t := fun l hl ↦ by
    obtain ⟨x₀, hx₀⟩ := exists_eval_eq_zero_of_not_nonzero_const
      (fun h ↦ (Finset.mem_filter.mp hl).2 (isIndg_iff.mpr h))
    have hdet : (Matrix.of fun i j ↦ (B'.layers l i j).eval x₀).det = 0 := by
      have hmap : (MvPolynomial.eval x₀).mapMatrix (LayeredABP.layerMatrix (B'.layers l)) =
          Matrix.of fun i j ↦ (B'.layers l i j).eval x₀ :=
        Matrix.ext fun i j ↦ by simp [LayeredABP.layerMatrix_apply]
      rw [← hmap, ← RingHom.map_det]; exact hx₀
    obtain ⟨u, v, huv⟩ := eq_vecMulVec_of_det_eq_zero hdet; exact ⟨(x₀, u, v), huv⟩
  rcases four_case_trichotomy hBad_ne IsSplitG (fun l t ↦ (leftG l t).totalDegree)
      (fun l t ↦ (rightG l t).totalDegree) hPex with
    ⟨l, -, t, hsp, hdeg⟩ | ⟨t, hsp, -, hR0⟩ | ⟨t, hsp, hL0, -⟩ |
    ⟨lStar, -, ⟨t₁, hsp₁, hL₁0, -⟩, hk_all⟩
  · exact ⟨Module.finrank K (W_l l), t.1, submoduleEmbed (W_l l),
      (hker_le3 l).trans (by omega), submoduleEmbed_injective (W_l l),
      factor_or_linear_of_mul_deg (hsplitG_eq l t hsp) hdeg⟩
  · let l_min := Bad.min' hBad_ne; obtain ⟨c, hc⟩ := eq_C_of_totalDegree_eq_zero hR0
    refine ⟨Module.finrank K (W_l l_min), t.1, submoduleEmbed (W_l l_min),
      (hker_le3 l_min).trans (by omega), submoduleEmbed_injective _,
      factor_or_linear_of_C_mul_indg
        (splitLeftABP (restrictABP t.1 (submoduleEmbed (W_l l_min)) B') l_min t.2.1)
        ⟨(hasConstBoundary_restrictABP _ _ hconst).1, fun _ ↦ rfl⟩ ?_ c
        (by rw [hsplitG_eq l_min t hsp, hc, mul_comm])⟩
    intro r
    have hr_isLt : r.val < l_min.val := r.isLt
    have hr_indg : IsIndg (B'.layers ⟨r.val, by omega⟩) := by
      by_contra hnot
      exact not_le_of_gt (show (⟨r.val, by omega⟩ : Fin B'.length) < l_min from hr_isLt)
        (Finset.min'_le Bad _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
    exact restrict_isIndg _ _ hr_indg
  · let l_max := Bad.max' hBad_ne; obtain ⟨c, hc⟩ := eq_C_of_totalDegree_eq_zero hL0
    refine ⟨Module.finrank K (W_l l_max), t.1, submoduleEmbed (W_l l_max),
      (hker_le3 l_max).trans (by omega), submoduleEmbed_injective _,
      factor_or_linear_of_C_mul_indg
        (splitRightABP (restrictABP t.1 (submoduleEmbed (W_l l_max)) B') l_max t.2.2)
        ⟨fun _ ↦ rfl, (hasConstBoundary_restrictABP _ _ hconst).2⟩ ?_ c
        (by rw [hsplitG_eq l_max t hsp, hc])⟩
    intro r; have hr_isLt : r.val < B'.length - 1 - l_max.val := r.isLt
    have hr_indg : IsIndg (B'.layers ⟨l_max.val + 1 + r.val, by omega⟩) := by
      by_contra hnot
      exact not_le_of_gt (show l_max < ⟨l_max.val + 1 + r.val, by omega⟩ by
        change l_max.val < l_max.val + 1 + r.val; omega)
        (Finset.le_max' Bad _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
    exact restrict_isIndg _ _ hr_indg
  · exact width2_gABP_case4 B' hconst hker_le3 lStar t₁.1 t₁.2.1 t₁.2.2 hsp₁ hL₁0
      (fun k hk hgt x u v hsp ↦
        hk_all k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hgt (x, u, v) hsp)

private lemma eval_second_diff_le_one {K : Type*} [CommRing K] {m : ℕ}
    {p : MvPolynomial (Fin m) K} (hp : p.totalDegree ≤ 1) (u v : Fin m → K) :
    MvPolynomial.eval (u + v) p - MvPolynomial.eval u p - MvPolynomial.eval v p +
      MvPolynomial.eval 0 p = 0 := by
  have hdecomp : p = p.homogeneousComponent 0 + p.homogeneousComponent 1 := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [Finset.sum_subset (s₁ := Finset.range (p.totalDegree + 1)) (s₂ := Finset.range 2)
      (Finset.range_mono (by omega))]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
    · intro d _ hnot; simp only [Finset.mem_range, not_lt] at hnot
      exact homogeneousComponent_eq_zero_of_totalDegree_lt (by omega)
  obtain ⟨c, hc⟩ := eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_le_zero
    (totalDegree_le_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous 0 p)))
  obtain ⟨f, hf⟩ := eq_linearPart_of_isHomogeneous_one
    (MvPolynomial.homogeneousComponent_isHomogeneous 1 p)
  rw [hdecomp, hc, hf]
  simp only [map_add, MvPolynomial.eval_C, Finsupp.sum, map_sum, map_mul, MvPolynomial.eval_X,
    Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  simp_rw [mul_add, Finset.sum_add_distrib]; ring

private lemma allenderWang_bilinear_dim_contradiction {K : Type*} [Field K] {m : ℕ}
    (T : (Fin m → K) →ₗ[K] (Fin 16 → K)) (hm10 : 16 ≤ m + 6) (hTinj : Function.Injective T)
    (U : Submodule K (Fin m → K)) (hU_dim : m ≤ Module.finrank K U + 2)
    (hU_ortho : ∀ u ∈ U, ∀ v : Fin m → K,
      ∑ i : Fin 8, (T u ⟨2 * i.val, by omega⟩ * T v ⟨2 * i.val + 1, by omega⟩ +
        T u ⟨2 * i.val + 1, by omega⟩ * T v ⟨2 * i.val, by omega⟩) = 0) : False := by
  let swapIdx : Fin 16 → Fin 16 := fun r ↦
    if h : r.val % 2 = 0 then ⟨r.val + 1, by omega⟩ else ⟨r.val - 1, by omega⟩
  have hswap_invol : ∀ r : Fin 16, swapIdx (swapIdx r) = r := fun r ↦ by
    dsimp only [swapIdx]; by_cases h : r.val % 2 = 0
    · have h' : ¬ (r.val + 1) % 2 = 0 := by omega
      ext; simp [h, h']
    · have h' : (r.val - 1) % 2 = 0 := by omega
      ext; simp [h, h']; omega
  let Ψ : (Fin 16 → K) →ₗ[K] (Fin 16 → K) :=
    { toFun := fun a r ↦ a (swapIdx r), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hΨ_inj : Function.Injective Ψ := fun a₁ a₂ h ↦ by
    funext r; have := congrFun h (swapIdx r); simpa [Ψ, hswap_invol] using this
  have hB₀_dot : ∀ a b : Fin 16 → K,
      (∑ i : Fin 8, (a ⟨2 * i.val, by omega⟩ * b ⟨2 * i.val + 1, by omega⟩ +
        a ⟨2 * i.val + 1, by omega⟩ * b ⟨2 * i.val, by omega⟩)) = dotProduct (Ψ a) b := by
    intro a b; simp only [dotProduct, Ψ, LinearMap.coe_mk, AddHom.coe_mk]
    let e16 : (Fin 8 × Fin 2) ≃ Fin 16 :=
      { toFun := fun ⟨i, b⟩ ↦ ⟨2 * i.val + b.val, by omega⟩
        invFun := fun r ↦ (⟨r.val / 2, by omega⟩, ⟨r.val % 2, by omega⟩)
        left_inv := fun ⟨i, b⟩ ↦ by ext <;> simp <;> omega
        right_inv := fun r ↦ by ext; simp; omega }
    rw [← Equiv.sum_comp e16, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_two]
    have hs0 : swapIdx (e16 (i, 0)) = ⟨2 * i.val + 1, by omega⟩ := by ext; simp [e16, swapIdx]
    have hs1 : swapIdx (e16 (i, 1)) = ⟨2 * i.val, by omega⟩ := by ext; simp [e16, swapIdx]
    rw [hs0, hs1]; simp [e16]; ring
  let evT : (Fin 16 → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun a j ↦ dotProduct a (T (Pi.single j 1))
      map_add' := fun a₁ a₂ ↦ by funext j; exact add_dotProduct _ _ _
      map_smul' := fun c a ↦ by funext j; exact smul_dotProduct _ _ _ }
  obtain ⟨S, hST⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.mpr hTinj)
  have hevT_surj : Function.Surjective evT := fun w ↦ by
    let a : Fin 16 → K := fun k ↦ dotProduct w (S (Pi.single k 1))
    refine ⟨a, funext fun j ↦ ?_⟩
    simp only [evT, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, a]
    have hSTj : S (T (Pi.single j (1 : K))) = Pi.single j (1 : K) :=
      LinearMap.congr_fun hST (Pi.single j (1 : K))
    calc ∑ k : Fin 16, (∑ l : Fin m, w l * S (Pi.single k 1) l) * T (Pi.single j (1 : K)) k
        = ∑ l : Fin m, w l * ∑ k : Fin 16, T (Pi.single j (1 : K)) k * S (Pi.single k 1) l := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ l : Fin m, w l * S (T (Pi.single j (1 : K))) l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
            have ht : T (Pi.single j (1 : K)) =
                ∑ k : Fin 16, T (Pi.single j (1 : K)) k • Pi.single k (1 : K) := by
              ext k; simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [ht, map_sum]; simp [Finset.sum_apply]
      _ = ∑ l : Fin m, w l * (Pi.single j (1 : K) : Fin m → K) l :=
            Finset.sum_congr rfl fun l _ ↦ by rw [hSTj]
      _ = w j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; rw [Pi.single_eq_of_ne hlj, mul_zero]
            · intro hj; exact absurd (Finset.mem_univ j) hj
  let f : U →ₗ[K] (Fin 16 → K) := (Ψ.comp T).comp U.subtype
  have hf_inj : Function.Injective f := (hΨ_inj.comp hTinj).comp U.injective_subtype
  have hf_le : LinearMap.range f ≤ LinearMap.ker evT := by
    rintro _ ⟨⟨u, hu⟩, rfl⟩; rw [LinearMap.mem_ker]; funext j
    simp only [evT, LinearMap.coe_mk, AddHom.coe_mk, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Pi.zero_apply]
    rw [← hB₀_dot]; exact hU_ortho u hu (Pi.single j 1)
  have hdim_f : Module.finrank K (LinearMap.range f) = Module.finrank K U := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rwa [LinearMap.ker_eq_bot.mpr hf_inj, finrank_bot, add_zero] at h
  have hdim_range : Module.finrank K (LinearMap.range evT) = m := by
    rw [LinearMap.range_eq_top.mpr hevT_surj, finrank_top, Module.finrank_fin_fun]
  have hrn := LinearMap.finrank_range_add_finrank_ker evT
  rw [hdim_range, Module.finrank_fin_fun] at hrn
  have hle_ker : Module.finrank K U ≤ Module.finrank K (LinearMap.ker evT) := by
    rw [← hdim_f]; exact Submodule.finrank_mono hf_le
  omega

/-- **Allender–Wang Lower Bound** ([2]): over any field `F` (of any characteristic, including
characteristic 2), the polynomial `x₁x₂ + x₃x₄ + ... + x₁₅x₁₆` is not computable by any width-2
general ABP. -/
theorem allenderWang_not_computable_width2 (F : Type*) [Field F] :
    ∀ B : LayeredABP F (Fin 16) 2, B.evalPoly ≠ allenderWangPoly F := by
  intro B hev
  let K := AlgebraicClosure F
  let B' : LayeredABP K (Fin 16) 2 := mapLayeredABP (algebraMap F K) B
  have hev' : B'.evalPoly = allenderWangPoly K := by
    rw [evalPoly_mapLayeredABP, hev, allenderWangPoly, allenderWangPoly]; simp [map_sum, map_mul]
  obtain ⟨m, x₀, T, hm10, hTinj, hres⟩ := width2_gABP_codim6_restriction B'
  rw [hev'] at hres
  let q : MvPolynomial (Fin m) K := restrictPoly x₀ T (allenderWangPoly K)
  have hB₀_eq : ∀ u v : Fin m → K,
      MvPolynomial.eval (u + v) q - MvPolynomial.eval u q - MvPolynomial.eval v q +
        MvPolynomial.eval 0 q =
      ∑ i : Fin 8, (T u ⟨2 * i.val, by omega⟩ * T v ⟨2 * i.val + 1, by omega⟩ +
        T u ⟨2 * i.val + 1, by omega⟩ * T v ⟨2 * i.val, by omega⟩) := fun u v ↦ by
    simp only [q, eval_restrictPoly, allenderWangPoly, map_sum, map_mul, MvPolynomial.eval_X,
      map_add, map_zero, add_zero, Pi.add_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hq_le2 : q.totalDegree ≤ 2 := by
    refine (totalDegree_restrictPoly_le x₀ T _).trans ?_; rw [allenderWangPoly]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx : ∀ r : Fin 16, (MvPolynomial.X r : MvPolynomial (Fin 16) K).totalDegree ≤ 1 :=
      fun r ↦ by
        rw [← toMvPolynomial_affineVar]
        exact (affineVar r : AffineForm K (Fin 16)).totalDegree_toMvPolynomial_le_one
    exact Nat.add_le_add (hx _) (hx _)
  rcases hres with hlin | ⟨g₁, g₂, h1, h2, hprod⟩
  · exact allenderWang_bilinear_dim_contradiction T hm10 hTinj ⊤ (by simp)
      (fun u _ v ↦ by rw [← hB₀_eq u v]; exact eval_second_diff_le_one hlin u v)
  · by_cases hlin : q.totalDegree ≤ 1
    · exact allenderWang_bilinear_dim_contradiction T hm10 hTinj ⊤ (by simp)
        (fun u _ v ↦ by rw [← hB₀_eq u v]; exact eval_second_diff_le_one hlin u v)
    · have hq_deg : q.totalDegree = 2 := by omega
      let L₁ := g₁.homogeneousComponent 1; let L₂ := g₂.homogeneousComponent 1
      have hhc2 : q.homogeneousComponent 2 = L₁ * L₂ := hc2_eq_mul_of_top_mul hq_deg h1 h2 hprod
      have mkLin : ∀ (L : MvPolynomial (Fin m) K), L.IsHomogeneous 1 →
          ∃ φ : (Fin m → K) →ₗ[K] K, ∀ u, φ u = MvPolynomial.eval u L := fun L hL ↦ by
        obtain ⟨f, hf⟩ := eq_linearPart_of_isHomogeneous_one hL
        refine ⟨{
          toFun := fun u ↦ MvPolynomial.eval u L
          map_add' := fun u v ↦ by
            rw [hf]; simp only [Finsupp.sum, map_sum, map_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_X, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            rw [hf]; simp only [Finsupp.sum, map_sum, map_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring }, fun _ ↦ rfl⟩
      obtain ⟨φ₁, hφ₁⟩ := mkLin L₁ (MvPolynomial.homogeneousComponent_isHomogeneous 1 g₁)
      obtain ⟨φ₂, hφ₂⟩ := mkLin L₂ (MvPolynomial.homogeneousComponent_isHomogeneous 1 g₂)
      let U : Submodule K (Fin m → K) := LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂
      have hU_dim : m ≤ Module.finrank K U + 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (φ₁.prod φ₂)
        have hr2 : Module.finrank K (LinearMap.range (φ₁.prod φ₂)) ≤ 2 :=
          (Submodule.finrank_le _).trans (by simp [Module.finrank_prod])
        rw [LinearMap.ker_prod, Module.finrank_fin_fun] at hrn; dsimp only [U]; omega
      refine allenderWang_bilinear_dim_contradiction T hm10 hTinj U hU_dim fun u hu v ↦ ?_
      rw [← hB₀_eq u v]
      have hq_decomp : q = L₁ * L₂ + (q.homogeneousComponent 0 + q.homogeneousComponent 1) := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
        rw [hq_deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hhc2]; ring
      have hR_deg : (q.homogeneousComponent 0 + q.homogeneousComponent 1).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((totalDegree_le_of_isHomogeneous
            (MvPolynomial.homogeneousComponent_isHomogeneous 0 q)).trans (by decide))
          (totalDegree_le_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous 1 q)))
      have hR_zero := eval_second_diff_le_one hR_deg u v
      have hL_diff : MvPolynomial.eval (u + v) (L₁ * L₂) - MvPolynomial.eval u (L₁ * L₂) -
          MvPolynomial.eval v (L₁ * L₂) + MvPolynomial.eval 0 (L₁ * L₂) = 0 := by
        simp only [map_mul, ← hφ₁, ← hφ₂, map_add, map_zero,
          LinearMap.mem_ker.mp hu.1, LinearMap.mem_ker.mp hu.2]; ring
      rw [hq_decomp]; simp only [map_add] at hR_zero ⊢; linear_combination hL_diff + hR_zero

/-- `allenderWangFamily F` does not lie in `VPk 2 .g F` over any field `F`. -/
theorem allenderWangFamily_not_mem_VP2 (F : Type u) [Field F] :
    allenderWangFamily F ∉ VPk 2 .g F := by
  rintro ⟨-, _, -, hB⟩; obtain ⟨B, -, -, hev⟩ := hB 0
  exact allenderWang_not_computable_width2 F B hev

/-- `allenderWangFamily F` belongs to `VPe F` over any field `F`. -/
theorem allenderWangFamily_mem_VPe (F : Type u) [Field F] :
    allenderWangFamily F ∈ VPe F := by
  let φ : AlgebraicFormula F (Fin 16) :=
    AlgebraicFormula.sumFin fun i : Fin 8 ↦
      (AlgebraicFormula.var ⟨2 * i.val, by omega⟩).mul
        (AlgebraicFormula.var ⟨2 * i.val + 1, by omega⟩)
  refine ⟨PolynomiallyBounded.const 16, fun _ ↦ φ.leafSize,
    PolynomiallyBounded.const φ.leafSize, fun _ ↦ ⟨φ, le_rfl, ?_⟩⟩
  simp [φ, allenderWangFamily, allenderWangPoly, AlgebraicFormula.toMvPolynomial_sumFin]

/-- Strict separation `VPk 2 .g F ⊂ VPe F` (`VP₂ ⊊ VPₑ`) over any field `F` (Allender–Wang [2]
combined with Proposition 7.1). -/
theorem VPk2_ssubset_VPe (F : Type u) [Field F] :
    VPk 2 .g F ⊆ VPe F ∧ VPk 2 .g F ≠ VPe F := by
  refine ⟨proposition_7_1_g (by decide) F, fun heq ↦ ?_⟩
  have hmem := allenderWangFamily_mem_VPe F
  rw [← heq] at hmem; exact allenderWangFamily_not_mem_VP2 F hmem

end Papers.lipics_ccc_2017_20
