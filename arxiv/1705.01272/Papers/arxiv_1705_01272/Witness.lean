module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozsef Solymosi, Ching Wong, "Intersecting
   hexagons in 3-space", arXiv:1705.01272 (v3), https://arxiv.org/abs/1705.01272. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1705_01272.ExtremalBounds

import Mathlib.Data.Fintype.EquivFin

/-!
# Canonical Fat Hexagon Non-Vacuity Witness

This module constructs `canonicalFatHexagon`, an explicit equilateral non-regular planar strictly
convex hexagon in `EuclideanSpace ℝ (Fin 3)` with all six side lengths equal to `2`, right
interior angles `π / 2` (`90°`) at odd vertices `1, 3, 5`, and `5π / 6` (`150°`) interior angles
at even vertices `0, 2, 4`, witnessing simultaneous non-vacuity of `IsFatHexagon c α` across all
`1 ≤ c` and `0 < α < π / 2` (`one_le_maxFatHexagons`).

## Main declarations

* `Papers.arxiv_1705_01272.canonicalFatHexagon`: explicit equilateral `(c, α)`-fat hexagon in the
  `xy`-plane of `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_1705_01272.isFatHexagon_canonicalFatHexagon`: simultaneous fatness across all
  `1 ≤ c` and `0 < α < π / 2`.
* `Papers.arxiv_1705_01272.one_le_maxFatHexagons`: `1 ≤ maxFatHexagons c α n` for all `1 ≤ c`,
  `0 < α < π / 2`, and `6 ≤ n`.

## Source correspondence

* Section 1.2 (`arXiv:1705.01272v3`, `Hexagons.tex`, lines 148–164, Definition 4 & Theorem 5):
  `canonicalFatHexagon`, `isFatHexagon_canonicalFatHexagon`, `one_le_maxFatHexagons`.
-/

public section

open Set EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_1705_01272

/-- Isometric embedding `(x, y) ↦ (x, y, 0)` of `EuclideanSpace ℝ (Fin 2)` into
`EuclideanSpace ℝ (Fin 3)`. -/
private noncomputable def xyPlaneIsometry :
    EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometry.toAffineIsometry
    { toFun := fun x ↦ !₂[x 0, x 1, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_two]
        simp }

private noncomputable def canonicalPlanarHexagon : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
  ⟨![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 2 + Real.sqrt 3],
    !₂[1 - Real.sqrt 3, 1 + Real.sqrt 3], !₂[-Real.sqrt 3, 1]]⟩

/-- Canonical equilateral non-regular hexagon in the `xy`-plane of `ℝ³` with all six side lengths
equal to `2`, right interior angles `π / 2` (`90°`) at odd vertices `1, 3, 5`, and `5π / 6`
(`150°`) interior angles at even vertices `0, 2, 4`, witnessing non-vacuity of `IsFatHexagon c α`
simultaneously across all `1 ≤ c` and `0 < α < π / 2`. -/
noncomputable def canonicalFatHexagon : Polygon (EuclideanSpace ℝ (Fin 3)) 6 :=
  canonicalPlanarHexagon.map xyPlaneIsometry.toAffineMap

private lemma isStrictlyPosConvex_canonicalPlanarHexagon :
    canonicalPlanarHexagon.IsStrictlyPosConvex stdPlaneOrientation := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, stdPlaneOrientation_areaForm_apply]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd] at hki hkr ⊢
  all_goals try exact (hki rfl).elim
  all_goals try exact (hkr rfl).elim
  all_goals
    simp only [canonicalPlanarHexagon, vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hs_pos, hs_sq]

private lemma edgeLength_canonicalFatHexagon (i : Fin 6) :
    canonicalFatHexagon.edgeLength i = 2 := by
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [canonicalFatHexagon, Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply,
    AffineIsometry.coe_toAffineMap, xyPlaneIsometry.isometry.dist_eq]
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;>
    · simp only [canonicalPlanarHexagon, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, finRotate_apply, Fin.reduceAdd, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [hs_sq]

private lemma odd_interiorAngle_canonicalFatHexagon {i : Fin 6}
    (hi : i ∈ ({1, 3, 5} : Finset (Fin 6))) :
    polygonInteriorAngle canonicalFatHexagon i = Real.pi / 2 := by
  rw [canonicalFatHexagon, polygonInteriorAngle_map_affineIsometry,
    EuclideanGeometry.angle, InnerProductGeometry.angle]
  suffices hinner : ⟪canonicalPlanarHexagon ((finRotate 6).symm i) -ᵥ canonicalPlanarHexagon i,
      canonicalPlanarHexagon (finRotate 6 i) -ᵥ canonicalPlanarHexagon i⟫ = 0 by
    rw [hinner, zero_div, Real.arccos_zero]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  have h1 : (finRotate 6).symm 1 = 0 := by decide
  have h3 : (finRotate 6).symm 3 = 2 := by decide
  have h5 : (finRotate 6).symm 5 = 4 := by decide
  fin_cases i
  all_goals simp at hi
  all_goals
    simp only [h1, h3, h5, canonicalPlanarHexagon, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, finRotate_apply, Fin.reduceAdd, vsub_eq_sub, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- `canonicalFatHexagon` is `(c, α)`-fat for every `1 ≤ c` and `α ≤ π / 2`. -/
theorem isFatHexagon_canonicalFatHexagon {c α : ℝ} (hc : 1 ≤ c) (hαpi : α ≤ Real.pi / 2) :
    IsFatHexagon c α canonicalFatHexagon := by
  refine ⟨⟨xyPlaneIsometry, canonicalPlanarHexagon, rfl,
    isStrictlyPosConvex_canonicalPlanarHexagon⟩, fun i j ↦ ?_, {1, 3, 5}, by decide, ?_, ?_⟩
  · rw [edgeLength_canonicalFatHexagon, edgeLength_canonicalFatHexagon, div_self (by norm_num)]
    exact ⟨div_le_one_of_le₀ hc (by linarith), hc⟩
  · intro i hi j hj hij
    fin_cases i <;> fin_cases j <;> simp_all [areAdjacentVertices_iff]
  · intro i hi
    rw [odd_interiorAngle_canonicalFatHexagon hi]
    exact ⟨hαpi, by linarith⟩

/-- For every `1 ≤ c`, `α ≤ π / 2`, and `6 ≤ n`, at least one `(c, α)`-fat hexagon exists on
`n` points in `3`-space: `1 ≤ maxFatHexagons c α n`. -/
theorem one_le_maxFatHexagons {c α : ℝ} {n : ℕ} (hc : 1 ≤ c) (hαpi : α ≤ Real.pi / 2)
    (hn : 6 ≤ n) :
    1 ≤ maxFatHexagons c α n := by
  classical
  have hfat := isFatHexagon_canonicalFatHexagon hc hαpi
  have hinf : Infinite (EuclideanSpace ℝ (Fin 3)) :=
    Infinite.of_injective (fun m : ℕ ↦ !₂[(m : ℝ), 0, 0]) fun a b hab ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hab
      exact Nat.cast_injective this
  let S₀ : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image canonicalFatHexagon
  have hS₀_card : S₀.card = 6 := by
    simpa [S₀] using Finset.card_image_of_injective Finset.univ hfat.1.injective
  obtain ⟨S, hS₀_sub, hS_card⟩ :=
    Infinite.exists_superset_card_eq S₀ n (hS₀_card.le.trans hn)
  refine le_maxFatHexagons_of_exists ⟨S, {canonicalFatHexagon}, hS_card, ?_,
    by simp, by simp⟩
  intro H hH
  rw [Finset.mem_singleton] at hH
  subst hH
  refine ⟨hfat, ?_⟩
  rw [Polygon.vertexSet_def, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
  exact Finset.coe_subset.mpr hS₀_sub

end Papers.arxiv_1705_01272
