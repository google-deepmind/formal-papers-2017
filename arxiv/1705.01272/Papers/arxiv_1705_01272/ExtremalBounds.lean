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

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_1705_01272.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Extremal Monotonicity, Elementary Upper Bounds, and the Shared-Diagonal Lemma

This module establishes the boundedness and characterization lemmas for `f₁`, `f₂`, `f₃`,
`f₃Strong`, `maxFatHexagons`, and `maxFatHexagonsStrong`, the monotonicity chains
`f₁ ≤ f₂ ≤ f₃ ≤ f₃Strong`, `f_i(n, k + 1) ≤ f_i(n, k)` for `k ≥ 3`, the elementary quadratic
upper bound `f₁(n, k) ≤ n(n - 1) / 6` (and `< n² / 6` for `1 ≤ n`), and the shared-diagonal
strong heavy-intersection lemma from Section 1 of József Solymosi and Ching Wong, *Intersecting
hexagons in 3-space* (`arXiv:1705.01272v3`, `Hexagons.tex`).

## Main declarations

* `Papers.arxiv_1705_01272.IsConvexPlanarPolygon.intersectStronglyBadly_of_three_le_ncard_inter`,
  `Papers.arxiv_1705_01272.IsConvexPlanarPolygon.intersectStronglyBadly_of_vertexSet_eq`,
  `Papers.arxiv_1705_01272.injOn_vertexSet_of_pairwise_not_intersectStronglyBadly`,
  `Papers.arxiv_1705_01272.card_le_choose_of_pairwise_not_intersectStronglyBadly`.
* `Papers.arxiv_1705_01272.f₁_le_f₂`, `Papers.arxiv_1705_01272.f₂_le_f₃`,
  `Papers.arxiv_1705_01272.f₃_le_f₃Strong`,
  `Papers.arxiv_1705_01272.maxFatHexagons_le_maxFatHexagonsStrong`,
  `Papers.arxiv_1705_01272.maxFatHexagons_le_f₃`.
* `Papers.arxiv_1705_01272.f₁_anti_right`, `Papers.arxiv_1705_01272.f₂_anti_right`,
  `Papers.arxiv_1705_01272.f₃_anti_right`, `Papers.arxiv_1705_01272.f₃Strong_anti_right`.
* `Papers.arxiv_1705_01272.six_mul_f₁_three_le`,
  `Papers.arxiv_1705_01272.f₁_le_mul_sub_one_div_six`,
  `Papers.arxiv_1705_01272.f₁_lt_sq_div_six`,
  `Papers.arxiv_1705_01272.intersectStronglyBadly_of_shared_diagonal`.

## Source correspondence

* Section 1.1 (`Hexagons.tex`, lines 90–96): `f₁_anti_right`, `six_mul_f₁_three_le`,
  `f₁_le_mul_sub_one_div_six`, `f₁_lt_sq_div_six`.
* Section 1.1 (`Hexagons.tex`, line 100): `f₁_le_f₂`, `f₂_anti_right`.
* Section 1.2 (`Hexagons.tex`, lines 129–135): `f₂_le_f₃`, `f₃_le_f₃Strong`,
  `f₃_anti_right`, `f₃Strong_anti_right`, `maxFatHexagons_le_maxFatHexagonsStrong`,
  `maxFatHexagons_le_f₃`, `intersectStronglyBadly_of_shared_diagonal`.
-/

@[expose] public section

open Set EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_1705_01272

private lemma centroid_three_mem_interior_hull_planar {k : ℕ}
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) k}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    {i₀ i₁ i₂ : Fin k} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ((3 : ℝ)⁻¹) • (Q i₀ + Q i₁ + Q i₂) ∈ interior (Q.hull ℝ) := by
  rw [hQ.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
  intro m
  let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    AffineMap.mk' (fun x ↦ stdPlaneOrientation.areaForm (Q.edgeVec m) (x -ᵥ Q m))
      (stdPlaneOrientation.areaForm (Q.edgeVec m)) (Q m) fun x ↦ by simp
  have hnn : ∀ r : Fin k, 0 ≤ φ (Q r) := fun r ↦
    Polygon.mem_closedEdgeHalfPlane_iff.mp
      (hQ.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane m r)
  have hex : ∃ r ∈ ({i₀, i₁, i₂} : Set (Fin k)), r ≠ m ∧ r ≠ finRotate k m := by
    by_contra! hall
    have ha0 := hall i₀ (by simp)
    have ha1 := hall i₁ (by simp)
    have ha2 := hall i₂ (by simp)
    by_cases h0m : i₀ = m
    · by_cases h1m : i₁ = m
      · exact h01 (h0m.trans h1m.symm)
      · by_cases h2m : i₂ = m
        · exact h02 (h0m.trans h2m.symm)
        · exact h12 ((ha1 h1m).trans (ha2 h2m).symm)
    · by_cases h1m : i₁ = m
      · by_cases h2m : i₂ = m
        · exact h12 (h1m.trans h2m.symm)
        · exact h02 ((ha0 h0m).trans (ha2 h2m).symm)
      · exact h01 ((ha0 h0m).trans (ha1 h1m).symm)
  have hval : φ (((3 : ℝ)⁻¹) • (Q i₀ + Q i₁ + Q i₂)) =
      ((3 : ℝ)⁻¹) * (φ (Q i₀) + φ (Q i₁) + φ (Q i₂)) := by
    let w : Fin 3 → ℝ := fun _ ↦ (3 : ℝ)⁻¹
    have hw : ∑ j : Fin 3, w j = 1 := by simp [w]
    have hcomb : Finset.univ.affineCombination ℝ ![Q i₀, Q i₁, Q i₂] w =
        ((3 : ℝ)⁻¹) • (Q i₀ + Q i₁ + Q i₂) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
      simp [w, smul_add]
    rw [← hcomb, Finset.map_affineCombination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
    simp [w, smul_eq_mul]
    ring
  rw [Polygon.mem_openEdgeHalfPlane_iff]
  change 0 < φ (((3 : ℝ)⁻¹) • (Q i₀ + Q i₁ + Q i₂))
  rw [hval]
  rcases hex with ⟨r, hr_mem, hrm, hrr⟩
  have hr_pos : 0 < φ (Q r) :=
    Polygon.mem_openEdgeHalfPlane_iff.mp (hQ.vertex_mem_openEdgeHalfPlane m r hrm hrr)
  have h0 := hnn i₀; have h1 := hnn i₁; have h2 := hnn i₂
  rcases hr_mem with rfl | rfl | rfl <;> linarith

private lemma centroid_three_mem_intrinsicInterior_hull {k : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) k} (hP : IsConvexPlanarPolygon P)
    {i₀ i₁ i₂ : Fin k} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ((3 : ℝ)⁻¹) • (P i₀ + P i₁ + P i₂) ∈ intrinsicInterior ℝ (P.hull ℝ) := by
  rcases hP with ⟨ι, Q, hPeq, hQ⟩
  rw [IsConvexPlanarPolygon.intrinsicInterior_hull_eq hPeq hQ]
  refine ⟨((3 : ℝ)⁻¹) • (Q i₀ + Q i₁ + Q i₂),
    centroid_three_mem_interior_hull_planar hQ h01 h02 h12, ?_⟩
  let w : Fin 3 → ℝ := fun _ ↦ (3 : ℝ)⁻¹
  have hw : ∑ j : Fin 3, w j = 1 := by simp [w]
  have hcombQ : Finset.univ.affineCombination ℝ ![Q i₀, Q i₁, Q i₂] w =
      ((3 : ℝ)⁻¹) • (Q i₀ + Q i₁ + Q i₂) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
    simp [w, smul_add]
  have hcombP : Finset.univ.affineCombination ℝ ![P i₀, P i₁, P i₂] w =
      ((3 : ℝ)⁻¹) • (P i₀ + P i₁ + P i₂) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
    simp [w, smul_add]
  have hmap := Finset.univ.map_affineCombination ![Q i₀, Q i₁, Q i₂] w hw ι.toAffineMap
  have hpts : ι.toAffineMap ∘ ![Q i₀, Q i₁, Q i₂] = ![P i₀, P i₁, P i₂] := by
    ext j; fin_cases j <;> simp [hPeq]
  calc
    ι (((3 : ℝ)⁻¹) • (Q i₀ + Q i₁ + Q i₂))
        = ι.toAffineMap (Finset.univ.affineCombination ℝ ![Q i₀, Q i₁, Q i₂] w) := by
          rw [← hcombQ]; rfl
    _ = Finset.univ.affineCombination ℝ ![P i₀, P i₁, P i₂] w := by rw [hmap, hpts]
    _ = ((3 : ℝ)⁻¹) • (P i₀ + P i₁ + P i₂) := hcombP

/-- Any two planar strictly convex polygons in `3`-space sharing at least `3` vertices intersect
strongly heavily (`IntersectStronglyBadly`). -/
theorem IsConvexPlanarPolygon.intersectStronglyBadly_of_three_le_ncard_inter {k₁ k₂ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁} {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂}
    (h₁ : IsConvexPlanarPolygon P₁) (h₂ : IsConvexPlanarPolygon P₂)
    (hcard : 3 ≤ (P₁.vertexSet ∩ P₂.vertexSet).ncard) :
    IntersectStronglyBadly P₁ P₂ := by
  have hfin : (P₁.vertexSet ∩ P₂.vertexSet).Finite :=
    P₁.finite_vertexSet.subset inter_subset_left
  have hfincard : 3 ≤ hfin.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hfincard
  rw [Finset.card_eq_three] at hTcard
  rcases hTcard with ⟨a, b, c, hab, hbc, hac, rfl⟩
  have ha : a ∈ P₁.vertexSet ∩ P₂.vertexSet :=
    (hfin.mem_toFinset).mp (hTsub (by simp))
  have hb : b ∈ P₁.vertexSet ∩ P₂.vertexSet :=
    (hfin.mem_toFinset).mp (hTsub (by simp))
  have hc : c ∈ P₁.vertexSet ∩ P₂.vertexSet :=
    (hfin.mem_toFinset).mp (hTsub (by simp))
  rcases ha.1 with ⟨i₀, hi₀⟩
  rcases hb.1 with ⟨i₁, hi₁⟩
  rcases hc.1 with ⟨i₂, hi₂⟩
  rcases ha.2 with ⟨j₀, hj₀⟩
  rcases hb.2 with ⟨j₁, hj₁⟩
  rcases hc.2 with ⟨j₂, hj₂⟩
  refine ⟨⟨a, ha⟩, ((3 : ℝ)⁻¹) • (a + b + c), ?_, ?_⟩
  · rw [← hi₀, ← hi₁, ← hi₂]
    exact centroid_three_mem_intrinsicInterior_hull h₁
      (fun h ↦ hab (by rw [← hi₀, ← hi₁, h]))
      (fun h ↦ hbc (by rw [← hi₀, ← hi₂, h]))
      (fun h ↦ hac (by rw [← hi₁, ← hi₂, h]))
  · rw [← hj₀, ← hj₁, ← hj₂]
    exact centroid_three_mem_intrinsicInterior_hull h₂
      (fun h ↦ hab (by rw [← hj₀, ← hj₁, h]))
      (fun h ↦ hbc (by rw [← hj₀, ← hj₂, h]))
      (fun h ↦ hac (by rw [← hj₁, ← hj₂, h]))

/-- Any two planar strictly convex polygons in `3`-space with the same vertex set intersect
strongly heavily (`IntersectStronglyBadly`). -/
theorem IsConvexPlanarPolygon.intersectStronglyBadly_of_vertexSet_eq {k₁ k₂ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁} {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂}
    (h₁ : IsConvexPlanarPolygon P₁) (h₂ : IsConvexPlanarPolygon P₂)
    (heq : P₁.vertexSet = P₂.vertexSet) :
    IntersectStronglyBadly P₁ P₂ :=
  h₁.intersectStronglyBadly_of_three_le_ncard_inter h₂
    (by rw [← heq, inter_self, h₁.ncard_vertexSet]; exact h₁.three_le)

/-- In any family `F` of planar strictly convex `k`-gons without strong heavy intersections
(`IntersectStronglyBadly`), the map `Polygon.vertexSet` is injective on `F`. -/
theorem injOn_vertexSet_of_pairwise_not_intersectStronglyBadly {k : ℕ}
    {F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)}
    (hconv : ∀ P ∈ F, IsConvexPlanarPolygon P)
    (hpw : (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
      (fun P₁ P₂ ↦ ¬ IntersectStronglyBadly P₁ P₂)) :
    (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).InjOn Polygon.vertexSet := by
  intro P₁ hP₁ P₂ hP₂ heq
  by_contra hne
  exact hpw hP₁ hP₂ hne
    ((hconv P₁ hP₁).intersectStronglyBadly_of_vertexSet_eq (hconv P₂ hP₂) heq)

/-- Any family `F` of planar strictly convex `k`-gons on an `n`-point set `S` in `3`-space without
strong heavy intersections (`IntersectStronglyBadly`) has cardinality at most `n.choose k`. -/
theorem card_le_choose_of_pairwise_not_intersectStronglyBadly {n k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    {F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)}
    (hS : S.card = n)
    (hF : ∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3))))
    (hpw : (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
      (fun P₁ P₂ ↦ ¬ IntersectStronglyBadly P₁ P₂)) :
    F.card ≤ n.choose k := by
  classical
  let vFin : Polygon (EuclideanSpace ℝ (Fin 3)) k → Finset (EuclideanSpace ℝ (Fin 3)) :=
    fun P ↦ Finset.univ.image P
  have hv_coe : ∀ P, (vFin P : Set (EuclideanSpace ℝ (Fin 3))) = P.vertexSet := fun P ↦ by
    simp [vFin, Polygon.vertexSet_def]
  have hmaps : ∀ P ∈ F, vFin P ∈ S.powersetCard k := fun P hP ↦ by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.coe_subset.mp (hv_coe P ▸ (hF P hP).2), ?_⟩
    simpa [vFin] using Finset.card_image_of_injective Finset.univ (hF P hP).1.injective
  have hinj : (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).InjOn vFin := by
    intro P₁ hP₁ P₂ hP₂ heq
    exact injOn_vertexSet_of_pairwise_not_intersectStronglyBadly
      (fun P hP ↦ (hF P hP).1) hpw hP₁ hP₂
      (by rw [← hv_coe P₁, ← hv_coe P₂, heq])
  calc
    F.card ≤ (S.powersetCard k).card := Finset.card_le_card_of_injOn vFin hmaps hinj
    _ = S.card.choose k := Finset.card_powersetCard k S
    _ = n.choose k := by rw [hS]

private lemma exists_finset_euclideanSpace_card (n : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), S.card = n := by
  have hinf : Infinite (EuclideanSpace ℝ (Fin 3)) :=
    Infinite.of_injective (fun m : ℕ ↦ !₂[(m : ℝ), 0, 0]) fun a b hab ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hab
      exact Nat.cast_injective this
  obtain ⟨S, -, hcard⟩ :=
    Infinite.exists_superset_card_eq (∅ : Finset (EuclideanSpace ℝ (Fin 3))) n (Nat.zero_le n)
  exact ⟨S, hcard⟩

private lemma bddAbove_f₁_set (n k : ℕ) :
    BddAbove {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise AlmostDisjoint ∧
      F.card = m} := by
  refine ⟨n.choose k, ?_⟩
  rintro _ ⟨S, F, hS, hF, hpw, rfl⟩
  exact card_le_choose_of_pairwise_not_intersectStronglyBadly hS hF
    (fun P₁ hP₁ P₂ hP₂ hne hsb ↦ not_intersectBadly_of_intersectsInAtMostEdge
      (hF P₁ hP₁).1 (hF P₂ hP₂).1 (hpw hP₁ hP₂ hne).intersectsInAtMostEdge hsb.intersectBadly)

private lemma bddAbove_f₂_set (n k : ℕ) :
    BddAbove {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise IntersectsInAtMostEdge ∧
      F.card = m} := by
  refine ⟨n.choose k, ?_⟩
  rintro _ ⟨S, F, hS, hF, hpw, rfl⟩
  exact card_le_choose_of_pairwise_not_intersectStronglyBadly hS hF
    (fun P₁ hP₁ P₂ hP₂ hne hsb ↦ not_intersectBadly_of_intersectsInAtMostEdge
      (hF P₁ hP₁).1 (hF P₂ hP₂).1 (hpw hP₁ hP₂ hne) hsb.intersectBadly)

private lemma bddAbove_f₃_set (n k : ℕ) :
    BddAbove {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
        (fun P₁ P₂ ↦ ¬ IntersectBadly P₁ P₂) ∧
      F.card = m} := by
  refine ⟨n.choose k, ?_⟩
  rintro _ ⟨S, F, hS, hF, hpw, rfl⟩
  exact card_le_choose_of_pairwise_not_intersectStronglyBadly hS hF
    (fun P₁ hP₁ P₂ hP₂ hne hsb ↦ hpw hP₁ hP₂ hne hsb.intersectBadly)

private lemma bddAbove_f₃Strong_set (n k : ℕ) :
    BddAbove {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
        (fun P₁ P₂ ↦ ¬ IntersectStronglyBadly P₁ P₂) ∧
      F.card = m} := by
  refine ⟨n.choose k, ?_⟩
  rintro _ ⟨S, F, hS, hF, hpw, rfl⟩
  exact card_le_choose_of_pairwise_not_intersectStronglyBadly hS hF hpw

private lemma bddAbove_maxFatHexagons_set (c α : ℝ) (n : ℕ) :
    BddAbove {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
      S.card = n ∧
      (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
        (fun H₁ H₂ ↦ ¬ IntersectBadly H₁ H₂) ∧
      F.card = m} := by
  refine ⟨n.choose 6, ?_⟩
  rintro _ ⟨S, F, hS, hF, hpw, rfl⟩
  exact card_le_choose_of_pairwise_not_intersectStronglyBadly hS
    (fun H hH ↦ ⟨(hF H hH).1.1, (hF H hH).2⟩)
    (fun H₁ hH₁ H₂ hH₂ hne hsb ↦ hpw hH₁ hH₂ hne hsb.intersectBadly)

private lemma bddAbove_maxFatHexagonsStrong_set (c α : ℝ) (n : ℕ) :
    BddAbove {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
      S.card = n ∧
      (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
        (fun H₁ H₂ ↦ ¬ IntersectStronglyBadly H₁ H₂) ∧
      F.card = m} := by
  refine ⟨n.choose 6, ?_⟩
  rintro _ ⟨S, F, hS, hF, hpw, rfl⟩
  exact card_le_choose_of_pairwise_not_intersectStronglyBadly hS
    (fun H hH ↦ ⟨(hF H hH).1.1, (hF H hH).2⟩) hpw

/-- Lower bound principle for `f₁`: any admissible family `F` of size at least `m` witnesses
`m ≤ f₁ n k`. -/
theorem le_f₁_of_exists {n k m : ℕ}
    (h : ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise AlmostDisjoint ∧
      m ≤ F.card) :
    m ≤ f₁ n k := by
  rcases h with ⟨S, F, hS, hF, hpw, hm⟩
  exact hm.trans (le_csSup (bddAbove_f₁_set n k) ⟨S, F, hS, hF, hpw, rfl⟩)

/-- Upper bound characterization for `f₁ n k`. -/
theorem f₁_le_iff {n k B : ℕ} :
    f₁ n k ≤ B ↔
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 3)))
        (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
        S.card = n →
        (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) →
        (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise AlmostDisjoint →
        F.card ≤ B := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_euclideanSpace_card n
  rw [f₁_def, csSup_le_iff (bddAbove_f₁_set n k) ⟨0, S₀, ∅, hS₀, by simp, by simp, rfl⟩]
  refine ⟨fun H S F hS hF hpw ↦ H F.card ⟨S, F, hS, hF, hpw, rfl⟩, fun H _ ha ↦ ?_⟩
  rcases ha with ⟨S, F, hS, hF, hpw, rfl⟩
  exact H S F hS hF hpw

/-- Lower bound principle for `f₂`. -/
theorem le_f₂_of_exists {n k m : ℕ}
    (h : ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise IntersectsInAtMostEdge ∧
      m ≤ F.card) :
    m ≤ f₂ n k := by
  rcases h with ⟨S, F, hS, hF, hpw, hm⟩
  exact hm.trans (le_csSup (bddAbove_f₂_set n k) ⟨S, F, hS, hF, hpw, rfl⟩)

/-- Upper bound characterization for `f₂ n k`. -/
theorem f₂_le_iff {n k B : ℕ} :
    f₂ n k ≤ B ↔
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 3)))
        (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
        S.card = n →
        (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) →
        (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise IntersectsInAtMostEdge →
        F.card ≤ B := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_euclideanSpace_card n
  rw [f₂_def, csSup_le_iff (bddAbove_f₂_set n k) ⟨0, S₀, ∅, hS₀, by simp, by simp, rfl⟩]
  refine ⟨fun H S F hS hF hpw ↦ H F.card ⟨S, F, hS, hF, hpw, rfl⟩, fun H _ ha ↦ ?_⟩
  rcases ha with ⟨S, F, hS, hF, hpw, rfl⟩
  exact H S F hS hF hpw

/-- Lower bound principle for `f₃`. -/
theorem le_f₃_of_exists {n k m : ℕ}
    (h : ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
        (fun P₁ P₂ ↦ ¬ IntersectBadly P₁ P₂) ∧
      m ≤ F.card) :
    m ≤ f₃ n k := by
  rcases h with ⟨S, F, hS, hF, hpw, hm⟩
  exact hm.trans (le_csSup (bddAbove_f₃_set n k) ⟨S, F, hS, hF, hpw, rfl⟩)

/-- Upper bound characterization for `f₃ n k`. -/
theorem f₃_le_iff {n k B : ℕ} :
    f₃ n k ≤ B ↔
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 3)))
        (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
        S.card = n →
        (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) →
        (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
          (fun P₁ P₂ ↦ ¬ IntersectBadly P₁ P₂) →
        F.card ≤ B := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_euclideanSpace_card n
  rw [f₃_def, csSup_le_iff (bddAbove_f₃_set n k) ⟨0, S₀, ∅, hS₀, by simp, by simp, rfl⟩]
  refine ⟨fun H S F hS hF hpw ↦ H F.card ⟨S, F, hS, hF, hpw, rfl⟩, fun H _ ha ↦ ?_⟩
  rcases ha with ⟨S, F, hS, hF, hpw, rfl⟩
  exact H S F hS hF hpw

/-- Lower bound principle for `f₃Strong`. -/
theorem le_f₃Strong_of_exists {n k m : ℕ}
    (h : ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
        (fun P₁ P₂ ↦ ¬ IntersectStronglyBadly P₁ P₂) ∧
      m ≤ F.card) :
    m ≤ f₃Strong n k := by
  rcases h with ⟨S, F, hS, hF, hpw, hm⟩
  exact hm.trans (le_csSup (bddAbove_f₃Strong_set n k) ⟨S, F, hS, hF, hpw, rfl⟩)

/-- Upper bound characterization for `f₃Strong n k`. -/
theorem f₃Strong_le_iff {n k B : ℕ} :
    f₃Strong n k ≤ B ↔
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 3)))
        (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
        S.card = n →
        (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) →
        (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
          (fun P₁ P₂ ↦ ¬ IntersectStronglyBadly P₁ P₂) →
        F.card ≤ B := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_euclideanSpace_card n
  rw [f₃Strong_def, csSup_le_iff (bddAbove_f₃Strong_set n k)
    ⟨0, S₀, ∅, hS₀, by simp, by simp, rfl⟩]
  refine ⟨fun H S F hS hF hpw ↦ H F.card ⟨S, F, hS, hF, hpw, rfl⟩, fun H _ ha ↦ ?_⟩
  rcases ha with ⟨S, F, hS, hF, hpw, rfl⟩
  exact H S F hS hF hpw

/-- Lower bound principle for `maxFatHexagons`. -/
theorem le_maxFatHexagons_of_exists {c α : ℝ} {n m : ℕ}
    (h : ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
      S.card = n ∧
      (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
        (fun H₁ H₂ ↦ ¬ IntersectBadly H₁ H₂) ∧
      m ≤ F.card) :
    m ≤ maxFatHexagons c α n := by
  rcases h with ⟨S, F, hS, hF, hpw, hm⟩
  exact hm.trans (le_csSup (bddAbove_maxFatHexagons_set c α n) ⟨S, F, hS, hF, hpw, rfl⟩)

/-- Upper bound characterization for `maxFatHexagons c α n`. -/
theorem maxFatHexagons_le_iff {c α : ℝ} {n B : ℕ} :
    maxFatHexagons c α n ≤ B ↔
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 3)))
        (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
        S.card = n →
        (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) →
        (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
          (fun H₁ H₂ ↦ ¬ IntersectBadly H₁ H₂) →
        F.card ≤ B := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_euclideanSpace_card n
  rw [maxFatHexagons_def, csSup_le_iff (bddAbove_maxFatHexagons_set c α n)
    ⟨0, S₀, ∅, hS₀, by simp, by simp, rfl⟩]
  refine ⟨fun H S F hS hF hpw ↦ H F.card ⟨S, F, hS, hF, hpw, rfl⟩, fun H _ ha ↦ ?_⟩
  rcases ha with ⟨S, F, hS, hF, hpw, rfl⟩
  exact H S F hS hF hpw

/-- Lower bound principle for `maxFatHexagonsStrong`. -/
theorem le_maxFatHexagonsStrong_of_exists {c α : ℝ} {n m : ℕ}
    (h : ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
      S.card = n ∧
      (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
        (fun H₁ H₂ ↦ ¬ IntersectStronglyBadly H₁ H₂) ∧
      m ≤ F.card) :
    m ≤ maxFatHexagonsStrong c α n := by
  rcases h with ⟨S, F, hS, hF, hpw, hm⟩
  exact hm.trans (le_csSup (bddAbove_maxFatHexagonsStrong_set c α n) ⟨S, F, hS, hF, hpw, rfl⟩)

/-- Upper bound characterization for `maxFatHexagonsStrong c α n`. -/
theorem maxFatHexagonsStrong_le_iff {c α : ℝ} {n B : ℕ} :
    maxFatHexagonsStrong c α n ≤ B ↔
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 3)))
        (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
        S.card = n →
        (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) →
        (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
          (fun H₁ H₂ ↦ ¬ IntersectStronglyBadly H₁ H₂) →
        F.card ≤ B := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_euclideanSpace_card n
  rw [maxFatHexagonsStrong_def, csSup_le_iff (bddAbove_maxFatHexagonsStrong_set c α n)
    ⟨0, S₀, ∅, hS₀, by simp, by simp, rfl⟩]
  refine ⟨fun H S F hS hF hpw ↦ H F.card ⟨S, F, hS, hF, hpw, rfl⟩, fun H _ ha ↦ ?_⟩
  rcases ha with ⟨S, F, hS, hF, hpw, rfl⟩
  exact H S F hS hF hpw

/-- `f₁(n, k) ≤ f₂(n, k)` for all `n, k`. -/
theorem f₁_le_f₂ (n k : ℕ) : f₁ n k ≤ f₂ n k := by
  rw [f₁_le_iff]
  intro S F hS hF hpw
  exact le_f₂_of_exists ⟨S, F, hS, hF,
    fun _ h₁ _ h₂ hne ↦ (hpw h₁ h₂ hne).intersectsInAtMostEdge, le_rfl⟩

/-- `f₂(n, k) ≤ f₃(n, k)` for all `n, k`. -/
theorem f₂_le_f₃ (n k : ℕ) : f₂ n k ≤ f₃ n k := by
  rw [f₂_le_iff]
  intro S F hS hF hpw
  exact le_f₃_of_exists ⟨S, F, hS, hF,
    fun P₁ h₁ P₂ h₂ hne ↦ not_intersectBadly_of_intersectsInAtMostEdge
      (hF P₁ h₁).1 (hF P₂ h₂).1 (hpw h₁ h₂ hne), le_rfl⟩

/-- `f₃(n, k) ≤ f₃Strong(n, k)` for all `n, k`. -/
theorem f₃_le_f₃Strong (n k : ℕ) : f₃ n k ≤ f₃Strong n k := by
  rw [f₃_le_iff]
  intro S F hS hF hpw
  exact le_f₃Strong_of_exists ⟨S, F, hS, hF,
    fun _ h₁ _ h₂ hne hsb ↦ hpw h₁ h₂ hne hsb.intersectBadly, le_rfl⟩

/-- `maxFatHexagons c α n ≤ maxFatHexagonsStrong c α n` for all `c, α, n`. -/
theorem maxFatHexagons_le_maxFatHexagonsStrong (c α : ℝ) (n : ℕ) :
    maxFatHexagons c α n ≤ maxFatHexagonsStrong c α n := by
  rw [maxFatHexagons_le_iff]
  intro S F hS hF hpw
  exact le_maxFatHexagonsStrong_of_exists ⟨S, F, hS, hF,
    fun _ h₁ _ h₂ hne hsb ↦ hpw h₁ h₂ hne hsb.intersectBadly, le_rfl⟩

/-- `maxFatHexagons c α n ≤ f₃ n 6` for all `c, α, n`. -/
theorem maxFatHexagons_le_f₃ (c α : ℝ) (n : ℕ) :
    maxFatHexagons c α n ≤ f₃ n 6 := by
  rw [maxFatHexagons_le_iff]
  intro S F hS hF hpw
  exact le_f₃_of_exists ⟨S, F, hS, fun H hH ↦ ⟨(hF H hH).1.1, (hF H hH).2⟩, hpw, le_rfl⟩

private lemma injOn_eraseVertex_zero {k : ℕ} (hk : 3 ≤ k)
    {F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1))}
    (hconv : ∀ P ∈ F, IsConvexPlanarPolygon P)
    (hpw : (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1))).Pairwise
      (fun P₁ P₂ ↦ ¬ IntersectStronglyBadly P₁ P₂)) :
    (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1))).InjOn
      (fun P ↦ P.eraseVertex 0) := by
  intro P₁ hP₁ P₂ hP₂ heq
  change P₁.eraseVertex 0 = P₂.eraseVertex 0 at heq
  by_contra hne
  have hsub : (P₁.eraseVertex 0).vertexSet ⊆ P₁.vertexSet ∩ P₂.vertexSet :=
    subset_inter (P₁.vertexSet_eraseVertex_subset 0)
      (by rw [heq]; exact P₂.vertexSet_eraseVertex_subset 0)
  have hncard_erase : (P₁.eraseVertex 0).vertexSet.ncard = k :=
    ((hconv P₁ hP₁).eraseVertex hk 0).ncard_vertexSet
  have hcard : k ≤ (P₁.vertexSet ∩ P₂.vertexSet).ncard :=
    le_of_eq_of_le hncard_erase.symm
      (Set.ncard_le_ncard hsub (P₁.finite_vertexSet.subset inter_subset_left))
  exact hpw hP₁ hP₂ hne
    ((hconv P₁ hP₁).intersectStronglyBadly_of_three_le_ncard_inter (hconv P₂ hP₂) (hk.trans hcard))

private lemma almostDisjoint_eraseVertex_zero {k : ℕ} (hk : 3 ≤ k)
    {P₁ P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    (h₁ : IsConvexPlanarPolygon P₁) (h₂ : IsConvexPlanarPolygon P₂)
    (had : AlmostDisjoint P₁ P₂) :
    AlmostDisjoint (P₁.eraseVertex 0) (P₂.eraseVertex 0) := by
  have hsub : (P₁.eraseVertex 0).hull ℝ ∩ (P₂.eraseVertex 0).hull ℝ ⊆
      P₁.hull ℝ ∩ P₂.hull ℝ :=
    inter_subset_inter (hull_eraseVertex_subset P₁ 0) (hull_eraseVertex_subset P₂ 0)
  rcases had with hempty | ⟨v, ⟨hv₁, hv₂⟩, hsingle⟩
  · exact Or.inl (subset_empty_iff.mp (hempty ▸ hsub))
  · rcases subset_singleton_iff_eq.mp (hsingle ▸ hsub) with hempty | heqv
    · exact Or.inl hempty
    · have hv_in : v ∈ (P₁.eraseVertex 0).hull ℝ ∩ (P₂.eraseVertex 0).hull ℝ :=
        heqv ▸ mem_singleton v
      have hv₁' : v ∈ (P₁.eraseVertex 0).vertexSet := by
        rw [← (h₁.eraseVertex hk 0).extremePoints_hull]
        exact inter_extremePoints_subset_extremePoints_of_subset (hull_eraseVertex_subset P₁ 0)
          ⟨hv_in.1, h₁.extremePoints_hull.symm ▸ hv₁⟩
      have hv₂' : v ∈ (P₂.eraseVertex 0).vertexSet := by
        rw [← (h₂.eraseVertex hk 0).extremePoints_hull]
        exact inter_extremePoints_subset_extremePoints_of_subset (hull_eraseVertex_subset P₂ 0)
          ⟨hv_in.2, h₂.extremePoints_hull.symm ▸ hv₂⟩
      exact Or.inr ⟨v, ⟨hv₁', hv₂'⟩, heqv⟩

private lemma extremePoints_segment_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    (segment ℝ x y).extremePoints ℝ = {x, y} := by
  refine Subset.antisymm (by rw [← convexHull_pair]; exact extremePoints_convexHull_subset) ?_
  have hleft : ∀ a b : EuclideanSpace ℝ (Fin 3), a ∈ (segment ℝ a b).extremePoints ℝ := by
    intro a b
    rw [mem_extremePoints_iff_left]
    refine ⟨left_mem_segment ℝ a b, fun u hu v hv hseg ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; rw [segment_same, mem_singleton_iff] at hu; exact hu
    · rw [segment_eq_image_lineMap] at hu hv
      rcases hu with ⟨s, hs, rfl⟩
      rcases hv with ⟨t, ht, rfl⟩
      rcases hseg with ⟨p, q, hp, hq, hpq, hcomb⟩
      have hin := congrArg (fun z ↦ ⟪z - a, b - a⟫) hcomb
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_self,
        inner_zero_left] at hin
      have hsub : p • (s • (b - a) + a) + q • (t • (b - a) + a) - a =
          (p * s + q * t) • (b - a) := by
        rw [smul_add, smul_add, smul_smul, smul_smul,
          show (p * s) • (b - a) + p • a + ((q * t) • (b - a) + q • a) =
            ((p * s) • (b - a) + (q * t) • (b - a)) + (p • a + q • a) by abel,
          ← add_smul, ← add_smul, hpq, one_smul, add_sub_cancel_right]
      rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq] at hin
      have hnsq : ‖b - a‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hab)))
      have hpsqt : p * s + q * t = 0 := (mul_eq_zero.mp hin).resolve_right hnsq
      have hs0 : s = 0 := by nlinarith [hs.1, ht.1]
      simp [hs0]
  intro z hz
  rcases hz with hzx | hzy
  · rw [hzx]; exact hleft x y
  · rw [hzy, segment_symm]; exact hleft y x

private lemma succAbove_zero_finRotate_cases {k : ℕ} (hk : 1 ≤ k) (m : Fin k) :
    (0 : Fin (k + 1)).succAbove (finRotate k m) =
        finRotate (k + 1) ((0 : Fin (k + 1)).succAbove m) ∨
      (finRotate (k + 1) ((0 : Fin (k + 1)).succAbove m) = 0 ∧
        (0 : Fin (k + 1)).succAbove (finRotate k m) = finRotate (k + 1) 0) := by
  have hm := m.isLt
  have h0 : (0 : Fin (k + 1)).val < k + 1 := Nat.zero_lt_succ k
  simp only [Fin.ext_iff, Fin.val_succAbove, Fin.coe_finRotate_eq_ite]
  split_ifs <;> omega

private lemma hull_eraseVertex_zero_inter_edgeSet {k : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1)} (hP : IsConvexPlanarPolygon P)
    (i : Fin (k + 1)) :
    (P.eraseVertex 0).hull ℝ ∩ P.edgeSet ℝ i =
      convexHull ℝ ((P.eraseVertex 0).vertexSet ∩ {P i, P (finRotate (k + 1) i)}) := by
  refine Subset.antisymm ?_ ?_
  · rcases hP with ⟨ι, Q, rfl, hQ⟩
    intro x ⟨hx_hull, hx_edge⟩
    rw [Q.eraseVertex_map ι.toAffineMap, Polygon.hull_map] at hx_hull
    rcases hx_hull with ⟨y, hy_hull, rfl⟩
    rw [Polygon.edgeSet_map] at hx_edge
    have hy_edge : y ∈ Q.edgeSet ℝ i := ι.injective.mem_set_image.mp hx_edge
    let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
      AffineMap.mk' (fun z ↦ stdPlaneOrientation.areaForm (Q.edgeVec i) (z -ᵥ Q i))
        (stdPlaneOrientation.areaForm (Q.edgeVec i)) (Q i) fun z ↦ by simp
    have hφ_y : φ y = 0 := by
      rw [Polygon.edgeSet_eq_image_edgePath] at hy_edge
      rcases hy_edge with ⟨s, -, rfl⟩
      change stdPlaneOrientation.areaForm (Q.edgeVec i)
        (AffineMap.lineMap (Q i) (Q (finRotate (k + 1) i)) s -ᵥ Q i) = 0
      rw [AffineMap.lineMap_apply, vadd_vsub, ← Polygon.edgeVec_def, map_smul,
        stdPlaneOrientation.areaForm_apply_self, smul_zero]
    classical
    rw [Polygon.hull_def, Polygon.vertexSet_def,
      convexHull_range_eq_exists_affineCombination] at hy_hull
    rcases hy_hull with ⟨s, w, hw_nn, hw_sum, rfl⟩
    have hφ_comb := s.map_affineCombination (Q.eraseVertex 0) w hw_sum φ
    rw [hφ_y, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hφ_comb
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦ mul_nonneg (hw_nn m hm)
      (Polygon.mem_closedEdgeHalfPlane_iff.mp
        (hQ.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i ((0 : Fin (k + 1)).succAbove m)))).mp
      hφ_comb.symm
    have hsupp : ∀ m ∈ s, w m ≠ 0 →
        (0 : Fin (k + 1)).succAbove m = i ∨
          (0 : Fin (k + 1)).succAbove m = finRotate (k + 1) i := by
      intro m hm hwm
      by_contra! hnot
      have hpos : 0 < φ (Q ((0 : Fin (k + 1)).succAbove m)) :=
        Polygon.mem_openEdgeHalfPlane_iff.mp
          (hQ.vertex_mem_openEdgeHalfPlane i _ hnot.1 hnot.2)
      exact hwm ((mul_eq_zero.mp (hall m hm)).resolve_right hpos.ne')
    let s' := s.filter fun m ↦ w m ≠ 0
    have hw_sum' : ∑ m ∈ s', w m = 1 := by
      rw [← hw_sum, Finset.sum_filter_of_ne]
      intro m _ hne; exact hne
    have hcomb_eq : s.affineCombination ℝ (Q.eraseVertex 0) w =
        s'.affineCombination ℝ (Q.eraseVertex 0) w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
        Finset.affineCombination_eq_linear_combination _ _ _ hw_sum',
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hwm
      · rfl
      · push Not at hwm; simp [hwm]
    change ι.toAffineMap (s.affineCombination ℝ (Q.eraseVertex 0) w) ∈ _
    rw [hcomb_eq, s'.map_affineCombination (Q.eraseVertex 0) w hw_sum' ι.toAffineMap,
      Finset.affineCombination_eq_linear_combination _ _ _ hw_sum']
    have hcm : s'.centerMass w (ι.toAffineMap ∘ Q.eraseVertex 0) =
        ∑ m ∈ s', w m • (ι.toAffineMap ∘ Q.eraseVertex 0) m := by
      rw [Finset.centerMass, hw_sum', inv_one, one_smul]
    rw [← hcm]
    refine Finset.centerMass_mem_convexHull s' (fun m hm ↦ hw_nn m (Finset.mem_filter.mp hm).1)
      (by simp [hw_sum']) fun m hm ↦ ?_
    obtain ⟨hm_s, hwm⟩ := Finset.mem_filter.mp hm
    refine ⟨⟨m, by simp [Q.eraseVertex_map]⟩, ?_⟩
    rcases hsupp m hm_s hwm with h1 | h2
    · exact Or.inl (by simp [Polygon.eraseVertex_apply, h1])
    · exact Or.inr (by simp [Polygon.eraseVertex_apply, h2])
  · refine convexHull_min (subset_inter ?_ ?_)
      (((P.eraseVertex 0).convex_hull ℝ).inter
        (by rw [Polygon.edgeSet, affineSegment_eq_segment]; exact convex_segment _ _))
    · exact inter_subset_left.trans ((P.eraseVertex 0).vertexSet_subset_hull ℝ)
    · rintro z ⟨-, rfl | rfl⟩
      exacts [P.apply_mem_edgeSet_self ℝ i, P.apply_finRotate_mem_edgeSet ℝ i]

private lemma exists_edge_eraseVertex_zero {k : ℕ} (hk : 3 ≤ k)
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1)} (hP : IsConvexPlanarPolygon P)
    (i : Fin (k + 1)) (hi0 : P i ∈ (P.eraseVertex 0).vertexSet)
    (hir : P (finRotate (k + 1) i) ∈ (P.eraseVertex 0).vertexSet) :
    ∃ i' : Fin k, (P.eraseVertex 0).edgeSet ℝ i' = P.edgeSet ℝ i := by
  rcases hi0 with ⟨i', hi'⟩
  rcases hir with ⟨r', hr'⟩
  have h1 : (0 : Fin (k + 1)).succAbove i' = i := hP.injective hi'
  have h2 : (0 : Fin (k + 1)).succAbove r' = finRotate (k + 1) i := hP.injective hr'
  have hir_ne0 : finRotate (k + 1) i ≠ 0 := h2 ▸ Fin.succ_ne_zero r'
  have hrot : (0 : Fin (k + 1)).succAbove (finRotate k i') = finRotate (k + 1) i := by
    rcases succAbove_zero_finRotate_cases (by omega) i' with horig | ⟨hmid, -⟩
    · exact horig.trans (congrArg (finRotate (k + 1)) h1)
    · exact (hir_ne0 (h1 ▸ hmid)).elim
  refine ⟨i', ?_⟩
  rw [Polygon.edgeSet, Polygon.edgeSet, Polygon.eraseVertex_apply, Polygon.eraseVertex_apply,
    h1, hrot]

private lemma intersectsInAtMostEdge_eraseVertex_zero {k : ℕ} (hk : 3 ≤ k)
    {P₁ P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    (h₁ : IsConvexPlanarPolygon P₁) (h₂ : IsConvexPlanarPolygon P₂)
    (he : IntersectsInAtMostEdge P₁ P₂) :
    IntersectsInAtMostEdge (P₁.eraseVertex 0) (P₂.eraseVertex 0) := by
  classical
  rcases he with had | ⟨i, j, hedge, hinter⟩
  · exact (almostDisjoint_eraseVertex_zero hk h₁ h₂ had).intersectsInAtMostEdge
  · set a := P₁ i
    set b := P₁ (finRotate (k + 1) i)
    have hab : a ≠ b := h₁.hasNondegenerateEdges i
    have hpair_eq : ({P₂ j, P₂ (finRotate (k + 1) j)} : Set (EuclideanSpace ℝ (Fin 3))) =
        {a, b} := by
      have hext := congrArg (fun s : Set _ ↦ s.extremePoints ℝ) hedge.symm
      simpa only [Polygon.edgeSet, affineSegment_eq_segment, extremePoints_segment_eq] using hext
    have hinter' : (P₁.eraseVertex 0).hull ℝ ∩ (P₂.eraseVertex 0).hull ℝ =
        (P₁.eraseVertex 0).hull ℝ ∩ P₁.edgeSet ℝ i ∩
          ((P₂.eraseVertex 0).hull ℝ ∩ P₂.edgeSet ℝ j) := by
      ext x
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩ ↦ ⟨hx1, hx2⟩⟩
      have hx_ab : x ∈ P₁.edgeSet ℝ i := hinter ▸
        ⟨hull_eraseVertex_subset P₁ 0 hx1, hull_eraseVertex_subset P₂ 0 hx2⟩
      exact ⟨⟨hx1, hx_ab⟩, ⟨hx2, hedge ▸ hx_ab⟩⟩
    rw [hull_eraseVertex_zero_inter_edgeSet h₁ i,
      hull_eraseVertex_zero_inter_edgeSet h₂ j, hpair_eq] at hinter'
    have hsub_iff : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))),
        (a ∈ S → b ∈ S → S ∩ {a, b} = {a, b}) ∧
        (a ∈ S → b ∉ S → S ∩ {a, b} = {a}) ∧
        (a ∉ S → b ∈ S → S ∩ {a, b} = {b}) ∧
        (a ∉ S → b ∉ S → S ∩ {a, b} = ∅) := fun S ↦
      ⟨fun ha hb ↦ by ext z; aesop, fun ha hb ↦ by ext z; aesop,
       fun ha hb ↦ by ext z; aesop, fun ha hb ↦ by ext z; aesop⟩
    change (P₁.eraseVertex 0).hull ℝ ∩ (P₂.eraseVertex 0).hull ℝ =
      convexHull ℝ ((P₁.eraseVertex 0).vertexSet ∩ {a, b}) ∩
        convexHull ℝ ((P₂.eraseVertex 0).vertexSet ∩ {a, b}) at hinter'
    by_cases ha1 : a ∈ (P₁.eraseVertex 0).vertexSet <;>
      by_cases hb1 : b ∈ (P₁.eraseVertex 0).vertexSet <;>
      by_cases ha2 : a ∈ (P₂.eraseVertex 0).vertexSet <;>
      by_cases hb2 : b ∈ (P₂.eraseVertex 0).vertexSet
    · obtain ⟨i', hi'⟩ := exists_edge_eraseVertex_zero hk h₁ i ha1 hb1
      obtain ⟨j', hj'⟩ := exists_edge_eraseVertex_zero hk h₂ j
        (by
          have : P₂ j ∈ ({a, b} : Set _) := hpair_eq ▸ by simp
          rcases this with hja | hjb <;> [exact hja ▸ ha2; exact hjb ▸ hb2])
        (by
          have : P₂ (finRotate (k + 1) j) ∈ ({a, b} : Set _) := hpair_eq ▸ by simp
          rcases this with hja | hjb <;> [exact hja ▸ ha2; exact hjb ▸ hb2])
      refine Or.inr ⟨i', j', by rw [hi', hj', hedge], ?_⟩
      rw [hinter', (hsub_iff _).1 ha1 hb1, (hsub_iff _).1 ha2 hb2, inter_self,
        convexHull_pair, hi', Polygon.edgeSet, affineSegment_eq_segment]
    · refine Or.inl (Or.inr ⟨a, ⟨ha1, ha2⟩, ?_⟩)
      rw [hinter', (hsub_iff _).1 ha1 hb1, (hsub_iff _).2.1 ha2 hb2, convexHull_pair,
        convexHull_singleton,
        inter_eq_right.mpr (singleton_subset_iff.mpr (left_mem_segment ℝ a b))]
    · refine Or.inl (Or.inr ⟨b, ⟨hb1, hb2⟩, ?_⟩)
      rw [hinter', (hsub_iff _).1 ha1 hb1, (hsub_iff _).2.2.1 ha2 hb2, convexHull_pair,
        convexHull_singleton,
        inter_eq_right.mpr (singleton_subset_iff.mpr (right_mem_segment ℝ a b))]
    · refine Or.inl (Or.inl ?_)
      rw [hinter', (hsub_iff _).2.2.2 ha2 hb2, convexHull_empty, inter_empty]
    · refine Or.inl (Or.inr ⟨a, ⟨ha1, ha2⟩, ?_⟩)
      rw [hinter', (hsub_iff _).2.1 ha1 hb1, (hsub_iff _).1 ha2 hb2, convexHull_pair,
        convexHull_singleton,
        inter_eq_left.mpr (singleton_subset_iff.mpr (left_mem_segment ℝ a b))]
    · refine Or.inl (Or.inr ⟨a, ⟨ha1, ha2⟩, ?_⟩)
      rw [hinter', (hsub_iff _).2.1 ha1 hb1, (hsub_iff _).2.1 ha2 hb2, convexHull_singleton,
        inter_self]
    · refine Or.inl (Or.inl ?_)
      rw [hinter', (hsub_iff _).2.1 ha1 hb1, (hsub_iff _).2.2.1 ha2 hb2, convexHull_singleton,
        convexHull_singleton, singleton_inter_eq_empty.mpr hab]
    · refine Or.inl (Or.inl ?_)
      rw [hinter', (hsub_iff _).2.2.2 ha2 hb2, convexHull_empty, inter_empty]
    · refine Or.inl (Or.inr ⟨b, ⟨hb1, hb2⟩, ?_⟩)
      rw [hinter', (hsub_iff _).2.2.1 ha1 hb1, (hsub_iff _).1 ha2 hb2, convexHull_pair,
        convexHull_singleton,
        inter_eq_left.mpr (singleton_subset_iff.mpr (right_mem_segment ℝ a b))]
    · refine Or.inl (Or.inl ?_)
      rw [hinter', (hsub_iff _).2.2.1 ha1 hb1, (hsub_iff _).2.1 ha2 hb2, convexHull_singleton,
        convexHull_singleton, singleton_inter_eq_empty.mpr hab.symm]
    · refine Or.inl (Or.inr ⟨b, ⟨hb1, hb2⟩, ?_⟩)
      rw [hinter', (hsub_iff _).2.2.1 ha1 hb1, (hsub_iff _).2.2.1 ha2 hb2, convexHull_singleton,
        inter_self]
    · refine Or.inl (Or.inl ?_)
      rw [hinter', (hsub_iff _).2.2.2 ha2 hb2, convexHull_empty, inter_empty]
    all_goals
      refine Or.inl (Or.inl ?_)
      rw [hinter', (hsub_iff _).2.2.2 ha1 hb1, convexHull_empty, empty_inter]

private lemma eraseVertex_zero_image_props {k : ℕ}
    [DecidableEq (Polygon (EuclideanSpace ℝ (Fin 3)) k)] (hk : 3 ≤ k)
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    {F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1))}
    (hF : ∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3))))
    (hpw : (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1))).Pairwise
      (fun P₁ P₂ ↦ ¬ IntersectStronglyBadly P₁ P₂)) :
    (∀ Q ∈ F.image (fun P : Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1) ↦ P.eraseVertex 0),
      IsConvexPlanarPolygon Q ∧ Q.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      F.card ≤
        (F.image (fun P : Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1) ↦ P.eraseVertex 0)).card := by
  have hinj :
      (F : Set _).InjOn (fun P : Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1) ↦ P.eraseVertex 0) :=
    injOn_eraseVertex_zero hk (fun P hP ↦ (hF P hP).1) hpw
  refine ⟨fun Q hQ ↦ ?_, (Finset.card_image_of_injOn hinj).ge⟩
  rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
  exact ⟨(hF P hP).1.eraseVertex hk 0, (P.vertexSet_eraseVertex_subset 0).trans (hF P hP).2⟩

/-- `f₁` decreases in `k` for `3 ≤ k`: `f₁(n, k + 1) ≤ f₁(n, k)`. -/
theorem f₁_anti_right (n : ℕ) {k : ℕ} (hk : 3 ≤ k) : f₁ n (k + 1) ≤ f₁ n k := by
  classical
  rw [f₁_le_iff]
  intro S F hS hF hpw
  obtain ⟨himg, hcard⟩ := eraseVertex_zero_image_props hk hF
    (fun P₁ h₁ P₂ h₂ hne hsb ↦ not_intersectBadly_of_intersectsInAtMostEdge
      (hF P₁ h₁).1 (hF P₂ h₂).1 (hpw h₁ h₂ hne).intersectsInAtMostEdge hsb.intersectBadly)
  refine le_f₁_of_exists ⟨S, F.image (fun P ↦ P.eraseVertex 0), hS, himg, ?_, hcard⟩
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  rcases Finset.mem_image.mp hQ₁ with ⟨P₁, hP₁, rfl⟩
  rcases Finset.mem_image.mp hQ₂ with ⟨P₂, hP₂, rfl⟩
  exact almostDisjoint_eraseVertex_zero hk (hF P₁ hP₁).1 (hF P₂ hP₂).1
    (hpw hP₁ hP₂ fun heq ↦ hne (congrArg (fun P ↦ P.eraseVertex 0) heq))

/-- `f₂` decreases in `k` for `3 ≤ k`: `f₂(n, k + 1) ≤ f₂(n, k)`. -/
theorem f₂_anti_right (n : ℕ) {k : ℕ} (hk : 3 ≤ k) : f₂ n (k + 1) ≤ f₂ n k := by
  classical
  rw [f₂_le_iff]
  intro S F hS hF hpw
  obtain ⟨himg, hcard⟩ := eraseVertex_zero_image_props hk hF
    (fun P₁ h₁ P₂ h₂ hne hsb ↦ not_intersectBadly_of_intersectsInAtMostEdge
      (hF P₁ h₁).1 (hF P₂ h₂).1 (hpw h₁ h₂ hne) hsb.intersectBadly)
  refine le_f₂_of_exists ⟨S, F.image (fun P ↦ P.eraseVertex 0), hS, himg, ?_, hcard⟩
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  rcases Finset.mem_image.mp hQ₁ with ⟨P₁, hP₁, rfl⟩
  rcases Finset.mem_image.mp hQ₂ with ⟨P₂, hP₂, rfl⟩
  exact intersectsInAtMostEdge_eraseVertex_zero hk (hF P₁ hP₁).1 (hF P₂ hP₂).1
    (hpw hP₁ hP₂ fun heq ↦ hne (congrArg (fun P ↦ P.eraseVertex 0) heq))

/-- `f₃` decreases in `k` for `3 ≤ k`: `f₃(n, k + 1) ≤ f₃(n, k)`. -/
theorem f₃_anti_right (n : ℕ) {k : ℕ} (hk : 3 ≤ k) : f₃ n (k + 1) ≤ f₃ n k := by
  classical
  rw [f₃_le_iff]
  intro S F hS hF hpw
  obtain ⟨himg, hcard⟩ := eraseVertex_zero_image_props hk hF
    (fun P₁ h₁ P₂ h₂ hne hsb ↦ hpw h₁ h₂ hne hsb.intersectBadly)
  refine le_f₃_of_exists ⟨S, F.image (fun P ↦ P.eraseVertex 0), hS, himg, ?_, hcard⟩
  intro Q₁ hQ₁ Q₂ hQ₂ hne hbad
  rcases Finset.mem_image.mp hQ₁ with ⟨P₁, hP₁, rfl⟩
  rcases Finset.mem_image.mp hQ₂ with ⟨P₂, hP₂, rfl⟩
  rcases hbad with ⟨⟨v, hv₁, hv₂⟩, x, ⟨hx₁, hx₂⟩, hint⟩
  refine hpw hP₁ hP₂ (fun heq ↦ hne (congrArg (fun P ↦ P.eraseVertex 0) heq))
    ⟨⟨v, P₁.vertexSet_eraseVertex_subset 0 hv₁, P₂.vertexSet_eraseVertex_subset 0 hv₂⟩,
      x, ⟨hull_eraseVertex_subset P₁ 0 hx₁, hull_eraseVertex_subset P₂ 0 hx₂⟩, ?_⟩
  exact hint.imp
    (fun h ↦ (hF P₁ hP₁).1.intrinsicInterior_hull_eraseVertex_subset hk 0 h)
    (fun h ↦ (hF P₂ hP₂).1.intrinsicInterior_hull_eraseVertex_subset hk 0 h)

/-- `f₃Strong` decreases in `k` for `3 ≤ k`: `f₃Strong(n, k + 1) ≤ f₃Strong(n, k)`. -/
theorem f₃Strong_anti_right (n : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    f₃Strong n (k + 1) ≤ f₃Strong n k := by
  classical
  rw [f₃Strong_le_iff]
  intro S F hS hF hpw
  obtain ⟨himg, hcard⟩ := eraseVertex_zero_image_props hk hF hpw
  refine le_f₃Strong_of_exists ⟨S, F.image (fun P ↦ P.eraseVertex 0), hS, himg, ?_, hcard⟩
  intro Q₁ hQ₁ Q₂ hQ₂ hne hsb
  rcases Finset.mem_image.mp hQ₁ with ⟨P₁, hP₁, rfl⟩
  rcases Finset.mem_image.mp hQ₂ with ⟨P₂, hP₂, rfl⟩
  rcases hsb with ⟨⟨v, hv₁, hv₂⟩, x, hx₁, hx₂⟩
  exact hpw hP₁ hP₂ (fun heq ↦ hne (congrArg (fun P ↦ P.eraseVertex 0) heq))
    ⟨⟨v, P₁.vertexSet_eraseVertex_subset 0 hv₁, P₂.vertexSet_eraseVertex_subset 0 hv₂⟩,
      x, (hF P₁ hP₁).1.intrinsicInterior_hull_eraseVertex_subset hk 0 hx₁,
      (hF P₂ hP₂).1.intrinsicInterior_hull_eraseVertex_subset hk 0 hx₂⟩

/-- Double-counting bound on pairwise almost disjoint triangles: `6 * f₁(n, 3) ≤ n * (n - 1)`. -/
theorem six_mul_f₁_three_le (n : ℕ) : 6 * f₁ n 3 ≤ n * (n - 1) := by
  classical
  have hf_le : ∀ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 3)),
      S.card = n →
      (∀ T ∈ F, IsConvexPlanarPolygon T ∧ T.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) →
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 3)).Pairwise AlmostDisjoint →
      6 * F.card ≤ n * (n - 1) := by
    intro S F hS hF hpw
    let pairs : Polygon (EuclideanSpace ℝ (Fin 3)) 3 →
        Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
      fun T ↦ (Finset.univ.image T).offDiag
    have hpairs_sub : F.biUnion pairs ⊆ S.offDiag := by
      refine Finset.biUnion_subset.mpr fun T hT ↦ Finset.offDiag_mono ?_
      rw [← Finset.coe_subset, Finset.coe_image, Finset.coe_univ, image_univ]
      exact (hF T hT).2
    have hpairs_disj : (F : Set _).PairwiseDisjoint pairs := by
      intro T₁ hT₁ T₂ hT₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_offDiag.mp hp₁ with ⟨hx₁, hy₁, hxy⟩
      rcases Finset.mem_offDiag.mp hp₂ with ⟨hx₂, hy₂, -⟩
      rw [Finset.mem_image] at hx₁ hy₁ hx₂ hy₂
      rcases hx₁ with ⟨i₁, -, hx₁⟩
      rcases hy₁ with ⟨j₁, -, hy₁⟩
      rcases hx₂ with ⟨i₂, -, hx₂⟩
      rcases hy₂ with ⟨j₂, -, hy₂⟩
      have hx_inter : p.1 ∈ T₁.hull ℝ ∩ T₂.hull ℝ :=
        ⟨hx₁ ▸ T₁.apply_mem_hull ℝ i₁, hx₂ ▸ T₂.apply_mem_hull ℝ i₂⟩
      have hy_inter : p.2 ∈ T₁.hull ℝ ∩ T₂.hull ℝ :=
        ⟨hy₁ ▸ T₁.apply_mem_hull ℝ j₁, hy₂ ▸ T₂.apply_mem_hull ℝ j₂⟩
      rcases hpw hT₁ hT₂ hne with hempty | ⟨v, -, hsingle⟩
      · rw [hempty] at hx_inter; exact hx_inter.elim
      · rw [hsingle, mem_singleton_iff] at hx_inter hy_inter
        exact hxy (hx_inter.trans hy_inter.symm)
    have hpairs_card : ∀ T ∈ F, (pairs T).card = 6 := fun T hT ↦ by
      have hcard3 : (Finset.univ.image T).card = 3 := by
        simpa using Finset.card_image_of_injective Finset.univ (hF T hT).1.injective
      rw [Finset.offDiag_card, hcard3]
    have hbi := Finset.card_biUnion hpairs_disj
    rw [Finset.sum_congr rfl hpairs_card, Finset.sum_const, smul_eq_mul, mul_comm] at hbi
    have hle := (Finset.card_le_card hpairs_sub).trans_eq (Finset.offDiag_card (s := S))
    rw [hbi, hS, ← Nat.mul_sub_one] at hle
    exact hle
  obtain ⟨S₀, hS₀⟩ := exists_finset_euclideanSpace_card n
  obtain ⟨S, F, hS, hF, hpw, hmax⟩ :=
    Nat.sSup_mem (s := {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 3)),
      S.card = n ∧
      (∀ T ∈ F, IsConvexPlanarPolygon T ∧ T.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 3)).Pairwise AlmostDisjoint ∧
      F.card = m}) ⟨0, S₀, ∅, hS₀, by simp, by simp, rfl⟩ (bddAbove_f₁_set n 3)
  rw [f₁_def, ← hmax]
  exact hf_le S F hS hF hpw

private lemma f₁_le_f₁_three (n : ℕ) {k : ℕ} (hk : 3 ≤ k) : f₁ n k ≤ f₁ n 3 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = 3 + d := ⟨k - 3, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc]
    exact (f₁_anti_right n (by omega)).trans (ih (by omega))

/-- Real upper bound `f₁(n, k) ≤ n(n - 1) / 6` for every `k ≥ 3`. -/
theorem f₁_le_mul_sub_one_div_six (n : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (f₁ n k : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 6 := by
  have h6 : 6 * f₁ n k ≤ n * (n - 1) :=
    (Nat.mul_le_mul_left 6 (f₁_le_f₁_three n hk)).trans (six_mul_f₁_three_le n)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.zero_mul, nonpos_iff_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at h6
    simp [h6]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hcast : (6 : ℝ) * (f₁ n k : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have h6r : ((6 * f₁ n k : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h6
      simpa [Nat.cast_sub hn1] using h6r
    linarith

/-- Strict quadratic upper bound `f₁(n, k) < n ^ 2 / 6` for `1 ≤ n` and `3 ≤ k`. -/
theorem f₁_lt_sq_div_six {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    (f₁ n k : ℝ) < (n : ℝ) ^ 2 / 6 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  linarith [f₁_le_mul_sub_one_div_six n hk, show (n : ℝ) * ((n : ℝ) - 1) = (n : ℝ) ^ 2 - n by ring]

private lemma midpoint_diagonal_mem_intrinsicInterior {k : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) k} (hP : IsConvexPlanarPolygon P)
    {i j : Fin k} (hij : i ≠ j) (hnadj : ¬ AreAdjacentVertices i j) :
    midpoint ℝ (P i) (P j) ∈ intrinsicInterior ℝ (P.hull ℝ) := by
  rcases hP with ⟨ι, Q, hPeq, hQ⟩
  rw [IsConvexPlanarPolygon.intrinsicInterior_hull_eq hPeq hQ]
  refine ⟨midpoint ℝ (Q i) (Q j), ?_, ?_⟩
  · rw [hQ.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
    intro m
    let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
      AffineMap.mk' (fun x ↦ stdPlaneOrientation.areaForm (Q.edgeVec m) (x -ᵥ Q m))
        (stdPlaneOrientation.areaForm (Q.edgeVec m)) (Q m) fun x ↦ by simp
    have hni : 0 ≤ φ (Q i) := Polygon.mem_closedEdgeHalfPlane_iff.mp
      (hQ.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane m i)
    have hnj : 0 ≤ φ (Q j) := Polygon.mem_closedEdgeHalfPlane_iff.mp
      (hQ.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane m j)
    have hmid : φ (midpoint ℝ (Q i) (Q j)) = 2⁻¹ * (φ (Q i) + φ (Q j)) := by
      rw [φ.map_midpoint, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
    rw [Polygon.mem_openEdgeHalfPlane_iff]
    change 0 < φ (midpoint ℝ (Q i) (Q j))
    rw [hmid]
    by_cases him : i = m
    · subst him
      have hpos : 0 < φ (Q j) := Polygon.mem_openEdgeHalfPlane_iff.mp
        (hQ.vertex_mem_openEdgeHalfPlane i j hij.symm fun hjr ↦ hnadj (Or.inl hjr))
      linarith
    · by_cases hir : i = finRotate k m
      · have hjm : j ≠ m := fun hjm ↦ hnadj (Or.inr (hjm ▸ hir))
        have hjr : j ≠ finRotate k m := hir ▸ hij.symm
        have hpos : 0 < φ (Q j) := Polygon.mem_openEdgeHalfPlane_iff.mp
          (hQ.vertex_mem_openEdgeHalfPlane m j hjm hjr)
        linarith
      · have hpos : 0 < φ (Q i) := Polygon.mem_openEdgeHalfPlane_iff.mp
          (hQ.vertex_mem_openEdgeHalfPlane m i him hir)
        linarith
  · calc
      ι (midpoint ℝ (Q i) (Q j))
          = ι.toAffineMap (midpoint ℝ (Q i) (Q j)) := rfl
      _ = midpoint ℝ (ι.toAffineMap (Q i)) (ι.toAffineMap (Q j)) :=
          ι.toAffineMap.map_midpoint (Q i) (Q j)
      _ = midpoint ℝ (P i) (P j) := by simp [hPeq]

/-- **Shared-diagonal lemma**: any two planar strictly convex polygons in `3`-space that share a
diagonal (two distinct non-adjacent vertices) intersect strongly heavily
(`IntersectStronglyBadly`). -/
theorem intersectStronglyBadly_of_shared_diagonal {k₁ k₂ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂}
    (h₁ : IsConvexPlanarPolygon P₁) (h₂ : IsConvexPlanarPolygon P₂)
    {i₁ j₁ : Fin k₁} {i₂ j₂ : Fin k₂}
    (hi₁ : i₁ ≠ j₁) (ha₁ : ¬ AreAdjacentVertices i₁ j₁)
    (hi₂ : i₂ ≠ j₂) (ha₂ : ¬ AreAdjacentVertices i₂ j₂)
    (hvi : P₁ i₁ = P₂ i₂) (hvj : P₁ j₁ = P₂ j₂) :
    IntersectStronglyBadly P₁ P₂ :=
  ⟨⟨P₁ i₁, P₁.apply_mem_vertexSet i₁, hvi ▸ P₂.apply_mem_vertexSet i₂⟩,
    midpoint ℝ (P₁ i₁) (P₁ j₁),
    midpoint_diagonal_mem_intrinsicInterior h₁ hi₁ ha₁,
    by rw [hvi, hvj]; exact midpoint_diagonal_mem_intrinsicInterior h₂ hi₂ ha₂⟩

end Papers.arxiv_1705_01272
