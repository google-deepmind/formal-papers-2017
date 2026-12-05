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
public import Papers.arxiv_1705_01272.SphericalProjection
public import Papers.arxiv_1705_01272.RainbowGeometry

import Mathlib.Topology.MetricSpace.Basic

/-!
# Main Theorem: Subquadratic Upper Bound for Fat Hexagons Without Heavy Intersections

This module formalizes **Theorem 5** and its complete proof in Section 3 of József Solymosi and
Ching Wong, *Intersecting hexagons in 3-space* (`arXiv:1705.01272v3`, `Hexagons.tex`, lines
159–164 and 200–229):

* **`tendsto_maxFatHexagons_div_sq`**: for every `c ≥ 1` and `0 < α < π / 2`,
  `maxFatHexagons c α n / n ^ 2 → 0` as `n → ∞`.
* **`exists_upper_bound_fatHexagons`**: for every `c ≥ 1` and `0 < α < π / 2`, there exists a
  function `F : ℕ → ℕ` with `F n / n ^ 2 → 0` as `n → ∞` such that every family of `(c, α)`-fat
  hexagons on `n` points in `ℝ³` without heavy intersections (`IntersectBadly`) has cardinality at
  most `F n`.

## Proof overview

1. By `maxFatHexagons_le_f₃` and `f₃_lt_sq`, `maxFatHexagons c α n` is bounded above by `n ^ 2` and
   attained by some `n`-point configuration `(S, ℱ)`.
2. For any `ε > 0`, `exists_good_planar_projection` produces an orthonormal frame `(e₁, e₂, N)` and
   a subfamily `F' ⊆ ℱ` of size `≥ ℱ.card / M` whose orthogonal projections are `(c', α')`-fat.
3. Reversing orientation where needed so the planar projections are strictly positively convex with
   respect to `stdPlaneOrientation` and cyclically rotating by `0` or `1` step via
   `IsFatHexagon.exists_odd_angles` yields a normalized subfamily `F_norm` of size `≥ F'.card / 4`
   with odd-index angles in `[α', π - α']` at `{1, 3, 5}`.
4. Applying `exists_similar_slope_subfamily` to the planar projections with angular tolerance
   `φ = min (planarCornerAngleLowerBound c' α' / 3) (inscribedAngleLowerBound c' α' / 4)` selects a
   subfamily `F_sub` of size `≥ F_norm.card / K` whose inscribed triangles `(H 0, H 2, H 4)` have
   pairwise parallel edge directions within `φ`.
5. Embedding each `H ∈ F_sub` as the `3`-partite triple `((H 0, 0), (H 2, 1), (H 4, 2))` in
   `S × Fin 3` (`3n` vertices) produces pairwise edge-disjoint triangles (since no two hexagons in
   `ℱ` share a diagonal by `intersectStronglyBadly_of_shared_diagonal`). For large `n`,
   `exists_rainbow_triangle_of_edge_disjoint` yields an aligned rainbow triangle `(H₁, H₂, H₃)` in
   `F_sub`, and `exists_badly_intersecting_pair_of_rainbow` forces two of `H₁, H₂, H₃` to intersect
   heavily (`IntersectBadly`) in `ℝ³`, a contradiction.

## References

* J. Solymosi and C. Wong, *Intersecting hexagons in 3-space*, `arXiv:1705.01272v3`, Theorem 5 and
  Section 3.
-/

public section

open Set Finset Filter EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry Topology

namespace Papers.arxiv_1705_01272

private noncomputable def normalizeFatHexagon (α' : ℝ)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6) : Polygon (EuclideanSpace ℝ (Fin 3)) 6 := by
  classical
  let H_or :=
    if Polygon.IsStrictlyPosConvex stdPlaneOrientation (H.map (orthoProj2Affine e₁ e₂))
    then H else H.reverse
  let H3_or :=
    (H_or.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap
  exact if ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle H3_or i ∧ polygonInteriorAngle H3_or i ≤ Real.pi - α'
  then H_or else H_or.rotate

private lemma normalizeFatHexagon_cases (α' : ℝ)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6) :
    normalizeFatHexagon α' he₁ he₂ h12 H = H ∨
      normalizeFatHexagon α' he₁ he₂ h12 H = H.reverse ∨
      normalizeFatHexagon α' he₁ he₂ h12 H = H.rotate ∨
      normalizeFatHexagon α' he₁ he₂ h12 H = H.reverse.rotate := by
  classical
  dsimp [normalizeFatHexagon]
  split_ifs <;> simp

private lemma map_reverse_proj_eq {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6) :
    (H.reverse.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap =
      ((H.map (orthoProj2Affine e₁ e₂)).map
        (liftPlane2Affine he₁ he₂ h12).toAffineMap).reverse := by
  ext i
  simp [Polygon.reverse_apply, Polygon.map_apply]

private lemma map_rotate_proj_eq {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6) :
    (H.rotate.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap =
      ((H.map (orthoProj2Affine e₁ e₂)).map
        (liftPlane2Affine he₁ he₂ h12).toAffineMap).rotate := by
  ext i
  simp [Polygon.rotate_apply, Polygon.map_apply]

private lemma normalizeFatHexagon_spec {c α c' α' : ℝ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    {H : Polygon (EuclideanSpace ℝ (Fin 3)) 6}
    (hH : IsFatHexagon c α H)
    (hHS : H.vertexSet ⊆ S)
    (hproj_fat : IsFatHexagon c' α'
      ((H.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hproj_conv :
      (H.map (orthoProj2Affine e₁ e₂)).IsStrictlyPosConvex stdPlaneOrientation ∨
      (H.map (orthoProj2Affine e₁ e₂)).reverse.IsStrictlyPosConvex stdPlaneOrientation) :
    let H' := normalizeFatHexagon α' he₁ he₂ h12 H
    IsFatHexagon c α H' ∧
      H'.vertexSet ⊆ S ∧
      (H'.map (orthoProj2Affine e₁ e₂)).IsStrictlyPosConvex stdPlaneOrientation ∧
      IsFatHexagon c' α'
        ((H'.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap) ∧
      (∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
        α' ≤ polygonInteriorAngle
          ((H'.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
        polygonInteriorAngle
          ((H'.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤
          Real.pi - α') ∧
      (H' = H ∨ H' = H.reverse ∨ H' = H.rotate ∨ H' = H.reverse.rotate) := by
  classical
  dsimp only [normalizeFatHexagon]
  split_ifs with hp hodd hodd
  · exact ⟨hH, hHS, hp, hproj_fat, hodd, Or.inl rfl⟩
  · set H3 := (H.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap
    have hodd_rot : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
        α' ≤ polygonInteriorAngle H3.rotate i ∧
        polygonInteriorAngle H3.rotate i ≤ Real.pi - α' :=
      (IsFatHexagon.exists_odd_angles hproj_fat).resolve_left hodd
    have hmap_rot :
        (H.rotate.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap =
          H3.rotate :=
      map_rotate_proj_eq he₁ he₂ h12 H
    refine ⟨(isFatHexagon_rotate_iff H).mpr hH, ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inl rfl))⟩
    · simpa using hHS
    · have h2 : H.rotate.map (orthoProj2Affine e₁ e₂) =
          (H.map (orthoProj2Affine e₁ e₂)).rotate := by
        ext i; simp [Polygon.rotate_apply, Polygon.map_apply]
      rw [h2]
      exact (Polygon.isStrictlyPosConvex_rotate_iff _ _).mpr hp
    · rw [hmap_rot]; exact (isFatHexagon_rotate_iff H3).mpr hproj_fat
    · rw [hmap_rot]; exact hodd_rot
  · have hrev_pos :
        (H.reverse.map (orthoProj2Affine e₁ e₂)).IsStrictlyPosConvex stdPlaneOrientation := by
      have hrev_map : H.reverse.map (orthoProj2Affine e₁ e₂) =
          (H.map (orthoProj2Affine e₁ e₂)).reverse := by
        ext i; simp [Polygon.reverse_apply, Polygon.map_apply]
      rw [hrev_map]
      exact hproj_conv.resolve_left hp
    set H3r :=
      (H.reverse.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap
    have hH3r_fat : IsFatHexagon c' α' H3r := by
      dsimp [H3r]; rw [map_reverse_proj_eq he₁ he₂ h12 H]
      exact (isFatHexagon_reverse_iff _).mpr hproj_fat
    refine ⟨(isFatHexagon_reverse_iff H).mpr hH, ?_, hrev_pos, hH3r_fat, hodd,
      Or.inr (Or.inl rfl)⟩
    simpa [Polygon.vertexSet_reverse] using hHS
  · have hrev_pos :
        (H.reverse.map (orthoProj2Affine e₁ e₂)).IsStrictlyPosConvex stdPlaneOrientation := by
      have hrev_map : H.reverse.map (orthoProj2Affine e₁ e₂) =
          (H.map (orthoProj2Affine e₁ e₂)).reverse := by
        ext i; simp [Polygon.reverse_apply, Polygon.map_apply]
      rw [hrev_map]
      exact hproj_conv.resolve_left hp
    set H3r :=
      (H.reverse.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap
    have hH3r_fat : IsFatHexagon c' α' H3r := by
      dsimp [H3r]; rw [map_reverse_proj_eq he₁ he₂ h12 H]
      exact (isFatHexagon_reverse_iff _).mpr hproj_fat
    have hodd_rot : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
        α' ≤ polygonInteriorAngle H3r.rotate i ∧
        polygonInteriorAngle H3r.rotate i ≤ Real.pi - α' :=
      (IsFatHexagon.exists_odd_angles hH3r_fat).resolve_left hodd
    have hmap_rot :
        (H.reverse.rotate.map (orthoProj2Affine e₁ e₂)).map
          (liftPlane2Affine he₁ he₂ h12).toAffineMap = H3r.rotate :=
      map_rotate_proj_eq he₁ he₂ h12 H.reverse
    refine ⟨(isFatHexagon_rotate_iff H.reverse).mpr ((isFatHexagon_reverse_iff H).mpr hH),
      ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inr rfl))⟩
    · simpa [Polygon.vertexSet_reverse] using hHS
    · have h2 : H.reverse.rotate.map (orthoProj2Affine e₁ e₂) =
          (H.reverse.map (orthoProj2Affine e₁ e₂)).rotate := by
        ext i; simp [Polygon.rotate_apply, Polygon.map_apply]
      rw [h2]
      exact (Polygon.isStrictlyPosConvex_rotate_iff _ _).mpr hrev_pos
    · rw [hmap_rot]; exact (isFatHexagon_rotate_iff H3r).mpr hH3r_fat
    · rw [hmap_rot]; exact hodd_rot

private lemma rot5_rotate_eq (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6) :
    H.rotate.rotate.rotate.rotate.rotate.rotate = H :=
  Polygon.ext fun i ↦ by
    simp only [Polygon.rotate_apply]
    congr 1
    fin_cases i <;> decide

private lemma card_le_four_mul_image_normalize
    [DecidableEq (Polygon (EuclideanSpace ℝ (Fin 3)) 6)] (α' : ℝ)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (F' : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)) :
    F'.card ≤ 4 * (F'.image (normalizeFatHexagon α' he₁ he₂ h12)).card := by
  let f := normalizeFatHexagon α' he₁ he₂ h12
  have hfib : ∑ H' ∈ F'.image f, (F'.filter (fun H ↦ f H = H')).card = F'.card :=
    (Finset.card_eq_sum_card_fiberwise fun H hH ↦ Finset.mem_image_of_mem f hH).symm
  have hbound : ∀ H' ∈ F'.image f, (F'.filter (fun H ↦ f H = H')).card ≤ 4 := by
    intro H' _
    let R5 := H'.rotate.rotate.rotate.rotate.rotate
    let cand : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6) :=
      {H', H'.reverse, R5, R5.reverse}
    have hsub : F'.filter (fun H ↦ f H = H') ⊆ cand := by
      intro H hH
      have hfH : f H = H' := (Finset.mem_filter.mp hH).2
      have hor := normalizeFatHexagon_cases α' he₁ he₂ h12 H
      change f H = H ∨ f H = H.reverse ∨ f H = H.rotate ∨ f H = H.reverse.rotate at hor
      rw [hfH] at hor
      simp only [cand, Finset.mem_insert, Finset.mem_singleton]
      rcases hor with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl H.reverse_reverse.symm)
      · exact Or.inr (Or.inr (Or.inl (rot5_rotate_eq H).symm))
      · exact Or.inr (Or.inr (Or.inr (by
          dsimp [R5]
          rw [rot5_rotate_eq H.reverse, H.reverse_reverse])))
    have hcand4 : cand.card ≤ 4 := by
      calc
        cand.card ≤ ({H'.reverse, R5, R5.reverse} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({R5, R5.reverse} : Finset _).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
        _ = 4 := rfl
    exact (Finset.card_le_card hsub).trans hcand4
  calc
    F'.card = ∑ H' ∈ F'.image f, (F'.filter (fun H ↦ f H = H')).card := hfib.symm
    _ ≤ ∑ _H' ∈ F'.image f, 4 := Finset.sum_le_sum hbound
    _ = 4 * (F'.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private def hexTripartiteTriple {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6)
    (h0 : H 0 ∈ S) (h2 : H 2 ∈ S) (h4 : H 4 ∈ S) :
    (S × Fin 3) × (S × Fin 3) × (S × Fin 3) :=
  ((⟨H 0, h0⟩, 0), (⟨H 2, h2⟩, 1), (⟨H 4, h4⟩, 2))

private lemma aligned_rainbow_of_tripartite_rainbow
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    {H₁ H₂ H₃ : Polygon (EuclideanSpace ℝ (Fin 3)) 6}
    {h10 : H₁ 0 ∈ S} {h12 : H₁ 2 ∈ S} {h14 : H₁ 4 ∈ S}
    {h20 : H₂ 0 ∈ S} {h22 : H₂ 2 ∈ S} {h24 : H₂ 4 ∈ S}
    {h30 : H₃ 0 ∈ S} {h32 : H₃ 2 ∈ S} {h34 : H₃ 4 ∈ S}
    (h12_ne : H₁ ≠ H₂) (h23_ne : H₂ ≠ H₃) (h31_ne : H₃ ≠ H₁)
    {X Y Z : S × Fin 3}
    (hXY : s(X, Y) ∈ tripleEdges (hexTripartiteTriple H₁ h10 h12 h14))
    (hYZ : s(Y, Z) ∈ tripleEdges (hexTripartiteTriple H₂ h20 h22 h24))
    (hZX : s(Z, X) ∈ tripleEdges (hexTripartiteTriple H₃ h30 h32 h34)) :
    ∃ (G₁ G₂ G₃ : Polygon (EuclideanSpace ℝ (Fin 3)) 6),
      G₁ ∈ ({H₁, H₂, H₃} : Set _) ∧
      G₂ ∈ ({H₁, H₂, H₃} : Set _) ∧
      G₃ ∈ ({H₁, H₂, H₃} : Set _) ∧
      G₁ ≠ G₂ ∧ G₂ ≠ G₃ ∧ G₃ ≠ G₁ ∧
      G₁ 0 = G₃ 0 ∧ G₁ 2 = G₂ 2 ∧ G₂ 4 = G₃ 4 := by
  rcases X with ⟨⟨x, hx⟩, ix⟩
  rcases Y with ⟨⟨y, hy⟩, iy⟩
  rcases Z with ⟨⟨z, hz⟩, iz⟩
  simp only [mem_tripleEdges_iff, hexTripartiteTriple,
    Sym2.eq_iff, Prod.mk.injEq, Subtype.mk.injEq] at hXY hYZ hZX
  fin_cases ix <;> fin_cases iy <;> fin_cases iz <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_ne_one, one_ne_zero,
      Fin.reduceEq, and_false, false_and, or_false, false_or, and_true] at hXY hYZ hZX
  · exact ⟨H₁, H₂, H₃, by simp, by simp, by simp, h12_ne, h23_ne, h31_ne,
      hXY.1.symm.trans hZX.2, hXY.2.symm.trans hYZ.1, hYZ.2.symm.trans hZX.1⟩
  · exact ⟨H₃, H₂, H₁, by simp, by simp, by simp, h23_ne.symm, h12_ne.symm, h31_ne.symm,
      hZX.2.symm.trans hXY.1, hZX.1.symm.trans hYZ.2, hYZ.1.symm.trans hXY.2⟩
  · exact ⟨H₁, H₃, H₂, by simp, by simp, by simp, h31_ne.symm, h23_ne.symm, h12_ne.symm,
      hXY.2.symm.trans hYZ.1, hXY.1.symm.trans hZX.2, hZX.1.symm.trans hYZ.2⟩
  · exact ⟨H₃, H₁, H₂, by simp, by simp, by simp, h31_ne, h12_ne, h23_ne,
      hZX.1.symm.trans hYZ.2, hZX.2.symm.trans hXY.1, hXY.2.symm.trans hYZ.1⟩
  · exact ⟨H₂, H₃, H₁, by simp, by simp, by simp, h23_ne, h31_ne, h12_ne,
      hYZ.1.symm.trans hXY.2, hYZ.2.symm.trans hZX.1, hZX.2.symm.trans hXY.1⟩
  · exact ⟨H₂, H₁, H₃, by simp, by simp, by simp, h12_ne.symm, h31_ne.symm, h23_ne.symm,
      hYZ.2.symm.trans hZX.1, hYZ.1.symm.trans hXY.2, hXY.1.symm.trans hZX.2⟩

private lemma maxFatHexagons_bddAbove (c α : ℝ) (n : ℕ) :
    BddAbove {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
      S.card = n ∧
      (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
        (fun H₁ H₂ ↦ ¬ IntersectBadly H₁ H₂) ∧
      F.card = m} := by
  refine ⟨n ^ 2, ?_⟩
  rintro m ⟨S, F, rfl, hF, hpw, rfl⟩
  have hle_f3 : F.card ≤ f₃ S.card 6 :=
    le_f₃_of_exists ⟨S, F, rfl, fun H hH ↦ ⟨(hF H hH).1.1, (hF H hH).2⟩,
      fun H₁ h₁ H₂ h₂ hne hbad ↦ hpw h₁ h₂ hne hbad, le_rfl⟩
  rcases eq_or_ne S.card 0 with h0 | hn0
  · rw [h0] at hle_f3
    have hf30 : f₃ 0 6 = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [f₃_le_iff]
      intro S' F' hS' hF' _
      have hS'e : S' = ∅ := Finset.card_eq_zero.mp hS'
      subst hS'e
      by_contra hne0
      obtain ⟨P, hP⟩ := Finset.card_pos.mp (Nat.not_le.mp hne0)
      simpa using (hF' P hP).2 (P.apply_mem_vertexSet 0)
    omega
  · have hlt : (f₃ S.card 6 : ℝ) < (S.card : ℝ) ^ 2 :=
      f₃_lt_sq (Nat.one_le_iff_ne_zero.mpr hn0) (by decide)
    have hlt_nat : f₃ S.card 6 < S.card ^ 2 := by exact_mod_cast hlt
    omega

private lemma exists_maxFatHexagons_witness (c α : ℝ) (n : ℕ) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
      S.card = n ∧
      (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
        (fun H₁ H₂ ↦ ¬ IntersectBadly H₁ H₂) ∧
      F.card = maxFatHexagons c α n := by
  let S₀ : Finset (EuclideanSpace ℝ (Fin 3)) :=
    (Finset.univ : Finset (Fin n)).image fun i : Fin n ↦ EuclideanSpace.single 0 (i : ℝ)
  have hS₀ : S₀.card = n := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hij
      simp only [Fin.isValue, EuclideanSpace.single, PiLp.single_eq_same, Nat.cast_inj] at h0
      exact Fin.ext h0
  rw [maxFatHexagons_def]
  have hne : {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
      S.card = n ∧
      (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
        (fun H₁ H₂ ↦ ¬ IntersectBadly H₁ H₂) ∧
      F.card = m}.Nonempty :=
    ⟨0, S₀, ∅, hS₀, by simp, by simp, rfl⟩
  exact Nat.sSup_mem hne (maxFatHexagons_bddAbove c α n)

private lemma card_fatHexagons_lt_eps_mul_sq {c α ε : ℝ}
    (hc : 1 ≤ c) (hα0 : 0 < α) (hαpi : α < Real.pi / 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ + 1 ≤ n → (maxFatHexagons c α n : ℝ) < ε * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨θ, M, hθ0, hθpi, _, hc', hα'0, hα'pi, hM1, hproj⟩ :=
    exists_good_planar_projection hc hα0 hαpi
  set c' := projectedFatRatio c θ
  set α' := projectedFatAngle α θ
  let φ : ℝ := min (planarCornerAngleLowerBound c' α' / 3) (inscribedAngleLowerBound c' α' / 4)
  have hcorner_pos : 0 < planarCornerAngleLowerBound c' α' :=
    planarCornerAngleLowerBound_pos hc' hα'0 hα'pi
  have hinscr_pos : 0 < inscribedAngleLowerBound c' α' :=
    inscribedAngleLowerBound_pos hc' hα'0 hα'pi
  have hφ0 : 0 < φ := lt_min (by linarith) (by linarith)
  have hφ_corner : φ < planarCornerAngleLowerBound c' α' / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hφ_inscr : φ < inscribedAngleLowerBound c' α' / 3 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hφpi : φ < Real.pi / 2 :=
    lt_trans hφ_corner (by linarith [planarCornerAngleLowerBound_lt_pi_div_two c' α'])
  obtain ⟨K, hK1, hslope_sub⟩ := exists_similar_slope_subfamily hφ0 hφpi
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let ε' : ℝ := ε / (9 * 4 * (M : ℝ) * (K : ℝ))
  have hε' : 0 < ε' := by positivity
  obtain ⟨N₀, hrainbow⟩ := exists_rainbow_triangle_of_edge_disjoint hε'
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨S, ℱ, hScard, hℱ, hpw, hℱcard⟩ := exists_maxFatHexagons_witness c α n
  by_contra! hge
  rw [← hℱcard] at hge
  obtain ⟨e₁, e₂, N, F', he₁, he₂, h12, hN, h1N, h2N, hF'sub, hF'card, hproj_inj, _, hF'props⟩ :=
    hproj S ℱ hℱ
  let normH := normalizeFatHexagon α' he₁ he₂ h12
  let F_norm := F'.image normH
  have hF_norm_card : F'.card ≤ 4 * F_norm.card :=
    card_le_four_mul_image_normalize α' he₁ he₂ h12 F'
  have hF_norm_spec : ∀ H' ∈ F_norm,
      IsFatHexagon c α H' ∧
      H'.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (H'.map (orthoProj2Affine e₁ e₂)).IsStrictlyPosConvex stdPlaneOrientation ∧
      IsFatHexagon c' α'
        ((H'.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap) ∧
      ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
        α' ≤ polygonInteriorAngle
          ((H'.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
        polygonInteriorAngle
          ((H'.map (orthoProj2Affine e₁ e₂)).map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤
          Real.pi - α' := by
    intro H' hH'
    rcases Finset.mem_image.mp hH' with ⟨H, hHF', rfl⟩
    have hHF : H ∈ ℱ := hF'sub hHF'
    rcases normalizeFatHexagon_spec he₁ he₂ h12 (hℱ H hHF).1 (hℱ H hHF).2
      (hF'props H hHF').1 (hF'props H hHF').2 with ⟨a1, a2, a3, a4, a5, _⟩
    exact ⟨a1, a2, a3, a4, a5⟩
  have hpw_norm : (F_norm : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
      (fun H₁ H₂ ↦ ¬ IntersectBadly H₁ H₂) := by
    intro H₁' h₁' H₂' h₂' hne' hbad'
    rcases Finset.mem_image.mp h₁' with ⟨H₁, h₁F', rfl⟩
    rcases Finset.mem_image.mp h₂' with ⟨H₂, h₂F', rfl⟩
    have hH12_ne : H₁ ≠ H₂ := fun heq ↦ hne' (congrArg normH heq)
    have hor₁ := (normalizeFatHexagon_spec he₁ he₂ h12 (hℱ H₁ (hF'sub h₁F')).1
      (hℱ H₁ (hF'sub h₁F')).2 (hF'props H₁ h₁F').1 (hF'props H₁ h₁F').2).2.2.2.2.2
    have hor₂ := (normalizeFatHexagon_spec he₁ he₂ h12 (hℱ H₂ (hF'sub h₂F')).1
      (hℱ H₂ (hF'sub h₂F')).2 (hF'props H₂ h₂F').1 (hF'props H₂ h₂F').2).2.2.2.2.2
    have hbad_orig : IntersectBadly H₁ H₂ := by
      dsimp [normH] at hbad'
      rcases hor₁ with h1 | h1 | h1 | h1 <;> rcases hor₂ with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hbad' <;>
        simpa [intersectBadly_reverse_left, intersectBadly_reverse_right,
          intersectBadly_rotate_left, intersectBadly_rotate_right] using hbad'
    exact hpw (hF'sub h₁F') (hF'sub h₂F') hH12_ne hbad_orig
  let projPoly : Polygon (EuclideanSpace ℝ (Fin 3)) 6 → Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
    fun H ↦ H.map (orthoProj2Affine e₁ e₂)
  have hprojPoly_inj : Set.InjOn projPoly F_norm := by
    intro H₁ h₁ H₂ h₂ heq
    dsimp [projPoly] at heq
    refine Polygon.ext fun i ↦ ?_
    have hi : orthoProj2 e₁ e₂ (H₁ i) = orthoProj2 e₁ e₂ (H₂ i) := by
      have hvi := congrArg (fun Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6 ↦ Q i) heq
      simpa only [Polygon.map_apply, orthoProj2Affine_apply] using hvi
    exact hproj_inj ((hF_norm_spec H₁ h₁).2.1 (H₁.apply_mem_vertexSet i))
      ((hF_norm_spec H₂ h₂).2.1 (H₂.apply_mem_vertexSet i)) hi
  let Q_norm := F_norm.image projPoly
  have hQ_norm_card : Q_norm.card = F_norm.card :=
    Finset.card_image_of_injOn hprojPoly_inj
  obtain ⟨Q_sub, hQ_sub_le, hQ_sub_card, hQ_sub_slope⟩ :=
    hslope_sub Q_norm fun Q hQ ↦ by
      rcases Finset.mem_image.mp hQ with ⟨H, hH, rfl⟩
      exact (hF_norm_spec H hH).2.2.1.injective
  let F_sub := F_norm.filter (fun H ↦ projPoly H ∈ Q_sub)
  have hF_sub_image : F_sub.image projPoly = Q_sub := by
    ext Q
    simp only [F_sub, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨H, ⟨_, hQ⟩, hmap⟩ ↦ hmap ▸ hQ, fun hQ ↦ ?_⟩
    rcases Finset.mem_image.mp (hQ_sub_le hQ) with ⟨H, hH, rfl⟩
    exact ⟨H, ⟨hH, hQ⟩, rfl⟩
  have hF_sub_card : F_sub.card = Q_sub.card := by
    rw [← hF_sub_image]
    exact (Finset.card_image_of_injOn (hprojPoly_inj.mono (Finset.filter_subset _ _))).symm
  have hF_sub_sub : F_sub ⊆ F_norm := Finset.filter_subset _ _
  let V := S × Fin 3
  have hV_card : Fintype.card V = 3 * n := by
    simp [V, hScard, mul_comm]
  have hN₀_V : N₀ ≤ Fintype.card V := by omega
  have hmemS : ∀ H ∈ F_sub, ∀ i : Fin 6, H i ∈ S := fun H hH i ↦
    Finset.mem_coe.mp ((hF_norm_spec H (hF_sub_sub hH)).2.1 (H.apply_mem_vertexSet i))
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let triOf : Polygon (EuclideanSpace ℝ (Fin 3)) 6 → V × V × V := fun H ↦
    if hH : H ∈ F_sub then
      hexTripartiteTriple H (hmemS H hH 0) (hmemS H hH 2) (hmemS H hH 4)
    else
      ((⟨s₀, hs₀⟩, 0), (⟨s₀, hs₀⟩, 0), (⟨s₀, hs₀⟩, 0))
  have htriOf_eq : ∀ H (hH : H ∈ F_sub),
      triOf H = hexTripartiteTriple H (hmemS H hH 0) (hmemS H hH 2) (hmemS H hH 4) := by
    intro H hH
    simp only [triOf, hH, ↓reduceDIte]
  have hshared_bad : ∀ {H₁ H₂ : Polygon (EuclideanSpace ℝ (Fin 3)) 6},
      H₁ ∈ F_sub → H₂ ∈ F_sub → H₁ ≠ H₂ →
      ∀ {i j : Fin 6}, i ≠ j → ¬ AreAdjacentVertices i j →
      H₁ i = H₂ i → H₁ j = H₂ j → False := by
    intro H₁ H₂ h₁ h₂ hne i j hij hnadj hvi hvj
    have hsb := intersectStronglyBadly_of_shared_diagonal
      (hF_norm_spec H₁ (hF_sub_sub h₁)).1.1 (hF_norm_spec H₂ (hF_sub_sub h₂)).1.1
      hij hnadj hij hnadj hvi hvj
    exact hpw_norm (hF_sub_sub h₁) (hF_sub_sub h₂) hne hsb.intersectBadly
  have htriOf_inj : Set.InjOn triOf F_sub := by
    intro H₁ h₁ H₂ h₂ heq
    by_contra hne
    rw [htriOf_eq H₁ h₁, htriOf_eq H₂ h₂] at heq
    have h0 : H₁ 0 = H₂ 0 := congrArg (fun t ↦ t.1.1.1) heq
    have h2 : H₁ 2 = H₂ 2 := congrArg (fun t ↦ t.2.1.1.1) heq
    exact hshared_bad h₁ h₂ hne (by decide) (by simp) h0 h2
  let 𝒯 := F_sub.image triOf
  have h𝒯_card : 𝒯.card = F_sub.card := Finset.card_image_of_injOn htriOf_inj
  have h𝒯_nd : ∀ t ∈ 𝒯, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨H, hH, rfl⟩
    rw [htriOf_eq H hH]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      have hsnd := congrArg Prod.snd h <;>
      simp [hexTripartiteTriple] at hsnd
  have h𝒯_disj : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ →
      Disjoint (tripleEdges t₁) (tripleEdges t₂) := by
    intro t₁ ht₁ t₂ ht₂ ht_ne
    rcases Finset.mem_image.mp ht₁ with ⟨H₁, h₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨H₂, h₂, rfl⟩
    have hH_ne : H₁ ≠ H₂ := fun heq ↦ ht_ne (congrArg triOf heq)
    rw [htriOf_eq H₁ h₁, htriOf_eq H₂ h₂, Finset.disjoint_left]
    intro e he₁ he₂
    simp only [mem_tripleEdges_iff, hexTripartiteTriple] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with h2 | h2 | h2 <;>
      rw [Sym2.eq_iff] at h2 <;>
      rcases h2 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
      (try { have hs1 := congrArg Prod.snd hp1; simp at hs1 }) <;>
      (try { have hs2 := congrArg Prod.snd hp2; simp at hs2 })
    · exact hshared_bad h₁ h₂ hH_ne (by decide) (by simp)
        (congrArg (fun p : S × Fin 3 ↦ p.1.1) hp1)
        (congrArg (fun p : S × Fin 3 ↦ p.1.1) hp2)
    · exact hshared_bad h₁ h₂ hH_ne (by decide) (by simp)
        (congrArg (fun p : S × Fin 3 ↦ p.1.1) hp1)
        (congrArg (fun p : S × Fin 3 ↦ p.1.1) hp2)
    · exact hshared_bad h₁ h₂ hH_ne (by decide) (by simp)
        (congrArg (fun p : S × Fin 3 ↦ p.1.1) hp1)
        (congrArg (fun p : S × Fin 3 ↦ p.1.1) hp2)
  have h𝒯_density : ε' * (Fintype.card V : ℝ) ^ 2 ≤ (𝒯.card : ℝ) := by
    have h1 : (ℱ.card : ℝ) ≤ (M : ℝ) * (F'.card : ℝ) := by exact_mod_cast hF'card
    have h2 : (F'.card : ℝ) ≤ 4 * (F_norm.card : ℝ) := by exact_mod_cast hF_norm_card
    have h3 : (F_norm.card : ℝ) ≤ (K : ℝ) * (𝒯.card : ℝ) := by
      have hnat : F_norm.card ≤ K * 𝒯.card := by
        rw [← hQ_norm_card, h𝒯_card, hF_sub_card]
        exact hQ_sub_card
      exact_mod_cast hnat
    have hchain : ε * (n : ℝ) ^ 2 ≤ 4 * (M : ℝ) * (K : ℝ) * (𝒯.card : ℝ) := by
      calc
        ε * (n : ℝ) ^ 2 ≤ (ℱ.card : ℝ) := hge
        _ ≤ (M : ℝ) * (F'.card : ℝ) := h1
        _ ≤ (M : ℝ) * (4 * (F_norm.card : ℝ)) := by gcongr
        _ ≤ (M : ℝ) * (4 * ((K : ℝ) * (𝒯.card : ℝ))) := by gcongr
        _ = 4 * (M : ℝ) * (K : ℝ) * (𝒯.card : ℝ) := by ring
    have hVsq : (Fintype.card V : ℝ) ^ 2 = 9 * (n : ℝ) ^ 2 := by
      rw [hV_card, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hden : 0 < 4 * (M : ℝ) * (K : ℝ) := by positivity
    rw [hVsq]
    dsimp [ε']
    calc
      ε / (9 * 4 * (M : ℝ) * (K : ℝ)) * (9 * (n : ℝ) ^ 2)
          = (ε * (n : ℝ) ^ 2) / (4 * (M : ℝ) * (K : ℝ)) := by field_simp
      _ ≤ (4 * (M : ℝ) * (K : ℝ) * (𝒯.card : ℝ)) / (4 * (M : ℝ) * (K : ℝ)) :=
          div_le_div_of_nonneg_right hchain hden.le
      _ = (𝒯.card : ℝ) := mul_div_cancel_left₀ _ hden.ne'
  obtain ⟨X, Y, Z, t₁, t₂, t₃, _, _, _, ht₁, ht₂, ht₃, ht12, ht23, ht31, hXY, hYZ, hZX⟩ :=
    hrainbow hN₀_V 𝒯 h𝒯_nd h𝒯_disj h𝒯_density
  rcases Finset.mem_image.mp ht₁ with ⟨H₁, hH₁, rfl⟩
  rcases Finset.mem_image.mp ht₂ with ⟨H₂, hH₂, rfl⟩
  rcases Finset.mem_image.mp ht₃ with ⟨H₃, hH₃, rfl⟩
  have hH12 : H₁ ≠ H₂ := fun heq ↦ ht12 (congrArg triOf heq)
  have hH23 : H₂ ≠ H₃ := fun heq ↦ ht23 (congrArg triOf heq)
  have hH31 : H₃ ≠ H₁ := fun heq ↦ ht31 (congrArg triOf heq)
  rw [htriOf_eq H₁ hH₁] at hXY
  rw [htriOf_eq H₂ hH₂] at hYZ
  rw [htriOf_eq H₃ hH₃] at hZX
  obtain ⟨G₁, G₂, G₃, hG₁_mem, hG₂_mem, hG₃_mem, hG12, hG23, hG31, hX_eq, hY_eq, hZ_eq⟩ :=
    aligned_rainbow_of_tripartite_rainbow hH12 hH23 hH31 hXY hYZ hZX
  have hG_in : ∀ G ∈ ({H₁, H₂, H₃} : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
      G ∈ F_sub := by
    intro G hG
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hG
    rcases hG with rfl | rfl | rfl <;> assumption
  have hG₁ : G₁ ∈ F_sub := hG_in G₁ hG₁_mem
  have hG₂ : G₂ ∈ F_sub := hG_in G₂ hG₂_mem
  have hG₃ : G₃ ∈ F_sub := hG_in G₃ hG₃_mem
  have hslope_G : ∀ Qₐ ∈ ({projPoly G₁, projPoly G₂, projPoly G₃} :
        Set (Polygon (EuclideanSpace ℝ (Fin 2)) 6)),
      ∀ Qb ∈ ({projPoly G₁, projPoly G₂, projPoly G₃} :
        Set (Polygon (EuclideanSpace ℝ (Fin 2)) 6)),
        InnerProductGeometry.angle (Qₐ 2 - Qₐ 0) (Qb 2 - Qb 0) ≤ φ ∧
        InnerProductGeometry.angle (Qₐ 4 - Qₐ 2) (Qb 4 - Qb 2) ≤ φ ∧
        InnerProductGeometry.angle (Qₐ 0 - Qₐ 4) (Qb 0 - Qb 4) ≤ φ := by
    intro Qₐ hQₐ Qb hQb
    have hQₐ_sub : Qₐ ∈ Q_sub := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQₐ
      rcases hQₐ with rfl | rfl | rfl
      · exact (Finset.mem_filter.mp hG₁).2
      · exact (Finset.mem_filter.mp hG₂).2
      · exact (Finset.mem_filter.mp hG₃).2
    have hQb_sub : Qb ∈ Q_sub := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQb
      rcases hQb with rfl | rfl | rfl
      · exact (Finset.mem_filter.mp hG₁).2
      · exact (Finset.mem_filter.mp hG₂).2
      · exact (Finset.mem_filter.mp hG₃).2
    exact hQ_sub_slope Qₐ hQₐ_sub Qb hQb_sub
  have hbad_pair := exists_badly_intersecting_pair_of_rainbow
    hc' hα'0 hα'pi hφ0 hφ_corner hφ_inscr he₁ he₂ hN h12 h1N h2N
    (hF_norm_spec G₁ (hF_sub_sub hG₁)).1
    (hF_norm_spec G₂ (hF_sub_sub hG₂)).1
    (hF_norm_spec G₃ (hF_sub_sub hG₃)).1
    rfl rfl rfl
    (hF_norm_spec G₁ (hF_sub_sub hG₁)).2.2.2.1
    (hF_norm_spec G₂ (hF_sub_sub hG₂)).2.2.2.1
    (hF_norm_spec G₃ (hF_sub_sub hG₃)).2.2.2.1
    (hF_norm_spec G₁ (hF_sub_sub hG₁)).2.2.1
    (hF_norm_spec G₂ (hF_sub_sub hG₂)).2.2.1
    (hF_norm_spec G₃ (hF_sub_sub hG₃)).2.2.1
    (hF_norm_spec G₁ (hF_sub_sub hG₁)).2.2.2.2
    (hF_norm_spec G₂ (hF_sub_sub hG₂)).2.2.2.2
    (hF_norm_spec G₃ (hF_sub_sub hG₃)).2.2.2.2
    hslope_G hX_eq hY_eq hZ_eq
  rcases hbad_pair with h12_bad | h23_bad | h31_bad
  · exact hpw_norm (hF_sub_sub hG₁) (hF_sub_sub hG₂) hG12 h12_bad
  · exact hpw_norm (hF_sub_sub hG₂) (hF_sub_sub hG₃) hG23 h23_bad
  · exact hpw_norm (hF_sub_sub hG₃) (hF_sub_sub hG₁) hG31 h31_bad

/-- **Theorem 5** (asymptotic form): for every `c ≥ 1` and `0 < α < π / 2`,
the maximum number `maxFatHexagons c α n` of `(c, α)`-fat hexagons on `n` points in `3`-space
without heavy intersections (`IntersectBadly`) satisfies `maxFatHexagons c α n / n ^ 2 → 0` as
`n → ∞`. -/
theorem tendsto_maxFatHexagons_div_sq {c α : ℝ}
    (hc : 1 ≤ c) (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    Tendsto (fun n : ℕ ↦ (maxFatHexagons c α n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := card_fatHexagons_lt_eps_mul_sq hc hα0 hαpi hε
  refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hnonneg : 0 ≤ (maxFatHexagons c α n : ℝ) / (n : ℝ) ^ 2 := by positivity
  have hlt : (maxFatHexagons c α n : ℝ) / (n : ℝ) ^ 2 < ε :=
    (div_lt_iff₀ hsq_pos).mpr (hN₀ n hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hlt

/-- **Theorem 5**: for every `c ≥ 1` and `0 < α < π / 2`, there exists a
function `F : ℕ → ℕ` with `F n / n ^ 2 → 0` as `n → ∞` such that every family of `(c, α)`-fat
hexagons on `n` points in `3`-space without heavy intersections (`IntersectBadly`) has size at
most `F n`. -/
theorem exists_upper_bound_fatHexagons {c α : ℝ}
    (hc : 1 ≤ c) (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    ∃ F : ℕ → ℕ,
      Tendsto (fun n : ℕ ↦ (F n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 3)))
        (ℱ : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
        S.card = n →
        (∀ H ∈ ℱ, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) →
        (ℱ : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
          (fun H₁ H₂ ↦ ¬ IntersectBadly H₁ H₂) →
        ℱ.card ≤ F n := by
  refine ⟨maxFatHexagons c α, tendsto_maxFatHexagons_div_sq hc hα0 hαpi, ?_⟩
  intro n S ℱ hS hℱ hpw
  rw [maxFatHexagons_def]
  exact le_csSup (maxFatHexagons_bddAbove c α n) ⟨S, ℱ, hS, hℱ, hpw, rfl⟩

end Papers.arxiv_1705_01272
