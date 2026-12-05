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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1705_01272.SphericalLink

import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula

/-!
# Spherical Link Graph, Euler Edge Bound, and Proposition 2 (`f₂(n, 3) = Θ(n²)`)

This module completes Section 2 (and the quadratic upper bound in Section 1.2) of József Solymosi
and Ching Wong, *Intersecting hexagons in 3-space* (`arXiv:1705.01272v3`, `Hexagons.tex`):

1. Constructing the subdivided spherical link graph `G` at any ambient vertex `P ∈ S`,
   proving topological planarity via stereographic projection
   (`SimpleGraph.IsPlanarDrawing.of_unsymmetrized`), and applying
   `SimpleGraph.IsTopologicallyPlanar.euler_edge_bounds` to bound the number of incident
   triangles by `3 * S.card - 9` for `4 ≤ S.card` (`card_incident_triangles_le`).
2. Double-counting over `P ∈ S` to establish `3 * f₃(n, 3) ≤ n * (3 * n - 9)` for `4 ≤ n`
   (`three_mul_f₃_three_le`) and `f₃(n, k) ≤ f₃(n, 3) < n²` for all `1 ≤ n` and `3 ≤ k`
   (`f₃_three_lt_sq`, `f₃_lt_sq`, `f₂_three_lt_sq`).
3. Combining `f₂_three_lt_sq` with the Christmas tree lower bound `div_two_sq_le_f₂` to prove
   Proposition 2: `f₂(n, 3) = Θ(n²)` as `n → ∞` (`f₂_three_isTheta_sq`).

## Main declarations

* `Papers.arxiv_1705_01272.card_incident_triangles_le`
* `Papers.arxiv_1705_01272.three_mul_f₃_three_le`
* `Papers.arxiv_1705_01272.f₃_three_lt_sq`, `Papers.arxiv_1705_01272.f₃_lt_sq`,
  `Papers.arxiv_1705_01272.f₂_three_lt_sq`
* `Papers.arxiv_1705_01272.f₂_three_isTheta_sq`

## Source correspondence

* Section 1.2 (`Hexagons.tex`, lines 131–135): `f₃_lt_sq`.
* Section 1.1 & Section 2 (`Hexagons.tex`, lines 102–108, 171–176, Figures 4–5):
  `card_incident_triangles_le`, `three_mul_f₃_three_le`, `f₃_three_lt_sq`, `f₂_three_lt_sq`,
  `f₂_three_isTheta_sq` (Proposition 2).
-/

public section

open Set EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry Asymptotics

namespace Papers.arxiv_1705_01272

private noncomputable def arcParamOf (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  by
    classical
    exact if h : ∃ t ∈ Ioo (0 : ℝ) 1, sphereArc u v t = w then Classical.choose h else 0

private lemma arcParamOf_spec {u v w : EuclideanSpace ℝ (Fin 3)}
    (h : ∃ t ∈ Ioo (0 : ℝ) 1, sphereArc u v t = w) :
    arcParamOf u v w ∈ Ioo (0 : ℝ) 1 ∧ sphereArc u v (arcParamOf u v w) = w := by
  classical
  simp only [arcParamOf, dite_eq_left h]
  exact Classical.choose_spec h

private lemma arcParamOf_eq_of_mem {u v : EuclideanSpace ℝ (Fin 3)}
    (hind : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    arcParamOf u v (sphereArc u v t) = t := by
  obtain ⟨_, heq⟩ := arcParamOf_spec ⟨t, ht, rfl⟩
  exact sphereArc_injective hind heq

private lemma fin3_rot_distinct (i : Fin 3) :
    i ≠ finRotate 3 i ∧ i ≠ finRotate 3 (finRotate 3 i) ∧
      finRotate 3 i ≠ finRotate 3 (finRotate 3 i) := by
  fin_cases i <;> decide

/-- At any vertex `P ∈ S`, a family `F` of planar strictly convex triangles on `S` without heavy
intersections (`IntersectBadly`) has at most `3 * S.card - 9` triangles incident to `P` whenever
`4 ≤ S.card`. -/
theorem card_incident_triangles_le
    (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 3))
    (hF : ∀ T ∈ F, IsConvexPlanarPolygon T ∧ T.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3))))
    (hpw : (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 3)).Pairwise
      (fun T₁ T₂ ↦ ¬ IntersectBadly T₁ T₂))
    (P : EuclideanSpace ℝ (Fin 3))
    [DecidablePred fun T : Polygon (EuclideanSpace ℝ (Fin 3)) 3 ↦ P ∈ T.vertexSet]
    (hP : P ∈ S) (hn4 : 4 ≤ S.card) :
    (F.filter (fun T ↦ P ∈ T.vertexSet)).card ≤ 3 * S.card - 9 := by
  classical
  let FP : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 3) := F.filter (fun T ↦ P ∈ T.vertexSet)
  let V : Finset (EuclideanSpace ℝ (Fin 3)) := (S.erase P).image (rayDir P)
  have hV_card : V.card ≤ S.card - 1 := by
    calc
      V.card ≤ (S.erase P).card := Finset.card_image_le
      _ = S.card - 1 := Finset.card_erase_of_mem hP
  have hV_unit : ∀ u ∈ V, ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨Q, hQ, rfl⟩
    exact norm_rayDir (Finset.ne_of_mem_erase hQ)
  let idxP : ∀ T ∈ FP, Fin 3 := fun T hT ↦
    Classical.choose ((Finset.mem_filter.mp hT).2)
  have hidxP : ∀ (T : Polygon (EuclideanSpace ℝ (Fin 3)) 3) (hT : T ∈ FP),
      T (idxP T hT) = P := fun T hT ↦
    Classical.choose_spec ((Finset.mem_filter.mp hT).2)
  let rayU : ∀ T ∈ FP, EuclideanSpace ℝ (Fin 3) := fun T hT ↦
    rayDir P (T (finRotate 3 (idxP T hT)))
  let rayV : ∀ T ∈ FP, EuclideanSpace ℝ (Fin 3) := fun T hT ↦
    rayDir P (T (finRotate 3 (finRotate 3 (idxP T hT))))
  have hT_memF : ∀ T ∈ FP, T ∈ F := fun T hT ↦ (Finset.mem_filter.mp hT).1
  have hrayU_mem : ∀ T (hT : T ∈ FP), rayU T hT ∈ V := by
    intro T hT
    refine Finset.mem_image.mpr ⟨T (finRotate 3 (idxP T hT)),
      Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [← hidxP T hT]
      exact (hF T (hT_memF T hT)).1.injective.ne (fin3_rot_distinct (idxP T hT)).1.symm
    · exact Finset.mem_coe.mp ((hF T (hT_memF T hT)).2 (T.apply_mem_vertexSet _))
  have hrayV_mem : ∀ T (hT : T ∈ FP), rayV T hT ∈ V := by
    intro T hT
    refine Finset.mem_image.mpr ⟨T (finRotate 3 (finRotate 3 (idxP T hT))),
      Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [← hidxP T hT]
      exact (hF T (hT_memF T hT)).1.injective.ne (fin3_rot_distinct (idxP T hT)).2.1.symm
    · exact Finset.mem_coe.mp ((hF T (hT_memF T hT)).2 (T.apply_mem_vertexSet _))
  have hray_indep : ∀ T (hT : T ∈ FP),
      ∀ a b : ℝ, a • rayU T hT + b • rayV T hT = 0 → a = 0 ∧ b = 0 := by
    intro T hT
    dsimp [rayU, rayV]
    rw [← hidxP T hT]
    have hd := fin3_rot_distinct (idxP T hT)
    exact triangle_rayDirs_linIndep (hF T (hT_memF T hT)).1 hd.1 hd.2.1 hd.2.2
  have harc_disj : ∀ T₁ (hT₁ : T₁ ∈ FP) T₂ (hT₂ : T₂ ∈ FP), T₁ ≠ T₂ →
      Disjoint (sphereArc (rayU T₁ hT₁) (rayV T₁ hT₁) '' Ioo (0 : ℝ) 1)
        (sphereArc (rayU T₂ hT₂) (rayV T₂ hT₂) '' Ioo (0 : ℝ) 1) := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Set.disjoint_left]
    rintro w ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hind₁ := fin3_rot_distinct (idxP T₁ hT₁)
    have hind₂ := fin3_rot_distinct (idxP T₂ hT₂)
    obtain ⟨ρ₁, hρ₁, hmem₁⟩ := triangle_ray_mem_intrinsicInterior
      (hF T₁ (hT_memF T₁ hT₁)).1 hind₁.1 hind₁.2.1 hind₁.2.2 ht₁.1 ht₁.2
    obtain ⟨ρ₂, hρ₂, hmem₂⟩ := triangle_ray_mem_intrinsicInterior
      (hF T₂ (hT_memF T₂ hT₂)).1 hind₂.1 hind₂.2.1 hind₂.2.2 ht₂.1 ht₂.2
    let r : ℝ := min ρ₁ ρ₂ / 2
    have hr0 : 0 < r := half_pos (lt_min hρ₁ hρ₂)
    have hr1 : r < ρ₁ := lt_of_lt_of_le (half_lt_self (lt_min hρ₁ hρ₂)) (min_le_left _ _)
    have hr2 : r < ρ₂ := lt_of_lt_of_le (half_lt_self (lt_min hρ₁ hρ₂)) (min_le_right _ _)
    have hp1 := hmem₁ r hr0 hr1
    have hp2 := hmem₂ r hr0 hr2
    rw [hidxP T₁ hT₁] at hp1
    rw [hidxP T₂ hT₂] at hp2
    change P + r • sphereArc (rayU T₂ hT₂) (rayV T₂ hT₂) t₂ ∈
      intrinsicInterior ℝ (T₂.hull ℝ) at hp2
    rw [heq] at hp2
    exact hpw (hT_memF T₁ hT₁) (hT_memF T₂ hT₂) hne
      ((intersectStronglyBadly_def T₁ T₂).mpr ⟨⟨P, (Finset.mem_filter.mp hT₁).2,
        (Finset.mem_filter.mp hT₂).2⟩, _, hp1, hp2⟩).intersectBadly
  let subdivSet : ∀ T ∈ FP, Finset ℝ := fun T hT ↦
    (V.filter fun w ↦ ∃ t ∈ Ioo (0 : ℝ) 1, sphereArc (rayU T hT) (rayV T hT) t = w).image
      (arcParamOf (rayU T hT) (rayV T hT))
  have hsubdiv_Ioo : ∀ T (hT : T ∈ FP), ∀ t ∈ subdivSet T hT, t ∈ Ioo (0 : ℝ) 1 := by
    intro T hT t ht
    rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
    exact (arcParamOf_spec (Finset.mem_filter.mp hw).2).1
  have hsubdiv_iff : ∀ T (hT : T ∈ FP), ∀ t ∈ Ioo (0 : ℝ) 1,
      sphereArc (rayU T hT) (rayV T hT) t ∈ V ↔ t ∈ subdivSet T hT := by
    intro T hT t ht
    refine ⟨fun hw ↦ Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hw, t, ht, rfl⟩,
      arcParamOf_eq_of_mem (hray_indep T hT) ht⟩, fun htM ↦ ?_⟩
    rcases Finset.mem_image.mp htM with ⟨w, hw, rfl⟩
    rw [(arcParamOf_spec (Finset.mem_filter.mp hw).2).2]
    exact (Finset.mem_filter.mp hw).1
  let Piece := Σ p : {T : Polygon (EuclideanSpace ℝ (Fin 3)) 3 // T ∈ FP},
    Fin ((subdivSet p.1 p.2).card + 1)
  let endL : Piece → {w : EuclideanSpace ℝ (Fin 3) // w ∈ V} := fun e ↦
    ⟨sphereArc (rayU e.1.1 e.1.2) (rayV e.1.1 e.1.2)
      (subdivParam (subdivSet e.1.1 e.1.2) e.2.val), by
      by_cases h0 : e.2.val = 0
      · rw [h0, subdivParam_zero, sphereArc_zero (hV_unit _ (hrayU_mem e.1.1 e.1.2))]
        exact hrayU_mem e.1.1 e.1.2
      · have hcard : e.2.val ≤ (subdivSet e.1.1 e.1.2).card := by have := e.2.isLt; omega
        have htM := subdivParam_mem (by omega) hcard
        exact (hsubdiv_iff e.1.1 e.1.2 _ (hsubdiv_Ioo e.1.1 e.1.2 _ htM)).mpr htM⟩
  let endR : Piece → {w : EuclideanSpace ℝ (Fin 3) // w ∈ V} := fun e ↦
    ⟨sphereArc (rayU e.1.1 e.1.2) (rayV e.1.1 e.1.2)
      (subdivParam (subdivSet e.1.1 e.1.2) (e.2.val + 1)), by
      by_cases hlast : e.2.val + 1 = (subdivSet e.1.1 e.1.2).card + 1
      · rw [hlast, subdivParam_last, sphereArc_one _ (hV_unit _ (hrayV_mem e.1.1 e.1.2))]
        exact hrayV_mem e.1.1 e.1.2
      · have hcard : e.2.val + 1 ≤ (subdivSet e.1.1 e.1.2).card := by have := e.2.isLt; omega
        have htM := subdivParam_mem (by omega) hcard
        exact (hsubdiv_iff e.1.1 e.1.2 _ (hsubdiv_Ioo e.1.1 e.1.2 _ htM)).mpr htM⟩
  have hpiece_lt : ∀ e : Piece,
      subdivParam (subdivSet e.1.1 e.1.2) e.2.val <
        subdivParam (subdivSet e.1.1 e.1.2) (e.2.val + 1) := by
    intro e
    have hlt := e.2.isLt
    exact subdivParam_strictMonoOn (hsubdiv_Ioo e.1.1 e.1.2)
      (by change e.2.val ≤ (subdivSet e.1.1 e.1.2).card + 1; omega)
      (by change e.2.val + 1 ≤ (subdivSet e.1.1 e.1.2).card + 1; omega)
      (Nat.lt_succ_self _)
  have hend_ne : ∀ e : Piece, endL e ≠ endR e := by
    intro e h
    exact (hpiece_lt e).ne (sphereArc_injective (hray_indep e.1.1 e.1.2) (congrArg Subtype.val h))
  have hpiece_arc : ∀ e : Piece,
      sphereArc (endL e).1 (endR e).1 '' Ioo (0 : ℝ) 1 =
        sphereArc (rayU e.1.1 e.1.2) (rayV e.1.1 e.1.2) ''
          Ioo (subdivParam (subdivSet e.1.1 e.1.2) e.2.val)
            (subdivParam (subdivSet e.1.1 e.1.2) (e.2.val + 1)) := fun e ↦
    sphereArc_subarc_image_Ioo (hray_indep e.1.1 e.1.2) (hpiece_lt e)
  have hpiece_sub : ∀ e : Piece,
      sphereArc (endL e).1 (endR e).1 '' Ioo (0 : ℝ) 1 ⊆
        sphereArc (rayU e.1.1 e.1.2) (rayV e.1.1 e.1.2) '' Ioo (0 : ℝ) 1 := by
    intro e
    rw [hpiece_arc e]
    refine image_mono (Ioo_subset_Ioo
      (subdivParam_mem_Icc (hsubdiv_Ioo e.1.1 e.1.2) e.2.val).1
      (subdivParam_mem_Icc (hsubdiv_Ioo e.1.1 e.1.2) (e.2.val + 1)).2)
  have hpiece_inj :
      Function.Injective (fun e : Piece ↦ (s(endL e, endR e) : Sym2 {w // w ∈ V})) := by
    intro e₁ e₂ heq
    have hmid_mem : sphereArc (endL e₁).1 (endR e₁).1 (1 / 2 : ℝ) ∈
        sphereArc (endL e₂).1 (endR e₂).1 '' Ioo (0 : ℝ) 1 := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
        exact mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
      · rw [← h1, ← h2]
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [← sphereArc_symm]
        norm_num
    have hm1 : sphereArc (endL e₁).1 (endR e₁).1 (1 / 2 : ℝ) ∈
        sphereArc (rayU e₁.1.1 e₁.1.2) (rayV e₁.1.1 e₁.1.2) '' Ioo (0 : ℝ) 1 :=
      hpiece_sub e₁ (mem_image_of_mem _ ⟨by norm_num, by norm_num⟩)
    have hm2 : sphereArc (endL e₁).1 (endR e₁).1 (1 / 2 : ℝ) ∈
        sphereArc (rayU e₂.1.1 e₂.1.2) (rayV e₂.1.1 e₂.1.2) '' Ioo (0 : ℝ) 1 :=
      hpiece_sub e₂ hmid_mem
    have hT_eq : e₁.1 = e₂.1 := by
      by_contra hTne
      exact Set.disjoint_left.mp
        (harc_disj e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 (fun h ↦ hTne (Subtype.ext h))) hm1 hm2
    rcases e₁ with ⟨p₁, r₁⟩
    rcases e₂ with ⟨p₂, r₂⟩
    dsimp only at hT_eq
    subst hT_eq
    have hr_eq : r₁ = r₂ := by
      have hm1' : sphereArc (endL ⟨p₁, r₁⟩).1 (endR ⟨p₁, r₁⟩).1 (1 / 2 : ℝ) ∈
          sphereArc (endL ⟨p₁, r₁⟩).1 (endR ⟨p₁, r₁⟩).1 '' Ioo (0 : ℝ) 1 :=
        mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
      rw [hpiece_arc ⟨p₁, r₁⟩] at hm1'
      rw [hpiece_arc ⟨p₁, r₂⟩] at hmid_mem
      rcases hm1' with ⟨t₁, ht₁, hval1⟩
      rcases hmid_mem with ⟨t₂, ht₂, hval2⟩
      have ht_eq : t₁ = t₂ := sphereArc_injective (hray_indep p₁.1 p₁.2) (hval1.trans hval2.symm)
      subst ht_eq
      have hmono := subdivParam_strictMonoOn (hsubdiv_Ioo p₁.1 p₁.2)
      have hr1_lt := r₁.isLt
      have hr2_lt := r₂.isLt
      have h1 : r₁.val < r₂.val + 1 :=
        (hmono.lt_iff_lt (by change r₁.val ≤ (subdivSet p₁.1 p₁.2).card + 1; omega)
          (by change r₂.val + 1 ≤ (subdivSet p₁.1 p₁.2).card + 1; omega)).mp (ht₁.1.trans ht₂.2)
      have h2 : r₂.val < r₁.val + 1 :=
        (hmono.lt_iff_lt (by change r₂.val ≤ (subdivSet p₁.1 p₁.2).card + 1; omega)
          (by change r₁.val + 1 ≤ (subdivSet p₁.1 p₁.2).card + 1; omega)).mp (ht₂.1.trans ht₁.2)
      exact Fin.ext (by omega)
    subst hr_eq
    rfl
  let G : SimpleGraph {w : EuclideanSpace ℝ (Fin 3) // w ∈ V} :=
    SimpleGraph.fromEdgeSet (range fun e : Piece ↦ s(endL e, endR e))
  have hFP_le_edge : FP.card ≤ G.edgeSet.ncard := by
    have h_edgeSet : G.edgeSet = (range fun e : Piece ↦ s(endL e, endR e)) \ Sym2.diagSet :=
      SimpleGraph.edgeSet_fromEdgeSet _
    have h_nodup : Disjoint (range fun e : Piece ↦ s(endL e, endR e)) Sym2.diagSet := by
      rw [Set.disjoint_left]
      rintro _ ⟨e, rfl⟩ hdiag
      rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
      exact hend_ne e hdiag
    rw [h_edgeSet, h_nodup.sdiff_eq_left, Set.ncard_range_of_injective hpiece_inj,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    calc
      FP.card = ∑ _p : {T // T ∈ FP}, 1 := by simp
      _ ≤ ∑ p : {T // T ∈ FP}, ((subdivSet p.1 p.2).card + 1) :=
        Finset.sum_le_sum fun _ _ ↦ Nat.le_add_left 1 _
      _ = ∑ p : {T // T ∈ FP}, Fintype.card (Fin ((subdivSet p.1 p.2).card + 1)) := by
        simp only [Fintype.card_fin]
  by_cases hV3 : V.card < 3
  · have hG_le1 : G.edgeSet.ncard ≤ 1 := by
      have hsub : G.edgeSet ⊆ (⊤ : SimpleGraph {w // w ∈ V}).edgeSet :=
        SimpleGraph.edgeSet_mono le_top
      have htop : (⊤ : SimpleGraph {w // w ∈ V}).edgeSet.ncard = V.card.choose 2 := by
        rw [Set.ncard_eq_toFinset_card']
        change (⊤ : SimpleGraph {w // w ∈ V}).edgeFinset.card = V.card.choose 2
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]
      have hle := (Set.ncard_le_ncard hsub).trans_eq htop
      have hch : V.card.choose 2 ≤ 1 := by
        interval_cases V.card <;> decide
      exact hle.trans hch
    change FP.card ≤ 3 * S.card - 9
    omega
  · push Not at hV3
    let planes : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
      (V.image fun v ↦ (v, v)) ∪
        (FP.attach.image fun p ↦ (rayU p.1 p.2, rayV p.1 p.2))
    obtain ⟨N, hN_norm, hN_avoid⟩ := exists_pole_avoiding_planes planes
    obtain ⟨e₁, e₂, he₁, he₂, h12, h1N, h2N⟩ := exists_orthonormal_with_third hN_norm
    let stereo : EuclideanSpace ℝ (Fin 3) → ℂ := stereoProj e₁ e₂ N
    have hV_ne_N : ∀ w ∈ V, w ≠ N := by
      intro w hw hEq
      refine hN_avoid (w, w) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw)) 1 0 ?_
      simp [hEq]
    have harc_ne_N : ∀ (e : Piece) (s : ℝ), sphereArc (endL e).1 (endR e).1 s ≠ N := by
      intro e s hEq
      let a := subdivParam (subdivSet e.1.1 e.1.2) e.2.val
      let b := subdivParam (subdivSet e.1.1 e.1.2) (e.2.val + 1)
      let c₀ := ‖(1 - a) • rayU e.1.1 e.1.2 + a • rayV e.1.1 e.1.2‖⁻¹
      let c₁ := ‖(1 - b) • rayU e.1.1 e.1.2 + b • rayV e.1.1 e.1.2‖⁻¹
      let k := ‖(1 - s) • (endL e).1 + s • (endR e).1‖⁻¹
      refine hN_avoid (rayU e.1.1 e.1.2, rayV e.1.1 e.1.2)
        (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨e.1.1, e.1.2⟩, Finset.mem_attach _ _, rfl⟩))
        (k * ((1 - s) * c₀ * (1 - a) + s * c₁ * (1 - b)))
        (k * ((1 - s) * c₀ * a + s * c₁ * b)) ?_
      rw [← hEq]
      calc
        sphereArc (endL e).1 (endR e).1 s
            = (k * (1 - s)) • (endL e).1 + (k * s) • (endR e).1 := by
              simp only [sphereArc_def, k, smul_add, smul_smul]
        _ = (k * (1 - s)) • ((c₀ * (1 - a)) • rayU e.1.1 e.1.2 + (c₀ * a) • rayV e.1.1 e.1.2) +
              (k * s) • ((c₁ * (1 - b)) • rayU e.1.1 e.1.2 + (c₁ * b) • rayV e.1.1 e.1.2) := by
              simp only [endL, endR, sphereArc_def, a, b, c₀, c₁, smul_add, smul_smul]
        _ = (k * ((1 - s) * c₀ * (1 - a) + s * c₁ * (1 - b))) • rayU e.1.1 e.1.2 +
              (k * ((1 - s) * c₀ * a + s * c₁ * b)) • rayV e.1.1 e.1.2 := by
              simp only [add_smul, mul_smul, smul_add]
              abel
    have hpiece_indep : ∀ e : Piece,
        ∀ a b : ℝ, a • (endL e).1 + b • (endR e).1 = 0 → a = 0 ∧ b = 0 := fun e ↦
      sphereArc_subarc_linIndep (hray_indep e.1.1 e.1.2) (hpiece_lt e).ne
    have hpiece_unit : ∀ (e : Piece) (s : ℝ), ‖sphereArc (endL e).1 (endR e).1 s‖ = 1 :=
      fun e s ↦ norm_sphereArc (hpiece_indep e) s
    let edgeOfAdj : ∀ ⦃u v : {w // w ∈ V}⦄, G.Adj u v → Piece := fun u v h ↦
      Classical.choose (by
        have hmem : s(u, v) ∈ range fun e : Piece ↦ s(endL e, endR e) := by
          rw [← SimpleGraph.mem_edgeSet, SimpleGraph.edgeSet_fromEdgeSet] at h
          exact h.1
        exact hmem)
    have hedgeOfAdj : ∀ ⦃u v : {w // w ∈ V}⦄ (h : G.Adj u v),
        s(endL (edgeOfAdj h), endR (edgeOfAdj h)) = s(u, v) := fun u v h ↦
      Classical.choose_spec (by
        have hmem : s(u, v) ∈ range fun e : Piece ↦ s(endL e, endR e) := by
          rw [← SimpleGraph.mem_edgeSet, SimpleGraph.edgeSet_fromEdgeSet] at h
          exact h.1
        exact hmem)
    let arcPath : ∀ ⦃u v : {w // w ∈ V}⦄, G.Adj u v → _root_.Path (stereo u.1) (stereo v.1) :=
      fun u v h ↦
        let e := edgeOfAdj h
        have hcont : Continuous (fun t : unitInterval ↦
            stereo (sphereArc (endL e).1 (endR e).1 t.1)) := by
          refine (continuousOn_stereoProj hN_norm).comp_continuous
            ((continuous_sphereArc (hpiece_indep e)).comp continuous_subtype_val) fun t ↦ ?_
          exact ⟨hpiece_unit e t.1, harc_ne_N e t.1⟩
        if hdir : endL e = u ∧ endR e = v then
          { toFun := fun t ↦ stereo (sphereArc (endL e).1 (endR e).1 t.1)
            continuous_toFun := hcont
            source' := by
              have hL := congrArg Subtype.val hdir.1
              change stereo (sphereArc (endL e).1 (endR e).1 0) = stereo u.1
              rw [hL, sphereArc_zero (hV_unit _ u.2)]
            target' := by
              have hR := congrArg Subtype.val hdir.2
              change stereo (sphereArc (endL e).1 (endR e).1 1) = stereo v.1
              rw [hR, sphereArc_one _ (hV_unit _ v.2)] }
        else
          have hrev : endL e = v ∧ endR e = u := by
            rcases Sym2.eq_iff.mp (hedgeOfAdj h) with h1 | h2
            · exact (hdir h1).elim
            · exact h2
          { toFun := fun t ↦ stereo (sphereArc (endL e).1 (endR e).1 (1 - t.1))
            continuous_toFun :=
              (continuousOn_stereoProj hN_norm).comp_continuous
                ((continuous_sphereArc (hpiece_indep e)).comp
                  (continuous_const.sub continuous_subtype_val)) fun t ↦
                ⟨hpiece_unit e (1 - t.1), harc_ne_N e (1 - t.1)⟩
            source' := by
              have hR := congrArg Subtype.val hrev.2
              change stereo (sphereArc (endL e).1 (endR e).1 (1 - 0)) = stereo u.1
              rw [sub_zero, hR, sphereArc_one _ (hV_unit _ u.2)]
            target' := by
              have hL := congrArg Subtype.val hrev.1
              change stereo (sphereArc (endL e).1 (endR e).1 (1 - 1)) = stereo v.1
              rw [sub_self, hL, sphereArc_zero (hV_unit _ v.2)] }
    have harcPath_ioo : ∀ ⦃u v : {w // w ∈ V}⦄ (h : G.Adj u v),
        arcPath h '' Ioo (0 : unitInterval) 1 =
          stereo '' (sphereArc (endL (edgeOfAdj h)).1 (endR (edgeOfAdj h)).1 '' Ioo (0 : ℝ) 1) := by
      intro u v h
      dsimp [arcPath]
      split_ifs with hdir
      · ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          exact ⟨_, ⟨t.1, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨s, ⟨hs0, hs1⟩, rfl⟩, rfl⟩
          exact ⟨⟨s, hs0.le, hs1.le⟩, ⟨hs0, hs1⟩, rfl⟩
      · ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          exact ⟨_, ⟨1 - t.1, ⟨sub_pos.mpr ht1, sub_lt_self 1 ht0⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨s, ⟨hs0, hs1⟩, rfl⟩, rfl⟩
          refine ⟨⟨1 - s, sub_nonneg.mpr hs1.le, sub_le_self 1 hs0.le⟩,
            ⟨sub_pos.mpr hs1, sub_lt_self 1 hs0⟩, ?_⟩
          simp
    have hplanar : G.IsTopologicallyPlanar := by
      refine SimpleGraph.IsPlanarDrawing.of_unsymmetrized
        (fun u v huv ↦ Subtype.ext (injOn_stereoProj he₁ he₂ hN_norm h12 h1N h2N
          ⟨hV_unit u.1 u.2, hV_ne_N u.1 u.2⟩ ⟨hV_unit v.1 v.2, hV_ne_N v.1 v.2⟩ huv))
        arcPath ?_ ?_ ?_
      · intro u v h t₁ t₂ ht
        dsimp [arcPath] at ht
        split_ifs at ht with hdir
        · have hs := injOn_stereoProj he₁ he₂ hN_norm h12 h1N h2N
            ⟨hpiece_unit _ t₁.1, harc_ne_N _ t₁.1⟩ ⟨hpiece_unit _ t₂.1, harc_ne_N _ t₂.1⟩ ht
          exact Subtype.ext (sphereArc_injective (hpiece_indep _) hs)
        · have hs := injOn_stereoProj he₁ he₂ hN_norm h12 h1N h2N
            ⟨hpiece_unit _ (1 - t₁.1), harc_ne_N _ (1 - t₁.1)⟩
            ⟨hpiece_unit _ (1 - t₂.1), harc_ne_N _ (1 - t₂.1)⟩ ht
          have h1s := sphereArc_injective (hpiece_indep _) hs
          exact Subtype.ext (by linarith)
      · intro u v h w hw
        rw [harcPath_ioo h] at hw
        rcases hw with ⟨x, ⟨s, ⟨hs0, hs1⟩, hxs⟩, hst⟩
        subst hxs
        let e := edgeOfAdj h
        have hx_eq : sphereArc (endL e).1 (endR e).1 s = w.1 :=
          injOn_stereoProj he₁ he₂ hN_norm h12 h1N h2N
            ⟨hpiece_unit e s, harc_ne_N e s⟩ ⟨hV_unit w.1 w.2, hV_ne_N w.1 w.2⟩ hst
        have hmem_sub : sphereArc (endL e).1 (endR e).1 s ∈
            sphereArc (rayU e.1.1 e.1.2) (rayV e.1.1 e.1.2) ''
              Ioo (subdivParam (subdivSet e.1.1 e.1.2) e.2.val)
                (subdivParam (subdivSet e.1.1 e.1.2) (e.2.val + 1)) := by
          rw [← hpiece_arc e]
          exact mem_image_of_mem _ ⟨hs0, hs1⟩
        rcases hmem_sub with ⟨t', ⟨ht'_lo, ht'_hi⟩, ht'_eq⟩
        have ht'_Ioo : t' ∈ Ioo (0 : ℝ) 1 :=
          Ioo_subset_Ioo (subdivParam_mem_Icc (hsubdiv_Ioo e.1.1 e.1.2) e.2.val).1
            (subdivParam_mem_Icc (hsubdiv_Ioo e.1.1 e.1.2) (e.2.val + 1)).2 ⟨ht'_lo, ht'_hi⟩
        have ht'_M : t' ∈ subdivSet e.1.1 e.1.2 :=
          (hsubdiv_iff e.1.1 e.1.2 t' ht'_Ioo).mp (ht'_eq ▸ hx_eq ▸ w.2)
        exact subdivParam_no_mem_between (hsubdiv_Ioo e.1.1 e.1.2)
          (by have := e.2.isLt; omega) ht'_M ⟨ht'_lo, ht'_hi⟩
      · intro u v u' v' h h' hne
        rw [harcPath_ioo h, harcPath_ioo h', Set.disjoint_left]
        rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hst⟩
        have hx_eq : x₁ = x₂ := injOn_stereoProj he₁ he₂ hN_norm h12 h1N h2N
          (by
            rcases hx₁ with ⟨s, _, rfl⟩
            exact ⟨hpiece_unit _ s, harc_ne_N _ s⟩)
          (by
            rcases hx₂ with ⟨s, _, rfl⟩
            exact ⟨hpiece_unit _ s, harc_ne_N _ s⟩)
          (hst.symm : stereoProj e₁ e₂ N x₁ = stereoProj e₁ e₂ N x₂)
        subst hx_eq
        let e := edgeOfAdj h
        let e' := edgeOfAdj h'
        have he1_eq : e.1 = e'.1 := by
          by_contra hT_ne
          have hT_val_ne : e.1.1 ≠ e'.1.1 := fun hval ↦ hT_ne (Subtype.ext hval)
          exact Set.disjoint_left.mp (harc_disj e.1.1 e.1.2 e'.1.1 e'.1.2 hT_val_ne)
            (hpiece_sub e hx₁) (hpiece_sub e' hx₂)
        have he2_eq : e.2.val = e'.2.val := by
          have hm1 : x₁ ∈ sphereArc (rayU e.1.1 e.1.2) (rayV e.1.1 e.1.2) ''
              Ioo (subdivParam (subdivSet e.1.1 e.1.2) e.2.val)
                (subdivParam (subdivSet e.1.1 e.1.2) (e.2.val + 1)) := by
            rw [← hpiece_arc e]; exact hx₁
          have hm2 : x₁ ∈ sphereArc (rayU e'.1.1 e'.1.2) (rayV e'.1.1 e'.1.2) ''
              Ioo (subdivParam (subdivSet e'.1.1 e'.1.2) e'.2.val)
                (subdivParam (subdivSet e'.1.1 e'.1.2) (e'.2.val + 1)) := by
            rw [← hpiece_arc e']; exact hx₂
          rcases hm1 with ⟨t₁, ⟨ht₁_lo, ht₁_hi⟩, rfl⟩
          rcases hm2 with ⟨t₂, ⟨ht₂_lo, ht₂_hi⟩, ht₂_eq⟩
          have ht₂_eq' : sphereArc (rayU e.1.1 e.1.2) (rayV e.1.1 e.1.2) t₂ =
              sphereArc (rayU e.1.1 e.1.2) (rayV e.1.1 e.1.2) t₁ := by
            simpa [he1_eq] using ht₂_eq
          have ht_eq : t₂ = t₁ := sphereArc_injective (hray_indep e.1.1 e.1.2) ht₂_eq'
          subst ht_eq
          have ht₂_lo' : subdivParam (subdivSet e.1.1 e.1.2) e'.2.val < t₂ := by
            simpa [he1_eq] using ht₂_lo
          have ht₂_hi' : t₂ < subdivParam (subdivSet e.1.1 e.1.2) (e'.2.val + 1) := by
            simpa [he1_eq] using ht₂_hi
          have hmono := subdivParam_strictMonoOn (hsubdiv_Ioo e.1.1 e.1.2)
          have hj_lt : e'.2.val < (subdivSet e.1.1 e.1.2).card + 1 := by
            simpa [he1_eq] using e'.2.isLt
          by_contra hne_idx
          rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
          · have hle : subdivParam (subdivSet e.1.1 e.1.2) (e.2.val + 1) ≤
                subdivParam (subdivSet e.1.1 e.1.2) e'.2.val :=
              hmono.monotoneOn (by change e.2.val + 1 ≤ _; omega)
                (by change e'.2.val ≤ _; omega) (by omega)
            linarith
          · have hle : subdivParam (subdivSet e.1.1 e.1.2) (e'.2.val + 1) ≤
                subdivParam (subdivSet e.1.1 e.1.2) e.2.val :=
              hmono.monotoneOn (by change e'.2.val + 1 ≤ _; omega)
                (by change e.2.val ≤ _; omega) (by omega)
            linarith
        have he_eq : e = e' := by
          rcases e with ⟨p, i⟩
          rcases e' with ⟨p', i'⟩
          dsimp at he1_eq he2_eq
          subst he1_eq
          congr 1
          exact Fin.ext he2_eq
        exact hne ((hedgeOfAdj h).symm.trans (by
          change s(endL e, endR e) = s(u', v')
          rw [he_eq]
          exact hedgeOfAdj h'))
    have heuler := hplanar.euler_edge_bounds.1 (by simpa using hV3)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at heuler
    change FP.card ≤ 3 * S.card - 9
    omega

/-- Double-counting the local spherical link bound over all `n` vertices yields
`3 * f₃(n, 3) ≤ n * (3 * n - 9)` for every `n ≥ 4`. -/
theorem three_mul_f₃_three_le {n : ℕ} (hn : 4 ≤ n) :
    3 * f₃ n 3 ≤ n * (3 * n - 9) := by
  classical
  have hf_le : ∀ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 3)),
      S.card = n →
      (∀ T ∈ F, IsConvexPlanarPolygon T ∧ T.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) →
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 3)).Pairwise
        (fun T₁ T₂ ↦ ¬ IntersectBadly T₁ T₂) →
      3 * F.card ≤ n * (3 * n - 9) := by
    intro S F hS hF hpw
    have hsum_eq :
        ∑ T ∈ F, (S.filter (fun P ↦ P ∈ T.vertexSet)).card =
          ∑ P ∈ S, (F.filter (fun T ↦ P ∈ T.vertexSet)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    have hleft : ∑ T ∈ F, (S.filter (fun P ↦ P ∈ T.vertexSet)).card = 3 * F.card := by
      have hcard3 : ∀ T ∈ F, (S.filter (fun P ↦ P ∈ T.vertexSet)).card = 3 := by
        intro T hT
        have hcoe : (S.filter (fun P ↦ P ∈ T.vertexSet) : Set (EuclideanSpace ℝ (Fin 3))) =
            T.vertexSet := by
          ext P
          simp only [Finset.coe_filter]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun hP ↦ ⟨Finset.mem_coe.mp ((hF T hT).2 hP), hP⟩⟩
        rw [← Set.ncard_coe_finset, hcoe, (hF T hT).1.ncard_vertexSet]
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    have hright : ∑ P ∈ S, (F.filter (fun T ↦ P ∈ T.vertexSet)).card ≤ n * (3 * n - 9) := by
      calc
        ∑ P ∈ S, (F.filter (fun T ↦ P ∈ T.vertexSet)).card
            ≤ ∑ _P ∈ S, (3 * n - 9) := Finset.sum_le_sum fun P hP ↦ by
              rw [← hS]
              exact card_incident_triangles_le S F hF hpw P hP (hS ▸ hn)
        _ = n * (3 * n - 9) := by rw [Finset.sum_const, hS, smul_eq_mul]
    linarith
  have hinf : Infinite (EuclideanSpace ℝ (Fin 3)) :=
    Infinite.of_injective (fun m : ℕ ↦ !₂[(m : ℝ), 0, 0]) fun a b hab ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hab
      exact Nat.cast_injective this
  obtain ⟨S₀, -, hS₀⟩ :=
    Infinite.exists_superset_card_eq (∅ : Finset (EuclideanSpace ℝ (Fin 3))) n (Nat.zero_le n)
  obtain ⟨S, F, hS, hF, hpw, hmax⟩ :=
    Nat.sSup_mem (s := {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 3)),
      S.card = n ∧
      (∀ T ∈ F, IsConvexPlanarPolygon T ∧ T.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 3)).Pairwise
        (fun T₁ T₂ ↦ ¬ IntersectBadly T₁ T₂) ∧
      F.card = m}) ⟨0, S₀, ∅, hS₀, by simp, by simp, rfl⟩
      ⟨n.choose 3, by
        rintro _ ⟨S', F', hS', hF', hpw', rfl⟩
        exact card_le_choose_of_pairwise_not_intersectStronglyBadly hS' hF'
          (fun T₁ h₁ T₂ h₂ hne hsb ↦ hpw' h₁ h₂ hne hsb.intersectBadly)⟩
  rw [f₃_def, ← hmax]
  exact hf_le S F hS hF hpw

/-- Strict quadratic upper bound `f₃(n, 3) < n²` for every `1 ≤ n`. -/
theorem f₃_three_lt_sq {n : ℕ} (hn : 1 ≤ n) : (f₃ n 3 : ℝ) < (n : ℝ) ^ 2 := by
  by_cases hn4 : 4 ≤ n
  · have h3 := three_mul_f₃_three_le hn4
    have hsub : 3 * n - 9 + 9 = 3 * n := Nat.sub_add_cancel (by omega)
    have hnat : f₃ n 3 < n ^ 2 := by nlinarith
    exact_mod_cast hnat
  · have hle : f₃ n 3 ≤ n.choose 3 := by
      rw [f₃_le_iff]
      intro S F hS hF hpw
      exact card_le_choose_of_pairwise_not_intersectStronglyBadly hS hF
        (fun T₁ h₁ T₂ h₂ hne hsb ↦ hpw h₁ h₂ hne hsb.intersectBadly)
    have hnat : f₃ n 3 < n ^ 2 := by
      interval_cases n <;> simp only [Nat.choose] at hle <;> omega
    exact_mod_cast hnat

/-- Strict quadratic upper bound `f₃(n, k) < n²` for every `1 ≤ n` and `3 ≤ k`. -/
theorem f₃_lt_sq {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) : (f₃ n k : ℝ) < (n : ℝ) ^ 2 := by
  have hle : f₃ n k ≤ f₃ n 3 := by
    obtain ⟨d, rfl⟩ : ∃ d, k = 3 + d := ⟨k - 3, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc]
      exact (f₃_anti_right n (by omega)).trans (ih (by omega))
  exact lt_of_le_of_lt (by exact_mod_cast hle) (f₃_three_lt_sq hn)

/-- Strict quadratic upper bound `f₂(n, 3) < n²` for every `1 ≤ n`. -/
theorem f₂_three_lt_sq {n : ℕ} (hn : 1 ≤ n) : (f₂ n 3 : ℝ) < (n : ℝ) ^ 2 :=
  lt_of_le_of_lt (by exact_mod_cast f₂_le_f₃ n 3) (f₃_three_lt_sq hn)

/-- **Proposition 2** (`Hexagons.tex`, lines 102–108, 171–176): `f₂(n, 3) = Θ(n²)` as
`n → ∞`. -/
theorem f₂_three_isTheta_sq :
    (fun n : ℕ ↦ (f₂ n 3 : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
    exact (f₂_three_lt_sq hn).le
  · refine Asymptotics.IsBigO.of_bound 16 ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h4 : n ≤ 4 * ((n - 1) / 2) := by omega
    have h4r : (n : ℝ) ≤ 4 * (((n - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h4
    have hlb : (((n - 1) / 2 : ℕ) : ℝ) ^ 2 ≤ (f₂ n 3 : ℝ) := by
      exact_mod_cast div_two_sq_le_f₂ hn
    nlinarith [show (0 : ℝ) ≤ (((n - 1) / 2 : ℕ) : ℝ) by positivity]

end Papers.arxiv_1705_01272
