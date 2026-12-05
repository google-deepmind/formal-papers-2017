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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Extremal Lower-Bound Constructions (`f₂(n, 3)` and `f₃(n, 4)`)

This module formalizes monotonicity in the point count `n` for `f₂` and `f₃` together with the two
explicit quadratic lower-bound constructions from József Solymosi and Ching Wong, *Intersecting
hexagons in 3-space* (`arXiv:1705.01272v3`, `Hexagons.tex`):

1. **The Christmas tree arrangement** (Section 2, `Hexagons.tex`, line 176, Figure 6): `m`
   points on a semicircle in the `xy`-plane and `m + 1` points on the positive `z`-axis (`2m + 1`
   points in total) span `m²` planar triangles whose convex hulls pairwise intersect in `∅`, a
   common vertex, or an entire common edge, proving `m² ≤ f₂(2m + 1, 3)` and
   `((n - 1) / 2)² ≤ f₂(n, 3)` for all `n ≥ 3`.
2. **The translated prism arrangement** (Section 1.2, `Hexagons.tex`, lines 137–144, Figure 3):
   `m` points `(j, j², 0)` in general position on the `xy`-plane together with their vertical
   translates `(j, j², 1)` (`2m` points in total) span `m.choose 2` planar rectangles without
   heavy intersections, proving `m.choose 2 ≤ f₃(2m, 4)` and
   `(n / 2).choose 2 ≤ f₃(n, 4) ≤ f₃(n, 3)`.

## Main declarations

* `Papers.arxiv_1705_01272.f₂_mono_left`, `Papers.arxiv_1705_01272.f₃_mono_left`:
  monotonicity of `f₂(·, k)` and `f₃(·, k)` in the number of vertices.
* `Papers.arxiv_1705_01272.christmasTreeCirclePoint`,
  `Papers.arxiv_1705_01272.christmasTreeAxisPoint`,
  `Papers.arxiv_1705_01272.christmasTreePoints`,
  `Papers.arxiv_1705_01272.christmasTreeTriangle`,
  `Papers.arxiv_1705_01272.sq_le_f₂_two_mul_add_one`,
  `Papers.arxiv_1705_01272.div_two_sq_le_f₂`.
* `Papers.arxiv_1705_01272.prismBasePoint`, `Papers.arxiv_1705_01272.prismTopPoint`,
  `Papers.arxiv_1705_01272.prismPoints`, `Papers.arxiv_1705_01272.prismQuad`,
  `Papers.arxiv_1705_01272.choose_two_le_f₃_two_mul`,
  `Papers.arxiv_1705_01272.half_choose_two_le_f₃_four`,
  `Papers.arxiv_1705_01272.half_choose_two_le_f₃_three`.

## Source correspondence

* Section 1.2 (`Hexagons.tex`, lines 137–144, Figure 3): `prismBasePoint`, `prismTopPoint`,
  `prismPoints`, `prismQuad`, `choose_two_le_f₃_two_mul`, `half_choose_two_le_f₃_four`,
  `half_choose_two_le_f₃_three`.
* Section 2 (`Hexagons.tex`, line 176, Figure 6): `christmasTreeCirclePoint`,
  `christmasTreeAxisPoint`, `christmasTreePoints`, `christmasTreeTriangle`,
  `sq_le_f₂_two_mul_add_one`, `div_two_sq_le_f₂`.
-/

public section

open Set EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_1705_01272

/-! ### Section 1: Monotonicity in the Number of Ambient Points -/

private lemma exists_superset_finset_card_eq (S : Finset (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (hn : S.card ≤ n) :
    ∃ S' : Finset (EuclideanSpace ℝ (Fin 3)), S ⊆ S' ∧ S'.card = n := by
  have hinf : Infinite (EuclideanSpace ℝ (Fin 3)) :=
    Infinite.of_injective (fun m : ℕ ↦ !₂[(m : ℝ), 0, 0]) fun a b hab ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hab
      exact Nat.cast_injective this
  exact Infinite.exists_superset_card_eq S n hn

/-- Adding extra unused points cannot decrease `f₂(n, k)`. -/
theorem f₂_mono_left {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (k : ℕ) : f₂ n₁ k ≤ f₂ n₂ k := by
  rw [f₂_le_iff]
  intro S F hS hF hpw
  obtain ⟨S', hSS', hS'card⟩ := exists_superset_finset_card_eq S (hS ▸ hn)
  exact le_f₂_of_exists ⟨S', F, hS'card,
    fun P hP ↦ ⟨(hF P hP).1, (hF P hP).2.trans (Finset.coe_subset.mpr hSS')⟩, hpw, le_rfl⟩

/-- Adding extra unused points cannot decrease `f₃(n, k)`. -/
theorem f₃_mono_left {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (k : ℕ) : f₃ n₁ k ≤ f₃ n₂ k := by
  rw [f₃_le_iff]
  intro S F hS hF hpw
  obtain ⟨S', hSS', hS'card⟩ := exists_superset_finset_card_eq S (hS ▸ hn)
  exact le_f₃_of_exists ⟨S', F, hS'card,
    fun P hP ↦ ⟨(hF P hP).1, (hF P hP).2.trans (Finset.coe_subset.mpr hSS')⟩, hpw, le_rfl⟩

/-! ### Section 2: Christmas Tree Lower Bound for `f₂(n, 3)` -/

/-- The `j`-th circle point `(cos(π(j + 1)/(m + 1)), sin(π(j + 1)/(m + 1)), 0)` on the open upper
semicircle of the unit circle in the `xy`-plane. -/
noncomputable def christmasTreeCirclePoint (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin 3) :=
  let θ : ℝ := Real.pi * ((j.val : ℝ) + 1) / ((m : ℝ) + 1)
  !₂[Real.cos θ, Real.sin θ, 0]

/-- The `k`-th `z`-axis point `(0, 0, k + 1)` in the Christmas tree arrangement. -/
noncomputable def christmasTreeAxisPoint (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, (k : ℝ) + 1]

/-- The `2m + 1` points of the Christmas tree arrangement in `3`-space. -/
noncomputable def christmasTreePoints (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact (Finset.univ.image (christmasTreeCirclePoint m)) ∪
    (Finset.univ.image (fun k : Fin (m + 1) ↦ christmasTreeAxisPoint k.val))

/-- The `(j, k)`-th triangle of the Christmas tree arrangement connecting
`christmasTreeCirclePoint m j` with the consecutive `z`-axis pair
`christmasTreeAxisPoint (k + 1)` and `christmasTreeAxisPoint k`. -/
noncomputable def christmasTreeTriangle (m : ℕ) (j : Fin m) (k : Fin m) :
    Polygon (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨![christmasTreeCirclePoint m j, christmasTreeAxisPoint (k.val + 1),
    christmasTreeAxisPoint k.val]⟩

private lemma christmasTreeCirclePoint_angle_bounds (m : ℕ) (j : Fin m) :
    0 < Real.pi * ((j.val : ℝ) + 1) / ((m : ℝ) + 1) ∧
      Real.pi * ((j.val : ℝ) + 1) / ((m : ℝ) + 1) < Real.pi := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hj_pos : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
  have hj_lt : (j.val : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  refine ⟨div_pos (mul_pos Real.pi_pos hj_pos) hm, ?_⟩
  rw [div_lt_iff₀ hm]
  nlinarith [Real.pi_pos]

private lemma christmasTreeCirclePoint_injective (m : ℕ) :
    Function.Injective (christmasTreeCirclePoint m) := by
  intro j₁ j₂ h
  have hc : Real.cos (Real.pi * ((j₁.val : ℝ) + 1) / ((m : ℝ) + 1)) =
      Real.cos (Real.pi * ((j₂.val : ℝ) + 1) / ((m : ℝ) + 1)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  obtain ⟨h1_lo, h1_hi⟩ := christmasTreeCirclePoint_angle_bounds m j₁
  obtain ⟨h2_lo, h2_hi⟩ := christmasTreeCirclePoint_angle_bounds m j₂
  have hang : Real.pi * ((j₁.val : ℝ) + 1) / ((m : ℝ) + 1) =
      Real.pi * ((j₂.val : ℝ) + 1) / ((m : ℝ) + 1) :=
    Real.strictAntiOn_cos.injOn ⟨h1_lo.le, h1_hi.le⟩ ⟨h2_lo.le, h2_hi.le⟩ hc
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := by
    have hmul := congrArg (· * ((m : ℝ) + 1)) hang
    field_simp [hm, hpi] at hmul
    linarith
  exact Fin.ext (Nat.cast_injective hval)

private lemma christmasTreeAxisPoint_injective : Function.Injective christmasTreeAxisPoint := by
  intro k₁ k₂ h
  have hz : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  exact Nat.cast_injective (add_right_cancel hz)

private lemma christmasTreeCirclePoint_ne_axisPoint (m : ℕ) (j : Fin m) (k : ℕ) :
    christmasTreeCirclePoint m j ≠ christmasTreeAxisPoint k := by
  intro h
  have hz : (0 : ℝ) = (k : ℝ) + 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]

private lemma card_christmasTreePoints (m : ℕ) : (christmasTreePoints m).card = 2 * m + 1 := by
  classical
  rw [christmasTreePoints, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (christmasTreeCirclePoint_injective m),
    Finset.card_image_of_injective _ fun a b hab ↦
      Fin.ext (christmasTreeAxisPoint_injective hab),
    Finset.card_fin, Finset.card_fin]
  · omega
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j, -, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨k, -, hk⟩
    exact christmasTreeCirclePoint_ne_axisPoint m j k.val hk.symm

private noncomputable def christmasTreePlaneIsometry (m : ℕ) (j : Fin m) :
    EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let θ : ℝ := Real.pi * ((j.val : ℝ) + 1) / ((m : ℝ) + 1)
  LinearIsometry.toAffineIsometry
    { toFun := fun x ↦ !₂[x 0 * Real.cos θ, x 0 * Real.sin θ, x 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_two]
        have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        change (x 0 * Real.cos θ) ^ 2 + (x 0 * Real.sin θ) ^ 2 + (x 1) ^ 2 =
          (x 0) ^ 2 + (x 1) ^ 2
        calc
          (x 0 * Real.cos θ) ^ 2 + (x 0 * Real.sin θ) ^ 2 + (x 1) ^ 2
              = (x 0) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (x 1) ^ 2 := by ring
          _ = (x 0) ^ 2 + (x 1) ^ 2 := by rw [hcs, mul_one] }

private noncomputable def christmasTreePlanarTriangle (k : ℕ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![!₂[1, 0], !₂[0, (k : ℝ) + 2], !₂[0, (k : ℝ) + 1]]⟩

private lemma isStrictlyPosConvex_christmasTreePlanarTriangle (k : ℕ) :
    (christmasTreePlanarTriangle k).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨le_rfl, fun i r hri hrr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, stdPlaneOrientation_areaForm_apply]
  fin_cases i <;> fin_cases r <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd] at hri hrr ⊢
  all_goals try exact (hri rfl).elim
  all_goals try exact (hrr rfl).elim
  all_goals
    simp only [christmasTreePlanarTriangle, vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linarith

private lemma isConvexPlanarPolygon_christmasTreeTriangle (m : ℕ) (j : Fin m) (k : Fin m) :
    IsConvexPlanarPolygon (christmasTreeTriangle m j k) := by
  refine ⟨christmasTreePlaneIsometry m j, christmasTreePlanarTriangle k.val,
    Polygon.ext fun i ↦ ?_, isStrictlyPosConvex_christmasTreePlanarTriangle k.val⟩
  fin_cases i <;>
    · ext c
      fin_cases c <;>
        simp [christmasTreeTriangle, christmasTreePlaneIsometry, christmasTreePlanarTriangle,
          christmasTreeCirclePoint, christmasTreeAxisPoint, Nat.cast_add, add_assoc,
          one_add_one_eq_two]

private lemma christmasTreeTriangle_injective (m : ℕ) :
    Function.Injective (fun p : Fin m × Fin m ↦ christmasTreeTriangle m p.1 p.2) := by
  rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
  have hv0 : christmasTreeCirclePoint m j₁ = christmasTreeCirclePoint m j₂ :=
    congrArg (fun P : Polygon _ 3 ↦ P 0) h
  have hv2 : christmasTreeAxisPoint k₁.val = christmasTreeAxisPoint k₂.val :=
    congrArg (fun P : Polygon _ 3 ↦ P 2) h
  exact Prod.ext (christmasTreeCirclePoint_injective m hv0)
    (Fin.ext (christmasTreeAxisPoint_injective hv2))

private lemma christmasTreeTriangle_vertexSet_subset (m : ℕ) (j : Fin m) (k : Fin m) :
    (christmasTreeTriangle m j k).vertexSet ⊆
      (christmasTreePoints m : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  rintro _ ⟨i, rfl⟩
  rw [Finset.mem_coe, christmasTreePoints, Finset.mem_union]
  fin_cases i
  · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · exact Or.inr (Finset.mem_image.mpr ⟨⟨k.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩)

private lemma mem_christmasTreeTriangle_hull_coords {m : ℕ} {j k : Fin m}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ (christmasTreeTriangle m j k).hull ℝ) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      p = x • christmasTreeCirclePoint m j + !₂[0, 0, p 2] ∧
      (1 - x) * ((k.val : ℝ) + 1) ≤ p 2 ∧
      p 2 ≤ (1 - x) * ((k.val : ℝ) + 2) := by
  classical
  rw [Polygon.hull_def, Polygon.vertexSet_def, convexHull_range_eq_exists_affineCombination] at hp
  rcases hp with ⟨s, w, hw_nn, hw_sum, rfl⟩
  let a : ℝ := if (0 : Fin 3) ∈ s then w 0 else 0
  let b : ℝ := if (1 : Fin 3) ∈ s then w 1 else 0
  let c : ℝ := if (2 : Fin 3) ∈ s then w 2 else 0
  have ha : 0 ≤ a := by dsimp [a]; split_ifs with h <;> [exact hw_nn 0 h; exact le_rfl]
  have hb : 0 ≤ b := by dsimp [b]; split_ifs with h <;> [exact hw_nn 1 h; exact le_rfl]
  have hc : 0 ≤ c := by dsimp [c]; split_ifs with h <;> [exact hw_nn 2 h; exact le_rfl]
  have habc : a + b + c = 1 := by
    have hsum3 : ∑ i : Fin 3, (if i ∈ s then w i else 0) = 1 := by
      rw [← Finset.sum_filter, Finset.filter_univ_mem, hw_sum]
    rw [Fin.sum_univ_three] at hsum3
    dsimp [a, b, c]
    linarith
  have hsum_univ : ∑ i ∈ s, w i • (christmasTreeTriangle m j k).vertices i =
      ∑ i : Fin 3, (if i ∈ s then w i • (christmasTreeTriangle m j k).vertices i else 0) := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  have hpt : s.affineCombination ℝ (christmasTreeTriangle m j k) w =
      a • christmasTreeCirclePoint m j +
        b • christmasTreeAxisPoint (k.val + 1) +
        c • christmasTreeAxisPoint k.val := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, hsum_univ, Fin.sum_univ_three]
    dsimp [a, b, c]
    simp [christmasTreeTriangle, add_assoc]
  have hz : (s.affineCombination ℝ (christmasTreeTriangle m j k) w) 2 =
      b * ((k.val : ℝ) + 2) + c * ((k.val : ℝ) + 1) := by
    rw [hpt]
    simp only [PiLp.add_apply, PiLp.smul_apply, christmasTreeCirclePoint, christmasTreeAxisPoint,
      Matrix.cons_val, smul_eq_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨a, ha, by linarith, ?_, ?_, ?_⟩
  · ext r
    rw [hpt]
    fin_cases r <;>
      simp [christmasTreeCirclePoint, christmasTreeAxisPoint]
  · rw [hz]; nlinarith [show b + c = 1 - a by linarith]
  · rw [hz]; nlinarith [show b + c = 1 - a by linarith]

private lemma christmasTreeCirclePoint_hor_linIndep {m : ℕ} {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (heq : x₁ • christmasTreeCirclePoint m j₁ = x₂ • christmasTreeCirclePoint m j₂) :
    x₁ = 0 ∧ x₂ = 0 := by
  have hy : x₁ * Real.sin (Real.pi * ((j₁.val : ℝ) + 1) / ((m : ℝ) + 1)) =
      x₂ * Real.sin (Real.pi * ((j₂.val : ℝ) + 1) / ((m : ℝ) + 1)) := by
    simpa [christmasTreeCirclePoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
  obtain ⟨h1_lo, h1_hi⟩ := christmasTreeCirclePoint_angle_bounds m j₁
  obtain ⟨h2_lo, h2_hi⟩ := christmasTreeCirclePoint_angle_bounds m j₂
  have hs1 : 0 < Real.sin (Real.pi * ((j₁.val : ℝ) + 1) / ((m : ℝ) + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi h1_lo h1_hi
  have hs2 : 0 < Real.sin (Real.pi * ((j₂.val : ℝ) + 1) / ((m : ℝ) + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi h2_lo h2_hi
  by_cases hx1_zero : x₁ = 0
  · subst hx1_zero
    rw [zero_mul] at hy
    exact ⟨rfl, (mul_eq_zero.mp hy.symm).resolve_right hs2.ne'⟩
  · exfalso
    have hx1_pos : 0 < x₁ := lt_of_le_of_ne hx₁ (Ne.symm hx1_zero)
    have hx2_pos : 0 < x₂ := by nlinarith
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hx₁, Real.norm_of_nonneg hx₂] at hnorm
    have hn1 : ‖christmasTreeCirclePoint m j₁‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [christmasTreeCirclePoint, Real.cos_sq_add_sin_sq]
    have hn2 : ‖christmasTreeCirclePoint m j₂‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [christmasTreeCirclePoint, Real.cos_sq_add_sin_sq]
    rw [hn1, hn2, mul_one, mul_one] at hnorm
    subst hnorm
    have hv_eq : christmasTreeCirclePoint m j₁ = christmasTreeCirclePoint m j₂ := by
      calc
        christmasTreeCirclePoint m j₁
            = (x₁⁻¹ * x₁) • christmasTreeCirclePoint m j₁ := by
              rw [inv_mul_cancel₀ hx1_pos.ne', one_smul]
        _ = x₁⁻¹ • (x₁ • christmasTreeCirclePoint m j₁) := mul_smul _ _ _
        _ = x₁⁻¹ • (x₁ • christmasTreeCirclePoint m j₂) := congrArg (x₁⁻¹ • ·) heq
        _ = (x₁⁻¹ * x₁) • christmasTreeCirclePoint m j₂ := (mul_smul _ _ _).symm
        _ = christmasTreeCirclePoint m j₂ := by rw [inv_mul_cancel₀ hx1_pos.ne', one_smul]
    exact hj (christmasTreeCirclePoint_injective m hv_eq)

private lemma christmasTreeTriangle_intersectsInAtMostEdge {m : ℕ} {j₁ k₁ j₂ k₂ : Fin m}
    (hne : (j₁, k₁) ≠ (j₂, k₂)) :
    IntersectsInAtMostEdge (christmasTreeTriangle m j₁ k₁) (christmasTreeTriangle m j₂ k₂) := by
  by_cases hj : j₁ = j₂
  · subst hj
    have hk : k₁ ≠ k₂ := fun hk ↦ hne (congrArg (Prod.mk j₁) hk)
    by_cases hstep12 : k₂.val = k₁.val + 1
    · have hedge02 : (christmasTreeTriangle m j₁ k₁).edgeSet ℝ 0 =
          (christmasTreeTriangle m j₁ k₂).edgeSet ℝ 2 := by
        simp only [Polygon.edgeSet, affineSegment_eq_segment, christmasTreeTriangle,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, finRotate_apply,
          Fin.reduceAdd, hstep12]
        exact segment_symm ℝ _ _
      refine Or.inr ⟨0, 2, hedge02, Subset.antisymm ?_ ?_⟩
      · intro p ⟨hp1, hp2⟩
        obtain ⟨x₁, hx1_0, hx1_1, hp_eq1, hz1_lo, hz1_hi⟩ :=
          mem_christmasTreeTriangle_hull_coords hp1
        obtain ⟨x₂, _, _, hp_eq2, hz2_lo, _⟩ :=
          mem_christmasTreeTriangle_hull_coords hp2
        have hx_eq : x₁ = x₂ := by
          have hy1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (hp_eq1.symm.trans hp_eq2)
          simp only [PiLp.add_apply, PiLp.smul_apply, christmasTreeCirclePoint,
            Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, add_zero] at hy1
          obtain ⟨hlo, hhi⟩ := christmasTreeCirclePoint_angle_bounds m j₁
          exact mul_right_cancel₀ (Real.sin_pos_of_pos_of_lt_pi hlo hhi).ne' hy1
        subst hx_eq
        have hk2_cast : (k₂.val : ℝ) + 1 = (k₁.val : ℝ) + 2 := by
          rw [hstep12]; push_cast; ring
        have hz_eq : p 2 = (1 - x₁) * ((k₁.val : ℝ) + 2) := by
          linarith [show (1 - x₁) * ((k₁.val : ℝ) + 2) ≤ p 2 by rwa [← hk2_cast]]
        rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image_lineMap]
        refine ⟨1 - x₁, ⟨by linarith, by linarith⟩, ?_⟩
        ext r
        rw [hp_eq1, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        fin_cases r
        · simp [christmasTreeTriangle, christmasTreeCirclePoint, christmasTreeAxisPoint]; ring
        · simp [christmasTreeTriangle, christmasTreeCirclePoint, christmasTreeAxisPoint]; ring
        · simp only [christmasTreeTriangle, christmasTreeCirclePoint, christmasTreeAxisPoint,
            Fin.isValue, finRotate_apply, zero_add, Fin.reduceFinMk, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Nat.cast_add, Nat.cast_one, mul_zero, zero_add]
          rw [hz_eq]
          ring
      · rw [hedge02]
        exact subset_inter
          (hedge02 ▸ (christmasTreeTriangle m j₁ k₁).edgeSet_subset_hull ℝ 0)
          ((christmasTreeTriangle m j₁ k₂).edgeSet_subset_hull ℝ 2)
    · by_cases hstep21 : k₁.val = k₂.val + 1
      · have hedge20 : (christmasTreeTriangle m j₁ k₁).edgeSet ℝ 2 =
            (christmasTreeTriangle m j₁ k₂).edgeSet ℝ 0 := by
          simp only [Polygon.edgeSet, affineSegment_eq_segment, christmasTreeTriangle,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, finRotate_apply,
            Fin.reduceAdd, hstep21]
          exact segment_symm ℝ _ _
        refine Or.inr ⟨2, 0, hedge20, Subset.antisymm ?_ ?_⟩
        · intro p ⟨hp1, hp2⟩
          obtain ⟨x₁, hx1_0, hx1_1, hp_eq1, hz1_lo, _⟩ :=
            mem_christmasTreeTriangle_hull_coords hp1
          obtain ⟨x₂, _, _, hp_eq2, _, hz2_hi⟩ :=
            mem_christmasTreeTriangle_hull_coords hp2
          have hx_eq : x₁ = x₂ := by
            have hy1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
              (hp_eq1.symm.trans hp_eq2)
            simp only [PiLp.add_apply, PiLp.smul_apply, christmasTreeCirclePoint,
              Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, add_zero] at hy1
            obtain ⟨hlo, hhi⟩ := christmasTreeCirclePoint_angle_bounds m j₁
            exact mul_right_cancel₀ (Real.sin_pos_of_pos_of_lt_pi hlo hhi).ne' hy1
          subst hx_eq
          have hk1_cast : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 2 := by
            rw [hstep21]; push_cast; ring
          have hz_eq : p 2 = (1 - x₁) * ((k₁.val : ℝ) + 1) := by
            linarith [show p 2 ≤ (1 - x₁) * ((k₁.val : ℝ) + 1) by rwa [hk1_cast]]
          rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image_lineMap]
          refine ⟨x₁, ⟨hx1_0, hx1_1⟩, ?_⟩
          ext r
          rw [hp_eq1, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
          fin_cases r
          · simp [christmasTreeTriangle, christmasTreeCirclePoint, christmasTreeAxisPoint]
          · simp [christmasTreeTriangle, christmasTreeCirclePoint, christmasTreeAxisPoint]
          · simp only [christmasTreeTriangle, christmasTreeCirclePoint, christmasTreeAxisPoint,
              Fin.isValue, finRotate_apply, Fin.reduceAdd, Fin.reduceFinMk, PiLp.add_apply,
              PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
              Matrix.cons_val, Nat.cast_add, Nat.cast_one, mul_zero, zero_add]
            rw [hz_eq]
            ring
        · rw [hedge20]
          exact subset_inter
            (hedge20 ▸ (christmasTreeTriangle m j₁ k₁).edgeSet_subset_hull ℝ 2)
            ((christmasTreeTriangle m j₁ k₂).edgeSet_subset_hull ℝ 0)
      · refine Or.inl (Or.inr ⟨christmasTreeCirclePoint m j₁,
          ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, Subset.antisymm ?_ ?_⟩)
        · intro p ⟨hp1, hp2⟩
          obtain ⟨x₁, hx1_0, hx1_1, hp_eq1, hz1_lo, hz1_hi⟩ :=
            mem_christmasTreeTriangle_hull_coords hp1
          obtain ⟨x₂, _, _, hp_eq2, hz2_lo, hz2_hi⟩ :=
            mem_christmasTreeTriangle_hull_coords hp2
          have hx_eq : x₁ = x₂ := by
            have hy1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
              (hp_eq1.symm.trans hp_eq2)
            simp only [PiLp.add_apply, PiLp.smul_apply, christmasTreeCirclePoint,
              Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, add_zero] at hy1
            obtain ⟨hlo, hhi⟩ := christmasTreeCirclePoint_angle_bounds m j₁
            exact mul_right_cancel₀ (Real.sin_pos_of_pos_of_lt_pi hlo hhi).ne' hy1
          subst hx_eq
          have hx1_eq : x₁ = 1 := by
            by_contra hne1
            have h1x : 0 < 1 - x₁ := sub_pos.mpr (lt_of_le_of_ne hx1_1 hne1)
            have hk_val : k₁.val ≠ k₂.val := fun hval ↦ hk (Fin.ext hval)
            have hgap : (k₁.val : ℝ) + 2 < (k₂.val : ℝ) + 1 ∨
                (k₂.val : ℝ) + 2 < (k₁.val : ℝ) + 1 := by
              have : k₁.val + 2 < k₂.val + 1 ∨ k₂.val + 2 < k₁.val + 1 := by omega
              rcases this with h1 | h2
              · left; exact_mod_cast h1
              · right; exact_mod_cast h2
            rcases hgap with h1 | h2
            · have hchain : (1 - x₁) * ((k₁.val : ℝ) + 2) < (1 - x₁) * ((k₂.val : ℝ) + 1) :=
                mul_lt_mul_of_pos_left h1 h1x
              linarith
            · have hchain : (1 - x₁) * ((k₂.val : ℝ) + 2) < (1 - x₁) * ((k₁.val : ℝ) + 1) :=
                mul_lt_mul_of_pos_left h2 h1x
              linarith
          subst hx1_eq
          rw [mem_singleton_iff, hp_eq1]
          ext r
          fin_cases r <;> simp [christmasTreeCirclePoint]
          linarith
        · exact singleton_subset_iff.mpr
            ⟨(christmasTreeTriangle m j₁ k₁).apply_mem_hull ℝ 0,
              (christmasTreeTriangle m j₁ k₂).apply_mem_hull ℝ 0⟩
  · have hcommon : ∀ p ∈ (christmasTreeTriangle m j₁ k₁).hull ℝ ∩
        (christmasTreeTriangle m j₂ k₂).hull ℝ,
        p = !₂[0, 0, p 2] ∧
          (k₁.val : ℝ) + 1 ≤ p 2 ∧ p 2 ≤ (k₁.val : ℝ) + 2 ∧
          (k₂.val : ℝ) + 1 ≤ p 2 ∧ p 2 ≤ (k₂.val : ℝ) + 2 := by
      intro p ⟨hp1, hp2⟩
      obtain ⟨x₁, hx1_0, _, hp_eq1, hz1_lo, hz1_hi⟩ := mem_christmasTreeTriangle_hull_coords hp1
      obtain ⟨x₂, hx2_0, _, hp_eq2, hz2_lo, hz2_hi⟩ := mem_christmasTreeTriangle_hull_coords hp2
      have hhor : x₁ • christmasTreeCirclePoint m j₁ = x₂ • christmasTreeCirclePoint m j₂ := by
        ext r
        have hr := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v r) (hp_eq1.symm.trans hp_eq2)
        fin_cases r <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.add_apply,
            PiLp.smul_apply, christmasTreeCirclePoint, Matrix.cons_val, smul_eq_mul, add_zero]
            at hr ⊢ <;>
          linarith
      obtain ⟨hx1_z, hx2_z⟩ := christmasTreeCirclePoint_hor_linIndep hj hx1_0 hx2_0 hhor
      subst hx1_z; subst hx2_z
      refine ⟨by rw [hp_eq1]; simp, ?_, ?_, ?_, ?_⟩ <;> linarith
    by_cases hk : k₁ = k₂
    · subst hk
      have hedge11 : (christmasTreeTriangle m j₁ k₁).edgeSet ℝ 1 =
          (christmasTreeTriangle m j₂ k₁).edgeSet ℝ 1 := by
        simp [Polygon.edgeSet, christmasTreeTriangle]
      refine Or.inr ⟨1, 1, hedge11, Subset.antisymm ?_ ?_⟩
      · intro p hp
        obtain ⟨hp_eq, hz1_lo, hz1_hi, _, _⟩ := hcommon p hp
        rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image_lineMap]
        refine ⟨(k₁.val : ℝ) + 2 - p 2, ⟨by linarith, by linarith⟩, ?_⟩
        ext r
        rw [hp_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        fin_cases r
        · simp [christmasTreeTriangle, christmasTreeAxisPoint]
        · simp [christmasTreeTriangle, christmasTreeAxisPoint]
        · simp [christmasTreeTriangle, christmasTreeAxisPoint, Nat.cast_add]; ring
      · rw [hedge11]
        exact subset_inter
          (hedge11 ▸ (christmasTreeTriangle m j₁ k₁).edgeSet_subset_hull ℝ 1)
          ((christmasTreeTriangle m j₂ k₁).edgeSet_subset_hull ℝ 1)
    · by_cases hstep12 : k₂.val = k₁.val + 1
      · refine Or.inl (Or.inr ⟨christmasTreeAxisPoint (k₁.val + 1),
          ⟨⟨1, rfl⟩, ⟨2, by simp [christmasTreeTriangle, hstep12]⟩⟩, Subset.antisymm ?_ ?_⟩)
        · intro p hp
          obtain ⟨hp_eq, _, hz1_hi, hz2_lo, _⟩ := hcommon p hp
          have hk2_cast : (k₂.val : ℝ) + 1 = (k₁.val : ℝ) + 2 := by
            rw [hstep12]; push_cast; ring
          have hz_eq : p 2 = (k₁.val : ℝ) + 2 := by linarith
          rw [mem_singleton_iff, hp_eq, hz_eq]
          ext r; fin_cases r <;> simp [christmasTreeAxisPoint]; ring
        · exact singleton_subset_iff.mpr
            ⟨(christmasTreeTriangle m j₁ k₁).apply_mem_hull ℝ 1,
              by simpa [christmasTreeTriangle, hstep12] using
                (christmasTreeTriangle m j₂ k₂).apply_mem_hull ℝ 2⟩
      · by_cases hstep21 : k₁.val = k₂.val + 1
        · refine Or.inl (Or.inr ⟨christmasTreeAxisPoint (k₂.val + 1),
            ⟨⟨2, by simp [christmasTreeTriangle, hstep21]⟩, ⟨1, rfl⟩⟩, Subset.antisymm ?_ ?_⟩)
          · intro p hp
            obtain ⟨hp_eq, hz1_lo, _, _, hz2_hi⟩ := hcommon p hp
            have hk1_cast : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 2 := by
              rw [hstep21]; push_cast; ring
            have hz_eq : p 2 = (k₂.val : ℝ) + 2 := by linarith
            rw [mem_singleton_iff, hp_eq, hz_eq]
            ext r; fin_cases r <;> simp [christmasTreeAxisPoint]; ring
          · exact singleton_subset_iff.mpr
              ⟨by simpa [christmasTreeTriangle, hstep21] using
                (christmasTreeTriangle m j₁ k₁).apply_mem_hull ℝ 2,
                (christmasTreeTriangle m j₂ k₂).apply_mem_hull ℝ 1⟩
        · refine Or.inl (Or.inl (eq_empty_of_forall_notMem fun p hp ↦ ?_))
          obtain ⟨_, hz1_lo, hz1_hi, hz2_lo, hz2_hi⟩ := hcommon p hp
          have hk_val : k₁.val ≠ k₂.val := fun hval ↦ hk (Fin.ext hval)
          have hgap : (k₁.val : ℝ) + 2 < (k₂.val : ℝ) + 1 ∨
              (k₂.val : ℝ) + 2 < (k₁.val : ℝ) + 1 := by
            have hnat : k₁.val + 2 < k₂.val + 1 ∨ k₂.val + 2 < k₁.val + 1 := by omega
            rcases hnat with h1 | h2
            · left; exact_mod_cast h1
            · right; exact_mod_cast h2
          rcases hgap with h1 | h2
          · linarith
          · linarith

/-- **Christmas tree lower bound**: `m² ≤ f₂(2m + 1, 3)` for every `m : ℕ`. -/
theorem sq_le_f₂_two_mul_add_one (m : ℕ) : m ^ 2 ≤ f₂ (2 * m + 1) 3 := by
  classical
  let F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 3) :=
    (Finset.univ ×ˢ Finset.univ).image (fun p : Fin m × Fin m ↦ christmasTreeTriangle m p.1 p.2)
  refine le_f₂_of_exists ⟨christmasTreePoints m, F, card_christmasTreePoints m, ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨⟨j, k⟩, -, rfl⟩
    exact ⟨isConvexPlanarPolygon_christmasTreeTriangle m j k,
      christmasTreeTriangle_vertexSet_subset m j k⟩
  · intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_image.mp hT₁ with ⟨p₁, -, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨p₂, -, rfl⟩
    exact christmasTreeTriangle_intersectsInAtMostEdge
      (fun hp ↦ hne (congrArg (fun q : Fin m × Fin m ↦ christmasTreeTriangle m q.1 q.2) hp))
  · rw [Finset.card_image_of_injective _ (christmasTreeTriangle_injective m),
      Finset.card_product, Finset.card_fin, sq]

/-- Quadratic lower bound `((n - 1) / 2)² ≤ f₂(n, 3)` for every `n ≥ 3`. -/
theorem div_two_sq_le_f₂ {n : ℕ} (hn : 3 ≤ n) : ((n - 1) / 2) ^ 2 ≤ f₂ n 3 :=
  (sq_le_f₂_two_mul_add_one ((n - 1) / 2)).trans (f₂_mono_left (by omega) 3)

/-! ### Section 3: Translated Prism Lower Bound for `f₃(n, 4)` and `f₃(n, 3)` -/

/-- The `j`-th base vertex `(j, j², 0)` on the parabola in the `xy`-plane. -/
noncomputable def prismBasePoint (j : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(j : ℝ), (j : ℝ) ^ 2, 0]

/-- The `j`-th vertically translated vertex `(j, j², 1)` in the prism construction. -/
noncomputable def prismTopPoint (j : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(j : ℝ), (j : ℝ) ^ 2, 1]

/-- The `2m` points of the translated prism arrangement in `3`-space. -/
noncomputable def prismPoints (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact (Finset.univ.image (fun j : Fin m ↦ prismBasePoint j.val)) ∪
    (Finset.univ.image (fun j : Fin m ↦ prismTopPoint j.val))

/-- The planar rectangle spanned by `prismBasePoint i`, `prismBasePoint j`, `prismTopPoint j`,
and `prismTopPoint i` for `i < j`. -/
noncomputable def prismQuad (i j : ℕ) : Polygon (EuclideanSpace ℝ (Fin 3)) 4 :=
  ⟨![prismBasePoint i, prismBasePoint j, prismTopPoint j, prismTopPoint i]⟩

private lemma prismBasePoint_injective : Function.Injective prismBasePoint := by
  intro i j h
  have hx : (i : ℝ) = (j : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  exact Nat.cast_injective hx

private lemma prismTopPoint_injective : Function.Injective prismTopPoint := by
  intro i j h
  have hx : (i : ℝ) = (j : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  exact Nat.cast_injective hx

private lemma prismBasePoint_ne_topPoint (i j : ℕ) : prismBasePoint i ≠ prismTopPoint j := by
  intro h
  have hz : (0 : ℝ) = 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  norm_num at hz

private lemma card_prismPoints (m : ℕ) : (prismPoints m).card = 2 * m := by
  classical
  rw [prismPoints, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (prismBasePoint_injective hab)),
    Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (prismTopPoint_injective hab)),
    Finset.card_fin]
  · omega
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨b, -, hb⟩
    exact prismBasePoint_ne_topPoint a.val b.val hb.symm

private noncomputable def prismPlaneIsometry (i j : ℕ) (hij : i < j) :
    EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let dx : ℝ := (j : ℝ) - (i : ℝ)
  let dy : ℝ := (j : ℝ) ^ 2 - (i : ℝ) ^ 2
  let L : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hdx_pos : 0 < dx := sub_pos.mpr (Nat.cast_lt.mpr hij)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hL_sq : L ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
  let lin : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ !₂[v 0 * (dx / L), v 0 * (dy / L), v 1]
      map_add' := fun v w ↦ by ext r; fin_cases r <;> simp <;> ring
      map_smul' := fun c v ↦ by ext r; fin_cases r <;> simp <;> ring
      norm_map' := fun v ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_two]
        change (v 0 * (dx / L)) ^ 2 + (v 0 * (dy / L)) ^ 2 + (v 1) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2
        have hunit : (dx / L) ^ 2 + (dy / L) ^ 2 = 1 := by
          rw [div_pow, div_pow, ← add_div, ← hL_sq, div_self (pow_ne_zero 2 hL_pos.ne')]
        calc
          (v 0 * (dx / L)) ^ 2 + (v 0 * (dy / L)) ^ 2 + (v 1) ^ 2
              = (v 0) ^ 2 * ((dx / L) ^ 2 + (dy / L) ^ 2) + (v 1) ^ 2 := by ring
          _ = (v 0) ^ 2 + (v 1) ^ 2 := by rw [hunit, mul_one] }
  { lin.toAffineIsometry with
    toFun := fun v ↦ lin v +ᵥ prismBasePoint i
    map_vadd' := fun p v ↦ by
      simp [vadd_eq_add, add_assoc] }

private noncomputable def prismPlanarRect (L : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[L, 0], !₂[L, 1], !₂[0, 1]]⟩

private lemma isStrictlyPosConvex_prismPlanarRect {L : ℝ} (hL : 0 < L) :
    (prismPlanarRect L).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun m r hrm hrr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, stdPlaneOrientation_areaForm_apply]
  fin_cases m <;> fin_cases r <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd] at hrm hrr ⊢
  all_goals try exact (hrm rfl).elim
  all_goals try exact (hrr rfl).elim
  all_goals
    simp only [prismPlanarRect, vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith

private lemma prismQuad_eq_map (i j : ℕ) (hij : i < j) :
    prismQuad i j = (prismPlanarRect
      (Real.sqrt (((j : ℝ) - (i : ℝ)) ^ 2 + ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) ^ 2))).map
      (prismPlaneIsometry i j hij).toAffineMap := by
  let dx : ℝ := (j : ℝ) - (i : ℝ)
  let dy : ℝ := (j : ℝ) ^ 2 - (i : ℝ) ^ 2
  let L : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hdx_pos : 0 < dx := sub_pos.mpr (Nat.cast_lt.mpr hij)
  have hL_ne : Real.sqrt (((j : ℝ) - (i : ℝ)) ^ 2 + ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  refine Polygon.ext fun r ↦ ?_
  fin_cases r <;>
    · ext c
      fin_cases c <;>
        · simp only [prismQuad, prismPlaneIsometry, prismPlanarRect, prismBasePoint,
            prismTopPoint, Polygon.map_apply, AffineMap.coe_mk, LinearIsometry.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, vadd_eq_add, PiLp.add_apply]
          dsimp [dx, dy, L]
          field_simp [hL_ne]
          ring

private lemma isConvexPlanarPolygon_prismQuad {i j : ℕ} (hij : i < j) :
    IsConvexPlanarPolygon (prismQuad i j) := by
  let dx : ℝ := (j : ℝ) - (i : ℝ)
  let dy : ℝ := (j : ℝ) ^ 2 - (i : ℝ) ^ 2
  let L : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hdx_pos : 0 < dx := sub_pos.mpr (Nat.cast_lt.mpr hij)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  exact ⟨prismPlaneIsometry i j hij, prismPlanarRect L, prismQuad_eq_map i j hij,
    isStrictlyPosConvex_prismPlanarRect hL_pos⟩

private lemma prismQuad_injective :
    Function.Injective (fun p : ℕ × ℕ ↦ prismQuad p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hv0 : prismBasePoint i₁ = prismBasePoint i₂ := congrArg (fun P : Polygon _ 4 ↦ P 0) h
  have hv1 : prismBasePoint j₁ = prismBasePoint j₂ := congrArg (fun P : Polygon _ 4 ↦ P 1) h
  exact Prod.ext (prismBasePoint_injective hv0) (prismBasePoint_injective hv1)

private lemma prismQuad_vertexSet_subset {m : ℕ} {i j : Fin m} :
    (prismQuad i.val j.val).vertexSet ⊆
      (prismPoints m : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  rintro _ ⟨r, rfl⟩
  rw [Finset.mem_coe, prismPoints, Finset.mem_union]
  fin_cases r
  · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private lemma prismQuad_hull_parabola_coords {i j : ℕ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ (prismQuad i j).hull ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      p 0 = (1 - t) * (i : ℝ) + t * (j : ℝ) ∧
      p 1 = (1 - t) * (i : ℝ) ^ 2 + t * (j : ℝ) ^ 2 := by
  classical
  rw [Polygon.hull_def, Polygon.vertexSet_def, convexHull_range_eq_exists_affineCombination] at hp
  rcases hp with ⟨s, w, hw_nn, hw_sum, rfl⟩
  let a : ℝ := if (0 : Fin 4) ∈ s then w 0 else 0
  let b : ℝ := if (1 : Fin 4) ∈ s then w 1 else 0
  let c : ℝ := if (2 : Fin 4) ∈ s then w 2 else 0
  let d : ℝ := if (3 : Fin 4) ∈ s then w 3 else 0
  have ha : 0 ≤ a := by dsimp [a]; split_ifs with h <;> [exact hw_nn 0 h; exact le_rfl]
  have hb : 0 ≤ b := by dsimp [b]; split_ifs with h <;> [exact hw_nn 1 h; exact le_rfl]
  have hc : 0 ≤ c := by dsimp [c]; split_ifs with h <;> [exact hw_nn 2 h; exact le_rfl]
  have hd : 0 ≤ d := by dsimp [d]; split_ifs with h <;> [exact hw_nn 3 h; exact le_rfl]
  have habcd : a + b + c + d = 1 := by
    have hsum4 : ∑ r : Fin 4, (if r ∈ s then w r else 0) = 1 := by
      rw [← Finset.sum_filter, Finset.filter_univ_mem, hw_sum]
    rw [Fin.sum_univ_four] at hsum4
    dsimp [a, b, c, d]
    linarith
  have hsum_univ : ∑ r ∈ s, w r • (prismQuad i j).vertices r =
      ∑ r : Fin 4, (if r ∈ s then w r • (prismQuad i j).vertices r else 0) := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  have hpt : s.affineCombination ℝ (prismQuad i j) w =
      a • prismBasePoint i + b • prismBasePoint j + c • prismTopPoint j + d • prismTopPoint i := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, hsum_univ, Fin.sum_univ_four]
    dsimp [a, b, c, d]
    simp [prismQuad, add_assoc]
  have had : a + d = 1 - (b + c) := by linarith
  refine ⟨b + c, by linarith, by linarith, ?_, ?_⟩
  · rw [hpt]
    simp only [PiLp.add_apply, PiLp.smul_apply, prismBasePoint, prismTopPoint,
      Matrix.cons_val_zero, smul_eq_mul]
    calc
      a * (i : ℝ) + b * (j : ℝ) + c * (j : ℝ) + d * (i : ℝ)
          = (a + d) * (i : ℝ) + (b + c) * (j : ℝ) := by ring
      _ = (1 - (b + c)) * (i : ℝ) + (b + c) * (j : ℝ) := by rw [had]
  · rw [hpt]
    simp only [PiLp.add_apply, PiLp.smul_apply, prismBasePoint, prismTopPoint,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    calc
      a * (i : ℝ) ^ 2 + b * (j : ℝ) ^ 2 + c * (j : ℝ) ^ 2 + d * (i : ℝ) ^ 2
          = (a + d) * (i : ℝ) ^ 2 + (b + c) * (j : ℝ) ^ 2 := by ring
      _ = (1 - (b + c)) * (i : ℝ) ^ 2 + (b + c) * (j : ℝ) ^ 2 := by rw [had]

private lemma prismQuad_intrinsicInterior_parabola_coords {i j : ℕ} (hij : i < j)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ intrinsicInterior ℝ ((prismQuad i j).hull ℝ)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      p 0 = (1 - t) * (i : ℝ) + t * (j : ℝ) ∧
      p 1 = (1 - t) * (i : ℝ) ^ 2 + t * (j : ℝ) ^ 2 := by
  let dx : ℝ := (j : ℝ) - (i : ℝ)
  let dy : ℝ := (j : ℝ) ^ 2 - (i : ℝ) ^ 2
  let L : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hdx_pos : 0 < dx := sub_pos.mpr (Nat.cast_lt.mpr hij)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  rw [IsConvexPlanarPolygon.intrinsicInterior_hull_eq (prismQuad_eq_map i j hij)
    (isStrictlyPosConvex_prismPlanarRect hL_pos)] at hp
  rcases hp with ⟨q, hq_int, rfl⟩
  rw [(isStrictlyPosConvex_prismPlanarRect hL_pos).interior_hull_eq_iInter_openEdgeHalfPlane,
    mem_iInter] at hq_int
  have hq0 := Polygon.mem_openEdgeHalfPlane_iff.mp (hq_int 1)
  have hq2 := Polygon.mem_openEdgeHalfPlane_iff.mp (hq_int 3)
  rw [Polygon.edgeVec_def, stdPlaneOrientation_areaForm_apply] at hq0 hq2
  simp only [prismPlanarRect, Fin.isValue, finRotate_apply, Fin.reduceAdd, vsub_eq_sub,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
    zero_sub] at hq0 hq2
  have hq0_pos : 0 < q 0 := by linarith
  have hq0_lt : q 0 < L := by linarith
  refine ⟨q 0 / L, div_pos hq0_pos hL_pos, (div_lt_one hL_pos).mpr hq0_lt, ?_, ?_⟩
  · change q 0 * (dx / L) + (i : ℝ) = (1 - q 0 / L) * (i : ℝ) + (q 0 / L) * (j : ℝ)
    dsimp [dx]
    ring
  · change q 0 * (dy / L) + (i : ℝ) ^ 2 = (1 - q 0 / L) * (i : ℝ) ^ 2 + (q 0 / L) * (j : ℝ) ^ 2
    dsimp [dy]
    ring

private lemma parabola_chord_excess {a b t : ℝ} :
    ((1 - t) * a ^ 2 + t * b ^ 2) - ((1 - t) * a + t * b) ^ 2 =
      t * (1 - t) * (b - a) ^ 2 := by
  ring

private lemma prismQuad_not_intersectBadly {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ¬ IntersectBadly (prismQuad i₁ j₁) (prismQuad i₂ j₂) := by
  suffices h : ∀ (a₁ b₁ a₂ b₂ : ℕ), a₁ < b₁ → a₂ < b₂ → (a₁, b₁) ≠ (a₂, b₂) →
      ∀ x ∈ (prismQuad a₁ b₁).hull ℝ ∩ (prismQuad a₂ b₂).hull ℝ,
        ((prismQuad a₁ b₁).vertexSet ∩ (prismQuad a₂ b₂).vertexSet).Nonempty →
        x ∉ intrinsicInterior ℝ ((prismQuad a₁ b₁).hull ℝ) by
    rintro ⟨hv, x, hx_inter, hx1 | hx2⟩
    · exact h i₁ j₁ i₂ j₂ h₁ h₂ hne x hx_inter hv hx1
    · exact h i₂ j₂ i₁ j₁ h₂ h₁ (Ne.symm hne) x (inter_comm _ _ ▸ hx_inter)
        (inter_comm _ _ ▸ hv) hx2
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hne12 x ⟨hx1, hx2⟩ ⟨v, hv1, hv2⟩ hx1_int
  obtain ⟨t, ht0, ht1, hx0_1, hx1_1⟩ := prismQuad_intrinsicInterior_parabola_coords ha₁ hx1_int
  obtain ⟨s, hs0, hs1, hx0_2, hx1_2⟩ := prismQuad_hull_parabola_coords hx2
  have hda1 : (0 : ℝ) < (b₁ : ℝ) - (a₁ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr ha₁)
  have hda2 : (0 : ℝ) < (b₂ : ℝ) - (a₂ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr ha₂)
  have hexcess : t * (1 - t) * ((b₁ : ℝ) - (a₁ : ℝ)) ^ 2 =
      s * (1 - s) * ((b₂ : ℝ) - (a₂ : ℝ)) ^ 2 := by
    rw [← parabola_chord_excess, ← parabola_chord_excess, ← hx0_1, ← hx1_1, ← hx0_2, ← hx1_2]
  have hs_pos : 0 < s := by
    by_contra! hle
    have hs0_eq : s = 0 := le_antisymm hle hs0
    rw [hs0_eq] at hexcess
    nlinarith [mul_pos ht0 (sub_pos.mpr ht1), sq_pos_of_pos hda1]
  have hs_lt1 : s < 1 := by
    by_contra! hge
    have hs1_eq : s = 1 := le_antisymm hs1 hge
    rw [hs1_eq] at hexcess
    nlinarith [mul_pos ht0 (sub_pos.mpr ht1), sq_pos_of_pos hda1]
  have hv_x : v 0 ∈ ({(a₁ : ℝ), (b₁ : ℝ)} : Set ℝ) ∧ v 0 ∈ ({(a₂ : ℝ), (b₂ : ℝ)} : Set ℝ) := by
    rcases hv1 with ⟨r₁, rfl⟩
    rcases hv2 with ⟨r₂, hr₂⟩
    have hv0_eq := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hr₂
    refine ⟨?_, hv0_eq ▸ ?_⟩
    · fin_cases r₁ <;> simp [prismQuad, prismBasePoint, prismTopPoint]
    · fin_cases r₂ <;> simp [prismQuad, prismBasePoint, prismTopPoint]
  have hshare : a₁ = a₂ ∨ a₁ = b₂ ∨ b₁ = a₂ ∨ b₁ = b₂ := by
    rcases hv_x with ⟨hvx1, hvx2⟩
    rcases hvx1 with h1 | h1 <;> rcases hvx2 with h2 | h2
    · exact Or.inl (Nat.cast_injective (h1.symm.trans h2))
    · exact Or.inr (Or.inl (Nat.cast_injective (h1.symm.trans h2)))
    · exact Or.inr (Or.inr (Or.inl (Nat.cast_injective (h1.symm.trans h2))))
    · exact Or.inr (Or.inr (Or.inr (Nat.cast_injective (h1.symm.trans h2))))
  have hlin1 : x 1 - (a₁ : ℝ) ^ 2 = ((a₁ : ℝ) + (b₁ : ℝ)) * (x 0 - (a₁ : ℝ)) := by
    rw [hx0_1, hx1_1]; ring
  have hlin2 : x 1 - (a₂ : ℝ) ^ 2 = ((a₂ : ℝ) + (b₂ : ℝ)) * (x 0 - (a₂ : ℝ)) := by
    rw [hx0_2, hx1_2]; ring
  have hx0_ne_a1 : x 0 ≠ (a₁ : ℝ) := by rw [hx0_1]; nlinarith
  have hx0_ne_b1 : x 0 ≠ (b₁ : ℝ) := by rw [hx0_1]; nlinarith
  rcases hshare with h | h | h | h
  · subst h
    have hb_ne : (b₁ : ℝ) ≠ (b₂ : ℝ) := fun hb ↦
      hne12 (Prod.ext rfl (Nat.cast_injective hb))
    have hdiff : ((b₁ : ℝ) - (b₂ : ℝ)) * (x 0 - (a₁ : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact hb_ne (sub_eq_zero.mp h1)
    · exact hx0_ne_a1 (sub_eq_zero.mp h2)
  · subst h
    have hlin2' : x 1 - (a₁ : ℝ) ^ 2 = ((a₂ : ℝ) + (a₁ : ℝ)) * (x 0 - (a₁ : ℝ)) := by
      rw [hx0_2, hx1_2]; ring
    have hb_ne : (b₁ : ℝ) ≠ (a₂ : ℝ) := by linarith
    have hdiff : ((b₁ : ℝ) - (a₂ : ℝ)) * (x 0 - (a₁ : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact hb_ne (sub_eq_zero.mp h1)
    · exact hx0_ne_a1 (sub_eq_zero.mp h2)
  · subst h
    have hlin1' : x 1 - (b₁ : ℝ) ^ 2 = ((a₁ : ℝ) + (b₁ : ℝ)) * (x 0 - (b₁ : ℝ)) := by
      rw [hx0_1, hx1_1]; ring
    have ha_ne : (a₁ : ℝ) ≠ (b₂ : ℝ) := by linarith
    have hdiff : ((a₁ : ℝ) - (b₂ : ℝ)) * (x 0 - (b₁ : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact ha_ne (sub_eq_zero.mp h1)
    · exact hx0_ne_b1 (sub_eq_zero.mp h2)
  · subst h
    have hlin1' : x 1 - (b₁ : ℝ) ^ 2 = ((a₁ : ℝ) + (b₁ : ℝ)) * (x 0 - (b₁ : ℝ)) := by
      rw [hx0_1, hx1_1]; ring
    have hlin2' : x 1 - (b₁ : ℝ) ^ 2 = ((a₂ : ℝ) + (b₁ : ℝ)) * (x 0 - (b₁ : ℝ)) := by
      rw [hx0_2, hx1_2]; ring
    have ha_ne : (a₁ : ℝ) ≠ (a₂ : ℝ) := fun ha ↦
      hne12 (Prod.ext (Nat.cast_injective ha) rfl)
    have hdiff : ((a₁ : ℝ) - (a₂ : ℝ)) * (x 0 - (b₁ : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact ha_ne (sub_eq_zero.mp h1)
    · exact hx0_ne_b1 (sub_eq_zero.mp h2)

/-- **Translated prism lower bound**: `m.choose 2 ≤ f₃(2m, 4)` for every `m : ℕ`. -/
theorem choose_two_le_f₃_two_mul (m : ℕ) : m.choose 2 ≤ f₃ (2 * m) 4 := by
  classical
  let pairs : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ p.1 < p.2)
  let F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 4) :=
    pairs.image (fun p : Fin m × Fin m ↦ prismQuad p.1.val p.2.val)
  have hpairs_card : pairs.card = m.choose 2 := by
    have hbij : pairs.card = (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card := by
      refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hlt1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hlt2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
        have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ by simp
        have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · exfalso; exact hlt1.ne (h1.trans h2.symm)
        · exact Prod.ext h1 h2
        · exfalso; exact (lt_asymm hlt1) (h1 ▸ h2 ▸ hlt2)
        · exfalso; exact hlt1.ne (h1.trans h2.symm)
      · intro s hs
        rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
        rcases hs with ⟨_, a, b, hab, rfl⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact (hab rfl).elim
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_fin]
  refine le_f₃_of_exists ⟨prismPoints m, F, card_prismPoints m, ?_, ?_, ?_⟩
  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨p, hp, rfl⟩
    exact ⟨isConvexPlanarPolygon_prismQuad (Finset.mem_filter.mp hp).2,
      prismQuad_vertexSet_subset⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rcases Finset.mem_image.mp hQ₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hQ₂ with ⟨p₂, hp₂, rfl⟩
    exact prismQuad_not_intersectBadly (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
      fun hval ↦ hne (congrArg (fun q : ℕ × ℕ ↦ prismQuad q.1 q.2) hval)
  · rw [Finset.card_image_of_injective _ fun p₁ p₂ hp ↦ by
      have hv := prismQuad_injective
        (show (fun p : ℕ × ℕ ↦ prismQuad p.1 p.2) (p₁.1.val, p₁.2.val) =
          (fun p : ℕ × ℕ ↦ prismQuad p.1 p.2) (p₂.1.val, p₂.2.val) from hp)
      exact Prod.ext (Fin.ext (Prod.mk.inj hv).1) (Fin.ext (Prod.mk.inj hv).2), hpairs_card]

/-- Quadratic lower bound `(n / 2).choose 2 ≤ f₃(n, 4)` for every `n : ℕ`. -/
theorem half_choose_two_le_f₃_four (n : ℕ) : (n / 2).choose 2 ≤ f₃ n 4 :=
  (choose_two_le_f₃_two_mul (n / 2)).trans (f₃_mono_left (by omega) 4)

/-- Quadratic lower bound `(n / 2).choose 2 ≤ f₃(n, 3)` for every `n : ℕ`. -/
theorem half_choose_two_le_f₃_three (n : ℕ) : (n / 2).choose 2 ≤ f₃ n 3 :=
  (half_choose_two_le_f₃_four n).trans (f₃_anti_right n (by decide))

end Papers.arxiv_1705_01272
