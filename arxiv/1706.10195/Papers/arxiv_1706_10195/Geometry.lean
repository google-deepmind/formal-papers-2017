module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thom Castermans, Bettina Speckmann, Frank
   Staals, Kevin Verbeek, "Agglomerative Clustering of Growing Squares", arXiv:1706.10195,
   https://arxiv.org/abs/1706.10195. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Properties of Growing Squares

Formalizes the formal problem setup (Section 1) and geometric properties (Section 2) of
Castermans, Speckmann, Staals, and Verbeek, *Agglomerative Clustering of Growing Squares*
(`arXiv:1706.10195`, `main.tex`).

## Main definitions

- `Papers.«arxiv-1706.10195».GrowingSquare`: a weighted point `p = (p.x, p.y)` in `ℝ²` with
  positive weight `p.weight > 0`, generating the axis-aligned square `□_p(t)` of width
  `t * p.weight` centered at `(p.x, p.y)`.
- `Papers.«arxiv-1706.10195».GrowingSquare.bottomLeft`, `topRight`, `squareSet`,
  `squaresIntersect`, `firstIntersectTime`, `gammaCoord`, `dominates`, `mergeSquare`.
- `Papers.«arxiv-1706.10195».dominatingSet`, `dominatingMinus`, `dominatingPlus`,
  `GeneralPosition`, `Quadrant`, `reflect`, `swapXY`.

## Main results

- `observation_dominating` (`obs:dominating`, `main.tex:328-333`): for `p` dominating `q` and
  `t ≥ 0`, `□_q(t)` and `□_p(t)` intersect iff `r_q(t)` dominates `ℓ_p(t)`.
- `observation_intersect` (`obs:intersect`, `main.tex:346-357`): characterization of whether the
  first intersection between `□_p` and `□_q` occurs along the top edge (`D^-(q)`) or right edge
  (`D^+(q)`).
- `lemma_intersect` (`lem:intersect`, `main.tex:365-385`): the first square `□_p` with `p ∈ D(q)`
  to intersect `□_q` attains the minimum `y`-coordinate in `L^-(q)(t*)` iff `p ∈ D^-(q)`, and the
  minimum `x`-coordinate in `L^+(q)(t*)` iff `p ∈ D^+(q)`.
-/

public section

namespace Papers.arxiv_1706_10195

/-- A weighted point in `ℝ²` defining a linearly growing axis-aligned square glyph `□_p(t)`
centered at `(x, y)` with side length `t * weight` at time `t ≥ 0` (`main.tex:155-158`). -/
@[ext]
structure GrowingSquare where
  /-- The `x`-coordinate of the square's center. -/
  x : ℝ
  /-- The `y`-coordinate of the square's center. -/
  y : ℝ
  /-- The positive growth weight `p_w > 0`. -/
  weight : ℝ
  /-- Positivity of the growth weight. -/
  weight_pos : 0 < weight

namespace GrowingSquare

/-- The center `(p.x, p.y) ∈ ℝ²` of a growing square. -/
def center (p : GrowingSquare) : ℝ × ℝ :=
  (p.x, p.y)

/-- The bottom-left vertex `ℓ_p(t) = (p_x - t * p_w / 2, p_y - t * p_w / 2)` of `□_p(t)`
(`main.tex:322`). -/
noncomputable def bottomLeft (p : GrowingSquare) (t : ℝ) : ℝ × ℝ :=
  (p.x - t * p.weight / 2, p.y - t * p.weight / 2)

/-- The top-right vertex `r_p(t) = (p_x + t * p_w / 2, p_y + t * p_w / 2)` of `□_p(t)`
(`main.tex:322-323`). -/
noncomputable def topRight (p : GrowingSquare) (t : ℝ) : ℝ × ℝ :=
  (p.x + t * p.weight / 2, p.y + t * p.weight / 2)

/-- The closed axis-aligned square `□_p(t)` centered at `(p.x, p.y)` with side length
`t * p.weight` (`main.tex:157-158`). -/
noncomputable def squareSet (p : GrowingSquare) (t : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (p.bottomLeft t).1 (p.topRight t).1 ×ˢ Set.Icc (p.bottomLeft t).2 (p.topRight t).2

/-- Two squares `□_p(t)` and `□_q(t)` intersect at time `t`. -/
def squaresIntersect (p q : GrowingSquare) (t : ℝ) : Prop :=
  (p.squareSet t ∩ q.squareSet t).Nonempty

/-- The coordinate `p_γ = p_x - p_y` indexing the left-to-right order of the orthogonal
projection of `(p_x, p.y)` onto the slope-`-1` line `γ : y = -x` (`main.tex:335-340`). -/
def gammaCoord (p : GrowingSquare) : ℝ :=
  p.x - p.y

/-- Orthogonal projection of a point `(u, v) ∈ ℝ²` onto the slope-`-1` line `γ : x + y = 0`. -/
noncomputable def projGamma (pt : ℝ × ℝ) : ℝ × ℝ :=
  ((pt.1 - pt.2) / 2, (pt.2 - pt.1) / 2)

/-- Planar dominance of points in `ℝ²`: `a` dominates `b` iff `b.1 ≤ a.1 ∧ b.2 ≤ a.2`
(`main.tex:239-240`). -/
def dominatesPt (a b : ℝ × ℝ) : Prop :=
  b.1 ≤ a.1 ∧ b.2 ≤ a.2

/-- Center dominance for growing squares: `p` dominates `q` iff `q.x ≤ p.x ∧ q.y ≤ p.y`
(`main.tex:239-240`). -/
@[expose] def dominates (p q : GrowingSquare) : Prop :=
  q.x ≤ p.x ∧ q.y ≤ p.y

/-- The exact first non-negative time `t*` at which `□_p(t)` and `□_q(t)` intersect. -/
noncomputable def firstIntersectTime (p q : GrowingSquare) : ℝ :=
  max (2 * |p.x - q.x| / (p.weight + q.weight)) (2 * |p.y - q.y| / (p.weight + q.weight))

/-- The merged glyph replacing two intersecting squares `p` and `q`: center
`α p + (1 - α) q` with `α = p_w / (p_w + q_w)` and weight `p_w + q_w` (`main.tex:164-166`). -/
noncomputable def mergeSquare (p q : GrowingSquare) : GrowingSquare where
  x := (p.weight / (p.weight + q.weight)) * p.x + (q.weight / (p.weight + q.weight)) * q.x
  y := (p.weight / (p.weight + q.weight)) * p.y + (q.weight / (p.weight + q.weight)) * q.y
  weight := p.weight + q.weight
  weight_pos := add_pos p.weight_pos q.weight_pos

@[simp]
theorem mergeSquare_x (p q : GrowingSquare) :
    (p.mergeSquare q).x =
      (p.weight / (p.weight + q.weight)) * p.x + (q.weight / (p.weight + q.weight)) * q.x := by rfl

@[simp]
theorem mergeSquare_y (p q : GrowingSquare) :
    (p.mergeSquare q).y =
      (p.weight / (p.weight + q.weight)) * p.y + (q.weight / (p.weight + q.weight)) * q.y := by rfl

@[simp]
theorem bottomLeft_fst (p : GrowingSquare) (t : ℝ) :
    (p.bottomLeft t).1 = p.x - t * p.weight / 2 := by rfl

@[simp]
theorem bottomLeft_snd (p : GrowingSquare) (t : ℝ) :
    (p.bottomLeft t).2 = p.y - t * p.weight / 2 := by rfl

@[simp]
theorem topRight_fst (p : GrowingSquare) (t : ℝ) :
    (p.topRight t).1 = p.x + t * p.weight / 2 := by rfl

@[simp]
theorem topRight_snd (p : GrowingSquare) (t : ℝ) :
    (p.topRight t).2 = p.y + t * p.weight / 2 := by rfl

@[simp]
theorem bottomLeft_zero (p : GrowingSquare) : p.bottomLeft 0 = p.center := by
  simp [bottomLeft, center]

@[simp]
theorem topRight_zero (p : GrowingSquare) : p.topRight 0 = p.center := by
  simp [topRight, center]

@[simp]
theorem gammaCoord_eq (p : GrowingSquare) : p.gammaCoord = p.x - p.y := by rfl

theorem firstIntersectTime_eq (p q : GrowingSquare) :
    p.firstIntersectTime q =
      max (2 * |p.x - q.x| / (p.weight + q.weight)) (2 * |p.y - q.y| / (p.weight + q.weight)) := by
  rfl

/-- The projection of `ℓ_p(t)` onto `γ` is invariant in time `t` (`main.tex:337-339`). -/
theorem projGamma_bottomLeft (p : GrowingSquare) (t : ℝ) :
    projGamma (p.bottomLeft t) = projGamma p.center := by
  simp only [projGamma, bottomLeft, center]
  ext <;> ring

/-- The projection of `r_p(t)` onto `γ` is invariant in time `t` (`main.tex:337-339`). -/
theorem projGamma_topRight (p : GrowingSquare) (t : ℝ) :
    projGamma (p.topRight t) = projGamma p.center := by
  simp only [projGamma, topRight, center]
  ext <;> ring

/-- Left-to-right order of projections onto `γ` is given by `gammaCoord`. -/
theorem projGamma_fst_lt_iff (p q : GrowingSquare) :
    (projGamma p.center).1 < (projGamma q.center).1 ↔ p.gammaCoord < q.gammaCoord := by
  simp only [projGamma, center, gammaCoord]
  constructor <;> intro h <;> linarith

/-- Difference of coordinates along `ℓ_p(t)` is invariant in time `t`. -/
theorem bottomLeft_sub_eq_gammaCoord (p : GrowingSquare) (t : ℝ) :
    (p.bottomLeft t).1 - (p.bottomLeft t).2 = p.gammaCoord := by
  simp only [bottomLeft, gammaCoord]
  ring

/-- Difference of coordinates along `r_p(t)` is invariant in time `t`. -/
theorem topRight_sub_eq_gammaCoord (p : GrowingSquare) (t : ℝ) :
    (p.topRight t).1 - (p.topRight t).2 = p.gammaCoord := by
  simp only [topRight, gammaCoord]
  ring

theorem squaresIntersect_symm {p q : GrowingSquare} {t : ℝ} :
    p.squaresIntersect q t ↔ q.squaresIntersect p t := by
  simp only [squaresIntersect, Set.inter_comm]

theorem squaresIntersect_iff_coords {p q : GrowingSquare} {t : ℝ} (ht : 0 ≤ t) :
    p.squaresIntersect q t ↔
      (p.bottomLeft t).1 ≤ (q.topRight t).1 ∧ (q.bottomLeft t).1 ≤ (p.topRight t).1 ∧
      (p.bottomLeft t).2 ≤ (q.topRight t).2 ∧ (q.bottomLeft t).2 ≤ (p.topRight t).2 := by
  have hp : 0 ≤ t * p.weight / 2 := by
    have := p.weight_pos
    positivity
  have hq : 0 ≤ t * q.weight / 2 := by
    have := q.weight_pos
    positivity
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, ⟨⟨hu3, hu4⟩, ⟨hv3, hv4⟩⟩⟩
    exact ⟨le_trans hu1 hu4, le_trans hu3 hu2, le_trans hv1 hv4, le_trans hv3 hv2⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨(max (p.bottomLeft t).1 (q.bottomLeft t).1,
             max (p.bottomLeft t).2 (q.bottomLeft t).2), ?_, ?_⟩
    · refine ⟨⟨le_max_left _ _, max_le ?_ hx2⟩, ⟨le_max_left _ _, max_le ?_ hy2⟩⟩ <;>
        simp only [bottomLeft, topRight] <;> linarith
    · refine ⟨⟨le_max_right _ _, max_le hx1 ?_⟩, ⟨le_max_right _ _, max_le hy1 ?_⟩⟩ <;>
        simp only [bottomLeft, topRight] <;> linarith

theorem firstIntersectTime_nonneg (p q : GrowingSquare) :
    0 ≤ p.firstIntersectTime q := by
  unfold firstIntersectTime
  have hw : 0 < p.weight + q.weight := add_pos p.weight_pos q.weight_pos
  exact le_trans (by positivity) (le_max_left _ _)

theorem firstIntersectTime_symm (p q : GrowingSquare) :
    p.firstIntersectTime q = q.firstIntersectTime p := by
  simp only [firstIntersectTime, abs_sub_comm, add_comm]

theorem firstIntersectTime_pos_of_center_ne {p q : GrowingSquare}
    (hne : p.x ≠ q.x ∨ p.y ≠ q.y) : 0 < p.firstIntersectTime q := by
  have hw : 0 < p.weight + q.weight := add_pos p.weight_pos q.weight_pos
  unfold firstIntersectTime
  rcases hne with hx | hy
  · have hpos : 0 < |p.x - q.x| := abs_pos.mpr (sub_ne_zero.mpr hx)
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  · have hpos : 0 < |p.y - q.y| := abs_pos.mpr (sub_ne_zero.mpr hy)
    exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

theorem squaresIntersect_iff_firstIntersectTime_le {p q : GrowingSquare} {t : ℝ} (ht : 0 ≤ t) :
    p.squaresIntersect q t ↔ p.firstIntersectTime q ≤ t := by
  rw [squaresIntersect_iff_coords ht]
  have hw : 0 < p.weight + q.weight := add_pos p.weight_pos q.weight_pos
  simp only [bottomLeft, topRight, firstIntersectTime, max_le_iff, div_le_iff₀ hw]
  have hx : (p.x - t * p.weight / 2 ≤ q.x + t * q.weight / 2 ∧
      q.x - t * q.weight / 2 ≤ p.x + t * p.weight / 2) ↔
      2 * |p.x - q.x| ≤ t * (p.weight + q.weight) := by
    have hmul : 2 * |p.x - q.x| ≤ t * (p.weight + q.weight) ↔
        |p.x - q.x| ≤ t * (p.weight + q.weight) / 2 := by
      constructor <;> intro h <;> linarith
    rw [hmul, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have hy : (p.y - t * p.weight / 2 ≤ q.y + t * q.weight / 2 ∧
      q.y - t * q.weight / 2 ≤ p.y + t * p.weight / 2) ↔
      2 * |p.y - q.y| ≤ t * (p.weight + q.weight) := by
    have hmul : 2 * |p.y - q.y| ≤ t * (p.weight + q.weight) ↔
        |p.y - q.y| ≤ t * (p.weight + q.weight) / 2 := by
      constructor <;> intro h <;> linarith
    rw [hmul, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  tauto

theorem squaresIntersect_at_firstIntersectTime (p q : GrowingSquare) :
    p.squaresIntersect q (p.firstIntersectTime q) :=
  (squaresIntersect_iff_firstIntersectTime_le (firstIntersectTime_nonneg p q)).mpr le_rfl

theorem firstIntersectTime_eq_of_dominates {p q : GrowingSquare} (hdom : p.dominates q) :
    p.firstIntersectTime q =
      max (2 * (p.x - q.x) / (p.weight + q.weight))
          (2 * (p.y - q.y) / (p.weight + q.weight)) := by
  simp only [firstIntersectTime, abs_of_nonneg (sub_nonneg.mpr hdom.1),
    abs_of_nonneg (sub_nonneg.mpr hdom.2)]

/-- At time `t = 0`, squares with distinct centers are disjoint (`main.tex:161-162`). -/
theorem not_squaresIntersect_zero_of_center_ne {p q : GrowingSquare}
    (hne : p.x ≠ q.x ∨ p.y ≠ q.y) : ¬ p.squaresIntersect q 0 := by
  rw [squaresIntersect_iff_firstIntersectTime_le le_rfl]
  exact not_le_of_gt (firstIntersectTime_pos_of_center_ne hne)

@[simp]
theorem mergeSquare_weight (p q : GrowingSquare) :
    (mergeSquare p q).weight = p.weight + q.weight := by rfl

end GrowingSquare

/-- The subset `D(q) ⊆ P` of points distinct from `q` that dominate `q` (`main.tex:323-324`). -/
noncomputable def dominatingSet (P : Finset GrowingSquare) (q : GrowingSquare) :
    Finset GrowingSquare := by
  classical
  exact P.filter (fun p ↦ p ≠ q ∧ p.dominates q)

/-- The subset `D^-(q) ⊆ D(q)` of dominating points occurring strictly before `q` along `γ`
(`main.tex:340-342`). -/
noncomputable def dominatingMinus (P : Finset GrowingSquare) (q : GrowingSquare) :
    Finset GrowingSquare := by
  classical
  exact (dominatingSet P q).filter (fun p ↦ p.gammaCoord < q.gammaCoord)

/-- The subset `D^+(q) ⊆ D(q)` of dominating points occurring strictly after `q` along `γ`
(`main.tex:342-343`). -/
noncomputable def dominatingPlus (P : Finset GrowingSquare) (q : GrowingSquare) :
    Finset GrowingSquare := by
  classical
  exact (dominatingSet P q).filter (fun p ↦ q.gammaCoord < p.gammaCoord)

theorem mem_dominatingSet_iff {P : Finset GrowingSquare} {p q : GrowingSquare} :
    p ∈ dominatingSet P q ↔ p ∈ P ∧ p ≠ q ∧ p.dominates q := by
  classical
  simp [dominatingSet]

theorem mem_dominatingMinus_iff {P : Finset GrowingSquare} {p q : GrowingSquare} :
    p ∈ dominatingMinus P q ↔ p ∈ dominatingSet P q ∧ p.gammaCoord < q.gammaCoord := by
  classical
  simp [dominatingMinus]

theorem mem_dominatingPlus_iff {P : Finset GrowingSquare} {p q : GrowingSquare} :
    p ∈ dominatingPlus P q ↔ p ∈ dominatingSet P q ∧ q.gammaCoord < p.gammaCoord := by
  classical
  simp [dominatingPlus]

/-- General position hypothesis for a finite set of growing squares: all `x`, `y`, and `γ`
coordinates are pairwise distinct (`main.tex:158, 335-344`). -/
@[expose] def GeneralPosition (P : Finset GrowingSquare) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.x ≠ q.x ∧ p.y ≠ q.y ∧ p.gammaCoord ≠ q.gammaCoord

/-- Pairwise disjointness of all squares in `P` at time `t`. -/
@[expose] def PairwiseDisjointAt (P : Finset GrowingSquare) (t : ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ p.squaresIntersect q t

/-- **Observation 1 (`obs:dominating`, `main.tex:328-333`)**:
Let `p` dominate `q`. For any time `t ≥ 0`, the squares `□_q(t)` and `□_p(t)` intersect if and
only if `r_q(t)` dominates `ℓ_p(t)`. -/
theorem observation_dominating {p q : GrowingSquare} (hdom : p.dominates q) {t : ℝ} (ht : 0 ≤ t) :
    q.squaresIntersect p t ↔ GrowingSquare.dominatesPt (q.topRight t) (p.bottomLeft t) := by
  rw [GrowingSquare.squaresIntersect_iff_coords ht]
  have hp : 0 ≤ t * p.weight / 2 := by
    have := p.weight_pos
    positivity
  have hq : 0 ≤ t * q.weight / 2 := by
    have := q.weight_pos
    positivity
  have hqx : (q.bottomLeft t).1 ≤ (p.topRight t).1 := by
    simp only [GrowingSquare.bottomLeft, GrowingSquare.topRight]
    linarith [hdom.1]
  have hqy : (q.bottomLeft t).2 ≤ (p.topRight t).2 := by
    simp only [GrowingSquare.bottomLeft, GrowingSquare.topRight]
    linarith [hdom.2]
  simp only [GrowingSquare.dominatesPt]
  tauto

/-- **Observation 2 (`obs:intersect`, `main.tex:346-357`)**:
Let `p ∈ D(q)` be a point dominating `q`, and let `t*` be the first non-negative time at which
`r = r_q(t*)` dominates `ℓ = ℓ_p(t*)`. Then:
1. `ℓ.1 < r.1 ∧ ℓ.2 = r.2 ↔ p ∈ D^-(q)`, and
2. `ℓ.1 = r.1 ∧ ℓ.2 < r.2 ↔ p ∈ D^+(q)`. -/
theorem observation_intersect {P : Finset GrowingSquare} {p q : GrowingSquare}
    (hp : p ∈ dominatingSet P q) :
    let tStar := p.firstIntersectTime q
    let r := q.topRight tStar
    let ℓ := p.bottomLeft tStar
    ((ℓ.1 < r.1 ∧ ℓ.2 = r.2) ↔ p ∈ dominatingMinus P q) ∧
    ((ℓ.1 = r.1 ∧ ℓ.2 < r.2) ↔ p ∈ dominatingPlus P q) := by
  intro tStar r ℓ
  have hdom : p.dominates q := (mem_dominatingSet_iff.mp hp).2.2
  have hw : 0 < p.weight + q.weight := add_pos p.weight_pos q.weight_pos
  have htStar : tStar = max (2 * (p.x - q.x) / (p.weight + q.weight))
      (2 * (p.y - q.y) / (p.weight + q.weight)) :=
    GrowingSquare.firstIntersectTime_eq_of_dominates hdom
  have hdiff : ℓ.1 - r.1 - (ℓ.2 - r.2) = p.gammaCoord - q.gammaCoord := by
    simp only [ℓ, r, GrowingSquare.bottomLeft, GrowingSquare.topRight, GrowingSquare.gammaCoord]
    ring
  have hle_x : ℓ.1 ≤ r.1 := by
    have h1 : 2 * (p.x - q.x) / (p.weight + q.weight) ≤ tStar := by
      rw [htStar]; exact le_max_left _ _
    have h2 : 2 * (p.x - q.x) ≤ tStar * (p.weight + q.weight) := (div_le_iff₀ hw).mp h1
    simp only [ℓ, r, GrowingSquare.bottomLeft, GrowingSquare.topRight]
    linarith
  have hle_y : ℓ.2 ≤ r.2 := by
    have h1 : 2 * (p.y - q.y) / (p.weight + q.weight) ≤ tStar := by
      rw [htStar]; exact le_max_right _ _
    have h2 : 2 * (p.y - q.y) ≤ tStar * (p.weight + q.weight) := (div_le_iff₀ hw).mp h1
    simp only [ℓ, r, GrowingSquare.bottomLeft, GrowingSquare.topRight]
    linarith
  have heq_or : ℓ.1 = r.1 ∨ ℓ.2 = r.2 := by
    rcases le_total (2 * (p.x - q.x) / (p.weight + q.weight))
        (2 * (p.y - q.y) / (p.weight + q.weight)) with hxy | hyx
    · right
      have h1 : tStar = 2 * (p.y - q.y) / (p.weight + q.weight) := by
        rw [htStar, max_eq_right hxy]
      have h2 : tStar * (p.weight + q.weight) = 2 * (p.y - q.y) := by
        rw [h1, div_mul_cancel₀ _ (ne_of_gt hw)]
      simp only [ℓ, r, GrowingSquare.bottomLeft, GrowingSquare.topRight]
      linarith
    · left
      have h1 : tStar = 2 * (p.x - q.x) / (p.weight + q.weight) := by
        rw [htStar, max_eq_left hyx]
      have h2 : tStar * (p.weight + q.weight) = 2 * (p.x - q.x) := by
        rw [h1, div_mul_cancel₀ _ (ne_of_gt hw)]
      simp only [ℓ, r, GrowingSquare.bottomLeft, GrowingSquare.topRight]
      linarith
  constructor
  · rw [mem_dominatingMinus_iff]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hp, by linarith⟩
    · rintro ⟨_, hgam⟩
      rcases heq_or with hx | hy
      · exfalso; linarith
      · exact ⟨by linarith, hy⟩
  · rw [mem_dominatingPlus_iff]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hp, by linarith⟩
    · rintro ⟨_, hgam⟩
      rcases heq_or with hx | hy
      · exact ⟨hx, by linarith⟩
      · exfalso; linarith

/-- Key query equivalence from Section 3.2 (`main.tex:691-699`): for `p ∈ D^+(q)` and `t ≥ 0`,
`□_q(t)` and `□_p(t)` intersect iff `ℓ_p(t)_x ≤ r_q(t)_x`. -/
theorem squaresIntersect_iff_bottomLeft_x_le_of_mem_dominatingPlus
    {P : Finset GrowingSquare} {p q : GrowingSquare} (hp : p ∈ dominatingPlus P q)
    {t : ℝ} (ht : 0 ≤ t) :
    q.squaresIntersect p t ↔ (p.bottomLeft t).1 ≤ (q.topRight t).1 := by
  obtain ⟨hpD, hgam⟩ := mem_dominatingPlus_iff.mp hp
  have hdom : p.dominates q := (mem_dominatingSet_iff.mp hpD).2.2
  rw [observation_dominating hdom ht, GrowingSquare.dominatesPt]
  have h1 := p.bottomLeft_sub_eq_gammaCoord t
  have h2 := q.topRight_sub_eq_gammaCoord t
  constructor
  · exact And.left
  · intro hx
    exact ⟨hx, by linarith⟩

/-- Symmetric query equivalence for `p ∈ D^-(q)` and `t ≥ 0`: `□_q(t)` and `□_p(t)` intersect
iff `ℓ_p(t)_y ≤ r_q(t)_y`. -/
theorem squaresIntersect_iff_bottomLeft_y_le_of_mem_dominatingMinus
    {P : Finset GrowingSquare} {p q : GrowingSquare} (hp : p ∈ dominatingMinus P q)
    {t : ℝ} (ht : 0 ≤ t) :
    q.squaresIntersect p t ↔ (p.bottomLeft t).2 ≤ (q.topRight t).2 := by
  obtain ⟨hpD, hgam⟩ := mem_dominatingMinus_iff.mp hp
  have hdom : p.dominates q := (mem_dominatingSet_iff.mp hpD).2.2
  rw [observation_dominating hdom ht, GrowingSquare.dominatesPt]
  have h1 := p.bottomLeft_sub_eq_gammaCoord t
  have h2 := q.topRight_sub_eq_gammaCoord t
  constructor
  · exact And.right
  · intro hy
    exact ⟨by linarith, hy⟩

/-- **Lemma 3 (`lem:intersect`, `main.tex:365-385`)**:
Let `t* ≥ 0` be the first time at which a square `□_p` of a point `p ∈ D(q)` intersects `□_q`,
attained by `p ∈ D(q)`. Under general position (`p_γ ≠ q_γ`):
1. `r_q(t*)_y = ℓ_p(t*)_y` and `ℓ_p(t*)` achieves the minimum `y`-coordinate among `L^-(q)(t*)`
   if and only if `p ∈ D^-(q)`;
2. `r_q(t*)_x = ℓ_p(t*)_x` and `ℓ_p(t*)` achieves the minimum `x`-coordinate among `L^+(q)(t*)`
   if and only if `p ∈ D^+(q)`;
3. Moreover `p ∈ D^-(q)` and `p ∈ D^+(q)` are mutually exclusive and exhaustive. -/
theorem lemma_intersect {P : Finset GrowingSquare} {p q : GrowingSquare} {tStar : ℝ}
    (htStar_nonneg : 0 ≤ tStar)
    (hp : p ∈ dominatingSet P q)
    (hgp : p.gammaCoord ≠ q.gammaCoord)
    (hinter : q.squaresIntersect p tStar)
    (hfirst : ∀ p' ∈ dominatingSet P q, ∀ t, 0 ≤ t → t < tStar → ¬ q.squaresIntersect p' t) :
    (((q.topRight tStar).2 = (p.bottomLeft tStar).2 ∧
        ∀ p' ∈ dominatingMinus P q, (p.bottomLeft tStar).2 ≤ (p'.bottomLeft tStar).2) ↔
      p ∈ dominatingMinus P q) ∧
    (((q.topRight tStar).1 = (p.bottomLeft tStar).1 ∧
        ∀ p' ∈ dominatingPlus P q, (p.bottomLeft tStar).1 ≤ (p'.bottomLeft tStar).1) ↔
      p ∈ dominatingPlus P q) ∧
    (p ∈ dominatingMinus P q ∨ p ∈ dominatingPlus P q) ∧
    ¬ (p ∈ dominatingMinus P q ∧ p ∈ dominatingPlus P q) := by
  have htStar_eq : tStar = p.firstIntersectTime q := by
    have hle : p.firstIntersectTime q ≤ tStar := by
      rw [← GrowingSquare.squaresIntersect_iff_firstIntersectTime_le htStar_nonneg]
      exact GrowingSquare.squaresIntersect_symm.mp hinter
    have hge : tStar ≤ p.firstIntersectTime q := by
      by_contra hlt
      push Not at hlt
      exact hfirst p hp (p.firstIntersectTime q)
        (GrowingSquare.firstIntersectTime_nonneg p q) hlt
        (GrowingSquare.squaresIntersect_symm.mp
          (GrowingSquare.squaresIntersect_at_firstIntersectTime p q))
    exact le_antisymm hge hle
  have hobs := observation_intersect hp
  simp only at hobs
  rw [← htStar_eq] at hobs
  have hmin_minus : ∀ p' ∈ dominatingMinus P q, (q.topRight tStar).2 ≤ (p'.bottomLeft tStar).2 := by
    intro p' hp'
    by_contra hlt
    push Not at hlt
    have hp'D : p' ∈ dominatingSet P q := (mem_dominatingMinus_iff.mp hp').1
    have hdom' : p'.dominates q := (mem_dominatingSet_iff.mp hp'D).2.2
    have hgam' : p'.gammaCoord < q.gammaCoord := (mem_dominatingMinus_iff.mp hp').2
    have h1 := p'.bottomLeft_sub_eq_gammaCoord tStar
    have h2 := q.topRight_sub_eq_gammaCoord tStar
    have hxlt : (p'.bottomLeft tStar).1 < (q.topRight tStar).1 := by linarith
    have hw' : 0 < p'.weight + q.weight := add_pos p'.weight_pos q.weight_pos
    have htx : 2 * (p'.x - q.x) / (p'.weight + q.weight) < tStar := by
      rw [div_lt_iff₀ hw']
      simp only [GrowingSquare.bottomLeft, GrowingSquare.topRight] at hxlt
      linarith
    have hty : 2 * (p'.y - q.y) / (p'.weight + q.weight) < tStar := by
      rw [div_lt_iff₀ hw']
      simp only [GrowingSquare.bottomLeft, GrowingSquare.topRight] at hlt
      linarith
    have hft : p'.firstIntersectTime q < tStar := by
      rw [GrowingSquare.firstIntersectTime_eq_of_dominates hdom']
      exact max_lt htx hty
    exact hfirst p' hp'D (p'.firstIntersectTime q)
      (GrowingSquare.firstIntersectTime_nonneg p' q) hft
      (GrowingSquare.squaresIntersect_symm.mp
        (GrowingSquare.squaresIntersect_at_firstIntersectTime p' q))
  have hmin_plus : ∀ p' ∈ dominatingPlus P q, (q.topRight tStar).1 ≤ (p'.bottomLeft tStar).1 := by
    intro p' hp'
    by_contra hlt
    push Not at hlt
    have hp'D : p' ∈ dominatingSet P q := (mem_dominatingPlus_iff.mp hp').1
    have hdom' : p'.dominates q := (mem_dominatingSet_iff.mp hp'D).2.2
    have hgam' : q.gammaCoord < p'.gammaCoord := (mem_dominatingPlus_iff.mp hp').2
    have h1 := p'.bottomLeft_sub_eq_gammaCoord tStar
    have h2 := q.topRight_sub_eq_gammaCoord tStar
    have hylt : (p'.bottomLeft tStar).2 < (q.topRight tStar).2 := by linarith
    have hw' : 0 < p'.weight + q.weight := add_pos p'.weight_pos q.weight_pos
    have htx : 2 * (p'.x - q.x) / (p'.weight + q.weight) < tStar := by
      rw [div_lt_iff₀ hw']
      simp only [GrowingSquare.bottomLeft, GrowingSquare.topRight] at hlt
      linarith
    have hty : 2 * (p'.y - q.y) / (p'.weight + q.weight) < tStar := by
      rw [div_lt_iff₀ hw']
      simp only [GrowingSquare.bottomLeft, GrowingSquare.topRight] at hylt
      linarith
    have hft : p'.firstIntersectTime q < tStar := by
      rw [GrowingSquare.firstIntersectTime_eq_of_dominates hdom']
      exact max_lt htx hty
    exact hfirst p' hp'D (p'.firstIntersectTime q)
      (GrowingSquare.firstIntersectTime_nonneg p' q) hft
      (GrowingSquare.squaresIntersect_symm.mp
        (GrowingSquare.squaresIntersect_at_firstIntersectTime p' q))
  have hexh : p ∈ dominatingMinus P q ∨ p ∈ dominatingPlus P q := by
    rcases lt_or_gt_of_ne hgp with hlt | hgt
    · exact Or.inl (mem_dominatingMinus_iff.mpr ⟨hp, hlt⟩)
    · exact Or.inr (mem_dominatingPlus_iff.mpr ⟨hp, hgt⟩)
  have hdisj : ¬ (p ∈ dominatingMinus P q ∧ p ∈ dominatingPlus P q) := by
    rintro ⟨h1, h2⟩
    have hlt := (mem_dominatingMinus_iff.mp h1).2
    have hgt := (mem_dominatingPlus_iff.mp h2).2
    linarith
  refine ⟨?_, ?_, hexh, hdisj⟩
  · constructor
    · rintro ⟨hy, _⟩
      rcases hexh with hm | hpl
      · exact hm
      · have hlt := (hobs.2.mpr hpl).2
        linarith
    · intro hm
      have hy := (hobs.1.mpr hm).2
      refine ⟨hy.symm, fun p' hp' ↦ ?_⟩
      rw [hy]
      exact hmin_minus p' hp'
  · constructor
    · rintro ⟨hx, _⟩
      rcases hexh with hm | hpl
      · have hlt := (hobs.1.mpr hm).1
        linarith
      · exact hpl
    · intro hpl
      have hx := (hobs.2.mpr hpl).1
      refine ⟨hx.symm, fun p' hp' ↦ ?_⟩
      rw [hx]
      exact hmin_plus p' hp'

/-- The four planar quadrants used to reduce general pair intersections to dominance
intersections (`main.tex:240-241, 395-397, 877-880`). -/
inductive Quadrant where
  /-- Northeast quadrant `(x, y)`. -/
  | ne
  /-- Northwest quadrant `(-x, y)`. -/
  | nw
  /-- Southeast quadrant `(x, -y)`. -/
  | se
  /-- Southwest quadrant `(-x, -y)`. -/
  | sw
deriving DecidableEq

/-- Coordinate reflection sending a quadrant to the northeast dominance quadrant. -/
def reflect (quad : Quadrant) (p : GrowingSquare) : GrowingSquare where
  x := match quad with | .ne | .se => p.x | .nw | .sw => -p.x
  y := match quad with | .ne | .nw => p.y | .se | .sw => -p.y
  weight := p.weight
  weight_pos := p.weight_pos

/-- Coordinate swap `(x, y) ↦ (y, x)` converting `D^-(q)` queries into `D^+(q)` queries
(`main.tex:666-670, 877-880`). -/
def swapXY (p : GrowingSquare) : GrowingSquare where
  x := p.y
  y := p.x
  weight := p.weight
  weight_pos := p.weight_pos

/-- The eight orientation views (4 quadrants × 2 sides `D^+`/`D^-`) maintained by the full
data structure of Theorem 11 (`main.tex:877-880`). -/
def applyView (quad : Quadrant) (swap : Bool) (p : GrowingSquare) : GrowingSquare :=
  if swap then swapXY (reflect quad p) else reflect quad p

theorem reflect_involutive (quad : Quadrant) (p : GrowingSquare) :
    reflect quad (reflect quad p) = p := by
  cases quad <;> ext <;> simp [reflect]

theorem swapXY_involutive (p : GrowingSquare) : swapXY (swapXY p) = p := by
  ext <;> simp [swapXY]

theorem applyView_injective (quad : Quadrant) (swap : Bool) :
    Function.Injective (applyView quad swap) := by
  intro p q h
  cases swap
  · have := congrArg (reflect quad) h
    simpa [applyView, reflect_involutive] using this
  · have := congrArg (fun r ↦ reflect quad (swapXY r)) h
    simpa [applyView, swapXY_involutive, reflect_involutive] using this

theorem firstIntersectTime_reflect (quad : Quadrant) (p q : GrowingSquare) :
    (reflect quad p).firstIntersectTime (reflect quad q) = p.firstIntersectTime q := by
  have habs : ∀ a b : ℝ, |-a - -b| = |a - b| := fun a b ↦ by
    rw [show -a - -b = -(a - b) by ring, abs_neg]
  cases quad <;> simp only [reflect, GrowingSquare.firstIntersectTime, habs]

theorem firstIntersectTime_swapXY (p q : GrowingSquare) :
    (swapXY p).firstIntersectTime (swapXY q) = p.firstIntersectTime q := by
  simp only [swapXY, GrowingSquare.firstIntersectTime, max_comm]

theorem firstIntersectTime_applyView (quad : Quadrant) (swap : Bool) (p q : GrowingSquare) :
    (applyView quad swap p).firstIntersectTime (applyView quad swap q) =
      p.firstIntersectTime q := by
  cases swap <;> simp [applyView, firstIntersectTime_reflect, firstIntersectTime_swapXY]

theorem squaresIntersect_applyView_iff (quad : Quadrant) (swap : Bool)
    {p q : GrowingSquare} {t : ℝ} (ht : 0 ≤ t) :
    (applyView quad swap p).squaresIntersect (applyView quad swap q) t ↔
      p.squaresIntersect q t := by
  rw [GrowingSquare.squaresIntersect_iff_firstIntersectTime_le ht,
    GrowingSquare.squaresIntersect_iff_firstIntersectTime_le ht,
    firstIntersectTime_applyView]

/-- Any two distinct squares with `p.x ≠ q.x`, `p.y ≠ q.y`, and `|p.x - q.x| ≠ |p.y - q.y|`
appear as a `D^+` dominance pair in one of the eight quadrant/swap views (`main.tex:877-880`). -/
theorem exists_view_dominatingPlus {p q : GrowingSquare}
    (hx : p.x ≠ q.x) (hy : p.y ≠ q.y) (hdiag : |p.x - q.x| ≠ |p.y - q.y|) :
    ∃ (quad : Quadrant) (swap : Bool),
      (applyView quad swap p).dominates (applyView quad swap q) ∧
      (applyView quad swap q).gammaCoord < (applyView quad swap p).gammaCoord := by
  rcases lt_or_gt_of_ne hx with hxl | hxr <;>
  rcases lt_or_gt_of_ne hy with hyl | hyr <;>
  rcases lt_or_gt_of_ne hdiag with hdl | hdr
  · refine ⟨.sw, true, ?_, ?_⟩
    · simp only [applyView, swapXY, reflect, GrowingSquare.dominates, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [applyView, swapXY, reflect, GrowingSquare.gammaCoord, ↓reduceIte]
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hdl
      linarith
  · refine ⟨.sw, false, ?_, ?_⟩
    · simp only [applyView, reflect, GrowingSquare.dominates, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [applyView, reflect, GrowingSquare.gammaCoord, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hdr
      linarith
  · refine ⟨.nw, true, ?_, ?_⟩
    · simp only [applyView, swapXY, reflect, GrowingSquare.dominates, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [applyView, swapXY, reflect, GrowingSquare.gammaCoord, ↓reduceIte]
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith)] at hdl
      linarith
  · refine ⟨.nw, false, ?_, ?_⟩
    · simp only [applyView, reflect, GrowingSquare.dominates, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [applyView, reflect, GrowingSquare.gammaCoord, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)] at hdr
      linarith
  · refine ⟨.se, true, ?_, ?_⟩
    · simp only [applyView, swapXY, reflect, GrowingSquare.dominates, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [applyView, swapXY, reflect, GrowingSquare.gammaCoord, ↓reduceIte]
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)] at hdl
      linarith
  · refine ⟨.se, false, ?_, ?_⟩
    · simp only [applyView, reflect, GrowingSquare.dominates, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [applyView, reflect, GrowingSquare.gammaCoord, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith)] at hdr
      linarith
  · refine ⟨.ne, true, ?_, ?_⟩
    · simp only [applyView, swapXY, reflect, GrowingSquare.dominates, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [applyView, swapXY, reflect, GrowingSquare.gammaCoord, ↓reduceIte]
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hdl
      linarith
  · refine ⟨.ne, false, ?_, ?_⟩
    · simp only [applyView, reflect, GrowingSquare.dominates, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [applyView, reflect, GrowingSquare.gammaCoord, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hdr
      linarith

/-- Any pair of squares satisfying full general position (`x`, `y`, and `|Δx| ≠ |Δy|`) satisfies
`GeneralPosition` in every quadrant/swap orientation view (`main.tex:395-397, 877-880`). -/
theorem applyView_generalPosition_pair (quad : Quadrant) (swap : Bool) {p q : GrowingSquare}
    (hx : p.x ≠ q.x) (hy : p.y ≠ q.y) (hdiag : |p.x - q.x| ≠ |p.y - q.y|) :
    (applyView quad swap p).x ≠ (applyView quad swap q).x ∧
    (applyView quad swap p).y ≠ (applyView quad swap q).y ∧
    (applyView quad swap p).gammaCoord ≠ (applyView quad swap q).gammaCoord := by
  have hneq1 : p.x - q.x ≠ p.y - q.y := fun h ↦ hdiag (by rw [h])
  have hneq2 : p.x - q.x ≠ -(p.y - q.y) := fun h ↦ hdiag (by rw [h, abs_neg])
  cases quad <;> cases swap <;>
    simp only [applyView, swapXY, reflect, GrowingSquare.gammaCoord_eq,
      Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    first
      | exact hx (by linarith)
      | exact hy (by linarith)
      | exact hneq1 (by linarith)
      | exact hneq2 (by linarith)

end Papers.arxiv_1706_10195
