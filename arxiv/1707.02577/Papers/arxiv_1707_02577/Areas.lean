module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Dariusz Leniowski, Claire
   Mathieu, "Dynamic clustering to minimize the sum of radii", arXiv:1707.02577,
   https://arxiv.org/abs/1707.02577. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_02577.Hierarchy
public import Papers.arxiv_1707_02577.Preprocessing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Laminar Family of Areas and Structural Theorem (Section 2.4, Lemmas 5–6, Theorem 2)

Formalizes Section 2.4 (`lemma:area-contained-in-big-ball`, `lemma:Areas-suffice`, the equivalent
Voronoi description, and `theorem:areas-structure`) of Monika Henzinger, Dariusz Leniowski, and
Claire Mathieu, *Dynamic clustering to minimize the sum of radii* (`arXiv:1707.02577`).

## Main definitions

* `selectHomeFromCandidates`: deterministic selection of the minimum-logradius, closest-facility
  pair `⟨j*, r*⟩` from a nonempty candidate set of pairs.
* `PairHierarchy.coveringPairs`: the finite set `{⟨j, r⟩ ∈ Π | p ∈ B(j, 7 * 5^r)}`.
* `PairHierarchy.home`: the unique minimum-logradius pair `⟨j*, r*⟩ ∈ Π` to which `p ∈ V` is
  directly assigned.
* `PairHierarchy.area`: the area `A(j, r) = {p ∈ V | ⟨j, r⟩ is an ancestor of home(p)}`.
* `PairHierarchy.nodeCost`: the restricted area cost `c_{j,r} = f_j + 7 * 5^r`.

## Main results

* `PairHierarchy.lemma_area_contained_in_big_ball`: Lemma 5 (`lemma:area-contained-in-big-ball`,
  `main.tex:457-462`): `A(j, r) ⊆ B(j, 7 * 5^r)`.
* `PairHierarchy.areas_laminar`: the collection `𝒜 = {A(u) | u ∈ Π}` is laminar, structured by
  `T`, with pairwise disjoint same-level areas.
* `PairHierarchy.iUnion_area_eq_iUnion_bigBall`: `⋃_{j ∈ J_r} A(j, r) = ⋃_{j ∈ J_r} B(j, 7 * 5^r)`
  (and the recursive Voronoi decomposition of `main.tex:477-486`).
* `PairHierarchy.areas_cover_of_ball_cover` and `PairHierarchy.lemma_areas_suffice`: Lemma 6
  (`lemma:Areas-suffice`, `main.tex:465-475`): for any client set `C ⊆ V`, there exists `S ⊆ Π`
  whose areas cover `C` with cost at most `40 * 2^(2 * κ) * OPT(C)`.
* `theorem_areas_structure` (and `theorem_areas_structure_nat`, `theorem_areas_structure_diam`):
  Theorem 2 (`theorem:areas-structure`, `main.tex:490-501`).
-/

public section

namespace Papers.arxiv_1707_02577

universe u

/-- Given a point `p : V` and a nonempty finite set `cands` of facility-logradius pairs, select the
minimum logradius `r*` present in `cands` and among pairs at level `r*` choose one minimizing
`dist p u.fac`. Because proof arguments are proof-irrelevant, any two constructions of the same
candidate `Finset` yield the exact same selected pair. -/
noncomputable def selectHomeFromCandidates {V : Type u} [MetricSpace V] (p : V)
    (cands : Finset (FacilityPair V)) (hc : cands.Nonempty) : FacilityPair V := by
  classical
  let rStar : ℤ := cands.inf' hc FacilityPair.level
  let minLvl : Finset (FacilityPair V) := cands.filter fun u ↦ u.level = rStar
  have hmin : minLvl.Nonempty := by
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hc FacilityPair.level
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, heq.symm⟩⟩
  exact (Finset.exists_min_image minLvl (fun u ↦ dist p u.fac) hmin).choose

/-- Specification of `selectHomeFromCandidates`: the selected pair lies in `cands`, attains the
minimum level in `cands`, and minimizes `dist p u.fac` among all pairs in `cands` at that level. -/
theorem selectHomeFromCandidates_spec {V : Type u} [MetricSpace V] (p : V)
    (cands : Finset (FacilityPair V)) (hc : cands.Nonempty) :
    let uStar := selectHomeFromCandidates p cands hc
    uStar ∈ cands ∧
      (∀ u ∈ cands, uStar.level ≤ u.level) ∧
      (∀ u ∈ cands, u.level = uStar.level → dist p uStar.fac ≤ dist p u.fac) := by
  classical
  unfold selectHomeFromCandidates
  dsimp only
  set rStar : ℤ := cands.inf' hc FacilityPair.level
  set minLvl : Finset (FacilityPair V) := cands.filter fun u ↦ u.level = rStar
  have hmin : minLvl.Nonempty := by
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hc FacilityPair.level
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, heq.symm⟩⟩
  have hspec := (Finset.exists_min_image minLvl (fun u ↦ dist p u.fac) hmin).choose_spec
  have hmem_min : (Finset.exists_min_image minLvl (fun u ↦ dist p u.fac) hmin).choose ∈ minLvl :=
    hspec.1
  have hmem_cands : (Finset.exists_min_image minLvl (fun u ↦ dist p u.fac) hmin).choose ∈ cands :=
    (Finset.mem_filter.mp hmem_min).1
  have hlev_eq : (Finset.exists_min_image minLvl (fun u ↦ dist p u.fac) hmin).choose.level =
      rStar :=
    (Finset.mem_filter.mp hmem_min).2
  refine ⟨hmem_cands, ?_, ?_⟩
  · intro u hu
    rw [hlev_eq]
    exact Finset.inf'_le FacilityPair.level hu
  · intro u hu hulev
    have hu_min : u ∈ minLvl := Finset.mem_filter.mpr ⟨hu, hulev.trans hlev_eq⟩
    exact hspec.2 u hu_min

/-- Proof-irrelevance congruence for `selectHomeFromCandidates`: equal candidate sets yield equal
selected pairs. -/
theorem selectHomeFromCandidates_congr {V : Type u} [MetricSpace V] (p : V)
    {cands₁ cands₂ : Finset (FacilityPair V)} (h₁ : cands₁.Nonempty) (h₂ : cands₂.Nonempty)
    (heq : cands₁ = cands₂) :
    selectHomeFromCandidates p cands₁ h₁ = selectHomeFromCandidates p cands₂ h₂ := by
  subst heq
  rfl

namespace PairHierarchy

variable {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ} {fMin W : ℝ}

/-- The restricted cost `c_{j,r} = f_j + 7 * 5^r` of using area `A(j, r)`. -/
noncomputable def nodeCost (_H : PairHierarchy F f fMin W) (u : FacilityPair V) : ℝ :=
  f u.fac + 7 * (5 : ℝ) ^ u.level

/-- Explicit formula for `nodeCost`. -/
theorem nodeCost_eq (H : PairHierarchy F f fMin W) (u : FacilityPair V) :
    H.nodeCost u = f u.fac + 7 * (5 : ℝ) ^ u.level := by
  rfl

/-- Every node in `H.pairs` has strictly positive `nodeCost` when facility costs are positive. -/
theorem nodeCost_pos (H : PairHierarchy F f fMin W) (hf : ∀ j ∈ F, 0 < f j)
    {u : FacilityPair V} (hu : u ∈ H.pairs) :
    0 < H.nodeCost u := by
  rw [nodeCost_eq]
  have hfu : 0 < f u.fac := hf u.fac (H.pair_eligible hu).1
  positivity

/-- Every node in `H.pairs` satisfies `nodeCost u ≤ 8 * 5^u.level`. -/
theorem nodeCost_le_eight_zpow (H : PairHierarchy F f fMin W)
    {u : FacilityPair V} (hu : u ∈ H.pairs) :
    H.nodeCost u ≤ 8 * (5 : ℝ) ^ u.level := by
  rw [nodeCost_eq]
  have hfu : f u.fac ≤ (5 : ℝ) ^ u.level := (H.pair_eligible hu).2
  linarith

/-- The finite set `{⟨j, r⟩ ∈ Π | p ∈ B(j, 7 * 5^r)}` of pairs whose big ball contains `p`. -/
noncomputable def coveringPairs (H : PairHierarchy F f fMin W) (p : V) :
    Finset (FacilityPair V) := by
  classical
  exact H.pairs.filter fun u ↦ p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level)

/-- Membership characterization for `H.coveringPairs p`. -/
theorem mem_coveringPairs_iff (H : PairHierarchy F f fMin W) {p : V} {u : FacilityPair V} :
    u ∈ H.coveringPairs p ↔ u ∈ H.pairs ∧ p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) := by
  classical
  unfold coveringPairs
  exact Finset.mem_filter

/-- The root pair always belongs to `H.coveringPairs p` whenever `0 < fMin ≤ W`. -/
theorem root_mem_coveringPairs (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (p : V) :
    H.root ∈ H.coveringPairs p := by
  rw [H.mem_coveringPairs_iff]
  refine ⟨H.root_mem_pairs hfMin hfW, ?_⟩
  rw [Metric.mem_closedBall]
  have hW_pos : 0 < W := lt_of_lt_of_le hfMin hfW
  have hle : W ≤ (5 : ℝ) ^ maxLogRadius W := le_zpow_maxLogRadius hW_pos
  have hpos : (0 : ℝ) < (5 : ℝ) ^ maxLogRadius W := by positivity
  have hd : dist p H.root.fac ≤ W := hW p H.root.fac
  rw [H.root_level]
  linarith

/-- `H.coveringPairs p` is nonempty for every `p ∈ V`. -/
theorem coveringPairs_nonempty (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (p : V) :
    (H.coveringPairs p).Nonempty :=
  ⟨H.root, H.root_mem_coveringPairs hfMin hfW hW p⟩

/-- The home pair `⟨j*(p), r*(p)⟩ ∈ Π` assigned directly to point `p ∈ V` (Section 2.4). -/
noncomputable def home (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (p : V) : FacilityPair V :=
  selectHomeFromCandidates p (H.coveringPairs p) (H.coveringPairs_nonempty hfMin hfW hW p)

/-- Selecting from any candidate set equal to `H.coveringPairs p` yields `H.home p`. -/
theorem selectHomeFromCandidates_eq_home (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (p : V)
    {cands : Finset (FacilityPair V)} (hc : cands.Nonempty) (heq : cands = H.coveringPairs p) :
    selectHomeFromCandidates p cands hc = H.home hfMin hfW hW p := by
  unfold home
  exact selectHomeFromCandidates_congr p hc (H.coveringPairs_nonempty hfMin hfW hW p) heq

/-- Specification of `H.home`: it lies in `H.pairs`, its big ball contains `p`, it has minimum
logradius among all covering pairs, and it minimizes `dist p j` among covering pairs at that
logradius. -/
theorem home_spec (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (p : V) :
    let h := H.home hfMin hfW hW p
    h ∈ H.pairs ∧
      p ∈ Metric.closedBall h.fac (7 * (5 : ℝ) ^ h.level) ∧
      (∀ u ∈ H.pairs, p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) → h.level ≤ u.level) ∧
      (∀ u ∈ H.pairs, p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) →
        u.level = h.level → dist p h.fac ≤ dist p u.fac) := by
  have ⟨hmem, hmin, hdist⟩ :=
    selectHomeFromCandidates_spec p (H.coveringPairs p) (H.coveringPairs_nonempty hfMin hfW hW p)
  have ⟨hP, hball⟩ := H.mem_coveringPairs_iff.mp hmem
  refine ⟨hP, hball, ?_, ?_⟩
  · intro u hu hbu
    exact hmin u (H.mem_coveringPairs_iff.mpr ⟨hu, hbu⟩)
  · intro u hu hbu hlev
    exact hdist u (H.mem_coveringPairs_iff.mpr ⟨hu, hbu⟩) hlev

/-- The area `A(j, r) ⊆ V` associated to pair `u = ⟨j, r⟩` (Section 2.4): the set of all points
`p ∈ V` whose home pair `⟨j*(p), r*(p)⟩` is a descendant of `u` (possibly equal to `u`) in `T`. -/
def area (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (u : FacilityPair V) : Set V :=
  { p : V | H.IsAncestor u (H.home hfMin hfW hW p) }

/-- Membership characterization for `H.area`. -/
theorem mem_area_iff (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) {u : FacilityPair V} {p : V} :
    p ∈ H.area hfMin hfW hW u ↔ H.IsAncestor u (H.home hfMin hfW hW p) := by
  rfl

/-- Every point `p` belongs to the area of its own home pair. -/
theorem mem_area_home (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (p : V) :
    p ∈ H.area hfMin hfW hW (H.home hfMin hfW hW p) :=
  H.isAncestor_refl (H.home_spec hfMin hfW hW p).1

/-- `H.home p` is the unique minimum-logradius pair whose area contains `p`. -/
theorem eq_home_of_mem_area_of_level_le (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {p : V} {u : FacilityPair V}
    (hp : p ∈ H.area hfMin hfW hW u) (hlev : u.level ≤ (H.home hfMin hfW hW p).level) :
    u = H.home hfMin hfW hW p := by
  have hanc : H.IsAncestor u (H.home hfMin hfW hW p) := (H.mem_area_iff hfMin hfW hW).mp hp
  have heq : u.level = (H.home hfMin hfW hW p).level := le_antisymm hlev (hanc.level_le H)
  exact H.eq_of_isAncestor_same_level hanc (H.isAncestor_refl (hanc.mem_pairs_right H)) heq

/-- **Lemma 5 (`lemma:area-contained-in-big-ball`, `main.tex:457-462`)**:
For every pair `u = ⟨j, r⟩ ∈ Π`, `A(j, r) ⊆ B(j, 7 * 5^r)`. -/
theorem lemma_area_contained_in_big_ball (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (u : FacilityPair V) :
    H.area hfMin hfW hW u ⊆ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) := by
  intro p hp
  have hanc : H.IsAncestor u (H.home hfMin hfW hW p) := (H.mem_area_iff hfMin hfW hW).mp hp
  exact hanc.big_ball_subset H (H.home_spec hfMin hfW hW p).2.1

/-- Tree nesting of areas: if `v` is an ancestor of `u` in `T`, then `A(u) ⊆ A(v)`. -/
theorem area_subset_of_isAncestor (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {v u : FacilityPair V}
    (hvu : H.IsAncestor v u) :
    H.area hfMin hfW hW u ⊆ H.area hfMin hfW hW v := by
  intro p hp
  exact hvu.trans H ((H.mem_area_iff hfMin hfW hW).mp hp)

/-- Distinct pairs at the same logradius have disjoint areas. -/
theorem area_disjoint_of_same_level (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {u v : FacilityPair V}
    (hlev : u.level = v.level) (hne : u ≠ v) :
    Disjoint (H.area hfMin hfW hW u) (H.area hfMin hfW hW v) := by
  rw [Set.disjoint_left]
  intro p hpu hpv
  have hu : H.IsAncestor u (H.home hfMin hfW hW p) := (H.mem_area_iff hfMin hfW hW).mp hpu
  have hv : H.IsAncestor v (H.home hfMin hfW hW p) := (H.mem_area_iff hfMin hfW hW).mp hpv
  exact hne (H.eq_of_isAncestor_same_level hu hv hlev)

/-- If two areas `A(u)` and `A(v)` intersect, then one of `u, v` is an ancestor of the other in `T`
and correspondingly one area contains the other. -/
theorem area_inter_nonempty_imp_comparable (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {u v : FacilityPair V}
    (hinter : (H.area hfMin hfW hW u ∩ H.area hfMin hfW hW v).Nonempty) :
    H.IsAncestor v u ∨ H.IsAncestor u v := by
  obtain ⟨p, hpu, hpv⟩ := hinter
  have hu : H.IsAncestor u (H.home hfMin hfW hW p) := (H.mem_area_iff hfMin hfW hW).mp hpu
  have hv : H.IsAncestor v (H.home hfMin hfW hW p) := (H.mem_area_iff hfMin hfW hW).mp hpv
  rcases le_total u.level v.level with hle | hle
  · exact Or.inl (H.isAncestor_of_isAncestor_of_level_le hu hv hle)
  · exact Or.inr (H.isAncestor_of_isAncestor_of_level_le hv hu hle)

/-- The collection `𝒜 = {A(u) | u ∈ Π}` is a laminar family of subsets of `V` (Section 2.4). -/
theorem areas_laminar (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) :
    IsLaminar { A : Set V | ∃ u ∈ H.pairs, A = H.area hfMin hfW hW u } := by
  rw [isLaminar_iff]
  rintro A ⟨u, _, rfl⟩ B ⟨v, _, rfl⟩
  by_cases hne : (H.area hfMin hfW hW u ∩ H.area hfMin hfW hW v).Nonempty
  · rcases H.area_inter_nonempty_imp_comparable hfMin hfW hW hne with hvu | huv
    · exact Or.inr (Or.inl (H.area_subset_of_isAncestor hfMin hfW hW hvu))
    · exact Or.inr (Or.inr (H.area_subset_of_isAncestor hfMin hfW hW huv))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact Or.inl hne

/-- The root area covers the entire metric space `V`. -/
theorem area_root_eq_univ (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) :
    H.area hfMin hfW hW H.root = Set.univ := by
  ext p
  simp only [Set.mem_univ, iff_true]
  exact H.isAncestor_root (H.home_spec hfMin hfW hW p).1

/-- Decomposition of `A(u)` into points directly assigned to `u` and points in child areas
`A(w)` (`w ∈ H.children u`). -/
theorem mem_area_iff_eq_home_or_exists_child (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {u : FacilityPair V} (hu : u ∈ H.pairs)
    {p : V} :
    p ∈ H.area hfMin hfW hW u ↔
      H.home hfMin hfW hW p = u ∨
        ∃ w ∈ H.children u, p ∈ H.area hfMin hfW hW w := by
  rw [H.mem_area_iff]
  by_cases heq : H.home hfMin hfW hW p = u
  · constructor
    · intro _; exact Or.inl heq
    · intro _; rw [heq]; exact H.isAncestor_refl hu
  · constructor
    · intro hanc
      exact Or.inr ((H.isAncestor_and_ne_iff_exists_child).mp ⟨hanc, heq⟩)
    · rintro (h | h)
      · exact (heq h).elim
      · exact ((H.isAncestor_and_ne_iff_exists_child).mpr h).1

/-- Direct points `{p | home p = u}` are disjoint from every child area `A(w)`. -/
theorem home_eq_disjoint_child_area (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {u w : FacilityPair V}
    (hw : w ∈ H.children u) {p : V} (hp : p ∈ H.area hfMin hfW hW w) :
    H.home hfMin hfW hW p ≠ u := by
  intro heq
  have hanc : H.IsAncestor w u := heq ▸ (H.mem_area_iff hfMin hfW hW).mp hp
  have hlev1 := hanc.level_le H
  have hlev2 := H.level_of_mem_children hw
  omega

/-- Distinct children of `u` have disjoint areas. -/
theorem child_areas_disjoint (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) {u w₁ w₂ : FacilityPair V}
    (hw₁ : w₁ ∈ H.children u) (hw₂ : w₂ ∈ H.children u) (hne : w₁ ≠ w₂) :
    Disjoint (H.area hfMin hfW hW w₁) (H.area hfMin hfW hW w₂) :=
  H.area_disjoint_of_same_level hfMin hfW hW
    ((H.level_of_mem_children hw₁).trans (H.level_of_mem_children hw₂).symm) hne

/-- Level-union identity (`main.tex:477`): for every logradius `r ∈ [ρ_min, ρ_max]`,
`⋃_{j ∈ J_r} A(j, r) = ⋃_{j ∈ J_r} B(j, 7 * 5^r)`. -/
theorem iUnion_area_eq_iUnion_bigBall (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {r : ℤ}
    (hlo : minLogRadius fMin ≤ r) (hhi : r ≤ maxLogRadius W) :
    (⋃ j ∈ H.levelSet r, H.area hfMin hfW hW ⟨j, r⟩) =
      ⋃ j ∈ H.levelSet r, Metric.closedBall j (7 * (5 : ℝ) ^ r) := by
  ext p
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j, hj, hp⟩
    exact ⟨j, hj, H.lemma_area_contained_in_big_ball hfMin hfW hW ⟨j, r⟩ hp⟩
  · rintro ⟨j, hj, hp⟩
    have hu : (⟨j, r⟩ : FacilityPair V) ∈ H.pairs := H.mem_pairs_iff.mpr ⟨hlo, hhi, hj⟩
    have hspec := H.home_spec hfMin hfW hW p
    have hr_ge : (H.home hfMin hfW hW p).level ≤ r := hspec.2.2.1 ⟨j, r⟩ hu hp
    have ⟨hanc_mem, hanc_lev, hanc⟩ := H.ancestorAt_spec hspec.1 hr_ge hhi
    set v := H.ancestorAt (H.home hfMin hfW hW p) r
    have hv_mem : v.fac ∈ H.levelSet r := hanc_lev ▸ (H.mem_pairs_iff.mp hanc_mem).2.2
    refine ⟨v.fac, hv_mem, ?_⟩
    have hv_eq : (⟨v.fac, r⟩ : FacilityPair V) = v := FacilityPair.ext rfl hanc_lev.symm
    rw [hv_eq]
    exact hanc

/-- Voronoi characterization of direct assignment (`main.tex:479-486`): a point `p` has
`home(p) = ⟨j, r⟩` only if `p ∈ B(j, 7 * 5^r)`, `p ∉ ⋃_{j' ∈ J_{r-1}} B(j', 7 * 5^(r-1))`
(for `r > ρ_min`), and `j` minimizes `dist p j'` over all `j' ∈ J_r`. -/
theorem home_eq_voronoi_properties (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) {u : FacilityPair V} {p : V}
    (hp : H.home hfMin hfW hW p = u) :
    p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) ∧
      (∀ r' : ℤ, minLogRadius fMin ≤ r' → r' < u.level →
        ∀ j' ∈ H.levelSet r', p ∉ Metric.closedBall j' (7 * (5 : ℝ) ^ r')) ∧
      (∀ j' ∈ H.levelSet u.level, dist p u.fac ≤ dist p j') := by
  have hspec := H.home_spec hfMin hfW hW p
  rw [hp] at hspec
  have ⟨hlo, hhi, _⟩ := H.mem_pairs_iff.mp hspec.1
  refine ⟨hspec.2.1, ?_, ?_⟩
  · intro r' hr'_lo hr'_lt j' hj' hball
    have hu' : (⟨j', r'⟩ : FacilityPair V) ∈ H.pairs :=
      H.mem_pairs_iff.mpr ⟨hr'_lo, by dsimp only; omega, hj'⟩
    have hle : u.level ≤ r' := hspec.2.2.1 ⟨j', r'⟩ hu' hball
    omega
  · intro j' hj'
    by_cases hball : p ∈ Metric.closedBall j' (7 * (5 : ℝ) ^ u.level)
    · have hu' : (⟨j', u.level⟩ : FacilityPair V) ∈ H.pairs :=
        H.mem_pairs_iff.mpr ⟨hlo, hhi, hj'⟩
      exact hspec.2.2.2 ⟨j', u.level⟩ hu' hball rfl
    · rw [Metric.mem_closedBall] at hball
      have hpu : dist p u.fac ≤ 7 * (5 : ℝ) ^ u.level := Metric.mem_closedBall.mp hspec.2.1
      linarith

/-- Core approximation lemma behind Lemma 6 and Theorem 2(3): for any client set `C ⊆ V` and any
valid ball cover `B` of `C`, there exists a subset `S ⊆ H.pairs` whose areas cover `C` with total
restricted cost `∑ u ∈ S, (f u.fac + 7 * 5^u.level) ≤ 40 * 2^(2 * κ) * ballCoverCost f B`. -/
theorem areas_cover_of_ball_cover {hF : F.Nonempty}
    (H : PairHierarchy F f (minOpeningCost F hF f) W) {κ : ℝ}
    (hκ : HasDoublingDim V κ) (hf : ∀ j ∈ F, 0 < f j)
    (hfW : minOpeningCost F hF f ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    {C : Set V} {B : Finset (FacilityBall V)} (hB : IsValidBallCover F C B) :
    ∃ S : Finset (FacilityPair V), S ⊆ H.pairs ∧
      (∀ c ∈ C, ∃ u ∈ S, c ∈ H.area (minOpeningCost_pos hF hf) hfW hW u) ∧
      (∑ u ∈ S, H.nodeCost u) ≤ 40 * (2 : ℝ) ^ (2 * κ) * ballCoverCost f B := by
  classical
  have hfMin_pos : 0 < minOpeningCost F hF f := minOpeningCost_pos hF hf
  obtain ⟨Sstar, hSstar, hSstar_pow, _⟩ := discretize_ball_cover hF hf hfW hW hB
  let near : FacilityPair V → Finset (FacilityPair V) := fun u ↦
    H.pairs.filter fun v ↦ v.level = u.level ∧ dist u.fac v.fac ≤ 8 * (5 : ℝ) ^ u.level
  let S : Finset (FacilityPair V) := Sstar.biUnion near
  refine ⟨S, ?_, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨u, _, hvu⟩ := hv
    exact (Finset.mem_filter.mp hvu).1
  · intro c hc
    obtain ⟨u, huSstar, hcu⟩ := hSstar.covers hc
    have ⟨huF, hulo, huhi, hfu, _⟩ := hSstar.pair_prop huSstar
    obtain ⟨j', hj', hdj'⟩ := H.covering u.level hulo huhi u.fac huF hfu
    have hpair' : (⟨j', u.level⟩ : FacilityPair V) ∈ H.pairs :=
      H.mem_pairs_iff.mpr ⟨hulo, huhi, hj'⟩
    have hcj' : c ∈ Metric.closedBall j' (7 * (5 : ℝ) ^ u.level) := by
      rw [Metric.mem_closedBall]
      have h1 : dist c u.fac ≤ (5 : ℝ) ^ u.level := Metric.mem_closedBall.mp hcu
      have htri : dist c j' ≤ dist c u.fac + dist u.fac j' := dist_triangle c u.fac j'
      have h5 : (5 : ℝ) ^ (u.level + 1) = (5 : ℝ) ^ u.level * 5 :=
        zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0) _
      have hpos : (0 : ℝ) < (5 : ℝ) ^ u.level := by positivity
      linarith
    have hspec := H.home_spec hfMin_pos hfW hW c
    have hr_le : (H.home hfMin_pos hfW hW c).level ≤ u.level :=
      hspec.2.2.1 ⟨j', u.level⟩ hpair' hcj'
    have ⟨hv_mem, hv_lev, hv_anc⟩ := H.ancestorAt_spec hspec.1 hr_le huhi
    set v := H.ancestorAt (H.home hfMin_pos hfW hW c) u.level
    have hcv_area : c ∈ H.area hfMin_pos hfW hW v := hv_anc
    have hcv_ball : dist c v.fac ≤ 7 * (5 : ℝ) ^ u.level := by
      have h := H.lemma_area_contained_in_big_ball hfMin_pos hfW hW v hcv_area
      rw [Metric.mem_closedBall, hv_lev] at h
      exact h
    have hduv : dist u.fac v.fac ≤ 8 * (5 : ℝ) ^ u.level := by
      have h1 : dist c u.fac ≤ (5 : ℝ) ^ u.level := Metric.mem_closedBall.mp hcu
      have htri : dist u.fac v.fac ≤ dist u.fac c + dist c v.fac := dist_triangle u.fac c v.fac
      rw [dist_comm u.fac c] at htri
      linarith
    refine ⟨v, Finset.mem_biUnion.mpr ⟨u, huSstar, Finset.mem_filter.mpr ⟨hv_mem, hv_lev, hduv⟩⟩,
      hcv_area⟩
  · have hsum_le : ∑ v ∈ S, H.nodeCost v ≤ ∑ u ∈ Sstar, ∑ v ∈ near u, H.nodeCost v := by
      have hnonneg : ∀ v ∈ H.pairs, 0 ≤ H.nodeCost v :=
        fun v hv ↦ le_of_lt (H.nodeCost_pos hf hv)
      have hsub_pairs : ∀ u, near u ⊆ H.pairs :=
        fun u v hv ↦ (Finset.mem_filter.mp hv).1
      suffices hgen : ∀ T : Finset (FacilityPair V),
          ∑ v ∈ T.biUnion near, H.nodeCost v ≤ ∑ u ∈ T, ∑ v ∈ near u, H.nodeCost v from
        hgen Sstar
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hunion : ∑ v ∈ near a ∪ T.biUnion near, H.nodeCost v ≤
            ∑ v ∈ near a, H.nodeCost v + ∑ v ∈ T.biUnion near, H.nodeCost v := by
          have h := Finset.sum_union_inter (s₁ := near a) (s₂ := T.biUnion near)
            (f := fun v ↦ H.nodeCost v)
          have hinter_nn : 0 ≤ ∑ v ∈ near a ∩ T.biUnion near, H.nodeCost v :=
            Finset.sum_nonneg fun v hv ↦ hnonneg v (hsub_pairs a (Finset.mem_inter.mp hv).1)
          linarith
        linarith
    have hinner : ∀ u ∈ Sstar,
        ∑ v ∈ near u, H.nodeCost v ≤ 8 * (2 : ℝ) ^ (2 * κ) * (5 : ℝ) ^ u.level := by
      intro u _
      have hterm : ∑ v ∈ near u, H.nodeCost v ≤ ∑ _v ∈ near u, 8 * (5 : ℝ) ^ u.level := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have ⟨hvP, hvlev, _⟩ := Finset.mem_filter.mp hv
        have h := H.nodeCost_le_eight_zpow hvP
        rwa [hvlev] at h
      have hconst : (∑ _v ∈ near u, 8 * (5 : ℝ) ^ u.level) =
          ((near u).card : ℝ) * (8 * (5 : ℝ) ^ u.level) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hnear_sub : near u ⊆ H.pairsWithin u.fac u.level 1 := by
        intro v hv
        have ⟨hvP, hvlev, hduv⟩ := Finset.mem_filter.mp hv
        rw [H.mem_pairsWithin_iff]
        refine ⟨hvP, hvlev, ?_⟩
        have h5 : (5 : ℝ) ^ (u.level + 1) = (5 : ℝ) ^ u.level * 5 :=
          zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0) _
        have hpos : (0 : ℝ) < (5 : ℝ) ^ u.level := by positivity
        rw [pow_one, h5]
        linarith
      have hcard : ((near u).card : ℝ) ≤ (2 : ℝ) ^ (2 * κ) := by
        have h1 := H.lem_doubling_dimension hκ u.fac u.level 1
        have hexp : (((1 + 1 : ℕ) : ℝ) * κ) = 2 * κ := by norm_num
        rw [hexp] at h1
        exact le_trans (by exact_mod_cast Finset.card_le_card hnear_sub) h1
      have hmul : ((near u).card : ℝ) * (8 * (5 : ℝ) ^ u.level) ≤
          (2 : ℝ) ^ (2 * κ) * (8 * (5 : ℝ) ^ u.level) := by
        have hpos : (0 : ℝ) ≤ 8 * (5 : ℝ) ^ u.level := by positivity
        exact mul_le_mul_of_nonneg_right hcard hpos
      linarith
    have houter : ∑ u ∈ Sstar, ∑ v ∈ near u, H.nodeCost v ≤
        8 * (2 : ℝ) ^ (2 * κ) * ∑ u ∈ Sstar, (5 : ℝ) ^ u.level := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hinner
    have hpow_mul : 8 * (2 : ℝ) ^ (2 * κ) * (∑ u ∈ Sstar, (5 : ℝ) ^ u.level) ≤
        8 * (2 : ℝ) ^ (2 * κ) * (5 * ballCoverCost f B) := by
      have hnonneg : (0 : ℝ) ≤ 8 * (2 : ℝ) ^ (2 * κ) := by positivity
      exact mul_le_mul_of_nonneg_left hSstar_pow hnonneg
    linarith

/-- **Lemma 6 (`lemma:Areas-suffice`, `main.tex:465-475`)**: For every subset of clients `C ⊆ V`,
there exists a subset `S ⊆ Π` such that `C ⊆ ⋃_{⟨j, r⟩ ∈ S} A(j, r)` and
`∑_{⟨j, r⟩ ∈ S} (f_j + 7 * 5^r) ≤ 40 * 2^(2 * κ) * OPT(C)`. -/
theorem lemma_areas_suffice {hF : F.Nonempty}
    (H : PairHierarchy F f (minOpeningCost F hF f) W) {κ : ℝ}
    (hκ : HasDoublingDim V κ) (hf : ∀ j ∈ F, 0 < f j)
    (hfW : minOpeningCost F hF f ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    (C : Set V) :
    ∃ S : Finset (FacilityPair V), S ⊆ H.pairs ∧
      (∀ c ∈ C, ∃ u ∈ S, c ∈ H.area (minOpeningCost_pos hF hf) hfW hW u) ∧
      (∑ u ∈ S, (f u.fac + 7 * (5 : ℝ) ^ u.level)) ≤
        40 * (2 : ℝ) ^ (2 * κ) * optCost F f C := by
  classical
  have hfMin_pos : 0 < minOpeningCost F hF f := minOpeningCost_pos hF hf
  have hW_pos : 0 < W := lt_of_lt_of_le hfMin_pos hfW
  let good : Finset (Finset (FacilityPair V)) :=
    H.pairs.powerset.filter fun S ↦ ∀ c ∈ C, ∃ u ∈ S, c ∈ H.area hfMin_pos hfW hW u
  have hgood_ne : good.Nonempty := by
    refine ⟨{H.root}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩
    · exact Finset.singleton_subset_iff.mpr (H.root_mem_pairs hfMin_pos hfW)
    · intro c _
      refine ⟨H.root, Finset.mem_singleton_self _, ?_⟩
      rw [H.area_root_eq_univ hfMin_pos hfW hW]
      trivial
  let costFn : Finset (FacilityPair V) → ℝ := fun S ↦ ∑ u ∈ S, H.nodeCost u
  obtain ⟨Smin, hSmin_mem, hSmin_le⟩ := Finset.exists_min_image good costFn hgood_ne
  have hSmin_sub : Smin ⊆ H.pairs := Finset.mem_powerset.mp (Finset.mem_filter.mp hSmin_mem).1
  have hSmin_cov : ∀ c ∈ C, ∃ u ∈ Smin, c ∈ H.area hfMin_pos hfW hW u :=
    (Finset.mem_filter.mp hSmin_mem).2
  refine ⟨Smin, hSmin_sub, hSmin_cov, ?_⟩
  have hfac_pos : 0 < 40 * (2 : ℝ) ^ (2 * κ) := by positivity
  have hdiv : costFn Smin / (40 * (2 : ℝ) ^ (2 * κ)) ≤ optCost F f C := by
    refine le_optCost_of_forall hF (le_of_lt hW_pos) hW fun B hB ↦ ?_
    obtain ⟨S, hSsub, hScov, hScost⟩ := H.areas_cover_of_ball_cover hκ hf hfW hW hB
    have hS_mem : S ∈ good :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hScov⟩
    have hle := hSmin_le S hS_mem
    have hle' : costFn Smin ≤ 40 * (2 : ℝ) ^ (2 * κ) * ballCoverCost f B := le_trans hle hScost
    exact (div_le_iff₀ hfac_pos).mpr (by linarith)
  have hmul : costFn Smin ≤ 40 * (2 : ℝ) ^ (2 * κ) * optCost F f C := by
    have := (div_le_iff₀ hfac_pos).mp hdiv
    linarith
  simpa [costFn, nodeCost_eq] using hmul

/-- Any restricted cover `S ⊆ H.pairs` of `C` yields a valid unrestricted ball cover of `C`
using balls `B(u.fac, 7 * 5^u.level)` with cost at most `∑ u ∈ S, H.nodeCost u`. -/
theorem restricted_to_ball_cover (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (hf : ∀ j ∈ F, 0 < f j)
    {C : Set V} {S : Finset (FacilityPair V)} (hS : S ⊆ H.pairs)
    (hcov : ∀ c ∈ C, ∃ u ∈ S, c ∈ H.area hfMin hfW hW u) :
    ∃ B : Finset (FacilityBall V), IsValidBallCover F C B ∧
      ballCoverCost f B ≤ ∑ u ∈ S, H.nodeCost u := by
  classical
  let toBall : FacilityPair V → FacilityBall V := fun u ↦ ⟨u.fac, 7 * (5 : ℝ) ^ u.level⟩
  refine ⟨S.image toBall, ?_, ?_⟩
  · rw [isValidBallCover_iff]
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨u, hu, rfl⟩ := hb
      exact ⟨(H.pair_eligible (hS hu)).1, by positivity⟩
    · intro c hc
      obtain ⟨u, hu, hcu⟩ := hcov c hc
      exact ⟨toBall u, Finset.mem_image_of_mem toBall hu,
        H.lemma_area_contained_in_big_ball hfMin hfW hW u hcu⟩
  · rw [ballCoverCost_eq_sum]
    have hle := Finset.sum_image_le_of_nonneg (s := S) (g := toBall)
      (f := fun b : FacilityBall V ↦ f b.center + b.radius) fun b hb ↦ by
        rw [Finset.mem_image] at hb
        obtain ⟨u, hu, rfl⟩ := hb
        have hfu : 0 < f u.fac := hf u.fac (H.pair_eligible (hS hu)).1
        change 0 ≤ f u.fac + 7 * (5 : ℝ) ^ u.level
        positivity
    simpa [toBall, nodeCost_eq] using hle

end PairHierarchy

/-- **Theorem 2 (`theorem:areas-structure`, `main.tex:490-501`)**:
Given a metric space `(V, d)` of doubling dimension `κ`, diameter upper bound `W`, and a finite
nonempty facility set `F ⊆ V` with positive opening costs `f_j` (`f_min ≤ W`), there exists an
abstract tree `T` over pairs `⟨j, r⟩` (`j ∈ F`, `r : ℤ`) with an associated area `A(j, r) ⊆ V`
for each node satisfying:
1. Tree height is at most `log_5(W / f_min) + 3` (`O(log(W / f_min))`), every node has at most
   `2^(4 * κ)` children, and `B(j, 7 * 5^r) ⊆ B(j', 7 * 5^(r+1))` whenever
   `parent(j, r) = ⟨j', r + 1⟩`.
2. The family of areas `𝒜` is laminar, its laminar nesting is given by `T`, same-level areas are
   disjoint, and `A(j, r) ⊆ B(j, 7 * 5^r)` for every node.
3. For every client set `C ⊆ V` and every valid ball cover `B` of `C`, there exists `S ⊆ Π` whose
   areas cover `C` with cost `∑_{⟨j, r⟩ ∈ S} (f_j + 7 * 5^r) ≤ 40 * 2^(2 * κ) * cost(B)`. -/
theorem theorem_areas_structure {V : Type u} [MetricSpace V] {κ : ℝ} (hκ : HasDoublingDim V κ)
    {F : Finset V} (hF : F.Nonempty) {f : V → ℝ} {W : ℝ}
    (hf : ∀ j ∈ F, 0 < f j) (hfW : minOpeningCost F hF f ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) :
    ∃ (H : PairHierarchy F f (minOpeningCost F hF f) W),
      -- (1) Height O(log(W / f_min)), degree ≤ 2^(4κ), and nesting of big balls
      ((∀ u ∈ H.pairs, ((maxLogRadius W - u.level).toNat + 1 : ℝ) ≤
          Real.logb 5 (W / minOpeningCost F hF f) + 3) ∧
       (∀ u ∈ H.pairs, ((H.children u).card : ℝ) ≤ (2 : ℝ) ^ (4 * κ)) ∧
       (∀ u ∈ H.pairs, u ≠ H.root →
          Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) ⊆
            Metric.closedBall (H.parent u).fac (7 * (5 : ℝ) ^ (H.parent u).level))) ∧
      -- (2) Laminar family of areas structured by T with A(j, r) ⊆ B(j, 7 * 5^r)
      (IsLaminar { A : Set V | ∃ u ∈ H.pairs,
          A = H.area (minOpeningCost_pos hF hf) hfW hW u } ∧
       (∀ u v : FacilityPair V, H.IsAncestor v u →
          H.area (minOpeningCost_pos hF hf) hfW hW u ⊆
            H.area (minOpeningCost_pos hF hf) hfW hW v) ∧
       (∀ u : FacilityPair V,
          H.area (minOpeningCost_pos hF hf) hfW hW u ⊆
            Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level))) ∧
      -- (3) O(2^(2κ))-approximate area cover for every client set C and ball cover B
      (∀ (C : Set V) (B : Finset (FacilityBall V)), IsValidBallCover F C B →
        ∃ S : Finset (FacilityPair V), S ⊆ H.pairs ∧
          (∀ c ∈ C, ∃ u ∈ S, c ∈ H.area (minOpeningCost_pos hF hf) hfW hW u) ∧
          (∑ u ∈ S, (f u.fac + 7 * (5 : ℝ) ^ u.level)) ≤
            40 * (2 : ℝ) ^ (2 * κ) * ballCoverCost f B) := by
  let H := buildPairHierarchy hF hf hfW hW
  have hfMin_pos : 0 < minOpeningCost F hF f := minOpeningCost_pos hF hf
  refine ⟨H, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u hu
    have h1 : (maxLogRadius W - u.level).toNat + 1 ≤ numLogRadii (minOpeningCost F hF f) W :=
      H.depth_le_numLogRadii hfMin_pos hfW hu
    exact le_trans (by exact_mod_cast h1) (numLogRadii_le_logb_add_three hfMin_pos hfW)
  · intro u _
    exact H.lemma_degree hκ u
  · intro u hu hne
    exact H.lemma_inclusion_of_big_balls hu hne
  · exact H.areas_laminar hfMin_pos hfW hW
  · intro u v hvu
    exact H.area_subset_of_isAncestor hfMin_pos hfW hW hvu
  · intro u
    exact H.lemma_area_contained_in_big_ball hfMin_pos hfW hW u
  · intro C B hB
    simpa only [PairHierarchy.nodeCost_eq] using H.areas_cover_of_ball_cover hκ hf hfW hW hB

/-- Non-negative logradius specialization of Theorem 2 (`theorem:areas-structure`, `main.tex:491`):
when `1 ≤ f_min` (which holds after rescaling by `1 / f_min`), every node `⟨j, r⟩ ∈ Π` satisfies
`0 ≤ r`. -/
theorem theorem_areas_structure_nonneg_levels {V : Type u} [MetricSpace V] {κ : ℝ}
    (hκ : HasDoublingDim V κ) {F : Finset V} (hF : F.Nonempty) {f : V → ℝ} {W : ℝ}
    (hf1 : ∀ j ∈ F, 1 ≤ f j) (hfW : minOpeningCost F hF f ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) :
    ∃ (H : PairHierarchy F f (minOpeningCost F hF f) W),
      (∀ u ∈ H.pairs, 0 ≤ u.level) ∧
      (∀ u ∈ H.pairs, ((H.children u).card : ℝ) ≤ (2 : ℝ) ^ (4 * κ)) ∧
      IsLaminar { A : Set V | ∃ u ∈ H.pairs,
        A = H.area (minOpeningCost_pos hF fun j hj ↦ lt_of_lt_of_le zero_lt_one (hf1 j hj))
          hfW hW u } ∧
      (∀ (C : Set V) (B : Finset (FacilityBall V)), IsValidBallCover F C B →
        ∃ S : Finset (FacilityPair V), S ⊆ H.pairs ∧
          (∀ c ∈ C, ∃ u ∈ S, c ∈ H.area
            (minOpeningCost_pos hF fun j hj ↦ lt_of_lt_of_le zero_lt_one (hf1 j hj)) hfW hW u) ∧
          (∑ u ∈ S, (f u.fac + 7 * (5 : ℝ) ^ u.level)) ≤
            40 * (2 : ℝ) ^ (2 * κ) * ballCoverCost f B) := by
  have hf : ∀ j ∈ F, 0 < f j := fun j hj ↦ lt_of_lt_of_le zero_lt_one (hf1 j hj)
  have hfMin_ge : 1 ≤ minOpeningCost F hF f := by
    obtain ⟨j, hj, heq⟩ := exists_mem_eq_minOpeningCost hF f
    rw [← heq]
    exact hf1 j hj
  obtain ⟨H, ⟨_, hdeg, _⟩, ⟨hlam, _, _⟩, hcov⟩ := theorem_areas_structure hκ hF hf hfW hW
  refine ⟨H, ?_, hdeg, hlam, hcov⟩
  intro u hu
  have hlo := (H.mem_pairs_iff.mp hu).1
  exact le_trans (minLogRadius_nonneg hfMin_ge) hlo

/-- Specialization of Theorem 2 using `W = Metric.diam (Set.univ : Set V)` directly for a bounded
metric space. -/
theorem theorem_areas_structure_diam {V : Type u} [MetricSpace V] {κ : ℝ}
    (hκ : HasDoublingDim V κ) (hbdd : Bornology.IsBounded (Set.univ : Set V))
    {F : Finset V} (hF : F.Nonempty) {f : V → ℝ}
    (hf : ∀ j ∈ F, 0 < f j)
    (hfW : minOpeningCost F hF f ≤ Metric.diam (Set.univ : Set V)) :
    ∃ (H : PairHierarchy F f (minOpeningCost F hF f) (Metric.diam (Set.univ : Set V))),
      (∀ u ∈ H.pairs, ((maxLogRadius (Metric.diam (Set.univ : Set V)) - u.level).toNat + 1 : ℝ) ≤
          Real.logb 5 (Metric.diam (Set.univ : Set V) / minOpeningCost F hF f) + 3) ∧
      (∀ u ∈ H.pairs, ((H.children u).card : ℝ) ≤ (2 : ℝ) ^ (4 * κ)) ∧
      (∀ (C : Set V) (B : Finset (FacilityBall V)), IsValidBallCover F C B →
        ∃ S : Finset (FacilityPair V), S ⊆ H.pairs ∧
          (∀ c ∈ C, ∃ u ∈ S, c ∈ H.area (minOpeningCost_pos hF hf) hfW
            (fun x y ↦ Metric.dist_le_diam_of_mem hbdd (Set.mem_univ x) (Set.mem_univ y)) u) ∧
          (∑ u ∈ S, (f u.fac + 7 * (5 : ℝ) ^ u.level)) ≤
            40 * (2 : ℝ) ^ (2 * κ) * ballCoverCost f B) := by
  have hW : ∀ x y : V, dist x y ≤ Metric.diam (Set.univ : Set V) :=
    fun x y ↦ Metric.dist_le_diam_of_mem hbdd (Set.mem_univ x) (Set.mem_univ y)
  obtain ⟨H, ⟨hht, hdeg, _⟩, _, hcov⟩ := theorem_areas_structure hκ hF hf hfW hW
  exact ⟨H, hht, hdeg, hcov⟩

end Papers.arxiv_1707_02577

end
