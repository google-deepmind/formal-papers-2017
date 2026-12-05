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

public import Papers.arxiv_1707_02577.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Facility Hierarchy and Doubling Dimension Bounds (Sections 2.2–2.3, Lemmas 2–4)

Formalizes Sections 2.2 and 2.3 (`lemma:inclusion-of-big-balls`, `lem:doubling_dimension`,
`lemma:degree`) of Monika Henzinger, Dariusz Leniowski, and Claire Mathieu,
*Dynamic clustering to minimize the sum of radii* (`arXiv:1707.02577`).

## Main definitions

* `PairHierarchy`: the maximal `5^(r+1)`-separated facility nets `J_r`, pair set `Π`, root
  `⟨j_root, ρ_max⟩`, and closest-facility parent tree `T` over `Π`.
* `buildPairHierarchy`: explicit existence construction of `PairHierarchy` for any bounded metric
  space with finite nonempty facility set `F` and positive opening costs `f_min ≤ W`.
* `PairHierarchy.pairs`, `PairHierarchy.root`, `PairHierarchy.parent`, `PairHierarchy.children`,
  `PairHierarchy.ancestorStep`, `PairHierarchy.IsAncestor`, `PairHierarchy.ancestorAt`,
  `PairHierarchy.pairsWithin`.

## Main results

* `exists_maximal_separated`: existence of a maximal `δ`-separated subset of any finite metric
  subset `S`.
* `lemma_inclusion_of_big_balls`: Lemma 2 (`lemma:inclusion-of-big-balls`, `main.tex:410-415`):
  if `parent(j, r) = ⟨j', r + 1⟩`, then `B(j, 7 * 5^r) ⊆ B(j', 7 * 5^(r + 1))`.
* `lem_doubling_dimension`: Lemma 3 (`lem:doubling_dimension`, `main.tex:417-427`): for any point
  `p`, logradius `r`, and `α : ℕ`, `|Π(p, r)| ≤ 2^((α + 1) * κ)`.
* `lemma_degree`: Lemma 4 (`lemma:degree`, `main.tex:429-436`): every node `⟨j, r⟩` of `T` has at
  most `2^(4 * κ)` children.
-/

public section

namespace Papers.arxiv_1707_02577

universe u

/-- Every finite subset `S` of a metric space admits a maximal `δ`-separated subset `J ⊆ S`
(for `0 ≤ δ`): distinct elements of `J` are at distance `> δ`, and every element of `S` lies at
distance `≤ δ` from some element of `J`. -/
theorem exists_maximal_separated {V : Type u} [MetricSpace V] (S : Finset V) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ J ⊆ S,
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → δ < dist x y) ∧
      (∀ x ∈ S, ∃ y ∈ J, dist x y ≤ δ) := by
  classical
  let sepSets : Finset (Finset V) :=
    S.powerset.filter fun J ↦ ∀ x ∈ J, ∀ y ∈ J, x ≠ y → δ < dist x y
  have hne : sepSets.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro x hx
    exact (Finset.notMem_empty _ hx).elim
  obtain ⟨J, hJmem, hJmax⟩ := Finset.exists_max_image sepSets Finset.card hne
  have hJsub : J ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hJmem).1
  have hJsep : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → δ < dist x y := (Finset.mem_filter.mp hJmem).2
  refine ⟨J, hJsub, hJsep, ?_⟩
  intro x hxS
  by_cases hxJ : x ∈ J
  · exact ⟨x, hxJ, by simpa [dist_self] using hδ⟩
  · by_contra hno
    push Not at hno
    have hins_mem : insert x J ∈ sepSets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxS hJsub), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haJ <;>
        rcases Finset.mem_insert.mp hb with rfl | hbJ
      · exact (hab rfl).elim
      · exact hno b hbJ
      · rw [dist_comm]
        exact hno a haJ
      · exact hJsep a haJ b hbJ hab
    have hcard_le := hJmax (insert x J) hins_mem
    rw [Finset.card_insert_of_notMem hxJ] at hcard_le
    omega

/-- The hierarchical decomposition of facilities and logradii from Sections 2.2 and 2.3:
maximal `5^(r+1)`-separated subsets `J_r ⊆ {j ∈ F | f_j ≤ 5^r}`, unique root at `r = ρ_max`,
and closest-facility parent pointers `parent(j, r) = ⟨j', r + 1⟩`. -/
structure PairHierarchy {V : Type u} [MetricSpace V] (F : Finset V) (f : V → ℝ)
    (fMin W : ℝ) where
  /-- The maximal `5^(r+1)`-separated subset `J_r` at logradius `r`. -/
  levelSet : ℤ → Finset V
  /-- Every `j ∈ J_r` is a facility in `F` with `f_j ≤ 5^r`. -/
  subset_eligible : ∀ r j, j ∈ levelSet r → j ∈ F ∧ f j ≤ (5 : ℝ) ^ r
  /-- Covering property (Section 2.2, item 1): every facility with `f_j ≤ 5^r` is within
  distance `5^(r+1)` of some facility in `J_r`. -/
  covering : ∀ r, minLogRadius fMin ≤ r → r ≤ maxLogRadius W →
    ∀ j ∈ F, f j ≤ (5 : ℝ) ^ r → ∃ j' ∈ levelSet r, dist j j' ≤ (5 : ℝ) ^ (r + 1)
  /-- Separating property (Section 2.2, item 2): distinct facilities in `J_r` are at distance
  strictly greater than `5^(r+1)`. -/
  separating : ∀ r, ∀ j₁ ∈ levelSet r, ∀ j₂ ∈ levelSet r,
    j₁ ≠ j₂ → (5 : ℝ) ^ (r + 1) < dist j₁ j₂
  /-- The unique facility in `J_{ρ_max}`. -/
  rootFac : V
  /-- At the maximum logradius `ρ_max`, `J_{ρ_max}` is the singleton `{rootFac}`. -/
  levelSet_max : levelSet (maxLogRadius W) = {rootFac}
  /-- Parent facility map: for `r < ρ_max` and `j ∈ J_r`, `parentFac r j` is a closest
  facility in `J_{r+1}`. -/
  parentFac : ℤ → V → V
  /-- Parent facility lies in `J_{r+1}`. -/
  parentFac_mem : ∀ r, minLogRadius fMin ≤ r → r < maxLogRadius W →
    ∀ j ∈ levelSet r, parentFac r j ∈ levelSet (r + 1)
  /-- Parent facility minimizes distance to `j` among all facilities in `J_{r+1}`. -/
  parentFac_closest : ∀ r, minLogRadius fMin ≤ r → r < maxLogRadius W →
    ∀ j ∈ levelSet r, ∀ j'' ∈ levelSet (r + 1), dist j (parentFac r j) ≤ dist j j''

/-- Explicit construction of a `PairHierarchy` for any bounded metric space `(V, d)` and finite
nonempty facility set `F` with `0 < f_min ≤ W` (Sections 2.2–2.3). -/
noncomputable def buildPairHierarchy {V : Type u} [MetricSpace V] {F : Finset V} (hF : F.Nonempty)
    {f : V → ℝ} {W : ℝ} (hf : ∀ j ∈ F, 0 < f j)
    (hfW : minOpeningCost F hF f ≤ W) (hW : ∀ x y : V, dist x y ≤ W) :
    PairHierarchy F f (minOpeningCost F hF f) W := by
  classical
  set fMin := minOpeningCost F hF f
  have hfMin_pos : 0 < fMin := minOpeningCost_pos hF hf
  have hW_pos : 0 < W := lt_of_lt_of_le hfMin_pos hfW
  let eligible : ℤ → Finset V := fun r ↦ F.filter fun j ↦ f j ≤ (5 : ℝ) ^ r
  have hexSep : ∀ r : ℤ, ∃ J ⊆ eligible r,
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → (5 : ℝ) ^ (r + 1) < dist x y) ∧
      (∀ x ∈ eligible r, ∃ y ∈ J, dist x y ≤ (5 : ℝ) ^ (r + 1)) :=
    fun r ↦ exists_maximal_separated (eligible r) (by positivity)
  let levelSet : ℤ → Finset V := fun r ↦ (hexSep r).choose
  have hsub_elig : ∀ r, levelSet r ⊆ eligible r := fun r ↦ (hexSep r).choose_spec.1
  have hsep : ∀ r, ∀ j₁ ∈ levelSet r, ∀ j₂ ∈ levelSet r,
      j₁ ≠ j₂ → (5 : ℝ) ^ (r + 1) < dist j₁ j₂ := fun r ↦ (hexSep r).choose_spec.2.1
  have hcov_elig : ∀ r, ∀ x ∈ eligible r, ∃ y ∈ levelSet r, dist x y ≤ (5 : ℝ) ^ (r + 1) :=
    fun r ↦ (hexSep r).choose_spec.2.2
  have hmax_ne : (levelSet (maxLogRadius W)).Nonempty := by
    obtain ⟨jMin, hjMin, hjMin_eq⟩ := exists_mem_eq_minOpeningCost hF f
    have helig : jMin ∈ eligible (maxLogRadius W) := by
      refine Finset.mem_filter.mpr ⟨hjMin, ?_⟩
      rw [hjMin_eq]
      exact le_trans hfW (le_zpow_maxLogRadius hW_pos)
    obtain ⟨y, hy, _⟩ := hcov_elig (maxLogRadius W) jMin helig
    exact ⟨y, hy⟩
  let rootFac : V := hmax_ne.choose
  have hroot_mem : rootFac ∈ levelSet (maxLogRadius W) := hmax_ne.choose_spec
  have hlevelSet_max : levelSet (maxLogRadius W) = {rootFac} := by
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      have hgt : (5 : ℝ) ^ (maxLogRadius W + 1) < dist j rootFac :=
        hsep (maxLogRadius W) j hj rootFac hroot_mem hne
      have hdle : dist j rootFac ≤ W := hW j rootFac
      have hWle : W ≤ (5 : ℝ) ^ maxLogRadius W := le_zpow_maxLogRadius hW_pos
      have h5pow : (5 : ℝ) ^ (maxLogRadius W + 1) = (5 : ℝ) ^ maxLogRadius W * 5 :=
        zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0) _
      linarith
    · rintro rfl
      exact hroot_mem
  let parentFac : ℤ → V → V := fun r j ↦
    if h : (levelSet (r + 1)).Nonempty then
      (Finset.exists_min_image (levelSet (r + 1)) (fun j'' ↦ dist j j'') h).choose
    else rootFac
  have hparent_ne : ∀ r, ∀ j ∈ levelSet r, (levelSet (r + 1)).Nonempty := by
    intro r j hj
    have hj_elig := Finset.mem_filter.mp (hsub_elig r hj)
    have hpow_le : (5 : ℝ) ^ r ≤ (5 : ℝ) ^ (r + 1) := by
      have h1 : (5 : ℝ) ^ (r + 1) = (5 : ℝ) ^ r * 5 := zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0) _
      have hpos : (0 : ℝ) < (5 : ℝ) ^ r := by positivity
      linarith
    have hj_next : j ∈ eligible (r + 1) :=
      Finset.mem_filter.mpr ⟨hj_elig.1, le_trans hj_elig.2 hpow_le⟩
    obtain ⟨y, hy, _⟩ := hcov_elig (r + 1) j hj_next
    exact ⟨y, hy⟩
  exact
    { levelSet := levelSet
      subset_eligible := fun r j hj ↦ Finset.mem_filter.mp (hsub_elig r hj)
      covering := fun r _ _ j hj hfj ↦
        hcov_elig r j (Finset.mem_filter.mpr ⟨hj, hfj⟩)
      separating := hsep
      rootFac := rootFac
      levelSet_max := hlevelSet_max
      parentFac := parentFac
      parentFac_mem := fun r _ _ j hj ↦ by
        have hne := hparent_ne r j hj
        simp only [parentFac, dite_eq_left hne]
        exact (Finset.exists_min_image (levelSet (r + 1)) (fun j'' ↦ dist j j'') hne).choose_spec.1
      parentFac_closest := fun r _ _ j hj j'' hj'' ↦ by
        have hne := hparent_ne r j hj
        simp only [parentFac, dite_eq_left hne]
        exact (Finset.exists_min_image (levelSet (r + 1))
          (fun j' ↦ dist j j') hne).choose_spec.2 j'' hj'' }

namespace PairHierarchy

variable {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ} {fMin W : ℝ}

/-- The finite set of all pairs `Π = ⋃_{r ∈ [ρ_min, ρ_max]} {⟨j, r⟩ | j ∈ J_r}`. -/
noncomputable def pairs (H : PairHierarchy F f fMin W) : Finset (FacilityPair V) := by
  classical
  exact (Finset.Icc (minLogRadius fMin) (maxLogRadius W)).biUnion fun r ↦
    (H.levelSet r).image fun j ↦ ⟨j, r⟩

/-- Membership characterization for `H.pairs`. -/
theorem mem_pairs_iff (H : PairHierarchy F f fMin W) {u : FacilityPair V} :
    u ∈ H.pairs ↔ minLogRadius fMin ≤ u.level ∧ u.level ≤ maxLogRadius W ∧
      u.fac ∈ H.levelSet u.level := by
  classical
  unfold pairs
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨hlo, hhi⟩, j, hj, rfl⟩
    exact ⟨hlo, hhi, hj⟩
  · rintro ⟨hlo, hhi, hj⟩
    exact ⟨u.level, ⟨hlo, hhi⟩, u.fac, hj, rfl⟩

/-- Every pair in `H.pairs` has its facility in `F` and `f u.fac ≤ 5^u.level`. -/
theorem pair_eligible (H : PairHierarchy F f fMin W) {u : FacilityPair V} (hu : u ∈ H.pairs) :
    u.fac ∈ F ∧ f u.fac ≤ (5 : ℝ) ^ u.level :=
  H.subset_eligible u.level u.fac ((H.mem_pairs_iff.mp hu).2.2)

/-- The unique root node `⟨j_root, ρ_max⟩` of the abstract tree `T`. -/
noncomputable def root (H : PairHierarchy F f fMin W) : FacilityPair V :=
  ⟨H.rootFac, maxLogRadius W⟩

/-- The root node sits at level `maxLogRadius W`. -/
@[simp]
theorem root_level (H : PairHierarchy F f fMin W) :
    H.root.level = maxLogRadius W := by
  rfl

/-- The root node lies in `H.pairs` whenever `0 < fMin ≤ W`. -/
theorem root_mem_pairs (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W) :
    H.root ∈ H.pairs := by
  rw [H.mem_pairs_iff]
  refine ⟨minLogRadius_le_maxLogRadius hfMin hfW, le_rfl, ?_⟩
  simp [root, H.levelSet_max]

/-- A pair in `H.pairs` at level `maxLogRadius W` must equal `H.root`. -/
theorem eq_root_of_level_eq_max (H : PairHierarchy F f fMin W) {u : FacilityPair V}
    (hu : u ∈ H.pairs) (hlev : u.level = maxLogRadius W) :
    u = H.root := by
  have hmem := (H.mem_pairs_iff.mp hu).2.2
  rw [hlev, H.levelSet_max, Finset.mem_singleton] at hmem
  exact FacilityPair.ext hmem hlev

/-- A pair in `H.pairs` differs from `H.root` iff its level is strictly less than `ρ_max`. -/
theorem ne_root_iff_level_lt_max (H : PairHierarchy F f fMin W) {u : FacilityPair V}
    (hu : u ∈ H.pairs) :
    u ≠ H.root ↔ u.level < maxLogRadius W := by
  have hle := (H.mem_pairs_iff.mp hu).2.1
  constructor
  · intro hne
    exact lt_of_le_of_ne hle fun heq ↦ hne (H.eq_root_of_level_eq_max hu heq)
  · intro hlt heq
    have : u.level = maxLogRadius W := congrArg FacilityPair.level heq
    omega

/-- The parent map `parent(j, r) = ⟨parentFac r j, r + 1⟩` on `H.pairs \ {H.root}`. -/
def parent (H : PairHierarchy F f fMin W) (u : FacilityPair V) : FacilityPair V :=
  ⟨H.parentFac u.level u.fac, u.level + 1⟩

/-- The parent of a node has level `u.level + 1`. -/
@[simp]
theorem parent_level (H : PairHierarchy F f fMin W) (u : FacilityPair V) :
    (H.parent u).level = u.level + 1 := by
  rfl

/-- The parent of any non-root pair lies in `H.pairs`. -/
theorem parent_mem_pairs (H : PairHierarchy F f fMin W) {u : FacilityPair V}
    (hu : u ∈ H.pairs) (hne : u ≠ H.root) :
    H.parent u ∈ H.pairs := by
  have ⟨hlo, _, hj⟩ := H.mem_pairs_iff.mp hu
  have hlt : u.level < maxLogRadius W := (H.ne_root_iff_level_lt_max hu).mp hne
  rw [H.mem_pairs_iff]
  refine ⟨by simp only [parent_level]; omega, by simp only [parent_level]; omega, ?_⟩
  exact H.parentFac_mem u.level hlo hlt u.fac hj

/-- Distance from a non-root node `u` to its parent facility is at most `5^(u.level + 2)`. -/
theorem dist_parent_le (H : PairHierarchy F f fMin W) {u : FacilityPair V}
    (hu : u ∈ H.pairs) (hne : u ≠ H.root) :
    dist u.fac (H.parent u).fac ≤ (5 : ℝ) ^ (u.level + 2) := by
  have ⟨hlo, _, hj⟩ := H.mem_pairs_iff.mp hu
  have hlt : u.level < maxLogRadius W := (H.ne_root_iff_level_lt_max hu).mp hne
  have ⟨huF, hfu⟩ := H.subset_eligible u.level u.fac hj
  have h5le : (5 : ℝ) ^ u.level ≤ (5 : ℝ) ^ (u.level + 1) := by
    have h1 : (5 : ℝ) ^ (u.level + 1) = (5 : ℝ) ^ u.level * 5 :=
      zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0) _
    have hpos : (0 : ℝ) < (5 : ℝ) ^ u.level := by positivity
    linarith
  obtain ⟨j'', hj'', hdj''⟩ := H.covering (u.level + 1) (by omega) (by omega) u.fac huF
    (le_trans hfu h5le)
  have hclosest := H.parentFac_closest u.level hlo hlt u.fac hj j'' hj''
  have hadd : u.level + 1 + 1 = u.level + 2 := by ring
  rw [hadd] at hdj''
  exact le_trans hclosest hdj''

/-- **Lemma 2 (`lemma:inclusion-of-big-balls`, `main.tex:410-415`)** (Nesting of balls):
If `parent(j, r) = ⟨j', r + 1⟩`, then `B(j, 7 * 5^r) ⊆ B(j', 7 * 5^(r + 1))`. -/
theorem lemma_inclusion_of_big_balls (H : PairHierarchy F f fMin W) {u : FacilityPair V}
    (hu : u ∈ H.pairs) (hne : u ≠ H.root) :
    Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) ⊆
      Metric.closedBall (H.parent u).fac (7 * (5 : ℝ) ^ (H.parent u).level) := by
  intro x hx
  have hxu : dist x u.fac ≤ 7 * (5 : ℝ) ^ u.level := Metric.mem_closedBall.mp hx
  have hup : dist u.fac (H.parent u).fac ≤ (5 : ℝ) ^ (u.level + 2) := H.dist_parent_le hu hne
  have htri : dist x (H.parent u).fac ≤ dist x u.fac + dist u.fac (H.parent u).fac :=
    dist_triangle x u.fac (H.parent u).fac
  have hpow1 : (5 : ℝ) ^ (u.level + 1) = (5 : ℝ) ^ u.level * 5 :=
    zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0) _
  have hpow2 : (5 : ℝ) ^ (u.level + 2) = (5 : ℝ) ^ u.level * 25 := by
    have : u.level + 2 = (u.level + 1) + 1 := by ring
    rw [this, zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0), hpow1]
    ring
  have hpos : (0 : ℝ) < (5 : ℝ) ^ u.level := by positivity
  rw [Metric.mem_closedBall, parent_level]
  linarith

/-- The finite set of children of a node `u` in the tree `T`. -/
noncomputable def children (H : PairHierarchy F f fMin W) (u : FacilityPair V) :
    Finset (FacilityPair V) := by
  classical
  exact H.pairs.filter fun w ↦ w ≠ H.root ∧ H.parent w = u

/-- Membership characterization for `H.children u`. -/
theorem mem_children_iff (H : PairHierarchy F f fMin W) {u w : FacilityPair V} :
    w ∈ H.children u ↔ w ∈ H.pairs ∧ w ≠ H.root ∧ H.parent w = u := by
  classical
  unfold children
  exact Finset.mem_filter

/-- Every child of `u` has level `u.level - 1`. -/
theorem level_of_mem_children (H : PairHierarchy F f fMin W) {u w : FacilityPair V}
    (hw : w ∈ H.children u) :
    w.level = u.level - 1 := by
  have hpar := (H.mem_children_iff.mp hw).2.2
  have hlev := congrArg FacilityPair.level hpar
  simp only [parent_level] at hlev
  omega

/-- The set `Π(p, r) = {⟨j, r⟩ ∈ Π | d(p, j) < 2^α * 5^(r+1)}` from Lemma 3. -/
noncomputable def pairsWithin (H : PairHierarchy F f fMin W) (p : V) (r : ℤ) (α : ℕ) :
    Finset (FacilityPair V) := by
  classical
  exact H.pairs.filter fun u ↦ u.level = r ∧ dist p u.fac < (2 : ℝ) ^ α * (5 : ℝ) ^ (r + 1)

/-- Membership characterization for `H.pairsWithin`. -/
theorem mem_pairsWithin_iff (H : PairHierarchy F f fMin W) {p : V} {r : ℤ} {α : ℕ}
    {u : FacilityPair V} :
    u ∈ H.pairsWithin p r α ↔
      u ∈ H.pairs ∧ u.level = r ∧ dist p u.fac < (2 : ℝ) ^ α * (5 : ℝ) ^ (r + 1) := by
  classical
  unfold pairsWithin
  exact Finset.mem_filter

/-- Closed-ball variant `{⟨j, r⟩ ∈ Π | d(p, j) ≤ 2^α * 5^(r+1)}` of Lemma 3. -/
theorem card_pairs_closedBall_le (H : PairHierarchy F f fMin W) {κ : ℝ}
    (hκ : HasDoublingDim V κ) (p : V) (r : ℤ) (α : ℕ) :
    ((H.pairs.filter fun u ↦
      u.level = r ∧ dist p u.fac ≤ (2 : ℝ) ^ α * (5 : ℝ) ^ (r + 1)).card : ℝ) ≤
      (2 : ℝ) ^ (((α + 1 : ℕ) : ℝ) * κ) := by
  classical
  set S := H.pairs.filter fun u ↦ u.level = r ∧ dist p u.fac ≤ (2 : ℝ) ^ α * (5 : ℝ) ^ (r + 1)
  set P := S.image FacilityPair.fac
  have hinj : Set.InjOn FacilityPair.fac (S : Set (FacilityPair V)) := by
    intro u₁ hu₁ u₂ hu₂ hfac
    have hlev₁ := (Finset.mem_filter.mp hu₁).2.1
    have hlev₂ := (Finset.mem_filter.mp hu₂).2.1
    exact FacilityPair.ext hfac (hlev₁.trans hlev₂.symm)
  have hcard : S.card = P.card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  have hr_pos : 0 < (2 : ℝ) ^ α * (5 : ℝ) ^ (r + 1) := by positivity
  refine hκ.card_le_of_separated (α + 1) p hr_pos ?_ ?_
  · intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [Metric.mem_closedBall, dist_comm]
    exact (Finset.mem_filter.mp hu).2.2
  · intro y hy z hz hyz
    rw [Finset.mem_image] at hy hz
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, hv, rfl⟩ := hz
    have hu_pair := (Finset.mem_filter.mp hu).1
    have hv_pair := (Finset.mem_filter.mp hv).1
    have hu_lev := (Finset.mem_filter.mp hu).2.1
    have hv_lev := (Finset.mem_filter.mp hv).2.1
    have hu_mem : u.fac ∈ H.levelSet r := hu_lev ▸ (H.mem_pairs_iff.mp hu_pair).2.2
    have hv_mem : v.fac ∈ H.levelSet r := hv_lev ▸ (H.mem_pairs_iff.mp hv_pair).2.2
    have hsep := H.separating r u.fac hu_mem v.fac hv_mem hyz
    have hrad : 2 * ((2 : ℝ) ^ α * (5 : ℝ) ^ (r + 1) / (2 : ℝ) ^ (α + 1)) =
        (5 : ℝ) ^ (r + 1) := by
      rw [pow_succ]
      field_simp
    rwa [hrad]

/-- **Lemma 3 (`lem:doubling_dimension`, `main.tex:417-427`)**: For any point `p`, logradius `r`,
and `α : ℕ`, the set `Π(p, r) = {⟨j, r⟩ ∈ Π | d(p, j) < 2^α * 5^(r+1)}` has cardinality at most
`2^((α + 1) * κ)`. -/
theorem lem_doubling_dimension (H : PairHierarchy F f fMin W) {κ : ℝ}
    (hκ : HasDoublingDim V κ) (p : V) (r : ℤ) (α : ℕ) :
    ((H.pairsWithin p r α).card : ℝ) ≤ (2 : ℝ) ^ (((α + 1 : ℕ) : ℝ) * κ) := by
  classical
  have hsub : H.pairsWithin p r α ⊆
      H.pairs.filter fun u ↦ u.level = r ∧ dist p u.fac ≤ (2 : ℝ) ^ α * (5 : ℝ) ^ (r + 1) := by
    intro u hu
    unfold pairsWithin at hu
    have ⟨huP, hlev, hlt⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huP, hlev, le_of_lt hlt⟩
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
    (H.card_pairs_closedBall_le hκ p r α)

/-- **Lemma 4 (`lemma:degree`, `main.tex:429-436`)**: Every node `u = ⟨j, r⟩` of `T` has at most
`2^(4 * κ)` children. -/
theorem lemma_degree (H : PairHierarchy F f fMin W) {κ : ℝ}
    (hκ : HasDoublingDim V κ) (u : FacilityPair V) :
    ((H.children u).card : ℝ) ≤ (2 : ℝ) ^ (4 * κ) := by
  classical
  have hsub : H.children u ⊆ H.pairsWithin u.fac (u.level - 1) 3 := by
    intro w hw
    have ⟨hwP, hwne, hwpar⟩ := H.mem_children_iff.mp hw
    have hwlev : w.level = u.level - 1 := H.level_of_mem_children hw
    have hd : dist w.fac u.fac ≤ (5 : ℝ) ^ (w.level + 2) := by
      have := H.dist_parent_le hwP hwne
      rwa [hwpar] at this
    unfold pairsWithin
    refine Finset.mem_filter.mpr ⟨hwP, hwlev, ?_⟩
    rw [dist_comm]
    have hpow1 : (5 : ℝ) ^ (w.level + 2) = (5 : ℝ) ^ (u.level - 1 + 1) * 5 := by
      have h1 : w.level + 2 = (u.level - 1 + 1) + 1 := by omega
      rw [h1, zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0)]
    have hpos : (0 : ℝ) < (5 : ℝ) ^ (u.level - 1 + 1) := by positivity
    have hlt : (5 : ℝ) ^ (u.level - 1 + 1) * 5 < (2 : ℝ) ^ 3 * (5 : ℝ) ^ (u.level - 1 + 1) := by
      norm_num at *
      linarith
    linarith
  have hle := H.lem_doubling_dimension hκ u.fac (u.level - 1) 3
  have hexp : (((3 + 1 : ℕ) : ℝ) * κ) = 4 * κ := by norm_num
  rw [hexp] at hle
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hle

/-- Iterate the parent pointer `k` times starting from `u`. -/
def ancestorStep (H : PairHierarchy F f fMin W) (k : ℕ) (u : FacilityPair V) : FacilityPair V :=
  H.parent^[k] u

@[simp]
theorem ancestorStep_zero (H : PairHierarchy F f fMin W) (u : FacilityPair V) :
    H.ancestorStep 0 u = u := by
  rfl

@[simp]
theorem ancestorStep_succ (H : PairHierarchy F f fMin W) (k : ℕ) (u : FacilityPair V) :
    H.ancestorStep (k + 1) u = H.parent (H.ancestorStep k u) := by
  simp only [ancestorStep, Function.iterate_succ_apply']

/-- The level of `H.ancestorStep k u` is `u.level + k`. -/
theorem ancestorStep_level (H : PairHierarchy F f fMin W) (k : ℕ) (u : FacilityPair V) :
    (H.ancestorStep k u).level = u.level + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ancestorStep_succ, parent_level, ih]
    push_cast
    ring

/-- Adding step counts composes `ancestorStep`. -/
theorem ancestorStep_add (H : PairHierarchy F f fMin W) (a b : ℕ) (u : FacilityPair V) :
    H.ancestorStep (a + b) u = H.ancestorStep a (H.ancestorStep b u) := by
  simp only [ancestorStep, Function.iterate_add_apply]

/-- Iterating `parent` `k` times from `u ∈ H.pairs` stays in `H.pairs` as long as
`u.level + k ≤ maxLogRadius W`. -/
theorem ancestorStep_mem_pairs (H : PairHierarchy F f fMin W) {u : FacilityPair V}
    (hu : u ∈ H.pairs) {k : ℕ} (hk : u.level + k ≤ maxLogRadius W) :
    H.ancestorStep k u ∈ H.pairs := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    have hk' : u.level + k ≤ maxLogRadius W := by omega
    have hmem := ih hk'
    have hlev := H.ancestorStep_level k u
    have hne : H.ancestorStep k u ≠ H.root := by
      rw [H.ne_root_iff_level_lt_max hmem, hlev]
      omega
    rw [ancestorStep_succ]
    exact H.parent_mem_pairs hmem hne

/-- Repeated big-ball inclusion along `k` parent steps. -/
theorem ancestorStep_big_ball_subset (H : PairHierarchy F f fMin W) {u : FacilityPair V}
    (hu : u ∈ H.pairs) {k : ℕ} (hk : u.level + k ≤ maxLogRadius W) :
    Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) ⊆
      Metric.closedBall (H.ancestorStep k u).fac (7 * (5 : ℝ) ^ (H.ancestorStep k u).level) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : u.level + k ≤ maxLogRadius W := by omega
    have hmem := H.ancestorStep_mem_pairs hu hk'
    have hne : H.ancestorStep k u ≠ H.root := by
      rw [H.ne_root_iff_level_lt_max hmem, H.ancestorStep_level]
      omega
    rw [ancestorStep_succ]
    exact Set.Subset.trans (ih hk') (H.lemma_inclusion_of_big_balls hmem hne)

/-- `H.IsAncestor v u` holds when `v` is an ancestor of `u` (possibly equal to `u`) in `T`. -/
def IsAncestor (H : PairHierarchy F f fMin W) (v u : FacilityPair V) : Prop :=
  u ∈ H.pairs ∧ v ∈ H.pairs ∧ u.level ≤ v.level ∧
    H.ancestorStep (v.level - u.level).toNat u = v

/-- If `v` is an ancestor of `u`, then `u ∈ H.pairs`. -/
theorem IsAncestor.mem_pairs_right (H : PairHierarchy F f fMin W) {v u : FacilityPair V}
    (hvu : H.IsAncestor v u) : u ∈ H.pairs :=
  hvu.1

/-- If `v` is an ancestor of `u`, then `v ∈ H.pairs`. -/
theorem IsAncestor.mem_pairs_left (H : PairHierarchy F f fMin W) {v u : FacilityPair V}
    (hvu : H.IsAncestor v u) : v ∈ H.pairs :=
  hvu.2.1

/-- If `v` is an ancestor of `u`, then `u.level ≤ v.level`. -/
theorem IsAncestor.level_le (H : PairHierarchy F f fMin W) {v u : FacilityPair V}
    (hvu : H.IsAncestor v u) : u.level ≤ v.level :=
  hvu.2.2.1

/-- Reflexivity of `IsAncestor` on `H.pairs`. -/
theorem isAncestor_refl (H : PairHierarchy F f fMin W) {u : FacilityPair V} (hu : u ∈ H.pairs) :
    H.IsAncestor u u :=
  ⟨hu, hu, le_rfl, by simp⟩

/-- Transitivity of `IsAncestor`. -/
theorem IsAncestor.trans (H : PairHierarchy F f fMin W) {w v u : FacilityPair V}
    (hwv : H.IsAncestor w v) (hvu : H.IsAncestor v u) :
    H.IsAncestor w u := by
  refine ⟨hvu.1, hwv.2.1, le_trans hvu.2.2.1 hwv.2.2.1, ?_⟩
  have hadd : (w.level - u.level).toNat =
      (w.level - v.level).toNat + (v.level - u.level).toNat := by
    have := hwv.2.2.1
    have := hvu.2.2.1
    omega
  rw [hadd, H.ancestorStep_add, hvu.2.2.2, hwv.2.2.2]

/-- Antisymmetry of `IsAncestor`. -/
theorem IsAncestor.antisymm (H : PairHierarchy F f fMin W) {v u : FacilityPair V}
    (hvu : H.IsAncestor v u) (huv : H.IsAncestor u v) :
    v = u := by
  have hlev : v.level = u.level := le_antisymm huv.2.2.1 hvu.2.2.1
  have h := hvu.2.2.2
  rw [hlev, sub_self, Int.toNat_zero, ancestorStep_zero] at h
  exact h.symm

/-- `H.parent u` is an ancestor of any non-root node `u ∈ H.pairs`. -/
theorem isAncestor_parent (H : PairHierarchy F f fMin W) {u : FacilityPair V}
    (hu : u ∈ H.pairs) (hne : u ≠ H.root) :
    H.IsAncestor (H.parent u) u := by
  refine ⟨hu, H.parent_mem_pairs hu hne, by simp, ?_⟩
  have hsub : ((H.parent u).level - u.level).toNat = 1 := by
    simp only [parent_level]
    omega
  rw [hsub, ancestorStep_succ, ancestorStep_zero]

/-- The unique ancestor of `u ∈ H.pairs` at level `r` (`u.level ≤ r ≤ ρ_max`). -/
def ancestorAt (H : PairHierarchy F f fMin W) (u : FacilityPair V) (r : ℤ) : FacilityPair V :=
  H.ancestorStep (r - u.level).toNat u

/-- `H.ancestorAt u r` belongs to `H.pairs`, has level `r`, and is an ancestor of `u`. -/
theorem ancestorAt_spec (H : PairHierarchy F f fMin W) {u : FacilityPair V} (hu : u ∈ H.pairs)
    {r : ℤ} (hlo : u.level ≤ r) (hhi : r ≤ maxLogRadius W) :
    H.ancestorAt u r ∈ H.pairs ∧ (H.ancestorAt u r).level = r ∧
      H.IsAncestor (H.ancestorAt u r) u := by
  have hk : u.level + ((r - u.level).toNat : ℤ) ≤ maxLogRadius W := by omega
  have hmem := H.ancestorStep_mem_pairs hu hk
  have hlev : (H.ancestorAt u r).level = r := by
    unfold ancestorAt
    rw [H.ancestorStep_level]
    omega
  refine ⟨hmem, hlev, ⟨hu, hmem, by omega, ?_⟩⟩
  rw [hlev]
  rfl

/-- Any ancestor `v` of `u` equals `H.ancestorAt u v.level`. -/
theorem IsAncestor.eq_ancestorAt (H : PairHierarchy F f fMin W) {v u : FacilityPair V}
    (hvu : H.IsAncestor v u) :
    v = H.ancestorAt u v.level :=
  hvu.2.2.2.symm

/-- `H.root` is an ancestor of every pair in `H.pairs`. -/
theorem isAncestor_root (H : PairHierarchy F f fMin W) {u : FacilityPair V} (hu : u ∈ H.pairs) :
    H.IsAncestor H.root u := by
  have hhi := (H.mem_pairs_iff.mp hu).2.1
  have ⟨hmem, hlev, hanc⟩ := H.ancestorAt_spec hu hhi le_rfl
  have heq : H.ancestorAt u (maxLogRadius W) = H.root := H.eq_root_of_level_eq_max hmem hlev
  rwa [heq] at hanc

/-- Big-ball inclusion along any ancestor-descendant pair in `T`. -/
theorem IsAncestor.big_ball_subset (H : PairHierarchy F f fMin W) {v u : FacilityPair V}
    (hvu : H.IsAncestor v u) :
    Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) ⊆
      Metric.closedBall v.fac (7 * (5 : ℝ) ^ v.level) := by
  have hhi := (H.mem_pairs_iff.mp hvu.2.1).2.1
  have hle := hvu.2.2.1
  have hk : u.level + ((v.level - u.level).toNat : ℤ) ≤ maxLogRadius W := by omega
  have hsub := H.ancestorStep_big_ball_subset hvu.1 hk
  rwa [hvu.2.2.2] at hsub

/-- Two ancestors of the same node `u` are ordered by their levels. -/
theorem isAncestor_of_isAncestor_of_level_le (H : PairHierarchy F f fMin W)
    {v₁ v₂ u : FacilityPair V} (h₁ : H.IsAncestor v₁ u) (h₂ : H.IsAncestor v₂ u)
    (hlev : v₁.level ≤ v₂.level) :
    H.IsAncestor v₂ v₁ := by
  refine ⟨h₁.2.1, h₂.2.1, hlev, ?_⟩
  have hadd : (v₂.level - u.level).toNat =
      (v₂.level - v₁.level).toNat + (v₁.level - u.level).toNat := by
    have := h₁.2.2.1
    omega
  have h := h₂.2.2.2
  rw [hadd, H.ancestorStep_add, h₁.2.2.2] at h
  exact h

/-- Two ancestors of the same node at the same level must be identical. -/
theorem eq_of_isAncestor_same_level (H : PairHierarchy F f fMin W)
    {v₁ v₂ u : FacilityPair V} (h₁ : H.IsAncestor v₁ u) (h₂ : H.IsAncestor v₂ u)
    (hlev : v₁.level = v₂.level) :
    v₁ = v₂ := by
  rw [h₁.eq_ancestorAt, h₂.eq_ancestorAt, hlev]

/-- Characterization of proper descendants via children:
`v` is a strict ancestor of `u` iff some child `w ∈ H.children v` is an ancestor of `u`. -/
theorem isAncestor_and_ne_iff_exists_child (H : PairHierarchy F f fMin W) {v u : FacilityPair V} :
    (H.IsAncestor v u ∧ u ≠ v) ↔ ∃ w ∈ H.children v, H.IsAncestor w u := by
  constructor
  · rintro ⟨hvu, hne⟩
    have hlt : u.level < v.level := by
      refine lt_of_le_of_ne hvu.2.2.1 fun heq ↦ hne ?_
      have h := hvu.2.2.2
      rw [← heq, sub_self, Int.toNat_zero, ancestorStep_zero] at h
      exact h
    have hvhi := (H.mem_pairs_iff.mp hvu.2.1).2.1
    have ⟨hwmem, hwlev, hwu⟩ := H.ancestorAt_spec hvu.1 (by omega : u.level ≤ v.level - 1)
      (by omega : v.level - 1 ≤ maxLogRadius W)
    set w := H.ancestorAt u (v.level - 1)
    have hwne : w ≠ H.root := (H.ne_root_iff_level_lt_max hwmem).mpr (by omega)
    have hwpar : H.parent w = v := by
      have hstep : (v.level - u.level).toNat = (v.level - 1 - u.level).toNat + 1 := by omega
      have h := hvu.2.2.2
      rw [hstep, ancestorStep_succ] at h
      exact h
    exact ⟨w, H.mem_children_iff.mpr ⟨hwmem, hwne, hwpar⟩, hwu⟩
  · rintro ⟨w, hw, hwu⟩
    have ⟨hwP, hwne, hwpar⟩ := H.mem_children_iff.mp hw
    have hvw : H.IsAncestor v w := hwpar ▸ H.isAncestor_parent hwP hwne
    have hvu := hvw.trans H hwu
    have hne : u ≠ v := by
      intro heq
      subst heq
      have hlev1 := hwu.2.2.1
      have hlev2 := H.level_of_mem_children hw
      omega
    exact ⟨hvu, hne⟩

/-- The unique child of `v` that is an ancestor of `u` (when `v` is a strict ancestor of `u`). -/
theorem child_unique_of_isAncestor (H : PairHierarchy F f fMin W) {v w₁ w₂ u : FacilityPair V}
    (hw₁ : w₁ ∈ H.children v) (hw₂ : w₂ ∈ H.children v)
    (h₁ : H.IsAncestor w₁ u) (h₂ : H.IsAncestor w₂ u) :
    w₁ = w₂ :=
  H.eq_of_isAncestor_same_level h₁ h₂
    ((H.level_of_mem_children hw₁).trans (H.level_of_mem_children hw₂).symm)

/-- Distance (number of edges) from any node `u ∈ H.pairs` to the root is strictly less than
`numLogRadii fMin W` (so tree height in nodes is at most `numLogRadii fMin W`). -/
theorem depth_le_numLogRadii (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    {u : FacilityPair V} (hu : u ∈ H.pairs) :
    (maxLogRadius W - u.level).toNat + 1 ≤ numLogRadii fMin W := by
  have ⟨hlo, hhi, _⟩ := H.mem_pairs_iff.mp hu
  have hcast := numLogRadii_intCast hfMin hfW
  omega

end PairHierarchy

end Papers.arxiv_1707_02577

end
