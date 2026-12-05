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
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_1706_10195.Geometry
public import Papers.arxiv_1706_10195.LeafTree
public import Papers.arxiv_1706_10195.BBQuarterTree
public import Papers.arxiv_1706_10195.LinkRelations1D
public import Papers.arxiv_1706_10195.LinkRelations

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3D Kinetic Range Tree, Linking Certificates, Space, and Locality (`Section 3.1`)

Formalizes the 3-dimensional kinetic `BB[1/4]` range tree structure, constructive balanced
builder, canonical covers `Q^L` / `Q^R`, strict linking certificates, locality bound
(`lem:locality`), and `O(n (log n log log n)^2)` space bound (`main.tex:447-541, 678-686`) of
Castermans, Speckmann, Staals, and Verbeek, *Agglomerative Clustering of Growing Squares*
(`arXiv:1706.10195`).

## Main definitions

- `Papers.«arxiv-1706.10195».squareKey3D`: 3D key map `p ↦ (p.x, p.y, p.gammaCoord)`.
- `Papers.«arxiv-1706.10195».KineticRangeTree3D`: genuine 3-layer `BB[1/4]` range tree on
  `GrowingSquare` (`x` primary, `y` secondary, `γ` ternary kinetic tournament).
- `Papers.«arxiv-1706.10195».buildKineticRangeTree3D`: constructive balanced 3D tree builder.
- `Papers.«arxiv-1706.10195».KineticRangeTree3D.toRangeTree`: canonical embedding into
  `RangeTree 2` for exact correspondence with Section 4's link-count analysis.
- `Papers.«arxiv-1706.10195».KineticNode3D`, `KineticRangeTree3D.mLower`,
  `KineticRangeTree3D.mUpper`, `InQL`, `InQR`, `HasLinkingCert`, `HasClosedLinkingCert`,
  `canonicalCoverNodesL`, `canonicalCoverNodesR`, `linkingCerts`, `linkingCertsOfL`,
  `linkingCertsOfR`, `nodesContaining`.

## Main results

- `linkingCerts_card_eq_rangeTree_numLinks` and `kineticStructure_space_bound`
  (`main.tex:678-686`): exact equality with `RangeTree.numLinks` and `O(n (log n log log n)^2)`
  total space.
- `lemma_locality` (`lem:locality`, `main.tex:522-527`): every kinetic tournament node is in
  `O(log^3 n)` linking certificates and every square is in `O(log^6 n)` certificates.
-/

public section

namespace Papers.arxiv_1706_10195

open LeafTree

/-! ### 3D Key Embedding and Concrete 3-Layer `BB[1/4]` Range Tree -/

/-- 3D coordinate vector `(p.x, p.y, p.gammaCoord)` of a growing square (`main.tex:450-465`). -/
def squareKey3D (p : GrowingSquare) : Fin 3 → ℝ :=
  ![p.x, p.y, p.gammaCoord]

@[simp]
theorem squareKey3D_zero (p : GrowingSquare) : squareKey3D p 0 = p.x := by rfl

@[simp]
theorem squareKey3D_one (p : GrowingSquare) : squareKey3D p 1 = p.y := by rfl

@[simp]
theorem squareKey3D_two (p : GrowingSquare) : squareKey3D p 2 = p.gammaCoord := by rfl

/-- Concrete 3-layer `BB[1/4]` range tree storing growing squares (`main.tex:447-468`):
- `primary`: `BB[1/4]` leaf tree ordered by `x`,
- `secondary u`: `BB[1/4]` leaf tree `T_u` ordered by `y` on `P_u`,
- `ternary u v`: `BB[1/4]` kinetic tournament tree `X_v` ordered by `γ` on `P_v`. -/
@[ext]
structure KineticRangeTree3D where
  /-- Primary `BB[1/4]` tree ordered by `p.x`. -/
  primary : LeafTree GrowingSquare
  /-- Secondary `BB[1/4]` tree `T_u` ordered by `p.y` at each primary node `u`. -/
  secondary : NodePath → LeafTree GrowingSquare
  /-- Ternary `BB[1/4]` kinetic tournament tree `X_v` ordered by `p.gammaCoord` at `(u, v)`. -/
  ternary : NodePath → NodePath → LeafTree GrowingSquare

/-- A kinetic tournament node `(u, v, k)` consists of a primary path `u`, a secondary path
`v ∈ T_u`, and a ternary path `k ∈ X_v` (`main.tex:505-514`). -/
abbrev KineticNode3D := NodePath × NodePath × NodePath

namespace KineticRangeTree3D

/-- Structural validity invariant of a 3-layer `BB[1/4]` kinetic range tree: all three layers
are `BB[1/4]` BSTs in `x`, `y`, and `γ` respectively, and each associated tree stores the exact
canonical subset of its parent node. -/
@[expose] def IsValid (T : KineticRangeTree3D) : Prop :=
  (T.primary.map (·.x)).IsBST ∧ T.primary.IsBBQuarter ∧
  (∀ u subU, T.primary.subtreeAt u = some subU →
    ((T.secondary u).map (·.y)).IsBST ∧ (T.secondary u).IsBBQuarter ∧
    (T.secondary u).toList.Perm subU.toList) ∧
  (∀ u subU, T.primary.subtreeAt u = some subU →
    ∀ v subV, (T.secondary u).subtreeAt v = some subV →
      ((T.ternary u v).map (·.gammaCoord)).IsBST ∧ (T.ternary u v).IsBBQuarter ∧
      (T.ternary u v).toList.Perm subV.toList)

/-- Predicate stating that `w = (u, v, k)` addresses a valid ternary node in `T`. -/
@[expose] def IsValidNode (T : KineticRangeTree3D) (w : KineticNode3D) : Prop :=
  (T.primary.subtreeAt w.1).isSome ∧
  ((T.secondary w.1).subtreeAt w.2.1).isSome ∧
  ((T.ternary w.1 w.2.1).subtreeAt w.2.2).isSome

/-- Canonical finite set of all valid ternary kinetic tournament nodes `w = (u, v, k)` in `T`. -/
noncomputable def allNodes (T : KineticRangeTree3D) : Finset KineticNode3D := by
  classical
  exact T.primary.paths.toFinset.biUnion (fun u ↦
    (T.secondary u).paths.toFinset.biUnion (fun v ↦
      (T.ternary u v).paths.toFinset.image (fun k ↦ (u, v, k))))

theorem mem_allNodes_iff (T : KineticRangeTree3D) (w : KineticNode3D) :
    w ∈ T.allNodes ↔ T.IsValidNode w := by
  classical
  rcases w with ⟨u, v, k⟩
  simp only [allNodes, IsValidNode, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
    mem_paths_iff]
  constructor
  · rintro ⟨u', hu', v', hv', k', hk', hEq⟩
    cases hEq
    exact ⟨hu', hv', hk'⟩
  · rintro ⟨hu, hv, hk⟩
    exact ⟨u, hu, v, hv, k, hk, rfl⟩

/-- Canonical subset `P_w` of squares stored in the leaves of ternary node `w = (u, v, k)`. -/
def nodeSubset (T : KineticRangeTree3D) (w : KineticNode3D) : List GrowingSquare :=
  match (T.ternary w.1 w.2.1).subtreeAt w.2.2 with
  | some sub => sub.toList
  | none => []

@[simp]
theorem nodeSubset_eq (T : KineticRangeTree3D) (w : KineticNode3D) :
    T.nodeSubset w =
      match (T.ternary w.1 w.2.1).subtreeAt w.2.2 with
      | some sub => sub.toList
      | none => [] := by rfl

theorem nodeSubset_ne_nil {T : KineticRangeTree3D} {w : KineticNode3D}
    (hw : T.IsValidNode w) : T.nodeSubset w ≠ [] := by
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp hw.2.2
  simp only [nodeSubset, hsub]
  exact sub.toList_ne_nil

theorem nodeSubset_subset_primary {T : KineticRangeTree3D} (hT : T.IsValid)
    {w : KineticNode3D} (hw : T.IsValidNode w) {p : GrowingSquare} (hp : p ∈ T.nodeSubset w) :
    p ∈ T.primary.toList := by
  obtain ⟨subU, hsubU⟩ := Option.isSome_iff_exists.mp hw.1
  obtain ⟨subV, hsubV⟩ := Option.isSome_iff_exists.mp hw.2.1
  obtain ⟨subK, hsubK⟩ := Option.isSome_iff_exists.mp hw.2.2
  simp only [nodeSubset, hsubK] at hp
  have h1 : p ∈ (T.ternary w.1 w.2.1).toList := mem_toList_of_subtreeAt hsubK hp
  have h2 : p ∈ subV.toList := (hT.2.2.2 w.1 subU hsubU w.2.1 subV hsubV).2.2.mem_iff.mp h1
  have h3 : p ∈ (T.secondary w.1).toList := mem_toList_of_subtreeAt hsubV h2
  have h4 : p ∈ subU.toList := (hT.2.2.1 w.1 subU hsubU).2.2.mem_iff.mp h3
  exact mem_toList_of_subtreeAt hsubU h4

/-- Lower bounding query point `m_w = (min_x P_u, min_y P_v, min_γ P_w)` associated with a
kinetic tournament node `w = (u, v, k)` (`main.tex:508-511`). -/
def mLower (T : KineticRangeTree3D) (w : KineticNode3D) : Fin 3 → ℝ :=
  ![match T.primary.subtreeAt w.1 with | some s => (s.map (·.x)).minLeaf | none => 0,
    match (T.secondary w.1).subtreeAt w.2.1 with | some s => (s.map (·.y)).minLeaf | none => 0,
    match (T.ternary w.1 w.2.1).subtreeAt w.2.2 with
      | some s => (s.map (·.gammaCoord)).minLeaf | none => 0]

@[simp]
theorem mLower_zero (T : KineticRangeTree3D) (w : KineticNode3D) :
    T.mLower w 0 =
      match T.primary.subtreeAt w.1 with | some s => (s.map (·.x)).minLeaf | none => 0 := by rfl

@[simp]
theorem mLower_one (T : KineticRangeTree3D) (w : KineticNode3D) :
    T.mLower w 1 =
      match (T.secondary w.1).subtreeAt w.2.1 with
      | some s => (s.map (·.y)).minLeaf | none => 0 := by rfl

@[simp]
theorem mLower_two (T : KineticRangeTree3D) (w : KineticNode3D) :
    T.mLower w 2 =
      match (T.ternary w.1 w.2.1).subtreeAt w.2.2 with
      | some s => (s.map (·.gammaCoord)).minLeaf | none => 0 := by rfl

/-- Upper bounding query point `m̄_z = (max_x P_{u'}, max_y P_{v'}, max_γ P_z)` associated with a
kinetic tournament node `z = (u', v', k')` (`main.tex:512-514`). -/
def mUpper (T : KineticRangeTree3D) (z : KineticNode3D) : Fin 3 → ℝ :=
  ![match T.primary.subtreeAt z.1 with | some s => (s.map (·.x)).maxLeaf | none => 0,
    match (T.secondary z.1).subtreeAt z.2.1 with | some s => (s.map (·.y)).maxLeaf | none => 0,
    match (T.ternary z.1 z.2.1).subtreeAt z.2.2 with
      | some s => (s.map (·.gammaCoord)).maxLeaf | none => 0]

@[simp]
theorem mUpper_zero (T : KineticRangeTree3D) (z : KineticNode3D) :
    T.mUpper z 0 =
      match T.primary.subtreeAt z.1 with | some s => (s.map (·.x)).maxLeaf | none => 0 := by rfl

@[simp]
theorem mUpper_one (T : KineticRangeTree3D) (z : KineticNode3D) :
    T.mUpper z 1 =
      match (T.secondary z.1).subtreeAt z.2.1 with
      | some s => (s.map (·.y)).maxLeaf | none => 0 := by rfl

@[simp]
theorem mUpper_two (T : KineticRangeTree3D) (z : KineticNode3D) :
    T.mUpper z 2 =
      match (T.ternary z.1 z.2.1).subtreeAt z.2.2 with
      | some s => (s.map (·.gammaCoord)).maxLeaf | none => 0 := by rfl

/-- Canonical embedding of `KineticRangeTree3D` into Section 4's `RangeTree 2` via `squareKey3D`. -/
def toRangeTree (T : KineticRangeTree3D) : RangeTree 2 :=
  RangeTree.layer (T.primary.map squareKey3D) (fun u ↦
    RangeTree.layer ((T.secondary u).map (fun p ↦ Fin.tail (squareKey3D p))) (fun v ↦
      RangeTree.base ((T.ternary u v).map (fun p ↦ Fin.tail (Fin.tail (squareKey3D p))))))

theorem toRangeTree_leafCount (T : KineticRangeTree3D) :
    T.toRangeTree.leafCount = T.primary.leafCount := by
  simp [toRangeTree]

theorem leafTree_map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (t : LeafTree α) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr => simp [ihl, ihr]

theorem toRangeTree_isValid {T : KineticRangeTree3D} (hT : T.IsValid) :
    T.toRangeTree.IsValid (1 / 4) := by
  have hcomp0 : (T.primary.map squareKey3D).map (· 0) = T.primary.map (·.x) := by
    rw [leafTree_map_comp]; rfl
  unfold toRangeTree
  rw [RangeTree.isValid_layer_iff]
  refine ⟨by rw [hcomp0]; exact hT.1,
    LeafTree.isBBAlpha_map _ ((isBBQuarter_iff_isBBAlpha _).mp hT.2.1), ?_⟩
  intro u subU hsubU
  rw [LeafTree.subtreeAt_map] at hsubU
  cases hu : T.primary.subtreeAt u with
  | none => simp [hu] at hsubU
  | some sU =>
    rw [hu, Option.map_some, Option.some.injEq] at hsubU
    subst hsubU
    have hsec := hT.2.2.1 u sU hu
    have hcomp1 :
        ((T.secondary u).map (fun p ↦ Fin.tail (squareKey3D p))).map (· 0) =
          (T.secondary u).map (·.y) := by
      rw [leafTree_map_comp]; rfl
    rw [RangeTree.isValid_layer_iff]
    refine ⟨⟨by rw [hcomp1]; exact hsec.1,
      LeafTree.isBBAlpha_map _ ((isBBQuarter_iff_isBBAlpha _).mp hsec.2.1), ?_⟩, ?_⟩
    · intro v subV hsubV
      rw [LeafTree.subtreeAt_map] at hsubV
      cases hv : (T.secondary u).subtreeAt v with
      | none => simp [hv] at hsubV
      | some sV =>
        rw [hv, Option.map_some, Option.some.injEq] at hsubV
        subst hsubV
        have hter := hT.2.2.2 u sU hu v sV hv
        have hcomp2 :
            ((T.ternary u v).map (fun p ↦ Fin.tail (Fin.tail (squareKey3D p)))).map (· 0) =
              (T.ternary u v).map (·.gammaCoord) := by
          rw [leafTree_map_comp]; rfl
        rw [RangeTree.isValid_base_iff]
        refine ⟨⟨by rw [hcomp2]; exact hter.1,
          LeafTree.isBBAlpha_map _ ((isBBQuarter_iff_isBBAlpha _).mp hter.2.1)⟩, ?_⟩
        simp only [RangeTree.pointList_base, LeafTree.toList_map, List.map_map]
        exact hter.2.2.map _
    · simp only [RangeTree.pointList_layer, LeafTree.toList_map, List.map_map]
      exact hsec.2.2.map _

theorem height_le_three_mul_logBound {α : Type*} {t : LeafTree α} (hb : t.IsBBQuarter) :
    t.height ≤ 3 * logBound t.leafCount := by
  have h1 := isBBQuarter_height_le_log hb
  rw [logBound_eq]; omega

/-- Total number of kinetic tournament nodes in a valid 3-layer `BB[1/4]` tree is
`O(n log² n)` (`main.tex:678-680`). -/
theorem allNodes_card_le {T : KineticRangeTree3D} (hT : T.IsValid) :
    T.allNodes.card ≤ 18 * T.primary.leafCount * (logBound T.primary.leafCount) ^ 2 := by
  classical
  set n := T.primary.leafCount
  set L := logBound n
  have hH1 : T.primary.height ≤ 3 * L := height_le_three_mul_logBound hT.2.1
  have hsubU_le : ∀ u subU, T.primary.subtreeAt u = some subU → subU.leafCount ≤ n := fun u subU h ↦
    leafCount_le_of_prefix (subtreeAt_nil T.primary) h List.nil_prefix
  have hsec_cnt : ∀ u subU, T.primary.subtreeAt u = some subU →
      (T.secondary u).leafCount = subU.leafCount := fun u subU h ↦ by
    rw [← (T.secondary u).toList_length, (hT.2.2.1 u subU h).2.2.length_eq, subU.toList_length]
  have hter_cnt : ∀ u subU, T.primary.subtreeAt u = some subU →
      ∀ v subV, (T.secondary u).subtreeAt v = some subV →
        (T.ternary u v).leafCount = subV.leafCount := fun u subU hu v subV hv ↦ by
    rw [← (T.ternary u v).toList_length, (hT.2.2.2 u subU hu v subV hv).2.2.length_eq,
      subV.toList_length]
  have hinner : ∀ u ∈ T.primary.paths.toFinset,
      ((T.secondary u).paths.toFinset.biUnion (fun v ↦
        (T.ternary u v).paths.toFinset.image (fun k ↦ (u, v, k)))).card ≤
        6 * L * (match T.primary.subtreeAt u with | some s => s.leafCount | none => 0) := by
    intro u hu
    obtain ⟨subU, hsubU⟩ := Option.isSome_iff_exists.mp
      ((mem_paths_iff T.primary u).mp (List.mem_toFinset.mp hu))
    have hsec := hT.2.2.1 u subU hsubU
    have hH2 : (T.secondary u).height ≤ 3 * L :=
      le_trans (height_le_three_mul_logBound hsec.2.1)
        (Nat.mul_le_mul_left 3
          (logBound_mono (by rw [hsec_cnt u subU hsubU]; exact hsubU_le u subU hsubU)))
    have hrowV : ∀ v ∈ (T.secondary u).paths.toFinset,
        ((T.ternary u v).paths.toFinset.image (fun k ↦ (u, v, k))).card ≤
          2 * (match (T.secondary u).subtreeAt v with | some s => s.leafCount | none => 0) := by
      intro v hv
      obtain ⟨subV, hsubV⟩ := Option.isSome_iff_exists.mp
        ((mem_paths_iff (T.secondary u) v).mp (List.mem_toFinset.mp hv))
      have hnc := (T.ternary u v).nodeCount_eq_two_mul_leafCount_sub_one
      have hcard_k : ((T.ternary u v).paths.toFinset.image (fun k ↦ (u, v, k))).card ≤
          (T.ternary u v).nodeCount := by
        calc
          _ ≤ (T.ternary u v).paths.toFinset.card := Finset.card_image_le
          _ = (T.ternary u v).nodeCount := by
              rw [List.toFinset_card_of_nodup (T.ternary u v).paths_nodup,
                (T.ternary u v).paths_length]
      have h1 := (T.ternary u v).one_le_leafCount
      have hc := hter_cnt u subU hsubU v subV hsubV
      rw [hsubV]; dsimp only; omega
    have hsumV : (∑ v ∈ (T.secondary u).paths.toFinset,
        match (T.secondary u).subtreeAt v with | some s => s.leafCount | none => 0) ≤
        (T.secondary u).height * subU.leafCount := by
      have hs := sum_leafCount_paths_le (T.secondary u)
      rw [hsec_cnt u subU hsubU] at hs
      convert hs; cases (T.secondary u).subtreeAt _ <;> rfl
    rw [hsubU]
    calc
      ((T.secondary u).paths.toFinset.biUnion (fun v ↦
          (T.ternary u v).paths.toFinset.image (fun k ↦ (u, v, k)))).card
          ≤ ∑ v ∈ (T.secondary u).paths.toFinset,
              ((T.ternary u v).paths.toFinset.image (fun k ↦ (u, v, k))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ v ∈ (T.secondary u).paths.toFinset,
            2 * (match (T.secondary u).subtreeAt v with | some s => s.leafCount | none => 0) :=
            Finset.sum_le_sum hrowV
      _ = 2 * ∑ v ∈ (T.secondary u).paths.toFinset,
            (match (T.secondary u).subtreeAt v with | some s => s.leafCount | none => 0) :=
            (Finset.mul_sum ..).symm
      _ ≤ 2 * ((3 * L) * subU.leafCount) :=
            Nat.mul_le_mul_left 2 (le_trans hsumV (Nat.mul_le_mul_right _ hH2))
      _ = 6 * L * subU.leafCount := by ring
  have hsumU : (∑ u ∈ T.primary.paths.toFinset,
      match T.primary.subtreeAt u with | some s => s.leafCount | none => 0) ≤
      (3 * L) * n := by
    have hs := sum_leafCount_paths_le T.primary
    have hle := le_trans hs (Nat.mul_le_mul_right n hH1)
    convert hle; cases T.primary.subtreeAt _ <;> rfl
  calc
    T.allNodes.card
        ≤ ∑ u ∈ T.primary.paths.toFinset,
            ((T.secondary u).paths.toFinset.biUnion (fun v ↦
              (T.ternary u v).paths.toFinset.image (fun k ↦ (u, v, k)))).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ u ∈ T.primary.paths.toFinset,
          6 * L * (match T.primary.subtreeAt u with | some s => s.leafCount | none => 0) :=
          Finset.sum_le_sum hinner
    _ = 6 * L * ∑ u ∈ T.primary.paths.toFinset,
          (match T.primary.subtreeAt u with | some s => s.leafCount | none => 0) :=
          (Finset.mul_sum ..).symm
    _ ≤ 6 * L * ((3 * L) * n) := Nat.mul_le_mul_left _ hsumU
    _ = 18 * n * L ^ 2 := by ring

end KineticRangeTree3D

/-! ### Constructive Balanced Builder `buildKineticRangeTree3D` -/

/-- Build a balanced 1D `BB[1/4]` tree on a nonempty list of squares sorted by `key`. -/
noncomputable def buildBalancedBy (key : GrowingSquare → ℝ)
    (ps : List GrowingSquare) (hne : ps ≠ []) : LeafTree GrowingSquare :=
  buildBalanced (ps.mergeSort (fun a b ↦ decide (key a ≤ key b))) (fun h ↦
    hne (List.eq_nil_of_length_eq_zero
      ((List.mergeSort_perm ps _).length_eq.symm.trans (by rw [h]; rfl))))

theorem buildBalancedBy_toList_perm (key : GrowingSquare → ℝ)
    (ps : List GrowingSquare) (hne : ps ≠ []) :
    (buildBalancedBy key ps hne).toList.Perm ps := by
  unfold buildBalancedBy
  rw [buildBalanced_toList]
  exact List.mergeSort_perm ps _

theorem buildBalancedBy_isBBQuarter (key : GrowingSquare → ℝ)
    (ps : List GrowingSquare) (hne : ps ≠ []) :
    (buildBalancedBy key ps hne).IsBBQuarter := by
  unfold buildBalancedBy
  exact buildBalanced_isBBQuarter _ _

theorem buildBalancedBy_imbalancePotential (key : GrowingSquare → ℝ)
    (ps : List GrowingSquare) (hne : ps ≠ []) :
    (buildBalancedBy key ps hne).imbalancePotential = 0 := by
  unfold buildBalancedBy
  exact buildBalanced_imbalancePotential _ _

private theorem isBST_map_of_pairwise {key : GrowingSquare → ℝ} (t : LeafTree GrowingSquare)
    (hpw : (t.toList.map key).Pairwise (· < ·)) : (t.map key).IsBST := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    rw [toList_node, List.map_append, List.pairwise_append] at hpw
    rw [LeafTree.map_node, isBST_node_iff]
    refine ⟨ihl hpw.1, ihr hpw.2.1, ?_⟩
    exact hpw.2.2 (l.map key).maxLeaf (by rw [← LeafTree.toList_map]; exact maxLeaf_mem _)
      (r.map key).minLeaf (by rw [← LeafTree.toList_map]; exact minLeaf_mem _)

theorem buildBalancedBy_isBST (key : GrowingSquare → ℝ)
    (ps : List GrowingSquare) (hne : ps ≠ [])
    (huniq : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → key p ≠ key q) (hnd : ps.Nodup) :
    ((buildBalancedBy key ps hne).map key).IsBST := by
  apply isBST_map_of_pairwise
  unfold buildBalancedBy
  rw [buildBalanced_toList]
  let ys := ps.mergeSort (fun a b ↦ decide (key a ≤ key b))
  have hperm : ys.Perm ps := List.mergeSort_perm _ _
  have hnd' : ys.Nodup := hperm.nodup_iff.mpr hnd
  have hpw_le : ys.Pairwise (fun a b ↦ key a ≤ key b) := by
    have h1 := List.pairwise_mergeSort (le := fun a b : GrowingSquare ↦ decide (key a ≤ key b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) ps
    exact h1.imp (fun h ↦ of_decide_eq_true h)
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  rw [List.pairwise_iff_getElem] at hpw_le
  intro i j hi hj hij
  have hle := hpw_le i j hi hj hij
  have hne_el : ys[i] ≠ ys[j] := fun h ↦ by
    have hinj := List.nodup_iff_injective_getElem.mp hnd'
    have := hinj (a₁ := (⟨i, hi⟩ : Fin ys.length)) (a₂ := (⟨j, hj⟩ : Fin ys.length)) h
    simp only [Fin.mk.injEq] at this; omega
  exact lt_of_le_of_ne hle
    (huniq _ (hperm.mem_iff.mp (List.getElem_mem hi))
      _ (hperm.mem_iff.mp (List.getElem_mem hj)) hne_el)

/-- Constructively build a perfectly balanced valid 3-layer `BB[1/4]` kinetic range tree from any
nonempty list `ps` of growing squares. -/
noncomputable def buildKineticRangeTree3D (ps : List GrowingSquare) (hne : ps ≠ []) :
    KineticRangeTree3D :=
  let prim := buildBalancedBy (·.x) ps hne
  let sec (u : NodePath) : LeafTree GrowingSquare :=
    match prim.subtreeAt u with
    | some subU => buildBalancedBy (·.y) subU.toList subU.toList_ne_nil
    | none => buildBalancedBy (·.y) ps hne
  let ter (u v : NodePath) : LeafTree GrowingSquare :=
    match (sec u).subtreeAt v with
    | some subV => buildBalancedBy (·.gammaCoord) subV.toList subV.toList_ne_nil
    | none => buildBalancedBy (·.gammaCoord) ps hne
  ⟨prim, sec, ter⟩

theorem buildKineticRangeTree3D_toList_perm (ps : List GrowingSquare) (hne : ps ≠ []) :
    (buildKineticRangeTree3D ps hne).primary.toList.Perm ps :=
  buildBalancedBy_toList_perm (·.x) ps hne

theorem buildKineticRangeTree3D_isValid {ps : List GrowingSquare} (hne : ps ≠ [])
    {P : Finset GrowingSquare} (hP : ps.Perm P.toList) (hgp : GeneralPosition P) :
    (buildKineticRangeTree3D ps hne).IsValid := by
  have hnd : ps.Nodup := hP.nodup_iff.mpr P.nodup_toList
  have hmemP : ∀ p ∈ ps, p ∈ P := fun p hp ↦ Finset.mem_toList.mp (hP.mem_iff.mp hp)
  have hx : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → p.x ≠ q.x := fun p hp q hq hne' ↦
    (hgp p (hmemP p hp) q (hmemP q hq) hne').1
  have hy : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → p.y ≠ q.y := fun p hp q hq hne' ↦
    (hgp p (hmemP p hp) q (hmemP q hq) hne').2.1
  have hg : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → p.gammaCoord ≠ q.gammaCoord := fun p hp q hq hne' ↦
    (hgp p (hmemP p hp) q (hmemP q hq) hne').2.2
  have hprim_perm := buildBalancedBy_toList_perm (·.x) ps hne
  have hprim_nd : (buildBalancedBy (·.x) ps hne).toList.Nodup := hprim_perm.nodup_iff.mpr hnd
  have hsub_nd : ∀ {t sub : LeafTree GrowingSquare} {u : NodePath},
      t.toList.Nodup → t.subtreeAt u = some sub → sub.toList.Nodup := by
    intro t sub u hndT hsub
    induction t generalizing u with
    | leaf a =>
      cases u with
      | nil => simp only [subtreeAt_nil, Option.some.injEq] at hsub; subst hsub; exact hndT
      | cons _ _ => simp at hsub
    | node l r ihl ihr =>
      rw [toList_node, List.nodup_append] at hndT
      cases u with
      | nil =>
        simp only [subtreeAt_nil, Option.some.injEq] at hsub; subst hsub
        rw [toList_node, List.nodup_append]; exact hndT
      | cons d rest =>
        cases d
        · rw [subtreeAt_node_false] at hsub; exact ihl hndT.1 hsub
        · rw [subtreeAt_node_true] at hsub; exact ihr hndT.2.1 hsub
  refine ⟨buildBalancedBy_isBST (·.x) ps hne hx hnd, buildBalancedBy_isBBQuarter (·.x) ps hne,
    ?_, ?_⟩
  · intro u subU hsubU
    dsimp only [buildKineticRangeTree3D] at hsubU ⊢
    rw [hsubU]
    have hU_mem : ∀ p ∈ subU.toList, p ∈ ps := fun p hp ↦
      hprim_perm.mem_iff.mp (mem_toList_of_subtreeAt hsubU hp)
    exact ⟨buildBalancedBy_isBST (·.y) subU.toList subU.toList_ne_nil
        (fun p hp q hq hne' ↦ hy p (hU_mem p hp) q (hU_mem q hq) hne')
        (hsub_nd hprim_nd hsubU),
      buildBalancedBy_isBBQuarter (·.y) subU.toList subU.toList_ne_nil,
      buildBalancedBy_toList_perm (·.y) subU.toList subU.toList_ne_nil⟩
  · intro u subU hsubU v subV hsubV
    dsimp only [buildKineticRangeTree3D] at hsubU hsubV ⊢
    rw [hsubU] at hsubV ⊢
    rw [hsubV]
    have hsec_perm := buildBalancedBy_toList_perm (·.y) subU.toList subU.toList_ne_nil
    have hsec_nd : (buildBalancedBy (·.y) subU.toList subU.toList_ne_nil).toList.Nodup :=
      hsec_perm.nodup_iff.mpr (hsub_nd hprim_nd hsubU)
    have hV_mem : ∀ p ∈ subV.toList, p ∈ ps := fun p hp ↦
      hprim_perm.mem_iff.mp (mem_toList_of_subtreeAt hsubU
        (hsec_perm.mem_iff.mp (mem_toList_of_subtreeAt hsubV hp)))
    exact ⟨buildBalancedBy_isBST (·.gammaCoord) subV.toList subV.toList_ne_nil
        (fun p hp q hq hne' ↦ hg p (hV_mem p hp) q (hV_mem q hq) hne')
        (hsub_nd hsec_nd hsubV),
      buildBalancedBy_isBBQuarter (·.gammaCoord) subV.toList subV.toList_ne_nil,
      buildBalancedBy_toList_perm (·.gammaCoord) subV.toList subV.toList_ne_nil⟩

/-! ### Canonical Covers `Q^L`, `Q^R`, Strict Linking Certificates, and Locality (`lem:locality`) -/

/-- Strict 3D canonical cover `w ∈ Q^L(q)` representing `P ∩ ((q₀, ∞) × (q₁, ∞) × (q₂, ∞))`
(open-interval repair of `main.tex:480-520, 580-581`). -/
@[expose] def InQL (TL : KineticRangeTree3D) (q : Fin 3 → ℝ) (w : KineticNode3D) : Prop :=
  InCanonicalCover (TL.primary.map (·.x)) (Set.Ioi (q 0)) w.1 ∧
  InCanonicalCover ((TL.secondary w.1).map (·.y)) (Set.Ioi (q 1)) w.2.1 ∧
  InCanonicalCover ((TL.ternary w.1 w.2.1).map (·.gammaCoord)) (Set.Ioi (q 2)) w.2.2

/-- Strict 3D canonical cover `z ∈ Q^R(p)` representing `P ∩ ((-∞, p₀) × (-∞, p₁) × (-∞, p₂))`. -/
@[expose] def InQR (TR : KineticRangeTree3D) (p : Fin 3 → ℝ) (z : KineticNode3D) : Prop :=
  InCanonicalCover (TR.primary.map (·.x)) (Set.Iio (p 0)) z.1 ∧
  InCanonicalCover ((TR.secondary z.1).map (·.y)) (Set.Iio (p 1)) z.2.1 ∧
  InCanonicalCover ((TR.ternary z.1 z.2.1).map (·.gammaCoord)) (Set.Iio (p 2)) z.2.2

/-- Mutual strict linking certificate between `w ∈ T^L` and `z ∈ T^R`:
`w ∈ Q^L(m̄_z)` and `z ∈ Q^R(m_w)` (`main.tex:516-520`, open-interval repair). -/
@[expose] def HasLinkingCert (TL TR : KineticRangeTree3D) (w z : KineticNode3D) : Prop :=
  InQL TL (TR.mUpper z) w ∧ InQR TR (TL.mLower w) z

/-- Closed-interval 3D canonical cover `w ∈ Q^L_closed(q)` (`main.tex:580-581`, literal source). -/
@[expose] def InQLClosed (TL : KineticRangeTree3D) (q : Fin 3 → ℝ) (w : KineticNode3D) : Prop :=
  InCanonicalCover (TL.primary.map (·.x)) (Set.Ici (q 0)) w.1 ∧
  InCanonicalCover ((TL.secondary w.1).map (·.y)) (Set.Ici (q 1)) w.2.1 ∧
  InCanonicalCover ((TL.ternary w.1 w.2.1).map (·.gammaCoord)) (Set.Ici (q 2)) w.2.2

/-- Closed-interval 3D canonical cover `z ∈ Q^R_closed(p)` (`main.tex:580-581`, literal source). -/
@[expose] def InQRClosed (TR : KineticRangeTree3D) (p : Fin 3 → ℝ) (z : KineticNode3D) : Prop :=
  InCanonicalCover (TR.primary.map (·.x)) (Set.Iic (p 0)) z.1 ∧
  InCanonicalCover ((TR.secondary z.1).map (·.y)) (Set.Iic (p 1)) z.2.1 ∧
  InCanonicalCover ((TR.ternary z.1 z.2.1).map (·.gammaCoord)) (Set.Iic (p 2)) z.2.2

/-- Literal closed-interval linking predicate from `main.tex:580-581, 635-656`. -/
@[expose] def HasClosedLinkingCert (TL TR : KineticRangeTree3D) (w z : KineticNode3D) : Prop :=
  InQLClosed TL (TR.mUpper z) w ∧ InQRClosed TR (TL.mLower w) z

/-- Finite set of all strict linking certificates `(w, z)` between `TL` and `TR`. -/
noncomputable def linkingCerts (TL TR : KineticRangeTree3D) :
    Finset (KineticNode3D × KineticNode3D) := by
  classical
  exact (TL.allNodes ×ˢ TR.allNodes).filter (fun p ↦ HasLinkingCert TL TR p.1 p.2)

/-- Strict linking certificates involving a fixed node `w ∈ T^L`. -/
noncomputable def linkingCertsOfL (TL TR : KineticRangeTree3D) (w : KineticNode3D) :
    Finset KineticNode3D := by
  classical
  exact TR.allNodes.filter (fun z ↦ HasLinkingCert TL TR w z)

/-- Strict linking certificates involving a fixed node `z ∈ T^R`. -/
noncomputable def linkingCertsOfR (TL TR : KineticRangeTree3D) (z : KineticNode3D) :
    Finset KineticNode3D := by
  classical
  exact TL.allNodes.filter (fun w ↦ HasLinkingCert TL TR w z)

/-- All kinetic tournament nodes `w ∈ T^L` whose canonical subset `P_w` contains `p`. -/
noncomputable def nodesContaining (T : KineticRangeTree3D) (p : GrowingSquare) :
    Finset KineticNode3D := by
  classical
  exact T.allNodes.filter (fun w ↦ p ∈ T.nodeSubset w)

theorem hasLinkingCert_isValidNode {TL TR : KineticRangeTree3D} {w z : KineticNode3D}
    (h : HasLinkingCert TL TR w z) : TL.IsValidNode w ∧ TR.IsValidNode z := by
  obtain ⟨⟨⟨⟨s1, hs1, _⟩, _⟩, ⟨⟨s2, hs2, _⟩, _⟩, ⟨⟨s3, hs3, _⟩, _⟩⟩,
    ⟨⟨⟨r1, hr1, _⟩, _⟩, ⟨⟨r2, hr2, _⟩, _⟩, ⟨⟨r3, hr3, _⟩, _⟩⟩⟩ := h
  rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hs1 hs2 hs3 hr1 hr2 hr3
  rcases hs1 with ⟨_, h1, _⟩; rcases hs2 with ⟨_, h2, _⟩; rcases hs3 with ⟨_, h3, _⟩
  rcases hr1 with ⟨_, k1, _⟩; rcases hr2 with ⟨_, k2, _⟩; rcases hr3 with ⟨_, k3, _⟩
  exact ⟨⟨by simp [h1], by simp [h2], by simp [h3]⟩, ⟨by simp [k1], by simp [k2], by simp [k3]⟩⟩

theorem mem_linkingCerts_iff (TL TR : KineticRangeTree3D) (w z : KineticNode3D) :
    (w, z) ∈ linkingCerts TL TR ↔ HasLinkingCert TL TR w z := by
  classical
  simp only [linkingCerts, Finset.mem_filter, Finset.mem_product,
    KineticRangeTree3D.mem_allNodes_iff, and_iff_right_iff_imp]
  exact hasLinkingCert_isValidNode

/-- Exact coordinatewise characterization: `HasLinkingCert TL TR w z` holds iff `AreLinked1D`
holds simultaneously on the primary (`x`), secondary (`y`), and ternary (`γ`) layers. -/
theorem hasLinkingCert_iff_areLinked1D (TL TR : KineticRangeTree3D) (w z : KineticNode3D) :
    HasLinkingCert TL TR w z ↔
      AreLinked1D (TR.primary.map (·.x)) (TL.primary.map (·.x)) z.1 w.1 ∧
      AreLinked1D ((TR.secondary z.1).map (·.y)) ((TL.secondary w.1).map (·.y)) z.2.1 w.2.1 ∧
      AreLinked1D ((TR.ternary z.1 z.2.1).map (·.gammaCoord))
        ((TL.ternary w.1 w.2.1).map (·.gammaCoord)) z.2.2 w.2.2 := by
  constructor
  · intro h
    obtain ⟨hw, hz⟩ := hasLinkingCert_isValidNode h
    obtain ⟨sU, hsU⟩ := Option.isSome_iff_exists.mp hw.1
    obtain ⟨sV, hsV⟩ := Option.isSome_iff_exists.mp hw.2.1
    obtain ⟨sK, hsK⟩ := Option.isSome_iff_exists.mp hw.2.2
    obtain ⟨rU, hrU⟩ := Option.isSome_iff_exists.mp hz.1
    obtain ⟨rV, hrV⟩ := Option.isSome_iff_exists.mp hz.2.1
    obtain ⟨rK, hrK⟩ := Option.isSome_iff_exists.mp hz.2.2
    rcases h with ⟨⟨h1L, h2L, h3L⟩, ⟨h1R, h2R, h3R⟩⟩
    simp only [KineticRangeTree3D.mUpper, KineticRangeTree3D.mLower, hsU, hsV, hsK, hrU, hrV, hrK,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h1L h2L h3L h1R h2R h3R
    refine ⟨⟨rU.map (·.x), sU.map (·.x),
        by rw [LeafTree.subtreeAt_map, hrU]; rfl, by rw [LeafTree.subtreeAt_map, hsU]; rfl,
        h1L, h1R⟩,
      ⟨rV.map (·.y), sV.map (·.y),
        by rw [LeafTree.subtreeAt_map, hrV]; rfl, by rw [LeafTree.subtreeAt_map, hsV]; rfl,
        h2L, h2R⟩,
      ⟨rK.map (·.gammaCoord), sK.map (·.gammaCoord),
        by rw [LeafTree.subtreeAt_map, hrK]; rfl, by rw [LeafTree.subtreeAt_map, hsK]; rfl,
        h3L, h3R⟩⟩
  · rintro ⟨⟨rU, sU, hrU, hsU, h1L, h1R⟩, ⟨rV, sV, hrV, hsV, h2L, h2R⟩,
      ⟨rK, sK, hrK, hsK, h3L, h3R⟩⟩
    rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hrU hsU hrV hsV hrK hsK
    rcases hrU with ⟨rU', hrU', rfl⟩; rcases hsU with ⟨sU', hsU', rfl⟩
    rcases hrV with ⟨rV', hrV', rfl⟩; rcases hsV with ⟨sV', hsV', rfl⟩
    rcases hrK with ⟨rK', hrK', rfl⟩; rcases hsK with ⟨sK', hsK', rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      simpa only [KineticRangeTree3D.mUpper, KineticRangeTree3D.mLower, hrU', hsU', hrV', hsV',
        hrK', hsK', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]

/-- **Exact Space Correspondence (`main.tex:683-686, 907`)**: the number of strict linking
certificates between `TL` and `TR` equals `RangeTree.numLinks TR.toRangeTree TL.toRangeTree`. -/
theorem linkingCerts_card_eq_rangeTree_numLinks (TL TR : KineticRangeTree3D) :
    (linkingCerts TL TR).card = TR.toRangeTree.numLinks TL.toRangeTree := by
  classical
  have hcomp0 : ∀ T : KineticRangeTree3D,
      (T.primary.map squareKey3D).map (· 0) = T.primary.map (·.x) := fun T ↦ by
    rw [KineticRangeTree3D.leafTree_map_comp]; rfl
  have hcomp1 : ∀ (T : KineticRangeTree3D) (u : NodePath),
      ((T.secondary u).map (fun p ↦ Fin.tail (squareKey3D p))).map (· 0) =
        (T.secondary u).map (·.y) := fun T u ↦ by
    rw [KineticRangeTree3D.leafTree_map_comp]; rfl
  have hcomp2 : ∀ (T : KineticRangeTree3D) (u v : NodePath),
      ((T.ternary u v).map (fun p ↦ Fin.tail (Fin.tail (squareKey3D p)))).map (· 0) =
        (T.ternary u v).map (·.gammaCoord) := fun T u v ↦ by
    rw [KineticRangeTree3D.leafTree_map_comp]; rfl
  -- Expand `RangeTree.numLinks` across the 3 layers!
  have hnum : TR.toRangeTree.numLinks TL.toRangeTree =
      ∑ u' ∈ TR.primary.paths.toFinset, ∑ u ∈ TL.primary.paths.toFinset,
        if AreLinked1D (TR.primary.map (·.x)) (TL.primary.map (·.x)) u' u then
          ∑ v' ∈ (TR.secondary u').paths.toFinset, ∑ v ∈ (TL.secondary u).paths.toFinset,
            if AreLinked1D ((TR.secondary u').map (·.y)) ((TL.secondary u).map (·.y)) v' v then
              ∑ k' ∈ (TR.ternary u' v').paths.toFinset, ∑ k ∈ (TL.ternary u v).paths.toFinset,
                if AreLinked1D ((TR.ternary u' v').map (·.gammaCoord))
                    ((TL.ternary u v).map (·.gammaCoord)) k' k then 1 else 0
            else 0
        else 0 := by
    simp only [KineticRangeTree3D.toRangeTree, RangeTree.numLinks_layer, RangeTree.numLinks_base,
      LeafTree.paths_map, hcomp0, hcomp1, hcomp2]
    refine Finset.sum_congr (by ext x; simp) (fun u' _ ↦
      Finset.sum_congr (by ext x; simp) (fun u _ ↦ ?_))
    split_ifs with h1
    · refine Finset.sum_congr (by ext x; simp) (fun v' _ ↦
        Finset.sum_congr (by ext x; simp) (fun v _ ↦ ?_))
      split_ifs with h2
      · rw [numLinks1D_eq]
        set tR := (TR.ternary u' v').map (·.gammaCoord)
        set tL := (TL.ternary u v).map (·.gammaCoord)
        have hcard_eq : (links1D tR tL).card =
            ∑ k' ∈ (TR.ternary u' v').paths.toFinset, ∑ k ∈ (TL.ternary u v).paths.toFinset,
              if AreLinked1D tR tL k' k then 1 else 0 := by
          have h1' : (links1D tR tL).card =
              ∑ p ∈ (TR.ternary u' v').paths.toFinset ×ˢ (TL.ternary u v).paths.toFinset,
                if AreLinked1D tR tL p.1 p.2 then 1 else 0 := by
            rw [← Finset.card_filter]
            congr 1; ext ⟨a, b⟩
            simp only [mem_links1D_iff, Finset.mem_filter, Finset.mem_product, List.mem_toFinset,
              mem_paths_iff]
            exact (and_iff_right_iff_imp.mpr (fun ⟨sR, sL, hr, hl, _, _⟩ ↦ by
              rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hr hl
              rcases hr with ⟨_, hr', _⟩; rcases hl with ⟨_, hl', _⟩
              exact ⟨by simp [hr'], by simp [hl']⟩)).symm
          rw [h1', Finset.sum_product]
        exact hcard_eq
      · rfl
    · rfl
  rw [hnum]
  have hcert_eq : (linkingCerts TL TR).card =
      ∑ p ∈ TL.allNodes ×ˢ TR.allNodes, if HasLinkingCert TL TR p.1 p.2 then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1
  rw [hcert_eq, Finset.sum_product_right]
  have hsum_nodes : ∀ (T : KineticRangeTree3D) (f : KineticNode3D → ℕ),
      ∑ w ∈ T.allNodes, f w =
        ∑ u ∈ T.primary.paths.toFinset,
          ∑ v ∈ (T.secondary u).paths.toFinset,
            ∑ k ∈ (T.ternary u v).paths.toFinset, f (u, v, k) := by
    intro T f
    unfold KineticRangeTree3D.allNodes
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr (by ext x; simp) (fun u _ ↦ ?_)
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr (by ext x; simp) (fun v _ ↦ ?_)
        rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ by cases h; rfl)]
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        cases hEq; exact hne rfl
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, hEq⟩
      cases hEq; exact hne rfl
  rw [hsum_nodes TR]
  refine Finset.sum_congr rfl (fun u' _ ↦ ?_)
  have hswap : (∑ v' ∈ (TR.secondary u').paths.toFinset,
      ∑ k' ∈ (TR.ternary u' v').paths.toFinset,
        ∑ w ∈ TL.allNodes, if HasLinkingCert TL TR w (u', v', k') then 1 else 0) =
      ∑ u ∈ TL.primary.paths.toFinset,
        ∑ v' ∈ (TR.secondary u').paths.toFinset,
          ∑ v ∈ (TL.secondary u).paths.toFinset,
            ∑ k' ∈ (TR.ternary u' v').paths.toFinset,
              ∑ k ∈ (TL.ternary u v).paths.toFinset,
                if HasLinkingCert TL TR (u, v, k) (u', v', k') then 1 else 0 := by
    simp_rw [hsum_nodes TL]
    trans ∑ v' ∈ (TR.secondary u').paths.toFinset,
        ∑ u ∈ TL.primary.paths.toFinset,
          ∑ v ∈ (TL.secondary u).paths.toFinset,
            ∑ k' ∈ (TR.ternary u' v').paths.toFinset,
              ∑ k ∈ (TL.ternary u v).paths.toFinset,
                if HasLinkingCert TL TR (u, v, k) (u', v', k') then 1 else 0
    · refine Finset.sum_congr rfl (fun v' _ ↦ ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ ↦ ?_)
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl (fun u _ ↦ ?_)
  split_ifs with h1
  · refine Finset.sum_congr rfl (fun v' _ ↦ Finset.sum_congr rfl (fun v _ ↦ ?_))
    split_ifs with h2
    · refine Finset.sum_congr rfl (fun k' _ ↦ Finset.sum_congr rfl (fun k _ ↦ ?_))
      simp only [hasLinkingCert_iff_areLinked1D, h1, h2, true_and]
    · exact Finset.sum_eq_zero (fun k' _ ↦ Finset.sum_eq_zero (fun k _ ↦ by
        simp only [hasLinkingCert_iff_areLinked1D, h2, false_and, and_false, ↓reduceIte]))
  · exact Finset.sum_eq_zero (fun v' _ ↦ Finset.sum_eq_zero (fun v _ ↦
      Finset.sum_eq_zero (fun k' _ ↦ Finset.sum_eq_zero (fun k _ ↦ by
        simp only [hasLinkingCert_iff_areLinked1D, h1, false_and, ↓reduceIte]))))

/-- **Improved Space Bound (`main.tex:683-686`, combining Section 3.1 with Theorem 17)**:
The total number of tree nodes and linking certificates in the kinetic structure on `n` squares
is `O(n (log n log log n)^2)`. -/
theorem kineticStructure_space_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (TL TR : KineticRangeTree3D),
      TL.IsValid → TR.IsValid → TL.primary.leafCount = TR.primary.leafCount →
      ((TL.allNodes.card + TR.allNodes.card + (linkingCerts TL TR).card : ℕ) : ℝ) ≤
        C * (TL.primary.leafCount : ℝ) *
          ((logBound TL.primary.leafCount : ℝ) *
           (logLogBound TL.primary.leafCount : ℝ)) ^ 2 := by
  obtain ⟨C4, hC4_pos, h4⟩ := theorem_link_count_nd (α_bal := 1 / 4) (by norm_num) (by norm_num) 2
  refine ⟨C4 + 36, by positivity, fun TL TR hTL hTR hEq ↦ ?_⟩
  set n := TL.primary.leafCount
  have h1 := h4 TR.toRangeTree TL.toRangeTree (TR.toRangeTree_isValid hTR)
    (TL.toRangeTree_isValid hTL)
    (by simp only [KineticRangeTree3D.toRangeTree_leafCount]; exact le_of_eq hEq)
  rw [← linkingCerts_card_eq_rangeTree_numLinks] at h1
  simp only [KineticRangeTree3D.toRangeTree_leafCount, ← hEq] at h1
  have hnodesL : (TL.allNodes.card : ℝ) ≤ 18 * (n : ℝ) * (logBound n : ℝ) ^ 2 := by
    exact_mod_cast TL.allNodes_card_le hTL
  have hnodesR : (TR.allNodes.card : ℝ) ≤ 18 * (n : ℝ) * (logBound n : ℝ) ^ 2 := by
    have := TR.allNodes_card_le hTR
    rw [← hEq] at this
    exact_mod_cast this
  have hLL1 : (1 : ℝ) ≤ (logLogBound n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (logLogBound n : ℝ) := by exact_mod_cast two_le_logLogBound n
    nlinarith
  have hL2_nn : (0 : ℝ) ≤ (n : ℝ) * (logBound n : ℝ) ^ 2 := by positivity
  have hmul_le : (n : ℝ) * (logBound n : ℝ) ^ 2 ≤
      (n : ℝ) * ((logBound n : ℝ) * (logLogBound n : ℝ)) ^ 2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hLL1 hL2_nn]
  push_cast
  nlinarith

theorem hasLinkingCert_iff_canonicalCovers (TL TR : KineticRangeTree3D) (w z : KineticNode3D) :
    HasLinkingCert TL TR w z ↔
      InCanonicalCover (TL.primary.map (·.x)) (Set.Ioi (TR.mUpper z 0)) w.1 ∧
      InCanonicalCover ((TL.secondary w.1).map (·.y)) (Set.Ioi (TR.mUpper z 1)) w.2.1 ∧
      InCanonicalCover ((TL.ternary w.1 w.2.1).map (·.gammaCoord))
        (Set.Ioi (TR.mUpper z 2)) w.2.2 ∧
      InCanonicalCover (TR.primary.map (·.x)) (Set.Iio (TL.mLower w 0)) z.1 ∧
      InCanonicalCover ((TR.secondary z.1).map (·.y)) (Set.Iio (TL.mLower w 1)) z.2.1 ∧
      InCanonicalCover ((TR.ternary z.1 z.2.1).map (·.gammaCoord))
        (Set.Iio (TL.mLower w 2)) z.2.2 := by
  simp only [HasLinkingCert, InQL, InQR, and_assoc]

/-- Finite set of nodes in the strict 3D canonical cover `Q^L(q)`. -/
noncomputable def canonicalCoverNodesL (TL : KineticRangeTree3D) (q : Fin 3 → ℝ) :
    Finset KineticNode3D := by
  classical
  exact TL.allNodes.filter (fun w ↦ InQL TL q w)

/-- Finite set of nodes in the strict 3D canonical cover `Q^R(p)`. -/
noncomputable def canonicalCoverNodesR (TR : KineticRangeTree3D) (p : Fin 3 → ℝ) :
    Finset KineticNode3D := by
  classical
  exact TR.allNodes.filter (fun z ↦ InQR TR p z)

theorem mem_canonicalCoverNodesL_iff (TL : KineticRangeTree3D) (q : Fin 3 → ℝ) (w : KineticNode3D) :
    w ∈ canonicalCoverNodesL TL q ↔ TL.IsValidNode w ∧ InQL TL q w := by
  classical
  simp [canonicalCoverNodesL, KineticRangeTree3D.mem_allNodes_iff]

theorem mem_canonicalCoverNodesR_iff (TR : KineticRangeTree3D) (p : Fin 3 → ℝ) (z : KineticNode3D) :
    z ∈ canonicalCoverNodesR TR p ↔ TR.IsValidNode z ∧ InQR TR p z := by
  classical
  simp [canonicalCoverNodesR, KineticRangeTree3D.mem_allNodes_iff]

private theorem card_le_cube_of_biUnion {α β : Type*} [DecidableEq β]
    {S : Finset β} {S1 : Finset α} {f : α → Finset β} {B : ℕ}
    (hsub : S ⊆ S1.biUnion f) (hS1 : S1.card ≤ B) (hrow : ∀ u ∈ S1, (f u).card ≤ B * B) :
    S.card ≤ B * (B * B) := by
  calc
    S.card ≤ ∑ u ∈ S1, (f u).card := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S1, B * B := Finset.sum_le_sum hrow
    _ = S1.card * (B * B) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ B * (B * B) := Nat.mul_le_mul_right _ hS1

/-- Cardinality of a strict 3D canonical cover `Q^L(q)` is at most `27 * (logBound n)^3`. -/
theorem card_canonicalCoverNodesL_le {TL : KineticRangeTree3D} (hTL : TL.IsValid) (q : Fin 3 → ℝ) :
    (canonicalCoverNodesL TL q).card ≤ 27 * (logBound TL.primary.leafCount) ^ 3 := by
  classical
  set n := TL.primary.leafCount
  set L := logBound n
  set S1 := (TL.primary.map (·.x)).canonicalCoverFinset (Set.Ioi (q 0))
  have hS1 : S1.card ≤ 3 * L := by
    calc
      S1.card ≤ (TL.primary.map (·.x)).height :=
        canonicalCover_card_le_height hTL.1 (Or.inl (isUpwardClosed_Ioi _))
      _ = TL.primary.height := LeafTree.height_map _ _
      _ ≤ 3 * L := KineticRangeTree3D.height_le_three_mul_logBound hTL.2.1
  have hsub : canonicalCoverNodesL TL q ⊆
      S1.biUnion (fun u ↦
        (((TL.secondary u).map (·.y)).canonicalCoverFinset (Set.Ioi (q 1))).biUnion (fun v ↦
          (((TL.ternary u v).map (·.gammaCoord)).canonicalCoverFinset (Set.Ioi (q 2))).image
            (fun k ↦ (u, v, k)))) := by
    rintro ⟨u, v, k⟩ hmem
    rcases (mem_canonicalCoverNodesL_iff TL q (u, v, k)).mp hmem with ⟨_, h1, h2, h3⟩
    exact Finset.mem_biUnion.mpr ⟨u, (mem_canonicalCoverFinset_iff _ _ _).mpr h1,
      Finset.mem_biUnion.mpr ⟨v, (mem_canonicalCoverFinset_iff _ _ _).mpr h2,
        Finset.mem_image.mpr ⟨k, (mem_canonicalCoverFinset_iff _ _ _).mpr h3, rfl⟩⟩⟩
  have hrow1 : ∀ u ∈ S1,
      ((((TL.secondary u).map (·.y)).canonicalCoverFinset (Set.Ioi (q 1))).biUnion (fun v ↦
        (((TL.ternary u v).map (·.gammaCoord)).canonicalCoverFinset (Set.Ioi (q 2))).image
          (fun k ↦ (u, v, k)))).card ≤ (3 * L) * (3 * L) := by
    intro u hu
    have hcov1 := (mem_canonicalCoverFinset_iff _ _ _).mp hu
    obtain ⟨subUm, hsubUm, _⟩ := hcov1.1
    rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hsubUm
    rcases hsubUm with ⟨subU, hsubU, _⟩
    have hsec := hTL.2.2.1 u subU hsubU
    have hU_le : (TL.secondary u).leafCount ≤ n := by
      rw [← (TL.secondary u).toList_length, hsec.2.2.length_eq, subU.toList_length]
      exact leafCount_le_of_prefix (subtreeAt_nil TL.primary) hsubU List.nil_prefix
    have hS2 :
        (((TL.secondary u).map (·.y)).canonicalCoverFinset (Set.Ioi (q 1))).card ≤ 3 * L := by
      calc
        _ ≤ ((TL.secondary u).map (·.y)).height :=
          canonicalCover_card_le_height hsec.1 (Or.inl (isUpwardClosed_Ioi _))
        _ = (TL.secondary u).height := LeafTree.height_map _ _
        _ ≤ 3 * logBound (TL.secondary u).leafCount :=
          KineticRangeTree3D.height_le_three_mul_logBound hsec.2.1
        _ ≤ 3 * L := Nat.mul_le_mul_left 3 (logBound_mono hU_le)
    have hrow2 : ∀ v ∈ ((TL.secondary u).map (·.y)).canonicalCoverFinset (Set.Ioi (q 1)),
        ((((TL.ternary u v).map (·.gammaCoord)).canonicalCoverFinset (Set.Ioi (q 2))).image
          (fun k ↦ (u, v, k))).card ≤ 3 * L := by
      intro v hv
      have hcov2 := (mem_canonicalCoverFinset_iff _ _ _).mp hv
      obtain ⟨subVm, hsubVm, _⟩ := hcov2.1
      rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hsubVm
      rcases hsubVm with ⟨subV, hsubV, _⟩
      have hter := hTL.2.2.2 u subU hsubU v subV hsubV
      have hV_le : (TL.ternary u v).leafCount ≤ n := by
        rw [← (TL.ternary u v).toList_length, hter.2.2.length_eq, subV.toList_length]
        exact le_trans
          (leafCount_le_of_prefix (subtreeAt_nil (TL.secondary u)) hsubV List.nil_prefix) hU_le
      calc
        _ ≤ (((TL.ternary u v).map (·.gammaCoord)).canonicalCoverFinset (Set.Ioi (q 2))).card :=
          Finset.card_image_le
        _ ≤ ((TL.ternary u v).map (·.gammaCoord)).height :=
          canonicalCover_card_le_height hter.1 (Or.inl (isUpwardClosed_Ioi _))
        _ = (TL.ternary u v).height := LeafTree.height_map _ _
        _ ≤ 3 * logBound (TL.ternary u v).leafCount :=
          KineticRangeTree3D.height_le_three_mul_logBound hter.2.1
        _ ≤ 3 * L := Nat.mul_le_mul_left 3 (logBound_mono hV_le)
    calc
      _ ≤ ∑ v ∈ ((TL.secondary u).map (·.y)).canonicalCoverFinset (Set.Ioi (q 1)),
            ((((TL.ternary u v).map (·.gammaCoord)).canonicalCoverFinset (Set.Ioi (q 2))).image
              (fun k ↦ (u, v, k))).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ ((TL.secondary u).map (·.y)).canonicalCoverFinset (Set.Ioi (q 1)), 3 * L :=
            Finset.sum_le_sum hrow2
      _ = (((TL.secondary u).map (·.y)).canonicalCoverFinset (Set.Ioi (q 1))).card * (3 * L) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (3 * L) * (3 * L) := Nat.mul_le_mul_right _ hS2
  exact le_trans (card_le_cube_of_biUnion hsub hS1 hrow1) (by ring_nf; exact le_rfl)

/-- Cardinality of a strict 3D canonical cover `Q^R(p)` is at most `27 * (logBound n)^3`. -/
theorem card_canonicalCoverNodesR_le {TR : KineticRangeTree3D} (hTR : TR.IsValid) (p : Fin 3 → ℝ) :
    (canonicalCoverNodesR TR p).card ≤ 27 * (logBound TR.primary.leafCount) ^ 3 := by
  classical
  set n := TR.primary.leafCount
  set L := logBound n
  set S1 := (TR.primary.map (·.x)).canonicalCoverFinset (Set.Iio (p 0))
  have hS1 : S1.card ≤ 3 * L := by
    calc
      S1.card ≤ (TR.primary.map (·.x)).height :=
        canonicalCover_card_le_height hTR.1 (Or.inr (isDownwardClosed_Iio _))
      _ = TR.primary.height := LeafTree.height_map _ _
      _ ≤ 3 * L := KineticRangeTree3D.height_le_three_mul_logBound hTR.2.1
  have hsub : canonicalCoverNodesR TR p ⊆
      S1.biUnion (fun u ↦
        (((TR.secondary u).map (·.y)).canonicalCoverFinset (Set.Iio (p 1))).biUnion (fun v ↦
          (((TR.ternary u v).map (·.gammaCoord)).canonicalCoverFinset (Set.Iio (p 2))).image
            (fun k ↦ (u, v, k)))) := by
    rintro ⟨u, v, k⟩ hmem
    rcases (mem_canonicalCoverNodesR_iff TR p (u, v, k)).mp hmem with ⟨_, h1, h2, h3⟩
    exact Finset.mem_biUnion.mpr ⟨u, (mem_canonicalCoverFinset_iff _ _ _).mpr h1,
      Finset.mem_biUnion.mpr ⟨v, (mem_canonicalCoverFinset_iff _ _ _).mpr h2,
        Finset.mem_image.mpr ⟨k, (mem_canonicalCoverFinset_iff _ _ _).mpr h3, rfl⟩⟩⟩
  have hrow1 : ∀ u ∈ S1,
      ((((TR.secondary u).map (·.y)).canonicalCoverFinset (Set.Iio (p 1))).biUnion (fun v ↦
        (((TR.ternary u v).map (·.gammaCoord)).canonicalCoverFinset (Set.Iio (p 2))).image
          (fun k ↦ (u, v, k)))).card ≤ (3 * L) * (3 * L) := by
    intro u hu
    have hcov1 := (mem_canonicalCoverFinset_iff _ _ _).mp hu
    obtain ⟨subUm, hsubUm, _⟩ := hcov1.1
    rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hsubUm
    rcases hsubUm with ⟨subU, hsubU, _⟩
    have hsec := hTR.2.2.1 u subU hsubU
    have hU_le : (TR.secondary u).leafCount ≤ n := by
      rw [← (TR.secondary u).toList_length, hsec.2.2.length_eq, subU.toList_length]
      exact leafCount_le_of_prefix (subtreeAt_nil TR.primary) hsubU List.nil_prefix
    have hS2 :
        (((TR.secondary u).map (·.y)).canonicalCoverFinset (Set.Iio (p 1))).card ≤ 3 * L := by
      calc
        _ ≤ ((TR.secondary u).map (·.y)).height :=
          canonicalCover_card_le_height hsec.1 (Or.inr (isDownwardClosed_Iio _))
        _ = (TR.secondary u).height := LeafTree.height_map _ _
        _ ≤ 3 * logBound (TR.secondary u).leafCount :=
          KineticRangeTree3D.height_le_three_mul_logBound hsec.2.1
        _ ≤ 3 * L := Nat.mul_le_mul_left 3 (logBound_mono hU_le)
    have hrow2 : ∀ v ∈ ((TR.secondary u).map (·.y)).canonicalCoverFinset (Set.Iio (p 1)),
        ((((TR.ternary u v).map (·.gammaCoord)).canonicalCoverFinset (Set.Iio (p 2))).image
          (fun k ↦ (u, v, k))).card ≤ 3 * L := by
      intro v hv
      have hcov2 := (mem_canonicalCoverFinset_iff _ _ _).mp hv
      obtain ⟨subVm, hsubVm, _⟩ := hcov2.1
      rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hsubVm
      rcases hsubVm with ⟨subV, hsubV, _⟩
      have hter := hTR.2.2.2 u subU hsubU v subV hsubV
      have hV_le : (TR.ternary u v).leafCount ≤ n := by
        rw [← (TR.ternary u v).toList_length, hter.2.2.length_eq, subV.toList_length]
        exact le_trans
          (leafCount_le_of_prefix (subtreeAt_nil (TR.secondary u)) hsubV List.nil_prefix) hU_le
      calc
        _ ≤ (((TR.ternary u v).map (·.gammaCoord)).canonicalCoverFinset (Set.Iio (p 2))).card :=
          Finset.card_image_le
        _ ≤ ((TR.ternary u v).map (·.gammaCoord)).height :=
          canonicalCover_card_le_height hter.1 (Or.inr (isDownwardClosed_Iio _))
        _ = (TR.ternary u v).height := LeafTree.height_map _ _
        _ ≤ 3 * logBound (TR.ternary u v).leafCount :=
          KineticRangeTree3D.height_le_three_mul_logBound hter.2.1
        _ ≤ 3 * L := Nat.mul_le_mul_left 3 (logBound_mono hV_le)
    calc
      _ ≤ ∑ v ∈ ((TR.secondary u).map (·.y)).canonicalCoverFinset (Set.Iio (p 1)),
            ((((TR.ternary u v).map (·.gammaCoord)).canonicalCoverFinset (Set.Iio (p 2))).image
              (fun k ↦ (u, v, k))).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ ((TR.secondary u).map (·.y)).canonicalCoverFinset (Set.Iio (p 1)), 3 * L :=
            Finset.sum_le_sum hrow2
      _ = (((TR.secondary u).map (·.y)).canonicalCoverFinset (Set.Iio (p 1))).card * (3 * L) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (3 * L) * (3 * L) := Nat.mul_le_mul_right _ hS2
  exact le_trans (card_le_cube_of_biUnion hsub hS1 hrow1) (by ring_nf; exact le_rfl)

/-- Helper: in any BST `t : LeafTree GrowingSquare` (ordered by `key`), a given element `p` lies
in the subtree of at most `t.height` nodes of `t`. -/
private theorem card_paths_containing_le {key : GrowingSquare → ℝ}
    {t : LeafTree GrowingSquare} (ht : (t.map key).IsBST) (p : GrowingSquare) :
    (by classical exact (t.paths.toFinset.filter (fun u ↦
      ∃ sub, t.subtreeAt u = some sub ∧ p ∈ sub.toList)).card) ≤ t.height := by
  classical
  let S := t.paths.toFinset.filter (fun u ↦ ∃ sub, t.subtreeAt u = some sub ∧ p ∈ sub.toList)
  -- Two distinct paths of the same length in a BST have disjoint leaf lists, so `List.length`
  -- is injective on `S` and bounded by `t.height`!
  have hinj : Set.InjOn List.length (S : Set NodePath) := by
    intro u₁ hu₁ u₂ hu₂ hlen
    by_contra hne
    obtain ⟨_, s₁, hs₁, hp₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)
    obtain ⟨_, s₂, hs₂, hp₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)
    have hdisj := disjoint_toList_of_incomparable ht
      (by rw [LeafTree.subtreeAt_map, hs₁]; rfl)
      (by rw [LeafTree.subtreeAt_map, hs₂]; rfl)
      (fun h ↦ by
        rcases h with ⟨w, hw⟩
        have := congrArg List.length hw
        rw [List.length_append] at this
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hw0; simp only [List.append_nil] at hw; exact hne hw)
      (fun h ↦ by
        rcases h with ⟨w, hw⟩
        have := congrArg List.length hw
        rw [List.length_append] at this
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hw0; simp only [List.append_nil] at hw; exact hne hw.symm)
    exact hdisj (key p) (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hp₁)
      (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hp₂)
  have himg : S.image List.length ⊆ Finset.range t.height := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨u, hu, rfl⟩
    obtain ⟨_, s, hs, _⟩ := Finset.mem_filter.mp hu
    have h1 := depth_lt_height hs
    have h2 := s.one_le_height
    exact Finset.mem_range.mpr (by omega)
  calc
    S.card = (S.image List.length).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range t.height).card := Finset.card_le_card himg
    _ = t.height := Finset.card_range t.height

/-- **Lemma 4 (`lem:locality`, `main.tex:522-527`)**:
1. Every kinetic tournament node `w ∈ T^L` participates in at most `27 * (logBound n)^3` linking
   certificates (and symmetrically for every `z ∈ T^R`).
2. Every square `p` lies in at most `27 * (logBound n)^3` kinetic tournament nodes of `T^L`, and
   hence participates in at most `783 * (logBound n)^6` certificates in total (2 tournament
   certificates plus `O(log^3 n)` linking certificates per node). -/
theorem lemma_locality {TL TR : KineticRangeTree3D} (hTL : TL.IsValid) (hTR : TR.IsValid)
    (hEq : TL.primary.leafCount = TR.primary.leafCount) :
    let n := TL.primary.leafCount
    (∀ w ∈ TL.allNodes, (linkingCertsOfL TL TR w).card ≤ 27 * (logBound n) ^ 3) ∧
    (∀ z ∈ TR.allNodes, (linkingCertsOfR TL TR z).card ≤ 27 * (logBound n) ^ 3) ∧
    (∀ p : GrowingSquare,
      (nodesContaining TL p).card ≤ 27 * (logBound n) ^ 3 ∧
      (∑ w ∈ nodesContaining TL p, (2 + (linkingCertsOfL TL TR w).card)) ≤
        783 * (logBound n) ^ 6) := by
  classical
  intro n
  have hL_bound : ∀ w ∈ TL.allNodes, (linkingCertsOfL TL TR w).card ≤ 27 * (logBound n) ^ 3 := by
    intro w _
    have hsub : linkingCertsOfL TL TR w ⊆ canonicalCoverNodesR TR (TL.mLower w) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzA, _, hQR⟩
      exact (mem_canonicalCoverNodesR_iff TR (TL.mLower w) z).mpr
        ⟨(TR.mem_allNodes_iff z).mp hzA, hQR⟩
    have hc := card_canonicalCoverNodesR_le hTR (TL.mLower w)
    rw [← hEq] at hc
    exact le_trans (Finset.card_le_card hsub) hc
  have hR_bound : ∀ z ∈ TR.allNodes, (linkingCertsOfR TL TR z).card ≤ 27 * (logBound n) ^ 3 := by
    intro z _
    have hsub : linkingCertsOfR TL TR z ⊆ canonicalCoverNodesL TL (TR.mUpper z) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwA, hQL, _⟩
      exact (mem_canonicalCoverNodesL_iff TL (TR.mUpper z) w).mpr
        ⟨(TL.mem_allNodes_iff w).mp hwA, hQL⟩
    exact le_trans (Finset.card_le_card hsub) (card_canonicalCoverNodesL_le hTL (TR.mUpper z))
  refine ⟨hL_bound, hR_bound, fun p ↦ ?_⟩
  set L := logBound n
  have hnodes_p : (nodesContaining TL p).card ≤ 27 * L ^ 3 := by
    let S1 := TL.primary.paths.toFinset.filter (fun u ↦
      ∃ subU, TL.primary.subtreeAt u = some subU ∧ p ∈ subU.toList)
    have hS1 : S1.card ≤ 3 * L :=
      le_trans (by convert card_paths_containing_le hTL.1 p)
        (KineticRangeTree3D.height_le_three_mul_logBound hTL.2.1)
    have hsub : nodesContaining TL p ⊆ S1.biUnion (fun u ↦
        ((TL.secondary u).paths.toFinset.filter (fun v ↦
          ∃ subV, (TL.secondary u).subtreeAt v = some subV ∧ p ∈ subV.toList)).biUnion (fun v ↦
          ((TL.ternary u v).paths.toFinset.filter (fun k ↦
            ∃ subK, (TL.ternary u v).subtreeAt k = some subK ∧ p ∈ subK.toList)).image
            (fun k ↦ (u, v, k)))) := by
      rintro ⟨u, v, k⟩ hmem
      rcases Finset.mem_filter.mp hmem with ⟨hwA, hpW⟩
      have hw := (TL.mem_allNodes_iff (u, v, k)).mp hwA
      obtain ⟨subU, hsubU⟩ := Option.isSome_iff_exists.mp hw.1
      obtain ⟨subV, hsubV⟩ := Option.isSome_iff_exists.mp hw.2.1
      obtain ⟨subK, hsubK⟩ := Option.isSome_iff_exists.mp hw.2.2
      simp only [KineticRangeTree3D.nodeSubset, hsubK] at hpW
      have hpT : p ∈ (TL.ternary u v).toList := mem_toList_of_subtreeAt hsubK hpW
      have hpV : p ∈ subV.toList :=
        (hTL.2.2.2 u subU hsubU v subV hsubV).2.2.mem_iff.mp hpT
      have hpS : p ∈ (TL.secondary u).toList := mem_toList_of_subtreeAt hsubV hpV
      have hpU : p ∈ subU.toList := (hTL.2.2.1 u subU hsubU).2.2.mem_iff.mp hpS
      exact Finset.mem_biUnion.mpr
        ⟨u, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_paths_iff _ _).mpr hw.1),
            subU, hsubU, hpU⟩,
          Finset.mem_biUnion.mpr
            ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_paths_iff _ _).mpr hw.2.1),
                subV, hsubV, hpV⟩,
              Finset.mem_image.mpr
                ⟨k, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_paths_iff _ _).mpr hw.2.2),
                    subK, hsubK, hpW⟩, rfl⟩⟩⟩
    have hrow1 : ∀ u ∈ S1,
        (((TL.secondary u).paths.toFinset.filter (fun v ↦
            ∃ subV, (TL.secondary u).subtreeAt v = some subV ∧ p ∈ subV.toList)).biUnion (fun v ↦
          ((TL.ternary u v).paths.toFinset.filter (fun k ↦
            ∃ subK, (TL.ternary u v).subtreeAt k = some subK ∧ p ∈ subK.toList)).image
            (fun k ↦ (u, v, k)))).card ≤ (3 * L) * (3 * L) := by
      intro u hu
      obtain ⟨_, subU, hsubU, _⟩ := Finset.mem_filter.mp hu
      have hsec := hTL.2.2.1 u subU hsubU
      have hU_le : (TL.secondary u).leafCount ≤ n := by
        rw [← (TL.secondary u).toList_length, hsec.2.2.length_eq, subU.toList_length]
        exact leafCount_le_of_prefix (subtreeAt_nil TL.primary) hsubU List.nil_prefix
      have hS2 : ((TL.secondary u).paths.toFinset.filter (fun v ↦
          ∃ subV, (TL.secondary u).subtreeAt v = some subV ∧ p ∈ subV.toList)).card ≤ 3 * L := by
        calc
          _ ≤ (TL.secondary u).height := by convert card_paths_containing_le hsec.1 p
          _ ≤ 3 * logBound (TL.secondary u).leafCount :=
            KineticRangeTree3D.height_le_three_mul_logBound hsec.2.1
          _ ≤ 3 * L := Nat.mul_le_mul_left 3 (logBound_mono hU_le)
      have hrow2 : ∀ v ∈ (TL.secondary u).paths.toFinset.filter (fun v ↦
            ∃ subV, (TL.secondary u).subtreeAt v = some subV ∧ p ∈ subV.toList),
          (((TL.ternary u v).paths.toFinset.filter (fun k ↦
            ∃ subK, (TL.ternary u v).subtreeAt k = some subK ∧ p ∈ subK.toList)).image
            (fun k ↦ (u, v, k))).card ≤ 3 * L := by
        intro v hv
        obtain ⟨_, subV, hsubV, _⟩ := Finset.mem_filter.mp hv
        have hter := hTL.2.2.2 u subU hsubU v subV hsubV
        have hV_le : (TL.ternary u v).leafCount ≤ n := by
          rw [← (TL.ternary u v).toList_length, hter.2.2.length_eq, subV.toList_length]
          exact le_trans
            (leafCount_le_of_prefix (subtreeAt_nil (TL.secondary u)) hsubV List.nil_prefix) hU_le
        calc
          _ ≤ ((TL.ternary u v).paths.toFinset.filter (fun k ↦
                ∃ subK, (TL.ternary u v).subtreeAt k = some subK ∧ p ∈ subK.toList)).card :=
            Finset.card_image_le
          _ ≤ (TL.ternary u v).height := by convert card_paths_containing_le hter.1 p
          _ ≤ 3 * logBound (TL.ternary u v).leafCount :=
            KineticRangeTree3D.height_le_three_mul_logBound hter.2.1
          _ ≤ 3 * L := Nat.mul_le_mul_left 3 (logBound_mono hV_le)
      calc
        _ ≤ ∑ v ∈ (TL.secondary u).paths.toFinset.filter (fun v ↦
              ∃ subV, (TL.secondary u).subtreeAt v = some subV ∧ p ∈ subV.toList),
            (((TL.ternary u v).paths.toFinset.filter (fun k ↦
              ∃ subK, (TL.ternary u v).subtreeAt k = some subK ∧ p ∈ subK.toList)).image
              (fun k ↦ (u, v, k))).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ (TL.secondary u).paths.toFinset.filter (fun v ↦
              ∃ subV, (TL.secondary u).subtreeAt v = some subV ∧ p ∈ subV.toList), 3 * L :=
            Finset.sum_le_sum hrow2
        _ = ((TL.secondary u).paths.toFinset.filter (fun v ↦
              ∃ subV, (TL.secondary u).subtreeAt v = some subV ∧ p ∈ subV.toList)).card * (3 * L) :=
            by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (3 * L) * (3 * L) := Nat.mul_le_mul_right _ hS2
    exact le_trans (card_le_cube_of_biUnion hsub hS1 hrow1) (by ring_nf; exact le_rfl)
  refine ⟨hnodes_p, ?_⟩
  have h2L : 2 ≤ 2 * L ^ 3 := by
    have hL2 := two_le_logBound n
    have : 1 ≤ L ^ 3 := one_le_pow₀ (by omega)
    omega
  calc
    ∑ w ∈ nodesContaining TL p, (2 + (linkingCertsOfL TL TR w).card)
        ≤ ∑ _w ∈ nodesContaining TL p, (2 + 27 * L ^ 3) :=
          Finset.sum_le_sum (fun w hw ↦
            Nat.add_le_add_left (hL_bound w (Finset.mem_filter.mp hw).1) 2)
    _ = (nodesContaining TL p).card * (2 + 27 * L ^ 3) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (27 * L ^ 3) * (29 * L ^ 3) := Nat.mul_le_mul hnodes_p (by omega)
    _ = 783 * L ^ 6 := by ring

end Papers.arxiv_1706_10195
